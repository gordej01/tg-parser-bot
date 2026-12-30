import argparse
import asyncio
import csv
from collections import deque
from contextlib import asynccontextmanager
import html
import io
import logging
import os
import re
import shlex
import sqlite3
import sys
import time
from datetime import datetime, timedelta, timezone
from statistics import median
from urllib.parse import urlparse
from zoneinfo import ZoneInfo

from aiogram import BaseMiddleware, Bot, Dispatcher, F
from aiogram.filters import Command, CommandObject, StateFilter
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.types import (
    BotCommand, BufferedInputFile, CallbackQuery, ErrorEvent, FSInputFile, InlineKeyboardButton,
    InlineKeyboardMarkup, LabeledPrice, Message, PreCheckoutQuery,
)
from cryptography.fernet import Fernet
from dotenv import load_dotenv
from telethon import TelegramClient, events
from telethon.errors import (
    AuthKeyUnregisteredError, ChannelPrivateError, ChatAdminRequiredError,
    FloodWaitError, InviteHashEmptyError, InviteHashExpiredError,
    InviteHashInvalidError, InviteRequestSentError, MsgIdInvalidError,
    PasswordHashInvalidError, PhoneCodeExpiredError, PhoneCodeInvalidError,
    PhoneNumberBannedError, PhoneNumberInvalidError, SessionPasswordNeededError,
    UserAlreadyParticipantError, UserChannelsTooMuchError, UserDeactivatedBanError,
    RPCError, UsernameInvalidError, UsernameNotOccupiedError,
)
from telethon.sessions import StringSession
from telethon.tl.functions.channels import GetFullChannelRequest
from telethon.tl.functions.contacts import SearchRequest
from telethon.tl.functions.messages import (
    CheckChatInviteRequest, DeleteScheduledMessagesRequest, ImportChatInviteRequest,
)
from telethon.tl.types import (
    Channel, ChannelParticipantsAdmins, Chat, ChatInviteAlready, PeerChannel, User,
    UserStatusLastMonth, UserStatusLastWeek, UserStatusOffline, UserStatusOnline,
    UserStatusRecently,
)

load_dotenv()
logging.basicConfig(level=logging.INFO)

try:
    API_ID = int(os.environ["TG_API_ID"])
    API_HASH = os.environ["TG_API_HASH"]
    BOT_TOKEN = os.environ["BOT_TOKEN"]
    ADMIN_IDS = {int(x) for x in os.environ["ADMIN_ID"].split(",") if x.strip()}
    fernet = Fernet(os.environ["ENCRYPT_KEY"].encode())
except KeyError as e:
    sys.exit(f"У .env немає змінної {e}")
except ValueError as e:
    sys.exit(f"Невірне значення в .env: {e}")

# тарифы: ключ -> (дней, цена в звёздах)
PLANS = {
    "7":  (7,  int(os.getenv("PRICE_7",  "200"))),
    "30": (30, int(os.getenv("PRICE_30", "600"))),
    "90": (90, int(os.getenv("PRICE_90", "1000"))),
}
# тарифи, які зараз продаються. 90 днів прибрано з продажу, але лишено в PLANS:
# так старі оплати й замовлення обробляються як раніше
SALE_PLANS = ("7", "30")
# орієнтовна ціна в гривнях (тільки для показу, оплата зірками)
UAH = {
    "7":  int(os.getenv("UAH_7",  "99")),
    "30": int(os.getenv("UAH_30", "249")),
    "90": int(os.getenv("UAH_90", "549")),
}

# персональные скидки: DISCOUNTS=user_id:процент,user_id:процент
DISCOUNTS = {}
for item in os.getenv("DISCOUNTS", "").split(","):
    if ":" in item:
        _uid, _pct = item.split(":", 1)
        DISCOUNTS[int(_uid.strip())] = int(_pct.strip())


def apply_pct(base, pct):
    return max(1, (base * (100 - pct) + 50) // 100)


def price_for(uid, key):
    return apply_pct(PLANS[key][1], discount_for(uid))


def uah_for(uid, key):
    return apply_pct(UAH[key], discount_for(uid))


# оплата гривнями на monobank (ручное подтверждение админом)
MONO_CARD = os.getenv("MONO_CARD", "").strip()
MONO_JAR = os.getenv("MONO_JAR", "").strip()
MONO_ON = bool(MONO_CARD or MONO_JAR)

REF_DAYS = int(os.getenv("REF_DAYS", "7"))          # бонус за приглашённого
STAR_UAH = float(os.getenv("STAR_UAH", "0.55"))     # примерно грн за 1 ⭐ (для /stats)

SUPPORT_CONTACT = os.getenv("SUPPORT_CONTACT", "").strip()  # напр. @your_support
TRIAL_MESSAGES = int(os.getenv("TRIAL_MESSAGES", "1000"))  # 0 = пробний вимкнено
BACKUP_HOURS = int(os.getenv("BACKUP_HOURS", "24"))         # 0 = автобекап вимкнено
NUDGE_PCT = int(os.getenv("NUDGE_PCT", "10"))       # знижка в нагадуванні; 0 = нагадування вимкнені
NUDGE_HOURS = int(os.getenv("NUDGE_HOURS", "48"))   # скільки годин діє ця знижка
REPORT_HOUR = int(os.getenv("REPORT_HOUR", "9"))    # година щоденної зведення; -1 = вимкнено

MAX_MESSAGES = int(os.getenv("MAX_MESSAGES", "500000"))
MAX_PARALLEL = int(os.getenv("MAX_PARALLEL", "3"))
POOL_MAX_MESSAGES = int(os.getenv("POOL_MAX_MESSAGES", "500000"))  # ліміт для готових акаунтів
POOL_JOINS_PER_DAY = int(os.getenv("POOL_JOINS_PER_DAY", "10"))  # вступів у чати на акаунт за добу
MAX_MONITORS = int(os.getenv("MAX_MONITORS", "20"))  # одночасних моніторингів слів (постійних з'єднань)

# часовой пояс для статистики по часам
TZ_NAME = os.getenv("STATS_TZ", "Europe/Kyiv")
try:
    TZ = ZoneInfo(TZ_NAME)
except Exception:  # нет tzdata (Windows): pip install tzdata
    TZ, TZ_NAME = timezone.utc, "UTC"

# ---------- база ----------
db = sqlite3.connect("service.db")
db.executescript(
    """
    CREATE TABLE IF NOT EXISTS users(
        user_id INTEGER PRIMARY KEY,
        sub_until INTEGER DEFAULT 0,
        session BLOB
    );
    CREATE TABLE IF NOT EXISTS payments(
        charge_id TEXT PRIMARY KEY,
        user_id INTEGER, stars INTEGER, ts INTEGER
    );
    CREATE TABLE IF NOT EXISTS uah_payments(
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER, plan TEXT, uah INTEGER,
        status TEXT DEFAULT 'pending', ts INTEGER
    );
    """
)
db.commit()


def add_column(table, col, decl):
    cols = [r[1] for r in db.execute(f"PRAGMA table_info({table})")]
    if col not in cols:
        db.execute(f"ALTER TABLE {table} ADD COLUMN {col} {decl}")


add_column("users", "uname", "TEXT")
add_column("users", "referrer", "INTEGER")
add_column("users", "ref_rewarded", "INTEGER DEFAULT 0")
add_column("users", "reminded_until", "INTEGER DEFAULT 0")
add_column("users", "promo", "TEXT")
add_column("users", "trial_used", "INTEGER DEFAULT 0")
add_column("users", "banned", "INTEGER DEFAULT 0")
add_column("users", "ban_reason", "TEXT")
add_column("payments", "plan", "TEXT")
add_column("uah_payments", "promo", "TEXT")
add_column("users", "created_ts", "INTEGER")
add_column("users", "trial_ts", "INTEGER")
add_column("users", "offer_pct", "INTEGER DEFAULT 0")
add_column("users", "offer_until", "INTEGER DEFAULT 0")
add_column("users", "no_promo", "INTEGER DEFAULT 0")
add_column("users", "trial_nudged", "INTEGER DEFAULT 0")
add_column("users", "winback_until", "INTEGER DEFAULT 0")
db.execute(
    "CREATE TABLE IF NOT EXISTS nudges(user_id INTEGER, kind TEXT, ts INTEGER)"
)
db.commit()
db.executescript(
    """
    CREATE TABLE IF NOT EXISTS promos(
        code TEXT PRIMARY KEY, pct INTEGER,
        uses_left INTEGER, until INTEGER
    );
    CREATE TABLE IF NOT EXISTS parse_log(
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER, target TEXT, title TEXT, days INTEGER,
        seen INTEGER DEFAULT 0, found INTEGER DEFAULT 0, ts INTEGER
    );
    CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
    CREATE TABLE IF NOT EXISTS promo_uses(
        code TEXT, user_id INTEGER, ts INTEGER,
        PRIMARY KEY(code, user_id)
    );
    CREATE TABLE IF NOT EXISTS pool_accounts(
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        label TEXT, session BLOB, proxy TEXT,
        status TEXT DEFAULT 'ok',
        cooldown_until INTEGER DEFAULT 0,
        uses INTEGER DEFAULT 0, last_used INTEGER DEFAULT 0
    );
    """
)
db.commit()
add_column("pool_accounts", "joins_day", "TEXT")
add_column("pool_accounts", "joins_count", "INTEGER DEFAULT 0")


def encrypt_old_proxies():
    """Одноразово шифрує проксі, збережені відкритим текстом."""
    rows = db.execute(
        "SELECT id, proxy FROM pool_accounts WHERE proxy LIKE '%://%'"
    ).fetchall()
    for pid, proxy in rows:
        db.execute(
            "UPDATE pool_accounts SET proxy=? WHERE id=?",
            (fernet.encrypt(proxy.encode()).decode(), pid),
        )
    db.commit()
    if rows:
        db.execute("VACUUM")  # прибирає старі відкриті значення з файлу бази


encrypt_old_proxies()
db.executescript(
    """
    CREATE TABLE IF NOT EXISTS scheduled(
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER, chat_id INTEGER, title TEXT, msg_id INTEGER,
        when_ts INTEGER, preview TEXT, status TEXT DEFAULT 'active', ts INTEGER
    );
    CREATE TABLE IF NOT EXISTS monitors(
        user_id INTEGER PRIMARY KEY,
        keywords TEXT DEFAULT '', chats TEXT DEFAULT '',
        active INTEGER DEFAULT 0, hits INTEGER DEFAULT 0, ts INTEGER
    );
    """
)
db.commit()


def get_user(uid):
    row = db.execute(
        "SELECT sub_until, session FROM users WHERE user_id=?", (uid,)
    ).fetchone()
    return row or (0, None)


def set_session(uid, session_str):
    enc = fernet.encrypt(session_str.encode()) if session_str else None
    db.execute(
        "INSERT INTO users(user_id, session) VALUES(?,?) "
        "ON CONFLICT(user_id) DO UPDATE SET session=excluded.session",
        (uid, enc),
    )
    db.commit()


def extend_sub(uid, days):
    until, _ = get_user(uid)
    new = max(int(time.time()), until) + days * 86400
    db.execute(
        "INSERT INTO users(user_id, sub_until) VALUES(?,?) "
        "ON CONFLICT(user_id) DO UPDATE SET sub_until=excluded.sub_until",
        (uid, new),
    )
    db.commit()
    return new


# знижка постійним: (скільки оплат уже було, відсоток)
LOYALTY = [(4, 15), (2, 10)]


def paid_count(uid):
    stars = db.execute(
        "SELECT COUNT(*) FROM payments WHERE user_id=?", (uid,)
    ).fetchone()[0]
    uah = db.execute(
        "SELECT COUNT(*) FROM uah_payments WHERE user_id=? AND status='approved'",
        (uid,),
    ).fetchone()[0]
    return stars + uah


def base_discount(uid):
    """Ручная скидка из .env или скидка постоянного покупателя (большая)."""
    pct = DISCOUNTS.get(uid, 0)
    n = paid_count(uid)
    for need, p in LOYALTY:
        if n >= need:
            pct = max(pct, p)
            break
    return max(pct, offer_pct(uid))


def offer_pct(uid):
    """Тимчасова знижка з нагадування, якщо вона ще діє."""
    row = db.execute(
        "SELECT offer_pct, offer_until FROM users WHERE user_id=?", (uid,)
    ).fetchone()
    return row[0] or 0 if row and (row[1] or 0) > time.time() else 0


def clear_offer(uid):
    db.execute("UPDATE users SET offer_pct=0, offer_until=0 WHERE user_id=?", (uid,))
    db.commit()


def promo_valid(code, uid):
    """Процент промокода, если он действует для пользователя, иначе 0."""
    if not code:
        return 0
    row = db.execute(
        "SELECT pct, uses_left, until FROM promos WHERE code=?", (code,)
    ).fetchone()
    if not row:
        return 0
    pct, uses_left, until = row
    if until and until < time.time():
        return 0
    if uses_left is not None and uses_left <= 0:
        return 0
    used = db.execute(
        "SELECT 1 FROM promo_uses WHERE code=? AND user_id=?", (code, uid)
    ).fetchone()
    return 0 if used else pct


def applied_promo(uid):
    """Промокод, который сейчас реально снижает цену (иначе None)."""
    row = db.execute("SELECT promo FROM users WHERE user_id=?", (uid,)).fetchone()
    code = row[0] if row and row[0] else None
    if code and promo_valid(code, uid) > base_discount(uid):
        return code
    return None


def discount_for(uid):
    code = applied_promo(uid)
    return promo_valid(code, uid) if code else base_discount(uid)


def consume_promo(uid, code):
    if not code:
        return
    cur = db.execute(
        "INSERT OR IGNORE INTO promo_uses(code, user_id, ts) VALUES(?,?,?)",
        (code, uid, int(time.time())),
    )
    if cur.rowcount:
        db.execute(
            "UPDATE promos SET uses_left=uses_left-1 "
            "WHERE code=? AND uses_left IS NOT NULL", (code,)
        )
    db.execute("UPDATE users SET promo=NULL WHERE user_id=? AND promo=?", (uid, code))
    db.commit()


def next_loyalty(uid):
    """Скільки ще оплат до наступної знижки і яка вона."""
    n = paid_count(uid)
    cur = base_discount(uid)
    for need, p in sorted(LOYALTY):
        if n < need and p > cur:
            return need - n, p
    return None


def trial_available(uid):
    """Один безкоштовний парсинг для тих, хто ще ніколи не мав підписки."""
    if TRIAL_MESSAGES <= 0:
        return False
    row = db.execute(
        "SELECT sub_until, trial_used FROM users WHERE user_id=?", (uid,)
    ).fetchone()
    return bool(row) and not row[0] and not row[1] and paid_count(uid) == 0


def is_banned(uid):
    if uid in ADMIN_IDS:
        return False
    row = db.execute("SELECT banned FROM users WHERE user_id=?", (uid,)).fetchone()
    return bool(row and row[0])


def has_sub(uid):
    if uid in ADMIN_IDS:
        return True
    return get_user(uid)[0] > time.time()


def fmt_date(ts):
    return datetime.fromtimestamp(ts, timezone.utc).strftime("%d.%m.%Y")


bot = Bot(BOT_TOKEN)
dp = Dispatcher()
pending_logins = {}  # user_id -> (client, phone, phone_code_hash)
busy_users = set()
sem = asyncio.Semaphore(MAX_PARALLEL)
PRIVATE = F.chat.type == "private"


# ---------- утилиты парсинга ----------
def normalize(target):
    for prefix in ("https://t.me/", "http://t.me/", "t.me/", "@"):
        if target.startswith(prefix):
            target = target[len(prefix):]
    return target.split("/")[0]


def invite_hash(target):
    t = target.strip()
    for prefix in ("https://", "http://"):
        if t.startswith(prefix):
            t = t[len(prefix):]
    for p in ("t.me/+", "t.me/joinchat/"):
        if t.startswith(p):
            return t[len(p):].split("?")[0].strip("/")
    return None


def sanitize_filename(name):
    return re.sub(r'[\\/*?:"<>|]', "", name).strip() or "chat"


# ссылка на пост: t.me/channel/123 или t.me/c/1234567890/123
POST_RE = re.compile(
    r"^(?:https?://)?t\.me/(?:c/(\d+)|([A-Za-z0-9_]{4,}))/(\d+)(?:\?.*)?$"
)


def parse_post_link(target):
    """-> (канал: int | username, id поста) или None."""
    m = POST_RE.match((target or "").strip())
    if not m or m.group(2) == "joinchat":
        return None
    cid, uname, mid = m.groups()
    return (int(cid) if cid else uname), int(mid)


async def resolve_entity(client, target):
    try:
        return await _resolve_entity(client, target)
    except (InviteHashExpiredError, InviteHashInvalidError, InviteHashEmptyError):
        raise RuntimeError(
            "Посилання-запрошення недійсне або застаріле. Попросіть "
            "актуальне посилання в адміністраторів чату й надішліть його знову."
        )
    except (UsernameNotOccupiedError, UsernameInvalidError):
        raise RuntimeError(
            "Чат із таким юзернеймом не знайдено. Перевірте посилання."
        )
    except ValueError:
        raise RuntimeError(
            "Не вдалося знайти цей чат. Перевірте посилання; для приватного "
            "чату надішліть актуальне посилання-запрошення."
        )


async def _resolve_entity(client, target):
    post = parse_post_link(target)
    if post:
        peer = post[0]
        if isinstance(peer, int):  # приватный канал: нужен кэш диалогов
            await client.get_dialogs()
            return await client.get_entity(PeerChannel(peer))
        return await client.get_entity(peer)
    h = invite_hash(target)
    if not h:
        return await client.get_entity(normalize(target))
    info = await client(CheckChatInviteRequest(h))
    if isinstance(info, ChatInviteAlready):
        return info.chat
    raise RuntimeError("Ваш акаунт не є учасником цього чату. Спочатку вступіть до нього.")


class ArgParser(argparse.ArgumentParser):
    def error(self, message):
        raise ValueError(message)


def build_parser():
    p = ArgParser(add_help=False)
    p.add_argument("target")
    p.add_argument("--days", type=int, default=30)
    p.add_argument("--limit", type=int, default=0)
    p.add_argument("--keep-admins", action="store_true")
    p.add_argument("--keep-bots", action="store_true")
    return p


# ---------- пул готових акаунтів ----------
pool_busy = set()  # id акаунтів пулу, які зараз парсять


def parse_proxy(s):
    """socks5://user:pass@host:port -> кортеж для Telethon (потрібен python-socks)."""
    if not s:
        return None
    if "://" not in s:  # у базі проксі зашифрований
        s = fernet.decrypt(s.encode()).decode()
    u = urlparse(s)
    return (u.scheme, u.hostname, u.port, True, u.username, u.password)


def pool_available():
    return db.execute(
        "SELECT 1 FROM pool_accounts WHERE status!='dead' LIMIT 1"
    ).fetchone() is not None


def pool_pick(need_join=False):
    """Найменш навантажений вільний акаунт: (id, session, proxy) або None.
    need_join: лише ті, хто ще не вичерпав добовий ліміт вступів."""
    today = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    rows = db.execute(
        "SELECT id, session, proxy, COALESCE(joins_day,''), COALESCE(joins_count,0) "
        "FROM pool_accounts WHERE status!='dead' AND cooldown_until<=? ORDER BY last_used",
        (int(time.time()),),
    ).fetchall()
    for pid, session, proxy, jday, jcount in rows:
        if pid in pool_busy:
            continue
        if need_join and jday == today and jcount >= POOL_JOINS_PER_DAY:
            continue
        return pid, session, proxy
    return None


def pool_pick_among(ids):
    """Вільний акаунт пулу з переліку ids: (id, session, proxy) або None."""
    rows = db.execute(
        "SELECT id, session, proxy FROM pool_accounts "
        "WHERE status!='dead' AND cooldown_until<=? ORDER BY last_used",
        (int(time.time()),),
    ).fetchall()
    for pid, session, proxy in rows:
        if pid in ids and pid not in pool_busy:
            return pid, session, proxy
    return None


def pool_mark(pid, status, cooldown=0):
    db.execute(
        "UPDATE pool_accounts SET status=?, cooldown_until=? WHERE id=?",
        (status, int(time.time()) + cooldown, pid),
    )
    db.commit()


def pool_count_join(pid):
    today = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    db.execute(
        "UPDATE pool_accounts SET "
        "joins_count=CASE WHEN joins_day=? THEN COALESCE(joins_count,0)+1 ELSE 1 END, "
        "joins_day=? WHERE id=?",
        (today, today, pid),
    )
    db.commit()


async def pool_enter(client, h, pool_id):
    """Вступає акаунтом пулу в приватний чат за запрошенням.
    -> (entity, joined): joined=True, якщо акаунт вступив (після парсингу вийдемо)."""
    try:
        info = await client(CheckChatInviteRequest(h))
        if isinstance(info, ChatInviteAlready):
            return info.chat, False
        try:
            upd = await client(ImportChatInviteRequest(h))
        except UserAlreadyParticipantError:
            info = await client(CheckChatInviteRequest(h))
            if isinstance(info, ChatInviteAlready):
                return info.chat, False
            raise RuntimeError("Не вдалося відкрити чат. Спробуйте ще раз.")
        pool_count_join(pool_id)
        return upd.chats[0], True
    except (InviteHashExpiredError, InviteHashInvalidError, InviteHashEmptyError):
        raise RuntimeError(
            "Посилання-запрошення недійсне або застаріле. Надішліть актуальне."
        )
    except InviteRequestSentError:
        raise RuntimeError(
            "Цей чат вимагає схвалення адміністратора для вступу, "
            "готовий акаунт не зможе зайти. Увійдіть у свій акаунт: /login"
        )
    except UserChannelsTooMuchError:
        pool_mark(pool_id, "cooldown", 3600)
        raise RuntimeError("Готовий акаунт тимчасово недоступний, спробуйте ще раз.")


# ---------- статистика чату ----------
def display_name(s):
    if getattr(s, "username", None):
        return f"@{s.username}"
    name = " ".join(x for x in (s.first_name, s.last_name) if x)
    return name or f"id {s.id}"


def spark(hours):
    mx = max(hours) or 1
    return "".join(
        "·" if v == 0 else "▁▂▃▄▅▆▇█"[round(v / mx * 7)] for v in hours
    )


last_stats = {}  # user_id -> результат последнего парсинга (в памяти)
STATS_KB = InlineKeyboardMarkup(inline_keyboard=[[
    InlineKeyboardButton(text="📊 Статистика чату", callback_data="stats:show")
]])


def stats_text(s):
    esc, total = html.escape, s["total"]
    lines = [
        f"📊 <b>Статистика: {esc(s['title'])}</b>",
        f"Період: {s['period']}",
        f"Повідомлень враховано: {total}, авторів: {len(s['ranked'])}",
        "",
        "🏆 <b>Топ-10 активних</b>",
    ]
    for i, (name, c) in enumerate(s["ranked"][:10], 1):
        lines.append(f"{i}. {esc(name)}: {c} ({c * 100 / total:.1f}%)")
    hours = s["hours"]
    peak = [h for h in sorted(range(24), key=lambda h: -hours[h])[:3] if hours[h]]
    lines += [
        "",
        f"🕒 <b>Активність по годинах</b> ({TZ_NAME})",
        "<pre>" + spark(hours) + "\n0     6     12    18  22</pre>",
        "Пік: " + ", ".join(f"{h:02d}:00–{(h + 1) % 24:02d}:00" for h in peak),
    ]
    return "\n".join(lines)


async def send_chat_stats(chat_id, uid):
    """Надсилає статистику останнього парсингу. False, якщо даних немає."""
    s = last_stats.get(uid)
    if not s:
        return False
    await bot.send_message(chat_id, stats_text(s), parse_mode="HTML")
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["place", "user", "messages", "percent"])
    for i, (name, c) in enumerate(s["ranked"], 1):
        w.writerow([i, name, c, round(c * 100 / s["total"], 2)])
    await bot.send_document(
        chat_id,
        BufferedInputFile(
            buf.getvalue().encode("utf-8-sig"),
            f"top_{sanitize_filename(s['title'])}.csv",
        ),
        caption="Повний рейтинг авторів",
    )
    return True


@dp.callback_query(F.data == "stats:show")
async def stats_show(cb: CallbackQuery):
    if not last_stats.get(cb.from_user.id):
        return await cb.answer("Дані застаріли, запустіть парсинг заново", show_alert=True)
    await cb.answer()
    await send_chat_stats(cb.message.chat.id, cb.from_user.id)


def person_row(u):
    def clean(x):  # один рядок на людину, без роздільника всередині імені
        return " ".join((x or "").replace("|", " ").split()) or "—"

    return (str(u.id), f"@{u.username}" if u.username else "—",
            clean(u.first_name), clean(u.last_name))


def result_files(st):
    """[(префікс файлу, текст)]: окремо юзернейми та окремо ID. Порожні пропускаємо."""
    lists = (
        ("usernames", list(st.get("names", {}))),
        ("ids", [row[0] for row in st.get("people", {}).values()]),
    )
    return [(kind, "\n".join(items)) for kind, items in lists if items]


async def collect(uid, args, progress, st):
    """Собирает юзернеймы и статистику; промежуточный результат хранит в st."""
    pool_id, proxy, joined = None, None, None  # joined: чат, у який вступив акаунт пулу
    shared = None  # відкритий клієнт моніторингу цього користувача (одна сесія = одне з'єднання)
    dialog_id = getattr(args, "dialog_id", None)  # чат зі списку «Доступні чати»
    if getattr(args, "use_pool", False):
        post = None if dialog_id else parse_post_link(args.target)
        if post and isinstance(post[0], int):
            raise RuntimeError(
                "Для посилання на пост приватного каналу потрібен ваш акаунт: /login. "
                "Готові акаунти приймають публічні чати та посилання-запрошення (t.me/+...)."
            )
        if dialog_id:
            row = pool_pick_among(args.pool_ids)
        else:
            row = pool_pick(need_join=bool(invite_hash(args.target)))
        if not row:
            raise RuntimeError(
                "Усі готові акаунти зараз зайняті або вичерпали ліміт вступів "
                "на сьогодні. Спробуйте пізніше."
            )
        pool_id, enc, proxy = row
    else:
        shared = monitor_clients.get(uid)
        _, enc = get_user(uid)
        if not enc:
            raise RuntimeError("Спочатку увійдіть в акаунт: /login")

    client = shared or TelegramClient(
        StringSession(fernet.decrypt(enc).decode()),
        API_ID, API_HASH, flood_sleep_threshold=60, proxy=parse_proxy(proxy),
    )
    if pool_id:
        pool_busy.add(pool_id)
        db.execute(
            "UPDATE pool_accounts SET last_used=?, uses=uses+1 WHERE id=?",
            (int(time.time()), pool_id),
        )
        db.commit()
    try:
        await client.connect()
        if not await client.is_user_authorized():
            if pool_id:
                pool_mark(pool_id, "dead")
                await notify_problem(
                    f"pool{pool_id}", f"⚠️ Пул: акаунт #{pool_id} розлогінено."
                )
                raise RuntimeError("Готовий акаунт тимчасово недоступний, спробуйте ще раз.")
            set_session(uid, None)
            raise RuntimeError("Сесія недійсна. Увійдіть заново: /login")

        cutoff = (
            datetime.now(timezone.utc) - timedelta(days=args.days)
            if args.days > 0 else None
        )
        cap = POOL_MAX_MESSAGES if pool_id else MAX_MESSAGES
        limit = min(args.limit or cap, cap)

        post = None if dialog_id else parse_post_link(args.target)
        h = invite_hash(args.target) if pool_id and not dialog_id else None
        if dialog_id:
            entity = await find_dialog_entity(client, dialog_id)
            if entity is None:
                pool_chat_cache["ts"] = 0  # список застарів
                raise RuntimeError(
                    "Готовий акаунт більше не в цьому чаті. Оновіть список чатів."
                )
        elif h:
            entity, was_joined = await pool_enter(client, h, pool_id)
            if was_joined:
                joined = entity
        else:
            entity = await resolve_entity(client, args.target)
        title = getattr(entity, "title", None) or args.target
        if post:
            title = f"{title}, пост {post[1]}"
        st["title"] = title

        admin_ids = set()
        if not args.keep_admins:
            try:
                async for u in client.iter_participants(
                    entity, filter=ChannelParticipantsAdmins
                ):
                    admin_ids.add(u.id)
            except ChatAdminRequiredError:
                pass

        collected = st.setdefault("names", {})
        noname = st.setdefault("noname", {})  # id -> ім'я тих, у кого немає тега
        people = st.setdefault("people", {})  # id -> рядок файлу
        cs = st.setdefault(
            "chat_stats", {"users": {}, "hours": [0] * 24, "total": 0}
        )
        seen = 0
        last_edit = 0.0
        kw = {"reply_to": post[1]} if post else {}  # комментарии под постом

        if getattr(args, "members", False):  # режим «усі учасники»
            try:
                async for u in client.iter_participants(
                    entity, limit=limit, aggressive=isinstance(entity, Channel)
                ):
                    seen += 1
                    st["seen"] = seen
                    if (isinstance(u, User) and not u.deleted
                            and u.id not in admin_ids
                            and (args.keep_bots or not u.bot)):
                        people.setdefault(u.id, person_row(u))
                        if u.username:
                            collected.setdefault(f"@{u.username}", u.id)
                        else:
                            noname.setdefault(u.id, display_name(u))
                    now = time.monotonic()
                    if seen % 500 == 0 and now - last_edit > 3:
                        last_edit = now
                        await progress(
                            f"⏳ Перевірено учасників: {seen} | юзернеймів: {len(collected)}"
                        )
            except ChatAdminRequiredError:
                raise RuntimeError(
                    "Telegram не віддає список учасників цього чату (він прихований)."
                )
            return title, seen, list(collected)

        try:
            async for msg in client.iter_messages(entity, limit=limit, **kw):
                if cutoff and msg.date < cutoff:
                    break
                if not msg.sender_id:
                    continue
                seen += 1
                st["seen"] = seen

                if msg.sender_id not in admin_ids:
                    sender = msg.sender
                    if isinstance(sender, User) and (
                        args.keep_bots or not sender.bot
                    ):
                        if not sender.deleted:
                            people.setdefault(sender.id, person_row(sender))
                        if sender.username:
                            collected.setdefault(f"@{sender.username}", sender.id)
                        elif not sender.deleted:
                            noname.setdefault(sender.id, display_name(sender))
                        rec = cs["users"].setdefault(
                            sender.id, [0, display_name(sender)]
                        )
                        rec[0] += 1
                        cs["hours"][msg.date.astimezone(TZ).hour] += 1
                        cs["total"] += 1

                now = time.monotonic()
                if seen % 500 == 0 and now - last_edit > 3:
                    last_edit = now
                    await progress(
                        f"⏳ Переглянуто: {seen} | юзернеймів: {len(collected)}"
                    )
        except MsgIdInvalidError:
            raise RuntimeError("Під цим постом немає коментарів, або пост не знайдено.")

        return title, seen, list(collected)
    except FloodWaitError as e:
        if pool_id:
            pool_mark(pool_id, "cooldown", e.seconds)
        raise
    except (AuthKeyUnregisteredError, UserDeactivatedBanError, PhoneNumberBannedError):
        if pool_id:
            pool_mark(pool_id, "dead")
            await notify_problem(
                f"pool{pool_id}", f"🚫 Пул: акаунт #{pool_id} заблоковано або відкликано."
            )
            raise RuntimeError("Готовий акаунт тимчасово недоступний, спробуйте ще раз.")
        set_session(uid, None)
        raise RuntimeError("Сесія недійсна. Увійдіть заново: /login")
    except ChannelPrivateError:
        if pool_id:
            raise RuntimeError(
                "Чат закритий, його не видно без вступу. "
                "Для приватних чатів увійдіть у свій акаунт: /login"
            )
        raise RuntimeError("Ваш акаунт не є учасником цього чату. Спочатку вступіть до нього.")
    finally:
        if joined is not None:
            try:
                await client.delete_dialog(joined)  # виходимо з чату
            except Exception:
                logging.warning("Пул #%s: не вдалося вийти з чату", pool_id)
        pool_busy.discard(pool_id)
        if shared is None:
            await client.disconnect()


# ---------- основные команды ----------
HELP = (
    "<b>Парсер юзернеймів із Telegram-чатів</b>\n\n"
    "/menu: особистий кабінет\n"
    "/login: увійти у свій акаунт (парсинг іде від його імені)\n"
    "/logout: вийти та видалити сесію\n"
    "/buy: купити підписку\n"
    "/status: статус підписки та акаунта\n"
    "/history: історія оплат і ваша знижка\n"
    "/ref: запросити друга й отримати дні підписки\n"
    "/promo КОД: активувати промокод\n"
    "/faq: поширені питання\n"
    "/support: звернутися в підтримку\n"
    "\n<b>Парсинг:</b> просто надішліть посилання на чат або @username, "
    "налаштування оберете кнопками.\n"
    "Або відкрийте в меню «📋 Доступні чати»: готові групи зі списку, без посилань.\n"
    "У «👤 Мої чати»: групи вашого акаунта (потрібен /login).\n"
    "Щоб зібрати тих, хто коментує пост каналу, надішліть посилання на пост "
    "(t.me/канал/123).\n"
    "Після парсингу доступна кнопка «📊 Статистика чату»: топ активних і години піку.\n"
    "У меню також: аналітика каналу, аудит учасників, пошук чатів за словами, "
    "моніторинг ключових слів і відкладені пости.\n"
    "Або вручну: /parse &lt;чат&gt; --days 30 [--limit 0] [--keep-admins] [--keep-bots]\n\n"
    + (f"\n🎁 Новим користувачам: один безкоштовний пробний парсинг "
       f"(до {TRIAL_MESSAGES} повідомлень).\n" if TRIAL_MESSAGES > 0 else "")
    + "Для власного акаунта ви маєте бути учасником чату. "
    "Не використовуйте результат для спаму."
)


@dp.message(Command("start", "help"), PRIVATE)
async def start(m: Message, command: CommandObject):
    uid = m.from_user.id
    is_new = db.execute(
        "SELECT 1 FROM users WHERE user_id=?", (uid,)
    ).fetchone() is None
    touch_user(m.from_user)
    arg = (command.args or "").strip()
    if is_new and arg.startswith("ref"):
        try:
            ref = int(arg[3:])
        except ValueError:
            ref = 0
        exists = db.execute(
            "SELECT 1 FROM users WHERE user_id=?", (ref,)
        ).fetchone()
        if ref and ref != uid and exists:
            db.execute("UPDATE users SET referrer=? WHERE user_id=?", (ref, uid))
            db.commit()
    if getattr(command, "command", "start") == "help":
        return await m.answer(HELP, parse_mode="HTML")
    if has_sub(uid):
        return await m.answer(
            cabinet_text(uid), reply_markup=cabinet_kb(uid), parse_mode="HTML"
        )
    # без підписки: текст і тарифи; з підпискою (вище): головне меню
    kb = InlineKeyboardMarkup(inline_keyboard=tariff_rows(uid))
    await m.answer(welcome_text(), reply_markup=kb, parse_mode="HTML")


PLAN_NAMES = {"7": "Тиждень (7 дн.)", "30": "Місяць (30 дн.)", "90": "3 місяці (90 дн.)"}
SHORT_NAMES = {"7": "Тиждень", "30": "Місяць", "90": "3 місяці"}


def welcome_text():
    pool = globals().get("pool_available")
    has_pool = bool(pool and pool())
    lines = [
        "👋 <b>Ласкаво просимо!</b>",
        "Збираю @username з чатів і допомагаю їх аналізувати.",
    ]
    if TRIAL_MESSAGES > 0:
        lines += [
            "",
            f"🎁 <b>Новим користувачам перший парсинг безкоштовно</b> (до {TRIAL_MESSAGES} повідомлень).",
            "Просто надішліть посилання на чат.",
        ]
    lines += [
        "",
        "🔎 Парсинг: учасники, активні, коментатори постів",
        "📊 Аналітика чатів і каналів, аудит учасників",
        "🧰 Пошук чатів, моніторинг слів, відкладені пости",
        "🔐 Можна без входу в свій акаунт (частина функцій потребує /login)"
        if has_pool else "🔐 Для роботи підключіть свій акаунт: /login",
        "",
        "Тарифи нижче 👇 Оплата: Telegram Stars"
        + (" або monobank" if MONO_ON else ""),
    ]
    return "\n".join(lines)


@dp.callback_query(F.data.startswith("go:"))
async def go(cb: CallbackQuery):
    what = cb.data.split(":", 1)[1]
    chat_id = cb.message.chat.id
    if what == "buy":
        await send_tariffs(cb.from_user, chat_id)
    elif what == "faq":
        await bot.send_message(chat_id, FAQ)
    elif what == "help":
        await bot.send_message(chat_id, HELP, parse_mode="HTML")
    elif what == "menu":
        touch_user(cb.from_user)
        await bot.send_message(
            chat_id, cabinet_text(cb.from_user.id),
            reply_markup=cabinet_kb(cb.from_user.id), parse_mode="HTML",
        )
    await cb.answer()


def status_text(uid):
    until, enc = get_user(uid)
    if uid in ADMIN_IDS:
        sub = "безліміт (адмін)"
    else:
        sub = f"до {fmt_date(until)}" if until > time.time() else "немає"
    acc = "підключено" if enc else "не підключено"
    text = f"Підписка: {sub}\nАкаунт: {acc}"
    if uid not in ADMIN_IDS and trial_available(uid):
        text += f"\n🎁 Доступний безкоштовний пробний парсинг (до {TRIAL_MESSAGES} повідомлень)"
    pct = discount_for(uid)
    if pct:
        text += f"\nВаша знижка: {pct}%"
    nxt = next_loyalty(uid)
    if nxt:
        text += f"\nЩе {nxt[0]} оплат(и) до знижки {nxt[1]}%"
    return text


@dp.message(Command("status"), PRIVATE)
async def status(m: Message):
    await m.answer(status_text(m.from_user.id))


# ---------- особистий кабінет ----------
def cabinet_text(uid):
    """Головне меню: заголовок і рядок про підписку."""
    until, _ = get_user(uid)
    if uid in ADMIN_IDS:
        sub = "Підписка: безліміт (адмін)"
    elif until > time.time():
        sub = f"Підписка до {fmt_date(until)}"
    else:
        sub = "Підписки немає"
    text = f"<b>Головне меню</b>\n<i>{sub}</i>"
    if uid not in ADMIN_IDS and trial_available(uid):
        text += f"\n🎁 Є безкоштовний пробний парсинг (до {TRIAL_MESSAGES} повідомлень)"
    return text


def _b(text, data):
    return InlineKeyboardButton(text=text, callback_data=data)


def cabinet_kb(uid):
    return InlineKeyboardMarkup(inline_keyboard=[
        [_b("👥 Парсинг чатів", "mm:chat"), _b("💬 Коментарі", "mm:comm")],
        [_b("📋 Доступні чати", "pc:open"), _b("👤 Мої чати", "pm:open")],
        [_b("📈 Аналітика каналу", "tl:analytics"), _b("🔬 Аудит учасників", "tl:audit")],
        [_b("🔎 Пошук чатів", "tl:search"), _b("🔔 Моніторинг слів", "tl:monitor")],
        [_b("📅 Відкладені пости", "tl:sched"), _b("📊 Статистика чату", "mm:stats")],
        [_b("🔍 Мої парсинги", "cab:parses"), _b("🗂 Мої сесії", "mm:sess")],
        [_b("💳 Підписка", "go:buy"), _b("🤝 Реферали", "cab:ref")],
        [_b("🎟 Промокод", "cab:promo"), _b("❓ Допомога", "go:faq")],
    ])


def my_parses_text(uid, limit=5):
    rows = db.execute(
        "SELECT title, days, found, seen, ts FROM parse_log "
        "WHERE user_id=? ORDER BY id DESC LIMIT ?", (uid, limit)
    ).fetchall()
    if not rows:
        return "Парсингів поки немає."
    return "🔍 Ваші останні парсинги\n\n" + "\n".join(
        f"{fmt_date(ts)}: {title} · {period_text(days)} · "
        f"{found} юзернеймів із {seen} повідомлень"
        for title, days, found, seen, ts in rows
    )


@dp.message(Command("menu", "me", "cabinet"), PRIVATE)
async def cabinet(m: Message, state: FSMContext):
    await state.clear()
    touch_user(m.from_user)
    uid = m.from_user.id
    await m.answer(cabinet_text(uid), reply_markup=cabinet_kb(uid), parse_mode="HTML")


@dp.callback_query(F.data.startswith("cab:"))
async def cabinet_cb(cb: CallbackQuery, state: FSMContext):
    uid, chat_id = cb.from_user.id, cb.message.chat.id
    what = cb.data.split(":", 1)[1]
    back = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="⬅️ У кабінет", callback_data="cab:menu")
    ]])
    if what == "menu":
        await state.clear()
        touch_user(cb.from_user)
        try:
            await cb.message.edit_text(
                cabinet_text(uid), reply_markup=cabinet_kb(uid), parse_mode="HTML"
            )
        except Exception:
            pass
    elif what == "login":
        await begin_login(uid, chat_id, state)
    elif what == "logout":
        await cb.message.edit_text(
            "Вийти з акаунта? Сесію буде видалено, парсинг стане недоступним "
            "до нового входу.",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[[
                InlineKeyboardButton(text="Так, вийти", callback_data="cab:logout_yes"),
                InlineKeyboardButton(text="Ні", callback_data="cab:menu"),
            ]]),
        )
    elif what == "logout_yes":
        if uid in busy_users:
            return await cb.answer("Спочатку зупиніть парсинг", show_alert=True)
        await do_logout(uid)
        await cb.message.edit_text("Ви вийшли, сесію видалено.", reply_markup=back)
    elif what == "history":
        await bot.send_message(chat_id, history_text(uid))
    elif what == "parses":
        await bot.send_message(chat_id, my_parses_text(uid))
    elif what == "ref":
        await bot.send_message(
            chat_id, await ref_text(uid), disable_web_page_preview=True
        )
    elif what == "promo":
        await bot.send_message(
            chat_id,
            "Надішліть команду: /promo КОД\nПромокод діє на наступну покупку.",
        )
    await cb.answer()


@dp.callback_query(F.data.startswith("mm:"))
async def main_cb(cb: CallbackQuery):
    uid, chat_id = cb.from_user.id, cb.message.chat.id
    what = cb.data.split(":", 1)[1]
    back = InlineKeyboardMarkup(inline_keyboard=[[_b("⬅️ У меню", "cab:menu")]])
    if what == "chat":
        await bot.send_message(
            chat_id,
            "👥 Парсинг чатів\n\nНадішліть посилання на чат:\n"
            "• публічний: @username або t.me/назва\n"
            "• приватний: посилання-запрошення t.me/+...\n\n"
            "Період і фільтр адмінів оберете кнопками.",
            reply_markup=back,
        )
    elif what == "comm":
        await bot.send_message(
            chat_id,
            "💬 Парсинг коментарів\n\nНадішліть посилання на пост каналу, "
            "наприклад t.me/канал/123. Бот збере тих, хто коментує цей пост.\n"
            "Працює, якщо під постом увімкнені коментарі.",
            reply_markup=back,
        )
    elif what == "stats":
        if not await send_chat_stats(chat_id, uid):
            await bot.send_message(
                chat_id,
                "Статистики поки немає. Зробіть парсинг чату, і тут з'являться "
                "топ активних та години піку.",
                reply_markup=back,
            )
    elif what == "sess":
        _, enc = get_user(uid)
        if enc:
            text = ("🗂 Мої сесії\n\nВаш акаунт підключено. Парсинг іде від його "
                    "імені, сесія зберігається зашифрованою.")
            acc = [_b("🔄 Перепідключити", "cab:login"), _b("🚪 Вийти", "cab:logout")]
            text += "\n\nУ «👤 Мої чати» можна обрати чат зі свого акаунта."
            acc = [_b("👤 Мої чати", "pm:open")] + acc
        else:
            text = "🗂 Мої сесії\n\nВласний акаунт не підключено."
            if pool_available():
                text += (" Парсинг працює через готові акаунти бота; свій акаунт "
                         "потрібен для чатів, куди вони не можуть вступити.")
            acc = [_b("🔑 Увійти в акаунт", "cab:login")]
        await bot.send_message(
            chat_id, text,
            reply_markup=InlineKeyboardMarkup(
                inline_keyboard=[acc, [_b("⬅️ У меню", "cab:menu")]]
            ),
        )
    await cb.answer()


# ---------- оплата (Telegram Stars) ----------
@dp.message(Command("buy"), PRIVATE)
async def buy(m: Message):
    await send_tariffs(m.from_user, m.chat.id)


def tariff_rows(uid):
    return [
        [InlineKeyboardButton(
            text=f"📅 {SHORT_NAMES.get(key, f'{days} дн.')} · {days} дн. · "
                 f"{uah_for(uid, key)} грн",
            callback_data=f"plan:{key}",
        )]
        for key, (days, _) in PLANS.items()
        if key in SALE_PLANS
    ]


@dp.callback_query(F.data.startswith("plan:"))
async def plan_choose(cb: CallbackQuery):
    key = cb.data.split(":", 1)[1]
    if key not in SALE_PLANS:
        return await cb.answer("Невідомий тариф", show_alert=True)
    uid = cb.from_user.id
    rows = [[InlineKeyboardButton(
        text=f"⭐ Telegram Stars · {price_for(uid, key)} ⭐", callback_data=f"buy:{key}"
    )]]
    if MONO_ON:
        rows.append([InlineKeyboardButton(
            text=f"💳 Картка monobank · {uah_for(uid, key)} грн",
            callback_data=f"uah:{key}",
        )])
    rows.append([InlineKeyboardButton(text="⬅️ Назад", callback_data="go:buy")])
    await cb.message.answer(
        f"{PLAN_NAMES.get(key, str(PLANS[key][0]) + ' дн.')}\nОберіть спосіб оплати:",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=rows),
    )
    await cb.answer()


async def send_tariffs(user, chat_id):
    touch_user(user)
    uid = user.id
    pct = discount_for(uid)
    kb = InlineKeyboardMarkup(
        inline_keyboard=tariff_rows(uid) + [[_b("🧾 Історія оплат", "cab:history")]]
    )
    text = "Оберіть тариф:"
    if pct:
        text = f"🎁 Ваша знижка: {pct}%\n\n" + text
    nxt = next_loyalty(uid)
    if nxt:
        text += f"\n\nЩе {nxt[0]} оплат(и) до знижки {nxt[1]}%"
    await bot.send_message(chat_id, text, reply_markup=kb)


@dp.callback_query(F.data.startswith("buy:"))
async def buy_plan(cb: CallbackQuery):
    key = cb.data.split(":", 1)[1]
    if key not in SALE_PLANS:
        return await cb.answer("Невідомий тариф", show_alert=True)
    days = PLANS[key][0]
    price = price_for(cb.from_user.id, key)
    await bot.send_invoice(
        chat_id=cb.from_user.id,
        title=f"Підписка на {days} днів",
        description="Доступ до парсингу чатів та інструментів бота",
        payload=f"sub:{key}:{applied_promo(cb.from_user.id) or ''}",
        currency="XTR",
        provider_token="",
        prices=[LabeledPrice(label=f"{days} днів", amount=price)],
    )
    await cb.answer()


@dp.pre_checkout_query()
async def pre_checkout(q: PreCheckoutQuery):
    key, _ = parse_payload(q.invoice_payload)
    if is_banned(q.from_user.id):
        return await q.answer(ok=False, error_message="Доступ заборонено.")
    ok = key in SALE_PLANS and q.total_amount == price_for(q.from_user.id, key)
    await q.answer(
        ok=ok,
        error_message=None if ok else "Тариф змінився, повторіть /buy",
    )


def parse_payload(payload):
    parts = (payload or "").split(":")
    key = parts[1] if len(parts) > 1 else ""
    promo = parts[2] if len(parts) > 2 and parts[2] else None
    return key, promo


@dp.message(F.successful_payment)
async def paid(m: Message):
    p = m.successful_payment
    uid = m.from_user.id
    key, promo = parse_payload(p.invoice_payload)
    days = PLANS[key][0] if key in PLANS else 30
    touch_user(m.from_user)
    cur = db.execute(
        "INSERT OR IGNORE INTO payments(charge_id, user_id, stars, ts, plan) "
        "VALUES(?,?,?,?,?)",
        (p.telegram_payment_charge_id, uid, p.total_amount,
         int(time.time()), key),
    )
    db.commit()
    if not cur.rowcount:
        return  # этот платёж уже учтён
    new = extend_sub(uid, days)
    consume_promo(uid, promo)
    clear_offer(uid)
    await m.answer(f"✅ Сплачено. Підписка активна до {fmt_date(new)}.")
    note = f", промокод {promo}" if promo else ""
    await notify_admins(
        f"💰 {name_of(uid)} купив {days} днів за {p.total_amount} ⭐{note}"
    )
    await reward_referrer(uid)


@dp.message(Command("grant"), PRIVATE)
async def grant(m: Message, command: CommandObject):
    if m.from_user.id not in ADMIN_IDS:
        return
    try:
        uid, days = (int(x) for x in command.args.split())
    except Exception:
        return await m.answer("/grant <user_id> <днів>")
    new = extend_sub(uid, days)
    await m.answer(f"Підписка {uid} до {fmt_date(new)}")


# ---------- вход в аккаунт ----------
class Login(StatesGroup):
    phone = State()
    code = State()
    password = State()


async def drop_pending(uid):
    item = pending_logins.pop(uid, None)
    if item:
        try:
            await item[0].disconnect()
        except Exception:
            pass


@dp.message(Command("cancel"), PRIVATE)
async def cancel(m: Message, state: FSMContext):
    await drop_pending(m.from_user.id)
    await drop_pool_pending(m.from_user.id)
    await state.clear()
    await m.answer("Скасовано.")


LOGIN_TEXT = (
    "Вхід виконується у ваш акаунт, сесія зберігається на сервері "
    "в зашифрованому вигляді. Вийти й видалити її можна командою /logout "
    "(також можна завершити сеанс у Telegram: Налаштування → Пристрої).\n\n"
    "Надішліть номер у форматі +380XXXXXXXXX. Скасування: /cancel"
)


async def begin_login(uid, chat_id, state: FSMContext):
    await drop_pending(uid)
    await state.set_state(Login.phone)
    await bot.send_message(chat_id, LOGIN_TEXT)


@dp.message(Command("login"), PRIVATE)
async def login(m: Message, state: FSMContext):
    await begin_login(m.from_user.id, m.chat.id, state)


@dp.message(Login.phone)
async def got_phone(m: Message, state: FSMContext):
    phone = clean_phone(m.text)
    if not phone:
        return await m.answer(
            "Це не схоже на номер телефону. Надішліть номер у форматі "
            "+380XXXXXXXXX або /cancel."
        )
    client = TelegramClient(StringSession(), API_ID, API_HASH)
    await client.connect()
    try:
        sent = await client.send_code_request(phone)
    except PhoneNumberInvalidError:
        await client.disconnect()
        return await m.answer("Невірний номер. Спробуйте ще раз або /cancel.")
    except FloodWaitError as e:
        await client.disconnect()
        await state.clear()
        return await m.answer(f"Забагато спроб, зачекайте {e.seconds} сек.")
    except Exception as e:
        await client.disconnect()
        await state.clear()
        return await m.answer(f"Помилка: {e}")

    pending_logins[m.from_user.id] = (client, phone, sent.phone_code_hash)
    await state.set_state(Login.code)
    await m.answer(
        "Код надіслано в Telegram. Введіть його <b>через дефіси</b>, наприклад "
        "<code>1-2-3-4-5</code>: якщо надіслати код без роздільників, "
        "Telegram анулює його.",
        parse_mode="HTML",
    )


async def finish_login(m: Message, state: FSMContext, client):
    set_session(m.from_user.id, client.session.save())
    await client.disconnect()
    await restart_monitor(m.from_user.id)
    pending_logins.pop(m.from_user.id, None)
    await state.clear()
    await m.answer(
        "✅ Акаунт підключено. Тепер доступна команда /parse.\n"
        "Ваші чати можна обрати зі списку.",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=[[_b("👤 Мої чати", "pm:open")]]),
    )


@dp.message(Login.code)
async def got_code(m: Message, state: FSMContext):
    item = pending_logins.get(m.from_user.id)
    if not item:
        await state.clear()
        return await m.answer("Сесія входу застаріла. Почніть заново: /login")
    client, phone, code_hash = item
    code = re.sub(r"\D", "", m.text or "")
    try:
        await client.sign_in(phone, code, phone_code_hash=code_hash)
    except SessionPasswordNeededError:
        await state.set_state(Login.password)
        return await m.answer("Увімкнено двофакторний захист. Введіть пароль 2FA:")
    except PhoneCodeInvalidError:
        return await m.answer("Невірний код. Спробуйте ще раз.")
    except PhoneCodeExpiredError:
        await drop_pending(m.from_user.id)
        await state.clear()
        return await m.answer("Код закінчився. Почніть заново: /login")
    except Exception as e:
        await drop_pending(m.from_user.id)
        await state.clear()
        return await m.answer(f"Помилка: {e}")
    await finish_login(m, state, client)


@dp.message(Login.password)
async def got_password(m: Message, state: FSMContext):
    item = pending_logins.get(m.from_user.id)
    if not item:
        await state.clear()
        return await m.answer("Сесія входу застаріла. Почніть заново: /login")
    client = item[0]
    try:
        await client.sign_in(password=m.text)
    except PasswordHashInvalidError:
        return await m.answer("Невірний пароль. Спробуйте ще раз.")
    except Exception as e:
        await drop_pending(m.from_user.id)
        await state.clear()
        return await m.answer(f"Помилка: {e}")
    try:
        await m.delete()  # убираем пароль из чата
    except Exception:
        pass
    await finish_login(m, state, client)


async def do_logout(uid):
    await stop_monitor(uid)
    mon_set(uid, active=0)
    _, enc = get_user(uid)
    if enc:
        client = TelegramClient(
            StringSession(fernet.decrypt(enc).decode()), API_ID, API_HASH
        )
        await client.connect()
        try:
            await client.log_out()  # завершает сеанс на стороне Telegram
        except Exception:
            pass
        finally:
            await client.disconnect()
    set_session(uid, None)


@dp.message(Command("logout"), PRIVATE)
async def logout(m: Message):
    await do_logout(m.from_user.id)
    await m.answer("Ви вийшли, сесію видалено.")


# ---------- парсинг ----------
running = {}   # user_id -> asyncio.Task текущего парсинга
wizard = {}    # user_id -> {"target": ..., "days": ...} пока выбирают кнопками

LINK_RE = re.compile(r"^((https?://)?t\.me/\S+|@[A-Za-z0-9_]{4,})$")
DAY_CHOICES = [("7 днів", 7), ("30 днів", 30), ("90 днів", 90), ("Весь час", 0)]


def period_text(days):
    return "весь час" if days == 0 else f"{days} днів"


def cancel_kb():
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="⛔ Зупинити", callback_data="pcancel")
    ]])


async def check_access(uid, chat_id):
    """True, если можно парсить; иначе сам пишет пользователю причину."""
    mode = "sub"
    if not has_sub(uid):
        if trial_available(uid):
            mode = "trial"
        else:
            await bot.send_message(chat_id, "Потрібна підписка: /buy")
            return None
    if not get_user(uid)[1] and not pool_available():
        await bot.send_message(chat_id, "Спочатку увійдіть в акаунт: /login")
        return None
    if uid in busy_users:
        await bot.send_message(chat_id, "⚠️ У вас уже йде парсинг.")
        return None
    return mode


async def run_parse(chat_id, uid, args):
    mode = await check_access(uid, chat_id)
    if not mode:
        return
    trial = mode == "trial"
    # без свого акаунта або для чату з каталогу: готовий акаунт із пулу
    if getattr(args, "own", False):  # чат зі списку «Мої чати»: свій акаунт
        args.use_pool = False
    else:
        args.use_pool = bool(getattr(args, "dialog_id", None)) or not get_user(uid)[1]
    if trial:
        args.limit = min(args.limit or TRIAL_MESSAGES, TRIAL_MESSAGES)
    busy_users.add(uid)
    st = {"title": args.target, "seen": 0, "names": {}}
    log_id = db.execute(
        "INSERT INTO parse_log(user_id, target, title, days, ts) VALUES(?,?,?,?,?)",
        (uid, args.target, args.target, args.days, int(time.time())),
    ).lastrowid
    db.commit()
    if uid not in ADMIN_IDS:
        await notify_admins(
            f"🔍 {name_of(uid)} ({uid}) парсить: {args.target}\n"
            f"Період: {period_text(args.days)}"
            + (" (пробний)" if trial else "")
            + (" (готовий акаунт)" if args.use_pool else "")
        )
    status_msg = await bot.send_message(
        chat_id, "⏳ Чекаю черги…", reply_markup=cancel_kb()
    )

    async def progress(text):
        try:
            await status_msg.edit_text(text, reply_markup=cancel_kb())
        except Exception:
            pass

    async def job():
        async with sem:
            await progress("⏳ Запускаю…")
            await collect(uid, args, progress, st)

    task = asyncio.create_task(job())
    running[uid] = task
    stopped = False
    try:
        try:
            await task
        except asyncio.CancelledError:
            if not task.cancelled():
                raise
            stopped = True
        except FloodWaitError as e:
            return await status_msg.edit_text(
                f"Telegram просить зачекати {e.seconds} сек.", reply_markup=None
            )
        except Exception as e:
            if not isinstance(e, RuntimeError):  # RuntimeError: очікувані помилки
                logging.exception("Помилка парсингу")
                await notify_problem(
                    f"parse:{type(e).__name__}",
                    f"⚠️ Помилка парсингу у {name_of(uid)} ({uid}), "
                    f"чат {args.target}:\n{type(e).__name__}: {e}",
                )
            return await status_msg.edit_text(f"❌ {e}", reply_markup=None)
    finally:
        running.pop(uid, None)
        busy_users.discard(uid)

    title, seen, names = st["title"], st["seen"], list(st["names"])
    if trial:
        db.execute(
            "UPDATE users SET trial_used=1, trial_ts=? WHERE user_id=?",
            (int(time.time()), uid),
        )
    db.execute(
        "UPDATE parse_log SET title=?, seen=?, found=? WHERE id=?",
        (title, seen, len(names), log_id),
    )
    db.commit()

    # статистика чату для кнопки «📊»
    cs = st.get("chat_stats")
    kb = None
    if cs and cs["total"]:
        last_stats[uid] = {
            "title": title,
            "period": ("коментарі до поста" if parse_post_link(args.target)
                       else period_text(args.days)),
            "total": cs["total"],
            "hours": cs["hours"],
            "ranked": sorted(
                ((n, c) for c, n in cs["users"].values()), key=lambda x: -x[1]
            ),
        }
        kb = STATS_KB

    head = "⛔ Зупинено. " if stopped else ""
    noname = st.get("noname", {})
    if not names and not noname:
        return await status_msg.edit_text(
            f"{head}Чат: {title}\nПереглянуто: {seen}. Людей не знайдено.",
            reply_markup=kb,
        )

    files = [
        BufferedInputFile(text.encode("utf-8"), f"{kind}_{sanitize_filename(title)}.txt")
        for kind, text in result_files(st)
    ]
    note = "\n(частковий результат, парсинг зупинено)" if stopped else ""
    if trial:
        note += (f"\n\n🎁 Пробний парсинг: перші {TRIAL_MESSAGES} повідомлень. "
                 "Повний доступ: /buy")
    for file in files[:-1]:
        await bot.send_document(chat_id, file)
    await bot.send_document(  # підпис і кнопки під останнім файлом
        chat_id, files[-1],
        caption=(f"Чат: {title}\nПереглянуто: {seen}\n"
                 f"З тегом: {len(names)}\nБез тега: {len(noname)}{note}"),
        reply_markup=kb,
    )
    await status_msg.edit_text(
        "⛔ Зупинено" if stopped else "✅ Готово", reply_markup=None
    )


@dp.callback_query(F.data == "pcancel")
async def parse_cancel(cb: CallbackQuery):
    task = running.get(cb.from_user.id)
    if not task or task.done():
        return await cb.answer("Парсинг уже завершено")
    task.cancel()
    await cb.answer("Зупиняю…")


async def start_wizard(m: Message, target):
    uid = m.from_user.id
    if parse_post_link(target):
        # пост: період не потрібен, збираємо всі коментарі одразу
        args = argparse.Namespace(
            target=target, days=0, limit=0, keep_admins=True, keep_bots=False
        )
        return await run_parse(m.chat.id, uid, args)
    if not await check_access(uid, m.chat.id):
        return
    wizard[uid] = {"target": target}
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=t, callback_data=f"pd:{d}")
         for t, d in DAY_CHOICES[:2]],
        [InlineKeyboardButton(text=t, callback_data=f"pd:{d}")
         for t, d in DAY_CHOICES[2:]],
        [InlineKeyboardButton(text="✖️ Скасувати", callback_data="pw:x")],
    ])
    await m.answer(
        f"Чат: {target}\n\nЗа який період зібрати юзернейми?",
        reply_markup=kb, disable_web_page_preview=True,
    )


@dp.callback_query(F.data.startswith("pd:"))
async def wizard_days(cb: CallbackQuery):
    w = wizard.get(cb.from_user.id)
    if not w:
        return await cb.answer("Надішліть посилання на чат заново", show_alert=True)
    w["days"] = int(cb.data.split(":", 1)[1])
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Так, прибрати", callback_data="pa:1"),
         InlineKeyboardButton(text="Ні, залишити", callback_data="pa:0")],
        [InlineKeyboardButton(text="✖️ Скасувати", callback_data="pw:x")],
    ])
    await cb.message.edit_text(
        f"Чат: {w['target']}\nПеріод: {period_text(w['days'])}\n\n"
        "Прибрати адмінів чату зі списку?",
        reply_markup=kb, disable_web_page_preview=True,
    )
    await cb.answer()


@dp.callback_query(F.data.startswith("pa:"))
async def wizard_admins(cb: CallbackQuery):
    uid = cb.from_user.id
    w = wizard.pop(uid, None)
    if not w or "days" not in w:
        return await cb.answer("Надішліть посилання на чат заново", show_alert=True)
    remove_admins = cb.data == "pa:1"
    args = argparse.Namespace(
        target=w["target"], days=w["days"], limit=0,
        keep_admins=not remove_admins, keep_bots=False,
    )
    await cb.message.edit_text(
        f"Чат: {w['target']}\nПеріод: {period_text(w['days'])}\n"
        f"Адміни: {'прибираємо' if remove_admins else 'залишаємо'}",
        reply_markup=None, disable_web_page_preview=True,
    )
    await cb.answer()
    await run_parse(cb.message.chat.id, uid, args)


@dp.callback_query(F.data == "pw:x")
async def wizard_cancel(cb: CallbackQuery):
    wizard.pop(cb.from_user.id, None)
    await cb.message.edit_text("Скасовано.", reply_markup=None)
    await cb.answer()


@dp.message(Command("parse"), PRIVATE)
async def parse(m: Message, command: CommandObject):
    raw = (command.args or "").strip()
    if not raw:
        return await m.answer(
            "Надішліть посилання на чат (t.me/…) або @username, "
            "і я запитаю налаштування кнопками."
        )
    # только ссылка — спрашиваем кнопками; с ключами — запускаем сразу
    if " " not in raw:
        return await start_wizard(m, raw)
    try:
        args = build_parser().parse_args(shlex.split(raw))
    except ValueError as e:
        return await m.answer(f"❌ {e}\n\n{HELP}", parse_mode="HTML")
    await run_parse(m.chat.id, m.from_user.id, args)


@dp.message(PRIVATE, StateFilter(None), F.text.regexp(LINK_RE))
async def link_sent(m: Message):
    await start_wizard(m, m.text.strip())


# ---------- общие помощники ----------
def touch_user(u):
    """Создаёт запись пользователя и запоминает его username."""
    db.execute(
        "INSERT OR IGNORE INTO users(user_id, created_ts) VALUES(?,?)",
        (u.id, int(time.time())),
    )
    db.execute("UPDATE users SET uname=? WHERE user_id=?", (u.username, u.id))
    db.commit()


def name_of(uid):
    row = db.execute("SELECT uname FROM users WHERE user_id=?", (uid,)).fetchone()
    return f"@{row[0]}" if row and row[0] else f"id {uid}"


def is_admin(m: Message):
    return m.from_user.id in ADMIN_IDS


async def notify_admins(text):
    for admin in ADMIN_IDS:
        try:
            await bot.send_message(admin, text)
        except Exception as e:
            logging.warning("Не вдалося повідомити адміна %s: %s", admin, e)


async def reward_referrer(uid):
    """+REF_DAYS дней пригласившему, один раз за каждого приглашённого."""
    row = db.execute(
        "SELECT referrer, ref_rewarded FROM users WHERE user_id=?", (uid,)
    ).fetchone()
    if not row or not row[0] or row[1]:
        return
    referrer = row[0]
    db.execute("UPDATE users SET ref_rewarded=1 WHERE user_id=?", (uid,))
    db.commit()
    new = extend_sub(referrer, REF_DAYS)
    try:
        await bot.send_message(
            referrer,
            f"🎉 Ваш запрошений оплатив підписку! "
            f"Вам +{REF_DAYS} днів, підписка до {fmt_date(new)}.",
        )
    except Exception:
        pass


def plan_name(plan):
    return f"{PLANS[plan][0]} днів" if plan in PLANS else "—"


def payment_lines(uid, limit=15):
    rows = [
        (ts, f"{plan_name(plan)} — {stars} ⭐")
        for ts, stars, plan in db.execute(
            "SELECT ts, stars, plan FROM payments WHERE user_id=?", (uid,)
        )
    ] + [
        (ts, f"{plan_name(plan)} — {uah} грн")
        for ts, uah, plan in db.execute(
            "SELECT ts, uah, plan FROM uah_payments "
            "WHERE user_id=? AND status='approved'", (uid,)
        )
    ]
    rows.sort(reverse=True)
    return [f"{fmt_date(ts)}: {text}" for ts, text in rows[:limit]]


_bot_username = None


async def bot_username():
    global _bot_username
    if _bot_username is None:
        _bot_username = (await bot.get_me()).username
    return _bot_username


# ---------- для покупателей ----------
def history_text(uid):
    until, _ = get_user(uid)
    lines = payment_lines(uid)
    text = "🧾 Ваші оплати:\n" + ("\n".join(lines) if lines else "поки немає")
    if uid in ADMIN_IDS:
        text += "\n\nПідписка: безліміт (адмін)"
    else:
        sub = f"до {fmt_date(until)}" if until > time.time() else "немає"
        text += f"\n\nПідписка: {sub}"
    text += f"\nВаша знижка: {discount_for(uid)}%"
    nxt = next_loyalty(uid)
    if nxt:
        text += f"\nЩе {nxt[0]} оплат(и) до знижки {nxt[1]}%"
    return text


@dp.message(Command("history"), PRIVATE)
async def history(m: Message):
    touch_user(m.from_user)
    await m.answer(history_text(m.from_user.id))


async def ref_text(uid):
    link = f"https://t.me/{await bot_username()}?start=ref{uid}"
    invited = db.execute(
        "SELECT COUNT(*) FROM users WHERE referrer=?", (uid,)
    ).fetchone()[0]
    paid_n = db.execute(
        "SELECT COUNT(*) FROM users WHERE referrer=? AND ref_rewarded=1", (uid,)
    ).fetchone()[0]
    return (
        f"🔗 Ваше посилання:\n{link}\n\n"
        f"За кожного запрошеного, хто оплатить підписку, "
        f"ви отримаєте +{REF_DAYS} днів.\n\n"
        f"Запрошено: {invited}\nСплатили: {paid_n}"
    )


@dp.message(Command("ref"), PRIVATE)
async def ref(m: Message):
    touch_user(m.from_user)
    await m.answer(await ref_text(m.from_user.id), disable_web_page_preview=True)


@dp.message(Command("promo"), PRIVATE)
async def promo(m: Message, command: CommandObject):
    uid = m.from_user.id
    touch_user(m.from_user)
    code = (command.args or "").strip().upper()
    if not code:
        return await m.answer("Використання: /promo КОД")
    pct = promo_valid(code, uid)
    if not pct:
        return await m.answer("Промокод недійсний, закінчився або вже використаний.")
    db.execute("UPDATE users SET promo=? WHERE user_id=?", (code, uid))
    db.commit()
    text = f"✅ Промокод {code} активовано: −{pct}% на наступну покупку. /buy"
    base = base_discount(uid)
    if base >= pct:
        text += (f"\nЗараз у вас уже є знижка {base}%, вона більша, "
                 "тому промокод поки не застосовується.")
    await m.answer(text)


# ---------- для админов ----------
ADMIN_HELP = (
    "Команди адміна:\n"
    "/stats: дохід і статистика\n"
    "/report: зведення за 24 години (щоранку приходить сама)\n"
    "/top: топ-10 покупців\n"
    "/user <id або @username>: усе про користувача\n"
    "/parses [id або @username]: хто і що парсив\n"
    "/backup: надіслати копію бази зараз (автоматично раз на добу)\n"
    "/grant <id> <днів>: видати підписку\n"
    "/newpromo КОД ВІДСОТОК [ЛІМІТ] [ДНІВ]: створити промокод\n"
    "   (ЛІМІТ 0 = без ліміту, ДНІВ 0 = безстроково)\n"
    "/promos: список промокодів\n"
    "/ban <id або @username> [причина]: заблокувати користувача\n"
    "/unban <id або @username>: розблокувати\n"
    "/banned: список заблокованих\n"
    "/reply <id> <текст>: відповісти на звернення в підтримку\n"
    "/pool: список готових акаунтів\n"
    "/pooladd: додати акаунт у пул (вхід прямо в боті)\n"
    "/pooldel <id>: видалити акаунт із пулу\n"
    "/monitors: хто зараз користується моніторингом слів\n"
    "/delpromo КОД: видалити промокод"
)


@dp.message(Command("admin"), PRIVATE)
async def admin_help(m: Message):
    if is_admin(m):
        await m.answer(ADMIN_HELP)


@dp.message(Command("stats"), PRIVATE)
async def stats(m: Message):
    if not is_admin(m):
        return
    now = time.time()
    day0 = datetime.now().replace(
        hour=0, minute=0, second=0, microsecond=0
    ).timestamp()
    lines = ["📊 Статистика\n"]
    for title, since in (("Сьогодні", day0), ("7 днів", now - 7 * 86400),
                         ("30 днів", now - 30 * 86400), ("Весь час", 0)):
        stars, n1 = db.execute(
            "SELECT COALESCE(SUM(stars),0), COUNT(*) FROM payments WHERE ts>=?",
            (since,),
        ).fetchone()
        uah, n2 = db.execute(
            "SELECT COALESCE(SUM(uah),0), COUNT(*) FROM uah_payments "
            "WHERE status='approved' AND ts>=?", (since,),
        ).fetchone()
        total = round(stars * STAR_UAH) + uah
        lines.append(
            f"{title}: {stars} ⭐ + {uah} грн (≈{total} грн), оплат: {n1 + n2}"
        )

    buyers = db.execute(
        "SELECT COUNT(*) FROM (SELECT user_id FROM payments UNION "
        "SELECT user_id FROM uah_payments WHERE status='approved')"
    ).fetchone()[0]
    active = db.execute(
        "SELECT COUNT(*) FROM users WHERE sub_until>?", (int(now),)
    ).fetchone()[0]
    users_n = db.execute("SELECT COUNT(*) FROM users").fetchone()[0]
    pending = db.execute(
        "SELECT COUNT(*) FROM uah_payments WHERE status='pending'"
    ).fetchone()[0]

    counts = {}
    for (plan,) in db.execute(
        "SELECT plan FROM payments UNION ALL "
        "SELECT plan FROM uah_payments WHERE status='approved'"
    ):
        if plan in PLANS:
            counts[plan] = counts.get(plan, 0) + 1
    popular = max(counts, key=counts.get) if counts else None

    lines += [
        "",
        f"Користувачів: {users_n}",
        f"Покупців: {buyers}",
        f"Активних підписок: {active}",
        f"Популярний тариф: {plan_name(popular)}"
        + (f" ({counts[popular]} покупок)" if popular else ""),
        f"Замовлень у грн чекають перевірки: {pending}",
        "",
        f"⭐ перераховано в грн за курсом {STAR_UAH} (STAR_UAH у .env).",
    ]
    await m.answer("\n".join(lines))


@dp.message(Command("top"), PRIVATE)
async def top(m: Message):
    if not is_admin(m):
        return
    totals = {}
    for uid, s in db.execute(
        "SELECT user_id, SUM(stars) FROM payments GROUP BY user_id"
    ):
        totals.setdefault(uid, [0, 0])[0] = s or 0
    for uid, u in db.execute(
        "SELECT user_id, SUM(uah) FROM uah_payments "
        "WHERE status='approved' GROUP BY user_id"
    ):
        totals.setdefault(uid, [0, 0])[1] = u or 0
    if not totals:
        return await m.answer("Оплат поки немає.")
    ranked = sorted(
        totals.items(), key=lambda kv: kv[1][0] * STAR_UAH + kv[1][1], reverse=True
    )[:10]
    lines = ["🏆 Топ-10 покупців\n"]
    for i, (uid, (s, u)) in enumerate(ranked, 1):
        lines.append(
            f"{i}. {name_of(uid)} ({uid}): {s} ⭐ + {u} грн "
            f"(≈{round(s * STAR_UAH) + u} грн), оплат: {paid_count(uid)}, "
            f"знижка {discount_for(uid)}%"
        )
    await m.answer("\n".join(lines))


@dp.message(Command("user"), PRIVATE)
async def user_info(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    arg = (command.args or "").strip()
    if not arg:
        return await m.answer("/user <id або @username>")
    if arg.lstrip("-").isdigit():
        uid = int(arg)
    else:
        row = db.execute(
            "SELECT user_id FROM users WHERE LOWER(uname)=?",
            (arg.lstrip("@").lower(),),
        ).fetchone()
        if not row:
            return await m.answer("Користувача не знайдено в базі.")
        uid = row[0]

    row = db.execute(
        "SELECT sub_until, session, referrer, promo FROM users WHERE user_id=?",
        (uid,),
    ).fetchone()
    if not row:
        return await m.answer("Користувача не знайдено в базі.")
    until, session, referrer, promo_code = row
    invited = db.execute(
        "SELECT COUNT(*) FROM users WHERE referrer=?", (uid,)
    ).fetchone()[0]
    sub = f"до {fmt_date(until)}" if until and until > time.time() else "немає"
    lines = [
        f"👤 {name_of(uid)} ({uid})",
        f"Підписка: {sub}",
        f"Акаунт: {'підключено' if session else 'не підключено'}",
        f"Оплат: {paid_count(uid)}",
        f"Знижка: {discount_for(uid)}%",
        f"Активний промокод: {promo_code or 'немає'}",
        f"Запросив його: {name_of(referrer) if referrer else 'ніхто'}",
        f"Запросив сам: {invited}",
        "",
        "Оплати:",
    ]
    lines += payment_lines(uid) or ["немає"]
    await m.answer("\n".join(lines))


@dp.message(Command("parses"), PRIVATE)
async def parses(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    arg = (command.args or "").strip()
    where, params = "", ()
    if arg:
        if arg.lstrip("-").isdigit():
            uid = int(arg)
        else:
            row = db.execute(
                "SELECT user_id FROM users WHERE LOWER(uname)=?",
                (arg.lstrip("@").lower(),),
            ).fetchone()
            if not row:
                return await m.answer("Користувача не знайдено в базі.")
            uid = row[0]
        where, params = "WHERE user_id=?", (uid,)
    rows = db.execute(
        "SELECT user_id, target, title, days, seen, found, ts FROM parse_log "
        f"{where} ORDER BY id DESC LIMIT 25", params
    ).fetchall()
    if not rows:
        return await m.answer("Парсингів поки немає.")
    lines = ["🔍 Останні парсинги\n"]
    for uid, target, title, days, seen, found, ts in rows:
        when = datetime.fromtimestamp(ts, timezone.utc).strftime("%d.%m %H:%M")
        lines.append(
            f"{when} UTC | {name_of(uid)} | {target} ({title}) | "
            f"{period_text(days)} | знайдено {found} з {seen}"
        )
    await m.answer("\n".join(lines), disable_web_page_preview=True)


@dp.message(Command("backup"), PRIVATE)
async def backup(m: Message):
    if not is_admin(m):
        return
    await send_backup(
        [m.chat.id],
        "Копія бази. Без ENCRYPT_KEY сесії в ній не розшифрувати. "
        "Нікому не пересилайте.",
    )


@dp.message(Command("newpromo"), PRIVATE)
async def new_promo(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    try:
        parts = (command.args or "").split()
        code = parts[0].upper()
        pct = int(parts[1])
        uses = int(parts[2]) if len(parts) > 2 else 0
        days = int(parts[3]) if len(parts) > 3 else 0
        if not 1 <= pct <= 90:
            raise ValueError
    except (IndexError, ValueError):
        return await m.answer(
            "/newpromo КОД ВІДСОТОК [ЛІМІТ] [ДНІВ]\n"
            "Наприклад: /newpromo SALE20 20 50 14\n"
            "(20%, 50 активацій, діє 14 днів; 0 = без обмеження)"
        )
    until = int(time.time()) + days * 86400 if days > 0 else None
    db.execute(
        "INSERT OR REPLACE INTO promos(code, pct, uses_left, until) VALUES(?,?,?,?)",
        (code, pct, uses if uses > 0 else None, until),
    )
    db.commit()
    await m.answer(
        f"✅ Промокод {code}: −{pct}%, "
        f"активацій: {uses if uses > 0 else 'без ліміту'}, "
        f"діє: {('до ' + fmt_date(until)) if until else 'безстроково'}"
    )


@dp.message(Command("promos"), PRIVATE)
async def list_promos(m: Message):
    if not is_admin(m):
        return
    rows = db.execute(
        "SELECT p.code, p.pct, p.uses_left, p.until, "
        "(SELECT COUNT(*) FROM promo_uses u WHERE u.code=p.code) "
        "FROM promos p ORDER BY p.code"
    ).fetchall()
    if not rows:
        return await m.answer("Промокодів немає. Створити: /newpromo")
    lines = ["🎟 Промокоди\n"]
    for code, pct, left, until, used in rows:
        left_s = "∞" if left is None else left
        until_s = fmt_date(until) if until else "безстроково"
        expired = " (закінчився)" if until and until < time.time() else ""
        lines.append(
            f"{code}: −{pct}%, використано {used} раз, залишилось {left_s}, "
            f"до {until_s}{expired}"
        )
    await m.answer("\n".join(lines))


@dp.message(Command("delpromo"), PRIVATE)
async def del_promo(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    code = (command.args or "").strip().upper()
    cur = db.execute("DELETE FROM promos WHERE code=?", (code,))
    db.commit()
    await m.answer("Видалено." if cur.rowcount else "Такого промокоду немає.")


@dp.message(Command("pool"), PRIVATE)
async def pool_list(m: Message):
    if not is_admin(m):
        return
    rows = db.execute(
        "SELECT id, label, status, cooldown_until, uses FROM pool_accounts"
    ).fetchall()
    if not rows:
        return await m.answer("Пул порожній. Додайте акаунт: /pooladd")
    now = time.time()
    lines = ["🗂 Пул акаунтів\n"]
    for pid, label, st, cd, uses in rows:
        if st == "dead":
            state = "❌ недоступний"
        elif cd > now:
            state = f"⏸ пауза ще {int(cd - now)} с"
        else:
            state = "✅ готовий"
        busy = ", зараз парсить" if pid in pool_busy else ""
        lines.append(f"#{pid} {label}: {state}{busy}, використань: {uses}")
    await m.answer("\n".join(lines))


@dp.message(Command("pooldel"), PRIVATE)
async def pool_del(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    arg = (command.args or "").strip()
    if not arg.isdigit():
        return await m.answer("/pooldel <id>")
    cur = db.execute("DELETE FROM pool_accounts WHERE id=?", (int(arg),))
    db.commit()
    pool_chat_cache["ts"] = 0  # список чатів каталогу треба перебудувати
    await m.answer("Видалено." if cur.rowcount else "Такого акаунта немає.")


# ---------- додавання акаунта в пул (лише адмін, прямо в боті) ----------
class PoolAdd(StatesGroup):
    label = State()
    proxy = State()
    phone = State()
    code = State()
    password = State()


pending_pool = {}  # admin_id -> {"client", "phone", "hash", "label", "proxy"}
NOCMD = ~F.text.startswith("/")


def clean_phone(text):
    """+380XXXXXXXXX або None, якщо це не схоже на номер телефону."""
    digits = re.sub(r"[\s\-()]", "", (text or "").strip())
    if re.fullmatch(r"\+?\d{9,15}", digits):
        return digits if digits.startswith("+") else "+" + digits
    return None


def valid_proxy(s):
    try:
        u = urlparse(s)
        return u.scheme in ("socks5", "socks4", "http") and bool(u.hostname) and bool(u.port)
    except ValueError:
        return False


async def drop_pool_pending(uid):
    item = pending_pool.pop(uid, None)
    if item:
        try:
            await item["client"].disconnect()
        except Exception:
            pass


async def finish_pool_add(m: Message, state: FSMContext, item):
    client = item["client"]
    me = await client.get_me()
    session = client.session.save()
    cur = db.execute(
        "INSERT INTO pool_accounts(label, session, proxy) VALUES(?,?,?)",
        (item["label"], fernet.encrypt(session.encode()),
         fernet.encrypt(item["proxy"].encode()).decode() if item["proxy"] else None),
    )
    db.commit()
    await client.disconnect()
    pending_pool.pop(m.from_user.id, None)
    await state.clear()
    pool_chat_cache["ts"] = 0  # новий акаунт: список чатів каталогу оновиться
    await m.answer(
        f"✅ Додано в пул: #{cur.lastrowid} {item['label']} "
        f"({me.first_name}, id {me.id}). Перевірка: /pool"
    )


@dp.message(Command("pooladd"), PRIVATE)
async def pool_add(m: Message, state: FSMContext):
    if not is_admin(m):
        return
    await drop_pool_pending(m.from_user.id)
    await state.set_state(PoolAdd.label)
    await m.answer(
        "Додавання акаунта в пул.\n\nВведіть назву акаунта (для вас). "
        "Скасування: /cancel"
    )


@dp.message(PoolAdd.label, F.text, NOCMD)
async def pool_add_label(m: Message, state: FSMContext):
    await state.update_data(label=m.text.strip()[:40] or "account")
    await state.set_state(PoolAdd.proxy)
    await m.answer(
        "Проксі у форматі socks5://user:pass@host:port або «-», якщо без проксі.\n"
        "Для кожного акаунта краще свій постійний проксі."
    )


@dp.message(PoolAdd.proxy, F.text, NOCMD)
async def pool_add_proxy(m: Message, state: FSMContext):
    raw = m.text.strip()
    proxy = None
    if raw != "-":
        if not valid_proxy(raw):
            return await m.answer(
                "Невірний формат. Приклад: socks5://user:pass@1.2.3.4:1080 "
                "або «-» без проксі."
            )
        proxy = raw
        try:
            await m.delete()  # у повідомленні можуть бути логін і пароль проксі
        except Exception:
            pass
    await state.update_data(proxy=proxy)
    await state.set_state(PoolAdd.phone)
    await m.answer("Номер телефону акаунта у форматі +380XXXXXXXXX:")


@dp.message(PoolAdd.phone, F.text, NOCMD)
async def pool_add_phone(m: Message, state: FSMContext):
    data = await state.get_data()
    phone = clean_phone(m.text)
    if not phone:
        return await m.answer(
            "Це не схоже на номер телефону. Потрібен номер акаунта у форматі "
            "+380XXXXXXXXX (не юзернейм). Спробуйте ще раз або /cancel."
        )
    client = TelegramClient(
        StringSession(), API_ID, API_HASH, proxy=parse_proxy(data.get("proxy"))
    )
    try:
        await client.connect()
        sent = await client.send_code_request(phone)
    except PhoneNumberInvalidError:
        await client.disconnect()
        return await m.answer("Невірний номер. Спробуйте ще раз або /cancel.")
    except FloodWaitError as e:
        await client.disconnect()
        await state.clear()
        return await m.answer(f"Забагато спроб, зачекайте {e.seconds} сек.")
    except Exception as e:
        await client.disconnect()
        await state.clear()
        return await m.answer(f"Помилка (перевірте проксі): {e}")
    pending_pool[m.from_user.id] = {
        "client": client, "phone": phone, "hash": sent.phone_code_hash,
        "label": data.get("label", "account"), "proxy": data.get("proxy"),
    }
    await state.set_state(PoolAdd.code)
    await m.answer(
        "Код надіслано в Telegram цього акаунта. Введіть його <b>через дефіси</b>, "
        "наприклад <code>1-2-3-4-5</code>.",
        parse_mode="HTML",
    )


@dp.message(PoolAdd.code, F.text, NOCMD)
async def pool_add_code(m: Message, state: FSMContext):
    item = pending_pool.get(m.from_user.id)
    if not item:
        await state.clear()
        return await m.answer("Сесія застаріла. Почніть заново: /pooladd")
    code = re.sub(r"\D", "", m.text or "")
    try:
        await item["client"].sign_in(
            item["phone"], code, phone_code_hash=item["hash"]
        )
    except SessionPasswordNeededError:
        await state.set_state(PoolAdd.password)
        return await m.answer("Увімкнено двофакторний захист. Введіть пароль 2FA:")
    except PhoneCodeInvalidError:
        return await m.answer("Невірний код. Спробуйте ще раз.")
    except PhoneCodeExpiredError:
        await drop_pool_pending(m.from_user.id)
        await state.clear()
        return await m.answer("Код закінчився. Почніть заново: /pooladd")
    except Exception as e:
        await drop_pool_pending(m.from_user.id)
        await state.clear()
        return await m.answer(f"Помилка: {e}")
    await finish_pool_add(m, state, item)


@dp.message(PoolAdd.password, F.text, NOCMD)
async def pool_add_password(m: Message, state: FSMContext):
    item = pending_pool.get(m.from_user.id)
    if not item:
        await state.clear()
        return await m.answer("Сесія застаріла. Почніть заново: /pooladd")
    try:
        await item["client"].sign_in(password=m.text)
    except PasswordHashInvalidError:
        return await m.answer("Невірний пароль. Спробуйте ще раз.")
    except Exception as e:
        await drop_pool_pending(m.from_user.id)
        await state.clear()
        return await m.answer(f"Помилка: {e}")
    try:
        await m.delete()  # прибираємо пароль із чату
    except Exception:
        pass
    await finish_pool_add(m, state, item)


# ---------- інструменти: пошук чатів, аналітика, аудит, відкладені пости ----------
class Tool(StatesGroup):
    search = State()
    analytics = State()
    audit = State()
    sched_text = State()
    sched_time = State()
    sched_confirm = State()
    mon_words = State()


tool_busy = set()   # user_id, у кого зараз іде інструмент
tool_pending = {}   # user_id -> дані для кнопок після введення (пошук, аналітика)
sched_chats = {}    # user_id -> {"ts": ..., "items": [(id, назва, іконка)]}
AUDIT_MAX = 10000   # скільки учасників максимум перевіряємо
SCHED_PER_PAGE = 8
SCHED_TTL = 300     # секунд, поки список чатів вважається свіжим


def fmt_num(n):
    return f"{int(n):,}".replace(",", " ")


def back_kb():
    return InlineKeyboardMarkup(inline_keyboard=[[_b("⬅️ У меню", "cab:menu")]])


async def safe_edit(msg, text, **kw):
    try:
        await msg.edit_text(text, **kw)
    except Exception:
        pass


def tool_target(text):
    """@username або посилання на чат/канал; для посилання на пост бере канал."""
    t = (text or "").strip()
    if not LINK_RE.match(t):
        return None
    post = parse_post_link(t)
    if post:
        return ("@" + post[0]) if isinstance(post[0], str) else None
    return t


@asynccontextmanager
async def tool_client(uid, allow_pool=True):
    """Клієнт Telethon: власний акаунт користувача, а без нього (якщо allow_pool)
    акаунт із пулу. Помилки пулу обробляє так само, як парсинг."""
    shared = monitor_clients.get(uid)
    if shared is not None:  # одна сесія = одне з'єднання, тож беремо відкритий клієнт
        yield shared
        return
    pool_id, proxy = None, None
    _, enc = get_user(uid)
    if not enc:
        if not allow_pool:
            raise RuntimeError("Спочатку увійдіть у свій акаунт: /login")
        row = pool_pick()
        if not row:
            raise RuntimeError(
                "Усі готові акаунти зараз зайняті, спробуйте за кілька хвилин."
            )
        pool_id, enc, proxy = row
    client = TelegramClient(
        StringSession(fernet.decrypt(enc).decode()),
        API_ID, API_HASH, flood_sleep_threshold=60, proxy=parse_proxy(proxy),
    )
    if pool_id:
        pool_busy.add(pool_id)
        db.execute(
            "UPDATE pool_accounts SET last_used=?, uses=uses+1 WHERE id=?",
            (int(time.time()), pool_id),
        )
        db.commit()
    try:
        await client.connect()
        if not await client.is_user_authorized():
            if pool_id:
                pool_mark(pool_id, "dead")
                await notify_problem(
                    f"pool{pool_id}", f"⚠️ Пул: акаунт #{pool_id} розлогінено."
                )
                raise RuntimeError("Готовий акаунт тимчасово недоступний, спробуйте ще раз.")
            set_session(uid, None)
            raise RuntimeError("Сесія недійсна. Увійдіть заново: /login")
        yield client
    except FloodWaitError as e:
        if pool_id:
            pool_mark(pool_id, "cooldown", e.seconds)
        raise
    except (AuthKeyUnregisteredError, UserDeactivatedBanError, PhoneNumberBannedError):
        if pool_id:
            pool_mark(pool_id, "dead")
            await notify_problem(
                f"pool{pool_id}", f"🚫 Пул: акаунт #{pool_id} заблоковано або відкликано."
            )
            raise RuntimeError("Готовий акаунт тимчасово недоступний, спробуйте ще раз.")
        set_session(uid, None)
        raise RuntimeError("Сесія недійсна. Увійдіть заново: /login")
    finally:
        pool_busy.discard(pool_id)
        await client.disconnect()


async def tool_access(uid, chat_id, need_session=False):
    """Підписка + акаунт (свій або готовий з пулу). Сам пише причину відмови."""
    if not has_sub(uid):
        await bot.send_message(chat_id, "Ця функція доступна за підпискою: /buy")
        return False
    if not get_user(uid)[1] and (need_session or not pool_available()):
        await bot.send_message(chat_id, "Спочатку увійдіть в акаунт: /login")
        return False
    return True


async def run_guarded(chat_id, uid, work):
    """Один інструмент на користувача за раз; помилки показує в чаті."""
    if uid in busy_users or uid in tool_busy:
        return await bot.send_message(
            chat_id, "⚠️ У вас уже йде операція. Дочекайтесь завершення."
        )
    tool_busy.add(uid)
    status_msg = await bot.send_message(chat_id, "⏳ Виконую…")
    try:
        async with sem:
            await work(status_msg)
    except FloodWaitError as e:
        await safe_edit(status_msg, f"Telegram просить зачекати {e.seconds} сек.")
    except RuntimeError as e:
        await safe_edit(status_msg, f"❌ {e}")
    except RPCError as e:
        await safe_edit(status_msg, f"❌ Telegram відхилив запит: {type(e).__name__}")
    except Exception as e:
        logging.exception("Помилка інструмента")
        await notify_problem(
            f"tool:{type(e).__name__}",
            f"⚠️ Помилка інструмента у {name_of(uid)} ({uid}): {type(e).__name__}: {e}",
        )
        await safe_edit(status_msg, "❌ Сталася помилка. Спробуйте пізніше.")
    finally:
        tool_busy.discard(uid)


# ----- пошук чатів за словами -----
async def search_work(status, chat_id, uid, queries, kind):
    found = {}
    async with tool_client(uid) as client:
        for i, q in enumerate(queries, 1):
            await safe_edit(status, f"⏳ Шукаю «{q}» ({i}/{len(queries)})")
            try:
                res = await client(SearchRequest(q=q, limit=100))
            except FloodWaitError:
                raise
            except RPCError:
                continue
            for ch in res.chats:
                if not getattr(ch, "username", None):
                    continue  # лише публічні, у яких є посилання
                is_channel = bool(getattr(ch, "broadcast", False))
                if kind == "g" and is_channel:
                    continue
                if kind == "c" and not is_channel:
                    continue
                found.setdefault(ch.id, ch)
            await asyncio.sleep(1)
    if not found:
        return await safe_edit(status, "Нічого не знайдено. Спробуйте інші слова.")
    items = sorted(
        found.values(), key=lambda c: -(getattr(c, "participants_count", None) or 0)
    )
    lines = [f"🔎 <b>Знайдено: {len(items)}</b> ({html.escape(', '.join(queries))})", ""]
    for i, ch in enumerate(items[:25], 1):
        icon = "📢" if getattr(ch, "broadcast", False) else "👥"
        cnt = getattr(ch, "participants_count", None)
        lines.append(
            f"{i}. {icon} {html.escape((ch.title or '')[:50])}"
            + (f" · {fmt_num(cnt)}" if cnt else "")
            + f"\nhttps://t.me/{ch.username}"
        )
    if len(items) > 25:
        lines.append(f"\n…і ще {len(items) - 25} у файлі")
    await bot.send_message(
        chat_id, "\n".join(lines)[:4000], parse_mode="HTML",
        disable_web_page_preview=True,
    )
    await bot.send_document(
        chat_id,
        BufferedInputFile(
            "\n".join(f"https://t.me/{c.username}" for c in items).encode("utf-8"),
            "chats_search.txt",
        ),
        caption="Усі посилання списком (можна одразу парсити)",
    )
    await safe_edit(status, f"✅ Знайдено: {len(items)}")


# ----- аналітика каналу -----
def analytics_report(title, username, days, subs, posts, link):
    """posts: список dict(id, date, views, forwards, reactions, text). -> HTML."""
    esc = html.escape
    head = [f"📈 <b>Аналітика: {esc(title)}</b>"]
    if username:
        head.append(f"@{username}")
    head.append(f"Період: {days} днів")
    if not posts:
        return "\n".join(
            head + ["", f"👥 Підписників: {fmt_num(subs)}", "Публікацій за період немає."]
        )
    n = len(posts)
    views = [p["views"] for p in posts]
    total_v = sum(views)
    avg, med = total_v / n, median(views)
    fw = sum(p["forwards"] for p in posts)
    rx = sum(p["reactions"] for p in posts)
    lines = head + [
        "",
        f"👥 Підписників: <b>{fmt_num(subs)}</b>",
        f"📝 Публікацій: <b>{n}</b> (≈{n / days:.1f} на день, ≈{n / days * 7:.1f} на тиждень)",
        f"👁 Перегляди: у середньому <b>{fmt_num(avg)}</b>, "
        f"медіана {fmt_num(med)}, усього {fmt_num(total_v)}",
    ]
    if subs:
        lines.append(f"📊 Охоплення посту: <b>{avg * 100 / subs:.1f}%</b> від підписників")
    lines.append(
        f"🔁 Репости: {fmt_num(fw)}" + (f" · ❤️ Реакції: {fmt_num(rx)}" if rx else "")
    )
    by_hour = {}
    for p in posts:
        by_hour.setdefault(p["date"].astimezone(TZ).hour, []).append(p["views"])
    best = max(by_hour, key=lambda h: sum(by_hour[h]) / len(by_hour[h]))
    lines.append(
        f"⏰ Найкращий час публікації: {best:02d}:00–{(best + 1) % 24:02d}:00 "
        f"({TZ_NAME}), у середньому {fmt_num(sum(by_hour[best]) / len(by_hour[best]))} переглядів"
    )
    lines += ["", "🏆 <b>Топ-5 постів за переглядами</b>"]
    for i, p in enumerate(sorted(posts, key=lambda p: -p["views"])[:5], 1):
        txt = esc(p["text"][:50]) or "[медіа]"
        lines.append(f'{i}. {fmt_num(p["views"])} 👁 · <a href="{link(p["id"])}">{txt}</a>')
    return "\n".join(lines)


def analytics_csv(posts, link):
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["date", "views", "forwards", "reactions", "link", "text"])
    for p in sorted(posts, key=lambda p: p["date"], reverse=True):
        w.writerow([
            p["date"].astimezone(TZ).strftime("%Y-%m-%d %H:%M"), p["views"],
            p["forwards"], p["reactions"], link(p["id"]), p["text"][:200],
        ])
    return buf.getvalue().encode("utf-8-sig")


async def analytics_work(status, chat_id, uid, target, days):
    if invite_hash(target) and not get_user(uid)[1]:
        raise RuntimeError("Для приватних каналів увійдіть у свій акаунт: /login")
    async with tool_client(uid) as client:
        entity = await resolve_entity(client, target)
        if not getattr(entity, "broadcast", False):
            raise RuntimeError(
                "Аналітика працює для каналів. Для групи скористайтеся "
                "«Статистикою чату» після парсингу."
            )
        full = await client(GetFullChannelRequest(entity))
        subs = getattr(full.full_chat, "participants_count", None) or 0
        cutoff = datetime.now(timezone.utc) - timedelta(days=days)
        posts = []
        async for msg in client.iter_messages(entity, limit=3000):
            if msg.date < cutoff:
                break
            if getattr(msg, "action", None):
                continue
            rx = 0
            if getattr(msg, "reactions", None) and msg.reactions.results:
                rx = sum(r.count for r in msg.reactions.results)
            posts.append({
                "id": msg.id, "date": msg.date, "views": msg.views or 0,
                "forwards": msg.forwards or 0, "reactions": rx,
                "text": (msg.message or "").strip().replace("\n", " "),
            })
            if len(posts) % 200 == 0:
                await safe_edit(status, f"⏳ Прочитано постів: {len(posts)}")
    title = getattr(entity, "title", None) or target
    username = getattr(entity, "username", None)
    ent_id = entity.id

    def link(mid):
        return f"https://t.me/{username}/{mid}" if username else f"https://t.me/c/{ent_id}/{mid}"

    await bot.send_message(
        chat_id, analytics_report(title, username, days, subs, posts, link),
        parse_mode="HTML", disable_web_page_preview=True,
    )
    if posts:
        await bot.send_document(
            chat_id,
            BufferedInputFile(
                analytics_csv(posts, link), f"analytics_{sanitize_filename(title)}.csv"
            ),
            caption="Усі пости за період",
        )
    await safe_edit(status, "✅ Готово")


# ----- аудит учасників -----
def seen_bucket(u):
    """online / recent (до ~3 днів) / week / month / old (давно або приховано)."""
    s = getattr(u, "status", None)
    if isinstance(s, UserStatusOnline):
        return "online"
    if isinstance(s, UserStatusRecently):
        return "recent"
    if isinstance(s, UserStatusLastWeek):
        return "week"
    if isinstance(s, UserStatusLastMonth):
        return "month"
    if isinstance(s, UserStatusOffline):
        d = (datetime.now(timezone.utc) - s.was_online).days
        return "recent" if d < 3 else "week" if d < 7 else "month" if d < 30 else "old"
    return "old"


def audit_report(title, total_known, c):
    n = c["scanned"] or 1

    def pct(x):
        return f"{x * 100 / n:.1f}%"

    if total_known and total_known > c["scanned"]:
        scanned = (f"Перевірено {fmt_num(c['scanned'])} із {fmt_num(total_known)} "
                   "(Telegram віддає не весь список великих чатів)")
    else:
        scanned = f"Перевірено учасників: <b>{fmt_num(c['scanned'])}</b>"
    return "\n".join([
        f"🔬 <b>Аудит учасників: {html.escape(title)}</b>",
        "",
        scanned,
        "",
        f"🟢 Активні (в мережі до 7 днів): {fmt_num(c['active'])} ({pct(c['active'])})",
        f"🟡 Були в мережі в межах місяця: {fmt_num(c['month'])} ({pct(c['month'])})",
        f"🔴 Неактивні (понад місяць або приховано): {fmt_num(c['inactive'])} ({pct(c['inactive'])})",
        f"🤖 Боти: {fmt_num(c['bots'])} ({pct(c['bots'])})",
        f"👻 Видалені акаунти: {fmt_num(c['deleted'])} ({pct(c['deleted'])})",
        "",
        f"🚫 Без юзернейма: {fmt_num(c['no_username'])}",
        f"⭐ Premium: {fmt_num(c['premium'])}",
        "",
        "ℹ️ Telegram показує час візиту наближено, а якщо користувач його "
        "приховав, акаунт потрапляє в «неактивні». У файлі кожен акаунт з категорією.",
    ])


async def audit_work(status, chat_id, uid, target):
    if invite_hash(target) and not get_user(uid)[1]:
        raise RuntimeError("Для приватних чатів увійдіть у свій акаунт: /login")
    c = {"scanned": 0, "deleted": 0, "bots": 0, "active": 0, "month": 0,
         "inactive": 0, "no_username": 0, "premium": 0}
    rows, total_known = [], None
    async with tool_client(uid) as client:
        entity = await resolve_entity(client, target)
        title = getattr(entity, "title", None) or target
        try:
            total_known = (await client.get_participants(entity, limit=0)).total
            async for u in client.iter_participants(entity, limit=AUDIT_MAX):
                c["scanned"] += 1
                name = " ".join(x for x in (u.first_name, u.last_name) if x)
                uname = f"@{u.username}" if u.username else ""
                if getattr(u, "deleted", False):
                    c["deleted"] += 1
                    cat = "deleted"
                elif getattr(u, "bot", False):
                    c["bots"] += 1
                    cat = "bot"
                else:
                    bucket = seen_bucket(u)
                    cat = ("active" if bucket in ("online", "recent", "week")
                           else "month" if bucket == "month" else "inactive")
                    c[cat] += 1
                    if not u.username:
                        c["no_username"] += 1
                    if getattr(u, "premium", False):
                        c["premium"] += 1
                rows.append((u.id, uname, name, cat))
                if c["scanned"] % 500 == 0:
                    await safe_edit(status, f"⏳ Перевірено: {c['scanned']}")
        except ChatAdminRequiredError:
            raise RuntimeError(
                "Telegram не віддає список учасників цього чату: для каналів і груп "
                "із прихованим списком потрібні права адміністратора."
            )
        except ChannelPrivateError:
            raise RuntimeError(
                "Чат закритий. Для приватних чатів увійдіть у свій акаунт "
                "і вступіть у чат: /login"
            )
    if not rows:
        return await safe_edit(status, "Учасників не знайдено.")
    await bot.send_message(
        chat_id, audit_report(title, total_known, c), parse_mode="HTML"
    )
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["id", "username", "name", "category"])
    w.writerows(rows)
    await bot.send_document(
        chat_id,
        BufferedInputFile(
            buf.getvalue().encode("utf-8-sig"), f"audit_{sanitize_filename(title)}.csv"
        ),
        caption="Категорії: active, month, inactive, bot, deleted",
    )
    await safe_edit(status, "✅ Готово")


# ----- відкладені пости -----
def parse_when(text):
    """ДД.ММ.РРРР ГГ:ХХ (або ДД.ММ ГГ:ХХ) у часовому поясі TZ -> aware datetime або None."""
    t = re.sub(r"\s+", " ", (text or "").strip())
    now = datetime.now(TZ)
    for fmt in ("%d.%m.%Y %H:%M", "%d.%m.%y %H:%M", "%d.%m %H:%M"):
        try:
            dt = datetime.strptime(t, fmt)
        except ValueError:
            continue
        if fmt == "%d.%m %H:%M":
            try:
                dt = dt.replace(year=now.year)
            except ValueError:
                return None
            if dt.replace(tzinfo=TZ) <= now:
                dt = dt.replace(year=now.year + 1)
        return dt.replace(tzinfo=TZ)
    return None


def when_text(ts):
    return datetime.fromtimestamp(ts, TZ).strftime("%d.%m.%Y %H:%M")


def sched_menu_kb():
    return InlineKeyboardMarkup(inline_keyboard=[
        [_b("➕ Новий пост", "sc:new"), _b("📋 Заплановані", "sc:list")],
        [_b("⬅️ У меню", "cab:menu")],
    ])


async def load_postable_chats(uid):
    """Чати й канали, де акаунт може публікувати."""
    async with tool_client(uid, allow_pool=False) as client:
        items = []
        async for d in client.iter_dialogs(limit=500):
            e = d.entity
            if isinstance(e, Channel):
                if e.left:
                    continue
                if e.broadcast:
                    ok = bool(e.creator or (e.admin_rights and e.admin_rights.post_messages))
                else:
                    ok = True
                icon = "📢" if e.broadcast else "👥"
            elif isinstance(e, Chat):
                ok = not (e.left or e.deactivated)
                icon = "👥"
            else:
                continue
            if ok:
                items.append((d.id, d.name or "без назви", icon))
        return items


async def find_dialog_entity(client, cid):
    async for d in client.iter_dialogs():
        if d.id == cid:
            return d.entity
    return None


def sched_page(uid, page):
    items = sched_chats[uid]["items"]
    pages = max(1, (len(items) + SCHED_PER_PAGE - 1) // SCHED_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    start = page * SCHED_PER_PAGE
    rows = [
        [_b(f"{icon} {title[:40]}", f"sc:pick:{start + i}")]
        for i, (_, title, icon) in enumerate(items[start:start + SCHED_PER_PAGE])
    ]
    nav = []
    if page > 0:
        nav.append(_b("⬅️", f"sc:pg:{page - 1}"))
    nav.append(_b(f"{page + 1}/{pages}", "sc:noop"))
    if page < pages - 1:
        nav.append(_b("➡️", f"sc:pg:{page + 1}"))
    rows.append(nav)
    rows.append([_b("🔄 Оновити", "sc:refresh"), _b("⬅️ Назад", "sc:menu")])
    return "📅 Оберіть чат або канал для публікації:", InlineKeyboardMarkup(inline_keyboard=rows)


async def open_sched_chats(chat_id, uid, force=False):
    c = sched_chats.get(uid)
    if force or not c or time.time() - c["ts"] > SCHED_TTL:
        async def work(status):
            sched_chats[uid] = {"ts": time.time(), "items": await load_postable_chats(uid)}
            try:
                await status.delete()
            except Exception:
                pass
        await run_guarded(chat_id, uid, work)
    c = sched_chats.get(uid)
    if not c:
        return
    if not c["items"]:
        return await bot.send_message(
            chat_id, "Не знайдено чатів і каналів, де ви можете публікувати.",
            reply_markup=sched_menu_kb(),
        )
    text, kb = sched_page(uid, 0)
    await bot.send_message(chat_id, text, reply_markup=kb)


async def sched_create(status, uid, d):
    when = datetime.fromtimestamp(d["sc_when"], timezone.utc)
    async with tool_client(uid, allow_pool=False) as client:
        entity = await find_dialog_entity(client, d["sc_chat"])
        if entity is None:
            raise RuntimeError("Чат не знайдено серед ваших діалогів.")
        try:
            sent = await client.send_message(
                entity, d["sc_text"], schedule=when, parse_mode=None
            )
        except FloodWaitError:
            raise
        except RPCError as e:
            raise RuntimeError(
                f"Telegram не прийняв відкладений пост ({type(e).__name__}). "
                "Перевірте, чи є у вас права публікувати в цьому чаті."
            )
    db.execute(
        "INSERT INTO scheduled(user_id, chat_id, title, msg_id, when_ts, preview, ts) "
        "VALUES(?,?,?,?,?,?,?)",
        (uid, d["sc_chat"], d["sc_title"], sent.id, d["sc_when"],
         d["sc_text"][:100], int(time.time())),
    )
    db.commit()
    await safe_edit(
        status,
        f"✅ Заплановано: {d['sc_title']}\n🕒 {when_text(d['sc_when'])} ({TZ_NAME})\n\n"
        "Telegram опублікує пост сам, бот для цього працювати не повинен.",
    )


async def sched_delete(status, uid, row_id):
    row = db.execute(
        "SELECT chat_id, msg_id FROM scheduled WHERE id=? AND user_id=? AND status='active'",
        (row_id, uid),
    ).fetchone()
    if not row:
        raise RuntimeError("Пост не знайдено або вже опублікований.")
    cid, msg_id = row
    async with tool_client(uid, allow_pool=False) as client:
        entity = await find_dialog_entity(client, cid)
        if entity is None:
            raise RuntimeError("Чат не знайдено серед ваших діалогів.")
        await client(DeleteScheduledMessagesRequest(peer=entity, id=[msg_id]))
    db.execute("UPDATE scheduled SET status='cancelled' WHERE id=?", (row_id,))
    db.commit()
    await safe_edit(status, "🗑 Відкладений пост скасовано.")


def sched_list(uid):
    rows = db.execute(
        "SELECT id, title, when_ts, preview FROM scheduled "
        "WHERE user_id=? AND status='active' AND when_ts>? ORDER BY when_ts LIMIT 10",
        (uid, int(time.time())),
    ).fetchall()
    if not rows:
        return "Запланованих постів немає.", sched_menu_kb()
    lines = ["📋 Заплановані пости\n"]
    kb = []
    for i, (rid, title, ts, preview) in enumerate(rows, 1):
        short = preview.replace("\n", " ")[:60]
        lines.append(f"{i}. {when_text(ts)} · {title}\n   «{short}»")
        kb.append([_b(f"🗑 Скасувати №{i}", f"sc:del:{rid}")])
    kb.append([_b("⬅️ Назад", "sc:menu")])
    return "\n".join(lines), InlineKeyboardMarkup(inline_keyboard=kb)


# ----- кнопки й діалоги -----
@dp.callback_query(F.data.startswith("tl:"))
async def tools_cb(cb: CallbackQuery, state: FSMContext):
    uid, chat_id = cb.from_user.id, cb.message.chat.id
    what = cb.data.split(":", 1)[1]
    await cb.answer()
    if what == "sched":
        return await bot.send_message(
            chat_id,
            "📅 Відкладені пости\n\nБот ставить відкладену відправку від імені вашого "
            "акаунта: Telegram сам опублікує пост у вказаний час, навіть якщо бот вимкнено. "
            "Потрібен вхід у свій акаунт (/login) і права публікувати в чаті.",
            reply_markup=sched_menu_kb(),
        )
    if what == "monitor":
        if not await tool_access(uid, chat_id, need_session=True):
            return
        await state.clear()
        text, kb = mon_screen(uid)
        return await bot.send_message(chat_id, text, reply_markup=kb)
    if not await tool_access(uid, chat_id):
        return
    await state.clear()
    if what == "search":
        await state.set_state(Tool.search)
        text = ("🔎 Пошук чатів\n\nНапишіть слово або кілька через кому (до 5), "
                "наприклад: крипта, nft, трейдинг. Бот знайде публічні чати й "
                "канали та надішле список посилань.")
    elif what == "analytics":
        await state.set_state(Tool.analytics)
        text = ("📈 Аналітика каналу\n\nНадішліть @username або посилання на канал. "
                "Покажу підписників, перегляди, частоту публікацій і найкращі пости.")
    elif what == "audit":
        await state.set_state(Tool.audit)
        text = ("🔬 Аудит учасників\n\nНадішліть посилання на групу або чат. Покажу, скільки "
                "учасників активних і неактивних, ботів і видалених акаунтів, і надішлю "
                "файл зі списком.")
    else:
        return
    await bot.send_message(chat_id, text + "\n\nСкасування: /cancel", reply_markup=back_kb())


@dp.message(Tool.search, F.text, NOCMD)
async def search_query(m: Message, state: FSMContext):
    queries = [q.strip() for q in re.split(r"[,\n;]", m.text) if len(q.strip()) >= 2][:5]
    if not queries:
        return await m.answer(
            "Напишіть хоча б одне слово (від 2 символів). Кілька слів розділяйте комою."
        )
    await state.clear()
    tool_pending[m.from_user.id] = {"queries": queries}
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [_b("Усі", "sr:all"), _b("👥 Групи", "sr:g"), _b("📢 Канали", "sr:c")],
        [_b("✖️ Скасувати", "cab:menu")],
    ])
    await m.answer("Пошук: " + ", ".join(queries) + "\n\nЩо шукати?", reply_markup=kb)


@dp.callback_query(F.data.startswith("sr:"))
async def search_run(cb: CallbackQuery):
    uid, chat_id = cb.from_user.id, cb.message.chat.id
    p = tool_pending.pop(uid, None)
    if not p or "queries" not in p:
        return await cb.answer("Надішліть запит заново", show_alert=True)
    kind = cb.data.split(":", 1)[1]
    await cb.answer()
    if not await tool_access(uid, chat_id):
        return
    await run_guarded(
        chat_id, uid, lambda status: search_work(status, chat_id, uid, p["queries"], kind)
    )


@dp.message(Tool.analytics, F.text, NOCMD)
async def analytics_target(m: Message, state: FSMContext):
    target = tool_target(m.text)
    if not target:
        return await m.answer(
            "Надішліть @username або посилання на канал (t.me/назва)."
        )
    await state.clear()
    tool_pending[m.from_user.id] = {"target": target}
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [_b("7 днів", "an:7"), _b("30 днів", "an:30"), _b("90 днів", "an:90")],
        [_b("✖️ Скасувати", "cab:menu")],
    ])
    await m.answer(f"Канал: {target}\n\nЗа який період порахувати?", reply_markup=kb)


@dp.callback_query(F.data.startswith("an:"))
async def analytics_run(cb: CallbackQuery):
    uid, chat_id = cb.from_user.id, cb.message.chat.id
    p = tool_pending.pop(uid, None)
    if not p or "target" not in p:
        return await cb.answer("Надішліть посилання на канал заново", show_alert=True)
    days = int(cb.data.split(":", 1)[1])
    await cb.answer()
    if not await tool_access(uid, chat_id):
        return
    await run_guarded(
        chat_id, uid, lambda status: analytics_work(status, chat_id, uid, p["target"], days)
    )


@dp.message(Tool.audit, F.text, NOCMD)
async def audit_target(m: Message, state: FSMContext):
    target = tool_target(m.text)
    if not target:
        return await m.answer(
            "Надішліть @username або посилання на чат (t.me/назва чи t.me/+...)."
        )
    await state.clear()
    uid, chat_id = m.from_user.id, m.chat.id
    if not await tool_access(uid, chat_id):
        return
    await run_guarded(
        chat_id, uid, lambda status: audit_work(status, chat_id, uid, target)
    )


@dp.callback_query(F.data.startswith("sc:"))
async def sched_cb(cb: CallbackQuery, state: FSMContext):
    uid, chat_id = cb.from_user.id, cb.message.chat.id
    parts = cb.data.split(":")
    what = parts[1]
    if what == "noop":
        return await cb.answer()
    if what == "menu":
        await state.clear()
        await cb.answer()
        return await safe_edit(
            cb.message, "📅 Відкладені пости\n\nОберіть дію:", reply_markup=sched_menu_kb()
        )
    if what in ("new", "refresh"):
        await cb.answer()
        if not await tool_access(uid, chat_id, need_session=True):
            return
        await state.clear()
        return await open_sched_chats(chat_id, uid, force=(what == "refresh"))
    if what == "pg":
        if uid not in sched_chats:
            return await cb.answer("Список застарів, відкрийте заново", show_alert=True)
        text, kb = sched_page(uid, int(parts[2]))
        await safe_edit(cb.message, text, reply_markup=kb)
        return await cb.answer()
    if what == "pick":
        c, idx = sched_chats.get(uid), int(parts[2])
        if not c or idx >= len(c["items"]):
            return await cb.answer("Список застарів, відкрийте заново", show_alert=True)
        cid, title, _ = c["items"][idx]
        await state.clear()
        await state.update_data(sc_chat=cid, sc_title=title)
        await state.set_state(Tool.sched_text)
        await cb.answer()
        return await bot.send_message(
            chat_id,
            f"Чат: {title}\n\nНадішліть текст поста (до 4096 символів, без форматування "
            "і медіа). Скасування: /cancel",
        )
    if what == "list":
        await cb.answer()
        text, kb = sched_list(uid)
        return await bot.send_message(chat_id, text, reply_markup=kb)
    if what == "del":
        await cb.answer()
        if not await tool_access(uid, chat_id, need_session=True):
            return
        return await run_guarded(
            chat_id, uid, lambda status: sched_delete(status, uid, int(parts[2]))
        )
    if what == "x":
        await state.clear()
        await cb.answer("Скасовано")
        return await safe_edit(cb.message, "Скасовано.")
    if what == "ok":
        data = await state.get_data()
        if not all(k in data for k in ("sc_chat", "sc_title", "sc_text", "sc_when")):
            await state.clear()
            return await cb.answer("Дані застаріли, почніть заново", show_alert=True)
        await cb.answer()
        await state.clear()
        await safe_edit(cb.message, "Запит прийнято.")
        return await run_guarded(
            chat_id, uid, lambda status: sched_create(status, uid, data)
        )
    await cb.answer()


@dp.message(Tool.sched_text, F.text, NOCMD)
async def sched_got_text(m: Message, state: FSMContext):
    text = m.text.strip()
    if not text or len(text) > 4096:
        return await m.answer("Текст має бути від 1 до 4096 символів. Спробуйте ще раз.")
    await state.update_data(sc_text=text)
    await state.set_state(Tool.sched_time)
    example = (datetime.now(TZ) + timedelta(days=1)).strftime("%d.%m.%Y 18:00")
    await m.answer(
        f"Коли опублікувати? Формат: ДД.ММ.РРРР ГГ:ХХ (час {TZ_NAME}).\n"
        f"Наприклад: {example}"
    )


@dp.message(Tool.sched_time, F.text, NOCMD)
async def sched_got_time(m: Message, state: FSMContext):
    when = parse_when(m.text)
    if not when:
        return await m.answer("Не зрозумів дату. Формат: ДД.ММ.РРРР ГГ:ХХ, наприклад 25.12.2026 18:30")
    now = datetime.now(TZ)
    if when < now + timedelta(minutes=2):
        return await m.answer("Час має бути щонайменше через 2 хвилини від зараз.")
    if when > now + timedelta(days=360):
        return await m.answer("Telegram дозволяє відкладати не далі ніж на рік.")
    await state.update_data(sc_when=int(when.timestamp()))
    await state.set_state(Tool.sched_confirm)
    d = await state.get_data()
    preview = d["sc_text"][:500] + ("…" if len(d["sc_text"]) > 500 else "")
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        _b("✅ Запланувати", "sc:ok"), _b("✖️ Скасувати", "sc:x")
    ]])
    await m.answer(
        f"Перевірте:\n\nЧат: {d['sc_title']}\n🕒 {when_text(int(when.timestamp()))} "
        f"({TZ_NAME})\n\nТекст:\n{preview}",
        reply_markup=kb,
    )


# ---------- моніторинг ключових слів ----------
MON_NOTIFY_PER_MIN = 20  # не більше стількох сповіщень на хвилину на користувача
MON_MAX_WORDS = 10
MON_MAX_CHATS = 100
MON_PER_PAGE = 8
monitor_clients = {}  # user_id -> TelegramClient, що постійно слухає оновлення
monitor_cfg = {}      # user_id -> {"kw", "chats", "times", "dropped"}
mon_pick = {}         # user_id -> {"items": [(id, назва, іконка)], "sel": set()}


def mon_get(uid):
    row = db.execute(
        "SELECT keywords, chats, active, hits FROM monitors WHERE user_id=?", (uid,)
    ).fetchone()
    if not row:
        return {"kw": [], "chats": set(), "active": 0, "hits": 0}
    kw = [x for x in (row[0] or "").split("\n") if x]
    chats = {int(x) for x in (row[1] or "").split(",") if x.lstrip("-").isdigit()}
    return {"kw": kw, "chats": chats, "active": row[2] or 0, "hits": row[3] or 0}


def mon_set(uid, keywords=None, chats=None, active=None):
    db.execute(
        "INSERT OR IGNORE INTO monitors(user_id, ts) VALUES(?,?)", (uid, int(time.time()))
    )
    if keywords is not None:
        db.execute(
            "UPDATE monitors SET keywords=? WHERE user_id=?", ("\n".join(keywords), uid)
        )
    if chats is not None:
        db.execute(
            "UPDATE monitors SET chats=? WHERE user_id=?",
            (",".join(str(c) for c in sorted(chats)), uid),
        )
    if active is not None:
        db.execute("UPDATE monitors SET active=? WHERE user_id=?", (int(active), uid))
    db.commit()
    cfg = monitor_cfg.get(uid)
    if cfg is not None:  # зміни діють одразу, без перезапуску з'єднання
        fresh = mon_get(uid)
        cfg["kw"], cfg["chats"] = fresh["kw"], fresh["chats"]


async def mon_notify(uid, text):
    try:
        await bot.send_message(uid, text)
    except Exception:
        pass


async def mon_handle(uid, event):
    cfg = monitor_cfg.get(uid)
    if not cfg or event.is_private:  # особисті діалоги не перевіряємо
        return
    text = event.raw_text or ""
    if not text:
        return
    if cfg["chats"] and event.chat_id not in cfg["chats"]:
        return
    low = text.lower()
    hit = [k for k in cfg["kw"] if k in low]
    if not hit:
        return
    now = time.time()
    dq = cfg["times"]
    while dq and now - dq[0] > 60:
        dq.popleft()
    if len(dq) >= MON_NOTIFY_PER_MIN:
        cfg["dropped"] += 1
        return
    dq.append(now)
    try:
        chat = await event.get_chat()
        sender = await event.get_sender()
    except Exception:
        chat = sender = None
    title = (getattr(chat, "title", None) or getattr(chat, "first_name", None) or "чат")
    uname = getattr(chat, "username", None)
    cid = str(event.chat_id)
    if uname:
        link = f"https://t.me/{uname}/{event.id}"
    elif cid.startswith("-100"):
        link = f"https://t.me/c/{cid[4:]}/{event.id}"
    else:
        link = None
    if sender is not None and getattr(sender, "username", None):
        who = f"@{sender.username}"
    elif sender is not None:
        who = html.escape(display_name(sender)) if hasattr(sender, "first_name") else "—"
    else:
        who = "—"
    body = html.escape(text[:300]) + ("…" if len(text) > 300 else "")
    msg = (f"🔔 <b>{html.escape(', '.join(hit))}</b>\n💬 {html.escape(title)}\n"
           f"👤 {who}\n\n{body}")
    if cfg["dropped"]:
        msg += f"\n\n<i>Через ліміт пропущено збігів: {cfg['dropped']}</i>"
        cfg["dropped"] = 0
    kb = (InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="↗️ Відкрити повідомлення", url=link)
    ]]) if link else None)
    await bot.send_message(
        uid, msg, parse_mode="HTML", reply_markup=kb, disable_web_page_preview=True
    )
    db.execute("UPDATE monitors SET hits=COALESCE(hits,0)+1 WHERE user_id=?", (uid,))
    db.commit()


async def start_monitor(uid):
    """Піднімає постійне з'єднання. -> None або текст помилки."""
    if uid in monitor_clients:
        return None
    if len(monitor_clients) >= MAX_MONITORS:
        return "Усі місця для моніторингу зараз зайняті. Спробуйте пізніше."
    _, enc = get_user(uid)
    if not enc:
        return "Спочатку увійдіть у свій акаунт: /login"
    client = TelegramClient(
        StringSession(fernet.decrypt(enc).decode()), API_ID, API_HASH,
        flood_sleep_threshold=60,
    )
    try:
        await client.connect()
        if not await client.is_user_authorized():
            await client.disconnect()
            set_session(uid, None)
            return "Сесія недійсна. Увійдіть заново: /login"
    except Exception as e:
        try:
            await client.disconnect()
        except Exception:
            pass
        return f"Не вдалося підключитися до Telegram ({type(e).__name__})."
    if uid in monitor_clients or len(monitor_clients) >= MAX_MONITORS:
        await client.disconnect()
        return "Усі місця для моніторингу зараз зайняті. Спробуйте пізніше."
    fresh = mon_get(uid)
    monitor_cfg[uid] = {
        "kw": fresh["kw"], "chats": fresh["chats"], "times": deque(), "dropped": 0,
    }

    async def on_message(event):
        try:
            await mon_handle(uid, event)
        except Exception:
            logging.exception("Помилка моніторингу")

    client.add_event_handler(on_message, events.NewMessage(incoming=True))
    monitor_clients[uid] = client
    return None


async def stop_monitor(uid):
    client = monitor_clients.pop(uid, None)
    monitor_cfg.pop(uid, None)
    if client is not None:
        try:
            await client.disconnect()
        except Exception:
            pass


async def restart_monitor(uid):
    """Після нового входу в акаунт: сесія змінилась, з'єднання треба підняти заново."""
    await stop_monitor(uid)
    if mon_get(uid)["active"]:
        err = await start_monitor(uid)
        if err:
            mon_set(uid, active=0)
            await mon_notify(uid, f"⚠️ Моніторинг слів вимкнено: {err}")


async def monitor_check(deep=False):
    """Раз на хвилину: підписка, з'єднання; раз на 10 хвилин: чи не відкликано сесію."""
    for uid in list(monitor_clients):
        client = monitor_clients.get(uid)
        if client is None:
            continue
        if not has_sub(uid) or is_banned(uid):
            await stop_monitor(uid)
            mon_set(uid, active=0)
            await mon_notify(
                uid,
                "⏸ Моніторинг слів вимкнено: підписка закінчилась. "
                "Після продовження увімкніть його знову в меню.",
            )
            continue
        try:
            if not client.is_connected():
                await client.connect()
            if deep and not await client.is_user_authorized():
                await stop_monitor(uid)
                mon_set(uid, active=0)
                set_session(uid, None)
                await mon_notify(
                    uid, "⚠️ Сесію акаунта відкликано, моніторинг вимкнено. "
                         "Увійдіть знову: /login"
                )
        except Exception:
            logging.warning("Моніторинг %s: збій перевірки з'єднання", uid)


async def monitor_loop():
    await asyncio.sleep(5)
    for (uid,) in db.execute("SELECT user_id FROM monitors WHERE active=1").fetchall():
        if not has_sub(uid) or is_banned(uid):
            mon_set(uid, active=0)
            continue
        err = await start_monitor(uid)
        if err:
            mon_set(uid, active=0)
            await mon_notify(uid, f"⚠️ Моніторинг слів не запущено: {err}")
        await asyncio.sleep(2)
    tick = 0
    while True:
        await asyncio.sleep(60)
        tick += 1
        try:
            await monitor_check(deep=(tick % 10 == 0))
        except Exception:
            logging.exception("Помилка перевірки моніторингів")


def mon_screen(uid):
    cfg = mon_get(uid)
    running = uid in monitor_clients
    kw = ", ".join(cfg["kw"]) or "не задано"
    scope = f"вибрано {len(cfg['chats'])}" if cfg["chats"] else "усі групи й канали акаунта"
    text = (
        "🔔 Моніторинг слів\n\n"
        f"Статус: {'🟢 працює' if running else '⏸ вимкнено'}\n"
        f"Слова: {kw}\n"
        f"Чати: {scope}\n"
        f"Спрацювань: {cfg['hits']}\n\n"
        "Бот слухає нові повідомлення у ваших групах і каналах від імені вашого "
        "акаунта й надсилає сюди збіги з посиланням. Особисті діалоги не перевіряються.\n"
        f"Вільних місць: {max(0, MAX_MONITORS - len(monitor_clients))} із {MAX_MONITORS}"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [_b("✏️ Слова", "mn:words"), _b("💬 Чати", "mn:chats")],
        [_b("⏹ Вимкнути", "mn:off") if running else _b("▶️ Увімкнути", "mn:on")],
        [_b("⬅️ У меню", "cab:menu")],
    ])
    return text, kb


async def load_member_chats(uid):
    async with tool_client(uid, allow_pool=False) as client:
        items = []
        async for d in client.iter_dialogs(limit=500):
            if d.is_group or d.is_channel:
                items.append((d.id, d.name or "без назви",
                              "👥" if d.is_group else "📢"))
        return items


def mon_page(uid, page):
    p = mon_pick[uid]
    items, sel = p["items"], p["sel"]
    pages = max(1, (len(items) + MON_PER_PAGE - 1) // MON_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    start = page * MON_PER_PAGE
    rows = [
        [_b(f"{'✅' if cid in sel else '⬜'} {icon} {title[:34]}", f"mn:t:{start + i}:{page}")]
        for i, (cid, title, icon) in enumerate(items[start:start + MON_PER_PAGE])
    ]
    nav = []
    if page > 0:
        nav.append(_b("⬅️", f"mn:pg:{page - 1}"))
    nav.append(_b(f"{page + 1}/{pages}", "mn:noop"))
    if page < pages - 1:
        nav.append(_b("➡️", f"mn:pg:{page + 1}"))
    rows.append(nav)
    rows.append([_b(f"💾 Готово ({len(sel)})", "mn:save"), _b("🌐 Усі чати", "mn:all")])
    rows.append([_b("⬅️ Назад", "mn:menu")])
    text = (f"💬 Оберіть чати для моніторингу (вибрано {len(sel)}).\n"
            "Якщо нічого не вибрано, слухаються всі групи й канали акаунта.")
    return text, InlineKeyboardMarkup(inline_keyboard=rows)


@dp.callback_query(F.data.startswith("mn:"))
async def mon_cb(cb: CallbackQuery, state: FSMContext):
    uid, chat_id = cb.from_user.id, cb.message.chat.id
    parts = cb.data.split(":")
    what = parts[1]
    if what == "noop":
        return await cb.answer()
    if what == "menu":
        await state.clear()
        await cb.answer()
        text, kb = mon_screen(uid)
        return await safe_edit(cb.message, text, reply_markup=kb)
    if not has_sub(uid):
        return await cb.answer("Потрібна підписка: /buy", show_alert=True)
    if what == "words":
        await cb.answer()
        await state.clear()
        await state.set_state(Tool.mon_words)
        return await bot.send_message(
            chat_id,
            "✏️ Надішліть слова або фрази через кому (до 10), наприклад: "
            "куплю, шукаю підрядника, назва вашої компанії. Регістр не враховується.\n"
            "Скасування: /cancel",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[[_b("⬅️ Назад", "mn:menu")]]),
        )
    if what == "chats":
        await cb.answer()
        if not get_user(uid)[1]:
            return await bot.send_message(chat_id, "Спочатку увійдіть в акаунт: /login")

        async def work(status):
            items = await load_member_chats(uid)
            mon_pick[uid] = {"items": items, "sel": set(mon_get(uid)["chats"])}
            try:
                await status.delete()
            except Exception:
                pass

        await run_guarded(chat_id, uid, work)
        p = mon_pick.get(uid)
        if not p:
            return
        if not p["items"]:
            return await bot.send_message(chat_id, "В акаунті немає груп і каналів.")
        text, kb = mon_page(uid, 0)
        return await bot.send_message(chat_id, text, reply_markup=kb)
    if what in ("t", "pg", "all", "save"):
        p = mon_pick.get(uid)
        if not p:
            return await cb.answer("Список застарів, відкрийте «Чати» заново", show_alert=True)
        if what == "t":
            idx = int(parts[2])
            if idx < len(p["items"]):
                p["sel"].symmetric_difference_update({p["items"][idx][0]})
            text, kb = mon_page(uid, int(parts[3]))
            await safe_edit(cb.message, text, reply_markup=kb)
            return await cb.answer()
        if what == "pg":
            text, kb = mon_page(uid, int(parts[2]))
            await safe_edit(cb.message, text, reply_markup=kb)
            return await cb.answer()
        sel = set() if what == "all" else set(p["sel"])
        if len(sel) > MON_MAX_CHATS:
            return await cb.answer(f"Забагато чатів (максимум {MON_MAX_CHATS})", show_alert=True)
        mon_set(uid, chats=sel)
        mon_pick.pop(uid, None)
        await cb.answer("Збережено")
        text, kb = mon_screen(uid)
        return await safe_edit(cb.message, text, reply_markup=kb)
    if what == "on":
        if not mon_get(uid)["kw"]:
            return await cb.answer("Спочатку задайте слова", show_alert=True)
        await cb.answer()
        err = await start_monitor(uid)
        if err:
            await bot.send_message(chat_id, f"❌ {err}")
        else:
            mon_set(uid, active=1)
        text, kb = mon_screen(uid)
        return await safe_edit(cb.message, text, reply_markup=kb)
    if what == "off":
        await cb.answer()
        await stop_monitor(uid)
        mon_set(uid, active=0)
        text, kb = mon_screen(uid)
        return await safe_edit(cb.message, text, reply_markup=kb)
    await cb.answer()


@dp.message(Tool.mon_words, F.text, NOCMD)
async def mon_got_words(m: Message, state: FSMContext):
    words = []
    for w in re.split(r"[,\n;]", m.text):
        w = w.strip().lower()
        if 2 <= len(w) <= 60 and w not in words:
            words.append(w)
    if not words:
        return await m.answer(
            "Напишіть хоча б одне слово (від 2 символів). Кілька розділяйте комою."
        )
    await state.clear()
    mon_set(m.from_user.id, keywords=words[:MON_MAX_WORDS])
    text, kb = mon_screen(m.from_user.id)
    await m.answer("✅ Слова збережено.\n\n" + text, reply_markup=kb)


@dp.message(Command("monitors"), PRIVATE)
async def monitors_admin(m: Message):
    if not is_admin(m):
        return
    rows = db.execute(
        "SELECT user_id, hits FROM monitors WHERE active=1"
    ).fetchall()
    lines = [f"🔔 Моніторинги: працює {len(monitor_clients)} із {MAX_MONITORS}"]
    for uid, hits in rows:
        mark = "🟢" if uid in monitor_clients else "⚪"
        lines.append(f"{mark} {name_of(uid)} ({uid}): спрацювань {hits or 0}")
    await m.answer("\n".join(lines))


# ---------- каталог «Доступні чати» (групи готових акаунтів) ----------
PC_PER_PAGE = 9
PC_TTL = int(os.getenv("POOL_CHATS_TTL", "1800"))    # скільки секунд список свіжий
pool_chat_cache = {"ts": 0, "ver": 0, "items": []}   # items: {"id","title","count","pools"}
pool_chat_lock = asyncio.Lock()
pool_sel = {}    # user_id -> обраний чат
pool_view = {}   # user_id -> остання відкрита сторінка


async def build_pool_chats(force=False):
    """Збирає групи всіх живих акаунтів пулу, прибирає дублі, сортує за розміром."""
    async with pool_chat_lock:
        fresh = time.time() - pool_chat_cache["ts"] < PC_TTL
        if not force and pool_chat_cache["items"] and fresh:
            return
        rows = db.execute(
            "SELECT id, session, proxy FROM pool_accounts "
            "WHERE status!='dead' AND cooldown_until<=?", (int(time.time()),)
        ).fetchall()
        merged = {}
        for pid, enc, proxy in rows:
            if pid in pool_busy:
                continue
            client = TelegramClient(
                StringSession(fernet.decrypt(enc).decode()), API_ID, API_HASH,
                flood_sleep_threshold=60, proxy=parse_proxy(proxy),
            )
            pool_busy.add(pid)
            try:
                await client.connect()
                if not await client.is_user_authorized():
                    pool_mark(pid, "dead")
                    await notify_problem(
                        f"pool{pid}", f"⚠️ Пул: акаунт #{pid} розлогінено."
                    )
                    continue
                async for d in client.iter_dialogs(limit=1000):
                    ent = d.entity
                    if isinstance(ent, Channel):
                        if ent.broadcast or ent.left or not ent.megagroup:
                            continue
                    elif isinstance(ent, Chat):
                        if ent.left or ent.deactivated:
                            continue
                    else:
                        continue
                    it = merged.setdefault(d.id, {
                        "id": d.id, "title": d.name or "без назви",
                        "count": 0, "pools": [],
                    })
                    it["count"] = max(
                        it["count"], getattr(ent, "participants_count", None) or 0
                    )
                    it["pools"].append(pid)
            except FloodWaitError as ex:
                pool_mark(pid, "cooldown", ex.seconds)
            except (AuthKeyUnregisteredError, UserDeactivatedBanError, PhoneNumberBannedError):
                pool_mark(pid, "dead")
                await notify_problem(
                    f"pool{pid}", f"🚫 Пул: акаунт #{pid} заблоковано або відкликано."
                )
            except Exception:
                logging.exception("Пул #%s: не вдалося зібрати список чатів", pid)
            finally:
                pool_busy.discard(pid)
                try:
                    await client.disconnect()
                except Exception:
                    pass
        if not merged and pool_chat_cache["items"]:
            return  # усі акаунти зайняті: лишаємо старий список
        items = sorted(merged.values(), key=lambda x: -x["count"])
        pool_chat_cache.update(
            ts=time.time(), ver=int(time.time()) % 1000000, items=items
        )


def pc_page(uid, page):
    items, ver = pool_chat_cache["items"], pool_chat_cache["ver"]
    pages = max(1, (len(items) + PC_PER_PAGE - 1) // PC_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    pool_view[uid] = page
    start = page * PC_PER_PAGE
    rows = []
    for i, it in enumerate(items[start:start + PC_PER_PAGE]):
        cnt = f" · {fmt_num(it['count'])}" if it["count"] else ""
        rows.append([_b(f"👥 {it['title'][:38]}{cnt}", f"pc:s:{start + i}:{ver}")])
    nav = []
    if page > 0:
        nav.append(_b("⬅️", f"pc:pg:{page - 1}"))
    nav.append(_b(f"{page + 1}/{pages}", "pc:noop"))
    if page < pages - 1:
        nav.append(_b("➡️", f"pc:pg:{page + 1}"))
    rows.append(nav)
    rows.append([_b("🔄 Оновити", "pc:refresh"), _b("⬅️ Назад", "cab:menu")])
    text = (f"📋 Доступні чати\nОберіть чат для парсингу:\n"
            f"Сторінка {page + 1}/{pages} · усього {len(items)}")
    return text, InlineKeyboardMarkup(inline_keyboard=rows)


async def open_pool_chats(chat_id, uid, force=False):
    stale = time.time() - pool_chat_cache["ts"] >= PC_TTL
    if force or stale or not pool_chat_cache["items"]:
        async def work(status):
            await safe_edit(status, "⏳ Збираю список чатів готових акаунтів…")
            await build_pool_chats(force=force)
            try:
                await status.delete()
            except Exception:
                pass
        await run_guarded(chat_id, uid, work)
    if not pool_chat_cache["items"]:
        return await bot.send_message(
            chat_id, "Поки немає доступних чатів. Спробуйте пізніше.",
            reply_markup=back_kb(),
        )
    text, kb = pc_page(uid, 0)
    await bot.send_message(chat_id, text, reply_markup=kb)


def pc_args(sel, days, members):
    return argparse.Namespace(
        target=sel["title"], days=days, limit=0,
        keep_admins=False, keep_bots=False,
        dialog_id=sel["id"], pool_ids=list(sel["pools"]), members=members,
    )


@dp.callback_query(F.data.startswith("pc:"))
async def pc_cb(cb: CallbackQuery):
    uid, chat_id = cb.from_user.id, cb.message.chat.id
    parts = cb.data.split(":")
    what = parts[1]
    if what == "noop":
        return await cb.answer()

    if what in ("open", "refresh"):
        await cb.answer()
        if not (has_sub(uid) or trial_available(uid)):
            return await bot.send_message(chat_id, "Ця функція доступна за підпискою: /buy")
        if not pool_available():
            return await bot.send_message(chat_id, "Готових акаунтів зараз немає.")
        if what == "refresh":
            try:
                await cb.message.delete()
            except Exception:
                pass
        return await open_pool_chats(chat_id, uid, force=(what == "refresh"))

    if what in ("pg", "back"):
        if not pool_chat_cache["items"]:
            return await cb.answer("Список порожній, відкрийте заново", show_alert=True)
        page = int(parts[2]) if what == "pg" else pool_view.get(uid, 0)
        text, kb = pc_page(uid, page)
        await safe_edit(cb.message, text, reply_markup=kb)
        return await cb.answer()

    if what == "s":
        idx, ver = int(parts[2]), parts[3]
        items = pool_chat_cache["items"]
        if ver != str(pool_chat_cache["ver"]) or idx >= len(items):
            return await cb.answer("Список оновився, відкрийте заново", show_alert=True)
        it = items[idx]
        pool_sel[uid] = dict(it)
        cnt = f"\nУчасників: {fmt_num(it['count'])}" if it["count"] else ""
        await cb.answer()
        return await safe_edit(
            cb.message, f"Чат: {it['title']}{cnt}\n\nЩо зібрати?",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[
                [_b("👥 Усі учасники", "pc:m:all")],
                [_b("✍️ Писали за період", "pc:m:w")],
                [_b("⬅️ До списку", "pc:back")],
            ]),
        )

    sel = pool_sel.get(uid)
    if not sel:
        return await cb.answer("Оберіть чат заново", show_alert=True)

    if what == "m" and parts[2] == "w":
        await cb.answer()
        return await safe_edit(
            cb.message, f"Чат: {sel['title']}\n\nЗа який період зібрати тих, хто писав?",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[
                [_b(t, f"pc:d:{d}") for t, d in DAY_CHOICES[:2]],
                [_b(t, f"pc:d:{d}") for t, d in DAY_CHOICES[2:]],
                [_b("⬅️ До списку", "pc:back")],
            ]),
        )

    if what == "m" and parts[2] == "all":
        days, members, label = 0, True, "усі учасники"
    elif what == "d":
        days, members = int(parts[2]), False
        label = f"писали за {period_text(days)}"
    else:
        return await cb.answer()
    await cb.answer()
    await safe_edit(cb.message, f"Чат: {sel['title']}\nРежим: {label}", reply_markup=None)
    pool_sel.pop(uid, None)
    await run_parse(chat_id, uid, pc_args(sel, days, members))


# ---------- «Мої чати» (групи власного акаунта користувача) ----------
OWN_TTL = 600
own_chats = {}   # user_id -> {"ts", "ver", "items": [{"id","title","count"}]}
own_sel = {}     # user_id -> обраний чат
own_view = {}    # user_id -> остання сторінка


async def load_own_chats(uid):
    items = []
    async with tool_client(uid, allow_pool=False) as client:
        async for d in client.iter_dialogs(limit=1000):
            e = d.entity
            if isinstance(e, Channel):
                if e.broadcast or e.left or not e.megagroup:
                    continue
            elif isinstance(e, Chat):
                if e.left or e.deactivated:
                    continue
            else:
                continue
            items.append({
                "id": d.id, "title": d.name or "без назви",
                "count": getattr(e, "participants_count", None) or 0,
            })
    items.sort(key=lambda x: -x["count"])
    now = time.time()
    own_chats[uid] = {"ts": now, "ver": int(now) % 1000000, "items": items}


def own_page(uid, page):
    c = own_chats[uid]
    items, ver = c["items"], c["ver"]
    pages = max(1, (len(items) + PC_PER_PAGE - 1) // PC_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    own_view[uid] = page
    start = page * PC_PER_PAGE
    rows = []
    for i, it in enumerate(items[start:start + PC_PER_PAGE]):
        cnt = f" · {fmt_num(it['count'])}" if it["count"] else ""
        rows.append([_b(f"👥 {it['title'][:38]}{cnt}", f"pm:s:{start + i}:{ver}")])
    nav = []
    if page > 0:
        nav.append(_b("⬅️", f"pm:pg:{page - 1}"))
    nav.append(_b(f"{page + 1}/{pages}", "pm:noop"))
    if page < pages - 1:
        nav.append(_b("➡️", f"pm:pg:{page + 1}"))
    rows.append(nav)
    rows.append([_b("🔄 Оновити", "pm:refresh"), _b("⬅️ Назад", "cab:menu")])
    text = (f"👤 Мої чати\nОберіть чат зі свого акаунта:\n"
            f"Сторінка {page + 1}/{pages} · усього {len(items)}")
    return text, InlineKeyboardMarkup(inline_keyboard=rows)


async def open_own_chats(chat_id, uid, force=False):
    c = own_chats.get(uid)
    if force or not c or time.time() - c["ts"] > OWN_TTL:
        async def work(status):
            await safe_edit(status, "⏳ Завантажую ваші чати…")
            await load_own_chats(uid)
            try:
                await status.delete()
            except Exception:
                pass
        await run_guarded(chat_id, uid, work)
    c = own_chats.get(uid)
    if not c:
        return
    if not c["items"]:
        return await bot.send_message(
            chat_id, "У вашому акаунті немає груп.", reply_markup=back_kb()
        )
    text, kb = own_page(uid, 0)
    await bot.send_message(chat_id, text, reply_markup=kb)


@dp.callback_query(F.data.startswith("pm:"))
async def own_cb(cb: CallbackQuery):
    uid, chat_id = cb.from_user.id, cb.message.chat.id
    parts = cb.data.split(":")
    what = parts[1]
    if what == "noop":
        return await cb.answer()

    if what in ("open", "refresh"):
        await cb.answer()
        if not get_user(uid)[1]:
            return await bot.send_message(
                chat_id, "Спочатку увійдіть у свій акаунт: /login"
            )
        if not (has_sub(uid) or trial_available(uid)):
            return await bot.send_message(chat_id, "Ця функція доступна за підпискою: /buy")
        if what == "refresh":
            try:
                await cb.message.delete()
            except Exception:
                pass
        return await open_own_chats(chat_id, uid, force=(what == "refresh"))

    if what in ("pg", "back"):
        if uid not in own_chats:
            return await cb.answer("Список застарів, відкрийте заново", show_alert=True)
        page = int(parts[2]) if what == "pg" else own_view.get(uid, 0)
        text, kb = own_page(uid, page)
        await safe_edit(cb.message, text, reply_markup=kb)
        return await cb.answer()

    if what == "s":
        c, idx, ver = own_chats.get(uid), int(parts[2]), parts[3]
        if not c or ver != str(c["ver"]) or idx >= len(c["items"]):
            return await cb.answer("Список оновився, відкрийте заново", show_alert=True)
        it = c["items"][idx]
        own_sel[uid] = dict(it)
        cnt = f"\nУчасників: {fmt_num(it['count'])}" if it["count"] else ""
        await cb.answer()
        return await safe_edit(
            cb.message, f"Чат: {it['title']}{cnt}\n\nЩо зібрати?",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[
                [_b("👥 Усі учасники", "pm:m:all")],
                [_b("✍️ Писали за період", "pm:m:w")],
                [_b("⬅️ До списку", "pm:back")],
            ]),
        )

    sel = own_sel.get(uid)
    if not sel:
        return await cb.answer("Оберіть чат заново", show_alert=True)

    if what == "m" and parts[2] == "w":
        await cb.answer()
        return await safe_edit(
            cb.message, f"Чат: {sel['title']}\n\nЗа який період зібрати тих, хто писав?",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[
                [_b(t, f"pm:d:{d}") for t, d in DAY_CHOICES[:2]],
                [_b(t, f"pm:d:{d}") for t, d in DAY_CHOICES[2:]],
                [_b("⬅️ До списку", "pm:back")],
            ]),
        )

    if what == "m" and parts[2] == "all":
        days, members, label = 0, True, "усі учасники"
    elif what == "d":
        days, members = int(parts[2]), False
        label = f"писали за {period_text(days)}"
    else:
        return await cb.answer()
    await cb.answer()
    await safe_edit(cb.message, f"Чат: {sel['title']}\nРежим: {label}", reply_markup=None)
    own_sel.pop(uid, None)
    args = argparse.Namespace(
        target=sel["title"], days=days, limit=0, keep_admins=False, keep_bots=False,
        dialog_id=sel["id"], own=True, members=members,
    )
    await run_parse(chat_id, uid, args)


# ---------- блокування, FAQ і підтримка ----------
class BanMiddleware(BaseMiddleware):
    """Мовчки відсікає всі дії заблокованих користувачів."""

    async def __call__(self, handler, event, data):
        u = getattr(event, "from_user", None)
        # платіж, що вже пройшов, обробляємо завжди, щоб не втратити гроші
        if u and is_banned(u.id) and not getattr(event, "successful_payment", None):
            try:
                if hasattr(event, "data"):  # натискання кнопки
                    await event.answer("⛔ Доступ заборонено.", show_alert=True)
                else:
                    await event.answer("⛔ Доступ до бота заборонено.")
            except Exception:
                pass
            return None
        return await handler(event, data)


dp.message.outer_middleware(BanMiddleware())
dp.callback_query.outer_middleware(BanMiddleware())


def resolve_user(arg):
    arg = (arg or "").strip()
    if arg.lstrip("-").isdigit():
        return int(arg)
    row = db.execute(
        "SELECT user_id FROM users WHERE LOWER(uname)=?",
        (arg.lstrip("@").lower(),),
    ).fetchone()
    return row[0] if row else None


@dp.message(Command("ban"), PRIVATE)
async def ban(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    parts = (command.args or "").split(maxsplit=1)
    if not parts:
        return await m.answer("/ban <id або @username> [причина]")
    uid = resolve_user(parts[0])
    if uid is None:
        return await m.answer("Користувача не знайдено в базі.")
    if uid in ADMIN_IDS:
        return await m.answer("Адміна заблокувати не можна.")
    reason = parts[1] if len(parts) > 1 else ""
    db.execute("INSERT OR IGNORE INTO users(user_id) VALUES(?)", (uid,))
    db.execute(
        "UPDATE users SET banned=1, ban_reason=? WHERE user_id=?", (reason, uid)
    )
    db.commit()
    task = running.get(uid)
    if task and not task.done():
        task.cancel()
    await m.answer(
        f"⛔ {name_of(uid)} ({uid}) заблоковано."
        + (f"\nПричина: {reason}" if reason else "")
    )


@dp.message(Command("unban"), PRIVATE)
async def unban(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    uid = resolve_user(command.args)
    if uid is None:
        return await m.answer("/unban <id або @username>")
    db.execute(
        "UPDATE users SET banned=0, ban_reason=NULL WHERE user_id=?", (uid,)
    )
    db.commit()
    await m.answer(f"✅ {name_of(uid)} ({uid}) розблоковано.")


@dp.message(Command("banned"), PRIVATE)
async def banned_list(m: Message):
    if not is_admin(m):
        return
    rows = db.execute(
        "SELECT user_id, ban_reason FROM users WHERE banned=1"
    ).fetchall()
    if not rows:
        return await m.answer("Заблокованих немає.")
    await m.answer("⛔ Заблоковані:\n" + "\n".join(
        f"{name_of(uid)} ({uid})" + (f": {reason}" if reason else "")
        for uid, reason in rows
    ))


FAQ = (
    "❓ Поширені питання\n\n"
    "1. Як почати?\n"
    "Просто надішліть посилання на чат. Якщо ви не підключали свій акаунт, "
    "парсинг піде через готові акаунти бота. Свій акаунт (/login → номер "
    "телефону → код із Telegram через дефіси 1-2-3-4-5) потрібен для моніторингу "
    "слів, відкладених постів і чатів із заявками на вступ.\n\n"
    "2. Чому пише, що акаунт не є учасником чату?\n"
    "Так буває, коли парсинг іде з вашого власного акаунта: тоді ви маєте бути "
    "в чаті. Для приватного чату спочатку вступіть у нього, а потім надішліть "
    "посилання-запрошення. Готові акаунти бота вступають за запрошенням самі.\n\n"
    "3. Чому в списку не всі учасники?\n"
    "Бот збирає тих, хто писав у чаті за обраний період і має @username. "
    "Мовчазні учасники й люди без юзернейма до списку не потрапляють. "
    "Режим «Усі учасники» у «📋 Доступні чати» та «👤 Мої чати» бере весь список, але теж лише "
    "тих, у кого є @username.\n\n"
    "4. Скільки триває парсинг і як зупинити?\n"
    "Залежить від розміру чату. Кнопка «⛔ Зупинити» перериває парсинг і "
    "надсилає все, що вже зібрано.\n\n"
    "5. Які є ліміти?\n"
    f"За раз переглядається до {MAX_MESSAGES} повідомлень.\n\n"
    "6. Як оплатити?\n"
    "/buy: Telegram Stars або гривні на monobank. Повторна оплата подовжує "
    "поточну підписку, а не замінює її.\n\n"
    "7. Чи безпечно входити в акаунт?\n"
    "Сесія зберігається в зашифрованому вигляді. Вийти й видалити її можна "
    "командою /logout, а сеанс також можна завершити в Telegram: "
    "Налаштування → Пристрої.\n\n"
    "8. Код не приходить.\n"
    "Код надсилає сам Telegram у чат «Telegram» на іншому вашому пристрої. "
    "Вводьте його з дефісами, інакше Telegram його анулює.\n\n"
    "9. Як зібрати тих, хто коментує пост каналу?\n"
    "Надішліть посилання на сам пост (t.me/канал/123). Працює, якщо під постом "
    "увімкнені коментарі. Для приватного каналу ваш акаунт має бути його учасником.\n\n"
    "10. Що таке «Статистика чату»?\n"
    "Після парсингу під файлом з'являється кнопка: топ-10 найактивніших, "
    "години піку й повний рейтинг у CSV. Дані зберігаються лише для "
    "вашого останнього парсингу.\n\n"
    "11. Що ще вміє бот?\n"
    "📋 Доступні чати: готові групи з акаунтів бота, відсортовані за розміром. "
    "Обираєте чат і режим «усі учасники» або «писали за період».\n"
    "📈 Аналітика каналу: підписники, перегляди, частота постів, найкращі пости.\n"
    "🔬 Аудит учасників: активні, неактивні, боти й видалені акаунти (файл CSV).\n"
    "🔎 Пошук чатів: публічні чати й канали за словами, список посилань.\n"
    "📅 Відкладені пости: публікація у вибраний чат у вказаний час від вашого "
    "акаунта (потрібен /login і права публікувати).\n"
    "🔔 Моніторинг слів: бот слухає нові повідомлення у ваших групах і каналах "
    "і присилає збіги (потрібен /login, кількість місць обмежена).\n\n"
    "Не знайшли відповіді? /support"
)


@dp.message(Command("faq"), PRIVATE)
async def faq(m: Message):
    await m.answer(FAQ)


_last_support = {}


@dp.message(Command("support"), PRIVATE)
async def support(m: Message, command: CommandObject):
    uid = m.from_user.id
    text = (command.args or "").strip()
    if not text:
        msg = ("🆘 Підтримка\n\nОпишіть проблему в одному повідомленні:\n"
               "/support ваш текст\nМи відповімо тут, у боті.")
        if SUPPORT_CONTACT:
            msg += f"\n\nАбо напишіть напряму: {SUPPORT_CONTACT}"
        return await m.answer(msg + "\n\nСпершу гляньте /faq.")
    if time.time() - _last_support.get(uid, 0) < 60:
        return await m.answer("Зачекайте хвилину перед наступним зверненням.")
    _last_support[uid] = time.time()
    touch_user(m.from_user)
    await notify_admins(
        f"🆘 Звернення від {name_of(uid)} ({uid}):\n\n{text[:3000]}\n\n"
        f"Відповісти: /reply {uid} текст"
    )
    await m.answer("✅ Звернення надіслано. Ми відповімо тут, у боті.")


@dp.message(Command("reply"), PRIVATE)
async def reply_user(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    parts = (command.args or "").split(maxsplit=1)
    if len(parts) < 2 or not parts[0].lstrip("-").isdigit():
        return await m.answer("/reply <id> <текст>")
    try:
        await bot.send_message(int(parts[0]), "💬 Відповідь підтримки:\n\n" + parts[1])
    except Exception as e:
        return await m.answer(f"Не вдалося надіслати: {e}")
    await m.answer("✅ Надіслано.")


# ---------- автобекап, пробний період, сповіщення про проблеми ----------
_last_problem = {}


async def notify_problem(key, text, every=600):
    """Сповіщає адмінів про проблему, не частіше ніж раз на `every` секунд."""
    now = time.time()
    if now - _last_problem.get(key, 0) < every:
        return
    _last_problem[key] = now
    await notify_admins(text)


@dp.errors()
async def on_error(event: ErrorEvent):
    logging.exception("Необроблена помилка: %s", event.exception)
    await notify_problem(
        f"upd:{type(event.exception).__name__}",
        f"⚠️ Помилка бота: {type(event.exception).__name__}: {event.exception}",
    )
    return True


def meta_get(k, default=None):
    row = db.execute("SELECT v FROM meta WHERE k=?", (k,)).fetchone()
    return row[0] if row else default


def meta_set(k, v):
    db.execute("INSERT OR REPLACE INTO meta(k, v) VALUES(?,?)", (k, str(v)))
    db.commit()


async def send_backup(chat_ids, caption):
    path = f"backup_{datetime.now().strftime('%Y-%m-%d_%H-%M')}.db"
    dst = sqlite3.connect(path)
    try:
        db.backup(dst)
    finally:
        dst.close()
    try:
        for cid in chat_ids:
            try:
                await bot.send_document(cid, FSInputFile(path), caption=caption)
            except Exception as e:
                logging.warning("Бекап не надіслано %s: %s", cid, e)
    finally:
        os.remove(path)


async def backup_loop():
    if BACKUP_HOURS <= 0:
        return
    await asyncio.sleep(60)
    while True:
        try:
            last = float(meta_get("last_backup", 0))
            if time.time() - last >= BACKUP_HOURS * 3600:
                await send_backup(
                    ADMIN_IDS,
                    "💾 Автобекап бази. Без ENCRYPT_KEY сесії не розшифрувати. "
                    "Нікому не пересилайте.",
                )
                meta_set("last_backup", int(time.time()))
        except Exception as e:
            logging.exception("Помилка автобекапу")
            await notify_problem("backup", f"⚠️ Автобекап не вдався: {e}")
        await asyncio.sleep(600)


async def startup_notice():
    await asyncio.sleep(3)
    await notify_admins(
        "🟢 Бот запущено. Якщо ви бачите це повідомлення часто, "
        "бот падає й перезапускається: перевірте `journalctl -u tgbot -n 50`."
    )


# ---------- напоминание об окончании подписки ----------
_reminder_task = None


async def reminder_loop():
    while True:
        try:
            now = int(time.time())
            rows = db.execute(
                "SELECT user_id, sub_until FROM users "
                "WHERE sub_until>? AND sub_until<=? "
                "AND COALESCE(reminded_until,0)!=sub_until",
                (now, now + 86400),
            ).fetchall()
            for uid, until in rows:
                if uid not in ADMIN_IDS and not is_banned(uid):
                    hours = max(1, (until - now) // 3600)
                    try:
                        await bot.send_message(
                            uid,
                            f"⏰ Підписка закінчується приблизно через {hours} год. "
                            f"Продовжити: /buy",
                        )
                    except Exception:
                        pass
                db.execute(
                    "UPDATE users SET reminded_until=? WHERE user_id=?", (until, uid)
                )
            db.commit()
        except Exception:
            logging.exception("Помилка в нагадуваннях")
            await notify_problem("reminders", "⚠️ Збій у нагадуваннях про підписку, дивіться лог.")
        await asyncio.sleep(3600)


# ---------- нагадування тим, хто не купив ----------
NUDGE_DAY = 86400
NUDGE_WINDOW = 7 * 86400   # старішим подіям не пишемо
NUDGE_BATCH = 20           # не більше стількох повідомлень за один прохід


def nudge_candidates(now):
    """[(user_id, "trial" | "expired", sub_until)]"""
    free = ("COALESCE(u.banned,0)=0 AND COALESCE(u.no_promo,0)=0 AND NOT EXISTS("
            "SELECT 1 FROM uah_payments p WHERE p.user_id=u.user_id AND p.status='pending')")
    trial = db.execute(
        "SELECT u.user_id, 'trial', 0 FROM users u WHERE u.trial_used=1 "
        "AND COALESCE(u.sub_until,0)=0 AND COALESCE(u.trial_nudged,0)=0 AND " + free +
        " AND COALESCE(u.trial_ts, (SELECT MAX(ts) FROM parse_log l "
        "WHERE l.user_id=u.user_id)) BETWEEN ? AND ?",
        (now - NUDGE_WINDOW, now - NUDGE_DAY),
    ).fetchall()
    expired = db.execute(
        "SELECT u.user_id, 'expired', u.sub_until FROM users u "
        "WHERE u.sub_until BETWEEN ? AND ? "
        "AND COALESCE(u.winback_until,0)!=u.sub_until AND " + free,
        (now - NUDGE_WINDOW, now - NUDGE_DAY),
    ).fetchall()
    return [r for r in trial + expired if r[0] not in ADMIN_IDS]


def nudge_text(uid, kind):
    head = ("👋 Ви спробували безкоштовний парсинг. З підпискою доступні повні "
            "результати та всі інструменти."
            if kind == "trial" else
            "👋 Ваша підписка закінчилась. Повертайтеся, коли буде зручно.")
    pct = discount_for(uid)
    if offer_pct(uid) and pct == offer_pct(uid):
        head += f"\n\n🎁 Для вас знижка {pct}% на {NUDGE_HOURS} год."
    elif pct:
        head += f"\n\n🎁 Ваша знижка: {pct}%."
    return head


async def send_nudge(uid, kind, sub_until):
    now = int(time.time())
    # спершу позначаємо, щоб повідомлення не повторилося навіть після збою
    if kind == "trial":
        db.execute("UPDATE users SET trial_nudged=1 WHERE user_id=?", (uid,))
    else:
        db.execute("UPDATE users SET winback_until=? WHERE user_id=?", (sub_until, uid))
    if NUDGE_PCT > base_discount(uid):
        db.execute(
            "UPDATE users SET offer_pct=?, offer_until=? WHERE user_id=?",
            (NUDGE_PCT, now + NUDGE_HOURS * 3600, uid),
        )
    db.commit()
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [_b("💳 Тарифи", "nudge:buy")],
        [_b("🔕 Не нагадувати", "nudge:off")],
    ])
    try:
        await bot.send_message(uid, nudge_text(uid, kind), reply_markup=kb)
    except Exception as e:  # бот заблокований тощо
        logging.info("Нагадування не доставлено %s: %s", uid, e)
        return
    db.execute("INSERT INTO nudges(user_id, kind, ts) VALUES(?,?,?)", (uid, kind, now))
    db.commit()


async def nudge_tick():
    if NUDGE_PCT <= 0 or not 10 <= datetime.now(TZ).hour < 20:  # не турбуємо вночі
        return
    for uid, kind, sub_until in nudge_candidates(int(time.time()))[:NUDGE_BATCH]:
        await send_nudge(uid, kind, sub_until)
        await asyncio.sleep(0.2)


@dp.callback_query(F.data.startswith("nudge:"))
async def nudge_cb(cb: CallbackQuery):
    what = cb.data.split(":", 1)[1]
    if what == "off":
        db.execute("UPDATE users SET no_promo=1 WHERE user_id=?", (cb.from_user.id,))
        db.commit()
        return await cb.answer("Добре, більше не нагадуватиму.", show_alert=True)
    await cb.answer()
    await send_tariffs(cb.from_user, cb.message.chat.id)


# ---------- щоденна зведення адміну ----------
def report_text(now=None):
    now = int(now or time.time())
    since = now - 86400

    def one(sql, *args):
        return db.execute(sql, args).fetchone()[0]

    new_users = one("SELECT COUNT(*) FROM users WHERE created_ts>?", since)
    trials = one("SELECT COUNT(*) FROM users WHERE trial_ts>?", since)
    parses = one("SELECT COUNT(*) FROM parse_log WHERE ts>?", since)
    stars, n1 = db.execute(
        "SELECT COALESCE(SUM(stars),0), COUNT(*) FROM payments WHERE ts>?", (since,)
    ).fetchone()
    uah, n2 = db.execute(
        "SELECT COALESCE(SUM(uah),0), COUNT(*) FROM uah_payments "
        "WHERE status='approved' AND ts>?", (since,)
    ).fetchone()
    pending = one("SELECT COUNT(*) FROM uah_payments WHERE status='pending'")
    active = one("SELECT COUNT(*) FROM users WHERE sub_until>?", now)
    week = now - 7 * 86400
    sent = one("SELECT COUNT(DISTINCT user_id) FROM nudges WHERE ts>?", week)
    bought = one(
        "SELECT COUNT(DISTINCT n.user_id) FROM nudges n WHERE n.ts>? AND ("
        "EXISTS(SELECT 1 FROM payments p WHERE p.user_id=n.user_id AND p.ts>=n.ts) OR "
        "EXISTS(SELECT 1 FROM uah_payments q WHERE q.user_id=n.user_id "
        "AND q.status='approved' AND q.ts>=n.ts))", week
    )
    pool = db.execute("SELECT status, cooldown_until FROM pool_accounts").fetchall()
    dead = sum(1 for st, _ in pool if st == "dead")
    paused = sum(1 for st, cd in pool if st != "dead" and (cd or 0) > now)
    lines = [
        "🗓 Зведення за 24 години",
        "",
        f"Нових користувачів: {new_users}",
        f"Пробних парсингів: {trials}",
        f"Усього парсингів: {parses}",
        f"Оплат: {n1 + n2} ({stars} ⭐ + {uah} грн, "
        f"≈{round(stars * STAR_UAH) + uah} грн)",
        f"Активних підписок: {active}",
        f"Чекають перевірки: {pending}",
        "",
        f"Нагадування за 7 днів: отримали {sent}, з них купили {bought}",
        f"Пул: готові {len(pool) - dead - paused}, на паузі {paused}, недоступні {dead}",
    ]
    if pool and dead == len(pool):
        lines.append("⚠️ У пулі не лишилося робочих акаунтів.")
    return "\n".join(lines)


async def report_tick():
    now = datetime.now(TZ)
    today = now.strftime("%Y-%m-%d")
    if REPORT_HOUR < 0 or now.hour < REPORT_HOUR or meta_get("last_report") == today:
        return
    meta_set("last_report", today)
    await notify_admins(report_text())


@dp.message(Command("report"), PRIVATE)
async def report_cmd(m: Message):
    if is_admin(m):
        await m.answer(report_text())


async def growth_loop():
    await asyncio.sleep(20)
    while True:
        for name, tick in (("report", report_tick), ("nudge", nudge_tick)):
            try:
                await tick()
            except Exception as e:
                logging.exception("Помилка %s", name)
                await notify_problem(name, f"⚠️ Збій ({name}): {e}")
        await asyncio.sleep(900)


# ---------- оплата гривнами (monobank) ----------
class UahPay(StatesGroup):
    receipt = State()


@dp.callback_query(F.data.startswith("uah:"))
async def uah_plan(cb: CallbackQuery, state: FSMContext):
    key = cb.data.split(":", 1)[1]
    if key not in SALE_PLANS or not MONO_ON:
        return await cb.answer("Невідомий тариф", show_alert=True)
    uid = cb.from_user.id
    amount = uah_for(uid, key)
    cur = db.execute(
        "INSERT INTO uah_payments(user_id, plan, uah, ts, promo, status) "
        "VALUES(?,?,?,?,?,'new')",
        (uid, key, amount, int(time.time()), applied_promo(uid)),
    )
    db.commit()
    order = cur.lastrowid
    await state.set_state(UahPay.receipt)
    await state.update_data(order=order)

    where = []
    if MONO_CARD:
        where.append(f"картка monobank: <code>{MONO_CARD}</code>")
    if MONO_JAR:
        where.append(f"банка: {MONO_JAR}")
    await cb.message.answer(
        f"Замовлення <b>#{order}</b>: {PLANS[key][0]} днів за <b>{amount} грн</b>\n\n"
        "Переведіть суму:\n" + "\n".join(where) + "\n\n"
        f"У коментарі до переказу вкажіть: <code>P{order}</code>\n\n"
        "Після оплати надішліть сюди скриншот квитанції. "
        "Підписка ввімкнеться після перевірки. Скасування: /cancel",
        parse_mode="HTML",
        disable_web_page_preview=True,
    )
    await cb.answer()


@dp.message(UahPay.receipt, F.photo | F.document)
async def uah_receipt(m: Message, state: FSMContext):
    order = (await state.get_data()).get("order")
    touch_user(m.from_user)
    row = db.execute(
        "SELECT user_id, plan, uah, status FROM uah_payments WHERE id=?", (order,)
    ).fetchone()
    if not row or row[3] not in ("new", "pending"):
        await state.clear()
        return await m.answer("Замовлення не знайдено. Почніть заново: /buy")
    uid, key, amount, _ = row
    who = f"@{m.from_user.username}" if m.from_user.username else m.from_user.full_name
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="✅ Підтвердити", callback_data=f"uok:{order}"),
        InlineKeyboardButton(text="❌ Відхилити", callback_data=f"uno:{order}"),
    ]])
    caption = (f"💳 Оплата гривнями #{order}\n"
               f"Від: {who} (id {uid})\n"
               f"Тариф: {PLANS[key][0]} днів, {amount} грн\n"
               f"Коментар має бути: P{order}")
    # статус міняємо до відправки, щоб кнопки адміна одразу працювали
    db.execute("UPDATE uah_payments SET status='pending' WHERE id=?", (order,))
    db.commit()
    delivered = False
    for admin in ADMIN_IDS:
        try:
            await m.copy_to(admin, caption=caption, reply_markup=kb)
            delivered = True
        except Exception as e:
            logging.warning("Не вдалося надіслати чек адміну %s: %s", admin, e)
    if not delivered:
        db.execute(
            "UPDATE uah_payments SET status='new' WHERE id=? AND status='pending'", (order,)
        )
        db.commit()
        return await m.answer("Не вдалося надіслати квитанцію. Спробуйте ще раз за кілька хвилин.")
    await state.clear()
    await m.answer("Квитанцію надіслано на перевірку. Очікуйте підтвердження.")


@dp.message(UahPay.receipt)
async def uah_receipt_wrong(m: Message):
    await m.answer("Надішліть скриншот квитанції (фото або файл) або /cancel.")


@dp.callback_query(F.data.startswith(("uok:", "uno:")))
async def uah_decide(cb: CallbackQuery):
    if cb.from_user.id not in ADMIN_IDS:
        return await cb.answer()
    action, order = cb.data.split(":", 1)
    row = db.execute(
        "SELECT user_id, plan, status, promo FROM uah_payments WHERE id=?",
        (int(order),),
    ).fetchone()
    if not row:
        return await cb.answer("Замовлення не знайдено", show_alert=True)
    uid, key, status, promo = row
    if status != "pending":
        return await cb.answer(f"Вже оброблено: {status}", show_alert=True)

    if action == "uok":
        db.execute(
            "UPDATE uah_payments SET status='approved', ts=? WHERE id=?",
            (int(time.time()), int(order)),
        )
        db.commit()
        new = extend_sub(uid, PLANS[key][0])
        consume_promo(uid, promo)
        clear_offer(uid)
        mark = "✅ Підтверджено"
        user_text = f"✅ Оплата #{order} підтверджена. Підписка активна до {fmt_date(new)}."
    else:
        db.execute("UPDATE uah_payments SET status='rejected' WHERE id=?", (int(order),))
        db.commit()
        mark = "❌ Відхилено"
        user_text = (f"❌ Оплата #{order} не підтверджена. "
                     "Якщо це помилка, зв'яжіться з адміністратором.")

    try:
        await bot.send_message(uid, user_text)
    except Exception:
        pass
    try:
        await cb.message.edit_caption(
            caption=(cb.message.caption or "") + f"\n\n{mark}", reply_markup=None
        )
    except Exception:
        pass
    await cb.answer(mark)
    if action == "uok":
        await reward_referrer(uid)


async def main():
    global _reminder_task, _backup_task, _startup_task, _monitor_task, _growth_task
    try:
        await bot.set_my_commands([
            BotCommand(command="start", description="Головне меню"),
            BotCommand(command="menu", description="Особистий кабінет"),
            BotCommand(command="buy", description="Тарифи та оплата"),
            BotCommand(command="login", description="Підключити свій акаунт"),
            BotCommand(command="faq", description="Поширені питання"),
            BotCommand(command="support", description="Підтримка"),
        ])
    except Exception:
        logging.warning("Не вдалося встановити команди меню")
    _reminder_task = asyncio.create_task(reminder_loop())
    _backup_task = asyncio.create_task(backup_loop())
    _startup_task = asyncio.create_task(startup_notice())
    _monitor_task = asyncio.create_task(monitor_loop())
    _growth_task = asyncio.create_task(growth_loop())
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())