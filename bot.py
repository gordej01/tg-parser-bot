import argparse
import asyncio
import logging
import os
import re
import shlex
import sqlite3
import sys
import time
from datetime import datetime, timedelta, timezone

from aiogram import Bot, Dispatcher, F
from aiogram.filters import Command, CommandObject, StateFilter
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.types import (
    BufferedInputFile, CallbackQuery, FSInputFile, InlineKeyboardButton,
    InlineKeyboardMarkup, LabeledPrice, Message, PreCheckoutQuery,
)
from cryptography.fernet import Fernet
from dotenv import load_dotenv
from telethon import TelegramClient
from telethon.errors import (
    ChatAdminRequiredError, FloodWaitError, PasswordHashInvalidError,
    PhoneCodeExpiredError, PhoneCodeInvalidError, PhoneNumberInvalidError,
    SessionPasswordNeededError,
)
from telethon.sessions import StringSession
from telethon.tl.functions.messages import CheckChatInviteRequest
from telethon.tl.types import ChannelParticipantsAdmins, ChatInviteAlready

load_dotenv()
logging.basicConfig(level=logging.INFO)

try:
    API_ID = int(os.environ["TG_API_ID"])
    API_HASH = os.environ["TG_API_HASH"]
    BOT_TOKEN = os.environ["BOT_TOKEN"]
    ADMIN_IDS = {int(x) for x in os.environ["ADMIN_ID"].split(",") if x.strip()}
    fernet = Fernet(os.environ["ENCRYPT_KEY"].encode())
except KeyError as e:
    sys.exit(f"В .env нет переменной {e}")
except ValueError as e:
    sys.exit(f"Неверное значение в .env: {e}")

# тарифы: ключ -> (дней, цена в звёздах)
PLANS = {
    "7":  (7,  int(os.getenv("PRICE_7",  "100"))),
    "30": (30, int(os.getenv("PRICE_30", "250"))),
    "90": (90, int(os.getenv("PRICE_90", "600"))),
}
# орієнтовна ціна в гривнях (тільки для показу, оплата зірками)
UAH = {
    "7":  int(os.getenv("UAH_7",  "79")),
    "30": int(os.getenv("UAH_30", "199")),
    "90": int(os.getenv("UAH_90", "449")),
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

MAX_MESSAGES = int(os.getenv("MAX_MESSAGES", "50000"))
MAX_PARALLEL = int(os.getenv("MAX_PARALLEL", "3"))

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
add_column("payments", "plan", "TEXT")
add_column("uah_payments", "promo", "TEXT")
db.executescript(
    """
    CREATE TABLE IF NOT EXISTS promos(
        code TEXT PRIMARY KEY, pct INTEGER,
        uses_left INTEGER, until INTEGER
    );
    CREATE TABLE IF NOT EXISTS promo_uses(
        code TEXT, user_id INTEGER, ts INTEGER,
        PRIMARY KEY(code, user_id)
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
            return max(pct, p)
    return pct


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


async def resolve_entity(client, target):
    h = invite_hash(target)
    if not h:
        return await client.get_entity(normalize(target))
    info = await client(CheckChatInviteRequest(h))
    if isinstance(info, ChatInviteAlready):
        return info.chat
    raise RuntimeError("Ваш аккаунт не состоит в этом чате. Сначала вступите в него.")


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


async def collect(uid, args, progress, st):
    """Собирает юзернеймы; промежуточный результат хранит в st."""
    _, enc = get_user(uid)
    if not enc:
        raise RuntimeError("Сначала войдите в аккаунт: /login")

    client = TelegramClient(
        StringSession(fernet.decrypt(enc).decode()),
        API_ID, API_HASH, flood_sleep_threshold=60,
    )
    await client.connect()
    try:
        if not await client.is_user_authorized():
            set_session(uid, None)
            raise RuntimeError("Сессия недействительна. Войдите заново: /login")

        cutoff = (
            datetime.now(timezone.utc) - timedelta(days=args.days)
            if args.days > 0 else None
        )
        limit = min(args.limit or MAX_MESSAGES, MAX_MESSAGES)

        entity = await resolve_entity(client, args.target)
        title = getattr(entity, "title", None) or args.target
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
        seen = 0
        last_edit = 0.0

        async for msg in client.iter_messages(entity, limit=limit):
            if cutoff and msg.date < cutoff:
                break
            if not msg.sender_id:
                continue
            seen += 1
            st["seen"] = seen

            if msg.sender_id not in admin_ids:
                sender = msg.sender
                if sender is not None and (
                    args.keep_bots or not getattr(sender, "bot", False)
                ):
                    username = getattr(sender, "username", None)
                    if username:
                        collected.setdefault(f"@{username}", None)

            now = time.monotonic()
            if seen % 500 == 0 and now - last_edit > 3:
                last_edit = now
                await progress(
                    f"⏳ Просмотрено: {seen} | юзернеймов: {len(collected)}"
                )

        return title, seen, list(collected)
    finally:
        await client.disconnect()


# ---------- основные команды ----------
HELP = (
    "<b>Парсер юзернеймов из Telegram-чатов</b>\n\n"
    "/login: войти в свой аккаунт (парсинг идёт от его имени)\n"
    "/logout: выйти и удалить сессию\n"
    "/buy: купить подписку\n"
    "/status: статус подписки и аккаунта\n"
    "/history: история оплат и ваша скидка\n"
    "/ref: пригласить друга и получить дни подписки\n"
    "/promo КОД: активировать промокод\n"
    "\n<b>Парсинг:</b> просто пришлите ссылку на чат или @username, "
    "настройки выберете кнопками.\n"
    "Или вручную: /parse &lt;чат&gt; --days 30 [--limit 0] [--keep-admins] [--keep-bots]\n\n"
    "Аккаунт должен состоять в чате. Нельзя использовать результат для спама."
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
    await m.answer(HELP, parse_mode="HTML")


@dp.message(Command("status"), PRIVATE)
async def status(m: Message):
    until, enc = get_user(m.from_user.id)
    if m.from_user.id in ADMIN_IDS:
        sub = "безлимит (админ)"
    else:
        sub = f"до {fmt_date(until)}" if until > time.time() else "нет"
    acc = "подключён" if enc else "не подключён"
    text = f"Подписка: {sub}\nАккаунт: {acc}"
    pct = discount_for(m.from_user.id)
    if pct:
        text += f"\nВаша скидка: {pct}%"
    nxt = next_loyalty(m.from_user.id)
    if nxt:
        text += f"\nЕщё {nxt[0]} оплат(ы) до скидки {nxt[1]}%"
    await m.answer(text)


# ---------- оплата (Telegram Stars) ----------
@dp.message(Command("buy"), PRIVATE)
async def buy(m: Message):
    touch_user(m.from_user)
    uid = m.from_user.id
    pct = discount_for(uid)
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(
            text=f"{days} дней: {price_for(uid, key)} ⭐ (≈{uah_for(uid, key)} грн)",
            callback_data=f"buy:{key}",
        )]
        for key, (days, _) in PLANS.items()
    ] + ([[InlineKeyboardButton(
        text="💳 Оплатить гривнами (monobank)", callback_data="uah"
    )]] if MONO_ON else []))
    text = "Выберите тариф:"
    if pct:
        text = f"🎁 Ваша скидка: {pct}%\n\n" + text
    nxt = next_loyalty(uid)
    if nxt:
        text += f"\n\nЕщё {nxt[0]} оплат(ы) до скидки {nxt[1]}%"
    text += "\nКнопки с ⭐: оплата в Telegram Stars."
    await m.answer(text, reply_markup=kb)


@dp.callback_query(F.data.startswith("buy:"))
async def buy_plan(cb: CallbackQuery):
    key = cb.data.split(":", 1)[1]
    if key not in PLANS:
        return await cb.answer("Неизвестный тариф", show_alert=True)
    days = PLANS[key][0]
    price = price_for(cb.from_user.id, key)
    await bot.send_invoice(
        chat_id=cb.from_user.id,
        title=f"Подписка на {days} дней",
        description="Доступ к парсингу чатов через ваш аккаунт",
        payload=f"sub:{key}:{applied_promo(cb.from_user.id) or ''}",
        currency="XTR",
        provider_token="",
        prices=[LabeledPrice(label=f"{days} дней", amount=price)],
    )
    await cb.answer()


@dp.pre_checkout_query()
async def pre_checkout(q: PreCheckoutQuery):
    key, _ = parse_payload(q.invoice_payload)
    ok = key in PLANS and q.total_amount == price_for(q.from_user.id, key)
    await q.answer(
        ok=ok,
        error_message=None if ok else "Тариф изменился, повторите /buy",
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
    await m.answer(f"✅ Оплачено. Подписка активна до {fmt_date(new)}.")
    note = f", промокод {promo}" if promo else ""
    await notify_admins(
        f"💰 {name_of(uid)} купил {days} дней за {p.total_amount} ⭐{note}"
    )
    await reward_referrer(uid)


@dp.message(Command("grant"), PRIVATE)
async def grant(m: Message, command: CommandObject):
    if m.from_user.id not in ADMIN_IDS:
        return
    try:
        uid, days = (int(x) for x in command.args.split())
    except Exception:
        return await m.answer("/grant <user_id> <дней>")
    new = extend_sub(uid, days)
    await m.answer(f"Подписка {uid} до {fmt_date(new)}")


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
    await state.clear()
    await m.answer("Отменено.")


@dp.message(Command("login"), PRIVATE)
async def login(m: Message, state: FSMContext):
    await drop_pending(m.from_user.id)
    await state.set_state(Login.phone)
    await m.answer(
        "Вход выполняется в ваш аккаунт, сессия хранится на сервере "
        "в зашифрованном виде. Выйти и удалить её можно командой /logout "
        "(также можно завершить сеанс в Telegram: Настройки → Устройства).\n\n"
        "Отправьте номер в формате +380XXXXXXXXX. Отмена: /cancel"
    )


@dp.message(Login.phone)
async def got_phone(m: Message, state: FSMContext):
    phone = (m.text or "").strip()
    client = TelegramClient(StringSession(), API_ID, API_HASH)
    await client.connect()
    try:
        sent = await client.send_code_request(phone)
    except PhoneNumberInvalidError:
        await client.disconnect()
        return await m.answer("Неверный номер. Попробуйте ещё раз или /cancel.")
    except FloodWaitError as e:
        await client.disconnect()
        await state.clear()
        return await m.answer(f"Слишком много попыток, подождите {e.seconds} сек.")
    except Exception as e:
        await client.disconnect()
        await state.clear()
        return await m.answer(f"Ошибка: {e}")

    pending_logins[m.from_user.id] = (client, phone, sent.phone_code_hash)
    await state.set_state(Login.code)
    await m.answer(
        "Код отправлен в Telegram. Введите его <b>через дефисы</b>, например "
        "<code>1-2-3-4-5</code>: если отправить код без разделителей, "
        "Telegram аннулирует его.",
        parse_mode="HTML",
    )


async def finish_login(m: Message, state: FSMContext, client):
    set_session(m.from_user.id, client.session.save())
    await client.disconnect()
    pending_logins.pop(m.from_user.id, None)
    await state.clear()
    await m.answer("✅ Аккаунт подключён. Теперь доступна команда /parse.")


@dp.message(Login.code)
async def got_code(m: Message, state: FSMContext):
    item = pending_logins.get(m.from_user.id)
    if not item:
        await state.clear()
        return await m.answer("Сессия входа устарела. Начните заново: /login")
    client, phone, code_hash = item
    code = re.sub(r"\D", "", m.text or "")
    try:
        await client.sign_in(phone, code, phone_code_hash=code_hash)
    except SessionPasswordNeededError:
        await state.set_state(Login.password)
        return await m.answer("Включена двухфакторная защита. Введите пароль 2FA:")
    except PhoneCodeInvalidError:
        return await m.answer("Неверный код. Попробуйте ещё раз.")
    except PhoneCodeExpiredError:
        await drop_pending(m.from_user.id)
        await state.clear()
        return await m.answer("Код истёк. Начните заново: /login")
    except Exception as e:
        await drop_pending(m.from_user.id)
        await state.clear()
        return await m.answer(f"Ошибка: {e}")
    await finish_login(m, state, client)


@dp.message(Login.password)
async def got_password(m: Message, state: FSMContext):
    item = pending_logins.get(m.from_user.id)
    if not item:
        await state.clear()
        return await m.answer("Сессия входа устарела. Начните заново: /login")
    client = item[0]
    try:
        await client.sign_in(password=m.text)
    except PasswordHashInvalidError:
        return await m.answer("Неверный пароль. Попробуйте ещё раз.")
    except Exception as e:
        await drop_pending(m.from_user.id)
        await state.clear()
        return await m.answer(f"Ошибка: {e}")
    try:
        await m.delete()  # убираем пароль из чата
    except Exception:
        pass
    await finish_login(m, state, client)


@dp.message(Command("logout"), PRIVATE)
async def logout(m: Message):
    _, enc = get_user(m.from_user.id)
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
    set_session(m.from_user.id, None)
    await m.answer("Вы вышли, сессия удалена.")


# ---------- парсинг ----------
running = {}   # user_id -> asyncio.Task текущего парсинга
wizard = {}    # user_id -> {"target": ..., "days": ...} пока выбирают кнопками

LINK_RE = re.compile(r"^((https?://)?t\.me/\S+|@[A-Za-z0-9_]{4,})$")
DAY_CHOICES = [("7 дней", 7), ("30 дней", 30), ("90 дней", 90), ("Всё время", 0)]


def period_text(days):
    return "всё время" if days == 0 else f"{days} дней"


def cancel_kb():
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="⛔ Остановить", callback_data="pcancel")
    ]])


async def check_access(uid, chat_id):
    """True, если можно парсить; иначе сам пишет пользователю причину."""
    if not has_sub(uid):
        await bot.send_message(chat_id, "Нужна подписка: /buy")
        return False
    if not get_user(uid)[1]:
        await bot.send_message(chat_id, "Сначала войдите в аккаунт: /login")
        return False
    if uid in busy_users:
        await bot.send_message(chat_id, "⚠️ У вас уже идёт парсинг.")
        return False
    return True


async def run_parse(chat_id, uid, args):
    if not await check_access(uid, chat_id):
        return
    busy_users.add(uid)
    st = {"title": args.target, "seen": 0, "names": {}}
    status_msg = await bot.send_message(
        chat_id, "⏳ Жду очереди…", reply_markup=cancel_kb()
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
                f"Telegram просит подождать {e.seconds} сек.", reply_markup=None
            )
        except Exception as e:
            return await status_msg.edit_text(f"❌ {e}", reply_markup=None)
    finally:
        running.pop(uid, None)
        busy_users.discard(uid)

    title, seen, names = st["title"], st["seen"], list(st["names"])
    head = "⛔ Остановлено. " if stopped else ""
    if not names:
        return await status_msg.edit_text(
            f"{head}Чат: {title}\nПросмотрено: {seen}. Юзернеймов не найдено.",
            reply_markup=None,
        )

    file = BufferedInputFile(
        "\n".join(names).encode("utf-8"),
        f"usernames_{sanitize_filename(title)}.txt",
    )
    note = "\n(частичный результат, парсинг остановлен)" if stopped else ""
    await bot.send_document(
        chat_id, file,
        caption=(f"Чат: {title}\nПросмотрено: {seen}\n"
                 f"Юзернеймов: {len(names)}{note}"),
    )
    await status_msg.edit_text(
        "⛔ Остановлено" if stopped else "✅ Готово", reply_markup=None
    )


@dp.callback_query(F.data == "pcancel")
async def parse_cancel(cb: CallbackQuery):
    task = running.get(cb.from_user.id)
    if not task or task.done():
        return await cb.answer("Парсинг уже завершён")
    task.cancel()
    await cb.answer("Останавливаю…")


async def start_wizard(m: Message, target):
    uid = m.from_user.id
    if not await check_access(uid, m.chat.id):
        return
    wizard[uid] = {"target": target}
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=t, callback_data=f"pd:{d}")
         for t, d in DAY_CHOICES[:2]],
        [InlineKeyboardButton(text=t, callback_data=f"pd:{d}")
         for t, d in DAY_CHOICES[2:]],
        [InlineKeyboardButton(text="✖️ Отмена", callback_data="pw:x")],
    ])
    await m.answer(
        f"Чат: {target}\n\nЗа какой период собрать юзернеймы?",
        reply_markup=kb, disable_web_page_preview=True,
    )


@dp.callback_query(F.data.startswith("pd:"))
async def wizard_days(cb: CallbackQuery):
    w = wizard.get(cb.from_user.id)
    if not w:
        return await cb.answer("Пришлите ссылку на чат заново", show_alert=True)
    w["days"] = int(cb.data.split(":", 1)[1])
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Да, убрать", callback_data="pa:1"),
         InlineKeyboardButton(text="Нет, оставить", callback_data="pa:0")],
        [InlineKeyboardButton(text="✖️ Отмена", callback_data="pw:x")],
    ])
    await cb.message.edit_text(
        f"Чат: {w['target']}\nПериод: {period_text(w['days'])}\n\n"
        "Убрать админов чата из списка?",
        reply_markup=kb, disable_web_page_preview=True,
    )
    await cb.answer()


@dp.callback_query(F.data.startswith("pa:"))
async def wizard_admins(cb: CallbackQuery):
    uid = cb.from_user.id
    w = wizard.pop(uid, None)
    if not w or "days" not in w:
        return await cb.answer("Пришлите ссылку на чат заново", show_alert=True)
    remove_admins = cb.data == "pa:1"
    args = argparse.Namespace(
        target=w["target"], days=w["days"], limit=0,
        keep_admins=not remove_admins, keep_bots=False,
    )
    await cb.message.edit_text(
        f"Чат: {w['target']}\nПериод: {period_text(w['days'])}\n"
        f"Админы: {'убираем' if remove_admins else 'оставляем'}",
        reply_markup=None, disable_web_page_preview=True,
    )
    await cb.answer()
    await run_parse(cb.message.chat.id, uid, args)


@dp.callback_query(F.data == "pw:x")
async def wizard_cancel(cb: CallbackQuery):
    wizard.pop(cb.from_user.id, None)
    await cb.message.edit_text("Отменено.", reply_markup=None)
    await cb.answer()


@dp.message(Command("parse"), PRIVATE)
async def parse(m: Message, command: CommandObject):
    raw = (command.args or "").strip()
    if not raw:
        return await m.answer(
            "Пришлите ссылку на чат (t.me/…) или @username, "
            "и я спрошу настройки кнопками."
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
    db.execute("INSERT OR IGNORE INTO users(user_id) VALUES(?)", (u.id,))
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
            logging.warning("Не удалось уведомить админа %s: %s", admin, e)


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
            f"🎉 Ваш приглашённый оплатил подписку! "
            f"Вам +{REF_DAYS} дней, подписка до {fmt_date(new)}.",
        )
    except Exception:
        pass


def plan_name(plan):
    return f"{PLANS[plan][0]} дней" if plan in PLANS else "—"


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
@dp.message(Command("history"), PRIVATE)
async def history(m: Message):
    uid = m.from_user.id
    touch_user(m.from_user)
    until, _ = get_user(uid)
    lines = payment_lines(uid)
    text = "🧾 Ваши оплаты:\n" + ("\n".join(lines) if lines else "пока нет")
    if uid in ADMIN_IDS:
        text += "\n\nПодписка: безлимит (админ)"
    else:
        sub = f"до {fmt_date(until)}" if until > time.time() else "нет"
        text += f"\n\nПодписка: {sub}"
    text += f"\nВаша скидка: {discount_for(uid)}%"
    nxt = next_loyalty(uid)
    if nxt:
        text += f"\nЕщё {nxt[0]} оплат(ы) до скидки {nxt[1]}%"
    await m.answer(text)


@dp.message(Command("ref"), PRIVATE)
async def ref(m: Message):
    uid = m.from_user.id
    touch_user(m.from_user)
    link = f"https://t.me/{await bot_username()}?start=ref{uid}"
    invited = db.execute(
        "SELECT COUNT(*) FROM users WHERE referrer=?", (uid,)
    ).fetchone()[0]
    paid_n = db.execute(
        "SELECT COUNT(*) FROM users WHERE referrer=? AND ref_rewarded=1", (uid,)
    ).fetchone()[0]
    await m.answer(
        f"🔗 Ваша ссылка:\n{link}\n\n"
        f"За каждого приглашённого, который оплатит подписку, "
        f"вы получите +{REF_DAYS} дней.\n\n"
        f"Приглашено: {invited}\nОплатили: {paid_n}",
        disable_web_page_preview=True,
    )


@dp.message(Command("promo"), PRIVATE)
async def promo(m: Message, command: CommandObject):
    uid = m.from_user.id
    touch_user(m.from_user)
    code = (command.args or "").strip().upper()
    if not code:
        return await m.answer("Использование: /promo КОД")
    pct = promo_valid(code, uid)
    if not pct:
        return await m.answer("Промокод недействителен, истёк или уже использован.")
    db.execute("UPDATE users SET promo=? WHERE user_id=?", (code, uid))
    db.commit()
    text = f"✅ Промокод {code} активирован: −{pct}% на следующую покупку. /buy"
    base = base_discount(uid)
    if base >= pct:
        text += (f"\nСейчас у вас уже есть скидка {base}%, она больше, "
                 "поэтому промокод пока не применяется.")
    await m.answer(text)


# ---------- для админов ----------
ADMIN_HELP = (
    "Команды админа:\n"
    "/stats: доход и статистика\n"
    "/top: топ-10 покупателей\n"
    "/user <id или @username>: всё о пользователе\n"
    "/backup: прислать копию базы\n"
    "/grant <id> <дней>: выдать подписку\n"
    "/newpromo КОД ПРОЦЕНТ [ЛИМИТ] [ДНЕЙ]: создать промокод\n"
    "   (ЛИМИТ 0 = без лимита, ДНЕЙ 0 = бессрочно)\n"
    "/promos: список промокодов\n"
    "/delpromo КОД: удалить промокод"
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
    for title, since in (("Сегодня", day0), ("7 дней", now - 7 * 86400),
                         ("30 дней", now - 30 * 86400), ("Всё время", 0)):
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
        f"Пользователей: {users_n}",
        f"Покупателей: {buyers}",
        f"Активных подписок: {active}",
        f"Популярный тариф: {plan_name(popular)}"
        + (f" ({counts[popular]} покупок)" if popular else ""),
        f"Заказов в грн ждут проверки: {pending}",
        "",
        f"⭐ пересчитаны в грн по курсу {STAR_UAH} (STAR_UAH в .env).",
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
        return await m.answer("Оплат пока нет.")
    ranked = sorted(
        totals.items(), key=lambda kv: kv[1][0] * STAR_UAH + kv[1][1], reverse=True
    )[:10]
    lines = ["🏆 Топ-10 покупателей\n"]
    for i, (uid, (s, u)) in enumerate(ranked, 1):
        lines.append(
            f"{i}. {name_of(uid)} ({uid}): {s} ⭐ + {u} грн "
            f"(≈{round(s * STAR_UAH) + u} грн), оплат: {paid_count(uid)}, "
            f"скидка {discount_for(uid)}%"
        )
    await m.answer("\n".join(lines))


@dp.message(Command("user"), PRIVATE)
async def user_info(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    arg = (command.args or "").strip()
    if not arg:
        return await m.answer("/user <id или @username>")
    if arg.lstrip("-").isdigit():
        uid = int(arg)
    else:
        row = db.execute(
            "SELECT user_id FROM users WHERE LOWER(uname)=?",
            (arg.lstrip("@").lower(),),
        ).fetchone()
        if not row:
            return await m.answer("Пользователь не найден в базе.")
        uid = row[0]

    row = db.execute(
        "SELECT sub_until, session, referrer, promo FROM users WHERE user_id=?",
        (uid,),
    ).fetchone()
    if not row:
        return await m.answer("Пользователь не найден в базе.")
    until, session, referrer, promo_code = row
    invited = db.execute(
        "SELECT COUNT(*) FROM users WHERE referrer=?", (uid,)
    ).fetchone()[0]
    sub = f"до {fmt_date(until)}" if until and until > time.time() else "нет"
    lines = [
        f"👤 {name_of(uid)} ({uid})",
        f"Подписка: {sub}",
        f"Аккаунт: {'подключён' if session else 'не подключён'}",
        f"Оплат: {paid_count(uid)}",
        f"Скидка: {discount_for(uid)}%",
        f"Активный промокод: {promo_code or 'нет'}",
        f"Пригласил его: {name_of(referrer) if referrer else 'никто'}",
        f"Пригласил сам: {invited}",
        "",
        "Оплаты:",
    ]
    lines += payment_lines(uid) or ["нет"]
    await m.answer("\n".join(lines))


@dp.message(Command("backup"), PRIVATE)
async def backup(m: Message):
    if not is_admin(m):
        return
    path = f"backup_{datetime.now().strftime('%Y-%m-%d_%H-%M')}.db"
    dst = sqlite3.connect(path)
    try:
        db.backup(dst)
    finally:
        dst.close()
    try:
        await m.answer_document(
            FSInputFile(path),
            caption=("Копия базы. Без ENCRYPT_KEY сессии в ней не расшифровать. "
                     "Никому не пересылайте."),
        )
    finally:
        os.remove(path)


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
            "/newpromo КОД ПРОЦЕНТ [ЛИМИТ] [ДНЕЙ]\n"
            "Например: /newpromo SALE20 20 50 14\n"
            "(20%, 50 активаций, действует 14 дней; 0 = без ограничения)"
        )
    until = int(time.time()) + days * 86400 if days > 0 else None
    db.execute(
        "INSERT OR REPLACE INTO promos(code, pct, uses_left, until) VALUES(?,?,?,?)",
        (code, pct, uses if uses > 0 else None, until),
    )
    db.commit()
    await m.answer(
        f"✅ Промокод {code}: −{pct}%, "
        f"активаций: {uses if uses > 0 else 'без лимита'}, "
        f"действует: {('до ' + fmt_date(until)) if until else 'бессрочно'}"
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
        return await m.answer("Промокодов нет. Создать: /newpromo")
    lines = ["🎟 Промокоды\n"]
    for code, pct, left, until, used in rows:
        left_s = "∞" if left is None else left
        until_s = fmt_date(until) if until else "бессрочно"
        expired = " (истёк)" if until and until < time.time() else ""
        lines.append(
            f"{code}: −{pct}%, использован {used} раз, осталось {left_s}, "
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
    await m.answer("Удалён." if cur.rowcount else "Такого промокода нет.")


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
                if uid not in ADMIN_IDS:
                    hours = max(1, (until - now) // 3600)
                    try:
                        await bot.send_message(
                            uid,
                            f"⏰ Подписка заканчивается примерно через {hours} ч. "
                            f"Продлить: /buy",
                        )
                    except Exception:
                        pass
                db.execute(
                    "UPDATE users SET reminded_until=? WHERE user_id=?", (until, uid)
                )
            db.commit()
        except Exception:
            logging.exception("Ошибка в напоминаниях")
        await asyncio.sleep(3600)


# ---------- оплата гривнами (monobank) ----------
class UahPay(StatesGroup):
    receipt = State()


@dp.callback_query(F.data == "uah")
async def uah_menu(cb: CallbackQuery):
    if not MONO_ON:
        return await cb.answer("Оплата гривнами отключена", show_alert=True)
    uid = cb.from_user.id
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(
            text=f"{days} дней: {uah_for(uid, key)} грн",
            callback_data=f"uah:{key}",
        )]
        for key, (days, _) in PLANS.items()
    ])
    await cb.message.answer("Тариф для оплаты гривнами:", reply_markup=kb)
    await cb.answer()


@dp.callback_query(F.data.startswith("uah:"))
async def uah_plan(cb: CallbackQuery, state: FSMContext):
    key = cb.data.split(":", 1)[1]
    if key not in PLANS or not MONO_ON:
        return await cb.answer("Неизвестный тариф", show_alert=True)
    uid = cb.from_user.id
    amount = uah_for(uid, key)
    cur = db.execute(
        "INSERT INTO uah_payments(user_id, plan, uah, ts, promo) "
        "VALUES(?,?,?,?,?)",
        (uid, key, amount, int(time.time()), applied_promo(uid)),
    )
    db.commit()
    order = cur.lastrowid
    await state.set_state(UahPay.receipt)
    await state.update_data(order=order)

    where = []
    if MONO_CARD:
        where.append(f"карта monobank: <code>{MONO_CARD}</code>")
    if MONO_JAR:
        where.append(f"банка: {MONO_JAR}")
    await cb.message.answer(
        f"Заказ <b>#{order}</b>: {PLANS[key][0]} дней за <b>{amount} грн</b>\n\n"
        "Переведите сумму:\n" + "\n".join(where) + "\n\n"
        f"В комментарии к переводу укажите: <code>P{order}</code>\n\n"
        "После оплаты отправьте сюда скриншот квитанции. "
        "Подписка включится после проверки. Отмена: /cancel",
        parse_mode="HTML",
        disable_web_page_preview=True,
    )
    await cb.answer()


@dp.message(UahPay.receipt, F.photo | F.document)
async def uah_receipt(m: Message, state: FSMContext):
    order = (await state.get_data()).get("order")
    await state.clear()
    touch_user(m.from_user)
    row = db.execute(
        "SELECT user_id, plan, uah, status FROM uah_payments WHERE id=?", (order,)
    ).fetchone()
    if not row or row[3] != "pending":
        return await m.answer("Заказ не найден. Начните заново: /buy")
    uid, key, amount, _ = row
    who = f"@{m.from_user.username}" if m.from_user.username else m.from_user.full_name
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="✅ Подтвердить", callback_data=f"uok:{order}"),
        InlineKeyboardButton(text="❌ Отклонить", callback_data=f"uno:{order}"),
    ]])
    caption = (f"💳 Оплата гривнами #{order}\n"
               f"От: {who} (id {uid})\n"
               f"Тариф: {PLANS[key][0]} дней, {amount} грн\n"
               f"Комментарий должен быть: P{order}")
    for admin in ADMIN_IDS:
        try:
            await m.copy_to(admin, caption=caption, reply_markup=kb)
        except Exception as e:
            logging.warning("Не удалось отправить чек админу %s: %s", admin, e)
    await m.answer("Квитанция отправлена на проверку. Ожидайте подтверждения.")


@dp.message(UahPay.receipt)
async def uah_receipt_wrong(m: Message):
    await m.answer("Отправьте скриншот квитанции (фото или файл) или /cancel.")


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
        return await cb.answer("Заказ не найден", show_alert=True)
    uid, key, status, promo = row
    if status != "pending":
        return await cb.answer(f"Уже обработан: {status}", show_alert=True)

    if action == "uok":
        db.execute(
            "UPDATE uah_payments SET status='approved', ts=? WHERE id=?",
            (int(time.time()), int(order)),
        )
        db.commit()
        new = extend_sub(uid, PLANS[key][0])
        consume_promo(uid, promo)
        mark = "✅ Подтверждено"
        user_text = f"✅ Оплата #{order} подтверждена. Подписка активна до {fmt_date(new)}."
    else:
        db.execute("UPDATE uah_payments SET status='rejected' WHERE id=?", (int(order),))
        db.commit()
        mark = "❌ Отклонено"
        user_text = (f"❌ Оплата #{order} не подтверждена. "
                     "Если это ошибка, свяжитесь с администратором.")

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
    global _reminder_task
    _reminder_task = asyncio.create_task(reminder_loop())
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())