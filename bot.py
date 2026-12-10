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
    for admin in ADMIN_IDS:
        try:
            await m.copy_to(admin, caption=caption, reply_markup=kb)
        except Exception as e:
            logging.warning("Не вдалося надіслати чек адміну %s: %s", admin, e)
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


# ---------- діагностика та резервна відповідь на /start ----------
# Основний обробник /start розташований вище. Цей резервний обробник
# спрацює лише якщо основний не підійшов до повідомлення.
@dp.message(PRIVATE, Command("start"))
async def start_fallback(m: Message, command: CommandObject):
    logging.warning(
        "Резервний /start: основний обробник не спрацював; user_id=%s",
        m.from_user.id if m.from_user else None,
    )
    if m.from_user:
        touch_user(m.from_user)
    await m.answer(HELP, parse_mode="HTML")


async def main():
    global _reminder_task, _backup_task, _startup_task
    _reminder_task = asyncio.create_task(reminder_loop())
    _backup_task = asyncio.create_task(backup_loop())
    _startup_task = asyncio.create_task(startup_notice())
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())