#!/usr/bin/env python3
"""Skill 3: /trader-entry — Watches 5m bars for an Opening Range Breakout entry trigger."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import get_chart_data, save_state


def evaluate_entry(symbol, demo=False):
    data = get_chart_data(symbol, range_str="5d", interval="5m", demo=demo)
    bars = data["bars"]
    today = bars[-1]["dt"][:10]
    today_bars = [b for b in bars if b["dt"].startswith(today)]
    if len(today_bars) < 5:
        today_bars = bars[-20:]
    orb = today_bars[:3]
    orb_high = round(max(b["high"] for b in orb), 4)
    orb_low = round(min(b["low"] for b in orb), 4)
    last = today_bars[-1]

    if last["close"] > orb_high:
        signal, side = "TRIGGERED", "BUY"
        reason = f"5m close ({last['close']}) broke above Opening Range high ({orb_high})."
    elif last["close"] < orb_low:
        signal, side = "TRIGGERED", "SELL"
        reason = f"5m close ({last['close']}) broke below Opening Range low ({orb_low})."
    else:
        signal, side = "WAITING", "BUY"
        reason = f"Price ({last['close']}) inside Opening Range ({orb_low} - {orb_high})."

    result = {
        "symbol": symbol, "signal": signal, "side": side, "entry_price": last["close"],
        "orb_high": orb_high, "orb_low": orb_low, "bar_time": last["dt"],
        "source": data["source"], "reason": reason,
    }
    save_state("entry_signal", result)
    return result
