#!/usr/bin/env python3
"""Skill 4: /trader-exit — Builds a bracket trade plan (Entry, Stop Loss, Take Profit, R:R)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import get_chart_data, compute_atr, save_state, is_crypto_symbol


def build_exit_plan(symbol, side="BUY", entry=None, rr=2.0, demo=False):
    data = get_chart_data(symbol, range_str="5d", interval="5m", demo=demo)
    bars = data["bars"]
    atr = compute_atr(bars, 14)
    digits = 4 if (is_crypto_symbol(symbol) and bars[-1]["close"] < 10) else 2
    entry_price = round(float(entry) if entry else bars[-1]["close"], digits)
    stop_dist = round(max(atr * 1.5, entry_price * (0.012 if is_crypto_symbol(symbol) else 0.006)), digits)

    if side.upper() == "BUY":
        stop_loss = round(entry_price - stop_dist, digits)
        take_profit = round(entry_price + stop_dist * rr, digits)
    else:
        stop_loss = round(entry_price + stop_dist, digits)
        take_profit = round(entry_price - stop_dist * rr, digits)

    plan = {
        "symbol": symbol, "side": side.upper(), "entry": entry_price,
        "stop_loss": stop_loss, "take_profit": take_profit,
        "risk_per_share": round(abs(entry_price - stop_loss), digits),
        "reward_per_share": round(abs(take_profit - entry_price), digits),
        "reward_risk_ratio": round(abs(take_profit - entry_price) / max(1e-6, abs(entry_price - stop_loss)), 2),
        "atr": atr, "source": data["source"],
    }
    save_state("trade_plan", plan)
    return plan
