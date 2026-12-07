#!/usr/bin/env python3
"""Skill 4: /trader-exit — Builds a 3-TP bracket trade plan (Entry, SL, TP1, TP2, TP3)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import get_chart_data, compute_atr, save_state, is_crypto_symbol

def build_exit_plan(symbol, side="BUY", entry=None, rr=1.5, demo=False):
    data = get_chart_data(symbol, range_str="5d", interval="5m", demo=demo)
    bars = data["bars"]
    atr = compute_atr(bars, 14)
    last_px = bars[-1]["close"]
    digits = 5 if (is_crypto_symbol(symbol) and last_px < 1) else (4 if (is_crypto_symbol(symbol) and last_px < 15) else 2)
    entry_price = round(float(entry) if entry else last_px, digits)
    stop_dist = round(max(atr * 1.5, entry_price * (0.012 if is_crypto_symbol(symbol) else 0.006)), digits)
    sign = 1 if side.upper() == "BUY" else -1

    stop_loss = round(entry_price - sign * stop_dist, digits)
    tp1 = round(entry_price + sign * stop_dist * rr, digits)
    tp2 = round(entry_price + sign * stop_dist * (rr + 1.0), digits)
    tp3 = round(entry_price + sign * stop_dist * (rr + 2.5), digits)

    plan = {
        "symbol": symbol, "side": side.upper(), "entry": entry_price,
        "stop_loss": stop_loss, "take_profit": tp1, "tp1": tp1, "tp2": tp2, "tp3": tp3,
        "scale_out": {"tp1_pct": 40, "tp2_pct": 35, "tp3_pct": 25},
        "risk_per_share": round(abs(entry_price - stop_loss), digits),
        "reward_per_share": round(abs(tp1 - entry_price), digits),
        "reward_risk_ratio": round(abs(tp1 - entry_price) / max(1e-6, abs(entry_price - stop_loss)), 2),
        "atr": atr, "source": data["source"],
    }
    save_state("trade_plan", plan)
    return plan
