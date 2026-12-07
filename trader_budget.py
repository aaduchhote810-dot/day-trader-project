#!/usr/bin/env python3
"""Skill 6: /trader-budget — Sizes stock shares (integer) or crypto units (fractional)."""
import math
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import load_config, load_state, save_state, is_crypto_symbol


def size_position(plan=None):
    cfg = load_config()
    plan = plan or load_state("trade_plan")
    if not plan:
        raise RuntimeError("No trade_plan.json found.")

    crypto = is_crypto_symbol(plan["symbol"])
    is_nse = plan["symbol"].upper().endswith(".NS")
    capital = float(cfg["crypto_capital_usd"] if crypto else (cfg["account_capital"] if is_nse else cfg["us_capital_usd"]))
    deployable = max(0.0, capital * (1.0 - float(cfg["cash_buffer_pct"]) / 100.0))
    max_pos_val = capital * (float(cfg["max_single_position_pct"]) / 100.0)
    max_risk_amt = capital * (float(cfg["max_risk_per_trade_pct"]) / 100.0)

    entry = float(plan["entry"])
    risk_per_unit = max(1e-6, float(plan["risk_per_share"]))
    raw_qty = min(max_risk_amt / risk_per_unit, min(deployable, max_pos_val) / max(1e-6, entry))
    qty = round(max(0.0001, raw_qty), 4) if crypto else max(1, int(math.floor(raw_qty)))

    sizing = {
        "symbol": plan["symbol"], "side": plan["side"], "is_crypto": crypto,
        "account_capital": capital, "recommended_qty": qty,
        "position_value": round(qty * entry, 2),
        "position_pct": round((qty * entry / capital) * 100, 2),
        "max_loss_at_stop": round(qty * risk_per_unit, 2),
        "max_loss_pct": round((qty * risk_per_unit / capital) * 100, 2),
        "potential_profit": round(qty * float(plan["reward_per_share"]), 2),
    }
    save_state("position_sizing", sizing)
    return sizing
