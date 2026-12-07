#!/usr/bin/env python3
"""Skill 8: /trader-broker — Paper order executor with mandatory Risk PASS + human YES gate."""
import datetime
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import load_config, load_state, save_state


def execute_paper_order(confirm_yes=False):
    cfg = load_config()
    plan = load_state("trade_plan")
    sizing = load_state("position_sizing")
    risk = load_state("risk_check")
    if not risk or not risk.get("approved"):
        raise RuntimeError("ORDER BLOCKED: /trader-risk did not pass.")
    if not confirm_yes:
        return {"status": "AWAITING_CONFIRMATION", "message": f"Type YES to confirm PAPER {plan['side']} {sizing['recommended_qty']} {plan['symbol']} @ {plan['entry']}."}

    ledger = load_state("paper_ledger", {"realized_pnl_today": 0.0, "day_trades_5d": 0, "orders": []})
    order = {
        "order_id": f"PAPER-{len(ledger['orders']) + 1:04d}",
        "timestamp": datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        "mode": "PAPER" if cfg.get("paper", True) else "LIVE_SIM",
        "symbol": plan["symbol"], "side": plan["side"], "qty": sizing["recommended_qty"],
        "entry": plan["entry"], "stop_loss": plan["stop_loss"], "take_profit": plan["take_profit"], "status": "OPEN",
    }
    ledger["orders"].append(order)
    save_state("paper_ledger", ledger)
    return order
