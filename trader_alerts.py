#!/usr/bin/env python3
"""Skill 9: /trader-alerts — Price target, stop-loss, and session-close alerts (24/7 aware for crypto)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import load_config, load_state, save_state, is_crypto_symbol


def create_alerts_from_plan():
    cfg = load_config()
    plan = load_state("trade_plan")
    alerts = [
        {"symbol": plan["symbol"], "type": "TAKE_PROFIT", "price": plan["take_profit"], "active": True},
        {"symbol": plan["symbol"], "type": "STOP_LOSS", "price": plan["stop_loss"], "active": True},
    ]
    if is_crypto_symbol(plan["symbol"]):
        alerts.append({"symbol": plan["symbol"], "type": "MARKET_HOURS", "note": "24/7 Crypto — monitor 8h funding & UTC daily close", "active": True})
    else:
        flat_time = cfg["flat_by_time_ist"] if plan["symbol"].endswith(".NS") else cfg["flat_by_time_et"]
        alerts.append({"symbol": plan["symbol"], "type": "FLAT_BY_CLOSE", "time": flat_time, "active": True})
    save_state("alerts", alerts)
    return alerts
