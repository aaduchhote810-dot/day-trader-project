#!/usr/bin/env python3
"""Skill 7: /trader-risk — Hard pre-trade risk gatekeeper."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import load_config, load_state, save_state


def check_risk(plan=None, sizing=None):
    cfg = load_config()
    plan = plan or load_state("trade_plan")
    sizing = sizing or load_state("position_sizing")
    ledger = load_state("paper_ledger", {"realized_pnl_today": 0.0, "day_trades_5d": 0})
    daily_loss_limit = sizing["account_capital"] * (cfg["max_daily_loss_pct"] / 100.0)

    checks = [
        ("Risk per trade <= limit", sizing["max_loss_pct"] <= cfg["max_risk_per_trade_pct"] + 0.05, f"{sizing['max_loss_pct']}% vs {cfg['max_risk_per_trade_pct']}%"),
        ("Position size <= cap", sizing["position_pct"] <= cfg["max_single_position_pct"] + 0.05, f"{sizing['position_pct']}% vs {cfg['max_single_position_pct']}%"),
        ("Reward:Risk >= minimum", plan["reward_risk_ratio"] >= cfg["min_reward_risk_ratio"], f"{plan['reward_risk_ratio']}:1 vs {cfg['min_reward_risk_ratio']}:1"),
        ("Daily loss limit intact", (-ledger.get("realized_pnl_today", 0.0)) < daily_loss_limit, f"Today PnL: {ledger.get('realized_pnl_today', 0.0)}"),
        ("Paper mode safety", cfg.get("paper", True) is True, "Paper trading enabled"),
    ]
    passed = all(ok for _, ok, _ in checks[:4])
    report = {
        "symbol": plan["symbol"], "approved": passed, "status": "PASS" if passed else "BLOCKED",
        "checks": [{"rule": r, "passed": ok, "detail": d} for r, ok, d in checks],
    }
    save_state("risk_check", report)
    return report
