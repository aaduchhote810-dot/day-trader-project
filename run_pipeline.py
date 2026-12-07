#!/usr/bin/env python3
"""End-to-End Orchestrator: Live NSE India, US Stocks & 24/7 Crypto 11-Skill System."""
import argparse
import datetime
import sys
import time
from trader_core import load_config, market_currency
from skills.trader_scanner import run_scanner
from skills.trader_news import fetch_news
from skills.trader_entry import evaluate_entry
from skills.trader_exit import build_exit_plan
from skills.trader_timemachine import run_timemachine
from skills.trader_budget import size_position
from skills.trader_risk import check_risk
from skills.trader_broker import execute_paper_order
from skills.trader_alerts import create_alerts_from_plan
from skills.trader_earnings import get_earnings_brief
from skills.trader_pelosi import fetch_congress_filings


def run_once(args):
    cfg = load_config()
    scan_rows = run_scanner(args.market, demo=args.demo)
    target_sym = args.symbol or scan_rows[0]["symbol"]
    sym_cur = market_currency(target_sym, cfg)

    print(f"\n=================================================================")
    print(f"  DAY TRADER 11-SKILL SYSTEM  |  {args.market or cfg['market']}  |  {datetime.datetime.now().strftime('%H:%M:%S')}")
    print(f"=================================================================")
    print(f"[1/11 SCANNER] Top: {target_sym} ({scan_rows[0]['source']}) | Scanned {len(scan_rows)} assets")

    news = fetch_news(target_sym, demo=args.demo, limit=3)
    print(f"[2/11 NEWS]    [{news[0]['sentiment']}] {news[0]['title'][:72]}")

    entry = evaluate_entry(target_sym, demo=args.demo)
    print(f"[3/11 ENTRY]   {entry['signal']} ({entry['side']}) @ {sym_cur}{entry['entry_price']} | ORB {entry['orb_low']}-{entry['orb_high']}")

    plan = build_exit_plan(target_sym, side=entry["side"], entry=entry["entry_price"], rr=args.rr, demo=args.demo)
    print(f"[4/11 EXIT]    Entry {sym_cur}{plan['entry']} | SL {sym_cur}{plan['stop_loss']} | TP1 {sym_cur}{plan['tp1']} | TP2 {sym_cur}{plan['tp2']} | TP3 {sym_cur}{plan['tp3']}")

    tm = run_timemachine(target_sym, side=plan["side"], entry=plan["entry"], stop=plan["stop_loss"], target=plan["take_profit"], replays=args.replays, demo=args.demo)
    print(f"[5/11 REPLAY]  {tm['replays']:,} runs -> TP: {tm['target_first_pct']}% | SL: {tm['stop_first_pct']}% | Open: {tm['open_at_close_pct']}% | EV: {tm['expected_value_r']:+.3f}R")

    sizing = size_position(plan)
    unit_lbl = "units" if sizing["is_crypto"] else "shares"
    print(f"[6/11 BUDGET]  Qty: {sizing['recommended_qty']} {unit_lbl} | Value: {sym_cur}{sizing['position_value']:,.2f} ({sizing['position_pct']}%) | Max Loss: {sym_cur}{sizing['max_loss_at_stop']:,.2f}")

    risk = check_risk(plan, sizing)
    print(f"[7/11 RISK]    Status: {risk['status']}")

    get_earnings_brief(target_sym, demo=args.demo)
    fetch_congress_filings(target_sym, demo=True)
    alerts = create_alerts_from_plan()
    print(f"[8-10/11]      Intel saved & {len(alerts)} alerts armed.")

    if risk["approved"] and entry["signal"] == "TRIGGERED" and not args.live:
        if args.auto_yes_paper:
            order = execute_paper_order(confirm_yes=True)
            print(f"[11/11 BROKER] PAPER ORDER LOGGED: {order['order_id']} ({order['side']} {order['qty']} {order['symbol']})")
        else:
            print(f"[11/11 BROKER] {execute_paper_order(confirm_yes=False)['message']}")
    elif entry["signal"] != "TRIGGERED":
        print("[11/11 BROKER] NO SIGNAL · WAIT (Entry breakout not confirmed yet).")
    elif not risk["approved"]:
        print("[11/11 BROKER] BLOCKED by Risk Manager.")


def main():
    p = argparse.ArgumentParser(description="Run the Live NSE + US + Crypto 11-Skill Day Trader System.")
    p.add_argument("--market", default="NSE", choices=["NSE", "US", "CRYPTO"])
    p.add_argument("--symbol", default=None, help="Ticker e.g. RELIANCE.NS, TSLA, BTCUSDT, ETHUSDT")
    p.add_argument("--rr", type=float, default=2.0)
    p.add_argument("--replays", type=int, default=10000)
    p.add_argument("--live", action="store_true", help="Continuous live market polling loop")
    p.add_argument("--interval", type=int, default=30, help="Seconds between live market polls")
    p.add_argument("--demo", action="store_true", help="Offline deterministic demo mode")
    p.add_argument("--auto-yes-paper", action="store_true")
    args = p.parse_args()

    if args.live:
        print(f"Starting LIVE market watcher every {args.interval}s (Press Ctrl+C to stop)...")
        try:
            while True:
                run_once(args)
                time.sleep(max(5, args.interval))
        except KeyboardInterrupt:
            print("\nStopped live market watcher.")
    else:
        run_once(args)


if __name__ == "__main__":
    main()
