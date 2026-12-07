#!/usr/bin/env python3
"""Skill 1: /trader-scanner — Live scanner for NSE India, US Stocks, and 24/7 Crypto."""
import argparse
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import load_config, get_chart_data, compute_atr, save_state


def scan_symbol(symbol, demo=False):
    data = get_chart_data(symbol, range_str="5d", interval="5m", demo=demo)
    bars = data["bars"]
    if len(bars) < 20:
        return None
    today = bars[-1]["dt"][:10]
    today_bars = [b for b in bars if b["dt"].startswith(today)]
    if len(today_bars) < 6:
        today_bars = bars[-20:]
    orb_bars = today_bars[:3]
    orb_high = max(b["high"] for b in orb_bars)
    orb_low = min(b["low"] for b in orb_bars)
    last = today_bars[-1]
    prev_close = bars[-len(today_bars) - 1]["close"] if len(bars) > len(today_bars) else today_bars[0]["open"]
    chg_pct = round(((last["close"] - prev_close) / max(1e-9, prev_close)) * 100, 2)
    avg_vol = sum(b["volume"] for b in bars[-30:]) / max(1, len(bars[-30:]))
    rvol = round(last["volume"] / max(1.0, avg_vol), 2)
    atr = compute_atr(bars, 14)

    setup = "Consolidation"
    score = 50
    if last["close"] > orb_high:
        setup = "ORB Breakout (Long)"
        score = min(98, int(72 + rvol * 8 + max(0, chg_pct) * 3))
    elif last["close"] < orb_low:
        setup = "ORB Breakdown (Short)"
        score = min(95, int(68 + rvol * 7 + abs(min(0, chg_pct)) * 3))
    elif chg_pct < -1.5 and last["close"] > last["open"]:
        setup = "Oversold Bounce"
        score = min(90, int(65 + rvol * 6))
    elif chg_pct > 1.0:
        setup = "Bull Flag Watch"
        score = min(88, int(64 + rvol * 5))

    return {
        "symbol": symbol,
        "price": last["close"],
        "change_pct": chg_pct,
        "orb_high": round(orb_high, 4),
        "orb_low": round(orb_low, 4),
        "atr": atr,
        "rvol": rvol,
        "setup": setup,
        "score": score,
        "source": data["source"],
    }


def run_scanner(market=None, demo=False):
    cfg = load_config()
    mkt = (market or cfg.get("market", "NSE")).upper()
    if mkt == "CRYPTO":
        symbols = cfg["crypto_watchlist"]
    elif mkt == "US":
        symbols = cfg["us_watchlist"]
    else:
        symbols = cfg["nse_watchlist"]
    results = []
    for sym in symbols:
        res = scan_symbol(sym, demo=demo)
        if res:
            results.append(res)
    results.sort(key=lambda x: x["score"], reverse=True)
    save_state("scanner_results", {"market": mkt, "results": results})
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--market", default=None, choices=["NSE", "US", "CRYPTO"])
    p.add_argument("--demo", action="store_true")
    args = p.parse_args()
    rows = run_scanner(args.market, args.demo)
    print(f"=== /trader-scanner ({len(rows)} assets scanned) ===")
    for r in rows[:8]:
        print(f"{r['symbol']:14} Price: {r['price']:10.2f}  Chg: {r['change_pct']:+6.2f}%  RVOL: {r['rvol']:4.2f}x  Score: {r['score']:2d}  [{r['setup']}] ({r['source']})")
