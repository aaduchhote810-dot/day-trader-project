#!/usr/bin/env python3
"""Skill 1: /trader-scanner — Whole-market Binance USDT scanner + broad NSE/US scanner."""
import argparse, json, math, os, sys, urllib.request
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import load_config, get_chart_data, compute_atr, save_state

STABLES = {"USDCUSDT","FDUSDUSDT","TUSDUSDT","USDPUSDT","BUSDUSDT","EURUSDT","DAIUSDT","USDEUSDT"}

def fetch_whole_binance_top_movers(min_vol=5000000, top_n=12):
    req = urllib.request.Request("https://api.binance.com/api/v3/ticker/24hr", headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=12) as resp:
        rows = json.loads(resp.read().decode("utf-8"))
    candidates = []
    for r in rows:
        sym = r.get("symbol", "")
        if not sym.endswith("USDT") or sym in STABLES:
            continue
        qv = float(r.get("quoteVolume") or 0)
        last = float(r.get("lastPrice") or 0)
        chg = float(r.get("priceChangePercent") or 0)
        hi = float(r.get("highPrice") or last)
        lo = float(r.get("lowPrice") or last)
        if qv < min_vol or last <= 0:
            continue
        range_pct = ((hi - lo) / max(1e-9, lo)) * 100
        score = min(99, int(60 + min(26, abs(chg) * 2.2) + min(13, math.log10(max(1, qv / 1e6)) * 5)))
        candidates.append((score, sym, qv, chg, range_pct))
    candidates.sort(reverse=True)
    return [c[1] for c in candidates[:top_n]], len(candidates)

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

    setup, score = "Consolidation", 50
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
        "symbol": symbol, "price": last["close"], "change_pct": chg_pct,
        "orb_high": round(orb_high, 5), "orb_low": round(orb_low, 5),
        "atr": atr, "rvol": rvol, "setup": setup, "score": score, "source": data["source"],
    }

def run_scanner(market=None, demo=False):
    cfg = load_config()
    mkt = (market or cfg.get("market", "NSE")).upper()
    scanned_universe = 0
    if mkt == "CRYPTO":
        symbols = cfg["crypto_watchlist"]
        if not demo and cfg.get("scan_whole_crypto_market", True):
            try:
                symbols, scanned_universe = fetch_whole_binance_top_movers(cfg.get("min_crypto_24h_vol_usd", 5000000), 10)
            except Exception:
                scanned_universe = len(symbols)
        else:
            scanned_universe = len(symbols)
    elif mkt == "US":
        symbols = cfg["us_watchlist"]; scanned_universe = len(symbols)
    else:
        symbols = cfg["nse_watchlist"]; scanned_universe = len(symbols)
    results = [r for s in symbols if (r := scan_symbol(s, demo=demo))]
    results.sort(key=lambda x: x["score"], reverse=True)
    save_state("scanner_results", {"market": mkt, "universe_scanned": scanned_universe, "results": results})
    return results
