#!/usr/bin/env python3
"""Core live data & state utilities for NSE, US Stocks, and 24/7 Crypto (stdlib only)."""
import datetime
import json
import os
import random
import urllib.parse
import urllib.request

ROOT_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(ROOT_DIR, "config.json")
STATE_DIR = os.path.join(ROOT_DIR, "trader_state")


def load_config():
    with open(CONFIG_PATH, "r", encoding="utf-8") as f:
        return json.load(f)


def save_state(name, data):
    os.makedirs(STATE_DIR, exist_ok=True)
    path = os.path.join(STATE_DIR, f"{name}.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
    return path


def load_state(name, default=None):
    path = os.path.join(STATE_DIR, f"{name}.json")
    if not os.path.exists(path):
        return default
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def is_crypto_symbol(symbol):
    s = symbol.upper()
    return s.endswith("USDT") or s.endswith("-USD")


def market_currency(symbol, cfg=None):
    if is_crypto_symbol(symbol):
        return "$"
    if symbol.upper().endswith(".NS") or symbol.upper().endswith(".BO"):
        return "₹"
    if cfg and cfg.get("market", "").upper() == "NSE":
        return "₹"
    return "$"


def fetch_binance_klines(symbol, interval="5m", limit=500, timeout=12):
    """Fetch live 24/7 crypto OHLCV candles from Binance public REST API (no API key)."""
    pair = symbol.upper().replace("-USD", "USDT")
    url = f"https://api.binance.com/api/v3/klines?symbol={urllib.parse.quote(pair)}&interval={interval}&limit={limit}"
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (DayTraderSystem/2.0)"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        rows = json.loads(resp.read().decode("utf-8"))
    bars = []
    for r in rows:
        ts_sec = int(r[0] // 1000)
        bars.append({
            "ts": ts_sec,
            "dt": datetime.datetime.fromtimestamp(ts_sec).strftime("%Y-%m-%d %H:%M"),
            "open": round(float(r[1]), 4),
            "high": round(float(r[2]), 4),
            "low": round(float(r[3]), 4),
            "close": round(float(r[4]), 4),
            "volume": round(float(r[5]), 2),
        })
    return {"symbol": pair, "meta": {"currency": "USD", "exchange": "BINANCE"}, "bars": bars, "source": "binance_live"}


def fetch_yahoo_chart(symbol, range_str="5d", interval="5m", timeout=12):
    """Fetch live OHLCV candles from Yahoo Finance v8 public chart endpoint (no API key)."""
    y_sym = symbol.upper().replace("USDT", "-USD") if symbol.upper().endswith("USDT") else symbol
    headers = {"User-Agent": "Mozilla/5.0 (compatible; DayTraderSystem/2.0)"}
    urls = [
        f"https://query2.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(y_sym)}?range={range_str}&interval={interval}",
        f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(y_sym)}?range={range_str}&interval={interval}",
    ]
    last_err = None
    for url in urls:
        try:
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = json.loads(resp.read().decode("utf-8"))
            res = raw["chart"]["result"][0]
            ts = res.get("timestamp", [])
            q = res["indicators"]["quote"][0]
            bars = []
            for i, t in enumerate(ts):
                o, h, l, c, v = q["open"][i], q["high"][i], q["low"][i], q["close"][i], q["volume"][i]
                if None in (o, h, l, c):
                    continue
                bars.append({
                    "ts": t,
                    "dt": datetime.datetime.fromtimestamp(t).strftime("%Y-%m-%d %H:%M"),
                    "open": round(float(o), 4 if is_crypto_symbol(symbol) else 2),
                    "high": round(float(h), 4 if is_crypto_symbol(symbol) else 2),
                    "low": round(float(l), 4 if is_crypto_symbol(symbol) else 2),
                    "close": round(float(c), 4 if is_crypto_symbol(symbol) else 2),
                    "volume": int(v or 0),
                })
            return {"symbol": symbol, "meta": res.get("meta", {}), "bars": bars, "source": "yahoo_live"}
        except Exception as exc:
            last_err = exc
    raise RuntimeError(f"Could not fetch {symbol} from Yahoo Finance: {last_err}")


def generate_demo_bars(symbol, num_sessions=60, bars_per_session=75, seed=None):
    """Deterministic realistic 5-minute OHLCV generator for offline/demo testing."""
    rng = random.Random(seed if seed is not None else sum(ord(ch) for ch in symbol))
    base_map = {
        "RELIANCE.NS": 1340.0, "TCS.NS": 4120.0, "INFY.NS": 1890.0, "HDFCBANK.NS": 1760.0,
        "SBIN.NS": 845.0, "TATAMOTORS.NS": 965.0, "TSLA": 364.18, "NVDA": 142.50,
        "AAPL": 238.40, "MSFT": 445.20,
        "BTCUSDT": 98500.0, "ETHUSDT": 3420.0, "SOLUSDT": 218.5, "BNBUSDT": 685.0,
        "XRPUSDT": 2.42, "DOGEUSDT": 0.39, "ADAUSDT": 1.08, "AVAXUSDT": 44.5
    }
    price = base_map.get(symbol.upper(), 500.0 if symbol.endswith(".NS") else 150.0)
    crypto = is_crypto_symbol(symbol)
    digits = 4 if (crypto and price < 10) else 2
    bars = []
    start_day = datetime.date.today() - datetime.timedelta(days=num_sessions + 25)
    day_cursor = start_day
    sessions_built = 0
    while sessions_built < num_sessions:
        if crypto or day_cursor.weekday() < 5:
            open_time = datetime.datetime.combine(day_cursor, datetime.time(0, 0) if crypto else datetime.time(9, 15 if symbol.endswith(".NS") else 9, 30))
            for b in range(bars_per_session):
                t = open_time + datetime.timedelta(minutes=5 * b)
                vol_mult = 1.8 if crypto else (1.6 if b < 6 else 1.0)
                ret = rng.gauss(0.00009, 0.0024 * vol_mult)
                o = price
                c = max(0.001, o * (1.0 + ret))
                spread = abs(rng.gauss(0, 0.0018 * vol_mult)) * o
                h = max(o, c) + spread
                l = max(0.0005, min(o, c) - spread)
                v = int(rng.randint(80000, 320000) * vol_mult)
                bars.append({
                    "ts": int(t.timestamp()),
                    "dt": t.strftime("%Y-%m-%d %H:%M"),
                    "open": round(o, digits),
                    "high": round(h, digits),
                    "low": round(l, digits),
                    "close": round(c, digits),
                    "volume": v,
                })
                price = c
            sessions_built += 1
        day_cursor += datetime.timedelta(days=1)
    return {"symbol": symbol, "meta": {"currency": "USD" if crypto else ("INR" if symbol.endswith(".NS") else "USD")}, "bars": bars, "source": "demo_offline"}


def get_chart_data(symbol, range_str="5d", interval="5m", demo=False):
    if demo:
        sessions = 60 if "60d" in range_str else 5
        return generate_demo_bars(symbol, num_sessions=sessions)
    if is_crypto_symbol(symbol):
        try:
            limit = 1000 if "60d" in range_str else 120
            return fetch_binance_klines(symbol, interval=interval, limit=limit)
        except Exception:
            pass
    try:
        return fetch_yahoo_chart(symbol, range_str=range_str, interval=interval)
    except Exception:
        sessions = 60 if "60d" in range_str else 5
        return generate_demo_bars(symbol, num_sessions=sessions)


def compute_atr(bars, period=14):
    if len(bars) < period + 1:
        return round(bars[-1]["close"] * 0.01, 4) if bars else 1.0
    trs = []
    for i in range(1, len(bars)):
        h, l, pc = bars[i]["high"], bars[i]["low"], bars[i - 1]["close"]
        trs.append(max(h - l, abs(h - pc), abs(l - pc)))
    return round(sum(trs[-period:]) / period, 4)
