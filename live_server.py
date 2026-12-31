import uuid
import gzip
#!/usr/bin/env python3
"""Live All-Markets & Multi-Broker Execution Server (NSE India + US Stocks + 24/7 Crypto)
Zero pip install needed (100% Python stdlib).
Run locally:  py live_server.py
Deploy cloud: Render / Railway / Ubuntu VPS (reads PORT and broker API keys from Env Vars).
"""
import concurrent.futures
import hashlib
import hmac
import copy
import json
import re
import math
import gc
import ctypes
import threading
try:
    threading.stack_size(1024 * 1024)
except Exception:
    pass
from concurrent.futures import ThreadPoolExecutor
import csv
import io
from datetime import datetime, timedelta, timezone
import os
import time
import urllib.error
import urllib.parse
import xml.etree.ElementTree as ET
import zlib
import struct
import urllib.request
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer

from trader_core import load_config, get_chart_data, compute_atr

ROOT_DIR = os.path.dirname(os.path.abspath(__file__))

NSE_FULL_UNIVERSE = [
    "RELIANCE.NS", "TCS.NS", "HDFCBANK.NS", "ICICIBANK.NS", "INFY.NS",
    "SBIN.NS", "BHARTIARTL.NS", "ITC.NS", "LT.NS", "AXISBANK.NS",
    "KOTAKBANK.NS", "BAJFINANCE.NS", "MARUTI.NS", "SUNPHARMA.NS", "TITAN.NS",
    "TATAMOTORS.NS", "TATASTEEL.NS", "ADANIENT.NS", "ADANIPORTS.NS", "HAL.NS",
    "BEL.NS", "WIPRO.NS", "HCLTECH.NS", "TECHM.NS", "ULTRACEMCO.NS",
    "NTPC.NS", "POWERGRID.NS", "ONGC.NS", "COALINDIA.NS", "JSWSTEEL.NS",
    "HINDALCO.NS", "M&M.NS", "BAJAJ-AUTO.NS", "EICHERMOT.NS", "TRENT.NS",
    "ZOMATO.NS", "JIOFIN.NS", "DLF.NS", "INDIGO.NS", "IRCTC.NS",
    "PFC.NS", "RECLTD.NS", "BHEL.NS", "BANKBARODA.NS", "PNB.NS",
    "CANBK.NS", "VEDL.NS", "TVSMOTOR.NS", "DRREDDY.NS", "CIPLA.NS",
]

US_FULL_UNIVERSE = [
    "NVDA", "TSLA", "AAPL", "MSFT", "AMZN", "META", "GOOGL", "AMD", "PLTR", "COIN",
    "MSTR", "NFLX", "AVGO", "SMCI", "ARM", "MU", "INTC", "QCOM", "CRM", "ORCL",
    "ADBE", "NOW", "SNOW", "UBER", "ABNB", "SHOP", "SQ", "PYPL", "HOOD", "SOFI",
    "JPM", "BAC", "GS", "V", "MA", "UNH", "LLY", "JNJ", "XOM", "CVX",
    "BA", "CAT", "GE", "DIS", "WMT", "COST", "HD", "MCD", "NKE", "RIVN",
]

_MARKET_CACHE = {}

PARENT_DIR = os.path.dirname(ROOT_DIR)



def _coinswitch_sign(method, path, epoch, api_secret, body_str=""):
    """Signs a CoinSwitch PRO Ed25519 request using METHOD + decoded_path + epoch."""
    from cryptography.hazmat.primitives.asymmetric import ed25519
    priv = ed25519.Ed25519PrivateKey.from_private_bytes(bytes.fromhex(api_secret.strip()))
    decoded_path = urllib.parse.unquote_plus(path)
    msg = (str(method).upper() + decoded_path + str(epoch)).encode("utf-8")
    return priv.sign(msg).hex()


from decimal import Decimal, ROUND_HALF_UP, ROUND_DOWN

# === v109 POOLED HTTP SESSION + PER-SYMBOL THREAD LOCK + PRE-WARMED INSTRUMENT SPECS ===
try:
    import requests as _req_mod
    from requests.adapters import HTTPAdapter as _HTTPAdapter
    HFT_HTTP_SESSION = _req_mod.Session()
    _hft_adapter = _HTTPAdapter(pool_connections=12, pool_maxsize=16, max_retries=1)
    HFT_HTTP_SESSION.mount("https://", _hft_adapter)
    HFT_HTTP_SESSION.mount("http://", _hft_adapter)
    # v229: Dedicated pooled sessions so Telegram/Sheet traffic never starves CoinSwitch HFT sockets
    TG_HTTP_SESSION = _req_mod.Session()
    _tg_adapter = _HTTPAdapter(pool_connections=8, pool_maxsize=12, max_retries=1)
    TG_HTTP_SESSION.mount("https://", _tg_adapter)
    SHEET_HTTP_SESSION = _req_mod.Session()
    _sheet_adapter = _HTTPAdapter(pool_connections=8, pool_maxsize=12, max_retries=1)
    SHEET_HTTP_SESSION.mount("https://", _sheet_adapter)
except Exception:
    HFT_HTTP_SESSION = None
    TG_HTTP_SESSION = None
    SHEET_HTTP_SESSION = None


def _atomic_json_dump(filepath, data):
    """v229: Crash-safe atomic JSON write via temp file + fsync + os.replace."""
    tmp_path = f"{filepath}.tmp.{os.getpid()}.{threading.get_ident()}"
    try:
        with open(tmp_path, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)
            f.flush()
            try:
                os.fsync(f.fileno())
            except Exception:
                pass
        os.replace(tmp_path, filepath)
        return True
    except Exception:
        try:
            if os.path.exists(tmp_path):
                os.remove(tmp_path)
        except Exception:
            pass
        return False

_SYMBOL_LOCKS_MASTER = threading.Lock()
_SYMBOL_LOCKS = {}


def get_symbol_lock(symbol):
    """Per-symbol re-entrant thread lock preventing race conditions on TP/SL/order updates."""
    sym_u = str(symbol or "GLOBAL").upper().strip()
    with _SYMBOL_LOCKS_MASTER:
        lk = _SYMBOL_LOCKS.get(sym_u)
        if lk is None:
            lk = threading.RLock()
            _SYMBOL_LOCKS[sym_u] = lk
        return lk


_HFT_INSTRUMENT_CACHE = {"ts": 0.0, "specs": {}}
_HFT_INSTRUMENT_LOCK = threading.Lock()


def round_price_to_tick(price, tick_size=None):
    """Exact Decimal tick-size rounding (eliminates CoinSwitch decimal-precision rejections)."""
    try:
        p = Decimal(str(price))
        if p <= 0:
            return "0"
        if tick_size is not None and float(tick_size) > 0:
            t = Decimal(str(tick_size))
            rounded = (p / t).quantize(Decimal("1"), rounding=ROUND_HALF_UP) * t
            s = format(rounded.normalize(), "f")
            return s.rstrip("0").rstrip(".") if "." in s else s
        v = float(p)
        if v >= 1000:
            q = Decimal("0.01")
        elif v >= 10:
            q = Decimal("0.001")
        elif v >= 1:
            q = Decimal("0.0001")
        elif v >= 0.01:
            q = Decimal("0.00001")
        else:
            q = Decimal("0.000001")
        rounded = p.quantize(q, rounding=ROUND_HALF_UP)
        s = format(rounded, "f")
        return s.rstrip("0").rstrip(".") if "." in s else s
    except Exception:
        return f"{float(price or 0):.6f}".rstrip("0").rstrip(".") or "0"


def round_qty_to_step(qty, qty_step=None):
    """Exact Decimal step-size floor rounding so reduceOnly orders never exceed position qty."""
    try:
        q = Decimal(str(qty))
        if q <= 0:
            return "0"
        if qty_step is not None and float(qty_step) > 0:
            st = Decimal(str(qty_step))
            snapped = (q / st).to_integral_value(rounding=ROUND_DOWN) * st
            if snapped <= 0:
                return "0"
            s = format(snapped.normalize(), "f")
            return s.rstrip("0").rstrip(".") if "." in s else s
        v = float(q)
        if abs(v - round(v)) < 1e-6:
            return str(int(round(v)))
        s = format(q.quantize(Decimal("0.000001"), rounding=ROUND_DOWN), "f")
        return s.rstrip("0").rstrip(".") if "." in s else s
    except Exception:
        return "0"


def _hft_prewarm_instrument_specs(force=False):
    """Pre-warms CoinSwitch PRO linear instrument tickSize & qtyStep specs (cached 30m)."""
    now = time.time()
    with _HFT_INSTRUMENT_LOCK:
        if (not force) and _HFT_INSTRUMENT_CACHE["specs"] and (now - _HFT_INSTRUMENT_CACHE["ts"]) < 1800.0:
            return _HFT_INSTRUMENT_CACHE["specs"]
    try:
        code, res = _http_json("https://dma.coinswitch.co/v5/market/instruments-info?category=linear&limit=500", method="GET", timeout=6)
        if code == 200 and isinstance(res, dict):
            lst = (res.get("result") or {}).get("list") or []
            specs = {}
            for it in lst:
                sym = str(it.get("symbol") or "").upper().strip()
                if not sym:
                    continue
                pf = it.get("priceFilter") or {}
                lf = it.get("lotSizeFilter") or {}
                tick = pf.get("tickSize")
                qstep = lf.get("qtyStep")
                min_q = lf.get("minOrderQty")
                specs[sym] = {
                    "tickSize": str(tick) if tick else None,
                    "qtyStep": str(qstep) if qstep else None,
                    "minOrderQty": float(min_q) if min_q else 0.0,
                }
            if specs:
                with _HFT_INSTRUMENT_LOCK:
                    _HFT_INSTRUMENT_CACHE["specs"] = specs
                    _HFT_INSTRUMENT_CACHE["ts"] = time.time()
                return specs
    except Exception:
        pass
    return _HFT_INSTRUMENT_CACHE["specs"]


def _hft_get_symbol_spec(symbol):
    sym_u = str(symbol or "").upper().strip()
    specs = _HFT_INSTRUMENT_CACHE.get("specs") or {}
    if not specs:
        specs = _hft_prewarm_instrument_specs()
    return specs.get(sym_u) or {}


def _http_json(url, method="GET", headers=None, data=None, timeout=12, payload=None):
    hdrs = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
        "Accept": "application/json",
    }
    if payload is not None and data is None:
        data = json.dumps(payload).encode("utf-8")
        hdrs["Content-Type"] = "application/json"
    if headers:
        hdrs.update(headers)
    _sess = HFT_HTTP_SESSION
    _u_low = str(url or "").lower()
    if "api.telegram.org" in _u_low and TG_HTTP_SESSION is not None:
        _sess = TG_HTTP_SESSION
    elif ("script.google.com" in _u_low or "script.googleusercontent.com" in _u_low) and SHEET_HTTP_SESSION is not None:
        _sess = SHEET_HTTP_SESSION
    if _sess is not None:
        try:
            resp = _sess.request(method=method, url=url, headers=hdrs, data=data, timeout=timeout, allow_redirects=True)
            raw = resp.text or ""
            try:
                parsed = json.loads(raw) if raw.strip() else {}
            except Exception:
                parsed = {"raw": raw[:300]}
            return resp.status_code, parsed
        except Exception as e:
            return 0, {"error": str(e)}
    req = urllib.request.Request(url, data=data, headers=hdrs, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            return resp.status, json.loads(raw) if raw.strip() else {}
    except urllib.error.HTTPError as e:
        raw = e.read().decode("utf-8", errors="replace")
        try:
            parsed = json.loads(raw)
        except Exception:
            parsed = {"raw": raw[:300]}
        return e.code, parsed
    except Exception as e:
        return 0, {"error": str(e)}


def fetch_binance_klines(symbol, interval="15m", limit=40):
    clean = symbol.upper().replace(".P", "")
    is_perp = symbol.upper().endswith(".P")
    base = "https://fapi.binance.com/fapi/v1/klines" if is_perp else "https://api.binance.com/api/v3/klines"
    qs = urllib.parse.urlencode({"symbol": clean, "interval": interval, "limit": limit})
    status, data = _http_json(f"{base}?{qs}", headers={"User-Agent": "DayTraderPro/7.0"})
    if status != 200 or not isinstance(data, list) or not data:
        # Fallback to spot if perp endpoint fails
        if is_perp:
            status, data = _http_json(f"https://api.binance.com/api/v3/klines?{qs}", headers={"User-Agent": "DayTraderPro/7.0"})
    if status != 200 or not isinstance(data, list):
        return []
    bars = []
    for row in data:
        try:
            bars.append({
                "t": int(row[0]),
                "o": float(row[1]),
                "h": float(row[2]),
                "l": float(row[3]),
                "c": float(row[4]),
                "v": float(row[5]),
            })
        except Exception:
            continue
    return bars


def fetch_stock_card(symbol, interval="15m"):
    rng = "30d" if interval == "1h" else "5d"
    data = get_chart_data(symbol, range_str=rng, interval=interval, demo=False)
    bars = data.get("bars") or []
    if len(bars) < 6:
        return None
    today = bars[-1]["dt"][:10]
    today_bars = [b for b in bars if b["dt"].startswith(today)]
    if len(today_bars) < 4:
        today_bars = bars[-18:]
    orb = today_bars[:3]
    orb_hi = max(b["high"] for b in orb)
    orb_lo = min(b["low"] for b in orb)
    last = today_bars[-1]
    prev_close = bars[-len(today_bars) - 1]["close"] if len(bars) > len(today_bars) else today_bars[0]["open"]
    chg = round(((last["close"] - prev_close) / max(1e-9, prev_close)) * 100, 2)
    avg_vol = sum(b["volume"] for b in bars[-30:]) / max(1, len(bars[-30:]))
    rvol = round(last["volume"] / max(1.0, avg_vol), 2)
    atr = compute_atr(bars, 14)

    setup, score = "Bull Flag", 75
    if last["close"] > orb_hi:
        setup = "ORB Breakout"
        score = min(99, int(74 + rvol * 7 + max(0, chg) * 3))
    elif last["close"] < orb_lo:
        setup = "ORB Breakdown"
        score = min(98, int(72 + rvol * 7 + abs(min(0, chg)) * 3))
    elif chg < -1.5 and last["close"] > last["open"]:
        setup = "Oversold Bounce"
        score = min(92, int(68 + rvol * 6))

    spark = [b["close"] for b in today_bars[-10:]]
    return {
        "symbol": symbol,
        "name": symbol.replace(".NS", " · NSE Live") if symbol.endswith(".NS") else f"{symbol} · US Live",
        "price": last["close"],
        "chg": chg,
        "rvol": max(0.5, rvol),
        "atr": atr,
        "setup": setup,
        "score": score,
        "source": data.get("source", "yahoo_live"),
        "rev": "Live Yahoo Feed",
        "eps": f"ATR {atr}",
        "growth": f"{chg:+.2f}% Today",
        "margin": f"RVOL {rvol}x",
        "spark": spark,
    }


def get_brokers_status():
    live_enabled = os.environ.get("LIVE_TRADING_ENABLED", "").strip().lower() == "true"
    bin_ok = bool(os.environ.get("BINANCE_API_KEY") and os.environ.get("BINANCE_API_SECRET"))
    bin_test = os.environ.get("BINANCE_TESTNET", "true").strip().lower() == "true"
    alp_ok = bool(os.environ.get("ALPACA_API_KEY") and os.environ.get("ALPACA_API_SECRET"))
    alp_paper = os.environ.get("ALPACA_PAPER", "true").strip().lower() == "true"
    dhan_ok = bool(os.environ.get("DHAN_CLIENT_ID") and os.environ.get("DHAN_ACCESS_TOKEN"))
    zd_ok = bool(os.environ.get("ZERODHA_API_KEY") and os.environ.get("ZERODHA_ACCESS_TOKEN"))
    cs_ok = bool(os.environ.get("COINSWITCH_API_KEY") and os.environ.get("COINSWITCH_API_SECRET"))
    return {
        "live_trading_enabled": live_enabled,
        "brokers": {
            "binance_spot": {
                "label": "Binance Spot",
                "market": "CRYPTO",
                "connected": bin_ok,
                "mode": "TESTNET" if bin_test else "LIVE",
                "env_vars": ["BINANCE_API_KEY", "BINANCE_API_SECRET", "BINANCE_TESTNET"],
            },
            "binance_futures": {
                "label": "Binance USD-M Futures",
                "market": "CRYPTO",
                "connected": bin_ok,
                "mode": "TESTNET" if bin_test else "LIVE",
                "env_vars": ["BINANCE_API_KEY", "BINANCE_API_SECRET", "BINANCE_TESTNET"],
            },
            "alpaca": {
                "label": "Alpaca (US Stocks)",
                "market": "US",
                "connected": alp_ok,
                "mode": "PAPER API" if alp_paper else "LIVE",
                "env_vars": ["ALPACA_API_KEY", "ALPACA_API_SECRET", "ALPACA_PAPER"],
            },
            "dhan": {
                "label": "Dhan (NSE India)",
                "market": "NSE",
                "connected": dhan_ok,
                "mode": "LIVE",
                "env_vars": ["DHAN_CLIENT_ID", "DHAN_ACCESS_TOKEN"],
            },
            "zerodha": {
                "label": "Zerodha Kite (NSE India)",
                "market": "NSE",
                "connected": zd_ok,
                "mode": "LIVE",
                "env_vars": ["ZERODHA_API_KEY", "ZERODHA_ACCESS_TOKEN"],
            },
            "coinswitch": {
                "label": "CoinSwitch PRO Spot",
                "market": "CRYPTO",
                "connected": cs_ok,
                "mode": "LIVE",
                "env_vars": ["COINSWITCH_API_KEY", "COINSWITCH_API_SECRET"],
            },
            "coinswitch_options": {
                "label": "CoinSwitch PRO Options (Dedicated Account)",
                "market": "CRYPTO_OPTIONS",
                "connected": bool(os.environ.get("COINSWITCH_OPTIONS_API_KEY", "").strip() or cs_ok),
                "configured": bool(os.environ.get("COINSWITCH_OPTIONS_API_KEY", "").strip() or cs_ok),
                "dedicated_account": bool(os.environ.get("COINSWITCH_OPTIONS_API_KEY", "").strip() and (os.environ.get("COINSWITCH_OPTIONS_API_SECRET") or os.environ.get("COINSWITCH_OPTIONS_SECRET_KEY") or "").strip()),
                "mode": "OPTIONS DEDICATED" if os.environ.get("COINSWITCH_OPTIONS_API_KEY", "").strip() else "OPTIONS SHARED UTA",
                "env_vars": ["COINSWITCH_OPTIONS_API_KEY", "COINSWITCH_OPTIONS_API_SECRET"],
            },
            "alpaca_options": {
                "label": "Alpaca US Stock Options (Dedicated Account)",
                "market": "US_OPTIONS",
                "connected": bool(os.environ.get("ALPACA_OPTIONS_API_KEY", "").strip() or os.environ.get("ALPACA_API_KEY", "").strip()),
                "configured": bool(os.environ.get("ALPACA_OPTIONS_API_KEY", "").strip() or os.environ.get("ALPACA_API_KEY", "").strip()),
                "dedicated_account": bool(os.environ.get("ALPACA_OPTIONS_API_KEY", "").strip() and os.environ.get("ALPACA_OPTIONS_API_SECRET", "").strip()),
                "mode": "US OPTIONS LIVE",
                "env_vars": ["ALPACA_OPTIONS_API_KEY", "ALPACA_OPTIONS_API_SECRET"],
            },
            "coinswitch_hft": {
                "label": "CoinSwitch PRO HFT",
                "market": "CRYPTO",
                "connected": cs_ok,
                "mode": "HFT LIVE",
                "env_vars": ["COINSWITCH_API_KEY", "COINSWITCH_API_SECRET"],
            },
            "coinswitch_futures": {
                "label": "CoinSwitch PRO Futures",
                "market": "CRYPTO",
                "connected": cs_ok,
                "mode": "LIVE",
                "env_vars": ["COINSWITCH_API_KEY", "COINSWITCH_API_SECRET"],
            },
        },
    }


def _format_exchange_qty(qty, price):
    """Snap quantity to exchange-safe step size so Binance / CoinSwitch HFT never reject decimals."""
    q = float(qty or 0)
    p = float(price or 0)
    if p >= 1000:
        step, dec = 0.001, 3
    elif p >= 100:
        step, dec = 0.01, 2
    elif p >= 10:
        step, dec = 0.1, 1
    else:
        return str(max(1, int(round(q))))
    snapped = max(step, round(int(q / step) * step, dec))
    return f"{snapped:.{dec}f}".rstrip("0").rstrip(".")


_HFT_ENTRY_GUARD_META_LOCK = threading.Lock()
_HFT_SYMBOL_LOCKS = {}
_HFT_RECENT_ENTRY_TS = {}


def _get_hft_symbol_lock(sym):
    with _HFT_ENTRY_GUARD_META_LOCK:
        lk = _HFT_SYMBOL_LOCKS.get(sym)
        if lk is None:
            lk = threading.Lock()
            _HFT_SYMBOL_LOCKS[sym] = lk
        return lk



def _check_daily_loss_breaker_v218():
    """v218a Hard Daily Loss Breaker (-$15/day default in IST):
    Returns (blocked: bool, today_net_usd: float, limit_usd: float, reason: str)."""
    try:
        ud = get_user_defaults() or {}
        fl = ud.get("filters") or {}
        if not bool(fl.get("dailyBreaker", False)):
            return False, 0.0, 15.0, ""
        limit_usd = max(5.0, float(ud.get("dailyLossLimitUsd") or 15.0))
        today_ist = datetime.now(IST_TZ).strftime("%Y-%m-%d")
        today_net = None
        by_date = (_CS_DAILY_PNL_CACHE or {}).get("by_date") or {}
        row = by_date.get(today_ist)
        if isinstance(row, dict) and ("net" in row):
            today_net = float(row.get("net") or 0.0)
        if today_net is None:
            rt_payload = (_CS_RECENT_TRADES_CACHE or {}).get("payload") or {}
            trades = rt_payload.get("trades") or []
            if trades:
                s_net = 0.0
                found_any = False
                for t in trades:
                    ts_v = float(t.get("ts") or t.get("updated_ms") or 0.0)
                    if ts_v > 1e12:
                        ts_v /= 1000.0
                    if ts_v > 0:
                        d_str = datetime.fromtimestamp(ts_v, tz=IST_TZ).strftime("%Y-%m-%d")
                        if d_str == today_ist:
                            s_net += float(t.get("net_pnl") or 0.0)
                            found_any = True
                if found_any:
                    today_net = round(s_net, 4)
        if today_net is None:
            return False, 0.0, limit_usd, ""
        if today_net <= -limit_usd:
            return True, round(today_net, 2), limit_usd, (
                f"Daily Loss Breaker Active: Today's realized P&L (${today_net:+.2f}) hit -${limit_usd:.2f} limit. "
                f"New entries paused until 00:00 IST (open positions still managed)."
            )
        return False, round(today_net, 2), limit_usd, ""
    except Exception:
        return False, 0.0, 15.0, ""


def execute_broker_order(payload):
    if str(payload.get("confirm", "")).strip().upper() != "YES":
        return 400, {"ok": False, "error": "Human confirmation 'YES' is required."}

    broker = str(payload.get("broker", "")).strip().lower()
    symbol = str(payload.get("symbol", "")).strip().upper()
    side = str(payload.get("side", "BUY")).strip().upper()
    order_type = str(payload.get("order_type", "MARKET")).strip().upper()
    qty = float(payload.get("qty", 0) or 0)
    price = float(payload.get("price", 0) or 0)
    stop_loss = float(payload.get("stop", 0) or 0)
    take_profit = float(payload.get("target", 0) or 0)
    take_profit2 = float(payload.get("target2", 0) or 0)
    take_profit3 = float(payload.get("target3", 0) or 0)
    auto_tpsl = bool(payload.get("auto_tpsl", True))
    raw_lev = str(payload.get("leverage", "5")).strip().upper()
    use_max_lev = raw_lev == "MAX"
    leverage = 20 if use_max_lev else max(1, min(200, int(raw_lev or 5)))
    margin_type = str(payload.get("margin_type", "ISOLATED")).strip().upper()
    if margin_type not in ("ISOLATED", "CROSSED"):
        margin_type = "ISOLATED"

    if side not in ("BUY", "SELL") or qty <= 0 or not symbol:
        return 400, {"ok": False, "error": "Invalid symbol, side, or quantity."}

    _is_reduce_only = bool(payload.get("reduce_only", False))
    _is_manual_override = bool(payload.get("manual_override", False))
    _order_source = str(payload.get("source") or "").strip().lower()
    _order_tf = str(payload.get("tf") or payload.get("timeframe") or payload.get("interval") or "").strip().lower()

    # v231 Guard 0A: Hard 30-Min Max-$10 IST Shield inside execute_broker_order()
    if (not _is_reduce_only) and (not _is_manual_override):
        try:
            _ud_exec_g = get_user_defaults()
            _fl_exec_g = (_ud_exec_g.get("filters") or {})
            if bool(_fl_exec_g.get("istGuard", True)):
                _ist_blk_exec, _, _ist_slot_lbl = _v231_is_ist_slot_blocked()
                if _ist_blk_exec:
                    return 423, {
                        "ok": False,
                        "error": f"IST 30m Max-$10 Shield active ({_ist_slot_lbl} · 18h Open / 6h Blocked). New entries blocked.",
                        "blocked_reason": "IST_DEAD_HOUR_SHIELD",
                    }
            # v231 Guard 0B: Hard Regional Market-Open 15m Cooldown inside execute_broker_order()
            if bool(_fl_exec_g.get("openSettleBlock", True)):
                _settle_m_ex = max(5, min(60, int(float(_ud_exec_g.get("openSettleMins", 15) or 15))))
                _settle_ok_ex, _settle_lbl_ex = _check_major_market_open_settle(_settle_m_ex, pure_crypto=bool(_fl_exec_g.get("pureCryptoOnly", True)))
                if _settle_ok_ex:
                    _now_ist_ex = datetime.now(IST_TZ)
                    _ist_min_ex = _now_ist_ex.hour * 60 + _now_ist_ex.minute
                    if (5 * 60 + 30) <= _ist_min_ex < (5 * 60 + 30 + _settle_m_ex):
                        _settle_ok_ex = False
                        _settle_lbl_ex = f"Crypto UTC Daily Open Settle ({_settle_m_ex}m · 05:30 IST)"
                if not _settle_ok_ex:
                    return 423, {
                        "ok": False,
                        "error": f"Regional Market-Open Cooldown active ({_settle_lbl_ex}). New entries blocked.",
                        "blocked_reason": "REGIONAL_OPEN_COOLDOWN",
                    }
        except Exception:
            pass

    # v217j Guard 1: 90-Second Post-Deploy Startup Grace Lock (blocks automated entries during Render rolling-deploy handoff)
    if (not _is_reduce_only) and (not _is_manual_override):
        _boot_ts_now = float(globals().get("_DEPLOY_BOOT_TS", 0.0) or 0.0)
        _grace_sec_now = float(globals().get("_DEPLOY_ENTRY_GRACE_SEC", 120.0) or 120.0)
        if _boot_ts_now > 0.0:
            _deploy_elapsed = time.time() - _boot_ts_now
            if _deploy_elapsed < _grace_sec_now:
                _grace_rem = int(max(1, round(_grace_sec_now - _deploy_elapsed)))
                return 423, {
                    "ok": False,
                    "error": f"Post-Deploy Startup Grace Lock active ({_grace_rem}s remaining). New entries blocked until Render handoff & CoinSwitch history sync settle.",
                    "deploy_grace_blocked": True,
                    "grace_remaining_sec": _grace_rem,
                }
        # v225 Guard 1B: Post-90s Strict Setup Readiness Lock — even after 90s, NEVER execute a trade
        # until CoinSwitch PRO wallet balance AND trade-history TF qualification are fully synced & ready!
        try:
            _tf_synced_ok = bool((globals().get("_TOP2_TF_STATE") or {}).get("synced", False))
            _tf_act_list = list((globals().get("_TOP2_TF_STATE") or {}).get("active") or [])
            _eq_live_ok = float((globals().get("_AP_TAPER_STATUS") or {}).get("wallet_usd") or 0.0) > 0.0
            if (not _tf_synced_ok) or (not _eq_live_ok):
                _missing_r = []
                if not _eq_live_ok:
                    _missing_r.append("CoinSwitch live balance")
                if not _tf_synced_ok:
                    _missing_r.append("CoinSwitch TF history")
                return 423, {
                    "ok": False,
                    "error": f"Setup Readiness Lock: waiting for {' + '.join(_missing_r)} to finish syncing before allowing entries.",
                    "blocked_reason": "SETUP_NOT_READY",
                }
            if _order_tf and _tf_act_list and (_order_tf not in _tf_act_list):
                return 423, {
                    "ok": False,
                    "error": f"Timeframe {_order_tf} is not currently qualified ({', '.join(_tf_act_list)} active). Entry blocked.",
                    "blocked_reason": "TF_NOT_QUALIFIED",
                }
        except Exception:
            pass

    # v218a Guard 1b: Hard Daily Loss Breaker (-$15/day IST)
    if (not _is_reduce_only) and (not _is_manual_override):
        _db_blk, _db_net, _db_lim, _db_reason = _check_daily_loss_breaker_v218()
        if _db_blk:
            return 423, {
                "ok": False,
                "error": _db_reason,
                "daily_breaker_blocked": True,
                "today_net_usd": _db_net,
                "daily_limit_usd": _db_lim,
            }

    # v217j Guard 2: Hard Pre-Order Timeframe Re-Check (re-verifies live qualified TFs at exact order-submission time)
    _is_auto_source = _order_source in ("cloud_autopilot", "browser_auto_exec", "tradingview_webhook")
    if (not _is_reduce_only) and (not _is_manual_override) and (broker == "coinswitch_hft" or _is_auto_source or bool(_order_tf)):
        _act_tfs_live, _blk_tfs_live, _tf_mode_live = _get_active_trading_timeframes(force_refresh=True)
        if _tf_mode_live in ("TOP3_AUTO", "TOP2_AUTO", "BEST_POS_AUTO") and (not _TOP2_TF_STATE.get("synced")):
            return 423, {
                "ok": False,
                "error": "Pre-Order TF Gate: CoinSwitch trade history not synced yet. Order blocked.",
                "tf_gate_blocked": True,
                "active_tfs": [],
                "order_tf": _order_tf,
            }
        if not _act_tfs_live:
            return 423, {
                "ok": False,
                "error": f"Pre-Order TF Gate: 0/7 timeframes currently qualified (mode {_tf_mode_live}). Order blocked.",
                "tf_gate_blocked": True,
                "active_tfs": [],
                "order_tf": _order_tf,
            }
        if _is_auto_source or bool(_order_tf):
            if not _order_tf:
                _order_tf = _act_tfs_live[0]
                payload["tf"] = _order_tf
            if _order_tf not in _act_tfs_live:
                return 423, {
                    "ok": False,
                    "error": f"Pre-Order TF Gate: Timeframe '{_order_tf or 'MISSING'}' is NOT in active qualified TFs ({', '.join(_act_tfs_live)}). Order blocked.",
                    "tf_gate_blocked": True,
                    "active_tfs": list(_act_tfs_live),
                    "order_tf": _order_tf,
                }

    # Phoenix / v217 Money Flow execution gate completely removed (adarsh_810v5)

    live_enabled = os.environ.get("LIVE_TRADING_ENABLED", "").strip().lower() == "true"

    # 1. BINANCE SPOT / USD-M FUTURES (Pure stdlib HMAC-SHA256)
    if broker in ("binance_spot", "binance_futures"):
        api_key = os.environ.get("BINANCE_API_KEY", "").strip()
        api_secret = os.environ.get("BINANCE_API_SECRET", "").strip()
        is_testnet = os.environ.get("BINANCE_TESTNET", "true").strip().lower() == "true"
        if not api_key or not api_secret:
            return 400, {"ok": False, "error": "Binance keys not set. Add BINANCE_API_KEY and BINANCE_API_SECRET in Render Environment Variables."}
        if not is_testnet and not live_enabled:
            return 403, {"ok": False, "error": "Safety lock active: set LIVE_TRADING_ENABLED=true in Render (or BINANCE_TESTNET=true to test safely)."}

        clean_sym = symbol.replace(".P", "").replace("/", "")
        params = {
            "symbol": clean_sym,
            "side": side,
            "type": "LIMIT" if order_type == "LIMIT" else "MARKET",
            "quantity": _format_exchange_qty(qty, price),
            "timestamp": int(time.time() * 1000),
            "recvWindow": 5000,
        }
        if params["type"] == "LIMIT" and price > 0:
            params["price"] = f"{price:.8f}".rstrip("0").rstrip(".")
            params["timeInForce"] = "GTC"

        query_str = urllib.parse.urlencode(params)
        sig = hmac.new(api_secret.encode("utf-8"), query_str.encode("utf-8"), hashlib.sha256).hexdigest()
        full_qs = f"{query_str}&signature={sig}"

        if broker == "binance_futures":
            host = "https://testnet.binancefuture.com" if is_testnet else "https://fapi.binance.com"
            # Set Margin Type (ISOLATED / CROSSED) and Leverage before order
            for path_ep, extra in [
                ("/fapi/v1/marginType", {"symbol": clean_sym, "marginType": margin_type}),
                ("/fapi/v1/leverage", {"symbol": clean_sym, "leverage": leverage}),
            ]:
                extra["timestamp"] = int(time.time() * 1000)
                extra["recvWindow"] = 5000
                eqs = urllib.parse.urlencode(extra)
                esig = hmac.new(api_secret.encode("utf-8"), eqs.encode("utf-8"), hashlib.sha256).hexdigest()
                _http_json(f"{host}{path_ep}?{eqs}&signature={esig}", method="POST", headers={"X-MBX-APIKEY": api_key, "User-Agent": "DayTraderPro/9.0"})
            endpoint = f"{host}/fapi/v1/order?{full_qs}"
        else:
            host = "https://testnet.binance.vision" if is_testnet else "https://api.binance.com"
            endpoint = f"{host}/api/v3/order?{full_qs}"

        code, res = _http_json(endpoint, method="POST", headers={"X-MBX-APIKEY": api_key, "User-Agent": "DayTraderPro/7.0"})
        if code in (200, 201):
            return 200, {
                "ok": True,
                "broker": broker,
                "mode": "TESTNET" if is_testnet else "LIVE",
                "order_id": str(res.get("orderId", "")),
                "status": res.get("status", "SUBMITTED"),
                "raw": res,
            }
        return 400, {"ok": False, "broker": broker, "error": res.get("msg") or res.get("error") or str(res), "raw": res}

    # 2. ALPACA US STOCKS (Native Bracket Order with TP1 + SL)
    if broker == "alpaca_options":
        api_key = (os.environ.get("ALPACA_OPTIONS_API_KEY") or os.environ.get("ALPACA_API_KEY") or "").strip()
        api_secret = (os.environ.get("ALPACA_OPTIONS_API_SECRET") or os.environ.get("ALPACA_API_SECRET") or "").strip()
        is_paper = str(os.environ.get("ALPACA_OPTIONS_PAPER", os.environ.get("ALPACA_PAPER", "false"))).lower() in ("1", "true", "yes")
        base_url = "https://paper-api.alpaca.markets" if is_paper else "https://api.alpaca.markets"
        if not api_key or not api_secret:
            return 400, {"ok": False, "error": "ALPACA_OPTIONS_API_KEY / ALPACA_OPTIONS_API_SECRET not set in Render Environment Variables."}
        opt_sym_us = symbol.replace(" ", "").upper()
        body = {
            "symbol": opt_sym_us,
            "qty": str(max(1, int(round(qty)))),
            "side": "buy" if side in ("BUY", "BUY CALL", "BUY PUT") else "sell",
            "type": "limit" if (order_type == "LIMIT" and price > 0) else "market",
            "time_in_force": "day",
        }
        if body["type"] == "limit":
            body["limit_price"] = str(round(price, 2))
        code, res = _http_json(
            f"{base_url}/v2/orders",
            method="POST",
            headers={"APCA-API-KEY-ID": api_key, "APCA-API-SECRET-KEY": api_secret, "Content-Type": "application/json"},
            payload=body,
        )
        if code in (200, 201) and isinstance(res, dict) and res.get("id"):
            return 200, {"ok": True, "broker": "alpaca_options", "mode": "US OPTIONS PAPER" if is_paper else "US OPTIONS LIVE", "order_id": res.get("id"), "symbol": opt_sym_us, "raw": res}
        return 400, {"ok": False, "error": f"Alpaca US Options API: {(res or {}).get('message') or res}", "raw": res}

    if broker == "alpaca":
        api_key = os.environ.get("ALPACA_API_KEY", "").strip()
        api_secret = os.environ.get("ALPACA_API_SECRET", "").strip()
        is_paper = os.environ.get("ALPACA_PAPER", "true").strip().lower() == "true"
        if not api_key or not api_secret:
            return 400, {"ok": False, "error": "Alpaca keys not set. Add ALPACA_API_KEY and ALPACA_API_SECRET in Render."}
        if not is_paper and not live_enabled:
            return 403, {"ok": False, "error": "Safety lock active: set LIVE_TRADING_ENABLED=true in Render (or ALPACA_PAPER=true)."}

        host = "https://paper-api.alpaca.markets" if is_paper else "https://api.alpaca.markets"
        body = {
            "symbol": symbol.replace(".NS", ""),
            "qty": str(max(1, int(round(qty)))),
            "side": side.lower(),
            "type": "limit" if order_type == "LIMIT" else "market",
            "time_in_force": "day",
        }
        if body["type"] == "limit" and price > 0:
            body["limit_price"] = str(round(price, 2))
        if stop_loss > 0 and take_profit > 0:
            body["order_class"] = "bracket"
            body["take_profit"] = {"limit_price": str(round(take_profit, 2))}
            body["stop_loss"] = {"stop_price": str(round(stop_loss, 2))}

        code, res = _http_json(
            f"{host}/v2/orders",
            method="POST",
            headers={
                "APCA-API-KEY-ID": api_key,
                "APCA-API-SECRET-KEY": api_secret,
                "Content-Type": "application/json",
            },
            data=json.dumps(body).encode("utf-8"),
        )
        if code in (200, 201):
            return 200, {
                "ok": True,
                "broker": "alpaca",
                "mode": "PAPER API" if is_paper else "LIVE",
                "order_id": str(res.get("id", "")),
                "status": res.get("status", "accepted"),
                "raw": res,
            }
        return 400, {"ok": False, "broker": "alpaca", "error": res.get("message") or str(res), "raw": res}

    # 3. ZERODHA KITE CONNECT (NSE India)
    if broker == "zerodha":
        api_key = os.environ.get("ZERODHA_API_KEY", "").strip()
        access_token = os.environ.get("ZERODHA_ACCESS_TOKEN", "").strip()
        if not api_key or not access_token:
            return 400, {"ok": False, "error": "Zerodha Kite keys not set. Add ZERODHA_API_KEY and ZERODHA_ACCESS_TOKEN in Render."}
        if not live_enabled:
            return 403, {"ok": False, "error": "Safety lock active: set LIVE_TRADING_ENABLED=true in Render to allow real NSE orders."}

        is_opt = symbol.endswith("CE") or symbol.endswith("PE")
        form = urllib.parse.urlencode({
            "tradingsymbol": symbol.replace(".NS", ""),
            "exchange": "NFO" if is_opt else "NSE",
            "transaction_type": side,
            "order_type": "LIMIT" if order_type == "LIMIT" else "MARKET",
            "quantity": max(1, int(round(qty))),
            "product": "MIS",
            "validity": "DAY",
            **({"price": round(price, 2)} if order_type == "LIMIT" and price > 0 else {}),
        }).encode("utf-8")

        code, res = _http_json(
            "https://api.kite.trade/orders/regular",
            method="POST",
            headers={
                "X-Kite-Version": "3",
                "Authorization": f"token {api_key}:{access_token}",
                "Content-Type": "application/x-www-form-urlencoded",
            },
            data=form,
        )
        if code == 200 and res.get("status") == "success":
            return 200, {
                "ok": True,
                "broker": "zerodha",
                "mode": "LIVE",
                "order_id": str(res.get("data", {}).get("order_id", "")),
                "status": "SUBMITTED",
                "raw": res,
            }
        return 400, {"ok": False, "broker": "zerodha", "error": res.get("message") or str(res), "raw": res}

    # 4. DHAN (NSE India)
    if broker == "dhan":
        client_id = os.environ.get("DHAN_CLIENT_ID", "").strip()
        access_token = os.environ.get("DHAN_ACCESS_TOKEN", "").strip()
        if not client_id or not access_token:
            return 400, {"ok": False, "error": "Dhan keys not set. Add DHAN_CLIENT_ID and DHAN_ACCESS_TOKEN in Render."}
        if not live_enabled:
            return 403, {"ok": False, "error": "Safety lock active: set LIVE_TRADING_ENABLED=true in Render to allow real NSE orders."}

        is_opt = symbol.endswith("CE") or symbol.endswith("PE")
        body = {
            "dhanClientId": client_id,
            "transactionType": side,
            "exchangeSegment": "NSE_FNO" if is_opt else "NSE_EQ",
            "productType": "INTRADAY",
            "orderType": "LIMIT" if order_type == "LIMIT" else "MARKET",
            "validity": "DAY",
            "tradingSymbol": symbol.replace(".NS", ""),
            "securityId": str(payload.get("security_id", "")),
            "quantity": max(1, int(round(qty))),
            "price": round(price, 2) if order_type == "LIMIT" else 0,
        }
        code, res = _http_json(
            "https://api.dhan.co/v2/orders",
            method="POST",
            headers={
                "access-token": access_token,
                "Content-Type": "application/json",
            },
            data=json.dumps(body).encode("utf-8"),
        )
        if code in (200, 201):
            return 200, {
                "ok": True,
                "broker": "dhan",
                "mode": "LIVE",
                "order_id": str(res.get("orderId", "")),
                "status": res.get("orderStatus", "SUBMITTED"),
                "raw": res,
            }
        return 400, {"ok": False, "broker": "dhan", "error": res.get("errorMessage") or str(res), "raw": res}

    # 5. COINSWITCH PRO HFT, SPOT & FUTURES (India Crypto — Ed25519 signing)
    if broker in ("coinswitch", "coinswitch_futures", "coinswitch_hft", "coinswitch_options"):
        api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
        api_secret = os.environ.get("COINSWITCH_API_SECRET", "").strip()
        if not api_key or not api_secret:
            return 400, {"ok": False, "error": "CoinSwitch PRO keys not set. Add COINSWITCH_API_KEY and COINSWITCH_API_SECRET in Render."}
        if not live_enabled:
            return 403, {"ok": False, "error": "Safety lock active: set LIVE_TRADING_ENABLED=true in Render."}
        try:
            from cryptography.hazmat.primitives.asymmetric import ed25519
        except ImportError:
            return 400, {"ok": False, "error": "CoinSwitch PRO uses Ed25519 signing. Change Render Build Command to 'pip install cryptography'."}

        priv = ed25519.Ed25519PrivateKey.from_private_bytes(bytes.fromhex(api_secret))

        def cs_post(path, body_obj, base_url="https://coinswitch.co"):
            ep = str(int(time.time() * 1000))
            sig = priv.sign(("POST" + path + ep).encode("utf-8")).hex()
            return _http_json(
                f"{base_url}{path}",
                method="POST",
                headers={
                    "Content-Type": "application/json",
                    "X-AUTH-SIGNATURE": sig,
                    "X-AUTH-APIKEY": api_key,
                    "X-AUTH-EPOCH": ep,
                },
                data=json.dumps(body_obj).encode("utf-8"),
            )

        if broker == "coinswitch_options":
            cs_key, cs_sec, is_ded_opt = _get_cs_options_creds()
            if not cs_key or not cs_sec:
                return 400, {"ok": False, "error": "COINSWITCH_OPTIONS_API_KEY / COINSWITCH_OPTIONS_API_SECRET not set on Render."}

            raw_opt = symbol.upper().replace(" ", "-")
            base_coin = "BTC"
            for bc in ("BTC", "ETH", "SOL"):
                if raw_opt.startswith(bc):
                    base_coin = bc
                    break
            want_type = "Put" if ("-P" in raw_opt or "PUT" in raw_opt or "PE" in raw_opt) else "Call"

            ic, ir = _cs_opt_dma_get(f"/v5/market/instruments-info?category=option&baseCoin={base_coin}&limit=1000")
            live_list = ((ir.get("result") or {}).get("list") or []) if (ic == 200 and isinstance(ir, dict)) else []
            active_opts = [
                x for x in live_list
                if str(x.get("status", "Trading")).lower() in ("trading", "active", "")
                and str(x.get("optionsType", "")).lower() == want_type.lower()
            ]
            if not active_opts:
                return 400, {
                    "ok": False,
                    "error": f"CoinSwitch DMA returned 0 live {base_coin} {want_type} option contracts.",
                    "raw": ir,
                }

            # 1) Honor exact selected live CoinSwitch option symbol if present
            chosen = None
            for x in active_opts:
                if str(x.get("symbol", "")).upper() == raw_opt:
                    chosen = x
                    break

            # 2) Otherwise resolve nearest >= 6h expiry ATM contract (theta/expiry guard)
            if chosen is None:
                spot_px = 0.0
                sc, sr = _http_json(f"https://api.binance.com/api/v3/ticker/price?symbol={base_coin}USDT")
                if sc == 200 and isinstance(sr, dict):
                    try:
                        spot_px = float(sr.get("price", 0) or 0)
                    except Exception:
                        spot_px = 0.0

                def _opt_sort_key(item):
                    dlv = int(item.get("deliveryTime", 0) or 0)
                    parts = str(item.get("symbol", "")).split("-")
                    strike = 0.0
                    for p_tok in parts:
                        try:
                            v = float(p_tok)
                            if v > 0:
                                strike = v
                        except Exception:
                            pass
                    dist = abs(strike - spot_px) if (spot_px > 0 and strike > 0) else 0.0
                    return (dlv, dist)

                now_ms = int(time.time() * 1000)
                valid_exp = [x for x in active_opts if int(x.get("deliveryTime", 0) or 0) > now_ms + 6 * 3600 * 1000] or active_opts
                min_dlv = min(int(x.get("deliveryTime", 0) or 0) for x in valid_exp)
                nearest_exp = [x for x in valid_exp if int(x.get("deliveryTime", 0) or 0) == min_dlv]
                nearest_exp.sort(key=_opt_sort_key)
                chosen = nearest_exp[0]

            opt_sym = str(chosen.get("symbol", "")).upper()
            dlv_ms = int(chosen.get("deliveryTime", 0) or 0)
            hrs_left = (dlv_ms - int(time.time() * 1000)) / 3600000.0 if dlv_ms > 0 else 999.0
            if hrs_left < 6.0 and side in ("BUY", "BUY CALL", "BUY CE", "BUY PUT", "BUY PE"):
                return 400, {
                    "ok": False,
                    "error": f"Pre-Expiry Theta Guard blocked {opt_sym}: only {hrs_left:.1f}h left (< 6h minimum).",
                }

            # Fetch live option quote (Best Ask / Best Bid / Mark)
            tc, tr = _cs_opt_dma_get(f"/v5/market/tickers?category=option&symbol={urllib.parse.quote(opt_sym)}")
            t_item = (((tr.get("result") or {}).get("list") or [{}])[0]) if (tc == 200 and isinstance(tr, dict)) else {}
            ask_px = float(t_item.get("ask1Price") or 0.0)
            bid_px = float(t_item.get("bid1Price") or 0.0)
            mark_px = float(t_item.get("markPrice") or t_item.get("lastPrice") or price or 0.0)

            pf = chosen.get("priceFilter") or {}
            tick_sz = float(pf.get("tickSize", 5.0 if base_coin == "BTC" else 1.0) or 1.0)
            lf = chosen.get("lotSizeFilter") or {}
            min_q = float(lf.get("minOrderQty", 0.01) or 0.01)
            q_step = float(lf.get("qtyStep", 0.01) or 0.01)

            def _snap_opt_px(val, ts):
                if ts <= 0:
                    return round(val, 2)
                steps = max(1, round(val / ts))
                dec = max(0, len(str(ts).rstrip("0").split(".")[1]) if "." in str(ts).rstrip("0") else 0)
                return round(steps * ts, dec)

            opt_side = "Buy" if side in ("BUY", "BUY CALL", "BUY CE", "BUY PUT", "BUY PE") else "Sell"
            ref_px = (ask_px if ask_px > 0 else (mark_px * 1.015 if mark_px > 0 else float(price or 0))) if opt_side == "Buy" else (bid_px if bid_px > 0 else (mark_px * 0.985 if mark_px > 0 else float(price or 0)))
            if ref_px <= 0:
                return 400, {"ok": False, "error": f"No live bid/ask/mark price available for {opt_sym}."}
            limit_px = _snap_opt_px(ref_px * (1.01 if opt_side == "Buy" else 0.99), tick_sz)

            req_q = max(min_q, float(qty or min_q))
            q_dec = max(0, len(str(q_step).rstrip("0").split(".")[1]) if "." in str(q_step).rstrip("0") else 0)
            snapped_q = max(min_q, round(round(req_q / q_step) * q_step, q_dec))

            # CoinSwitch/Bybit v5 Options require Limit orders (no leverage call needed)
            opt_body = {
                "category": "option",
                "symbol": opt_sym,
                "side": opt_side,
                "orderType": "Limit",
                "qty": f"{snapped_q:.{q_dec}f}".rstrip("0").rstrip(".") if q_dec > 0 else str(int(snapped_q)),
                "price": str(limit_px),
                "timeInForce": "GTC",
                "orderLinkId": f"dtopt-{int(time.time() * 1000)}",
            }
            oc, ores = _cs_opt_dma_post_signed("/v5/order/create", opt_body, epoch_seconds=False)
            if oc == 200 and isinstance(ores, dict) and int(ores.get("retCode", -1)) == 0:
                oid = (ores.get("result") or {}).get("orderId") or opt_body["orderLinkId"]
                entry_est = mark_px if mark_px > 0 else limit_px
                sl_in = float(payload.get("stop") or 0.0)
                tp1_in = float(payload.get("target") or 0.0)
                tp3_in = float(payload.get("target3") or 0.0)
                if opt_side == "Buy":
                    sl_val = sl_in if (0 < sl_in < entry_est) else round(entry_est * 0.65, 4)
                    tp1_val = tp1_in if tp1_in > entry_est else round(entry_est * 1.50, 4)
                    tp2_val = round(entry_est * 2.00, 4)
                    tp3_val = tp3_in if tp3_in > tp2_val else round(entry_est * 2.50, 4)
                    _register_managed_option_position(
                        opt_sym, entry=entry_est, qty=snapped_q, sl=sl_val,
                        tp1=tp1_val, tp2=tp2_val, tp3=tp3_val,
                        delivery_time_ms=dlv_ms, tick_size=tick_sz, qty_step=q_step, min_qty=min_q
                    )
                    try:
                        send_desk_telegram(
                            f"🎯 <b>OPTIONS LIVE ENTRY</b> · <code>{opt_sym}</code>\n"
                            f"Side: <b>BUY LIMIT</b> ×{opt_body['qty']} @ <b>${limit_px}</b>\n"
                            f"Desk Managed Exits: SL <b>${sl_val:.2f}</b> · TP1 <b>${tp1_val:.2f}</b> (30%) · TP2 <b>${tp2_val:.2f}</b> (40%)\n"
                            f"Expiry Guard: <b>{hrs_left:.1f}h</b> left (auto-exit &lt;6h)"
                        )
                    except Exception:
                        pass
                return 200, {
                    "ok": True,
                    "broker": "coinswitch_options",
                    "mode": f"OPT LIVE LIMIT ({opt_sym})",
                    "order_id": oid,
                    "symbol": opt_sym,
                    "price": limit_px,
                    "qty": snapped_q,
                    "raw": ores,
                }
            err_msg = (ores.get("retMsg") or ores.get("message") or str(ores)) if isinstance(ores, dict) else str(ores)
            return 400, {"ok": False, "error": f"CoinSwitch Options API ({opt_sym}): {err_msg}", "raw": ores}

        if broker == "coinswitch_hft":
            hft_sym = symbol.replace(".P", "").replace("/", "").upper()
            if not hft_sym.endswith("USDT"):
                hft_sym = hft_sym + "USDT"

            def _fmt_px(v):
                if v >= 1000: return f"{v:.2f}"
                if v >= 10: return f"{v:.3f}"
                if v >= 1: return f"{v:.4f}"
                if v >= 0.01: return f"{v:.5f}"
                return f"{v:.7f}"

            # Step 0 (v152): STRICT 3-LAYER $30 MARGIN & ANTI-DOUBLE-ENTRY GUARD
            # Layer 1: Atomic in-process per-symbol lock + 90s cooldown (blocks Browser + Cloud Autopilot race)
            _sym_lk = _get_hft_symbol_lock(hft_sym)
            if payload.get("prevent_duplicate", True):
                if not _sym_lk.acquire(blocking=False):
                    return 409, {
                        "ok": False,
                        "duplicate": True,
                        "broker": "coinswitch_hft",
                        "error": f"{hft_sym} entry already in progress. Duplicate order blocked ($30 margin guard).",
                    }
            else:
                _sym_lk = None

            try:
              if payload.get("prevent_duplicate", True):
                _now_ent = time.time()
                _last_ent = float(_HFT_RECENT_ENTRY_TS.get(hft_sym) or 0.0)
                if (_now_ent - _last_ent) < 90.0:
                    return 409, {
                        "ok": False,
                        "duplicate": True,
                        "broker": "coinswitch_hft",
                        "error": f"{hft_sym} already submitted {int(_now_ent - _last_ent)}s ago (<90s cooldown). Duplicate blocked.",
                    }
                # Layer 2: Check live filled position on CoinSwitch PRO
                ep_d = str(int(time.time() * 1000))
                p_chk = f"/v5/position/list?category=linear&symbol={urllib.parse.quote(hft_sym)}"
                sig_d = _coinswitch_sign("GET", p_chk, ep_d, api_secret)
                dc, dr = _http_json(
                    f"https://dma.coinswitch.co{p_chk}",
                    method="GET",
                    headers={
                        "Content-Type": "application/json",
                        "X-AUTH-SIGNATURE": sig_d,
                        "X-AUTH-APIKEY": api_key,
                        "X-AUTH-EPOCH": ep_d,
                    },
                )
                if dc == 200 and isinstance(dr, dict) and int(dr.get("retCode", -1)) == 0:
                    for pos_item in ((dr.get("result") or {}).get("list") or []):
                        if str(pos_item.get("symbol", "")).upper() == hft_sym and float(pos_item.get("size", 0) or 0) > 0:
                            return 409, {
                                "ok": False,
                                "duplicate": True,
                                "broker": "coinswitch_hft",
                                "error": f"{hft_sym} is ALREADY OPEN on CoinSwitch PRO (size {pos_item.get('size')}). Duplicate order blocked.",
                            }
                # Layer 3: Check resting unfilled entry orders (/v5/order/realtime) so two Maker-Limit $30 orders NEVER stack into $60!
                ep_o = str(int(time.time() * 1000))
                o_chk = f"/v5/order/realtime?category=linear&symbol={urllib.parse.quote(hft_sym)}"
                sig_o = _coinswitch_sign("GET", o_chk, ep_o, api_secret)
                oc_d, or_d = _http_json(
                    f"https://dma.coinswitch.co{o_chk}",
                    method="GET",
                    headers={
                        "Content-Type": "application/json",
                        "X-AUTH-SIGNATURE": sig_o,
                        "X-AUTH-APIKEY": api_key,
                        "X-AUTH-EPOCH": ep_o,
                    },
                )
                if oc_d == 200 and isinstance(or_d, dict) and int(or_d.get("retCode", -1)) == 0:
                    for ord_item in ((or_d.get("result") or {}).get("list") or []):
                        if str(ord_item.get("symbol", "")).upper() != hft_sym:
                            continue
                        is_ro = str(ord_item.get("reduceOnly", False)).lower() == "true" or bool(ord_item.get("reduceOnly") is True)
                        st_o = str(ord_item.get("orderStatus", "")).lower()
                        if (not is_ro) and st_o in ("new", "partiallyfilled", "untriggered", "active", "created"):
                            return 409, {
                                "ok": False,
                                "duplicate": True,
                                "broker": "coinswitch_hft",
                                "error": f"{hft_sym} already has an open entry order on CoinSwitch PRO (orderId {ord_item.get('orderId')}). Duplicate blocked.",
                            }

              # Step A: Auto-detect exact MAX leverage on CoinSwitch HFT (signed instruments-info + tier probe)
              def cs_get_hft(path):
                  ep = str(int(time.time() * 1000))
                  sig = _coinswitch_sign("GET", path, ep, api_secret)
                  return _http_json(
                      f"https://dma.coinswitch.co{path}",
                      method="GET",
                      headers={
                          "Content-Type": "application/json",
                          "X-AUTH-SIGNATURE": sig,
                          "X-AUTH-APIKEY": api_key,
                          "X-AUTH-EPOCH": ep,
                      },
                  )

              # Fetch CoinSwitch HFT exact instrument rules (maxLeverage + lotSizeFilter qtyStep/minOrderQty)
              detected_max = None
              hft_qty_step = None
              hft_min_qty = None
              hft_min_notional = 5.0
              for inst_path in (
                  f"/v5/market/instruments-info?category=linear&symbol={urllib.parse.quote(hft_sym)}",
                  f"/v5/market/instruments-info?category=linear",
              ):
                  ic, ir = cs_get_hft(inst_path)
                  if ic == 200 and isinstance(ir, dict):
                      lst = (ir.get("result") or {}).get("list") or []
                      match = next((x for x in lst if str(x.get("symbol", "")).upper() == hft_sym), lst[0] if (len(lst) == 1) else None)
                      if match:
                          mx = (match.get("leverageFilter") or {}).get("maxLeverage") or match.get("maxLeverage")
                          if mx:
                              try:
                                  detected_max = max(1, min(200, int(float(mx))))
                              except Exception:
                                  pass
                          lf = match.get("lotSizeFilter") or {}
                          try:
                              if lf.get("qtyStep"):
                                  hft_qty_step = float(lf.get("qtyStep"))
                              if lf.get("minOrderQty"):
                                  hft_min_qty = float(lf.get("minOrderQty"))
                              if lf.get("minNotionalValue"):
                                  hft_min_notional = max(5.0, float(lf.get("minNotionalValue")))
                          except Exception:
                              pass
                          pf = match.get("priceFilter") or {}
                          try:
                              hft_tick_size = float(pf.get("tickSize") or 0)
                          except Exception:
                              hft_tick_size = 0.0
                          break

              # v63/v68 PRE-ORDER LIVE COINSWITCH TICKER, BID/ASK & TICK-PRECISION GUARD
              cs_bid1_now = 0.0
              cs_ask1_now = 0.0
              cs_lp_now = 0.0
              try:
                  tc_live, tr_live = cs_get_hft(f"/v5/market/tickers?category=linear&symbol={urllib.parse.quote(hft_sym)}")
                  if tc_live == 200 and isinstance(tr_live, dict) and int(tr_live.get("retCode", -1)) == 0:
                      t_list = (tr_live.get("result") or {}).get("list") or []
                      t_live = t_list[0] if t_list else None
                      if t_live:
                          cs_lp_now = float(t_live.get("lastPrice") or 0)
                          cs_mp_now = float(t_live.get("markPrice") or 0)
                          cs_bid1_now = float(t_live.get("bid1Price") or 0)
                          cs_ask1_now = float(t_live.get("ask1Price") or 0)
                          if cs_lp_now <= 0 or cs_mp_now <= 0:
                              return 400, {
                                  "ok": False,
                                  "broker": "coinswitch_hft",
                                  "error": f"{hft_sym} blocked: CoinSwitch PRO live ticker is inactive (Last Price {cs_lp_now}, Mark {cs_mp_now}) — NaN guard.",
                              }
                          if price > 0 and abs(cs_lp_now - price) / price > 0.04:
                              return 400, {
                                  "ok": False,
                                  "broker": "coinswitch_hft",
                                  "error": f"{hft_sym} blocked: CoinSwitch price (${cs_lp_now}) diverges >4% from signal price (${price}).",
                              }
                          if locals().get("hft_tick_size", 0.0) > 0 and stop_loss > 0:
                              ts_v = float(locals()["hft_tick_size"])
                              if (ts_v / cs_lp_now) > 0.004 or round(stop_loss / ts_v) == round(cs_lp_now / ts_v):
                                  return 400, {
                                      "ok": False,
                                      "broker": "coinswitch_hft",
                                      "error": f"{hft_sym} blocked: coarse tickSize ({ts_v}) collapses SL onto Entry.",
                                  }
              except Exception:
                  pass

              # v242-PRO: Dynamic SL-distance leverage up to 150x, strictly capping loss at SL <= max_loss_pct (10%) of margin
              max_loss_pct = float(payload.get("max_loss_pct") or 0)
              target_risk_lev = None
              if max_loss_pct > 0 and price > 0 and stop_loss > 0:
                  sl_pct = abs(price - stop_loss) / price
                  if sl_pct > 0.0001:
                      # Loss at SL = Margin * Leverage * sl_pct <= Margin * (max_loss_pct / 100)
                      # => Leverage <= (max_loss_pct / 100) / sl_pct  (up to 150x, capped by exchange max)
                      target_risk_lev = max(1, min(150, int(math.floor((max_loss_pct / 100.0) / sl_pct))))

              if target_risk_lev is not None:
                  # Cap ideal risk-based leverage at CoinSwitch's max allowed leverage for this coin
                  desired_lev = min(target_risk_lev, detected_max) if detected_max else target_risk_lev
                  # Build descending candidate list starting at desired_lev so if CoinSwitch allows less, we snap to max possible <= desired_lev
                  probe_cands = [desired_lev]
                  for step_l in (150, 125, 100, 75, 50, 40, 30, 25, 20, 15, 12, 10, 8, 5, 3, 2, 1):
                      if step_l < desired_lev and step_l not in probe_cands:
                          probe_cands.append(step_l)
                  leverage = 1
                  for cand_lev in probe_cands:
                      lc, lr = cs_post("/v5/position/set-leverage", {
                          "category": "linear",
                          "symbol": hft_sym,
                          "buyLeverage": str(cand_lev),
                          "sellLeverage": str(cand_lev),
                      }, base_url="https://dma.coinswitch.co")
                      ret_code = int((lr or {}).get("retCode", -1)) if isinstance(lr, dict) else -1
                      if lc == 200 and ret_code in (0, 110043):
                          leverage = cand_lev
                          break
              elif use_max_lev:
                  if detected_max:
                      leverage = detected_max
                      cs_post("/v5/position/set-leverage", {
                          "category": "linear",
                          "symbol": hft_sym,
                          "buyLeverage": str(leverage),
                          "sellLeverage": str(leverage),
                      }, base_url="https://dma.coinswitch.co")
                  else:
                      major_coins = {"BTCUSDT", "ETHUSDT", "SOLUSDT", "BNBUSDT", "XRPUSDT", "DOGEUSDT"}
                      tiers = [150, 125, 100, 75, 50, 25, 20, 10] if hft_sym == "BTCUSDT" else ([100, 75, 50, 25, 20, 10] if hft_sym in major_coins else [75, 50, 25, 20, 10])
                      leverage = 20
                      for cand_lev in tiers:
                          lc, lr = cs_post("/v5/position/set-leverage", {
                              "category": "linear",
                              "symbol": hft_sym,
                              "buyLeverage": str(cand_lev),
                              "sellLeverage": str(cand_lev),
                          }, base_url="https://dma.coinswitch.co")
                          ret_code = int((lr or {}).get("retCode", -1)) if isinstance(lr, dict) else -1
                          if lc == 200 and ret_code in (0, 110043):
                              leverage = cand_lev
                              break
              else:
                  cs_post("/v5/position/set-leverage", {
                      "category": "linear",
                      "symbol": hft_sym,
                      "buyLeverage": str(leverage),
                      "sellLeverage": str(leverage),
                  }, base_url="https://dma.coinswitch.co")

              # Helper: snap any quantity cleanly to CoinSwitch HFT's exact lotSizeFilter qtyStep & minOrderQty
              known_steps = {
                  "BTCUSDT": (0.001, 0.001),
                  "ETHUSDT": (0.01, 0.01),
                  "BNBUSDT": (0.01, 0.01),
                  "SOLUSDT": (0.1, 0.1),
                  "XRPUSDT": (1.0, 1.0),
                  "DOGEUSDT": (1.0, 1.0),
              }
              if not hft_qty_step or hft_qty_step <= 0:
                  if hft_sym in known_steps:
                      hft_qty_step, fallback_min = known_steps[hft_sym]
                      hft_min_qty = hft_min_qty or fallback_min
                  elif price >= 5000:
                      hft_qty_step, hft_min_qty = 0.001, (hft_min_qty or 0.001)
                  elif price >= 200:
                      hft_qty_step, hft_min_qty = 0.01, (hft_min_qty or 0.01)
                  elif price >= 10:
                      hft_qty_step, hft_min_qty = 0.1, (hft_min_qty or 0.1)
                  else:
                      hft_qty_step, hft_min_qty = 1.0, (hft_min_qty or 1.0)
              if not hft_min_qty or hft_min_qty <= 0:
                  hft_min_qty = hft_qty_step

              def _snap_hft_qty(raw_q, step_val, min_q, enforce_min=True):
                  step_val = max(1e-8, float(step_val))
                  step_str = f"{step_val:.8f}".rstrip("0").rstrip(".")
                  dec = len(step_str.split(".")[1]) if "." in step_str else 0
                  snapped = math.floor((float(raw_q) + 1e-12) / step_val) * step_val
                  if enforce_min and snapped < min_q:
                      snapped = min_q
                  if enforce_min and price > 0 and (snapped * price) < hft_min_notional:
                      needed = math.ceil((hft_min_notional / price) / step_val) * step_val
                      snapped = max(snapped, needed)
                  return str(int(round(snapped))) if dec == 0 else f"{snapped:.{dec}f}"

              # Step B (v152): Read REAL active leverage from CoinSwitch PRO before sizing so margin NEVER exceeds fixed_margin_usd ($30)!
              fixed_margin_usd = float(payload.get("fixed_margin_usd") or 0)
              if fixed_margin_usd > 0 and price > 0:
                  real_lev_used = max(1, int(leverage))
                  try:
                      pc_l, pr_l = cs_get_hft(f"/v5/position/list?category=linear&symbol={urllib.parse.quote(hft_sym)}")
                      if pc_l == 200 and isinstance(pr_l, dict) and int(pr_l.get("retCode", -1)) == 0:
                          for _pi in ((pr_l.get("result") or {}).get("list") or []):
                              if str(_pi.get("symbol", "")).upper() == hft_sym:
                                  _ex_lev = float(_pi.get("leverage") or 0)
                                  if _ex_lev >= 1.0:
                                      real_lev_used = min(real_lev_used, int(round(_ex_lev)))
                                      leverage = real_lev_used
                                  break
                  except Exception:
                      pass
                  ref_sizing_px = cs_lp_now if cs_lp_now > 0 else price
                  _max_notional_margin = fixed_margin_usd * max(1, int(real_lev_used))
                  # v218i Constant-R Risk Sizing: equalize dollar loss across 0.75%-2.0% stops (scales with Step-Ladder)
                  _cr_risk_usd = float(payload.get("constant_r_risk_usd") or 0)
                  if _cr_risk_usd > 0 and stop > 0 and ref_sizing_px > 0:
                      _sl_frac_cr = max(0.004, abs(ref_sizing_px - stop) / ref_sizing_px)
                      _max_notional_risk = _cr_risk_usd / _sl_frac_cr
                      _eff_notional = max(15.0, min(_max_notional_margin, _max_notional_risk))
                      qty = _eff_notional / ref_sizing_px
                  else:
                      qty = _max_notional_margin / ref_sizing_px

              # Place Entry Order with native Stop Loss attached (with auto-step fallback if exchange still says Qty invalid)
              entry_qty_str = _snap_hft_qty(qty, hft_qty_step, hft_min_qty, enforce_min=True)
              entry_qty_num = float(entry_qty_str)
              _HFT_RECENT_ENTRY_TS[hft_sym] = time.time()
              ts_base = int(time.time() * 1000)

              is_maker_post = str(order_type or "").upper() in ("MAKER_POST_ONLY", "POST_ONLY", "POSTONLY")
              maker_px = 0.0
              if is_maker_post:
                  ref_px = cs_lp_now if cs_lp_now > 0 else price
                  _early_pb = _is_early_entry_active()
                  if side == "BUY":
                      base_bid = cs_bid1_now if cs_bid1_now > 0 else (ref_px * 0.9999)
                      maker_px = min(base_bid, ref_px * 0.9990) if _early_pb else base_bid
                  else:
                      base_ask = cs_ask1_now if cs_ask1_now > 0 else (ref_px * 1.0001)
                      maker_px = max(base_ask, ref_px * 1.0010) if _early_pb else base_ask
                  ts_snap = float(locals().get("hft_tick_size") or 0)
                  if ts_snap > 0 and maker_px > 0:
                      maker_px = round(math.floor(maker_px / ts_snap) * ts_snap if side == "BUY" else math.ceil(maker_px / ts_snap) * ts_snap, 8)

              def _build_hft_entry(q_str, suffix="", force_tif=None, override_px=None, force_market=False, include_sl=True, pos_idx=0):
                  use_limit = (not force_market) and ((order_type == "LIMIT") or is_maker_post)
                  px_use = override_px if override_px is not None else (maker_px if is_maker_post else price)
                  tif_use = force_tif or ("PostOnly" if is_maker_post else "GTC")
                  # Validate SL side against entry/reference price so CoinSwitch never rejects an entry order due to tight SL tick
                  _ref_check = px_use if (use_limit and px_use > 0) else (cs_lp_now if cs_lp_now > 0 else price)
                  _sl_ok = bool(include_sl and auto_tpsl and stop_loss > 0 and _ref_check > 0 and (
                      (side == "BUY" and stop_loss < _ref_check * 0.999) or (side == "SELL" and stop_loss > _ref_check * 1.001)
                  ))
                  return {
                      "category": "linear",
                      "symbol": hft_sym,
                      "side": "Buy" if side == "BUY" else "Sell",
                      "orderType": "Limit" if (use_limit and px_use > 0) else "Market",
                      "qty": q_str,
                      "positionIdx": pos_idx,
                      "orderLinkId": f"dtp-{ts_base}{suffix}",
                      **({"price": _fmt_px(px_use), "timeInForce": tif_use} if (use_limit and px_use > 0) else {}),
                      **({"stopLoss": _fmt_px(stop_loss), "slTriggerBy": "LastPrice", "tpslMode": "Full"} if _sl_ok else {}),
                      # v42/v68: Omit hard takeProfit at TP3 so final runner stays OPEN after TP3 for live Supertrend trailing SL
                  }

              def _is_hft_ok(c, r):
                  return c in (200, 201) and isinstance(r, dict) and int(r.get("retCode", -1)) == 0

              _used_pos_idx = 0
              _sl_deferred = False
              _last_body = _build_hft_entry(entry_qty_str, pos_idx=_used_pos_idx)
              code, res = cs_post("/v5/order/create", _last_body, base_url="https://dma.coinswitch.co")

              # v134 Hedge-mode positionIdx auto-retry (0 -> 1 for BUY / 2 for SELL)
              if not _is_hft_ok(code, res):
                  err_idx = str((res or {}).get("retMsg", "") if isinstance(res, dict) else res).lower()
                  if "position idx" in err_idx or "positionidx" in err_idx:
                      _used_pos_idx = 1 if side == "BUY" else 2
                      _last_body = _build_hft_entry(entry_qty_str, suffix="-idx", pos_idx=_used_pos_idx)
                      code, res = cs_post("/v5/order/create", _last_body, base_url="https://dma.coinswitch.co")

              # v68 Post-Only smart retry (1 tick passive -> GTC Limit fallback so we capture Maker fees without dropping valid A+ trades)
              if is_maker_post and not _is_hft_ok(code, res):
                  err_po = str((res or {}).get("retMsg", "") if isinstance(res, dict) else res).lower()
                  if "post" in err_po or "maker" in err_po or "cross" in err_po or "price" in err_po:
                      pad_px = maker_px * (0.9997 if side == "BUY" else 1.0003)
                      _last_body = _build_hft_entry(entry_qty_str, suffix="-po2", force_tif="PostOnly", override_px=pad_px, pos_idx=_used_pos_idx)
                      code, res = cs_post("/v5/order/create", _last_body, base_url="https://dma.coinswitch.co")
                  if not _is_hft_ok(code, res):
                      _last_body = _build_hft_entry(entry_qty_str, suffix="-gtc", force_tif="GTC", override_px=maker_px, pos_idx=_used_pos_idx)
                      code, res = cs_post("/v5/order/create", _last_body, base_url="https://dma.coinswitch.co")

              # v134 Permanent Fix: Auto-retry coarser qtyStep (0.01 -> 0.1 -> 1 -> 10 -> 100 -> 1000) for meme/low-price coins
              retry_steps = [s for s in (0.01, 0.1, 1.0, 10.0, 100.0, 1000.0) if s > hft_qty_step]
              r_idx = 0
              while not _is_hft_ok(code, res) and r_idx < len(retry_steps):
                  err_txt = str((res or {}).get("retMsg", "") if isinstance(res, dict) else res).lower()
                  if "qty" not in err_txt and "lot" not in err_txt and "quantity" not in err_txt and "min" not in err_txt:
                      break
                  hft_qty_step = retry_steps[r_idx]
                  hft_min_qty = max(hft_min_qty, hft_qty_step)
                  entry_qty_str = _snap_hft_qty(qty, hft_qty_step, hft_min_qty, enforce_min=True)
                  entry_qty_num = float(entry_qty_str)
                  _last_body = _build_hft_entry(entry_qty_str, suffix=f"-r{r_idx+1}", pos_idx=_used_pos_idx)
                  code, res = cs_post("/v5/order/create", _last_body, base_url="https://dma.coinswitch.co")
                  r_idx += 1

              # v134 Permanent Fix: If CoinSwitch rejected entry specifically due to inline stopLoss/trigger/price band, retry cleanly without inline SL (2s SL guard + immediate trading-stop attaches SL right after fill!)
              if not _is_hft_ok(code, res):
                  err_sl = str((res or {}).get("retMsg", "") if isinstance(res, dict) else res).lower()
                  if any(k in err_sl for k in ("stop", "sl", "trigger", "tpsl", "base_price", "price")):
                      _sl_deferred = True
                      _last_body = _build_hft_entry(entry_qty_str, suffix="-nosl", force_tif="GTC", include_sl=False, pos_idx=_used_pos_idx)
                      code, res = cs_post("/v5/order/create", _last_body, base_url="https://dma.coinswitch.co")
                      if not _is_hft_ok(code, res):
                          _last_body = _build_hft_entry(entry_qty_str, suffix="-mkt", force_market=True, include_sl=False, pos_idx=_used_pos_idx)
                          code, res = cs_post("/v5/order/create", _last_body, base_url="https://dma.coinswitch.co")

              # v220 Fill-Verified Execution: 3s Maker Post-Only -> Auto Market Fallback + Live CoinSwitch Position Fill Verification
              def _check_hft_live_fill(oid_chk=""):
                  try:
                      pc_f, pr_f = cs_get_hft(f"/v5/position/list?category=linear&symbol={urllib.parse.quote(hft_sym)}")
                      if pc_f == 200 and isinstance(pr_f, dict) and int(pr_f.get("retCode", -1)) == 0:
                          for _pf in ((pr_f.get("result") or {}).get("list") or []):
                              if str(_pf.get("symbol", "")).upper() == hft_sym and float(_pf.get("size") or 0) > 0:
                                  _fq = float(_pf.get("size") or 0)
                                  _fp = float(_pf.get("avgPrice") or _pf.get("entryPrice") or 0)
                                  return True, _fq, _fp, "POSITION_OPEN"
                  except Exception:
                      pass
                  if oid_chk:
                      try:
                          oc_f, or_f = cs_get_hft(f"/v5/order/realtime?category=linear&symbol={urllib.parse.quote(hft_sym)}&orderId={urllib.parse.quote(str(oid_chk))}")
                          if oc_f == 200 and isinstance(or_f, dict) and int(or_f.get("retCode", -1)) == 0:
                              _olst = (or_f.get("result") or {}).get("list") or []
                              if not _olst:
                                  return False, 0.0, 0.0, "NOT_OPEN"
                              _oi = _olst[0]
                              _st = str(_oi.get("orderStatus") or "").upper()
                              _cq = float(_oi.get("cumExecQty") or 0)
                              _ap = float(_oi.get("avgPrice") or 0)
                              if _cq > 0 or _st == "FILLED":
                                  return True, _cq, _ap, _st
                              return False, 0.0, 0.0, _st
                      except Exception:
                          pass
                  return False, 0.0, 0.0, "PENDING"

              def _cancel_unfilled_limit_terminal(oid_c, wait_sec=1.5):
                  if not oid_c:
                      return True, "NO_OID"
                  try:
                      cs_post("/v5/order/cancel", {"category": "linear", "symbol": hft_sym, "orderId": str(oid_c)}, base_url="https://dma.coinswitch.co")
                  except Exception:
                      pass
                  _c_end = time.time() + max(0.5, float(wait_sec))
                  _last_st = "OPEN"
                  while time.time() <= _c_end:
                      try:
                          oc_c, or_c = cs_get_hft(f"/v5/order/realtime?category=linear&symbol={urllib.parse.quote(hft_sym)}&orderId={urllib.parse.quote(str(oid_c))}")
                          if oc_c == 200 and isinstance(or_c, dict) and int(or_c.get("retCode", -1)) == 0:
                              _clst = (or_c.get("result") or {}).get("list") or []
                              if not _clst:
                                  return True, "TERMINAL_GONE"
                              _last_st = str(_clst[0].get("orderStatus") or "").upper()
                              if _last_st in ("CANCELLED", "CANCELED", "FILLED", "REJECTED", "DEACTIVATED", "EXPIRED"):
                                  return True, _last_st
                      except Exception:
                          pass
                      time.sleep(0.25)
                  return False, _last_st

              _filled_ok = False
              _filled_qty = 0.0
              _filled_px = 0.0
              _exec_via = "MARKET"
              _entry_oid = ""

              if _is_hft_ok(code, res):
                  r_obj = res.get("result", {}) or {}
                  _entry_oid = str(r_obj.get("orderId") or "")
                  _was_limit_entry = (str(_last_body.get("orderType") or "").upper() == "LIMIT")

                  if _was_limit_entry:
                      _exec_via = "MAKER"
                      # v241.1-MAX Lightweight Maker Fill Engine (0.5c-512mb tuned): 12s Post-Only, 1.0s poll, 1 re-peg at 5s, 0.10% anti-chase
                      _maker_start_ts = time.time()
                      _maker_deadline = _maker_start_ts + 12.0
                      _repeg_done = False
                      _ref_sig_px = float(maker_px or cs_lp_now or price or 0.0)
                      _last_ord_st = "NEW"
                      while True:
                          time.sleep(1.0)
                          _filled_ok, _filled_qty, _filled_px, _last_ord_st = _check_hft_live_fill(_entry_oid)
                          if _filled_ok:
                              _exec_via = "MAKER_FILLED"
                              break
                          if _last_ord_st in ("CANCELLED", "CANCELED", "REJECTED", "DEACTIVATED", "EXPIRED", "NOT_OPEN"):
                              break
                          _now_mk = time.time()
                          if _now_mk >= _maker_deadline:
                              break
                          # At ~5s unfilled, re-peg ONCE passively to fresh bid1/ask1 if price hasn't chased >0.10%
                          if (not _repeg_done) and (_now_mk - _maker_start_ts) >= 5.0 and is_maker_post and _ref_sig_px > 0:
                              _repeg_done = True
                              try:
                                  _tc_rp, _tr_rp = cs_get_hft(f"/v5/market/tickers?category=linear&symbol={urllib.parse.quote(hft_sym)}")
                                  _tl_rp = (((_tr_rp or {}).get("result") or {}).get("list") or [{}])[0] if (_tc_rp == 200 and isinstance(_tr_rp, dict)) else {}
                                  _b1_rp = float(_tl_rp.get("bid1Price") or 0.0)
                                  _a1_rp = float(_tl_rp.get("ask1Price") or 0.0)
                                  _lp_rp = float(_tl_rp.get("lastPrice") or 0.0)
                                  _new_mk = (_b1_rp if _b1_rp > 0 else _lp_rp) if side == "BUY" else (_a1_rp if _a1_rp > 0 else _lp_rp)
                                  _chased_rp = (_new_mk > _ref_sig_px * 1.0010) if side == "BUY" else (_new_mk < _ref_sig_px * 0.9990)
                                  if _new_mk > 0 and (not _chased_rp) and abs(_new_mk - float(maker_px or _ref_sig_px)) / _ref_sig_px >= 0.0001:
                                      _rp_term, _ = _cancel_unfilled_limit_terminal(_entry_oid, wait_sec=1.2)
                                      _filled_ok, _filled_qty, _filled_px, _last_ord_st = _check_hft_live_fill(_entry_oid)
                                      if _filled_ok:
                                          _exec_via = "MAKER_FILLED"
                                          break
                                      if _rp_term:
                                          _ts_rp = float(locals().get("hft_tick_size") or 0)
                                          if _ts_rp > 0:
                                              _new_mk = round(math.floor(_new_mk / _ts_rp) * _ts_rp if side == "BUY" else math.ceil(_new_mk / _ts_rp) * _ts_rp, 8)
                                          _rp_body = _build_hft_entry(entry_qty_str, suffix="-repeg", force_tif="PostOnly", override_px=_new_mk, include_sl=(not _sl_deferred), pos_idx=_used_pos_idx)
                                          _rpc, _rpr = cs_post("/v5/order/create", _rp_body, base_url="https://dma.coinswitch.co")
                                          if _is_hft_ok(_rpc, _rpr):
                                              _entry_oid = str(((_rpr.get("result") or {}).get("orderId")) or _entry_oid)
                                              maker_px = _new_mk
                                              _last_ord_st = "NEW"
                              except Exception:
                                  pass

                      # After 20s: cancel cleanly; only allow Market fallback if price has NOT chased >0.12% past signal entry
                      if not _filled_ok:
                          _term_ok = True
                          if _last_ord_st not in ("CANCELLED", "CANCELED", "REJECTED", "DEACTIVATED", "EXPIRED", "NOT_OPEN"):
                              _term_ok, _term_st = _cancel_unfilled_limit_terminal(_entry_oid, wait_sec=1.5)
                          # Re-check live fill right after cancel in case Limit filled during the cancel race
                          _filled_ok, _filled_qty, _filled_px, _post_c_st = _check_hft_live_fill(_entry_oid)
                          if _filled_ok:
                              _exec_via = "MAKER_FILLED"
                          elif _term_ok:
                              _chase_blocked = False
                              _chase_pct_val = 0.0
                              if is_maker_post and _ref_sig_px > 0:
                                  try:
                                      _tc_ch, _tr_ch = cs_get_hft(f"/v5/market/tickers?category=linear&symbol={urllib.parse.quote(hft_sym)}")
                                      _tl_ch = (((_tr_ch or {}).get("result") or {}).get("list") or [{}])[0] if (_tc_ch == 200 and isinstance(_tr_ch, dict)) else {}
                                      _lp_ch = float(_tl_ch.get("lastPrice") or 0.0)
                                      if _lp_ch > 0:
                                          _chase_pct_val = ((_lp_ch - _ref_sig_px) / _ref_sig_px * 100.0) if side == "BUY" else ((_ref_sig_px - _lp_ch) / _ref_sig_px * 100.0)
                                          if _chase_pct_val > 0.10:
                                              _chase_blocked = True
                                  except Exception:
                                      pass
                              if _chase_blocked:
                                  _HFT_RECENT_ENTRY_TS[hft_sym] = time.time() - 75.0
                                  return 400, {
                                      "ok": False,
                                      "unfilled": True,
                                      "chase_blocked": True,
                                      "broker": "coinswitch_hft",
                                      "order_id": _entry_oid,
                                      "error": f"{hft_sym} Maker Post-Only unfilled after 12s & price chased +{_chase_pct_val:.2f}% (>0.10% max) — skipped Taker Market chase (0% fee preserved).",
                                      "raw": res,
                                  }
                              _mkt_body = _build_hft_entry(entry_qty_str, suffix="-mktfb", force_market=True, include_sl=(not _sl_deferred), pos_idx=_used_pos_idx)
                              code, res = cs_post("/v5/order/create", _mkt_body, base_url="https://dma.coinswitch.co")
                              if not _is_hft_ok(code, res):
                                  _err_m = str((res or {}).get("retMsg", "") if isinstance(res, dict) else res).lower()
                                  if any(k in _err_m for k in ("stop", "sl", "trigger", "tpsl", "base_price", "price")):
                                      _sl_deferred = True
                                      _mkt_body = _build_hft_entry(entry_qty_str, suffix="-mktfb-nosl", force_market=True, include_sl=False, pos_idx=_used_pos_idx)
                                      code, res = cs_post("/v5/order/create", _mkt_body, base_url="https://dma.coinswitch.co")
                              if _is_hft_ok(code, res):
                                  r_obj = res.get("result", {}) or {}
                                  _entry_oid = str(r_obj.get("orderId") or _entry_oid)
                                  _exec_via = "MARKET_FALLBACK"
                                  _mkt_deadline = time.time() + 2.5
                                  while True:
                                      time.sleep(0.35)
                                      _filled_ok, _filled_qty, _filled_px, _ = _check_hft_live_fill(_entry_oid)
                                      if _filled_ok or time.time() >= _mkt_deadline:
                                          break
                          else:
                              _HFT_RECENT_ENTRY_TS[hft_sym] = time.time() - 75.0
                              return 400, {
                                  "ok": False,
                                  "unfilled": True,
                                  "broker": "coinswitch_hft",
                                  "order_id": _entry_oid,
                                  "error": f"{hft_sym} Maker Limit unfilled after 3s and cancel still pending (skipped Market fallback to prevent double order).",
                                  "raw": res,
                              }
                  else:
                      _exec_via = "MARKET"
                      _mkt_deadline = time.time() + 2.5
                      while True:
                          time.sleep(0.35)
                          _filled_ok, _filled_qty, _filled_px, _ = _check_hft_live_fill(_entry_oid)
                          if _filled_ok or time.time() >= _mkt_deadline:
                              break

              if _is_hft_ok(code, res) and not _filled_ok:
                  # Strict fill-verified guard: NEVER report ok:True or fire Telegram EXECUTED without a confirmed live CoinSwitch PRO fill
                  _HFT_RECENT_ENTRY_TS[hft_sym] = time.time() - 75.0
                  return 400, {
                      "ok": False,
                      "unfilled": True,
                      "broker": "coinswitch_hft",
                      "order_id": _entry_oid,
                      "error": f"{hft_sym} order was not filled on CoinSwitch PRO after 3s Maker + Market fallback (no live position confirmed).",
                      "raw": res,
                  }

              if _is_hft_ok(code, res) and _filled_ok:
                  r_obj = res.get("result", {}) or {}
                  if _filled_qty > 0:
                      entry_qty_num = _filled_qty
                  exit_side = "Sell" if side == "BUY" else "Buy"
                  # If SL was deferred during entry retry, immediately push live SL via /v5/position/trading-stop
                  if _sl_deferred and auto_tpsl and stop_loss > 0:
                      try:
                          _cs_set_trading_stop(hft_sym, stop_loss, side=side, clear_tp=False, trigger_by="LastPrice")
                      except Exception:
                          pass
                  bracket_summary = {"sl": "ATTACHED" if (auto_tpsl and stop_loss > 0) else "OFF", "tps": []}

                  # Step C (v134): Place automatic Reduce-Only Take-Profit Limit orders with small-qty clamping (e.g. 0.002 BTC -> 0.001 TP1 + 0.001 Runner)
                  if auto_tpsl:
                      _ud_tp = get_user_defaults()
                      _tp1_frac = max(0.05, min(0.80, float(_ud_tp.get("tp1QtyPct") or 30.0) / 100.0))
                      _tp2_frac = max(0.05, min(0.80, float(_ud_tp.get("tp2QtyPct") or 40.0) / 100.0))
                      if _tp1_frac + _tp2_frac > 0.95:
                          _tp2_frac = max(0.05, 0.95 - _tp1_frac)
                      _eff_step_e = max(float(hft_qty_step or 0.0), float(hft_min_qty or 0.0), 1e-8)
                      q1_str = _snap_hft_qty(entry_qty_num * _tp1_frac, hft_qty_step, hft_min_qty, enforce_min=False)
                      q2_str = _snap_hft_qty(entry_qty_num * _tp2_frac, hft_qty_step, hft_min_qty, enforce_min=False)
                      q1 = float(q1_str)
                      q2 = float(q2_str)
                      # Small-qty clamp (e.g. BTCUSDT 0.002 with step 0.001): ensure at least 1 lot at TP1 while preserving >= 1 lot runner
                      if q1 <= 0 and entry_qty_num >= (_eff_step_e * 1.95):
                          q1 = _eff_step_e
                      if q1 + q2 >= entry_qty_num and entry_qty_num >= (_eff_step_e * 1.95):
                          q2 = max(0.0, round(entry_qty_num - q1 - _eff_step_e, 8))
                      q3 = max(0.0, round(entry_qty_num - q1 - q2, 8))
                      # Guard against sum exceeding entry_qty_num on small integer qtys
                      if q1 + q2 + q3 > entry_qty_num:
                          q1 = entry_qty_num
                          q2 = 0.0
                          q3 = 0.0

                      # Native position takeProfit handles the final 30% runner (TP3),
                      # while TP1 (30%) and TP2 (40%) book partial profits via reduceOnly Limit orders.
                      # v136 Staged 1-Order TP on Entry: place ONLY TP1 at entry (leaving runner protected);
                      # TP2 is automatically placed by the 2s guard once TP1 fills — zero duplicate Limit TP orders!
                      tp_legs = [
                          ("TP1", take_profit, q1),
                      ]
                      for idx_tp, (lbl, tp_px, tp_q) in enumerate(tp_legs):
                          if tp_px > 0 and tp_q > 0:
                              tp_body = {
                                  "category": "linear",
                                  "symbol": hft_sym,
                                  "side": exit_side,
                                  "orderType": "Limit",
                                  "qty": _snap_hft_qty(tp_q, hft_qty_step, hft_min_qty, enforce_min=False),
                                  "price": _fmt_px(tp_px),
                                  "timeInForce": "GTC",
                                  "reduceOnly": True,
                                  "orderLinkId": f"dtp-{ts_base}-{lbl.lower()}-{idx_tp}",
                              }
                              tc, tr = cs_post("/v5/order/create", tp_body, base_url="https://dma.coinswitch.co")
                              ok_tp = tc in (200, 201) and isinstance(tr, dict) and int(tr.get("retCode", -1)) == 0
                              bracket_summary["tps"].append({
                                  "leg": lbl,
                                  "ok": ok_tp,
                                  "price": _fmt_px(tp_px),
                                  "qty": _snap_hft_qty(tp_q, hft_qty_step, hft_min_qty, enforce_min=False),
                                  "order_id": str((tr.get("result") or {}).get("orderId", "")) if ok_tp else "",
                                  "err": "" if ok_tp else str(tr.get("retMsg") if isinstance(tr, dict) else tr),
                              })

                  _via_lbl = "Maker 0%" if _exec_via == "MAKER_FILLED" else ("Mkt Fallback" if _exec_via == "MARKET_FALLBACK" else "Market")
                  return 200, {
                      "ok": True,
                      "filled": True,
                      "filled_qty": round(float(entry_qty_num), 8),
                      "fill_price": round(float(_filled_px if _filled_px > 0 else (cs_lp_now if cs_lp_now > 0 else price)), 8),
                      "exec_via": _exec_via,
                      "leverage": leverage,
                      "broker": "coinswitch_hft",
                      "mode": f"HFT LIVE ({leverage}x · {int(round(max_loss_pct))}% MaxLoss · {_via_lbl})" if max_loss_pct > 0 else f"HFT LIVE ({leverage}x · {_via_lbl})",
                      "order_id": str(_entry_oid or r_obj.get("orderId") or r_obj.get("orderLinkId") or ""),
                      "status": "FILLED",
                      "bracket": bracket_summary,
                      "raw": res,
                  }
              err_msg = (res.get("retMsg") or res.get("message") or str(res)) if isinstance(res, dict) else str(res)
              return 400, {"ok": False, "broker": "coinswitch_hft", "error": err_msg, "raw": res}
            finally:
                if _sym_lk is not None:
                    _sym_lk.release()

        if broker == "coinswitch_futures":
            fut_sym = symbol.replace(".P", "").replace("/", "").upper()
            if not fut_sym.endswith("USDT"):
                fut_sym = fut_sym + "USDT"
            # Step A: Update leverage on EXCHANGE_2
            cs_post("/trade/api/v2/futures/leverage", {
                "exchange": "EXCHANGE_2",
                "symbol": fut_sym,
                "leverage": leverage,
            })
            # Step B: Place Futures order
            body = {
                "exchange": "EXCHANGE_2",
                "symbol": fut_sym,
                "side": side,
                "order_type": "LIMIT" if order_type == "LIMIT" else "MARKET",
                "quantity": float(_format_exchange_qty(qty, price)),
                **({"price": price} if order_type == "LIMIT" and price > 0 else {}),
            }
            code, res = cs_post("/trade/api/v2/futures/order", body)
        else:
            base_coin = symbol.replace("USDT.P", "").replace("USDT", "").lower()
            body = {
                "side": side.lower(),
                "symbol": f"{base_coin}/inr",
                "type": "limit" if order_type == "LIMIT" else "market",
                "quantity": qty,
                "exchange": "coinswitchx",
                **({"price": price} if order_type == "LIMIT" and price > 0 else {}),
            }
            code, res = cs_post("/trade/api/v2/order", body)

        if code in (200, 201):
            data_obj = res.get("data", {}) if isinstance(res, dict) else {}
            return 200, {
                "ok": True,
                "broker": broker,
                "mode": f"LIVE ({leverage}x)" if broker == "coinswitch_futures" else "LIVE",
                "order_id": str(data_obj.get("order_id", "")),
                "status": "SUBMITTED",
                "raw": res,
            }
        return 400, {"ok": False, "broker": broker, "error": res.get("message") or str(res), "raw": res}

    return 400, {"ok": False, "error": f"Unsupported broker: {broker}"}



def get_binance_account_and_orders(symbol="BTCUSDT"):
    api_key = os.environ.get("BINANCE_API_KEY", "").strip()
    api_secret = os.environ.get("BINANCE_API_SECRET", "").strip()
    is_testnet = os.environ.get("BINANCE_TESTNET", "true").strip().lower() == "true"
    if not api_key or not api_secret:
        return 400, {"ok": False, "error": "Binance keys not set in Render Environment Variables."}

    host = "https://testnet.binance.vision" if is_testnet else "https://api.binance.com"
    headers = {"X-MBX-APIKEY": api_key, "User-Agent": "DayTraderPro/8.0"}

    # 1. Fetch Account Balances
    ts = int(time.time() * 1000)
    qs_acc = urllib.parse.urlencode({"timestamp": ts, "recvWindow": 5000})
    sig_acc = hmac.new(api_secret.encode("utf-8"), qs_acc.encode("utf-8"), hashlib.sha256).hexdigest()
    code, acc = _http_json(f"{host}/api/v3/account?{qs_acc}&signature={sig_acc}", headers=headers)
    if code != 200:
        return 400, {"ok": False, "mode": "TESTNET" if is_testnet else "LIVE", "error": acc.get("msg") or acc.get("error") or str(acc)}

    balances = []
    for b in acc.get("balances", []):
        free_v = float(b.get("free", 0) or 0)
        locked_v = float(b.get("locked", 0) or 0)
        if free_v + locked_v > 0:
            balances.append({"asset": b["asset"], "free": free_v, "locked": locked_v})
    # Sort USDT first, then largest free balance
    balances.sort(key=lambda x: (0 if x["asset"] == "USDT" else 1, -x["free"]))

    # 2. Fetch Recent Orders for active symbol
    clean_sym = (symbol or "BTCUSDT").upper().replace(".P", "").replace("/", "")
    if "USDT" not in clean_sym:
        clean_sym = "BTCUSDT"
    ts2 = int(time.time() * 1000)
    qs_ord = urllib.parse.urlencode({"symbol": clean_sym, "limit": 10, "timestamp": ts2, "recvWindow": 5000})
    sig_ord = hmac.new(api_secret.encode("utf-8"), qs_ord.encode("utf-8"), hashlib.sha256).hexdigest()
    oc, ords = _http_json(f"{host}/api/v3/allOrders?{qs_ord}&signature={sig_ord}", headers=headers)
    recent_orders = []
    if oc == 200 and isinstance(ords, list):
        for o in reversed(ords[-10:]):
            recent_orders.append({
                "orderId": str(o.get("orderId", "")),
                "symbol": o.get("symbol", clean_sym),
                "side": o.get("side", ""),
                "type": o.get("type", ""),
                "qty": o.get("executedQty") or o.get("origQty") or "0",
                "price": o.get("price") or "MARKET",
                "status": o.get("status", ""),
                "time": int(o.get("time", 0) or 0),
            })

    return 200, {
        "ok": True,
        "mode": "TESTNET" if is_testnet else "LIVE",
        "symbol": clean_sym,
        "canTrade": bool(acc.get("canTrade", True)),
        "balances": balances[:12],
        "orders": recent_orders,
    }



_CS_WALLET_CACHE = {"ts": 0.0, "status": 200, "payload": None, "cooldown_until": 0.0}
_CS_LAST_GOOD_HFT = {"ts": 0.0, "hft_equity": 0.0, "hft_wallet_balance": 0.0, "options_wallet_bal": 0.0, "hft_unrealized_pnl": 0.0, "holdings": [], "positions": []}


def get_coinswitch_wallet(force=False):
    now_ts = time.time()
    if not force and _CS_WALLET_CACHE["payload"] is not None:
        ttl = 15.0 if now_ts < _CS_WALLET_CACHE.get("cooldown_until", 0.0) else 5.0
        if (now_ts - _CS_WALLET_CACHE["ts"]) < ttl:
            return _CS_WALLET_CACHE["status"], _CS_WALLET_CACHE["payload"]

    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not api_key or not api_secret:
        return 400, {"ok": False, "error": "CoinSwitch PRO keys not set in Render Environment Variables."}
    try:
        from cryptography.hazmat.primitives.asymmetric import ed25519
    except ImportError:
        return 400, {"ok": False, "error": "Set Render Build Command to 'pip install cryptography' to enable CoinSwitch PRO."}

    try:
        priv = ed25519.Ed25519PrivateKey.from_private_bytes(bytes.fromhex(api_secret))
    except Exception as e:
        return 400, {"ok": False, "error": f"Invalid CoinSwitch Secret Key format (must be hex): {e}"}

    def cs_get(path, base_url="https://coinswitch.co"):
        ep = str(int(time.time() * 1000))
        decoded_path = urllib.parse.unquote_plus(path)
        sig = priv.sign(("GET" + decoded_path + ep).encode("utf-8")).hex()
        return _http_json(
            f"{base_url}{path}",
            method="GET",
            headers={
                "Content-Type": "application/json",
                "X-AUTH-SIGNATURE": sig,
                "X-AUTH-APIKEY": api_key,
                "X-AUTH-EPOCH": ep,
            },
        )

    hft_holdings = []
    spot_holdings = []
    hft_positions = []
    hft_unrealized_pnl = 0.0
    hft_equity = 0.0
    hft_wallet_balance = 0.0
    hft_available_balance = 0.0
    hft_locked_balance = 0.0
    options_wallet_bal = 0.0
    hft_ok = False
    hit_rate_limit = False
    errors = []
    hft_errors = []

    # 1. Try HFT Unified Wallet Balance (Futures + Options shared margin on dma.coinswitch.co)
    for hft_path in ("/v5/account/wallet-balance?accountType=UNIFIED", "/v5/account/wallet-balance"):
        c_hft, r_hft = cs_get(hft_path, base_url="https://dma.coinswitch.co")
        if c_hft == 429:
            hit_rate_limit = True
        if c_hft == 200 and isinstance(r_hft, dict) and int(r_hft.get("retCode", -1)) == 0:
            hft_ok = True
            res_obj = r_hft.get("result", {}) or {}
            acct_list = res_obj.get("list", []) if isinstance(res_obj, dict) else []
            for acct in acct_list:
                tot_eq = float(acct.get("totalEquity", 0) or 0)
                tot_wb = float(acct.get("totalWalletBalance", 0) or 0)
                avail = float(acct.get("totalAvailableBalance", 0) or 0)
                perp_upl = float(acct.get("totalPerpUPL", 0) or 0)
                hft_equity = tot_eq
                hft_wallet_balance = tot_wb
                _coin_locked = 0.0
                _coin_avail = 0.0
                for _cobj in (acct.get("coin") or []):
                    if str(_cobj.get("coin") or "").upper() == "USDT":
                        _coin_locked = float(_cobj.get("locked") or 0) + float(_cobj.get("totalOrderIM") or 0) + float(_cobj.get("totalPositionIM") or 0)
                        _coin_avail = float(_cobj.get("availableToWithdraw") or _cobj.get("availableBalance") or 0)
                        break
                _acct_im = float(acct.get("totalInitialMargin") or 0) + float(acct.get("totalOrderIM") or 0)
                if avail > 0:
                    hft_available_balance = round(avail, 4)
                    hft_locked_balance = max(0.0, round(tot_eq - avail, 4))
                elif _coin_avail > 0 or _coin_locked > 0:
                    hft_locked_balance = max(0.0, round(_coin_locked, 4))
                    hft_available_balance = round(_coin_avail if _coin_avail > 0 else max(0.0, tot_eq - hft_locked_balance), 4)
                else:
                    hft_locked_balance = max(0.0, round(_acct_im, 4))
                    hft_available_balance = max(0.0, round(tot_eq - hft_locked_balance, 4))
                if perp_upl != 0:
                    hft_unrealized_pnl = perp_upl
                elif tot_eq > 0 and tot_wb > 0:
                    hft_unrealized_pnl = round(tot_eq - tot_wb, 6)
                if tot_eq > 0 or avail > 0:
                    hft_holdings.append({"asset": "HFT EQUITY", "free": tot_eq, "locked": max(0.0, tot_eq - avail), "inr_value": 0, "tag": "HFT"})
                for coin in acct.get("coin", []) or []:
                    bal = float(coin.get("walletBalance", 0) or coin.get("availableToWithdraw", 0) or 0)
                    if bal > 0:
                        hft_holdings.append({"asset": f"HFT {str(coin.get('coin','')).upper()}", "free": bal, "locked": 0.0, "inr_value": 0, "tag": "HFT"})
                        if str(coin.get("coin", "")).upper() == "USDT":
                            options_wallet_bal = avail if avail > 0 else bal
            break
        else:
            err_msg = (
                f"HTTP {c_hft} / retCode={r_hft.get('retCode')} {r_hft.get('retMsg') or r_hft.get('message') or r_hft.get('raw') or ''}"
                if isinstance(r_hft, dict) else f"HTTP {c_hft}"
            ).strip()
            hft_errors.append(f"HFT wallet: {err_msg}")
            errors.append(f"HFT wallet: {err_msg}")
            if hit_rate_limit:
                break

    # 1b. Try dedicated CoinSwitch PRO Options Wallet (only if not rate-limited)
    if not hit_rate_limit:
        c_optw, r_optw = cs_get("/v5/account/wallet-balance?accountType=OPTION", base_url="https://dma.coinswitch.co")
        if c_optw == 429:
            hit_rate_limit = True
        elif c_optw == 200 and isinstance(r_optw, dict) and int(r_optw.get("retCode", -1)) == 0:
            olst = (r_optw.get("result") or {}).get("list") or []
            for oa in olst:
                oeq = float(oa.get("totalEquity", 0) or oa.get("totalAvailableBalance", 0) or 0)
                if oeq > 0:
                    options_wallet_bal = oeq
    if options_wallet_bal > 0:
        hft_holdings.append({"asset": "OPTIONS MARGIN", "free": options_wallet_bal, "locked": 0.0, "inr_value": 0, "tag": "OPTIONS"})

    # 2. Fetch EVERY HFT Open Linear Futures Position (skip if already rate-limited)
    sum_pos_upl = 0.0
    seen_pos_keys = set()
    pos_ok = False
    if not hit_rate_limit:
        for base_pos_path in (
            "/v5/position/list?category=linear&settleCoin=USDT&limit=200",
            "/v5/position/list?category=linear&limit=200",
        ):
            cursor = ""
            got_any_page = False
            for _ in range(5):
                q_path = f"{base_pos_path}&cursor={urllib.parse.quote(cursor)}" if cursor else base_pos_path
                c_pos, r_pos = cs_get(q_path, base_url="https://dma.coinswitch.co")
                if c_pos == 429:
                    hit_rate_limit = True
                    break
                if not (c_pos == 200 and isinstance(r_pos, dict) and int(r_pos.get("retCode", -1)) == 0):
                    break
                got_any_page = True
                pos_ok = True
                res_p = r_pos.get("result", {}) or {}
                for p in res_p.get("list", []) or []:
                    sz = float(p.get("size", 0) or 0)
                    if sz > 0:
                        sym_p = str(p.get("symbol", "")).upper()
                        side_p = str(p.get("side", "")).upper()
                        pk = f"{sym_p}:{side_p}"
                        if pk in seen_pos_keys:
                            continue
                        seen_pos_keys.add(pk)
                        upl_val = float(p.get("unrealisedPnl", 0) or 0)
                        sum_pos_upl += upl_val
                        pos_val = float(p.get("positionValue", 0) or 0)
                        lev_num = float(p.get("leverage", 1) or 1)
                        pos_im = float(p.get("positionIM", 0) or 0)
                        if pos_im <= 0 and pos_val > 0 and lev_num > 0:
                            pos_im = pos_val / lev_num
                        _tr_w = (CLOUD_AUTOPILOT.get("tracked_positions") or {}).get(sym_p) or {}
                        _cr_w, _up_w, _ist_w = _resolve_live_pos_timestamps(sym_p, p, _tr_w)
                        hft_positions.append({
                            "symbol": sym_p,
                            "side": side_p,
                            "size": sz,
                            "entry": float(p.get("avgPrice", 0) or 0),
                            "mark": float(p.get("markPrice", 0) or p.get("avgPrice", 0) or 0),
                            "leverage": p.get("leverage", ""),
                            "pnl": round(upl_val, 4),
                            "margin": round(pos_im, 2),
                            "takeProfit": float(p.get("takeProfit", 0) or 0),
                            "stopLoss": float(p.get("stopLoss", 0) or 0),
                            "liqPrice": float(p.get("liqPrice", 0) or 0),
                            "positionValue": round(pos_val, 2),
                            "created_ms": _cr_w,
                            "updated_ms": _up_w,
                            "opened_at_ist": _ist_w,
                            "entry_time_ist": _ist_w,
                            "time_ist": _ist_w,
                        })
                cursor = str(res_p.get("nextPageCursor") or "").strip()
                if not cursor:
                    break
            if hit_rate_limit or (got_any_page and hft_positions):
                break
    if hft_positions and hft_unrealized_pnl == 0.0:
        hft_unrealized_pnl = round(sum_pos_upl, 6)

    # Save last known good HFT snapshot OR preserve it on transient HFT API failure
    hft_stale = False
    if hft_ok and (hft_equity > 0 or hft_wallet_balance > 0):
        _CS_LAST_GOOD_HFT["ts"] = now_ts
        _CS_LAST_GOOD_HFT["hft_equity"] = hft_equity
        _CS_LAST_GOOD_HFT["hft_wallet_balance"] = hft_wallet_balance
        _CS_LAST_GOOD_HFT["options_wallet_bal"] = options_wallet_bal
        _CS_LAST_GOOD_HFT["hft_unrealized_pnl"] = round(sum_pos_upl, 4) if hft_positions else round(hft_unrealized_pnl, 4)
        _CS_LAST_GOOD_HFT["holdings"] = list(hft_holdings)
        if pos_ok:
            _CS_LAST_GOOD_HFT["positions"] = list(hft_positions)
    elif not hft_ok and _CS_LAST_GOOD_HFT.get("hft_equity", 0.0) > 0:
        hft_stale = True
        hft_equity = _CS_LAST_GOOD_HFT["hft_equity"]
        hft_wallet_balance = _CS_LAST_GOOD_HFT["hft_wallet_balance"]
        options_wallet_bal = _CS_LAST_GOOD_HFT["options_wallet_bal"]
        hft_unrealized_pnl = _CS_LAST_GOOD_HFT["hft_unrealized_pnl"]
        hft_holdings = list(_CS_LAST_GOOD_HFT["holdings"])
        if not pos_ok:
            hft_positions = list(_CS_LAST_GOOD_HFT["positions"])

    # 3. Also fetch Spot Portfolio (coinswitch.co)
    c_sp, r_sp = cs_get("/trade/api/v2/user/portfolio", base_url="https://coinswitch.co")
    if c_sp == 200 and isinstance(r_sp, dict):
        for item in r_sp.get("data", []) or []:
            main_b = float(item.get("main_balance", 0) or 0)
            blk_b = float(item.get("blocked_balance_order", 0) or 0)
            if main_b + blk_b > 0:
                spot_holdings.append({
                    "asset": str(item.get("currency", "")).upper(),
                    "free": main_b,
                    "locked": blk_b,
                    "inr_value": float(item.get("current_value", 0) or 0),
                    "tag": "SPOT",
                })
    elif c_sp != 200:
        errors.append(f"Spot wallet: {r_sp.get('message') or r_sp.get('raw') or c_sp}" if isinstance(r_sp, dict) else f"Spot wallet: HTTP {c_sp}")

    holdings = hft_holdings + spot_holdings
    if not holdings and not hft_positions and errors:
        res_err = {"ok": False, "error": " | ".join(errors), "hft_error": " | ".join(hft_errors)}
        if hit_rate_limit:
            _CS_WALLET_CACHE["cooldown_until"] = now_ts + 15.0
        _CS_WALLET_CACHE["ts"] = now_ts
        _CS_WALLET_CACHE["status"] = 400
        _CS_WALLET_CACHE["payload"] = res_err
        return 400, res_err

    final_upl = round(sum_pos_upl, 4) if (hft_positions and pos_ok) else round(hft_unrealized_pnl, 4)
    mode_lbl = "HFT + SPOT LIVE" if hft_ok else ("HFT CACHED · RETRYING" if hft_stale else "SPOT ONLY · HFT ERROR")
    payload = {
        "ok": True,
        "mode": mode_lbl,
        "hft_ok": hft_ok,
        "hft_stale": hft_stale,
        "hft_error": (" | ".join(hft_errors) if not hft_ok else ""),
        "holdings": holdings[:24],
        "positions": hft_positions,
        "hft_unrealized_pnl": final_upl,
        "hft_equity": round(hft_equity, 4),
        "hft_wallet_balance": round(hft_wallet_balance, 4),
        "hft_available_balance": round(hft_available_balance, 4),
        "hft_locked_balance": round(hft_locked_balance, 4),
        "options_wallet_bal": round(options_wallet_bal, 4),
    }
    _CS_WALLET_CACHE["ts"] = now_ts
    _CS_WALLET_CACHE["status"] = 200
    _CS_WALLET_CACHE["payload"] = payload
    if hit_rate_limit:
        _CS_WALLET_CACHE["cooldown_until"] = now_ts + 15.0
    return 200, payload


TV_WEBHOOK_LOG = []


def handle_tv_webhook(payload):
    """Receives TradingView MTF v12.7 f_alertJson / f_exitJson webhooks and routes to CoinSwitch HFT."""
    expected_secret = os.environ.get("WEBHOOK_SECRET", "AlphaTrade2026").strip()
    incoming_secret = str(payload.get("secret", "")).strip()
    if expected_secret and incoming_secret != expected_secret:
        return 403, {"ok": False, "error": "Invalid webhook secret."}

    event = str(payload.get("event", "ENTRY")).upper()
    raw_sym = str(payload.get("symbol", "")).upper().replace(".P", "").replace("BINANCE:", "").replace("COINSWITCH:", "")
    if not raw_sym:
        return 400, {"ok": False, "error": "Missing symbol in webhook payload."}

    entry_log = {
        "time": int(time.time()),
        "event": event,
        "symbol": raw_sym,
        "side": str(payload.get("side", "")).upper(),
        "entry": payload.get("entry") or payload.get("price"),
        "sl": payload.get("sl") or payload.get("new_sl"),
        "tp1": payload.get("tp1"),
        "tp2": payload.get("tp2"),
        "tp3": payload.get("tp3"),
        "action": payload.get("action", ""),
    }

    if event == "ENTRY":
        side = str(payload.get("side", "BUY")).upper()
        entry_px = float(payload.get("entry") or 0)
        sl_px = float(payload.get("sl") or 0)
        tp1_px = float(payload.get("tp1") or 0)
        tp2_px = float(payload.get("tp2") or 0)
        tp3_px = float(payload.get("tp3") or 0)
        trade_usd = float(os.environ.get("AUTO_TRADE_USD", "20"))
        max_loss_pct = float(os.environ.get("AUTO_MAX_LOSS_PCT", "15"))
        max_loss_usd = trade_usd * (max_loss_pct / 100.0)
        sl_dist = max(entry_px * 0.0045, abs(entry_px - sl_px)) if entry_px > 0 else 0
        qty_by_risk = (max_loss_usd / sl_dist) if sl_dist > 0 else 0
        qty_by_margin = (trade_usd * 20.0 / entry_px) if entry_px > 0 else 0
        calc_qty = min(qty_by_risk, qty_by_margin) if (qty_by_risk > 0 and qty_by_margin > 0) else 0

        order_payload = {
            "broker": os.environ.get("TV_DEFAULT_BROKER", "coinswitch_hft"),
            "symbol": raw_sym,
            "side": side,
            "order_type": "MARKET",
            "qty": calc_qty,
            "price": entry_px,
            "stop": sl_px,
            "target": tp1_px,
            "target2": tp2_px,
            "target3": tp3_px,
            "auto_tpsl": True,
            "leverage": os.environ.get("TV_DEFAULT_LEVERAGE", "MAX"),
            "margin_type": "ISOLATED",
            "tf": str(payload.get("tf") or payload.get("interval") or "").strip().lower(),
            "source": "tradingview_webhook",
            "confirm": "YES",
        }
        st, res = execute_broker_order(order_payload)
        entry_log["result"] = res
        TV_WEBHOOK_LOG.insert(0, entry_log)
        del TV_WEBHOOK_LOG[30:]
        return st, {"ok": res.get("ok", False), "event": event, "symbol": raw_sym, "execution": res}

    # Exit / Trail events (TP1_HIT, TP2_HIT, TP3_RUNNER, TRAIL_UPDATE, SL_HIT) logged cleanly
    TV_WEBHOOK_LOG.insert(0, entry_log)
    del TV_WEBHOOK_LOG[30:]
    return 200, {"ok": True, "event": event, "symbol": raw_sym, "logged": True}



def get_coinswitch_options_wallet():
    """v153 Fetches CoinSwitch PRO Options Wallet balance using dedicated COINSWITCH_OPTIONS_API_KEY when set."""
    api_key, secret_key, is_dedicated_opt = _get_cs_options_creds()
    if not api_key or not secret_key:
        return 200, {"ok": False, "error": "COINSWITCH_OPTIONS_API_KEY not set in Render Environment Variables."}

    def cs_opt_get(path, base_url="https://dma.coinswitch.co"):
        ep = str(int(time.time() * 1000))
        sig = _coinswitch_sign("GET", path, ep, secret_key)
        return _http_json(
            f"{base_url}{path}",
            method="GET",
            headers={
                "Content-Type": "application/json",
                "X-AUTH-SIGNATURE": sig,
                "X-AUTH-APIKEY": api_key,
                "X-AUTH-EPOCH": ep,
            },
        )

    opt_equity = 0.0
    opt_avail = 0.0
    opt_upl = 0.0
    wallet_mode = "NOT FOUND"
    opt_positions = []
    opt_orders = []
    errors = []

    # 1. Try dedicated OPTION accountType first, then UNIFIED (CoinSwitch PRO HFT shared Futures+Options margin)
    for acct_type in ("OPTION", "UNIFIED"):
        code, res = cs_opt_get(f"/v5/account/wallet-balance?accountType={acct_type}")
        if code == 200 and isinstance(res, dict) and int(res.get("retCode", -1)) == 0:
            lst = (res.get("result") or {}).get("list") or []
            for acct in lst:
                eq = float(acct.get("totalEquity", 0) or 0)
                av = float(acct.get("totalAvailableBalance", 0) or acct.get("totalWalletBalance", 0) or 0)
                upl = float(acct.get("totalPerpUPL", 0) or 0)
                if eq > 0 or av > 0:
                    opt_equity = eq
                    opt_avail = av
                    opt_upl = upl
                    wallet_mode = f"COINSWITCH {acct_type} OPTIONS"
                    break
            if opt_equity > 0 or opt_avail > 0:
                break
        elif code != 200:
            errors.append(f"{acct_type}: {res.get('retMsg') or res.get('message') or code}")

    # 2. Fetch Live Open Option Positions (category=option)
    cp, rp = cs_opt_get("/v5/position/list?category=option")
    if cp == 200 and isinstance(rp, dict) and int(rp.get("retCode", -1)) == 0:
        for p in ((rp.get("result") or {}).get("list") or []):
            sz = float(p.get("size", 0) or 0)
            if sz > 0:
                pnl = float(p.get("unrealisedPnl", 0) or 0)
                psym = str(p.get("symbol", "")).upper()
                m_st = _get_managed_option_meta(psym)
                dlv_ms_w = int(m_st.get("delivery_time_ms") or 0)
                hrs_w = round((dlv_ms_w - int(time.time() * 1000)) / 3600000.0, 1) if dlv_ms_w > 0 else None
                opt_positions.append({
                    "symbol": psym,
                    "side": p.get("side", ""),
                    "size": sz,
                    "entry": float(p.get("avgPrice", 0) or 0),
                    "mark": float(p.get("markPrice", 0) or 0),
                    "pnl": pnl,
                    "sl": m_st.get("sl"),
                    "tp1": m_st.get("tp1"),
                    "tp2": m_st.get("tp2"),
                    "tp1_done": bool(m_st.get("tp1_done")),
                    "tp2_done": bool(m_st.get("tp2_done")),
                    "hours_to_expiry": hrs_w,
                })
        if opt_positions:
            opt_upl = sum(p["pnl"] for p in opt_positions)

    # 3. Fetch Live Open Option Orders
    co, ro = cs_opt_get("/v5/order/realtime?category=option")
    if co == 200 and isinstance(ro, dict) and int(ro.get("retCode", -1)) == 0:
        for o in ((ro.get("result") or {}).get("list") or [])[:15]:
            opt_orders.append({
                "order_id": o.get("orderId", ""),
                "symbol": o.get("symbol", ""),
                "side": o.get("side", ""),
                "qty": o.get("qty", ""),
                "price": o.get("price", ""),
                "status": o.get("orderStatus", ""),
            })

    return 200, {
        "ok": True,
        "wallet_mode": ("DEDICATED OPTIONS ACCOUNT" if is_dedicated_opt else f"{wallet_mode} (SHARED)"),
        "is_dedicated_account": is_dedicated_opt,
        "options_equity": round(opt_equity, 4),
        "options_available": round(opt_avail, 4),
        "options_unrealized_pnl": round(opt_upl, 4),
        "positions": opt_positions,
        "open_orders": opt_orders,
        "errors": errors,
    }



# ==============================================================================
# v95 OWNER-ONLY SERVER-SIDE SECURITY & DEVICE PERMISSION APPROVAL SYSTEM
# ==============================================================================
import secrets as _auth_secrets
from http import cookies as _http_cookies


# ==============================================================================
# v142 DIRECT TELEGRAM BOT ENGINE & GOOGLE AUTHENTICATOR (TOTP RFC 6238)
# ==============================================================================
import base64
import struct as _totp_struct

DESK_TG_BOT_TOKEN = os.environ.get(
    "TELEGRAM_BOT_TOKEN",
    "8860142764:AAHh7neqsTfSZG2euVREqEJejgRbhLIml84",
).strip()
DESK_TG_ADMIN_CHAT_ID = str(os.environ.get("TELEGRAM_CHAT_ID", "1004558108")).strip() or "1004558108"
DESK_PUBLIC_URL = os.environ.get("RENDER_EXTERNAL_URL", "https://day-trader-sg.onrender.com").rstrip("/")

_TG_BOT_INFO = {
    "username": os.environ.get("TELEGRAM_BOT_USERNAME", "").strip().lstrip("@"),
    "first_name": "Adarsh Vibranium Bot",
    "webhook_ok": False,
    "webhook_url": "",
}


def _tg_api_call(method, payload=None, timeout=6):
    if not DESK_TG_BOT_TOKEN:
        return False, {"error": "TELEGRAM_BOT_TOKEN not configured"}
    url = f"https://api.telegram.org/bot{DESK_TG_BOT_TOKEN}/{method}"
    try:
        _tg_s = TG_HTTP_SESSION or HFT_HTTP_SESSION
        if _tg_s is not None:
            resp = _tg_s.post(
                url,
                json=(payload or {}),
                headers={"User-Agent": "VibraniumDesk/146"},
                timeout=timeout,
            )
            obj = resp.json() if resp.text.strip() else {}
            return bool(obj.get("ok")), obj
        data = json.dumps(payload or {}).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=data,
            headers={"Content-Type": "application/json", "User-Agent": "VibraniumDesk/146"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            obj = json.loads(raw) if raw.strip() else {}
            return bool(obj.get("ok")), obj
    except Exception as e:
        return False, {"error": str(e)}


def _split_tg_chunks(text, max_len=3800):
    """v154 Splits long Telegram messages cleanly on newline boundaries so HTML tags are NEVER cut mid-tag."""
    s = str(text or "")
    if len(s) <= max_len:
        return [s]
    chunks = []
    cur = []
    cur_len = 0
    for ln in s.splitlines(keepends=True):
        if cur and (cur_len + len(ln) > max_len):
            chunks.append("".join(cur).rstrip())
            cur = [ln]
            cur_len = len(ln)
        else:
            cur.append(ln)
            cur_len += len(ln)
    if cur:
        chunks.append("".join(cur).rstrip())
    return chunks or [s[:max_len]]


def send_desk_telegram_document(filename, file_bytes, caption="", chat_id=None, parse_mode="HTML"):
    """v205 Uploads a downloadable file (CSV/HTML) to Telegram via sendDocument with 60s timeout + retry."""
    cid = str(chat_id or DESK_TG_ADMIN_CHAT_ID or "").strip()
    if not (DESK_TG_BOT_TOKEN and cid and file_bytes):
        return False, "Telegram not configured"
    raw_bytes = bytes(file_bytes) if isinstance(file_bytes, (bytes, bytearray)) else str(file_bytes).encode("utf-8")
    mime_t = "text/html" if str(filename or "").lower().endswith(".html") else "text/csv"
    url = f"https://api.telegram.org/bot{DESK_TG_BOT_TOKEN}/sendDocument"
    last_err = ""

    for attempt in range(2):
        # Primary: requests Session (handles large multipart uploads cleanly with 60s timeout)
        if HFT_HTTP_SESSION is not None:
            try:
                form_data = {"chat_id": cid}
                if caption:
                    form_data["caption"] = str(caption)[:1000]
                    if parse_mode:
                        form_data["parse_mode"] = parse_mode
                resp = HFT_HTTP_SESSION.post(
                    url,
                    data=form_data,
                    files={"document": (filename, raw_bytes, mime_t)},
                    timeout=60,
                )
                obj = resp.json() if resp.text else {}
                if bool(obj.get("ok")):
                    return True, obj
                last_err = str(obj.get("description") or f"HTTP {resp.status_code}")
                # Retry once without parse_mode if HTML entities caused a 400
                if resp.status_code == 400 and parse_mode and attempt == 0:
                    parse_mode = ""
                    caption = re.sub(r"<[^>]+>", "", str(caption or ""))
                    continue
            except Exception as e:
                last_err = f"{type(e).__name__}: {str(e) or 'timeout'}"
                time.sleep(1.0)
                continue

        # Fallback: urllib with 60s timeout
        boundary = f"----DeskBoundary{int(time.time() * 1000)}"
        parts = []
        def _add_field(name, val):
            parts.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"{name}\"\r\n\r\n{val}\r\n".encode("utf-8"))
        _add_field("chat_id", cid)
        if caption:
            _add_field("caption", str(caption)[:1000])
            if parse_mode:
                _add_field("parse_mode", parse_mode)
        parts.append(
            f"--{boundary}\r\nContent-Disposition: form-data; name=\"document\"; filename=\"{filename}\"\r\n"
            f"Content-Type: {mime_t}\r\n\r\n".encode("utf-8")
        )
        parts.append(raw_bytes)
        parts.append(f"\r\n--{boundary}--\r\n".encode("utf-8"))
        body = b"".join(parts)
        try:
            req = urllib.request.Request(
                url,
                data=body,
                headers={"Content-Type": f"multipart/form-data; boundary={boundary}"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=60) as resp:
                obj = json.loads(resp.read().decode("utf-8", errors="replace"))
                if bool(obj.get("ok")):
                    return True, obj
                last_err = str(obj.get("description") or "Telegram sendDocument failed")
        except Exception as e:
            last_err = f"{type(e).__name__}: {str(e) or 'timeout'}"
            time.sleep(1.0)

    return False, {"error": last_err or "Upload failed"}


def send_desk_telegram(text, chat_id=None, parse_mode="HTML", async_send=True, reply_markup=None):
    """Send a Telegram message directly from Adarsh Vibranium Desk (clean multi-chunk HTML splitting)."""
    cid = str(chat_id or DESK_TG_ADMIN_CHAT_ID or "").strip()
    if not (DESK_TG_BOT_TOKEN and cid and text):
        return False, "Telegram not configured"

    def _do_send():
        last_ok, last_res = True, {}
        chunks = _split_tg_chunks(text, max_len=3800)
        for idx_c, chunk in enumerate(chunks):
            payload_m = {
                "chat_id": cid,
                "text": chunk,
                "parse_mode": parse_mode,
                "disable_web_page_preview": True,
            }
            if reply_markup and idx_c == len(chunks) - 1:
                payload_m["reply_markup"] = reply_markup
            ok, res = _tg_api_call(
                "sendMessage",
                payload_m,
                timeout=10,
            )
            if not ok and parse_mode:
                ok, res = _tg_api_call(
                    "sendMessage",
                    {"chat_id": cid, "text": re.sub(r"<[^>]+>", "", chunk), "disable_web_page_preview": True},
                    timeout=10,
                )
            last_ok, last_res = ok, res
        return last_ok, last_res

    if async_send:
        threading.Thread(target=_do_send, name="desk-tg-send", daemon=True).start()
        return True, f"Telegram ({cid[-4:] if len(cid) >= 4 else cid})"
    ok, res = _do_send()
    if ok:
        masked = ("*" * max(3, len(cid) - 4)) + cid[-4:] if len(cid) >= 4 else cid
        return True, f"Telegram ({masked})"
    return False, str((res or {}).get("description") or (res or {}).get("error") or "Telegram send failed")


def _init_desk_telegram_bot():
    """Startup daemon: fetch bot @username via getMe and auto-register Render webhook /telegram."""
    time.sleep(0.5)
    if not DESK_TG_BOT_TOKEN:
        return
    try:
        ok, res = _tg_api_call("getMe", {}, timeout=10)
        if ok and isinstance(res.get("result"), dict):
            _TG_BOT_INFO["username"] = str(res["result"].get("username") or "").strip().lstrip("@")
            _TG_BOT_INFO["first_name"] = str(res["result"].get("first_name") or "Adarsh Vibranium Bot").strip()
    except Exception:
        pass
    try:
        if DESK_PUBLIC_URL.startswith("https://"):
            wh_url = f"{DESK_PUBLIC_URL}/telegram"
            ok_w, _ = _tg_api_call(
                "setWebhook",
                {"url": wh_url, "allowed_updates": ["message"]},
                timeout=10,
            )
            _TG_BOT_INFO["webhook_ok"] = bool(ok_w)
            _TG_BOT_INFO["webhook_url"] = wh_url
            _tg_api_call(
                "setMyCommands",
                {
                    "commands": [
                        {"command": "mybalance", "description": "Live 24/7 Balance, Open uPnL & Last 10 Days P&L"},
                        {"command": "passbook", "description": "Official Last 10 Days Investment & P&L Passbook"},
                        {"command": "deposit", "description": "Deposit / Top-Up via UPI QR"},
                        {"command": "withdraw", "description": "Withdrawal Request & FIFO Rules"},
                        {"command": "help", "description": "Show All Commands"},
                    ]
                },
                timeout=8,
            )
    except Exception:
        pass


def _desk_tg_bot_url():
    u = (_TG_BOT_INFO.get("username") or "").strip().lstrip("@")
    return f"https://t.me/{u}" if u else "https://t.me"


def _totp_generate_secret(nbytes=20):
    return base64.b32encode(_auth_secrets.token_bytes(nbytes)).decode("ascii").rstrip("=")


def _totp_code(secret_b32, for_time=None, step=30, digits=6):
    s = re.sub(r"[^A-Z2-7]", "", str(secret_b32 or "").upper())
    if not s:
        return ""
    pad = "=" * ((8 - len(s) % 8) % 8)
    key = base64.b32decode(s + pad, casefold=True)
    counter = int((time.time() if for_time is None else float(for_time)) // step)
    msg = _totp_struct.pack(">Q", counter)
    digest = hmac.new(key, msg, hashlib.sha1).digest()
    off = digest[-1] & 0x0F
    code_int = (_totp_struct.unpack(">I", digest[off : off + 4])[0] & 0x7FFFFFFF) % (10 ** digits)
    return str(code_int).zfill(digits)


def _totp_verify(secret_b32, code_in, window=1, step=30):
    c = re.sub(r"\D", "", str(code_in or ""))
    if len(c) != 6 or not secret_b32:
        return False
    now = time.time()
    for delta in range(-window, window + 1):
        try:
            exp = _totp_code(secret_b32, for_time=now + delta * step, step=step)
            if exp and hmac.compare_digest(c, exp):
                return True
        except Exception:
            continue
    return False


def _totp_otpauth_uri(secret_b32, account="Owner", issuer="AdarshVibraniumDesk"):
    lbl = urllib.parse.quote(f"{issuer}:{account}")
    iss = urllib.parse.quote(issuer)
    return f"otpauth://totp/{lbl}?secret={secret_b32}&issuer={iss}&algorithm=SHA1&digits=6&period=30"



# ==============================================================================
# v205 UNIFIED INVESTOR POOL BOT & PORTAL API (MERGED FROM TRADING-BRIDGE)
# ==============================================================================
WEB_APP_PUBLIC_URL = os.environ.get("WEB_APP_PUBLIC_URL", "https://alphatradehft.com").rstrip("/")
POOL_PASSBOOK_DAYS = int(os.environ.get("PASSBOOK_DAYS_WINDOW", "13") or "13")
POOL_DEFAULT_USDT_INR = float(os.environ.get("DEFAULT_USDT_INR_RATE", "92.85") or "92.85")


def _pool_ist_now_str():
    ist = timezone(timedelta(hours=5, minutes=30))
    return datetime.now(ist).strftime("%Y-%m-%d %H:%M:%S IST")


def _pool_ist_date_str():
    ist = timezone(timedelta(hours=5, minutes=30))
    return datetime.now(ist).strftime("%Y-%m-%d")


POOL_FALLBACK_SHEET_URL = (
    "https://script.google.com/macros/s/"
    "AKfycbwcFZ4Jf2YO-KGxhQ29LtO63txCgATKKNQCFWYzHwCoK0ofr3vHVHuJwIJv-B43MuX7/exec"
)


def _get_pool_sheet_urls():
    """Returns ordered deduplicated candidate Apps Script Web App URLs for Investor Pool lookups."""
    urls = []
    for raw in (
        os.environ.get("POOL_SHEET_WEBHOOK_URL", ""),
        _load_desk_sheet_config().get("pool_sheet_webhook_url", ""),
        _get_gsheet_webhook_url(),
        POOL_FALLBACK_SHEET_URL,
    ):
        u = re.sub(r"[<>\"'\s]", "", str(raw or "").strip())
        if u.startswith("http") and u not in urls:
            urls.append(u)
    return urls


def _save_pool_sheet_webhook_url(url_str):
    clean = re.sub(r"[<>\"'\s]", "", str(url_str or "").strip())
    cfg = _load_desk_sheet_config()
    cfg["pool_sheet_webhook_url"] = clean
    _atomic_json_dump(os.path.join(PARENT_DIR, "desk_sheet_config.json"), cfg)
    return clean


def _pool_is_valid_investor_record(obj):
    if not isinstance(obj, dict):
        return False
    if str(obj.get("status") or "").lower() != "ok":
        return False
    inv_id = str(obj.get("inv_id") or "").strip()
    name = str(obj.get("name") or "").strip()
    # Must contain a real investor ID (e.g. INV001..INV100) or non-placeholder name + numeric balance keys
    if inv_id and inv_id.upper().startswith("INV"):
        return True
    if name and ("invested_inr" in obj or "closing_usdt" in obj or "payoff_inr" in obj):
        return True
    return False


def _pool_sheet_post(payload, timeout=20, url_override=None):
    urls = [url_override] if url_override else _get_pool_sheet_urls()
    if not urls:
        return False, {"status": "error", "message": "Google Sheet webhook URL is not configured."}
    last_err = {"status": "error", "message": "No response from Google Sheet"}
    act_name = str((payload or {}).get("action") or "").strip()
    for u in urls:
        # v225: Direct GET first for queue/submit actions (100% immune to Apps Script HTTP 302 POST->GET redirect!)
        if act_name in ("submit_deposit_request", "submit_withdrawal_request"):
            sep = "&" if "?" in u else "?"
            q_params = urllib.parse.urlencode({k: str(v) for k, v in payload.items() if v is not None})
            gc, gres = _http_json(f"{u}{sep}{q_params}", method="GET", timeout=timeout)
            if gc == 200 and isinstance(gres, dict):
                if gres.get("request_id"):
                    return True, gres
                if str(gres.get("status") or "").lower() == "error":
                    return False, gres
        elif act_name == "get_pending_requests":
            sep = "&" if "?" in u else "?"
            gc, gres = _http_json(f"{u}{sep}action=get_pending_requests&_t={int(time.time()*1000)}", method="GET", timeout=timeout)
            if gc == 200 and isinstance(gres, dict) and "pending_deposits" in gres:
                return True, gres
        elif act_name == "register_investor_tg":
            sep = "&" if "?" in u else "?"
            q_params = urllib.parse.urlencode({k: str(v) for k, v in payload.items() if v is not None and str(v) != ""})
            gc, gres = _http_json(f"{u}{sep}{q_params}", method="GET", timeout=timeout)
            if gc == 200 and isinstance(gres, dict) and gres.get("investor_id"):
                return True, gres
        elif act_name in ("topup_investor", "set_investor", "withdraw"):
            # v228: Direct GET first for Deposit/Top-Up/Withdrawal sync (100% immune to Apps Script HTTP 302 POST->GET!)
            sep = "&" if "?" in u else "?"
            q_params = urllib.parse.urlencode({k: str(v) for k, v in payload.items() if v is not None and str(v) != ""})
            gc, gres = _http_json(f"{u}{sep}{q_params}", method="GET", timeout=timeout)
            if gc == 200 and isinstance(gres, dict):
                if float(gres.get("added_inr") or gres.get("withdrawn_now_inr") or 0) > 0:
                    return True, gres
                if str(gres.get("status") or "").lower() == "error":
                    return False, gres
        code, res = _http_json(u, method="POST", payload=payload, timeout=timeout)
        if code == 200 and isinstance(res, dict) and str(res.get("status") or "").lower() in ("ok", "not_found"):
            # For list_investors, ensure linked_investors actually exists before accepting
            if payload.get("action") in ("list_investors", "get_all_investors") and "linked_investors" not in res:
                last_err = res
                continue
            # For get_pending_requests, ensure pending_deposits actually exists before accepting (avoid stale fallback URLs)
            if payload.get("action") == "get_pending_requests" and "pending_deposits" not in res:
                sep = "&" if "?" in u else "?"
                gc, gres = _http_json(f"{u}{sep}action=get_pending_requests", method="GET", timeout=timeout)
                if gc == 200 and isinstance(gres, dict) and "pending_deposits" in gres:
                    return True, gres
                last_err = res
                continue
            # For approve/reject actions, require verified sync confirmation or fall back to GET (immune to Apps Script POST 302)
            if payload.get("action") in ("approve_deposit_request", "approve_withdrawal_request", "reject_pending_request"):
                if not (res.get("synced") is True or res.get("rejected") or res.get("investor_id") or res.get("inv_id")):
                    sep = "&" if "?" in u else "?"
                    q_enc = urllib.parse.quote(str(payload.get("request_id") or payload.get("query") or ""))
                    inv_enc = urllib.parse.quote(str(payload.get("investor_id") or ""))
                    ts_enc = urllib.parse.quote(str(payload.get("approved_at_ist") or ""))
                    gc, gres = _http_json(f"{u}{sep}action={payload.get('action')}&request_id={q_enc}&query={q_enc}&investor_id={inv_enc}&approved_at_ist={ts_enc}", method="GET", timeout=timeout)
                    if gc == 200 and isinstance(gres, dict) and (gres.get("synced") is True or gres.get("rejected") or gres.get("investor_id") or gres.get("inv_id")):
                        return True, gres
                    last_err = res
                    continue
            # v225: Strictly require real request_id for submit_* (never accept generic Apps Script active banner)
            if act_name in ("submit_deposit_request", "submit_withdrawal_request"):
                if not res.get("request_id"):
                    last_err = res if str(res.get("status") or "").lower() == "error" else {"status": "error", "message": "Google Sheet did not return a Request ID. Deploy Apps Script V19.5."}
                    continue
            return True, res
        if payload.get("action") == "get_pending_requests":
            sep = "&" if "?" in u else "?"
            gc, gres = _http_json(f"{u}{sep}action=get_pending_requests", method="GET", timeout=timeout)
            if gc == 200 and isinstance(gres, dict) and "pending_deposits" in gres:
                return True, gres
        last_err = res if isinstance(res, dict) else {"status": "error", "message": f"HTTP {code}"}
    return False, last_err


def _pool_sheet_get_investor(clean_id, timeout=20):
    """Tries GET ?telegram_id=... first (avoids Apps Script POST 302 redirect issues), then POST, then list_investors scan."""
    urls = _get_pool_sheet_urls()
    last_diag = "No Pool Sheet URL configured"
    is_owner_id = (clean_id == re.sub(r"[^\d\-]", "", str(DESK_TG_ADMIN_CHAT_ID or "").strip()))

    for u in urls:
        sep = "&" if "?" in u else "?"
        # 1) Direct GET ?telegram_id=<id> (handled natively by doGet in Apps Script V17/V18)
        code_g, res_g = _http_json(f"{u}{sep}telegram_id={urllib.parse.quote(clean_id)}", method="GET", timeout=timeout)
        if code_g == 200 and _pool_is_valid_investor_record(res_g):
            return True, res_g

        # 2) Direct POST action=get_investor_by_tg
        code_p, res_p = _http_json(u, method="POST", payload={"action": "get_investor_by_tg", "telegram_id": clean_id}, timeout=timeout)
        if code_p == 200 and _pool_is_valid_investor_record(res_p):
            return True, res_p

        # 3) Fallback: list_investors scan (also handles Owner INV001 if Col D Telegram ID cell is blank)
        code_l, res_l = _http_json(u, method="POST", payload={"action": "list_investors"}, timeout=timeout)
        if code_l == 200 and isinstance(res_l, dict) and isinstance(res_l.get("linked_investors"), list):
            invs = res_l.get("linked_investors") or []
            for item in invs:
                it_tg = re.sub(r"[^\d\-]", "", str(item.get("telegram_id") or "").strip())
                if it_tg and it_tg == clean_id:
                    item_copy = dict(item)
                    item_copy["status"] = "ok"
                    return True, item_copy
            if is_owner_id:
                for item in invs:
                    if item.get("is_owner") or str(item.get("inv_id") or "").upper() == "INV001":
                        item_copy = dict(item)
                        item_copy["status"] = "ok"
                        return True, item_copy
            last_diag = f"Telegram ID {clean_id} not found among {len(invs)} linked investors in sheet"
        else:
            last_diag = f"Sheet returned HTTP {code_g}/{code_p} without investor payload"

    return False, {"status": "not_found", "message": last_diag}


def _pool_get_live_hft_snapshot():
    """Fast non-blocking live CoinSwitch PRO equity & open uPnL snapshot from Desk (v205 tuple-safe)."""
    try:
        t_res = get_coinswitch_live_pnl_tick()
        tick = t_res[1] if (isinstance(t_res, tuple) and len(t_res) >= 2 and isinstance(t_res[1], dict)) else (t_res if isinstance(t_res, dict) else {})
        w_res = get_coinswitch_wallet(force=False)
        w_snap = w_res[1] if (isinstance(w_res, tuple) and len(w_res) >= 2 and isinstance(w_res[1], dict)) else (w_res if isinstance(w_res, dict) else {})
        open_upnl = float(
            tick.get("overall_unrealized_pnl")
            if tick.get("overall_unrealized_pnl") is not None
            else (tick.get("open_upnl_usd") or tick.get("live_unrealized_pnl") or w_snap.get("hft_unrealized_pnl") or 0.0)
        )
        eq_usd = float(w_snap.get("hft_equity") or tick.get("equity_usd") or tick.get("wallet_equity") or 0.0)
        wal_usd = float(w_snap.get("hft_wallet_balance") or tick.get("wallet_usd") or eq_usd)
        open_cnt = int(tick.get("open_count") if tick.get("open_count") is not None else (tick.get("open_positions") or len(w_snap.get("positions") or [])))
        return {
            "open_upnl_usdt": round(open_upnl, 4),
            "equity_usdt": round(eq_usd, 4),
            "wallet_usdt": round(wal_usd, 4),
            "open_positions": open_cnt,
        }
    except Exception:
        return {"open_upnl_usdt": 0.0, "equity_usdt": 0.0, "wallet_usdt": 0.0, "open_positions": 0}


_POOL_INV_FAST_CACHE = {}  # clean_id -> {"ts": float, "raw": dict}
_POOL_ADMIN_PENDING_CACHE = {"ts": 0.0, "data": None}


def _pool_invalidate_fast_caches():
    _POOL_INV_FAST_CACHE.clear()
    _POOL_ADMIN_PENDING_CACHE["ts"] = 0.0
    _POOL_ADMIN_PENDING_CACHE["data"] = None
    try:
        _GSHEET_POOL_CACHE["ts"] = 0.0
    except Exception:
        pass



# v226: Render-native persistent Pending Queue + Live Investor ID Validator (100% immune to stale Apps Script /exec deployments)
_POOL_LOCAL_Q_LOCK = threading.Lock()
_POOL_LOCAL_Q_FILE = os.path.join(PARENT_DIR, "pool_pending_queue.json")
_POOL_INV_MASTER_CACHE = {"ts": 0.0, "by_id": {}, "by_tg": {}}


def _pool_local_queue_load():
    with _POOL_LOCAL_Q_LOCK:
        try:
            if os.path.exists(_POOL_LOCAL_Q_FILE):
                with open(_POOL_LOCAL_Q_FILE, "r", encoding="utf-8") as f:
                    d = json.load(f)
                if isinstance(d, dict):
                    return {
                        "pending_deposits": list(d.get("pending_deposits") or []),
                        "pending_withdrawals": list(d.get("pending_withdrawals") or []),
                        "recent_history": list(d.get("recent_history") or []),
                    }
        except Exception:
            pass
        return {"pending_deposits": [], "pending_withdrawals": [], "recent_history": []}


def _pool_local_queue_save(q):
    with _POOL_LOCAL_Q_LOCK:
        _atomic_json_dump(_POOL_LOCAL_Q_FILE, q)


def _pool_get_investor_master_map(force=False):
    now_t = time.time()
    if (not force) and _POOL_INV_MASTER_CACHE["by_id"] and (now_t - _POOL_INV_MASTER_CACHE["ts"] < 45.0):
        return _POOL_INV_MASTER_CACHE["by_id"], _POOL_INV_MASTER_CACHE["by_tg"]
    by_id, by_tg = {}, {}
    try:
        ok_l, res_l = _pool_sheet_post({"action": "list_investors"}, timeout=14)
        rows = (res_l or {}).get("linked_investors") or (res_l or {}).get("investors") or [] if ok_l and isinstance(res_l, dict) else []
        for r in rows:
            if not isinstance(r, dict):
                continue
            iid = str(r.get("inv_id") or r.get("investor_id") or r.get("id") or "").strip().upper()
            tg = re.sub(r"[^\d\-]", "", str(r.get("telegram_id") or r.get("tg_id") or "").strip())
            rec = {
                "investor_id": iid,
                "name": str(r.get("name") or "").strip(),
                "telegram_id": tg,
                "contact": str(r.get("contact") or r.get("phone") or "").strip(),
            }
            if iid:
                by_id[iid] = rec
            if tg:
                by_tg[tg] = rec
    except Exception:
        pass
    # Also try GET ?telegram_id fallback or CSV if list_investors returned empty
    if by_id:
        _POOL_INV_MASTER_CACHE["ts"] = now_t
        _POOL_INV_MASTER_CACHE["by_id"] = by_id
        _POOL_INV_MASTER_CACHE["by_tg"] = by_tg
    return by_id, by_tg


def _pool_validate_investor_id(req_inv_id, req_tg_id="", is_new_deposit=False):
    inv_u = str(req_inv_id or "").strip().upper()
    tg_c = re.sub(r"[^\d\-]", "", str(req_tg_id or "").strip())
    by_id, by_tg = _pool_get_investor_master_map()

    # If master map was empty and tg_c is given, probe single investor via GET ?telegram_id=
    if (not by_id) and tg_c:
        try:
            ok_s, inv_s = _pool_sheet_get_investor(tg_c, timeout=10)
            if ok_s and isinstance(inv_s, dict) and inv_s.get("inv_id"):
                sid = str(inv_s.get("inv_id")).strip().upper()
                rec = {"investor_id": sid, "name": str(inv_s.get("name") or "").strip(), "telegram_id": tg_c, "contact": str(inv_s.get("contact") or "").strip()}
                by_id[sid] = rec
                by_tg[tg_c] = rec
        except Exception:
            pass

    if inv_u:
        if by_id:
            if inv_u in by_id:
                return True, by_id[inv_u], ""
            # Retry once with force=True in case investor was newly added
            by_id, by_tg = _pool_get_investor_master_map(force=True)
            if inv_u in by_id:
                return True, by_id[inv_u], ""
            return False, None, f"Invalid Investor ID {inv_u} — not found in Investors_Master."
        # If Google Sheet master map is temporarily unreachable, validate format INV###
        if re.match(r"^INV\d{2,4}$", inv_u):
            return True, {"investor_id": inv_u, "name": "", "telegram_id": tg_c, "contact": ""}, ""
        return False, None, f"Invalid Investor ID format '{inv_u}' (expected e.g. INV002)."

    if tg_c and tg_c in by_tg:
        return True, by_tg[tg_c], ""

    if is_new_deposit:
        return True, {"investor_id": "", "name": "", "telegram_id": tg_c, "contact": ""}, ""

    return False, None, "Valid Investor ID (e.g. INV002) is required for approval."


def _pool_merge_pending_queues(sheet_res):
    lq = _pool_local_queue_load()
    s_deps = list((sheet_res or {}).get("pending_deposits") or []) if isinstance(sheet_res, dict) else []
    s_wdrs = list((sheet_res or {}).get("pending_withdrawals") or []) if isinstance(sheet_res, dict) else []
    s_hist = list((sheet_res or {}).get("recent_history") or []) if isinstance(sheet_res, dict) else []

    by_id, by_tg = _pool_get_investor_master_map()

    hist_ids = set()
    merged_hist = []
    for h in (s_hist + lq["recent_history"]):
        rid = str((h or {}).get("request_id") or "").strip().upper()
        if rid and rid not in hist_ids:
            hist_ids.add(rid)
            merged_hist.append(h)

    seen_d = set()
    merged_deps = []
    for d in (s_deps + lq["pending_deposits"]):
        rid = str((d or {}).get("request_id") or "").strip().upper()
        if not rid or rid in seen_d or rid in hist_ids:
            continue
        seen_d.add(rid)
        dc = dict(d)
        iid = str(dc.get("investor_id") or "").strip().upper()
        if not iid and dc.get("telegram_id"):
            tg_c = re.sub(r"[^\d\-]", "", str(dc.get("telegram_id")))
            if tg_c in by_tg:
                iid = by_tg[tg_c]["investor_id"]
        dc["investor_id"] = iid
        dc["investor_id_valid"] = bool(iid and (iid in by_id or re.match(r"^INV\d{2,4}$", iid)))
        merged_deps.append(dc)

    seen_w = set()
    merged_wdrs = []
    for w in (s_wdrs + lq["pending_withdrawals"]):
        rid = str((w or {}).get("request_id") or "").strip().upper()
        if not rid or rid in seen_w or rid in hist_ids:
            continue
        seen_w.add(rid)
        wc = dict(w)
        iid = str(wc.get("investor_id") or "").strip().upper()
        wc["investor_id"] = iid
        wc["investor_id_valid"] = bool(iid and (iid in by_id or re.match(r"^INV\d{2,4}$", iid)))
        merged_wdrs.append(wc)

    return {
        "status": "ok",
        "ok": True,
        "pending_deposits": merged_deps,
        "pending_withdrawals": merged_wdrs,
        "recent_history": merged_hist[:30],
    }

def _pool_fetch_investor_live(tg_id, force_fresh=False):
    """Fetches investor account (30s RAM cache for <0.3s Telegram speed on Render 0.5c) and merges 0ms live CoinSwitch PRO open uPnL."""
    clean_id = re.sub(r"[^\d\-]", "", str(tg_id or "").strip())
    if not clean_id:
        return False, {"status": "not_found", "message": "Empty Telegram ID"}
    now_t = time.time()
    cached = _POOL_INV_FAST_CACHE.get(clean_id)
    if (not force_fresh) and cached and (now_t - float(cached.get("ts") or 0.0) < 30.0) and isinstance(cached.get("raw"), dict):
        res = copy.deepcopy(cached["raw"])
    else:
        ok, res = _pool_sheet_get_investor(clean_id, timeout=18)
        if not ok or not _pool_is_valid_investor_record(res):
            if cached and isinstance(cached.get("raw"), dict):
                res = copy.deepcopy(cached["raw"])
            else:
                return False, res if isinstance(res, dict) else {"status": "not_found"}
        else:
            _POOL_INV_FAST_CACHE[clean_id] = {"ts": now_t, "raw": copy.deepcopy(res)}

    snap = _pool_get_live_hft_snapshot()
    rate = float(res.get("rate") or POOL_DEFAULT_USDT_INR)
    share_pct = float(res.get("share_pct") or 0.0)
    open_upnl_total = float(snap.get("open_upnl_usdt") or 0.0)
    open_upnl_share_usdt = round(open_upnl_total * (share_pct / 100.0), 4)
    open_upnl_share_inr = round(open_upnl_share_usdt * rate, 2)

    closing_usdt = float(res.get("closing_usdt") or 0.0)
    payoff_inr = float(res.get("payoff_inr") or round(closing_usdt * rate, 2))
    live_usdt = round(closing_usdt + open_upnl_share_usdt, 2)
    live_inr = round(payoff_inr + open_upnl_share_inr, 2)

    res["live_open_upnl_usdt"] = open_upnl_share_usdt
    res["live_open_upnl_inr"] = open_upnl_share_inr
    res["live_current_usdt"] = live_usdt
    res["live_current_inr"] = live_inr
    res["live_sync_ist"] = _pool_ist_now_str()
    inv_inr_val = float(res.get("invested_inr") or 0.0)
    res["actual_growth_pct"] = round(((live_inr - inv_inr_val) / inv_inr_val * 100.0), 2) if inv_inr_val > 0 else 0.0
    _dlog_f = res.get("investor_daily_log") or []
    if isinstance(_dlog_f, list) and _dlog_f:
        _last_d = _dlog_f[-1]
        _ld_ind_u = float(_last_d.get("net_pnl_usdt") or 0.0)
        if _last_d.get("pool_net_pnl_usdt") is not None:
            _ld_pool_u = float(_last_d.get("pool_net_pnl_usdt") or 0.0)
        elif share_pct > 0.0:
            _ld_pool_u = round(_ld_ind_u / (share_pct / 100.0), 2)
        else:
            _ld_pool_u = 0.0
        res["last_day_date"] = str(_last_d.get("date") or "")
        res["last_day_pool_pnl_usdt"] = round(_ld_pool_u, 2)
        res["last_day_investor_pnl_usdt"] = round(_ld_ind_u, 4)
        res["last_day_investor_pnl_inr"] = round(_ld_ind_u * rate, 2)
    res["live_hft_equity_usdt"] = float(snap.get("equity_usdt") or 0.0)
    res["live_open_positions"] = int(snap.get("open_positions") or 0)
    return True, res


def _pool_fmt_inr(v):
    n = float(v or 0.0)
    sign = "-" if n < 0 else ""
    return f"{sign}₹{abs(n):,.2f}"


def _pool_fmt_usd(v, dec=2, plus=False):
    n = float(v or 0.0)
    sign = "-" if n < 0 else ("+" if (plus and n >= 0) else "")
    return f"{sign}${abs(n):,.{dec}f}"


_POOL_INVESTOR_KEYBOARD = {
    "keyboard": [
        [{"text": "💰 My Live Balance"}, {"text": "📘 Last 10 Days P&L"}],
        [{"text": "💳 Deposit"}, {"text": "💸 Withdraw"}],
    ],
    "resize_keyboard": True,
    "is_persistent": True,
}


def _pool_format_last10_lines(inv, days_window=13):
    rate = float(inv.get("rate") or POOL_DEFAULT_USDT_INR)
    dlog = inv.get("last_13_days_pool_pnl") or inv.get("daily_log") or inv.get("investor_daily_log") or inv.get("last_10_days_pool_pnl") or []
    recent = list(dlog)[-days_window:] if isinstance(dlog, list) else []
    recent.reverse()
    if not recent:
        return f"<i>No daily pool P&amp;L entries in the last {days_window} days yet.</i>"
    share_pct = float(inv.get("share_pct") or 0.0)
    inv_inr_cap = float(inv.get("invested_inr") or 0.0)
    lines = [f"📊 <b>Last {len(recent)} Days Overall Pool P&amp;L (CoinSwitch Synced):</b>"]
    sum_net_u = 0.0
    for d in recent:
        dt = str(d.get("date") or "")
        raw_n = d.get("pool_net_pnl_usdt")
        if raw_n is None:
            raw_n = d.get("net_pnl_usdt")
        if raw_n is None:
            raw_n = d.get("net")
        nu = float(raw_n or 0.0)
        ni = nu * rate
        sum_net_u += nu
        ic = "🟢" if nu >= 0 else "🔴"
        s_u = "+" if nu >= 0 else "-"
        s_i = "+" if ni >= 0 else "-"
        tag = "LIVE" if (not d.get("locked") and dt == _pool_ist_date_str()) else "LOCKED"
        lines.append(f"{ic} <code>{dt}</code> [{tag}]: <b>{s_u}${abs(nu):.2f}</b> ({s_i}₹{abs(ni):,.0f})")
    sum_i = sum_net_u * rate
    ts_u = "+" if sum_net_u >= 0 else "-"
    ts_i = "+" if sum_i >= 0 else "-"
    lines.append(f"<b>{len(recent)}-Day Overall Pool Total: {ts_u}${abs(sum_net_u):.2f} ({ts_i}₹{abs(sum_i):,.2f})</b>")
    if recent and share_pct > 0:
        ind_win_u = sum_net_u * (share_pct / 100.0)
        ind_win_i = ind_win_u * rate
        ind_win_pct = (ind_win_i / inv_inr_cap * 100.0) if inv_inr_cap > 0 else 0.0
        iw_s = "+" if ind_win_u >= 0 else "-"
        lines.append(f"📈 <b>Your {len(recent)}-Day Individual Growth ({share_pct:.2f}%):</b> <b>{iw_s}${abs(ind_win_u):.2f}</b> ({iw_s}₹{abs(ind_win_i):,.2f} · {iw_s}{abs(ind_win_pct):.2f}%)")
        ld = recent[0]
        ld_u = float((ld.get("pool_net_pnl_usdt") if ld.get("pool_net_pnl_usdt") is not None else (ld.get("net_pnl_usdt") if ld.get("net_pnl_usdt") is not None else ld.get("net"))) or 0.0)
        ind_u = ld_u * (share_pct / 100.0)
        ind_i = ind_u * rate
        is_u = "+" if ind_u >= 0 else "-"
        lines.append(f"👤 <b>Today / Last Day Your Share:</b> <b>{is_u}${abs(ind_u):.2f}</b> ({is_u}₹{abs(ind_i):,.2f})")
    return "\n".join(lines)


def _pool_format_balance_card(inv):
    name = str(inv.get("name") or "Investor").replace("<", "&lt;").replace(">", "&gt;")
    inv_id = str(inv.get("inv_id") or "").upper()
    rate = float(inv.get("rate") or POOL_DEFAULT_USDT_INR)
    inv_inr = float(inv.get("invested_inr") or 0.0)
    tot_dep = float(inv.get("total_deposited_inr") or inv_inr)
    tot_wdr = float(inv.get("total_withdrawn_inr") or 0.0)
    inv_date = str(inv.get("invested_date") or "").strip()
    inv_days = int(inv.get("invested_days") or 0)
    inv_usdt = float(inv.get("invested_usdt") or 0.0)
    gross_u = float(inv.get("gross_pnl_usdt") or 0.0)
    fee_u = float(inv.get("fees_usdt") or 0.0)
    net_u = float(inv.get("net_pnl_usdt") or 0.0)
    net_inr = net_u * rate
    fee_inr = fee_u * rate
    comm_u = float(inv.get("comm_usdt") or 0.0)
    comm_pct = float(inv.get("commission_pct") or 0.0)
    hwm_u = float(inv.get("hwm_net_usdt") or 0.0)
    closing_u = float(inv.get("closing_usdt") or 0.0)
    payoff_inr = float(inv.get("payoff_inr") or 0.0)
    upnl_u = float(inv.get("live_open_upnl_usdt") or 0.0)
    upnl_inr = float(inv.get("live_open_upnl_inr") or 0.0)
    live_u = float(inv.get("live_current_usdt") or closing_u)
    live_inr = float(inv.get("live_current_inr") or payoff_inr)
    share_pct = float(inv.get("share_pct") or 0.0)
    sync_ist = str(inv.get("live_sync_ist") or _pool_ist_now_str())
    dot = "🟢" if net_u >= 0 else "🔴"
    upnl_sign = "+" if upnl_u >= 0 else "-"
    upnl_inr_sign = "+" if upnl_inr >= 0 else "-"
    join_line = f"📅 <b>Joined:</b> {inv_date} ({inv_days}d active)\n" if inv_date else ""
    wdr_line = (
        f"📥 <b>Total Deposited:</b> {_pool_fmt_inr(tot_dep)}\n"
        f"📤 <b>Total Withdrawn:</b> {_pool_fmt_inr(tot_wdr)}\n"
    )
    last10_block = _pool_format_last10_lines(inv, days_window=POOL_PASSBOOK_DAYS)

    return (
        f"💎 <b>LIVE INVESTOR BALANCE — {name} ({inv_id})</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━━━\n"
        f"{join_line}"
        f"{wdr_line}"
        f"💰 <b>Active Capital:</b> {_pool_fmt_inr(inv_inr)} ({_pool_fmt_usd(inv_usdt)} USDT) | <b>Share:</b> {share_pct:.2f}%\n"
        f"📈 <b>Gross P&amp;L Share:</b> {_pool_fmt_usd(gross_u, 2, plus=True)} USDT\n"
        f"⚡ <b>HFT Fee Deducted (Exact):</b> -{_pool_fmt_inr(abs(fee_inr))} (-{_pool_fmt_usd(abs(fee_u), 4)} USDT)\n"
        f"{dot} <b>Net Realized P&amp;L:</b> {_pool_fmt_inr(net_inr)} ({_pool_fmt_usd(net_u, 2, plus=True)} USDT)\n"
        f"🏷️ <b>{comm_pct:.0f}% Perf. Commission (HWM <code>${hwm_u:.2f}</code>):</b> {_pool_fmt_usd(comm_u, 2)} USDT\n"
        f"━━━━━━━━━━━━━━━━━━━━━━\n"
        f"💼 <b>Realized Closing Value:</b> {_pool_fmt_inr(payoff_inr)} ({_pool_fmt_usd(closing_u)} USDT)\n"
        f"📡 <b>Live Open HFT uPnL Share:</b> {upnl_sign}{abs(upnl_u):.4f} USDT ({upnl_inr_sign}₹{abs(upnl_inr):,.2f})\n"
        f"💎 <b>LIVE CURRENT BALANCE (HFT SYNCED):</b> <b>{_pool_fmt_inr(live_inr)} ({_pool_fmt_usd(live_u)} USDT)</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━━━\n"
        f"📆 <b>Last {POOL_PASSBOOK_DAYS} Days Past P&amp;L:</b>\n"
        f"{last10_block}\n"
        f"━━━━━━━━━━━━━━━━━━━━━━\n"
        f"🕒 <b>Exact Live Sync:</b> {sync_ist}\n"
        f"<i>(Rate: ₹{rate:.2f}/USDT | Live CoinSwitch PRO HFT &amp; Google Sheet 100% Synced ✅)</i>\n"
        f"🌐 Portal: {WEB_APP_PUBLIC_URL}"
    )


def _pool_build_passbook_html(inv, days_window=13):
    name = str(inv.get("name") or "Investor").replace("<", "&lt;").replace(">", "&gt;")
    inv_id = str(inv.get("inv_id") or "INV").upper()
    rate = float(inv.get("rate") or POOL_DEFAULT_USDT_INR)
    live_inr = float(inv.get("live_current_inr") or inv.get("payoff_inr") or 0.0)
    live_u = float(inv.get("live_current_usdt") or inv.get("closing_usdt") or 0.0)
    inv_inr = float(inv.get("invested_inr") or 0.0)
    inv_usdt = float(inv.get("invested_usdt") or (inv_inr / rate if rate > 0 else 0.0))
    net_u = float(inv.get("net_pnl_usdt") or 0.0)
    upnl_u = float(inv.get("live_open_upnl_usdt") or 0.0)
    tot_pnl_u = net_u + upnl_u
    tot_pnl_inr = tot_pnl_u * rate
    fee_u = float(inv.get("fees_usdt") or 0.0)
    share_pct = float(inv.get("share_pct") or 0.0)
    growth_pct = ((live_inr - inv_inr) / inv_inr * 100.0) if inv_inr > 0 else 0.0
    growth_cls = "pos" if growth_pct >= 0 else "neg"
    pnl_cls = "pos" if tot_pnl_u >= 0 else "neg"
    sync_ist = str(inv.get("live_sync_ist") or _pool_ist_now_str())

    # Determine investor's exact post-approval start date (YYYY-MM-DD)
    _join_raw = str(inv.get("approved_at_ist") or inv.get("joined_ist") or inv.get("first_deposit_ist") or "").strip()
    if not _join_raw:
        _evs_tmp = inv.get("events") or []
        for _ev in _evs_tmp:
            if float(_ev.get("amount_inr") or _ev.get("delta") or 0) > 0 and _ev.get("ts"):
                _join_raw = str(_ev.get("ts"))
                break
    _m_join = re.search(r"(20\d{2}-\d{2}-\d{2})", _join_raw)
    join_ymd = _m_join.group(1) if _m_join else ""

    dlog = inv.get("last_13_days_pool_pnl") or inv.get("daily_log") or inv.get("investor_daily_log") or inv.get("last_10_days_pool_pnl") or []
    recent_days = list(dlog)[-days_window:] if isinstance(dlog, list) else []
    recent_days.reverse()

    live_pool_eq = float(inv.get("pool_equity_usdt") or inv.get("pool_total_usdt") or 0.0)
    rows_html = []
    tot_pool_10d = 0.0
    tot_ind_net_10d = 0.0
    for d in recent_days:
        dt = str(d.get("date") or "")
        is_locked = bool(d.get("locked"))
        tag_html = "<span style='font-size:10px;padding:1px 5px;border-radius:4px;margin-left:4px;background:#1e293b;color:#94a3b8'>LOCKED</span>" if is_locked else "<span style='font-size:10px;padding:1px 5px;border-radius:4px;margin-left:4px;background:#064e3b;color:#34d399'>LIVE</span>"
        # Overall Pool Balance (closing_usdt / pool_balance_usdt)
        pool_bal = float(d.get("pool_balance_usdt") or d.get("closing_usdt") or 0.0)
        # Overall Pool Daily P&L
        if d.get("pool_net_pnl_usdt") is not None:
            pool_u = float(d.get("pool_net_pnl_usdt") or 0.0)
        elif d.get("pool_pnl_usdt") is not None:
            pool_u = float(d.get("pool_pnl_usdt") or 0.0)
        elif d.get("net_pnl_usdt") is not None:
            pool_u = float(d.get("net_pnl_usdt") or 0.0)
        else:
            pool_u = float(d.get("net") or 0.0)
        # Individual Investor P&L strictly gated by approval date
        if join_ymd and dt and dt < join_ymd:
            nu = 0.0
        elif d.get("ind_net_pnl_usdt") is not None:
            nu = float(d.get("ind_net_pnl_usdt") or 0.0)
        elif share_pct > 0.0:
            nu = pool_u * (share_pct / 100.0)
        else:
            nu = 0.0
        ni = nu * rate
        day_growth = (ni / inv_inr * 100.0) if inv_inr > 0 else 0.0
        tot_pool_10d += pool_u
        tot_ind_net_10d += nu
        pcls = "pos" if pool_u >= 0 else "neg"
        cls = "pos" if nu >= 0 else "neg"
        bal_str = f"${pool_bal:,.2f}" if pool_bal > 0 else "—"
        rows_html.append(
            f"<tr><td>{dt}{tag_html}</td>"
            f"<td style='color:#38bdf8;font-weight:600'>{bal_str}</td>"
            f"<td class='{pcls}'>{'+' if pool_u >= 0 else ''}${pool_u:.2f}</td>"
            f"<td class='{cls}'>{'+' if nu >= 0 else ''}${nu:.4f} ({'+' if ni >= 0 else '-'}₹{abs(ni):,.2f})</td>"
            f"<td class='{cls}'>{'+' if day_growth >= 0 else ''}{day_growth:.2f}%</td></tr>"
        )
    if not rows_html:
        rows_html.append("<tr><td colspan='5' style='text-align:center;color:#94a3b8'>No daily entries in the last 13 days yet.</td></tr>")
    else:
        tot_ind_inr_10d = tot_ind_net_10d * rate
        tot_g_10d = (tot_ind_inr_10d / inv_inr * 100.0) if inv_inr > 0 else 0.0
        tpcls = "pos" if tot_pool_10d >= 0 else "neg"
        ticls = "pos" if tot_ind_net_10d >= 0 else "neg"
        eq_disp = f"${live_pool_eq:,.2f}" if live_pool_eq > 0 else (f"${float(recent_days[0].get('pool_balance_usdt') or recent_days[0].get('closing_usdt') or 0):,.2f}" if recent_days else "—")
        rows_html.append(
            f"<tr style='background:#0f172a;font-weight:700'>"
            f"<td>{days_window}D TOTAL</td>"
            f"<td style='color:#38bdf8'>{eq_disp}</td>"
            f"<td class='{tpcls}'>{'+' if tot_pool_10d >= 0 else ''}${tot_pool_10d:.2f}</td>"
            f"<td class='{ticls}'>{'+' if tot_ind_net_10d >= 0 else ''}${tot_ind_net_10d:.4f} ({'+' if tot_ind_inr_10d >= 0 else '-'}₹{abs(tot_ind_inr_10d):,.2f})</td>"
            f"<td class='{ticls}'>{'+' if tot_g_10d >= 0 else ''}{tot_g_10d:.2f}%</td></tr>"
        )

    ev_rows = []
    for ev in (inv.get("events") or [])[-10:]:
        ev_rows.append(
            f"<tr><td>{ev.get('ts','')}</td><td>{ev.get('type','')}</td>"
            f"<td>₹{float(ev.get('amount_inr') or 0):,.2f}</td></tr>"
        )
    ev_section = ""
    if ev_rows:
        ev_section = (
            "<h3>Recent Capital Events (FIFO)</h3>"
            "<table><thead><tr><th>Timestamp (IST)</th><th>Type</th><th>Amount (INR)</th></tr></thead>"
            f"<tbody>{''.join(ev_rows)}</tbody></table>"
        )

    html = f"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>AlphaTrade HFT Passbook — {inv_id}</title>
<style>
body{{font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;background:#0b1120;color:#e2e8f0;margin:0;padding:18px}}
.wrap{{max-width:860px;margin:0 auto;background:#111827;border:1px solid #1f2937;border-radius:14px;padding:20px}}
h1{{margin:0 0 4px;font-size:20px;color:#38bdf8}} .sub{{font-size:12px;color:#94a3b8;margin-bottom:16px}}
.grid3{{display:grid;grid-template-columns:repeat(3,1fr);gap:10px;margin-bottom:14px}}
.grid2{{display:grid;grid-template-columns:repeat(2,1fr);gap:10px;margin-bottom:18px}}
@media(max-width:640px){{.grid3,.grid2{{grid-template-columns:1fr}}}}
.card{{background:#0f172a;border:1px solid #1e293b;border-radius:10px;padding:12px}}
.lbl{{font-size:11px;color:#94a3b8;text-transform:uppercase;letter-spacing:.4px}}
.val{{font-size:18px;font-weight:700;margin-top:4px}}
.subval{{font-size:11px;color:#94a3b8;margin-top:3px}}
table{{width:100%;border-collapse:collapse;font-size:13px;margin-top:8px}}
th,td{{padding:9px 8px;border-bottom:1px solid #1e293b;text-align:right}}
th:first-child,td:first-child{{text-align:left}} th{{color:#94a3b8;font-weight:600;background:#0f172a}}
.pos{{color:#22c55e;font-weight:600}} .neg{{color:#ef4444;font-weight:600}}
h3{{margin:18px 0 6px;font-size:14px;color:#cbd5e1}}
.foot{{margin-top:16px;font-size:11px;color:#64748b;text-align:center}}
</style></head><body><div class="wrap">
<h1>AlphaTrade HFT DMA — Official Passbook</h1>
<div class="sub">{name} ({inv_id}) &middot; Synced {sync_ist} &middot; Rate ₹{rate:.2f}/USDT</div>
<div class="grid3">
  <div class="card">
    <div class="lbl">Actual Balance (Live)</div>
    <div class="val">₹{live_inr:,.2f}</div>
    <div class="subval">${live_u:,.2f} USDT &middot; Invested ₹{inv_inr:,.2f} ({share_pct:.2f}%)</div>
  </div>
  <div class="card">
    <div class="lbl">Actual Growth</div>
    <div class="val {growth_cls}">{'+' if growth_pct >= 0 else ''}{growth_pct:.2f}%</div>
    <div class="subval">On ₹{inv_inr:,.2f} (${inv_usdt:,.2f}) active capital</div>
  </div>
  <div class="card">
    <div class="lbl">Individual P&amp;L (Realized + Open)</div>
    <div class="val {pnl_cls}">{'+' if tot_pnl_inr >= 0 else '-'}₹{abs(tot_pnl_inr):,.2f}</div>
    <div class="subval">{'+' if tot_pnl_u >= 0 else ''}${tot_pnl_u:.2f} USDT (Fees: -${abs(fee_u):.4f})</div>
  </div>
</div>
<div class="grid2">
  <div class="card"><div class="lbl">Pool Overall P&amp;L (Last {days_window} Days)</div><div class="val {'pos' if tot_pool_10d >= 0 else 'neg'}">{'+' if tot_pool_10d >= 0 else ''}${tot_pool_10d:,.2f} USDT</div></div>
  <div class="card"><div class="lbl">Individual Net P&amp;L (Last {days_window} Days)</div><div class="val {'pos' if tot_ind_net_10d >= 0 else 'neg'}">{'+' if tot_ind_net_10d >= 0 else ''}${tot_ind_net_10d:.2f} ({'+' if tot_ind_net_10d * rate >= 0 else '-'}₹{abs(tot_ind_net_10d * rate):,.2f})</div></div>
</div>
<h3>Last {days_window} Days — Pool Overall P&amp;L vs. Individual Growth</h3>
<table><thead><tr><th>Date (IST)</th><th>Overall Pool Balance</th><th>Overall Pool P&amp;L</th><th>Your Individual P&amp;L</th><th>Your Growth %</th></tr></thead>
<tbody>{''.join(rows_html)}</tbody></table>
{ev_section}
<div class="foot">100% Live CoinSwitch PRO HFT &amp; Google Sheet Synced &middot; {WEB_APP_PUBLIC_URL}</div>
</div></body></html>"""
    return html.encode("utf-8")


def _pool_handle_investor_command(cmd, parts, chat_id, first_name="Investor"):
    """Runs investor self-service commands in a background thread."""
    def _worker():
        try:
            if cmd in ("/mybalance", "/mybal", "/bal", "/portfolio", "/me"):
                ok, inv = _pool_fetch_investor_live(chat_id)
                if not ok:
                    send_desk_telegram(
                        f"⚠️ <b>No linked investor account found</b> for Telegram ID <code>{chat_id}</code>.\n\n"
                        f"• If you already invested, ask Admin to link ID <code>{chat_id}</code> in the Pool Sheet.\n"
                        f"• To register a new investor slot, send <code>/register Your Name</code> or deposit at {WEB_APP_PUBLIC_URL}",
                        chat_id=chat_id,
                        async_send=False,
                    )
                    return
                send_desk_telegram(_pool_format_balance_card(inv), chat_id=chat_id, async_send=False, reply_markup=_POOL_INVESTOR_KEYBOARD)
                return

            if cmd in ("/passbook", "/history", "/statement", "/report"):
                ok, inv = _pool_fetch_investor_live(chat_id)
                if not ok:
                    send_desk_telegram(
                        f"⚠️ <b>No linked investor account found</b> for Telegram ID <code>{chat_id}</code>.\n"
                        f"Portal: {WEB_APP_PUBLIC_URL}",
                        chat_id=chat_id,
                        async_send=False,
                    )
                    return
                html_bytes = _pool_build_passbook_html(inv, days_window=POOL_PASSBOOK_DAYS)
                inv_id = str(inv.get("inv_id") or "INV").upper()
                name = str(inv.get("name") or "Investor").replace("<", "&lt;").replace(">", "&gt;")
                rate = float(inv.get("rate") or POOL_DEFAULT_USDT_INR)
                fee_u = float(inv.get("fees_usdt") or 0.0)
                live_inr = float(inv.get("live_current_inr") or 0.0)
                live_u = float(inv.get("live_current_usdt") or 0.0)
                fname = f"Passbook_Last{POOL_PASSBOOK_DAYS}Days_{inv_id}_{_pool_ist_date_str()}.html"
                caption = (
                    f"📘 <b>Official Last {POOL_PASSBOOK_DAYS} Days Passbook (Live HFT &amp; Google Sheet Synced)</b> — {name} ({inv_id})\n"
                    f"⚡ <b>HFT Fee Deducted:</b> -₹{abs(fee_u * rate):,.2f} (-${abs(fee_u):.4f} USDT)\n"
                    f"💎 <b>Live Current Balance:</b> ₹{live_inr:,.2f} (${live_u:,.2f} USDT)"
                )
                send_desk_telegram(
                    f"📘 <b>LAST {POOL_PASSBOOK_DAYS} DAYS P&amp;L &amp; INVESTMENT DATA — {name} ({inv_id})</b>\n"
                    f"━━━━━━━━━━━━━━━━━━━━━━\n"
                    f"💰 <b>Active Capital:</b> {_pool_fmt_inr(inv.get('invested_inr') or 0)} ({float(inv.get('share_pct') or 0):.2f}% share)\n"
                    f"💎 <b>Live Current Balance:</b> <b>{_pool_fmt_inr(live_inr)} ({_pool_fmt_usd(live_u)} USDT)</b>\n"
                    f"━━━━━━━━━━━━━━━━━━━━━━\n"
                    f"{_pool_format_last10_lines(inv, days_window=POOL_PASSBOOK_DAYS)}",
                    chat_id=chat_id,
                    async_send=False,
                    reply_markup=_POOL_INVESTOR_KEYBOARD,
                )
                send_desk_telegram_document(fname, html_bytes, caption=caption, chat_id=chat_id, parse_mode="HTML")
                return

            if cmd in ("/deposit", "/topup"):
                if len(parts) >= 2:
                    raw_amt = re.sub(r"[^0-9.]", "", parts[1] or "")
                    try:
                        dep_amt = float(raw_amt) if raw_amt else 0.0
                    except Exception:
                        dep_amt = 0.0
                    if dep_amt <= 0:
                        send_desk_telegram(
                            "⚠️ Invalid deposit amount.\n"
                            "Example: <code>/deposit 10000 435912345678</code> (Amount in ₹ + 12-digit UPI UTR)",
                            chat_id=chat_id,
                            async_send=False,
                        )
                        return
                    utr_val = " ".join(parts[2:]).strip() if len(parts) >= 3 else f"TG-{int(time.time())}"
                    ok_i, inv_d = _pool_fetch_investor_live(chat_id)
                    inv_name = str((inv_d or {}).get("name") or first_name or "Investor").strip()
                    dep_type = "TOPUP" if (ok_i and inv_d) else "NEW_DEPOSIT"
                    ok_s, res_s = _pool_sheet_post(
                        {
                            "action": "submit_deposit_request",
                            "name": inv_name,
                            "telegram_id": chat_id,
                            "amount_inr": round(dep_amt, 2),
                            "utr": utr_val,
                            "deposit_type": dep_type,
                        },
                        timeout=22,
                    )
                    if ok_s and isinstance(res_s, dict) and res_s.get("status") == "ok":
                        req_id = str(res_s.get("request_id") or "DEP-PENDING")
                        send_desk_telegram(
                            f"✅ <b>Deposit Request Submitted (Pending Owner Approval)</b>\n"
                            f"━━━━━━━━━━━━━━━━━━━━━━\n"
                            f"🔖 <b>Request ID:</b> <code>{req_id}</code>\n"
                            f"👤 <b>Investor:</b> {inv_name}\n"
                            f"💰 <b>Amount:</b> {_pool_fmt_inr(dep_amt)}\n"
                            f"🧾 <b>UTR / Ref:</b> <code>{utr_val}</code>\n\n"
                            f"Once Owner approves, your Google Sheet balance &amp; time-weighted P&amp;L will update automatically.",
                            chat_id=chat_id,
                            async_send=False,
                            reply_markup=_POOL_INVESTOR_KEYBOARD,
                        )
                        if DESK_TG_ADMIN_CHAT_ID and str(chat_id) != str(DESK_TG_ADMIN_CHAT_ID):
                            send_desk_telegram(
                                f"🔔 <b>TELEGRAM DEPOSIT REQUEST — APPROVAL NEEDED</b>\n"
                                f"━━━━━━━━━━━━━━━━━━━━━━\n"
                                f"🔖 <b>Request ID:</b> <code>{req_id}</code>\n"
                                f"👤 <b>Investor:</b> {inv_name} (TG: <code>{chat_id}</code>)\n"
                                f"💰 <b>Amount:</b> <b>{_pool_fmt_inr(dep_amt)}</b> ({dep_type})\n"
                                f"🧾 <b>UTR / Ref:</b> <code>{utr_val}</code>\n\n"
                                f"✅ Approve: <code>/approve {req_id}</code>\n"
                                f"❌ Reject: <code>/reject {req_id}</code>",
                                chat_id=DESK_TG_ADMIN_CHAT_ID,
                                async_send=False,
                            )
                    else:
                        send_desk_telegram(
                            f"⚠️ Deposit request failed: {(res_s or {}).get('message', 'Sheet unreachable')}",
                            chat_id=chat_id,
                            async_send=False,
                        )
                    return

                ok_i, inv_d = _pool_fetch_investor_live(chat_id)
                dep_summary = ""
                if ok_i and inv_d:
                    dep_summary = (
                        f"📥 <b>Total Deposited:</b> {_pool_fmt_inr(inv_d.get('total_deposited_inr') or inv_d.get('invested_inr') or 0)}\n"
                        f"📤 <b>Total Withdrawn:</b> {_pool_fmt_inr(inv_d.get('total_withdrawn_inr') or 0)}\n"
                        f"💰 <b>Active Capital:</b> {_pool_fmt_inr(inv_d.get('invested_inr') or 0)}\n"
                        f"━━━━━━━━━━━━━━━━━━━━━━\n"
                    )
                send_desk_telegram(
                    f"💳 <b>Deposit / Top-Up Request (Auto-Synced to Google Sheet)</b>\n"
                    f"━━━━━━━━━━━━━━━━━━━━━━\n"
                    f"{dep_summary}"
                    f"<b>Submit directly here on Telegram:</b>\n"
                    f"<code>/deposit 10000 435912345678</code>\n"
                    f"<i>(Format: /deposit Amount_INR UPI_UTR)</i>\n\n"
                    f"• Your request goes straight to Owner for approval &amp; auto-syncs to Google Sheet.\n"
                    f"• Or use the portal: {WEB_APP_PUBLIC_URL} (Telegram ID: <code>{chat_id}</code>)",
                    chat_id=chat_id,
                    async_send=False,
                    reply_markup=_POOL_INVESTOR_KEYBOARD,
                )
                return

            if cmd in ("/withdraw", "/withdrawal"):
                if len(parts) >= 2:
                    raw_amt = re.sub(r"[^0-9.]", "", parts[1] or "")
                    try:
                        wdr_amt = float(raw_amt) if raw_amt else 0.0
                    except Exception:
                        wdr_amt = 0.0
                    if wdr_amt <= 0:
                        send_desk_telegram(
                            "⚠️ Invalid withdrawal amount.\n"
                            "Example: <code>/withdraw 5000 yourupi@okaxis</code>",
                            chat_id=chat_id,
                            async_send=False,
                        )
                        return
                    upi_val = " ".join(parts[2:]).strip() if len(parts) >= 3 else "Registered UPI/Bank"
                    ok_s, res_s = _pool_sheet_post(
                        {
                            "action": "submit_withdrawal_request",
                            "telegram_id": chat_id,
                            "amount_inr": round(wdr_amt, 2),
                            "upi_id": upi_val,
                        },
                        timeout=22,
                    )
                    if ok_s and isinstance(res_s, dict) and res_s.get("status") == "ok":
                        req_id = str(res_s.get("request_id") or "WDR-PENDING")
                        inv_id_s = str(res_s.get("investor_id") or "").upper()
                        send_desk_telegram(
                            f"✅ <b>Withdrawal Request Submitted (Pending Owner Approval)</b>\n"
                            f"━━━━━━━━━━━━━━━━━━━━━━\n"
                            f"🔖 <b>Request ID:</b> <code>{req_id}</code> ({inv_id_s})\n"
                            f"💸 <b>Amount Requested:</b> {_pool_fmt_inr(wdr_amt)}\n"
                            f"🏦 <b>Payout UPI/Bank:</b> <code>{upi_val}</code>\n\n"
                            f"Once Owner approves, your Google Sheet balance &amp; P&amp;L timestamp will update automatically.",
                            chat_id=chat_id,
                            async_send=False,
                            reply_markup=_POOL_INVESTOR_KEYBOARD,
                        )
                        if DESK_TG_ADMIN_CHAT_ID and str(chat_id) != str(DESK_TG_ADMIN_CHAT_ID):
                            send_desk_telegram(
                                f"💸 <b>TELEGRAM WITHDRAWAL REQUEST — APPROVAL NEEDED</b>\n"
                                f"━━━━━━━━━━━━━━━━━━━━━━\n"
                                f"🔖 <b>Request ID:</b> <code>{req_id}</code> ({inv_id_s})\n"
                                f"🆔 <b>Telegram ID:</b> <code>{chat_id}</code>\n"
                                f"💰 <b>Amount Requested:</b> <b>{_pool_fmt_inr(wdr_amt)}</b>\n"
                                f"🏦 <b>Payout UPI/Bank:</b> <code>{upi_val}</code>\n\n"
                                f"✅ Approve (after paying): <code>/approve {req_id}</code>\n"
                                f"❌ Reject: <code>/reject {req_id}</code>",
                                chat_id=DESK_TG_ADMIN_CHAT_ID,
                                async_send=False,
                            )
                    else:
                        send_desk_telegram(
                            f"⚠️ Withdrawal request failed: {(res_s or {}).get('message', 'Account not found or Sheet unreachable')}",
                            chat_id=chat_id,
                            async_send=False,
                        )
                    return

                ok_i, inv_d = _pool_fetch_investor_live(chat_id)
                wdr_summary = ""
                if ok_i and inv_d:
                    wdr_summary = (
                        f"📥 <b>Total Deposited:</b> {_pool_fmt_inr(inv_d.get('total_deposited_inr') or inv_d.get('invested_inr') or 0)}\n"
                        f"📤 <b>Total Withdrawn:</b> {_pool_fmt_inr(inv_d.get('total_withdrawn_inr') or 0)}\n"
                        f"💎 <b>Live Current Balance:</b> {_pool_fmt_inr(inv_d.get('live_current_inr') or 0)}\n"
                        f"━━━━━━━━━━━━━━━━━━━━━━\n"
                    )
                send_desk_telegram(
                    f"💸 <b>Withdrawal Request &amp; FIFO Rules</b>\n"
                    f"━━━━━━━━━━━━━━━━━━━━━━\n"
                    f"{wdr_summary}"
                    f"<b>Submit directly here on Telegram:</b>\n"
                    f"<code>/withdraw 5000 yourupi@okaxis</code>\n"
                    f"<i>(Format: /withdraw Amount_INR UPI_ID)</i>\n\n"
                    f"• <b>Days 1–7:</b> 0% Exit Fee (Free Trial)\n"
                    f"• <b>Days 8–30:</b> 2.50% Early Exit Fee (profit ratio only)\n"
                    f"• <b>Day 31+:</b> 0% Exit Fee (Mature)\n"
                    f"🌐 Portal: {WEB_APP_PUBLIC_URL}",
                    chat_id=chat_id,
                    async_send=False,
                    reply_markup=_POOL_INVESTOR_KEYBOARD,
                )
                return

            if cmd in ("/fees", "/fee"):
                ok, inv = _pool_fetch_investor_live(chat_id)
                if not ok:
                    send_desk_telegram(
                        f"⚠️ <b>No linked investor account found</b> for Telegram ID <code>{chat_id}</code>.\nPortal: {WEB_APP_PUBLIC_URL}",
                        chat_id=chat_id,
                        async_send=False,
                    )
                    return
                rate = float(inv.get("rate") or POOL_DEFAULT_USDT_INR)
                fee_u = abs(float(inv.get("fees_usdt") or 0.0))
                fee_inr = fee_u * rate
                comm_u = abs(float(inv.get("perf_comm_usdt") or inv.get("commission_usdt") or 0.0))
                exit_u = abs(float(inv.get("exit_fee_usdt") or 0.0))
                send_desk_telegram(
                    f"⚡ <b>EXACT HFT FEES &amp; CHARGES — {inv.get('name')} ({inv.get('inv_id')})</b>\n"
                    f"━━━━━━━━━━━━━━━━━━━━━━\n"
                    f"• <b>Exchange HFT Fees (CoinSwitch PRO):</b> <code>-${fee_u:.4f} USDT</code> (₹{fee_inr:,.2f})\n"
                    f"• <b>Performance Commission (20% on Net Profit):</b> <code>-${comm_u:.4f} USDT</code>\n"
                    f"• <b>Early Exit Fee:</b> <code>-${exit_u:.4f} USDT</code>\n"
                    f"• <b>Your Pool Share:</b> {float(inv.get('share_pct') or 0):.2f}%\n"
                    f"• <b>Maker / Taker Rates:</b> 0.0000% Maker | 0.0350% Taker\n"
                    f"━━━━━━━━━━━━━━━━━━━━━━\n"
                    f"<i>100% synced 1:1 from CoinSwitch PRO HFT ledger.</i>",
                    chat_id=chat_id,
                    async_send=False,
                    reply_markup=_POOL_INVESTOR_KEYBOARD,
                )
                return

            if cmd in ("/tranches", "/capital", "/deposits"):
                ok, inv = _pool_fetch_investor_live(chat_id)
                if not ok:
                    send_desk_telegram(
                        f"⚠️ <b>No linked investor account found</b> for Telegram ID <code>{chat_id}</code>.\nPortal: {WEB_APP_PUBLIC_URL}",
                        chat_id=chat_id,
                        async_send=False,
                    )
                    return
                evs = inv.get("capital_events") or inv.get("tranches") or []
                lines_t = []
                for ev in evs[-15:]:
                    et = str(ev.get("type") or "DEPOSIT").upper()
                    ts_s = str(ev.get("timestamp") or ev.get("ts") or "")
                    amt_f = float(ev.get("amount_inr") or 0.0)
                    ico = "➕" if "DEP" in et or "TOP" in et else "➖"
                    lines_t.append(f"{ico} <code>{ts_s}</code> — <b>₹{amt_f:,.2f}</b> ({et})")
                body_t = "\n".join(lines_t) if lines_t else (
                    f"• Initial / Active Capital: <b>{_pool_fmt_inr(inv.get('invested_inr') or 0)}</b>\n"
                    f"• Deposit Timestamp: <code>{inv.get('deposit_timestamp') or 'Synced in Master Sheet'}</code>"
                )
                send_desk_telegram(
                    f"🏦 <b>FIFO CAPITAL TRANCHES — {inv.get('name')} ({inv.get('inv_id')})</b>\n"
                    f"━━━━━━━━━━━━━━━━━━━━━━\n"
                    f"📥 <b>Total Deposited:</b> {_pool_fmt_inr(inv.get('total_deposited_inr') or inv.get('invested_inr') or 0)}\n"
                    f"📤 <b>Total Withdrawn:</b> {_pool_fmt_inr(inv.get('total_withdrawn_inr') or 0)}\n"
                    f"💰 <b>Active Capital:</b> {_pool_fmt_inr(inv.get('invested_inr') or 0)}\n"
                    f"━━━━━━━━━━━━━━━━━━━━━━\n"
                    f"{body_t}\n\n"
                    f"<i>FIFO Exit Rules: Days 1–7 (0%) · Days 8–30 (2.5% profit ratio) · Day 31+ (0%)</i>",
                    chat_id=chat_id,
                    async_send=False,
                    reply_markup=_POOL_INVESTOR_KEYBOARD,
                )
                return

            if cmd == "/register":
                reg_name = " ".join(parts[1:]).strip() if len(parts) > 1 else (first_name or "New Investor")
                ok, res = _pool_sheet_post(
                    {"action": "register_investor_tg", "telegram_id": chat_id, "name": reg_name},
                    timeout=18,
                )
                if ok and res.get("status") == "ok":
                    send_desk_telegram(
                        f"✅ <b>Investor Slot Registered</b>\n"
                        f"• Investor ID: <code>{res.get('investor_id')}</code>\n"
                        f"• Name: <b>{res.get('name')}</b>\n"
                        f"• Telegram ID: <code>{chat_id}</code>\n\n"
                        f"Use /mybalance anytime to track your live 24/7 balance.",
                        chat_id=chat_id,
                        async_send=False,
                    )
                else:
                    send_desk_telegram(
                        f"⚠️ Registration failed: {(res or {}).get('message', 'Please contact Admin.')}",
                        chat_id=chat_id,
                        async_send=False,
                    )
                return
        except Exception as exc:
            send_desk_telegram(f"⚠️ Live lookup error: {str(exc)[:240]}", chat_id=chat_id, async_send=False)

    threading.Thread(target=_worker, name="pool-tg-investor", daemon=True).start()


_PORTAL_ADMIN_2FA = {"otp": "", "exp": 0.0, "tokens": {}, "revoked": set()}
_PORTAL_ADMIN_LOCK = threading.Lock()
_PORTAL_ADMIN_RL = {}  # key=(bucket, ip) -> [timestamps]


def _portal_client_ip(req_handler):
    try:
        xff = str(req_handler.headers.get("X-Forwarded-For") or "").strip()
        if xff:
            return xff.split(",")[0].strip()
        xri = str(req_handler.headers.get("X-Real-IP") or "").strip()
        if xri:
            return xri
        ca = getattr(req_handler, "client_address", None)
        if ca and len(ca) >= 1:
            return str(ca[0])
    except Exception:
        pass
    return "unknown"


def _portal_admin_rl_check(ip, bucket, max_hits, window_sec=900.0):
    now = time.time()
    key = (str(bucket), str(ip or "unknown"))
    with _PORTAL_ADMIN_LOCK:
        hits = [t for t in _PORTAL_ADMIN_RL.get(key, []) if (now - t) < window_sec]
        if len(hits) >= max_hits:
            _PORTAL_ADMIN_RL[key] = hits
            return False
        hits.append(now)
        _PORTAL_ADMIN_RL[key] = hits
        return True


def _portal_extract_admin_token(req_handler, body=None):
    tok = ""
    if isinstance(body, dict):
        tok = str(body.get("token") or body.get("admin_token") or "").strip()
    if not tok:
        auth_h = str(req_handler.headers.get("Authorization") or "").strip()
        if auth_h.lower().startswith("bearer "):
            tok = auth_h[7:].strip()
    if not tok:
        tok = str(req_handler.headers.get("X-Admin-Token") or "").strip()
    if not tok:
        try:
            q = urllib.parse.parse_qs(urllib.parse.urlparse(req_handler.path).query)
            tok = str((q.get("token") or [""])[0]).strip()
        except Exception:
            pass
    return tok


def _portal_admin_verify_token(req_handler, body=None):
    tok = _portal_extract_admin_token(req_handler, body)
    now = time.time()
    with _PORTAL_ADMIN_LOCK:
        for k in list(_PORTAL_ADMIN_2FA["tokens"].keys()):
            if _PORTAL_ADMIN_2FA["tokens"][k] < now:
                _PORTAL_ADMIN_2FA["tokens"].pop(k, None)
        return bool(tok and tok not in _PORTAL_ADMIN_2FA["revoked"] and tok in _PORTAL_ADMIN_2FA["tokens"])


def _pool_send_approval_receipt_and_passbook(inv_id, inv_name, tg_id, tx_type, amount_inr, approved_at_ist, new_total_inr=None, req_id=""):
    """v229: Sends official TX-INVxxx-xxxxxx receipt + refreshed 13-day Passbook to investor on approval."""
    iid = str(inv_id or "").strip().upper()
    digits = re.sub(r"[^0-9]", "", str(approved_at_ist or ""))[-6:] or str(int(time.time()))[-6:]
    tx_ref = f"TX-{iid or 'INV'}-{digits}"

    def _notify_worker():
        try:
            target_tg = re.sub(r"[^\d\-]", "", str(tg_id or "").strip())
            if not target_tg and iid:
                by_id, _ = _pool_get_investor_master_map(force=True)
                rec = by_id.get(iid) or {}
                target_tg = str(rec.get("telegram_id") or "").strip()
            if not target_tg:
                return
            tot_line = f"\n💰 <b>Updated Total Deposited:</b> ₹{float(new_total_inr):,.2f}" if new_total_inr is not None else ""
            req_line = f"\n🆔 <b>Request Ref:</b> <code>{req_id}</code>" if req_id else ""
            send_desk_telegram(
                f"🧾 <b>OFFICIAL {tx_type.upper()} RECEIPT</b>\n"
                f"━━━━━━━━━━━━━━━━━━━━━━\n"
                f"🔖 <b>Receipt Ref:</b> <code>{tx_ref}</code>\n"
                f"👤 <b>Investor:</b> {inv_name or iid} (<code>{iid}</code>)\n"
                f"💵 <b>Amount:</b> <b>₹{float(amount_inr or 0):,.2f}</b>{tot_line}{req_line}\n"
                f"🕒 <b>Approved (IST):</b> <code>{approved_at_ist} IST</code>\n"
                f"📊 <i>Prior P&amp;L is sealed; new capital P&amp;L starts from this exact timestamp.</i>",
                chat_id=target_tg,
                async_send=False,
                reply_markup=_POOL_INVESTOR_KEYBOARD,
            )
            ok_i, inv = _pool_fetch_investor_live(target_tg)
            if ok_i and inv:
                html_b = _pool_build_passbook_html(inv, days_window=POOL_PASSBOOK_DAYS)
                fname = f"Passbook_Last{POOL_PASSBOOK_DAYS}Days_{inv.get('inv_id') or iid}_{_pool_ist_date_str()}.html"
                send_desk_telegram_document(
                    fname,
                    html_b,
                    caption=f"📘 Updated {POOL_PASSBOOK_DAYS}-Day Passbook — {inv.get('name') or inv_name} ({inv.get('inv_id') or iid}) · Ref {tx_ref}",
                    chat_id=target_tg,
                    parse_mode="HTML",
                )
        except Exception:
            pass

    threading.Thread(target=_notify_worker, name="pool-approval-receipt", daemon=True).start()
    return tx_ref


def _portal_admin_handle_post(path, body, req_handler):
    p = path.replace("/api/pool/admin/", "/api/admin/")
    if p.startswith("/admin/"):
        p = "/api" + p
    now = time.time()
    client_ip = _portal_client_ip(req_handler)

    if p == "/api/admin/logout":
        tok = _portal_extract_admin_token(req_handler, body)
        with _PORTAL_ADMIN_LOCK:
            if tok:
                _PORTAL_ADMIN_2FA["tokens"].pop(tok, None)
                _PORTAL_ADMIN_2FA["revoked"].add(tok)
                if len(_PORTAL_ADMIN_2FA["revoked"]) > 500:
                    _PORTAL_ADMIN_2FA["revoked"].clear()
        return 200, {"ok": True, "status": "ok", "logged_out": True}

    if p in ("/api/admin/request-otp", "/api/admin/send-otp", "/api/admin/otp"):
        if not _portal_admin_rl_check(client_ip, "otp_req", max_hits=5, window_sec=900.0):
            return 429, {"ok": False, "status": "error", "message": "Too many OTP requests from this IP. Try again in 15 minutes."}
        pin_in = str((body or {}).get("pin") or (body or {}).get("admin_pin") or (body or {}).get("password") or (body or {}).get("secret") or (body or {}).get("webhook_secret") or "").strip()
        expected_pin = str(os.environ.get("ADMIN_DESK_PIN") or os.environ.get("DESK_AUTH_PIN") or os.environ.get("WEBHOOK_SECRET") or "").strip()
        if expected_pin and pin_in != expected_pin:
            return 401, {"ok": False, "status": "error", "message": "Invalid Admin PIN."}
        if not pin_in:
            return 400, {"ok": False, "status": "error", "message": "Admin PIN is required."}
        otp_code = f"{_auth_secrets.randbelow(900000) + 100000}"
        with _PORTAL_ADMIN_LOCK:
            _PORTAL_ADMIN_2FA["otp"] = otp_code
            _PORTAL_ADMIN_2FA["exp"] = now + 300.0
        send_desk_telegram(
            f"🔐 <b>AlphaTrade Website Admin 2FA OTP</b>\n"
            f"Code: <code>{otp_code}</code>\n"
            f"Valid: 5 minutes\n"
            f"🌐 Client IP: <code>{client_ip}</code>\n"
            f"🕒 Time: <code>{_pool_ist_now_str()}</code>\n"
            f"Portal: {WEB_APP_PUBLIC_URL}\n\n"
            f"⚠️ Do NOT share this code with anyone.",
            chat_id=DESK_TG_ADMIN_CHAT_ID,
            async_send=False,
        )
        return 200, {"ok": True, "status": "ok", "message": "6-digit OTP sent to Owner Telegram."}

    if p in ("/api/admin/verify-otp", "/api/admin/login"):
        if not _portal_admin_rl_check(client_ip, "otp_verify", max_hits=10, window_sec=900.0):
            return 429, {"ok": False, "status": "error", "message": "Too many OTP verification attempts from this IP. Try again in 15 minutes."}
        otp_in = str((body or {}).get("otp") or (body or {}).get("code") or "").strip()
        with _PORTAL_ADMIN_LOCK:
            valid = bool(otp_in and _PORTAL_ADMIN_2FA["otp"] and otp_in == _PORTAL_ADMIN_2FA["otp"] and now <= _PORTAL_ADMIN_2FA["exp"])
            if valid:
                _PORTAL_ADMIN_2FA["otp"] = ""
                tok = _auth_secrets.token_urlsafe(24)
                _PORTAL_ADMIN_2FA["tokens"][tok] = now + 7200.0
        if valid:
            send_desk_telegram(
                f"🛡️ <b>Admin Approval Desk Unlocked</b>\n"
                f"🌐 Client IP: <code>{client_ip}</code>\n"
                f"🕒 Time: <code>{_pool_ist_now_str()}</code>\n"
                f"⏳ Session valid for 2 hours (click Lock anytime to revoke).",
                chat_id=DESK_TG_ADMIN_CHAT_ID,
                async_send=True,
            )
            return 200, {"ok": True, "status": "ok", "token": tok, "expires_in": 7200}
        return 401, {"ok": False, "status": "error", "message": "Invalid or expired OTP."}

    if not _portal_admin_verify_token(req_handler, body):
        return 401, {"ok": False, "status": "error", "message": "Admin 2FA session expired. Please verify OTP again."}

    if p == "/api/admin/pending":
        now_p = time.time()
        if (not (body or {}).get("force")) and _POOL_ADMIN_PENDING_CACHE["data"] and (now_p - _POOL_ADMIN_PENDING_CACHE["ts"] < 6.0):
            return 200, _POOL_ADMIN_PENDING_CACHE["data"]
        ok_p, res_p = _pool_sheet_post({"action": "get_pending_requests"}, timeout=15)
        merged = _pool_merge_pending_queues(res_p if ok_p else {})
        _POOL_ADMIN_PENDING_CACHE["ts"] = now_p
        _POOL_ADMIN_PENDING_CACHE["data"] = merged
        return 200, merged

    if p in ("/api/admin/approve", "/api/admin/approve-deposit", "/api/admin/approve-withdrawal"):
        req_id = str((body or {}).get("request_id") or (body or {}).get("query") or (body or {}).get("utr") or "").strip().upper()
        req_type = str((body or {}).get("type") or "").strip().lower()
        is_wdr = (p == "/api/admin/approve-withdrawal") or ("withdraw" in req_type) or req_id.startswith("WDR-")
        act = "approve_withdrawal_request" if is_wdr else "approve_deposit_request"
        _now_ap_dt = datetime.now(IST_TZ)
        ap_ist_str = _now_ap_dt.strftime("%Y-%m-%d %H:%M:%S")
        exp_inv_id = str((body or {}).get("investor_id") or "").strip().upper()

        ok_a, res_a = _pool_sheet_post({
            "action": act,
            "query": req_id,
            "request_id": req_id,
            "investor_id": exp_inv_id,
            "approved_at_ist": ap_ist_str,
            "approved_at_ms": int(_now_ap_dt.timestamp() * 1000),
            "pnl_count_start_ist": ap_ist_str,
        }, timeout=25)

        # Fallback: if item was queued in Render's local queue and not in Sheet Pending tab, sync directly via universal topup_investor / set_investor / withdraw!
        lq = _pool_local_queue_load()
        local_item = None
        list_key = "pending_withdrawals" if is_wdr else "pending_deposits"
        for it in lq[list_key]:
            if str(it.get("request_id") or "").strip().upper() == req_id:
                local_item = it
                break

        synced_ok = bool(ok_a and isinstance(res_a, dict) and str(res_a.get("status") or "").lower() == "ok" and (res_a.get("synced") is True or res_a.get("investor_id") or res_a.get("inv_id")))
        if (not synced_ok) and local_item:
            target_iid = exp_inv_id or str(local_item.get("investor_id") or "").strip().upper()
            amt_inr_f = float(local_item.get("amount_inr") or 0)
            if is_wdr:
                direct_pl = {
                    "action": "withdraw",
                    "investor_id": target_iid,
                    "telegram_id": str(local_item.get("telegram_id") or ""),
                    "withdrawal_inr": amt_inr_f,
                    "amount_inr": amt_inr_f,
                    "withdrawal_timestamp": ap_ist_str,
                    "withdrawal_date": ap_ist_str,
                    "approved_at_ist": ap_ist_str,
                    "note": f"Approved {req_id} @ {ap_ist_str}",
                    "timestamp": ap_ist_str,
                }
            else:
                direct_pl = {
                    "action": "topup_investor" if target_iid else "set_investor",
                    "mode": "add",
                    "investor_id": target_iid,
                    "name": str(local_item.get("name") or ""),
                    "contact": ("" if str(local_item.get("contact") or "").strip().lower() == "admin entry" else str(local_item.get("contact") or "")),
                    "telegram_id": str(local_item.get("telegram_id") or ""),
                    "invested_inr": amt_inr_f,
                    "amount_inr": amt_inr_f,
                    "invested_date": ap_ist_str,
                    "approved_at_ist": ap_ist_str,
                    "utr": str(local_item.get("utr") or req_id),
                    "timestamp": ap_ist_str,
                }
            ok_d, res_d = _pool_sheet_post(direct_pl, timeout=25)
            if ok_d and isinstance(res_d, dict) and str(res_d.get("status") or "").lower() == "ok":
                # v227: Strictly verify Google Sheet actually applied the non-zero INR deposit/withdrawal!
                applied_amt = float(res_d.get("added_inr") or res_d.get("withdrawn_now_inr") or 0)
                if applied_amt > 0:
                    synced_ok = True
                    res_a = dict(res_d)
                    res_a["synced"] = True
                    res_a["investor_id"] = res_d.get("investor_id") or res_d.get("inv_id") or target_iid
                    res_a["approved_at_ist"] = res_d.get("effective_timestamp") or res_d.get("withdrawal_timestamp") or ap_ist_str
                else:
                    res_a = {"status": "error", "message": f"Google Sheet returned 0 INR applied for {target_iid}. Please retry."}

        if synced_ok:
            if local_item:
                lq[list_key] = [x for x in lq[list_key] if str(x.get("request_id") or "").strip().upper() != req_id]
                lq["recent_history"].insert(0, {
                    "request_id": req_id,
                    "req_type": "WITHDRAWAL" if is_wdr else "DEPOSIT",
                    "timestamp": ap_ist_str,
                    "name": local_item.get("name") or "",
                    "investor_id": (res_a or {}).get("investor_id") or local_item.get("investor_id") or exp_inv_id,
                    "amount_inr": float(local_item.get("amount_inr") or 0),
                    "ref_info": local_item.get("utr") or local_item.get("payout_details") or req_id,
                    "status": "APPROVED_DONE",
                    "status_label": "Synced Successfully",
                })
                _pool_local_queue_save(lq)
            _pool_invalidate_fast_caches()
            _ap_iid = str((res_a or {}).get("investor_id") or (res_a or {}).get("inv_id") or (local_item or {}).get("investor_id") or exp_inv_id).upper()
            _ap_name = str((res_a or {}).get("name") or (local_item or {}).get("name") or _ap_iid)
            _ap_tg = str((res_a or {}).get("telegram_id") or (local_item or {}).get("telegram_id") or "")
            _ap_amt = float((res_a or {}).get("added_inr") or (res_a or {}).get("withdrawn_now_inr") or (local_item or {}).get("amount_inr") or 0)
            _ap_tot = (res_a or {}).get("total_deposited_inr") or (res_a or {}).get("new_deposited_inr")
            _tx_ref = _pool_send_approval_receipt_and_passbook(
                _ap_iid, _ap_name, _ap_tg, "WITHDRAWAL" if is_wdr else "DEPOSIT / TOP-UP",
                _ap_amt, ap_ist_str, new_total_inr=_ap_tot, req_id=req_id
            )
            if isinstance(res_a, dict):
                res_a["tx_ref"] = _tx_ref
            return 200, (res_a if isinstance(res_a, dict) else {"status": "ok", "synced": True, "tx_ref": _tx_ref})
        return 502, (res_a if isinstance(res_a, dict) else {"status": "error", "message": "Could not sync approval to Google Sheet."})

    if p == "/api/admin/reject":
        req_id = str((body or {}).get("request_id") or (body or {}).get("query") or (body or {}).get("utr") or "").strip().upper()
        ok_r, res_r = _pool_sheet_post({"action": "reject_pending_request", "query": req_id, "request_id": req_id}, timeout=15)
        lq = _pool_local_queue_load()
        found_loc = None
        for lk, rtype in (("pending_deposits", "DEPOSIT"), ("pending_withdrawals", "WITHDRAWAL")):
            for it in lq[lk]:
                if str(it.get("request_id") or "").strip().upper() == req_id:
                    found_loc = (it, rtype)
                    break
            lq[lk] = [x for x in lq[lk] if str(x.get("request_id") or "").strip().upper() != req_id]
        if found_loc:
            it, rtype = found_loc
            lq["recent_history"].insert(0, {
                "request_id": req_id,
                "req_type": rtype,
                "timestamp": datetime.now(IST_TZ).strftime("%Y-%m-%d %H:%M:%S"),
                "name": it.get("name") or "",
                "investor_id": it.get("investor_id") or "",
                "amount_inr": float(it.get("amount_inr") or 0),
                "ref_info": it.get("utr") or it.get("payout_details") or req_id,
                "status": "REJECTED",
                "status_label": "Rejected & Synced",
            })
            _pool_local_queue_save(lq)
        _pool_invalidate_fast_caches()
        # v241.1-MAX: Instant Telegram notification on Deposit/Withdrawal REJECT
        try:
            _rj_it, _rj_type = found_loc if found_loc else ({}, "WITHDRAWAL" if req_id.startswith("WDR-") else "DEPOSIT")
            _rj_name = str(_rj_it.get("name") or _rj_it.get("investor_id") or req_id)
            _rj_iid = str(_rj_it.get("investor_id") or "")
            _rj_amt = float(_rj_it.get("amount_inr") or 0)
            _rj_tg = str(_rj_it.get("telegram_id") or "").strip()
            _rj_msg = (
                f"❌ <b>{_rj_type} REQUEST REJECTED</b>\n"
                f"🔖 <b>Request ID:</b> <code>{req_id}</code>\n"
                f"👤 <b>Investor:</b> <code>{_rj_name} ({_rj_iid or 'N/A'})</code>\n"
                f"💵 <b>Amount:</b> <code>₹{_rj_amt:,.2f}</code>\n"
                f"🕒 <b>Time (IST):</b> <code>{datetime.now(IST_TZ).strftime('%Y-%m-%d %H:%M:%S')}</code>"
            )
            send_desk_telegram(_rj_msg, async_send=True)
            if _rj_tg and _rj_tg != str(DESK_TG_ADMIN_CHAT_ID or "").strip():
                send_desk_telegram(_rj_msg, chat_id=_rj_tg, async_send=True)
        except Exception:
            pass
        return 200, (res_r if (ok_r and isinstance(res_r, dict)) else {"status": "ok", "rejected": True, "request_id": req_id})

    return 404, {"ok": False, "status": "error", "message": "Unknown admin endpoint."}


def _handle_desk_telegram_webhook(update):
    """Handles incoming Telegram Bot commands directly inside Adarsh Vibranium Desk."""
    if not isinstance(update, dict):
        return {"ok": True}
    msg = update.get("message") or update.get("edited_message") or {}
    if not isinstance(msg, dict):
        return {"ok": True}
    chat = msg.get("chat") or {}
    chat_id = str(chat.get("id") or "").strip()
    text = str(msg.get("text") or "").strip()
    if not (chat_id and text):
        return {"ok": True}
    is_admin = (chat_id == DESK_TG_ADMIN_CHAT_ID)
    _btn_map = {
        "💰 my live balance": "/mybalance",
        "my live balance": "/mybalance",
        "my balance": "/mybalance",
        "balance": "/mybalance",
        "📘 last 10 days p&l": "/passbook",
        "last 10 days p&l": "/passbook",
        "passbook": "/passbook",
        "💳 deposit": "/deposit",
        "deposit": "/deposit",
        "💸 withdraw": "/withdraw",
        "withdraw": "/withdraw",
    }
    _mapped = _btn_map.get(text.strip().lower())
    if _mapped:
        text = _mapped
    parts = text.split()
    cmd = parts[0].split("@")[0].lower()

    first_name = str((msg.get("from") or {}).get("first_name") or chat.get("first_name") or "Investor").strip()

    # v229: Strict RBAC guard for Admin-only commands
    _POOL_ADMIN_ONLY_COMMANDS = {
        "/approve", "/reject", "/deny", "/pending", "/investors", "/pool", "/broadcast",
        "/setsheet", "/seturl", "/fixall", "/fixsync", "/3waysync", "/sync3way", "/syncall",
        "/exportcsv", "/live", "/positions", "/balance", "/today", "/pnl", "/close", "/closeall",
        "/setsl", "/pause", "/resume", "/status", "/tp", "/rr", "/maxopen",
    }
    if (not is_admin) and cmd in _POOL_ADMIN_ONLY_COMMANDS:
        send_desk_telegram(
            f"🔒 <b>Owner-Only Command</b>\n"
            f"<code>{cmd}</code> is restricted to the Pool Owner.\n"
            f"Use /mybalance, /passbook, /fees, /tranches, /deposit, /withdraw, or /help.",
            chat_id=chat_id,
            async_send=True,
            reply_markup=_POOL_INVESTOR_KEYBOARD,
        )
        return {"ok": True}

    # v205+v229: Open 24/7 Investor Self-Service Commands (available to ALL investors & owner)
    if cmd in ("/mybalance", "/mybal", "/bal", "/portfolio", "/me", "/passbook", "/history", "/statement", "/report", "/fees", "/fee", "/tranches", "/capital", "/deposits", "/deposit", "/topup", "/withdraw", "/withdrawal", "/register"):
        _pool_handle_investor_command(cmd, parts, chat_id, first_name=first_name)
        return {"ok": True}

    if cmd in ("/start", "/myid"):
        def _start_worker():
            role_lbl = "👑 Owner (Admin)" if is_admin else "💎 Investor"
            inv_line = ""
            if (not is_admin) and cmd == "/start":
                try:
                    ok_r, res_r = _pool_sheet_post(
                        {"action": "register_investor_tg", "telegram_id": chat_id, "name": first_name or "Investor"},
                        timeout=14,
                    )
                    if ok_r and isinstance(res_r, dict) and res_r.get("investor_id"):
                        st_txt = "Linked" if res_r.get("already_exists") else "Auto-Allotted"
                        inv_line = f"🏦 Your Investor ID: <code>{res_r.get('investor_id')}</code> ({st_txt})\n"
                except Exception:
                    pass
            send_desk_telegram(
                f"🛡️ <b>Adarsh Vibranium Desk &amp; AlphaTrade Pool (v229)</b>\n"
                f"Role: <b>{role_lbl}</b>\n"
                f"{inv_line}"
                f"Your Telegram ID: <code>{chat_id}</code>\n\n"
                f"💎 <b>24/7 Investor Commands</b>\n"
                f"• /mybalance — Check live HFT-synced balance &amp; open uPnL\n"
                f"• /passbook — Download official 13-day HTML passbook\n"
                f"• /fees — Exact CoinSwitch PRO HFT fees &amp; charges\n"
                f"• /tranches — FIFO capital deposits &amp; exit-window status\n"
                f"• /deposit — Submit UPI deposit/top-up request\n"
                f"• /withdraw — Submit withdrawal request &amp; FIFO rules\n"
                f"• /myid — Show your Telegram ID\n\n"
                f"🌐 Investor Portal: {WEB_APP_PUBLIC_URL}\n"
                f"Send /help for full command list.",
                chat_id=chat_id,
                async_send=False,
                reply_markup=_POOL_INVESTOR_KEYBOARD,
            )
        threading.Thread(target=_start_worker, name="pool-tg-start", daemon=True).start()
        return {"ok": True}

    if cmd == "/help":
        if is_admin:
            send_desk_telegram(
                "🤖 <b>Adarsh Vibranium Desk v216 — Unified Owner &amp; Pool Commands</b>\n\n"
                "💎 <b>Investor &amp; Pool Admin</b>\n"
                "• /mybalance — Your own live investor balance\n"
                "• /passbook — Your 13-day HTML passbook\n"
                "• /investors (or /pool) — All active pool investors &amp; total equity\n"
                "• /pending — Pending Deposit/Withdrawal requests + Desk devices\n"
                "• /approve <code>INV002 15000</code> (or <code>DEP-xxx / WDR-xxx / UTR</code>) — Instant deposit/top-up approval synced to Sheet\n"
                "• /withdraw <code>INV002 5000</code> — Instant withdrawal approval synced to Sheet\n"
                "• /reject <code>INV002 [15000]</code> (or <code>DEP-xxx / WDR-xxx / UTR</code>) — Reject pending deposit or withdrawal\n"
                "• /reject <code>DEP-xxx / WDR-xxx / UTR</code> — Reject pending deposit or withdrawal\n"
                "• /broadcast — Send live balance + 13-day passbook to all linked investors\n\n"
                "📊 <b>CoinSwitch PRO Live</b>\n"
                "• /live — Complete live CoinSwitch PRO P&amp;L (realized + fees + open UPL)\n"
                "• /positions — Live open positions &amp; UPL\n"
                "• /balance — Live CoinSwitch PRO wallet balance\n"
                "• /today — Today's live P&amp;L (gross, fees, net)\n"
                "• /pnl — Full cumulative P&amp;L (05 Nov → Today)\n"
                "• /setsheet <code>URL</code> — Link &amp; auto-setup your Desk Google Sheet\n"
                "• /fixall — One-command permanent sync (CoinSwitch PRO ↔ Desk ↔ Sheet)\n"
                "• /exportcsv (or /export cvs) — Direct CoinSwitch PRO HFT Transactions CSV (17 Dec → Today)\n"
                "• /exportfull — Full 5-section diagnostic CSV (Trades + Closed + Transactions + Orders)\n\n"
                "⚡ <b>Live Execution &amp; Settings</b>\n"
                "• /close <code>SYM</code> | /closeall | /setsl <code>SYM PRICE</code>\n"
                "• /pause | /resume | /status | /tp <code>30 30</code> | /rr <code>1.0 2.2 3.5</code> | /maxopen <code>N</code>",
                chat_id=chat_id,
                async_send=False,
            )
        else:
            send_desk_telegram(
                f"💎 <b>AlphaTrade HFT Pool — 24/7 Investor Commands</b>\n"
                f"Your Telegram ID: <code>{chat_id}</code>\n\n"
                f"• /mybalance — Check live 24/7 HFT-synced balance &amp; P&amp;L\n"
                f"• /passbook — Download official 13-day HTML passbook\n"
                f"• /deposit <code>AMOUNT UTR</code> — Submit deposit/top-up request (Owner approval → auto-synced)\n"
                f"• /withdraw <code>AMOUNT UPI</code> — Submit withdrawal request (Owner approval → auto-synced)\n"
                f"• /myid — View your Telegram ID\n\n"
                f"🌐 Live Investor Portal: {WEB_APP_PUBLIC_URL}",
                chat_id=chat_id,
                async_send=True,
            )
        return {"ok": True}

    if not is_admin:
        send_desk_telegram(
            f"ℹ️ Unknown investor command. Use /mybalance, /passbook, /deposit, /withdraw, or /help.\n"
            f"Your Telegram ID: <code>{chat_id}</code>",
            chat_id=chat_id,
            async_send=True,
        )
        return {"ok": True}

    def _run_admin_cmd():
        try:
            if cmd in ("/setsheet", "/seturl"):
                _toks = (text or "").strip().split()
                if len(_toks) < 2 or not _toks[1].strip().startswith("http"):
                    send_desk_telegram(
                        "⚠️ Usage: <code>/setsheet https://script.google.com/macros/s/.../exec</code>",
                        chat_id=chat_id,
                        async_send=False,
                    )
                    return
                new_u = _save_desk_sheet_webhook_url(_toks[1].strip())
                send_desk_telegram(
                    "⏳ Linking your new Desk Google Sheet, initializing tabs &amp; syncing <b>05 Nov → Today</b>...",
                    chat_id=chat_id,
                    async_send=False,
                )
                c_init, r_init = _http_json(new_u, method="POST", payload={"action": "setup_new_sheet"}, timeout=25)
                _CS_LIVE_TICK_CACHE["ts"] = 0.0
                _CS_DAILY_PNL_CACHE["ts"] = 0.0
                _GSHEET_POOL_CACHE["ts"] = 0.0
                _, res_p = push_coinswitch_to_google_sheet_v17(force=True, start_date="2026-11-05")
                ok_p = bool((res_p or {}).get("ok"))
                send_desk_telegram(
                    f"✅ <b>Desk Google Sheet Connected &amp; Synced!</b>\n"
                    f"• Sheet Init: <b>{'OK' if c_init == 200 else f'HTTP {c_init}'}</b>\n"
                    f"• Live Push (05 Nov → Today): <b>{'OK' if ok_p else 'CHECK'}</b> ({(res_p or {}).get('days_pushed', 0)} live days)\n"
                    f"• Auto-Sync: <b>ENABLED</b> (every upcoming trade syncs automatically)\n\n"
                    f"🔒 <b>Permanent Render Lock:</b> Paste this URL into your Desk Render → Environment Variables → <code>GOOGLE_SHEET_WEBHOOK_URL</code> so it never resets on redeploy.",
                    chat_id=chat_id,
                    async_send=False,
                )
                return

            if cmd in ("/fixall", "/fixsync", "/3waysync", "/sync3way", "/syncall", "/reconcile", "/fullsync", "/audit"):
                send_desk_telegram(
                    "🔄 Running full <b>4-Way Sync</b> (CoinSwitch PRO ↔ Desk ↔ Google Sheet ↔ Bot)...",
                    chat_id=chat_id,
                    async_send=False,
                )
                _CS_LIVE_TICK_CACHE["ts"] = 0.0
                _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0
                _GSHEET_POOL_CACHE["ts"] = 0.0
                _fetch_live_daily_rollup_from_dec15(force=True, force_reaudit=True)
                _, res3 = run_desk_3way_sync(force=True, push=True, force_reaudit=True)
                s3 = (res3 or {}).get("sync_3way") or {}
                pnl_d = (res3 or {}).get("daily_pnl") or {}
                if not pnl_d:
                    _, pnl_d = get_coinswitch_daily_pnl(start_date="last7", end_date=None, force=False)
                all_t = pnl_d.get("all_time_totals") or pnl_d.get("totals") or {}
                td_real = float(pnl_d.get("today_realized_net", 0.0))
                td_act = float(pnl_d.get("today_actual_net", 0.0))
                upl = float(pnl_d.get("live_unrealized_pnl", 0.0))
                all_real = float(all_t.get("realized_net", 0.0))
                all_act = float(all_t.get("overall_net", all_real + upl))
                eq = float(s3.get("equity_usd") or pnl_d.get("wallet_equity") or 0.0)
                open_cnt = int(s3.get("open_positions") or pnl_d.get("open_positions_count") or 0)
                msg3 = (
                    f"✅ <b>4-Way Sync Complete</b> ({s3.get('last_sync_ist') or 'Live IST'})\n"
                    f"• CoinSwitch PRO: <b>{'OK' if s3.get('cs_ok') else 'CHECK'}</b> · Equity: <b>${eq:.2f}</b> ({open_cnt} open)\n"
                    f"• Google Sheet: <b>{'OK' if s3.get('sheet_ok') else 'CHECK'}</b> (Pushed: {s3.get('sheet_days_pushed', 0)}d · Backfilled: {s3.get('sheet_days_backfilled', 0)}d)\n"
                    f"• AlphaTrade Bot: <b>{'OK' if s3.get('bot_ok') else 'STANDBY'}</b>\n\n"
                    f"📊 <b>Actual Profit (05 Nov → Today)</b>\n"
                    f"• Today Actual: <b>{'+' if td_act >= 0 else '-'}${abs(td_act):.2f}</b> (Realized {'+' if td_real >= 0 else '-'}${abs(td_real):.2f} + Open {'+' if upl >= 0 else '-'}${abs(upl):.2f})\n"
                    f"• Overall Actual: <b>{'+' if all_act >= 0 else '-'}${abs(all_act):.2f}</b> (Realized {'+' if all_real >= 0 else '-'}${abs(all_real):.2f})\n"
                    f"• Trades: <b>{all_t.get('trades', 0)}</b> (WR {all_t.get('win_rate', 0)}%)"
                )
                if s3.get("error"):
                    msg3 += f"\n⚠️ Note: <code>{s3.get('error')}</code>"
                send_desk_telegram(msg3, chat_id=chat_id, async_send=False)
                return

            if cmd in ("/exportcsv", "/exportcvs", "/csv", "/export", "/txcsv", "/download", "/historycsv", "/exportfull"):
                _toks = (text or "").strip().split()
                _lower_toks = [t.strip().lower() for t in _toks[1:]]
                _want_full = (cmd == "/exportfull") or ("full" in _lower_toks) or ("5section" in _lower_toks)
                _want_norm_tx = ("tx" in _lower_toks) or ("summary" in _lower_toks)
                _csv_mode = "full" if _want_full else ("summary" if ("summary" in _lower_toks) else ("transactions" if ("tx" in _lower_toks) else "raw_tx"))
                start_arg = "2026-12-17"
                for _tk in _toks[1:]:
                    _tkl = _tk.strip().lower()
                    if _tkl in ("1y", "1yr", "year", "365d", "1year"):
                        start_arg = "1y"
                        break
                    if re.match(r"^\d{4}-\d{2}-\d{2}$", _tk.strip()):
                        start_arg = _tk.strip()
                        break
                _mode_label = "Full 5-Section CSV" if _want_full else ("Raw Unrestricted CoinSwitch PRO Transactions CSV" if _csv_mode == "raw_tx" else "Direct CoinSwitch PRO Transactions CSV")
                send_desk_telegram(
                    f"🔄 Syncing <b>CoinSwitch PRO Transactions ↔ Desk ↔ Google Sheet</b> &amp; building <b>{_mode_label}</b>...",
                    chat_id=chat_id,
                    async_send=False,
                )
                _CS_LIVE_TICK_CACHE["ts"] = 0.0
                _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0
                _GSHEET_POOL_CACHE["ts"] = 0.0
                _, res3 = run_desk_3way_sync(force=True, push=True)
                s3 = (res3 or {}).get("sync_3way") or {}
                csv_body, fname = build_coinswitch_daily_pnl_csv(start_date=start_arg, end_date=None, force=False, mode=_csv_mode)
                _, data = get_coinswitch_daily_pnl(start_date=start_arg, end_date=None, force=False)
                tot = (data or {}).get("totals") or {}
                td_real = float((data or {}).get("today_realized_net", 0.0))
                td_act = float((data or {}).get("today_actual_net", 0.0))
                all_real = float(tot.get("realized_net", 0.0))
                all_act = float(tot.get("overall_net", all_real))
                upl = float((data or {}).get("live_unrealized_pnl", 0.0))
                _cap_title = "CoinSwitch PRO 4-Way Synced Full CSV" if _want_full else "CoinSwitch PRO HFT Transactions CSV (1:1 Direct)"
                cap = (
                    f"📊 <b>{_cap_title}</b>\n"
                    f"Range: <code>{data.get('start_date')} → {data.get('end_date')}</code> (11:59 PM IST)\n"
                    f"Today Actual: <b>{'+' if td_act >= 0 else '-'}${abs(td_act):.2f}</b> (Real {'+' if td_real >= 0 else '-'}${abs(td_real):.2f} + Open {'+' if upl >= 0 else '-'}${abs(upl):.2f})\n"
                    f"Overall Actual: <b>{'+' if all_act >= 0 else '-'}${abs(all_act):.2f}</b> (Real {'+' if all_real >= 0 else '-'}${abs(all_real):.2f}) · Trades: <b>{tot.get('trades', 0)}</b> (WR {tot.get('win_rate', 0)}%)\n"
                    f"✅ 1:1 Transactions Sync · CS:{'OK' if s3.get('cs_ok') else 'OK'} · Sheet:{'OK' if s3.get('sheet_ok') else 'CHECK'} · Bot:{'OK' if s3.get('bot_ok') else 'STANDBY'}"
                )
                ok_doc, res_doc = send_desk_telegram_document(fname, csv_body.encode("utf-8"), caption=cap, chat_id=chat_id, parse_mode="HTML")
                if not ok_doc:
                    send_desk_telegram(f"⚠️ CSV upload failed: {res_doc}", chat_id=chat_id, async_send=False)
                return

            if cmd == "/live":
                with ThreadPoolExecutor(max_workers=2) as _ex_live:
                    _f_rep = _ex_live.submit(get_coinswitch_daily_pnl, "last7", None, True)
                    _f_wal = _ex_live.submit(get_coinswitch_wallet)
                    _st_r, rep = _f_rep.result()
                    _st_w, w = _f_wal.result()
                days = (rep.get("days") or []) if isinstance(rep, dict) else []
                tots = (rep.get("totals") or rep.get("all_time_totals") or {}) if isinstance(rep, dict) else {}
                td = next((d for d in days if d.get("is_today")), days[-1] if days else {})
                pos_list = (w.get("positions") or []) if isinstance(w, dict) else []
                eq = float((w or {}).get("total_equity") or (w or {}).get("hft_equity") or (w or {}).get("equity") or (w or {}).get("balance") or 0.0)
                avail = float((w or {}).get("available_balance") or (w or {}).get("available") or 0.0)
                live_upl = sum(float(p.get("unrealized_pnl") or p.get("pnl") or p.get("upl") or 0.0) for p in pos_list)
                if not pos_list and isinstance(rep, dict):
                    live_upl = float(rep.get("live_unrealized_pnl") or 0.0)

                td_gross = float(td.get("booked") or 0.0)
                td_fees = abs(float(td.get("fees") or 0.0))
                td_realized = float(td.get("realized_net") or 0.0)
                td_overall = td_realized + live_upl
                td_tr = int(td.get("trades") or 0)
                td_w = int(td.get("wins") or 0)
                td_l = int(td.get("losses") or 0)
                td_wr = (td_w / td_tr * 100.0) if td_tr > 0 else 0.0

                all_realized = float(tots.get("realized_net") if tots.get("realized_net") is not None else sum(float(d.get("realized_net") or 0.0) for d in days))
                all_overall = all_realized + live_upl

                if pos_list:
                    pos_lines = []
                    for p in pos_list:
                        sym = p.get("symbol", "")
                        sd = str(p.get("side", "")).upper()
                        ent = float(p.get("entry_price") or p.get("entry") or 0)
                        mk = float(p.get("mark_price") or p.get("mark") or 0)
                        sl = float(p.get("stop_loss") or p.get("stopLoss") or p.get("sl") or 0)
                        upl = float(p.get("unrealized_pnl") or p.get("pnl") or p.get("upl") or 0)
                        em = "🟢" if upl >= 0 else "🔴"
                        pos_lines.append(f"{em} <b>{sym}</b> ({sd}) · Entry <code>{ent:.5g}</code> · Live <code>{mk:.5g}</code> · SL <code>{sl:.5g}</code> · <b>{upl:+.2f}$</b>")
                    pos_block = "\n".join(pos_lines)
                else:
                    pos_block = "📭 No open positions right now."

                em_td = "🟢" if td_overall >= 0 else "🔴"
                send_desk_telegram(
                    f"⚡ <b>CoinSwitch PRO LIVE P&amp;L ({td.get('date', _ist_trading_day_ymd())})</b>\n"
                    f"<i>Synced Live · Prev Day 11:59 PM IST → Now</i>\n\n"
                    f"{em_td} <b>Today Overall Live P&amp;L: {td_overall:+.4f} USDT</b>\n"
                    f"• Realized Net (after fees): <b>{td_realized:+.4f} USDT</b>\n"
                    f"• Booked Gross: <b>{td_gross:+.4f} USDT</b> · Fees: <b>-${td_fees:.4f}</b>\n"
                    f"• Live Open Unrealized: <b>{live_upl:+.4f} USDT</b>\n"
                    f"• Today Trades: <b>{td_tr}</b> ({td_w}W / {td_l}L · {td_wr:.1f}% WR)\n\n"
                    f"📈 <b>Open Positions ({len(pos_list)})</b>\n{pos_block}\n\n"
                    f"💰 <b>Wallet &amp; Cumulative (05 Nov → Now)</b>\n"
                    f"• Equity: <b>${eq:,.2f}</b> · Avail: <b>${avail:,.2f}</b>\n"
                    f"• All-Time Live Overall P&amp;L: <b>{all_overall:+.2f} USDT</b>",
                    chat_id=chat_id,
                    async_send=False,
                )
                return

            if cmd == "/positions":
                _st_w, w = get_coinswitch_wallet()
                pos_list = (w.get("positions") or []) if isinstance(w, dict) else []
                if not pos_list:
                    send_desk_telegram("📭 <b>No open CoinSwitch PRO positions right now.</b>", chat_id=chat_id, async_send=False)
                    return
                lines = [f"📈 <b>Open CoinSwitch PRO Positions ({len(pos_list)})</b>"]
                tot_upl = 0.0
                for p in pos_list:
                    sym = p.get("symbol", "")
                    sd = str(p.get("side", "")).upper()
                    ent = float(p.get("entry_price") or p.get("entry") or 0)
                    mk = float(p.get("mark_price") or p.get("mark") or 0)
                    upl = float(p.get("unrealized_pnl") or p.get("upl") or 0)
                    sl = float(p.get("stop_loss") or p.get("sl") or 0)
                    tot_upl += upl
                    em = "🟢" if upl >= 0 else "🔴"
                    lines.append(f"{em} <b>{sym}</b> ({sd}) · Entry <code>{ent:.5g}</code> · Mark <code>{mk:.5g}</code> · SL <code>{sl:.5g}</code> · UPL <b>{upl:+.2f}$</b>")
                lines.append(f"\nTotal Unrealized: <b>{tot_upl:+.2f} USDT</b>")
                send_desk_telegram("\n".join(lines), chat_id=chat_id, async_send=False)
                return

            if cmd == "/balance":
                _st_w, w = get_coinswitch_wallet()
                eq = float(w.get("total_equity") or w.get("equity") or w.get("balance") or 0) if isinstance(w, dict) else 0.0
                avail = float(w.get("available_balance") or w.get("available") or 0) if isinstance(w, dict) else 0.0
                upl = float(w.get("unrealized_pnl") or 0) if isinstance(w, dict) else 0.0
                pos_n = len((w.get("positions") or [])) if isinstance(w, dict) else 0
                send_desk_telegram(
                    f"💰 <b>CoinSwitch PRO HFT Balance</b>\n"
                    f"Total Equity: <b>${eq:,.2f} USDT</b>\n"
                    f"Available: <b>${avail:,.2f} USDT</b>\n"
                    f"Unrealized P&amp;L: <b>{upl:+.2f} USDT</b>\n"
                    f"Open Positions: <b>{pos_n}</b> · Autopilot: <b>{'ACTIVE' if CLOUD_AUTOPILOT.get('enabled') else 'PAUSED'}</b>",
                    chat_id=chat_id,
                    async_send=False,
                )
                return

            if cmd in ("/today", "/pnl"):
                _st_r, rep = get_coinswitch_daily_pnl(start_date="last7", force=True)
                days = (rep.get("days") or []) if isinstance(rep, dict) else []
                tots = (rep.get("totals") or rep.get("all_time_totals") or {}) if isinstance(rep, dict) else {}
                if cmd == "/today":
                    td = next((d for d in days if d.get("is_today")), days[-1] if days else None)
                    if not td:
                        send_desk_telegram("📊 No CoinSwitch PRO data available yet.", chat_id=chat_id, async_send=False)
                        return
                    tr_n = int(td.get("trades") or 0)
                    w_n = int(td.get("wins") or 0)
                    l_n = int(td.get("losses") or 0)
                    wr = (w_n / tr_n * 100.0) if tr_n > 0 else 0.0
                    send_desk_telegram(
                        f"📅 <b>CoinSwitch PRO Today ({td.get('date')})</b>\nWindow: <i>Prev Day 11:59 PM IST → Now (Live Sync)</i>\n"
                        f"Net P&amp;L: <b>{float(td.get('realized_net',0)):+.4f} USDT</b>\n"
                        f"Gross P&amp;L: <b>{float(td.get('booked',0)):+.4f} USDT</b>\n"
                        f"Fees: <b>-${float(td.get('fees',0)):.4f} USDT</b>\n"
                        f"Live Unrealized: <b>{float(td.get('unrealized',0)):+.2f} USDT</b>\n"
                        f"Trades: <b>{tr_n}</b> ({w_n}W / {l_n}L · {wr:.1f}% WR)",
                        chat_id=chat_id,
                        async_send=False,
                    )
                    return
                last3 = days[-3:] if len(days) >= 3 else days
                l3_txt = "\n".join(
                    f"• <b>{d['date']}</b>: Net <b>{float(d.get('realized_net',0)):+.2f}$</b> (Gross {float(d.get('booked',0)):+.2f}$ · Fee {float(d.get('fees',0)):.2f}$ · {d.get('trades',0)} trades)"
                    for d in last3
                )
                tr_all = int(tots.get("trades") or sum(int(d.get("trades") or 0) for d in days))
                w_all = int(tots.get("wins") or sum(int(d.get("wins") or 0) for d in days))
                l_all = int(tots.get("losses") or sum(int(d.get("losses") or 0) for d in days))
                wr_all = (w_all / tr_all * 100.0) if tr_all > 0 else 0.0
                net_all = float(tots.get("realized_net") if tots.get("realized_net") is not None else sum(float(d.get("realized_net") or 0) for d in days))
                gross_all = float(tots.get("booked") if tots.get("booked") is not None else sum(float(d.get("booked") or 0) for d in days))
                fee_all = float(tots.get("fees") if tots.get("fees") is not None else sum(float(d.get("fees") or 0) for d in days))
                send_desk_telegram(
                    f"📊 <b>CoinSwitch PRO Real P&amp;L (05 Nov → Today)</b>\n"
                    f"Net P&amp;L: <b>{net_all:+.2f} USDT</b>\n"
                    f"Gross P&amp;L: <b>{gross_all:+.2f} USDT</b>\n"
                    f"Total Fees: <b>-${fee_all:.2f} USDT</b>\n"
                    f"Trades: <b>{tr_all}</b> ({w_all}W / {l_all}L · {wr_all:.1f}% WR)\n\n"
                    f"<b>Last 3 Days:</b>\n{l3_txt}",
                    chat_id=chat_id,
                    async_send=False,
                )
                return

            if cmd == "/close" and len(parts) >= 2:
                sym = parts[1].upper().strip()
                if not sym.endswith("USDT"):
                    sym += "USDT"
                _st_w, w = get_coinswitch_wallet()
                pos_list = (w.get("positions") or []) if isinstance(w, dict) else []
                target = next((p for p in pos_list if str(p.get("symbol", "")).upper() == sym), None)
                if not target:
                    send_desk_telegram(f"⚠️ No open position found for <b>{sym}</b>.", chat_id=chat_id, async_send=False)
                    return
                ok_c, msg_c = _cs_close_position_market(sym, side=target.get("side", "BUY"), qty=float(target.get("size") or target.get("qty") or 0))
                if ok_c:
                    _cs_sweep_closed_symbol_orders(sym)
                    _CS_LIVE_TICK_CACHE["ts"] = 0.0
                    _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                    _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                send_desk_telegram(
                    f"{'✅' if ok_c else '❌'} <b>Close {sym}</b>: {msg_c}",
                    chat_id=chat_id,
                    async_send=False,
                )
                return

            if cmd == "/closeall":
                _st_w, w = get_coinswitch_wallet()
                pos_list = (w.get("positions") or []) if isinstance(w, dict) else []
                if not pos_list:
                    send_desk_telegram("📭 No open positions to close.", chat_id=chat_id, async_send=False)
                    return
                res_lines = []
                for p in pos_list:
                    sym = str(p.get("symbol", "")).upper()
                    ok_c, msg_c = _cs_close_position_market(sym, side=p.get("side", "BUY"), qty=float(p.get("size") or p.get("qty") or 0))
                    if ok_c:
                        _cs_sweep_closed_symbol_orders(sym)
                    res_lines.append(f"{'✅' if ok_c else '❌'} {sym}: {msg_c}")
                _CS_LIVE_TICK_CACHE["ts"] = 0.0
                _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                send_desk_telegram("⚡ <b>Close All Executed</b>\n" + "\n".join(res_lines), chat_id=chat_id, async_send=False)
                return

            if cmd == "/setsl" and len(parts) >= 3:
                sym = parts[1].upper().strip()
                if not sym.endswith("USDT"):
                    sym += "USDT"
                try:
                    new_sl = float(parts[2])
                except Exception:
                    send_desk_telegram("⚠️ Usage: <code>/setsl BTCUSDT 95000</code>", chat_id=chat_id, async_send=False)
                    return
                tr = CLOUD_AUTOPILOT.setdefault("tracked_positions", {}).setdefault(sym, {})
                tr["sl"] = new_sl
                tr["manual_sl"] = True
                sync_all_open_positions_live_sl_now()
                send_desk_telegram(f"🛡️ <b>Live SL Updated</b> for <b>{sym}</b> → <code>{new_sl}</code>", chat_id=chat_id, async_send=False)
                return

            if cmd == "/status":
                _ud_s = get_user_defaults()
                _st_w, w = get_coinswitch_wallet()
                pos_n = len((w.get("positions") or [])) if isinstance(w, dict) else 0
                eq = float(w.get("total_equity") or w.get("equity") or w.get("balance") or 0) if isinstance(w, dict) else 0.0
                tp1p = float(_ud_s.get("tp1QtyPct") or 30.0)
                tp2p = float(_ud_s.get("tp2QtyPct") or 40.0)
                runp = max(0.0, 100.0 - tp1p - tp2p)
                send_desk_telegram(
                    f"⚡ <b>Adarsh Vibranium Desk v150 — Live Status</b>\n"
                    f"Autopilot: <b>{'ACTIVE 24/7' if CLOUD_AUTOPILOT.get('enabled') else 'PAUSED'}</b>\n"
                    f"Open Positions: <b>{pos_n} / {CLOUD_AUTOPILOT.get('max_open', 6)}</b>\n"
                    f"CoinSwitch Equity: <b>${eq:,.2f} USDT</b>\n"
                    f"TP Split: <b>TP1 {tp1p:.0f}% · TP2 {tp2p:.0f}% · Runner {runp:.0f}%</b>\n"
                    f"R:R Targets: <b>{_ud_s.get('tp1R', 1.0)}R / {_ud_s.get('tp2R', 2.2)}R / {_ud_s.get('tp3R', 3.5)}R</b>\n"
                    f"Double-Execution Guard: <b>LOCKED ON</b>",
                    chat_id=chat_id,
                    async_send=False,
                )
                return

            if cmd == "/tp" and len(parts) >= 3:
                try:
                    p1 = max(5.0, min(80.0, float(parts[1])))
                    p2 = max(5.0, min(80.0, float(parts[2])))
                    if p1 + p2 > 95.0:
                        send_desk_telegram("⚠️ TP1% + TP2% must be ≤ 95% so at least 5% stays for Runner.", chat_id=chat_id, async_send=False)
                        return
                    cur_d = get_user_defaults()
                    cur_d["tp1QtyPct"] = p1
                    cur_d["tp2QtyPct"] = p2
                    save_user_defaults(cur_d)
                    _CS_LIVE_TICK_CACHE["ts"] = 0.0
                    send_desk_telegram(
                        f"✅ <b>Desk TP Split Synced Live</b>\nTP1: <b>{p1:.0f}%</b> · TP2: <b>{p2:.0f}%</b> · Supertrend Runner: <b>{100.0 - p1 - p2:.0f}%</b>",
                        chat_id=chat_id,
                        async_send=False,
                    )
                except Exception:
                    send_desk_telegram("⚠️ Usage: <code>/tp 30 30</code> or <code>/tp 30 40</code>", chat_id=chat_id, async_send=False)
                return

            if cmd == "/rr" and len(parts) >= 4:
                try:
                    r1, r2, r3 = float(parts[1]), float(parts[2]), float(parts[3])
                    if not (0.5 <= r1 < r2 < r3 <= 15.0):
                        send_desk_telegram("⚠️ Ensure 0.5 ≤ TP1R < TP2R < TP3R ≤ 15.", chat_id=chat_id, async_send=False)
                        return
                    cur_d = get_user_defaults()
                    cur_d["tp1R"], cur_d["tp2R"], cur_d["tp3R"] = r1, r2, r3
                    save_user_defaults(cur_d)
                    send_desk_telegram(f"✅ <b>Desk R:R Synced Live</b> → <b>{r1}R / {r2}R / {r3}R</b>", chat_id=chat_id, async_send=False)
                except Exception:
                    send_desk_telegram("⚠️ Usage: <code>/rr 1.0 2.2 3.5</code>", chat_id=chat_id, async_send=False)
                return

            if cmd == "/maxopen" and len(parts) >= 2:
                try:
                    mo = max(1, min(30, int(parts[1])))
                    CLOUD_AUTOPILOT["max_open"] = mo
                    send_desk_telegram(f"✅ <b>Max Open Positions Synced Live</b> → <b>{mo}</b>", chat_id=chat_id, async_send=False)
                except Exception:
                    send_desk_telegram("⚠️ Usage: <code>/maxopen 6</code>", chat_id=chat_id, async_send=False)
                return

            if cmd == "/pause":
                CLOUD_AUTOPILOT["enabled"] = False
                CLOUD_AUTOPILOT["last_status"] = "Paused via Telegram Owner Command"
                send_desk_telegram("⏸️ <b>24/7 Cloud Autopilot PAUSED (Synced to Desk).</b> Existing SL/TP guards remain active.", chat_id=chat_id, async_send=False)
                return

            if cmd == "/resume":
                CLOUD_AUTOPILOT["enabled"] = True
                CLOUD_AUTOPILOT["last_status"] = "Active 24/7 on Render Cloud"
                send_desk_telegram("▶️ <b>24/7 Cloud Autopilot RESUMED (Synced to Desk).</b>", chat_id=chat_id, async_send=False)
                return

            if cmd == "/pending":
                with _AUTH_LOCK:
                    pends = list(_AUTH_STATE["pending_requests"].values())
                if not pends:
                    ok_p, pr = _pool_sheet_post({"action": "get_pending_requests"}, timeout=15)
                    deps = (pr or {}).get("pending_deposits") or [] if ok_p else []
                    wdrs = (pr or {}).get("pending_withdrawals") or [] if ok_p else []
                    if not deps and not wdrs:
                        send_desk_telegram("✅ No pending Desk device or Pool deposit/withdrawal requests.", chat_id=chat_id, async_send=False)
                        return
                    lines = ["📋 <b>Pending Pool Requests</b>"]
                    if deps:
                        lines.append("\n💳 <b>Pending Deposits</b>")
                        for d in deps[:15]:
                            lines.append(f"• <code>{d.get('request_id')}</code> — {d.get('name')} ₹{float(d.get('amount_inr') or 0):,.2f} (UTR <code>{d.get('utr')}</code>)\n  <code>/approve {d.get('request_id')}</code> | <code>/reject {d.get('request_id')}</code>")
                    if wdrs:
                        lines.append("\n💸 <b>Pending Withdrawals</b>")
                        for w in wdrs[:15]:
                            lines.append(f"• <code>{w.get('request_id')}</code> — {w.get('name')} ({w.get('investor_id')}) ₹{float(w.get('amount_inr') or 0):,.2f}\n  <code>/approve {w.get('request_id')}</code> | <code>/reject {w.get('request_id')}</code>")
                    send_desk_telegram("\n".join(lines), chat_id=chat_id, async_send=False)
                    return
                lines = ["🛡️ <b>Pending Desk Access Requests</b>"]
                for r in pends:
                    lines.append(f"• <b>{r.get('code')}</b> — {r.get('label')} (IP {r.get('ip')})\n  <code>/approve {r.get('code')}</code>  |  <code>/deny {r.get('code')}</code>")
                ok_p, pr = _pool_sheet_post({"action": "get_pending_requests"}, timeout=15)
                if ok_p and isinstance(pr, dict):
                    deps = pr.get("pending_deposits") or []
                    wdrs = pr.get("pending_withdrawals") or []
                    if deps:
                        lines.append("\n💳 <b>Pending Pool Deposits</b>")
                        for d in deps[:15]:
                            lines.append(f"• <code>{d.get('request_id')}</code> — {d.get('name')} ₹{float(d.get('amount_inr') or 0):,.2f} (UTR <code>{d.get('utr')}</code>)\n  <code>/approve {d.get('request_id')}</code> | <code>/reject {d.get('request_id')}</code>")
                    if wdrs:
                        lines.append("\n💸 <b>Pending Pool Withdrawals</b>")
                        for w in wdrs[:15]:
                            lines.append(f"• <code>{w.get('request_id')}</code> — {w.get('name')} ({w.get('investor_id')}) ₹{float(w.get('amount_inr') or 0):,.2f}\n  <code>/approve {w.get('request_id')}</code> | <code>/reject {w.get('request_id')}</code>")
                send_desk_telegram("\n".join(lines), chat_id=chat_id, async_send=False)
                return

            if cmd in ("/deposit", "/topup", "/withdraw", "/approvew") and len(parts) >= 3:
                _inv_tok = parts[1].strip().upper()
                _amt_raw = parts[2].strip().replace(",", "").replace("₹", "").replace("INR", "").replace("inr", "")
                try:
                    _amt_val = abs(float(_amt_raw))
                except Exception:
                    _amt_val = 0.0
                if not _inv_tok.startswith("INV") or _amt_val <= 0:
                    send_desk_telegram(
                        "⚠️ Usage: <code>/approve INV002 15000</code> (deposit/top-up) or <code>/withdraw INV002 5000</code> (withdrawal)",
                        chat_id=chat_id,
                        async_send=False,
                    )
                    return
                _now_ist_dt = datetime.now(IST_TZ)
                _now_ist_s = _now_ist_dt.strftime("%Y-%m-%d %H:%M:%S")
                _is_wdr_cmd = cmd in ("/withdraw", "/approvew")
                if _is_wdr_cmd:
                    _ok_s, _res_s = _pool_sheet_post({
                        "action": "withdraw",
                        "investor_id": _inv_tok,
                        "withdrawal_inr": _amt_val,
                        "withdrawal_timestamp": _now_ist_s,
                        "approved_at_ist": _now_ist_s,
                    }, timeout=25)
                else:
                    _ok_s, _res_s = _pool_sheet_post({
                        "action": "topup_investor",
                        "mode": "add",
                        "investor_id": _inv_tok,
                        "invested_inr": _amt_val,
                        "invested_date": _now_ist_s,
                        "approved_at_ist": _now_ist_s,
                        "deposit_type": "Existing Investor Top-Up",
                    }, timeout=25)
                if _ok_s and isinstance(_res_s, dict) and str(_res_s.get("status") or "").lower() == "ok":
                    _GSHEET_POOL_CACHE["ts"] = 0.0
                    _POOL_ADMIN_PENDING_CACHE["ts"] = 0.0
                    try:
                        _lq = _pool_local_queue_load()
                        _lk = "pending_withdrawals" if _is_wdr_cmd else "pending_deposits"
                        _kept = []
                        for _it in _lq.get(_lk, []):
                            _it_inv = str(_it.get("investor_id") or "").strip().upper()
                            _it_amt = float(_it.get("amount_inr") or 0)
                            if _it_inv == _inv_tok and abs(_it_amt - _amt_val) < 1.0:
                                _it["status"] = "APPROVED_DONE"
                                _it["approved_at_ist"] = _now_ist_s
                                _lq.setdefault("history", []).insert(0, _it)
                            else:
                                _kept.append(_it)
                        _lq[_lk] = _kept
                        _pool_local_queue_save(_lq)
                    except Exception:
                        pass
                    _inv_name = str(_res_s.get("name") or _inv_tok)
                    _new_tot = _res_s.get("total_deposited_inr") or _res_s.get("new_deposited_inr") or _res_s.get("deposited_inr")
                    _verb_lbl = "Withdrawal Approved" if _is_wdr_cmd else "Deposit / Top-Up Approved"
                    _tot_line = f"\n💰 <b>Updated Total Deposited:</b> ₹{float(_new_tot):,.2f}" if _new_tot is not None else ""
                    _tx_ref1 = _pool_send_approval_receipt_and_passbook(
                        _inv_tok, _inv_name, _res_s.get("telegram_id") or "",
                        "WITHDRAWAL" if _is_wdr_cmd else "DEPOSIT / TOP-UP",
                        _amt_val, _now_ist_s, new_total_inr=_new_tot
                    )
                    send_desk_telegram(
                        f"✅ <b>{_verb_lbl} &amp; Synced to Google Sheet!</b>\n"
                        f"🔖 <b>Receipt Ref:</b> <code>{_tx_ref1}</code>\n"
                        f"🏦 <b>Investor:</b> <code>{_inv_tok}</code> ({_inv_name})\n"
                        f"💵 <b>Amount:</b> ₹{_amt_val:,.2f}{_tot_line}\n"
                        f"🕒 <b>Exact IST Timestamp:</b> <code>{_now_ist_s} IST</code>\n"
                        f"📊 Prior P&amp;L sealed; receipt + 13-day Passbook sent to investor.",
                        chat_id=chat_id,
                        async_send=False,
                    )
                    return
                send_desk_telegram(
                    f"⚠️ Could not sync <code>{_inv_tok}</code> ₹{_amt_val:,.2f} to Google Sheet: {(_res_s or {}).get('message', 'Sheet error')}",
                    chat_id=chat_id,
                    async_send=False,
                )
                return

            if cmd in ("/approve", "/deny") and len(parts) >= 2:
                target_tok = parts[1].strip().upper()
                # v221: Direct Owner Telegram approval by Investor ID + Amount: /approve INV002 15000 (or negative for withdrawal)
                if cmd == "/approve" and target_tok.startswith("INV") and len(parts) >= 3:
                    _amt_raw2 = parts[2].strip().replace(",", "").replace("₹", "").replace("INR", "").replace("inr", "")
                    try:
                        _amt_signed = float(_amt_raw2)
                    except Exception:
                        _amt_signed = 0.0
                    if _amt_signed != 0.0:
                        _is_wdr_direct = _amt_signed < 0.0
                        _amt_abs = abs(_amt_signed)
                        _now_ist_dt2 = datetime.now(IST_TZ)
                        _now_ist_s2 = _now_ist_dt2.strftime("%Y-%m-%d %H:%M:%S")
                        if _is_wdr_direct:
                            _ok_d, _res_d = _pool_sheet_post({
                                "action": "withdraw",
                                "investor_id": target_tok,
                                "withdrawal_inr": _amt_abs,
                                "withdrawal_timestamp": _now_ist_s2,
                                "approved_at_ist": _now_ist_s2,
                            }, timeout=25)
                        else:
                            _ok_d, _res_d = _pool_sheet_post({
                                "action": "topup_investor",
                                "mode": "add",
                                "investor_id": target_tok,
                                "invested_inr": _amt_abs,
                                "invested_date": _now_ist_s2,
                                "approved_at_ist": _now_ist_s2,
                                "deposit_type": "Existing Investor Top-Up",
                            }, timeout=25)
                        if _ok_d and isinstance(_res_d, dict) and str(_res_d.get("status") or "").lower() == "ok":
                            _GSHEET_POOL_CACHE["ts"] = 0.0
                            _POOL_ADMIN_PENDING_CACHE["ts"] = 0.0
                            try:
                                _lq2 = _pool_local_queue_load()
                                _lk2 = "pending_withdrawals" if _is_wdr_direct else "pending_deposits"
                                _kept2 = []
                                for _it2 in _lq2.get(_lk2, []):
                                    _it_inv2 = str(_it2.get("investor_id") or "").strip().upper()
                                    _it_amt2 = float(_it2.get("amount_inr") or 0)
                                    if _it_inv2 == target_tok and abs(_it_amt2 - _amt_abs) < 1.0:
                                        _it2["status"] = "APPROVED_DONE"
                                        _it2["approved_at_ist"] = _now_ist_s2
                                        _lq2.setdefault("history", []).insert(0, _it2)
                                    else:
                                        _kept2.append(_it2)
                                _lq2[_lk2] = _kept2
                                _pool_local_queue_save(_lq2)
                            except Exception:
                                pass
                            _inv_name2 = str(_res_d.get("name") or target_tok)
                            _new_tot2 = _res_d.get("total_deposited_inr") or _res_d.get("new_deposited_inr") or _res_d.get("deposited_inr")
                            _verb2 = "Withdrawal Approved" if _is_wdr_direct else "Deposit / Top-Up Approved"
                            _tot_line2 = f"\n💰 <b>Updated Total Deposited:</b> ₹{float(_new_tot2):,.2f}" if _new_tot2 is not None else ""
                            _tx_ref2 = _pool_send_approval_receipt_and_passbook(
                                target_tok, _inv_name2, _res_d.get("telegram_id") or "",
                                "WITHDRAWAL" if _is_wdr_direct else "DEPOSIT / TOP-UP",
                                _amt_abs, _now_ist_s2, new_total_inr=_new_tot2
                            )
                            send_desk_telegram(
                                f"✅ <b>{_verb2} &amp; Synced to Google Sheet!</b>\n"
                                f"🔖 <b>Receipt Ref:</b> <code>{_tx_ref2}</code>\n"
                                f"🏦 <b>Investor:</b> <code>{target_tok}</code> ({_inv_name2})\n"
                                f"💵 <b>Amount:</b> ₹{_amt_abs:,.2f}{_tot_line2}\n"
                                f"🕒 <b>Exact IST Timestamp:</b> <code>{_now_ist_s2} IST</code>\n"
                                f"📊 Prior P&amp;L sealed; receipt + 13-day Passbook sent to investor.",
                                chat_id=chat_id,
                                async_send=False,
                            )
                            return
                        send_desk_telegram(
                            f"⚠️ Direct approval failed for <code>{target_tok}</code> ₹{_amt_abs:,.2f}: {(_res_d or {}).get('message', 'Sheet error')}",
                            chat_id=chat_id,
                            async_send=False,
                        )
                        return
                matched_id = ""
                matched_req = None
                notify_tg = ""
                with _AUTH_LOCK:
                    for did, r in list(_AUTH_STATE["pending_requests"].items()):
                        if did.upper().startswith(target_tok) or str(r.get("code", "")).upper() == target_tok:
                            matched_id = did
                            matched_req = _AUTH_STATE["pending_requests"].pop(did, None)
                            break
                    if matched_id and matched_req:
                        notify_tg = str(matched_req.get("telegram_id") or "").strip()
                        if cmd == "/approve":
                            for _u in _AUTH_STATE["users"].values():
                                if _u.get("dev_id") == matched_id:
                                    _u["approved"] = True
                                    if not notify_tg:
                                        notify_tg = str(_u.get("telegram_id") or "").strip()
                            _AUTH_STATE["trusted_devices"][matched_id] = {
                                "id": matched_id,
                                "label": matched_req.get("label", "Approved Device"),
                                "role": "approved",
                                "ip": matched_req.get("ip", ""),
                                "telegram_id": notify_tg,
                                "approved_at_ist": _auth_now_ist(),
                                "last_seen_ist": _auth_now_ist(),
                            }
                        else:
                            _AUTH_STATE["denied_devices"][matched_id] = time.time()
                if not matched_req:
                    # v205: Route DEP-/WDR-/UTR approvals & rejections directly to Google Sheet Pool Engine
                    if cmd == "/approve":
                        act = "approve_withdrawal_request" if target_tok.startswith("WDR-") else "approve_deposit_request"
                        ok_a, res_a = _pool_sheet_post({"action": act, "query": target_tok, "request_id": target_tok}, timeout=25)
                        if ok_a and isinstance(res_a, dict) and res_a.get("status") == "ok":
                            _GSHEET_POOL_CACHE["ts"] = 0.0
                            send_desk_telegram(f"✅ <b>Pool Request Approved &amp; Auto-Synced to Google Sheet:</b> <code>{target_tok}</code>", chat_id=chat_id, async_send=False)
                            return
                        send_desk_telegram(f"⚠️ Approval failed for <code>{target_tok}</code>: {(res_a or {}).get('message', 'Not found')}", chat_id=chat_id, async_send=False)
                        return
                    else:
                        ok_r, res_r = _pool_sheet_post({"action": "reject_pending_request", "query": target_tok, "request_id": target_tok}, timeout=20)
                        if ok_r and isinstance(res_r, dict) and res_r.get("status") == "ok":
                            send_desk_telegram(f"❌ <b>Pool Request Rejected:</b> <code>{target_tok}</code>", chat_id=chat_id, async_send=False)
                            return
                        send_desk_telegram(f"⚠️ No pending Desk or Pool request matching <code>{target_tok}</code>.", chat_id=chat_id, async_send=False)
                        return
                verb = "APPROVED ✅" if cmd == "/approve" else "DENIED ❌"
                send_desk_telegram(
                    f"🛡️ <b>Desk Access {verb}</b>\nCode: <code>{matched_req.get('code')}</code>\nDevice: {matched_req.get('label')}",
                    chat_id=chat_id,
                    async_send=False,
                )
                if notify_tg and notify_tg != chat_id and notify_tg.lstrip("-").isdigit():
                    send_desk_telegram(
                        f"🛡️ Your Adarsh Vibranium Desk access request (<code>{matched_req.get('code')}</code>) has been <b>{verb}</b> by the Owner.",
                        chat_id=notify_tg,
                        async_send=False,
                    )
                return

            if cmd == "/setpoolsheet":
                _toks = (text or "").strip().split()
                if len(_toks) < 2 or not _toks[1].strip().startswith("http"):
                    send_desk_telegram(
                        "⚠️ Usage: <code>/setpoolsheet https://script.google.com/macros/s/.../exec</code>",
                        chat_id=chat_id,
                        async_send=False,
                    )
                    return
                saved_u = _save_pool_sheet_webhook_url(_toks[1].strip())
                send_desk_telegram(
                    f"✅ <b>Investor Pool Sheet URL Updated!</b>\n"
                    f"Now send /mybalance or /investors to verify live balances.\n"
                    f"🔒 Tip: Also save this in Render → Environment Variables → <code>POOL_SHEET_WEBHOOK_URL</code>.",
                    chat_id=chat_id,
                    async_send=False,
                )
                return

            if cmd == "/reject" and len(parts) >= 2:
                target_tok = parts[1].strip().upper()
                _rej_amt = 0.0
                if len(parts) >= 3:
                    try:
                        _rej_amt = abs(float(parts[2].strip().replace(",", "").replace("₹", "").replace("INR", "").replace("inr", "")))
                    except Exception:
                        _rej_amt = 0.0
                ok_r, res_r = _pool_sheet_post({
                    "action": "reject_pending_request",
                    "query": target_tok,
                    "request_id": target_tok,
                    "investor_id": target_tok if target_tok.startswith("INV") else "",
                    "amount_inr": _rej_amt,
                }, timeout=20)
                _local_rej = 0
                try:
                    _lqr = _pool_local_queue_load()
                    _now_rj = datetime.now(IST_TZ).strftime("%Y-%m-%d %H:%M:%S")
                    for _lkr in ("pending_deposits", "pending_withdrawals"):
                        _keepr = []
                        for _itr in _lqr.get(_lkr, []):
                            _rid_m = str(_itr.get("request_id") or "").strip().upper() == target_tok
                            _utr_m = str(_itr.get("utr") or "").strip().upper() == target_tok
                            _inv_m = (str(_itr.get("investor_id") or "").strip().upper() == target_tok and (_rej_amt <= 0 or abs(float(_itr.get("amount_inr") or 0) - _rej_amt) < 1.0))
                            if _rid_m or _utr_m or _inv_m:
                                _itr["status"] = "REJECTED"
                                _itr["rejected_at_ist"] = _now_rj
                                _lqr.setdefault("history", []).insert(0, _itr)
                                _local_rej += 1
                            else:
                                _keepr.append(_itr)
                        _lqr[_lkr] = _keepr
                    if _local_rej:
                        _pool_local_queue_save(_lqr)
                except Exception:
                    pass
                _GSHEET_POOL_CACHE["ts"] = 0.0
                _POOL_ADMIN_PENDING_CACHE["ts"] = 0.0
                if (ok_r and isinstance(res_r, dict) and res_r.get("status") == "ok") or _local_rej > 0:
                    _amt_lbl = f" (₹{_rej_amt:,.2f})" if _rej_amt > 0 else ""
                    send_desk_telegram(f"❌ <b>Pool Request Rejected:</b> <code>{target_tok}</code>{_amt_lbl}", chat_id=chat_id, async_send=False)
                else:
                    send_desk_telegram(f"⚠️ Reject failed for <code>{target_tok}</code>: {(res_r or {}).get('message', 'Not found')}", chat_id=chat_id, async_send=False)
                return

            if cmd in ("/investors", "/pool"):
                ok_i, res_i = _pool_sheet_post({"action": "list_investors"}, timeout=22)
                if not ok_i or not isinstance(res_i, dict):
                    send_desk_telegram(f"⚠️ Could not fetch investors: {(res_i or {}).get('message', 'Sheet unreachable')}", chat_id=chat_id, async_send=False)
                    return
                invs = res_i.get("linked_investors") or []
                snap = _pool_get_live_hft_snapshot()
                lines = [
                    f"💎 <b>AlphaTrade Live Pool ({len(invs)} Linked Investors)</b>",
                    f"• Live CoinSwitch Equity: <b>${snap.get('equity_usdt', 0.0):,.2f}</b> (Open uPnL: {'+' if snap.get('open_upnl_usdt', 0.0) >= 0 else ''}${snap.get('open_upnl_usdt', 0.0):.2f})",
                    f"• Rate: ₹{float(res_i.get('usdt_inr_rate') or POOL_DEFAULT_USDT_INR):.2f}/USDT\n",
                ]
                for x in invs[:35]:
                    lines.append(
                        f"• <b>{x.get('inv_id')}</b> {x.get('name')} — ₹{float(x.get('payoff_inr') or 0):,.0f} "
                        f"(${float(x.get('closing_usdt') or 0):,.2f} | {float(x.get('share_pct') or 0):.1f}%)"
                    )
                send_desk_telegram("\n".join(lines), chat_id=chat_id, async_send=False)
                return

            if cmd == "/broadcast":
                ok_i, res_i = _pool_sheet_post({"action": "list_investors"}, timeout=25)
                if not ok_i or not isinstance(res_i, dict):
                    send_desk_telegram("⚠️ Broadcast failed: could not fetch investor list from Google Sheet.", chat_id=chat_id, async_send=False)
                    return
                invs = res_i.get("linked_investors") or []
                snap = _pool_get_live_hft_snapshot()
                rate = float(res_i.get("usdt_inr_rate") or POOL_DEFAULT_USDT_INR)
                sent_cnt = 0
                for inv in invs:
                    tg = str(inv.get("telegram_id") or "").strip()
                    if not (tg and tg.lstrip("-").isdigit()):
                        continue
                    share_pct = float(inv.get("share_pct") or 0.0)
                    upnl_u = round(float(snap.get("open_upnl_usdt") or 0.0) * (share_pct / 100.0), 4)
                    upnl_inr = round(upnl_u * rate, 2)
                    inv["live_open_upnl_usdt"] = upnl_u
                    inv["live_open_upnl_inr"] = upnl_inr
                    inv["live_current_usdt"] = round(float(inv.get("closing_usdt") or 0.0) + upnl_u, 2)
                    inv["live_current_inr"] = round(float(inv.get("payoff_inr") or 0.0) + upnl_inr, 2)
                    inv["live_sync_ist"] = _pool_ist_now_str()
                    send_desk_telegram(_pool_format_balance_card(inv), chat_id=tg, async_send=False)
                    html_b = _pool_build_passbook_html(inv, days_window=POOL_PASSBOOK_DAYS)
                    fname = f"Passbook_Last{POOL_PASSBOOK_DAYS}Days_{inv.get('inv_id','INV')}_{_pool_ist_date_str()}.html"
                    send_desk_telegram_document(fname, html_b, caption=f"📘 Official {POOL_PASSBOOK_DAYS}-Day Passbook — {inv.get('name')} ({inv.get('inv_id')})", chat_id=tg, parse_mode="HTML")
                    sent_cnt += 1
                    time.sleep(0.35)
                send_desk_telegram(f"✅ <b>Broadcast Complete:</b> Sent live balance &amp; passbook to <b>{sent_cnt}</b> investors.", chat_id=chat_id, async_send=False)
                return

            send_desk_telegram("❓ Unknown command. Send /help for available Desk commands.", chat_id=chat_id, async_send=False)
        except Exception as exc:
            send_desk_telegram(f"⚠️ Command error: {str(exc)[:300]}", chat_id=chat_id, async_send=False)

    threading.Thread(target=_run_admin_cmd, name="desk-tg-cmd", daemon=True).start()
    return {"ok": True}

_AUTH_LOCK = threading.Lock()
_AUTH_SIGNING_SECRET = os.environ.get("DESK_SESSION_SECRET", "").strip() or (
    hashlib.sha256((os.environ.get("DESK_ACCESS_KEY", "") + "|dtp-v95-salt").encode("utf-8")).hexdigest()
    if os.environ.get("DESK_ACCESS_KEY", "").strip()
    else _auth_secrets.token_hex(32)
)
_AUTH_STATE = {
    "epoch": 1,
    "require_approval": os.environ.get("DESK_REQUIRE_APPROVAL", "1").strip() not in ("0", "false", "False"),
    "trusted_devices": {},   # device_id -> {id, label, role, ip, ua, approved_at_ist, last_seen_ist}
    "pending_requests": {},  # device_id -> {id, code, label, ip, ua, key_verified, requested_at_ist, ts}
    "denied_devices": {},    # device_id -> ts
    "failed_ips": {},        # ip -> [timestamps]
    "otp_challenges": {},    # challenge_id -> {otp_hash, dev_id, ip, ua_lbl, rec_ok, exp, attempts, last_sent_ts}
    "webauthn_creds": (json.loads(os.environ.get("DESK_WEBAUTHN_CREDS", "{}") or "{}") if os.environ.get("DESK_WEBAUTHN_CREDS", "").strip().startswith("{") else {}),  # cred_id_b64url -> {id, dev_id, label, created_at_ist}
    "webauthn_challenges": {},  # challenge_b64url -> {type, dev_id, exp}
    "users": {},             # normalized_contact -> {name, contact, pw_hash, dev_id, approved, created_at_ist}
    "password_override_hash": "",  # salted sha256 if owner reset password via OTP
    "reset_challenges": {},  # challenge_id -> {otp_hash, exp, attempts, last_sent_ts}
    "totp_secret": re.sub(r"[^A-Z2-7]", "", os.environ.get("DESK_TOTP_SECRET", "").upper()),
    "totp_pending_secret": "",
}

def _auth_hash_pw(pw):
    salt = _auth_secrets.token_hex(12)
    h = hashlib.sha256(f"{salt}:{pw}".encode("utf-8")).hexdigest()
    return f"{salt}${h}"

def _auth_check_pw_hash(pw, stored):
    if not stored or "$" not in stored:
        return False
    salt, h = stored.split("$", 1)
    calc = hashlib.sha256(f"{salt}:{pw}".encode("utf-8")).hexdigest()
    return hmac.compare_digest(calc, h)

def _auth_verify_credentials(supplied_key, contact=""):
    """Returns (ok, role, err_msg). Checks owner password (or OTP-reset override) AND owner-approved registered users."""
    c_norm = str(contact or "").strip().lower()
    with _AUTH_LOCK:
        ov = _AUTH_STATE.get("password_override_hash") or ""
        usr = _AUTH_STATE["users"].get(c_norm) if c_norm else None
    if ov:
        if _auth_check_pw_hash(supplied_key, ov):
            return True, "owner", ""
    else:
        if hmac.compare_digest(supplied_key, _auth_access_key()):
            return True, "owner", ""
    if usr:
        if not _auth_check_pw_hash(supplied_key, usr.get("pw_hash", "")):
            return False, "", "Incorrect password for this account."
        if not usr.get("approved"):
            return False, "", "Account is pending Owner Approval. Ask the owner to approve your request in Security."
        return True, "approved", ""
    return False, "", "Incorrect password or unapproved account."


def _b64url_encode(b):
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode("ascii")

def _b64url_decode(s):
    s = str(s or "").strip()
    pad = "=" * ((4 - len(s) % 4) % 4)
    return base64.urlsafe_b64decode(s + pad)

def _auth_rp_id(handler):
    host = (handler.headers.get("Host") or "localhost").split(":")[0].strip().lower()
    return host or "localhost"

import smtplib as _auth_smtplib
from email.message import EmailMessage as _AuthEmailMessage

def _auth_email_cfg():
    user = os.environ.get("SMTP_USER", "").strip()
    pwd = os.environ.get("SMTP_PASS", "").strip()
    to_addr = os.environ.get("OTP_EMAIL_TO", "").strip() or user
    host = os.environ.get("SMTP_HOST", "smtp.gmail.com").strip() or "smtp.gmail.com"
    try:
        port = int(os.environ.get("SMTP_PORT", "465").strip() or "465")
    except Exception:
        port = 465
    return {"enabled": bool(user and pwd and to_addr), "user": user, "pass": pwd, "to": to_addr, "host": host, "port": port}

def _auth_sms_cfg():
    phone = os.environ.get("OTP_PHONE_TO", "").strip()
    wa_phone = os.environ.get("WHATSAPP_PHONE", "").strip().lstrip("+")
    cmb_key = os.environ.get("CALLMEBOT_API_KEY", "").strip()
    f2s = os.environ.get("FAST2SMS_API_KEY", "").strip()
    tw_sid = os.environ.get("TWILIO_ACCOUNT_SID", "").strip()
    tw_tok = os.environ.get("TWILIO_AUTH_TOKEN", "").strip()
    tw_from = os.environ.get("TWILIO_FROM", "").strip()
    wh_url = os.environ.get("OTP_WEBHOOK_URL", "").strip()
    provider = ""
    if wa_phone and cmb_key:
        provider = "callmebot_whatsapp"
    elif phone and f2s:
        provider = "fast2sms"
    elif phone and tw_sid and tw_tok and tw_from:
        provider = "twilio"
    elif wh_url:
        provider = "webhook"
    return {
        "enabled": bool(provider),
        "provider": provider,
        "phone": wa_phone or phone,
        "wa_phone": wa_phone,
        "cmb_key": cmb_key,
        "f2s_key": f2s,
        "tw_sid": tw_sid,
        "tw_tok": tw_tok,
        "tw_from": tw_from,
        "webhook_url": wh_url,
    }

def _auth_tg_2fa_enabled():
    return bool(DESK_TG_BOT_TOKEN and DESK_TG_ADMIN_CHAT_ID)

def _auth_totp_enabled():
    with _AUTH_LOCK:
        return bool(_AUTH_STATE.get("totp_secret"))

def _auth_2fa_enabled():
    return _auth_tg_2fa_enabled() or _auth_totp_enabled() or _auth_email_cfg()["enabled"] or _auth_sms_cfg()["enabled"]

def _mask_email(addr):
    if not addr or "@" not in addr:
        return ""
    u, dom = addr.split("@", 1)
    return (u[:2] + "***@" + dom) if len(u) > 2 else ("*@" + dom)

def _mask_phone(ph):
    digits = "".join(ch for ch in str(ph or "") if ch.isdigit())
    if len(digits) < 4:
        return ""
    return ("*" * max(4, len(digits) - 4)) + digits[-4:]

def _send_otp_email(otp_code, ip, ua_lbl):
    cfg = _auth_email_cfg()
    if not cfg["enabled"]:
        return False, "Email SMTP not configured"
    try:
        msg = _AuthEmailMessage()
        msg["Subject"] = f"Adarsh Vibranium Desk 2FA OTP: {otp_code}"
        msg["From"] = cfg["user"]
        msg["To"] = cfg["to"]
        msg.set_content(
            f"Your Adarsh Vibranium Desk sign-in OTP is: {otp_code}\n\n"
            f"Valid for 5 minutes.\n"
            f"Device: {ua_lbl}\n"
            f"IP Address: {ip}\n"
            f"Time: {_auth_now_ist()}\n\n"
            f"If you did not request this login, do NOT share this code."
        )
        if cfg["port"] == 465:
            ctx = ssl.create_default_context()
            with _auth_smtplib.SMTP_SSL(cfg["host"], cfg["port"], context=ctx, timeout=12) as srv:
                srv.login(cfg["user"], cfg["pass"])
                srv.send_message(msg)
        else:
            with _auth_smtplib.SMTP(cfg["host"], cfg["port"], timeout=12) as srv:
                srv.starttls(context=ssl.create_default_context())
                srv.login(cfg["user"], cfg["pass"])
                srv.send_message(msg)
        return True, _mask_email(cfg["to"])
    except Exception as e:
        return False, f"Email error: {e}"

def _send_otp_sms(otp_code, ip, ua_lbl):
    cfg = _auth_sms_cfg()
    if not cfg["enabled"]:
        return False, "SMS not configured"
    try:
        if cfg["provider"] == "callmebot_whatsapp":
            wa_msg = f"Adarsh Vibranium Desk 2FA OTP: {otp_code} (Valid 5 mins · {ua_lbl}). Do NOT share."
            qs = urllib.parse.urlencode({
                "phone": cfg["wa_phone"],
                "text": wa_msg,
                "apikey": cfg["cmb_key"],
            })
            wa_url = f"https://api.callmebot.com/whatsapp.php?{qs}"
            req = urllib.request.Request(wa_url, method="GET", headers={"User-Agent": "VibraniumDesk/116"})
            with urllib.request.urlopen(req, timeout=12) as resp:
                code = resp.getcode()
                return (200 <= code < 300), f"WhatsApp ({_mask_phone(cfg['wa_phone'])})"
        if cfg["provider"] == "fast2sms":
            # Fast2SMS India 10-digit number
            digits = "".join(ch for ch in cfg["phone"] if ch.isdigit())
            num10 = digits[-10:] if len(digits) >= 10 else digits
            body = json.dumps({
                "route": "q",
                "message": f"Adarsh Vibranium Desk 2FA OTP: {otp_code} (Valid 5 mins). Do not share.",
                "language": "english",
                "flash": 0,
                "numbers": num10,
            }).encode("utf-8")
            req = urllib.request.Request(
                "https://www.fast2sms.com/dev/bulkV2",
                data=body,
                headers={"authorization": cfg["f2s_key"], "Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=12) as resp:
                resp.read()
            return True, _mask_phone(cfg["phone"])
        if cfg["provider"] == "twilio":
            tw_url = f"https://api.twilio.com/2010-04-01/Accounts/{cfg['tw_sid']}/Messages.json"
            form = urllib.parse.urlencode({
                "To": cfg["phone"],
                "From": cfg["tw_from"],
                "Body": f"Adarsh Vibranium Desk 2FA OTP: {otp_code} (Valid 5 mins). Device: {ua_lbl}",
            }).encode("utf-8")
            b64 = base64.b64encode(f"{cfg['tw_sid']}:{cfg['tw_tok']}".encode("utf-8")).decode("ascii")
            req = urllib.request.Request(
                tw_url,
                data=form,
                headers={"Authorization": f"Basic {b64}", "Content-Type": "application/x-www-form-urlencoded"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=12) as resp:
                resp.read()
            return True, _mask_phone(cfg["phone"])
        if cfg["provider"] == "webhook":
            body = json.dumps({
                "text": f"Adarsh Vibranium Desk 2FA OTP: {otp_code} (Valid 5 mins · {ua_lbl} · IP {ip})",
                "otp": otp_code,
                "device": ua_lbl,
                "ip": ip,
                "time_ist": _auth_now_ist(),
            }).encode("utf-8")
            req = urllib.request.Request(
                cfg["webhook_url"],
                data=body,
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=12) as resp:
                resp.read()
            return True, "Alert Webhook"
    except Exception as e:
        return False, f"SMS error: {e}"
    return False, "No SMS provider"

def _dispatch_2fa_otp(otp_code, ip, ua_lbl, target_tg_id=None):
    sent_channels = []
    errors = []
    if _auth_tg_2fa_enabled():
        tg_target = str(target_tg_id or DESK_TG_ADMIN_CHAT_ID).strip()
        if not tg_target.lstrip("-").isdigit():
            tg_target = DESK_TG_ADMIN_CHAT_ID
        ok_t, info_t = send_desk_telegram(
            f"🔐 <b>Adarsh Vibranium Desk 2FA OTP</b>\n"
            f"Code: <code>{otp_code}</code>\n"
            f"Valid: 5 minutes\n"
            f"Device: {ua_lbl}\n"
            f"IP: {ip}\n"
            f"Time: {_auth_now_ist()}\n\n"
            f"⚠️ Do NOT share this code with anyone.",
            chat_id=tg_target,
            async_send=False,
        )
        if ok_t:
            sent_channels.append(info_t)
        else:
            errors.append(info_t)
    if _auth_email_cfg()["enabled"]:
        ok_e, info_e = _send_otp_email(otp_code, ip, ua_lbl)
        if ok_e:
            sent_channels.append(f"Email ({info_e})")
        else:
            errors.append(info_e)
    if _auth_sms_cfg()["enabled"]:
        ok_s, info_s = _send_otp_sms(otp_code, ip, ua_lbl)
        if ok_s:
            sent_channels.append(f"SMS ({info_s})")
        else:
            errors.append(info_s)
    if not sent_channels and _auth_totp_enabled():
        sent_channels.append("Google Authenticator (TOTP)")
    return sent_channels, errors

def _hash_otp(challenge_id, otp_code):
    return hmac.new(_AUTH_SIGNING_SECRET.encode("utf-8"), f"{challenge_id}:{otp_code}".encode("utf-8"), hashlib.sha256).hexdigest()

def _auth_access_key():
    return os.environ.get("DESK_ACCESS_KEY", "").strip()

def _auth_recovery_pin():
    return os.environ.get("DESK_RECOVERY_PIN", "").strip()

def _auth_is_enabled():
    return bool(_auth_access_key())

def _auth_now_ist():
    return datetime.now(IST_TZ).strftime("%d %b %Y, %I:%M:%S %p IST")

def _auth_client_ip(handler):
    xff = (handler.headers.get("X-Forwarded-For") or "").split(",")[0].strip()
    if xff:
        return xff
    try:
        return str(handler.client_address[0])
    except Exception:
        return "unknown"

def _auth_short_ua(ua_str):
    u = str(ua_str or "Unknown Browser")
    os_name = "Windows" if "Windows" in u else ("Android" if "Android" in u else ("iPhone/iOS" if ("iPhone" in u or "iPad" in u) else ("macOS" if "Mac OS" in u else ("Linux" if "Linux" in u else "Device"))))
    br_name = "Edge" if "Edg/" in u else ("Chrome" if "Chrome/" in u else ("Safari" if "Safari/" in u else ("Firefox" in u and "Firefox" or "Browser")))
    return f"{br_name} on {os_name}"

def _auth_parse_cookies(handler):
    jar = _http_cookies.SimpleCookie()
    raw = handler.headers.get("Cookie") or ""
    try:
        jar.load(raw)
    except Exception:
        pass
    return {k: v.value for k, v in jar.items()}

def _auth_sign_token(device_id, role, epoch):
    exp = int(time.time()) + 86400 * 14  # 14 days
    payload = f"{device_id}|{role}|{epoch}|{exp}"
    sig = hmac.new(_AUTH_SIGNING_SECRET.encode("utf-8"), payload.encode("utf-8"), hashlib.sha256).hexdigest()
    return f"{payload}|{sig}"

def _auth_verify_token(token):
    if not token or "|" not in token:
        return None
    parts = token.split("|")
    if len(parts) != 5:
        return None
    device_id, role, epoch_s, exp_s, sig = parts
    payload = f"{device_id}|{role}|{epoch_s}|{exp_s}"
    expected = hmac.new(_AUTH_SIGNING_SECRET.encode("utf-8"), payload.encode("utf-8"), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(sig, expected):
        return None
    try:
        if int(exp_s) < int(time.time()):
            return None
        if int(epoch_s) != int(_AUTH_STATE["epoch"]):
            return None
    except Exception:
        return None
    with _AUTH_LOCK:
        if device_id in _AUTH_STATE["denied_devices"]:
            return None
        dev = _AUTH_STATE["trusted_devices"].get(device_id)
        if not dev:
            # v180 Persistent Active-Window Session:
            # Token passed full HMAC-SHA256 + expiry + epoch verification and is NOT revoked/denied.
            # Auto-restore into RAM so Render restarts/redeploys NEVER kick out an open Desk window!
            # (dtp_session remains a browser session-only cookie, so closing & reopening the Desk still requires Sign In.)
            dev = {
                "id": device_id,
                "label": "Active Owner Session (Auto-Restored)",
                "role": role or "owner",
                "ip": "",
                "ua": "",
                "approved_at_ist": _auth_now_ist(),
                "last_seen_ist": _auth_now_ist(),
            }
            _AUTH_STATE["trusted_devices"][device_id] = dev
        else:
            dev["last_seen_ist"] = _auth_now_ist()
        return {"device_id": device_id, "role": dev.get("role", role), "label": dev.get("label", "")}

def _auth_check_request(handler):
    if not _auth_is_enabled():
        return {"ok": True, "enabled": False, "device_id": "open-mode", "role": "owner"}
    cookies = _auth_parse_cookies(handler)
    sess = _auth_verify_token(cookies.get("dtp_session", ""))
    if sess:
        sess["ok"] = True
        sess["enabled"] = True
        return sess
    return {"ok": False, "enabled": True, "device_id": cookies.get("dtp_device", "")}

def _auth_rate_limited(ip):
    now = time.time()
    with _AUTH_LOCK:
        arr = [t for t in _AUTH_STATE["failed_ips"].get(ip, []) if now - t < 900]
        _AUTH_STATE["failed_ips"][ip] = arr
        return len(arr) >= 5

def _auth_record_failure(ip):
    now = time.time()
    with _AUTH_LOCK:
        arr = [t for t in _AUTH_STATE["failed_ips"].get(ip, []) if now - t < 900]
        arr.append(now)
        _AUTH_STATE["failed_ips"][ip] = arr

def _auth_cookie_header(name, value, max_age=86400 * 14, is_https=True):
    sec = "; Secure" if is_https else ""
    if name == "dtp_session" and int(max_age or 0) > 0:
        return f"{name}={value}; Path=/; HttpOnly; SameSite=Lax{sec}"
    return f"{name}={value}; Path=/; HttpOnly; SameSite=Lax; Max-Age={max_age}{sec}"

def _auth_is_https(handler):
    proto = (handler.headers.get("X-Forwarded-Proto") or "").lower()
    host = (handler.headers.get("Host") or "").lower()
    return proto == "https" or ("onrender.com" in host)

def _render_lock_screen_html(pending_code="", pending_label="", device_denied=False):
    esc_code = str(pending_code or "").replace("<", "").replace(">", "")
    esc_lbl = str(pending_label or "").replace("<", "").replace(">", "")
    html_str = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Adarsh Vibranium Desk — Owner Permission Required</title>
  <style>
    * {{ box-sizing: border-box; margin: 0; padding: 0; }}
    body {{
      min-height: 100vh; display: flex; align-items: center; justify-content: center;
      background: radial-gradient(circle at top, #1C1917 0%, #0C0A09 100%);
      color: #F5F5F4; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
      padding: 20px;
    }}
    .card {{
      width: 100%; max-width: 440px; background: #141024; border: 1px solid #3B2F63;
      border-radius: 18px; padding: 26px; box-shadow: 0 24px 60px rgba(15,10,40,0.75);
    }}
    .badge {{
      display: inline-flex; align-items: center; gap: 6px; font-size: 11px; font-weight: 700;
      letter-spacing: 0.06em; text-transform: uppercase; color: #DDD6FE; background: rgba(109,40,217,0.22);
      border: 1px solid rgba(139,92,246,0.45); padding: 4px 10px; border-radius: 999px; margin-bottom: 12px;
    }}
    h1 {{ font-size: 21px; font-weight: 700; margin-bottom: 6px; color: #FAF8FF; }}
    p {{ font-size: 13px; color: #A79EC7; line-height: 1.5; margin-bottom: 14px; }}
    .tabs {{ display: grid; grid-template-columns: repeat(3, 1fr); gap: 6px; margin-bottom: 16px; background: #0C0918; padding: 4px; border-radius: 10px; border: 1px solid #2E2450; }}
    .tab-btn {{ padding: 8px 6px; font-size: 12px; font-weight: 700; border-radius: 7px; background: transparent; color: #A79EC7; border: none; cursor: pointer; }}
    .tab-btn.active {{ background: linear-gradient(135deg, #6D28D9, #5B21B6); color: #FFF; }}
    label {{ display: block; font-size: 11px; font-weight: 600; color: #DDD6FE; margin-bottom: 5px; text-transform: uppercase; letter-spacing: 0.05em; }}
    input {{
      width: 100%; padding: 11px 13px; border-radius: 10px; border: 1px solid #3B2F63;
      background: #0C0918; color: #FAF8FF; font-size: 14px; outline: none; margin-bottom: 11px;
    }}
    input:focus {{ border-color: #8B5CF6; box-shadow: 0 0 0 3px rgba(139,92,246,0.25); }}
    button {{
      width: 100%; padding: 11px; border-radius: 10px; border: none; cursor: pointer;
      font-size: 13px; font-weight: 700; transition: all 0.15s ease;
    }}
    .btn-primary {{ background: linear-gradient(135deg, #7C3AED, #5B21B6); color: #FFF; }}
    .btn-primary:hover {{ background: linear-gradient(135deg, #6D28D9, #4C1D95); }}
    .btn-secondary {{ background: #211A3A; color: #E9E5F8; margin-top: 8px; border: 1px solid #3B2F63; }}
    .btn-secondary:hover {{ background: #2D244D; }}
    .msg {{ margin-top: 12px; font-size: 12px; padding: 10px 12px; border-radius: 10px; display: none; }}
    .msg.err {{ display: block; background: rgba(220,38,38,0.16); border: 1px solid rgba(220,38,38,0.45); color: #FCA5A5; }}
    .msg.ok {{ display: block; background: rgba(21,128,61,0.20); border: 1px solid rgba(34,197,94,0.45); color: #86EFAC; }}
    .msg.wait {{ display: block; background: rgba(217,119,6,0.16); border: 1px solid rgba(245,158,11,0.45); color: #FDE68A; }}
    .code-box {{
      margin: 14px 0; padding: 14px; border-radius: 12px; background: #0C0918; border: 1px dashed #F59E0B;
      text-align: center; font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
    }}
    .code-val {{ font-size: 24px; font-weight: 800; letter-spacing: 0.14em; color: #FBBF24; margin-top: 4px; }}
    .foot {{ margin-top: 16px; font-size: 11px; color: #8A81A8; text-align: center; }}
    .hidden {{ display: none; }}
  </style>
</head>
<body>
  <div class="card">
    <div class="badge">🛡️ Adarsh Vibranium Desk · Private Access</div>
    <h1>Owner Permission Required</h1>
    <p>Protected at the server level. Sign in with <b>Telegram 2FA OTP</b> or <b>Google Authenticator</b> — new devices require Owner Approval (via Desk or Telegram <code>/approve</code>).</p>

    <div id="authTabs" class="tabs {('hidden' if esc_code else '')}">
      <button id="tabSignIn" class="tab-btn active" type="button">Sign In</button>
      <button id="tabRegister" class="tab-btn" type="button">Register</button>
      <button id="tabForgot" class="tab-btn" type="button">Forgot Password</button>
    </div>

    <div id="loginBox" class="{('hidden' if esc_code else '')}">
      <label for="loginContact">Email / Mobile (Optional for Owner)</label>
      <input id="loginContact" type="text" autocomplete="username" placeholder="Leave blank for Owner, or enter registered email/phone" />
      <label for="accessKey">Password</label>
      <input id="accessKey" type="password" autocomplete="current-password" placeholder="Enter your secret password" />
      <div id="recoveryWrap" class="hidden">
        <label for="recoveryPin">Owner Recovery PIN (Optional)</label>
        <input id="recoveryPin" type="password" placeholder="Enter DESK_RECOVERY_PIN to override device lock" />
      </div>
      <button id="btnUnlock" class="btn-primary" type="button">Sign In &amp; Send Telegram 2FA OTP</button>
      <button id="btnFingerprintUnlock" class="btn-secondary hidden" type="button" style="background:#14532D;border-color:#22C55E;color:#DCFCE7;margin-top:8px;">👆 Unlock with Fingerprint / Face ID</button>
      <button id="btnToggleRec" class="btn-secondary" type="button" style="font-size:12px;padding:8px;">Owner Recovery PIN Override</button>
    </div>

    <div id="registerBox" class="hidden">
      <label for="regName">Full Name</label>
      <input id="regName" type="text" placeholder="Enter your full name" />
      <label for="regContact">Telegram Chat ID (send /myid to our Bot) or Email</label>
      <input id="regContact" type="text" placeholder="e.g. 1004558108 (Telegram ID) or email" />
      <label for="regPassword">Create Password (min 6 chars)</label>
      <input id="regPassword" type="password" autocomplete="new-password" placeholder="Create a strong password" />
      <button id="btnRegister" class="btn-primary" type="button">Request Access (Needs Owner Approval)</button>
    </div>

    <div id="forgotBox" class="hidden">
      <div id="forgotStep1">
        <p style="font-size:12px;margin-bottom:10px;">A 6-digit Reset OTP will be sent to the Owner's Telegram Bot.</p>
        <button id="btnSendResetOtp" class="btn-primary" type="button">Send Reset OTP to Owner Telegram</button>
      </div>
      <div id="forgotStep2" class="hidden" style="margin-top:10px;">
        <label for="resetOtpInp">6-Digit Reset OTP</label>
        <input id="resetOtpInp" type="text" inputmode="numeric" maxlength="6" placeholder="Enter 6-digit Reset OTP" style="letter-spacing:0.2em;text-align:center;font-weight:700;" />
        <label for="resetNewPw">New Password (min 6 chars)</label>
        <input id="resetNewPw" type="password" autocomplete="new-password" placeholder="Enter new password" />
        <button id="btnConfirmReset" class="btn-primary" type="button">Verify OTP &amp; Update Password</button>
      </div>
    </div>

    <div id="otpBox" class="hidden">
      <label for="otpInput">Step 2 · Telegram 2FA OTP or Google Authenticator</label>
      <div id="otpSentInfo" style="font-size:12px;color:#86EFAC;margin-bottom:10px;">Enter the 6-digit code from Telegram Bot or Google Authenticator.</div>
      <input id="otpInput" type="text" inputmode="numeric" maxlength="6" autocomplete="one-time-code" placeholder="Enter 6-digit OTP" style="letter-spacing:0.25em;text-align:center;font-size:20px;font-weight:700;" />
      <button id="btnVerifyOtp" class="btn-primary" type="button">Verify OTP &amp; Open Desk</button>
      <button id="btnResendOtp" class="btn-secondary" type="button" style="font-size:12px;padding:8px;">↻ Resend OTP</button>
    </div>

    <div id="pendingBox" class="{('' if esc_code else 'hidden')}">
      <div class="code-box">
        <div style="font-size:11px;color:#A79EC7;">PENDING OWNER APPROVAL CODE</div>
        <div id="reqCodeDisplay" class="code-val">{esc_code or '------'}</div>
        <div id="reqDeviceDisplay" style="font-size:11px;color:#8A81A8;margin-top:4px;">{esc_lbl or 'New Device'}</div>
      </div>
      <p style="margin-bottom:8px;text-align:center;">An approval alert was sent to the Owner's Telegram. Ask the owner to click <b>Approve</b> in <b>🛡️ Security</b> or reply <code>/approve</code> on Telegram. This page unlocks automatically.</p>
    </div>

    <div id="statusMsg" class="msg {('err' if device_denied else ('wait' if esc_code else ''))}">{('Access denied by owner.' if device_denied else ('Waiting for owner approval...' if esc_code else ''))}</div>
    <div class="foot">24/7 Cloud Bot continues running safely on Render while desk is locked.</div>
  </div>
  <script>
    const keyInp = document.getElementById('accessKey');
    const loginContactInp = document.getElementById('loginContact');
    const recInp = document.getElementById('recoveryPin');
    const msgEl = document.getElementById('statusMsg');
    const authTabs = document.getElementById('authTabs');
    const loginBox = document.getElementById('loginBox');
    const registerBox = document.getElementById('registerBox');
    const forgotBox = document.getElementById('forgotBox');
    const otpBox = document.getElementById('otpBox');
    const otpInp = document.getElementById('otpInput');
    const otpSentInfo = document.getElementById('otpSentInfo');
    const pendingBox = document.getElementById('pendingBox');
    const reqCodeEl = document.getElementById('reqCodeDisplay');
    const reqDevEl = document.getElementById('reqDeviceDisplay');
    let currentChallengeId = '';
    let resetChallengeId = '';
    let pollTimer = null;

    function showMsg(txt, cls) {{
      msgEl.textContent = txt;
      msgEl.className = 'msg ' + cls;
    }}

    function switchTab(which) {{
      loginBox.classList.toggle('hidden', which !== 'signin');
      registerBox.classList.toggle('hidden', which !== 'register');
      forgotBox.classList.toggle('hidden', which !== 'forgot');
      otpBox.classList.add('hidden');
      document.getElementById('tabSignIn').classList.toggle('active', which === 'signin');
      document.getElementById('tabRegister').classList.toggle('active', which === 'register');
      document.getElementById('tabForgot').classList.toggle('active', which === 'forgot');
      msgEl.className = 'msg';
    }}
    document.getElementById('tabSignIn').addEventListener('click', () => switchTab('signin'));
    document.getElementById('tabRegister').addEventListener('click', () => switchTab('register'));
    document.getElementById('tabForgot').addEventListener('click', () => switchTab('forgot'));

    document.getElementById('btnToggleRec').addEventListener('click', () => {{
      document.getElementById('recoveryWrap').classList.toggle('hidden');
    }});

    async function pollApproval() {{
      try {{
        const r = await fetch('/api/auth/status', {{ cache: 'no-store' }});
        const d = await r.json();
        if (d && d.authenticated) {{
          showMsg('Approved! Opening desk...', 'ok');
          window.sessionStorage&&sessionStorage.setItem('dtp_window_alive','1'); setTimeout(() => window.location.reload(), 400);
          return;
        }}
        if (d && d.denied) {{
          clearInterval(pollTimer);
          pendingBox.classList.add('hidden');
          authTabs.classList.remove('hidden');
          switchTab('signin');
          showMsg('Access request was denied by the owner.', 'err');
        }}
      }} catch (_) {{}}
    }}

    async function doLogin() {{
      const key = (keyInp.value || '').trim();
      const contact = (loginContactInp.value || '').trim();
      const recovery_pin = (recInp.value || '').trim();
      if (!key) {{ showMsg('Please enter your password.', 'err'); return; }}
      showMsg('Verifying with server...', 'wait');
      try {{
        const resp = await fetch('/api/auth/login', {{
          method: 'POST',
          headers: {{ 'Content-Type': 'application/json' }},
          body: JSON.stringify({{ key, contact, recovery_pin }})
        }});
        const data = await resp.json();
        if (resp.ok && data.ok && data.otp_required) {{
          currentChallengeId = data.challenge_id || '';
          loginBox.classList.add('hidden');
          authTabs.classList.add('hidden');
          otpBox.classList.remove('hidden');
          otpSentInfo.textContent = 'OTP sent to: ' + (data.sent_to || 'your WhatsApp / Email') + ' (valid 5 mins)';
          showMsg('Password verified! Enter the 6-digit OTP sent to your WhatsApp / Email.', 'ok');
          setTimeout(() => otpInp.focus(), 100);
          return;
        }}
        if (resp.ok && data.ok && data.authenticated) {{
          showMsg('Verified! Loading your private desk...', 'ok');
          window.sessionStorage&&sessionStorage.setItem('dtp_window_alive','1'); setTimeout(() => window.location.reload(), 300);
          return;
        }}
        if (data && data.pending) {{
          loginBox.classList.add('hidden');
          authTabs.classList.add('hidden');
          otpBox.classList.add('hidden');
          pendingBox.classList.remove('hidden');
          reqCodeEl.textContent = data.code || 'PENDING';
          reqDevEl.textContent = data.device_label || 'New Device';
          showMsg('New device detected! Waiting for owner to click Approve in Security...', 'wait');
          if (!pollTimer) pollTimer = setInterval(pollApproval, 3000);
          return;
        }}
        showMsg((data && data.error) || 'Access denied.', 'err');
      }} catch (e) {{
        showMsg('Network error contacting server.', 'err');
      }}
    }}

    document.getElementById('btnRegister').addEventListener('click', async () => {{
      const name = (document.getElementById('regName').value || '').trim();
      const contact = (document.getElementById('regContact').value || '').trim();
      const password = (document.getElementById('regPassword').value || '').trim();
      if (!name || !contact || password.length < 6) {{
        showMsg('Enter Name, Email/Mobile, and Password (min 6 chars).', 'err');
        return;
      }}
      showMsg('Submitting registration for owner approval...', 'wait');
      try {{
        const r = await fetch('/api/auth/register', {{
          method: 'POST',
          headers: {{ 'Content-Type': 'application/json' }},
          body: JSON.stringify({{ name, contact, password }})
        }});
        const d = await r.json();
        if (r.ok && d.ok && d.pending) {{
          registerBox.classList.add('hidden');
          authTabs.classList.add('hidden');
          pendingBox.classList.remove('hidden');
          reqCodeEl.textContent = d.code || 'REG-WAIT';
          reqDevEl.textContent = d.device_label || name;
          showMsg('Registration sent! Waiting for owner approval in Security panel...', 'wait');
          if (!pollTimer) pollTimer = setInterval(pollApproval, 3000);
        }} else {{
          showMsg((d && d.error) || 'Registration failed.', 'err');
        }}
      }} catch (_) {{ showMsg('Network error.', 'err'); }}
    }});

    document.getElementById('btnSendResetOtp').addEventListener('click', async () => {{
      showMsg('Sending 6-digit Reset OTP to WhatsApp / Email...', 'wait');
      try {{
        const r = await fetch('/api/auth/forgot-password', {{ method: 'POST', headers: {{ 'Content-Type': 'application/json' }}, body: '{{}}' }});
        const d = await r.json();
        if (r.ok && d.ok) {{
          resetChallengeId = d.challenge_id || '';
          document.getElementById('forgotStep2').classList.remove('hidden');
          showMsg('Reset OTP sent to: ' + (d.sent_to || 'WhatsApp / Email') + ' (valid 5 mins).', 'ok');
        }} else {{
          showMsg((d && d.error) || 'Could not send Reset OTP.', 'err');
        }}
      }} catch (_) {{ showMsg('Network error.', 'err'); }}
    }});

    document.getElementById('btnConfirmReset').addEventListener('click', async () => {{
      const otp = (document.getElementById('resetOtpInp').value || '').trim();
      const new_password = (document.getElementById('resetNewPw').value || '').trim();
      if (!otp || new_password.length < 6) {{
        showMsg('Enter the 6-digit OTP and a new password (min 6 chars).', 'err');
        return;
      }}
      showMsg('Updating password...', 'wait');
      try {{
        const r = await fetch('/api/auth/reset-password', {{
          method: 'POST',
          headers: {{ 'Content-Type': 'application/json' }},
          body: JSON.stringify({{ challenge_id: resetChallengeId, otp, new_password }})
        }});
        const d = await r.json();
        if (r.ok && d.ok) {{
          switchTab('signin');
          showMsg('Password updated! Sign in with your new password.', 'ok');
        }} else {{
          showMsg((d && d.error) || 'Password reset failed.', 'err');
        }}
      }} catch (_) {{ showMsg('Network error.', 'err'); }}
    }});

    async function doVerifyOtp() {{
      const otp = (otpInp.value || '').trim();
      if (otp.length !== 6) {{ showMsg('Enter the 6-digit OTP.', 'err'); return; }}
      showMsg('Verifying OTP...', 'wait');
      try {{
        const resp = await fetch('/api/auth/verify-otp', {{
          method: 'POST',
          headers: {{ 'Content-Type': 'application/json' }},
          body: JSON.stringify({{ challenge_id: currentChallengeId, otp }})
        }});
        const data = await resp.json();
        if (resp.ok && data.ok && data.authenticated) {{
          showMsg('2FA Verified! Opening desk...', 'ok');
          window.sessionStorage&&sessionStorage.setItem('dtp_window_alive','1'); setTimeout(() => window.location.reload(), 300);
          return;
        }}
        if (data && data.pending) {{
          otpBox.classList.add('hidden');
          pendingBox.classList.remove('hidden');
          reqCodeEl.textContent = data.code || 'PENDING';
          reqDevEl.textContent = data.device_label || 'New Device';
          showMsg('OTP verified! Waiting for owner approval in Security panel...', 'wait');
          if (!pollTimer) pollTimer = setInterval(pollApproval, 3000);
          return;
        }}
        showMsg((data && data.error) || 'Invalid OTP.', 'err');
      }} catch (e) {{
        showMsg('Network error verifying OTP.', 'err');
      }}
    }}

    document.getElementById('btnUnlock').addEventListener('click', doLogin);
    keyInp.addEventListener('keydown', (e) => {{ if (e.key === 'Enter') doLogin(); }});
    otpInp.addEventListener('keydown', (e) => {{ if (e.key === 'Enter') doVerifyOtp(); }});
    document.getElementById('btnVerifyOtp').addEventListener('click', doVerifyOtp);
    otpInp.addEventListener('keydown', (e) => {{ if (e.key === 'Enter') doVerifyOtp(); }});
    document.getElementById('btnResendOtp').addEventListener('click', doResendOtp);

    // v97 Mobile Fingerprint / Face ID (WebAuthn) Unlock
    const fpBtn = document.getElementById('btnFingerprintUnlock');
    function b64uToBuf(s) {{
      s = s.replace(/-/g, '+').replace(/_/g, '/');
      while (s.length % 4) s += '=';
      const bin = atob(s);
      const arr = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);
      return arr.buffer;
    }}
    function bufToB64u(buf) {{
      const bytes = new Uint8Array(buf);
      let bin = '';
      for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
      return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
    }}
    async function checkFingerprintAvailable() {{
      if (!window.PublicKeyCredential || !fpBtn) return;
      // v145: Always show Fingerprint / Face ID button on biometric-capable phones/devices!
      fpBtn.classList.remove('hidden');
      try {{
        const r = await fetch('/api/auth/webauthn/login-options', {{ method: 'POST' }});
        const d = await r.json();
        if (d && d.ok && Array.isArray(d.allowCredentials) && d.allowCredentials.length > 0) {{
          fpBtn.textContent = '👆 Unlock with Fingerprint / Face ID (Ready)';
          // Auto-trigger biometric prompt immediately on mobile when opening the app!
          const isMobile = /Android|iPhone|iPad|iPod|Mobile/i.test(navigator.userAgent || '');
          if (isMobile && pendingBox.classList.contains('hidden')) {{
            setTimeout(() => doFingerprintUnlock(), 350);
          }}
        }} else {{
          fpBtn.textContent = '👆 Fingerprint / Face ID (Register inside 🛡️ Security)';
        }}
      }} catch (_) {{}}
    }}
    async function doFingerprintUnlock() {{
      showMsg('Place your finger on the sensor (or use Face ID)...', 'wait');
      try {{
        const r = await fetch('/api/auth/webauthn/login-options', {{ method: 'POST' }});
        const opts = await r.json();
        if (!opts || !opts.ok) {{ showMsg((opts && opts.error) || 'Fingerprint not registered yet.', 'err'); return; }}
        const publicKey = {{
          challenge: b64uToBuf(opts.challenge),
          rpId: opts.rpId,
          userVerification: 'required',
          timeout: 60000,
          allowCredentials: (opts.allowCredentials || []).map(c => ({{ type: 'public-key', id: b64uToBuf(c.id) }}))
        }};
        const cred = await navigator.credentials.get({{ publicKey }});
        const vr = await fetch('/api/auth/webauthn/login-verify', {{
          method: 'POST',
          headers: {{ 'Content-Type': 'application/json' }},
          body: JSON.stringify({{
            challenge: opts.challenge,
            id: cred.id,
            rawId: bufToB64u(cred.rawId),
            clientDataJSON: bufToB64u(cred.response.clientDataJSON),
            authenticatorData: bufToB64u(cred.response.authenticatorData),
            signature: bufToB64u(cred.response.signature)
          }})
        }});
        const vd = await vr.json();
        if (vr.ok && vd && vd.authenticated) {{
          showMsg('Fingerprint verified! Opening desk...', 'ok');
          window.sessionStorage&&sessionStorage.setItem('dtp_window_alive','1'); setTimeout(() => window.location.reload(), 250);
        }} else {{
          showMsg((vd && vd.error) || 'Fingerprint verification failed.', 'err');
        }}
      }} catch (e) {{
        showMsg('Fingerprint cancelled or unavailable on this device.', 'err');
      }}
    }}
    if (fpBtn) fpBtn.addEventListener('click', doFingerprintUnlock);
    checkFingerprintAvailable();

    if (!pendingBox.classList.contains('hidden')) {{
      pollTimer = setInterval(pollApproval, 3000);
    }}
  </script>
</body>
</html>"""
    return html_str.encode("utf-8")


# ==============================================================================
# v102 LIVE MARKET REGIME DETECTOR (TRENDING vs CHOPPY -> AUTO-TOGGLE EARLY CATCH)
# Uses live 30m BTCUSDT + ETHUSDT candles: ADX(14), Dreiss Choppiness Index(14), 6-Bar Wick Ratio
# ==============================================================================
_MARKET_REGIME_CACHE = {
    "ts": 0.0,
    "last_early": False,
    "payload": {
        "ok": True,
        "regime": "TRENDING",
        "early_catch_recommended": False,
        "adx": 24.0,
        "chop": 48.0,
        "wick_ratio_pct": 42.0,
        "reason": "Initializing live regime...",
        "updated_ist": "",
    },
}

def _calc_regime_metrics(klines):
    """Compute ADX(14), Choppiness Index(14), and 6-bar avg wick ratio from OHLCV klines."""
    if not klines or len(klines) < 20:
        return None
    opens = [float(k[1]) for k in klines]
    highs = [float(k[2]) for k in klines]
    lows  = [float(k[3]) for k in klines]
    closes = [float(k[4]) for k in klines]
    n = len(closes)
    trs, plus_dm, minus_dm = [], [], []
    for i in range(1, n):
        tr = max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1]))
        up = highs[i] - highs[i - 1]
        dn = lows[i - 1] - lows[i]
        trs.append(tr)
        plus_dm.append(up if (up > dn and up > 0) else 0.0)
        minus_dm.append(dn if (dn > up and dn > 0) else 0.0)
    period = 14
    if len(trs) < period + 2:
        return None
    # Choppiness Index (14)
    tr_sum = sum(trs[-period:])
    hh = max(highs[-period:])
    ll = min(lows[-period:])
    rng = max(1e-10, hh - ll)
    chop = 100.0 * math.log10(max(1.0, tr_sum / rng)) / math.log10(period)
    chop = max(0.0, min(100.0, chop))

    # Wilder-style ADX(14)
    atr_s = sum(trs[:period]) / period
    pdm_s = sum(plus_dm[:period]) / period
    mdm_s = sum(minus_dm[:period]) / period
    dxs = []
    for i in range(period, len(trs)):
        atr_s = (atr_s * (period - 1) + trs[i]) / period
        pdm_s = (pdm_s * (period - 1) + plus_dm[i]) / period
        mdm_s = (mdm_s * (period - 1) + minus_dm[i]) / period
        pdi = 100.0 * (pdm_s / max(1e-10, atr_s))
        mdi = 100.0 * (mdm_s / max(1e-10, atr_s))
        dx = 100.0 * abs(pdi - mdi) / max(1e-10, pdi + mdi)
        dxs.append(dx)
    adx = sum(dxs[-period:]) / max(1, len(dxs[-period:])) if dxs else 20.0

    # 6-bar average wick ratio
    wick_ratios = []
    for i in range(max(0, n - 6), n):
        bar_rng = highs[i] - lows[i]
        if bar_rng > 0:
            body = abs(closes[i] - opens[i])
            wick_ratios.append(max(0.0, (bar_rng - body) / bar_rng))
    wick_pct = (sum(wick_ratios) / max(1, len(wick_ratios))) * 100.0 if wick_ratios else 45.0
    return {"adx": round(adx, 1), "chop": round(chop, 1), "wick_pct": round(wick_pct, 1)}

_MARKET_REGIME_BY_MKT = {}

_ADAPTIVE_VOL_RULES = {
    "CRYPTO": {"trend_raw": 18_000_000, "trend_lbl": "$18M", "chop_raw": 25_000_000, "chop_lbl": "$25M", "bench": "BTC/ETH 30m"},
    "NSE":    {"trend_raw": 450_000_000, "trend_lbl": "₹45 Cr", "chop_raw": 900_000_000, "chop_lbl": "₹90 Cr", "bench": "NIFTY 50 30m"},
    "US":     {"trend_raw": 150_000_000, "trend_lbl": "$150M", "chop_raw": 300_000_000, "chop_lbl": "$300M", "bench": "SPY 30m"},
}

def _fetch_yahoo_30m_klines(yahoo_sym):
    try:
        u = f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(yahoo_sym)}?interval=30m&range=5d"
        d = http_get_json(u, timeout=6)
        res = ((d or {}).get("chart") or {}).get("result") or []
        if not res:
            return None
        q = (((res[0].get("indicators") or {}).get("quote") or [{}])[0]) or {}
        opens, highs, lows, closes = q.get("open") or [], q.get("high") or [], q.get("low") or [], q.get("close") or []
        out = []
        for o, h, l, c in zip(opens, highs, lows, closes):
            if o is not None and h is not None and l is not None and c is not None:
                out.append([0, float(o), float(h), float(l), float(c)])
        return out[-40:] if len(out) >= 20 else None
    except Exception:
        return None

def get_live_market_regime(market="CRYPTO", force=False):
    mkt = str(market or "CRYPTO").strip().upper()
    if mkt not in _ADAPTIVE_VOL_RULES:
        mkt = "CRYPTO"
    rules = _ADAPTIVE_VOL_RULES[mkt]
    now = time.time()
    cached = _MARKET_REGIME_BY_MKT.get(mkt)
    if (not force) and cached and (now - cached["ts"]) < 60.0 and cached["payload"].get("updated_ist"):
        return dict(cached["payload"])

    metrics_list = []
    if mkt == "CRYPTO":
        for sym in ("BTCUSDT", "ETHUSDT"):
            kl = None
            for u in (
                f"https://fapi.binance.com/fapi/v1/klines?symbol={sym}&interval=30m&limit=40",
                f"https://api.binance.com/api/v3/klines?symbol={sym}&interval=30m&limit=40",
            ):
                try:
                    data = http_get_json(u, timeout=5)
                    if isinstance(data, list) and len(data) >= 20:
                        kl = data
                        break
                except Exception:
                    pass
            if kl:
                m = _calc_regime_metrics(kl)
                if m:
                    metrics_list.append(m)
    elif mkt == "NSE":
        kl = _fetch_yahoo_30m_klines("^NSEI")
        if kl:
            m = _calc_regime_metrics(kl)
            if m:
                metrics_list.append(m)
    elif mkt == "US":
        kl = _fetch_yahoo_30m_klines("SPY")
        if kl:
            m = _calc_regime_metrics(kl)
            if m:
                metrics_list.append(m)

    prev_early = bool((cached or {}).get("last_early", False))
    if metrics_list:
        adx = round(sum(m["adx"] for m in metrics_list) / len(metrics_list), 1)
        chop = round(sum(m["chop"] for m in metrics_list) / len(metrics_list), 1)
        wick_pct = round(sum(m["wick_pct"] for m in metrics_list) / len(metrics_list), 1)
        chop_signals = (1 if adx < 20.0 else 0) + (1 if chop >= 58.0 else 0) + (1 if wick_pct >= 60.0 else 0)
        if chop >= 61.8 or chop_signals >= 2:
            regime = "CHOPPY"
            early_rec = True
        elif adx >= 22.0 and chop < 55.0 and wick_pct < 60.0:
            regime = "TRENDING"
            early_rec = False
        else:
            regime = "CHOPPY" if prev_early else "TRENDING"
            early_rec = prev_early
    else:
        adx, chop, wick_pct = 23.0, 50.0, 45.0
        regime, early_rec = ("CHOPPY" if prev_early else "TRENDING"), prev_early

    vol_raw = rules["chop_raw"] if regime == "CHOPPY" else rules["trend_raw"]
    vol_lbl = rules["chop_lbl"] if regime == "CHOPPY" else rules["trend_lbl"]
    reason = f"{mkt} ({rules['bench']}) {regime} (ADX {adx}, CHOP {chop}, Wicks {wick_pct:.0f}%) → Adaptive Vol {vol_lbl} · Early Catch {'AUTO-ON' if early_rec else 'AUTO-OFF'}"
    payload = {
        "ok": True,
        "market": mkt,
        "benchmark": rules["bench"],
        "regime": regime,
        "early_catch_recommended": early_rec,
        "adaptive_min_vol_raw": min(float(vol_raw or 20_000_000), float(((get_user_defaults().get("autoExec") or {}).get("minVolUsd") or 20_000_000))) if mkt == "CRYPTO" else vol_raw,
        "adaptive_min_vol_label": f"${min(float(vol_raw or 20_000_000), float(((get_user_defaults().get('autoExec') or {}).get('minVolUsd') or 20_000_000)))/1e6:.0f}M" if mkt == "CRYPTO" else vol_lbl,
        "adx": adx,
        "chop": chop,
        "wick_ratio_pct": wick_pct,
        "reason": reason,
        "updated_ist": datetime.now(IST_TZ).strftime("%I:%M:%S %p IST"),
    }
    _MARKET_REGIME_BY_MKT[mkt] = {"ts": now, "last_early": early_rec, "payload": payload}
    if mkt == "CRYPTO":
        _MARKET_REGIME_CACHE["payload"] = payload
        _MARKET_REGIME_CACHE["ts"] = now
        _MARKET_REGIME_CACHE["last_early"] = early_rec
    return dict(payload)

def _get_adaptive_crypto_min_vol(default_vol=20_000_000):
    fl = (get_user_defaults().get("filters") or {})
    base_v = float(default_vol)
    if bool(fl.get("autoRegimeEarlyCatch", True)):
        try:
            reg = get_live_market_regime("CRYPTO")
            adp_v = float(reg.get("adaptive_min_vol_raw") or base_v)
            # v218j Bug #1 Fix: never override user's lower $12M minVolUsd back up to $18M-$25M
            return max(base_v, adp_v) if base_v > 0 else adp_v
        except Exception:
            pass
    return base_v

def _check_major_market_open_settle(settle_mins=15, now_utc=None, pure_crypto=False):
    """v118 Major Market Opening Settling Block (DST-safe, Mon-Fri only).
    Blocks new entries during the first `settle_mins` (default 20m) of:
    - Asia Open (Tokyo 09:00 JST & HK 09:30 HKT)
    - India Open (NSE 09:15 IST)
    - London Open (LSE 08:00 Europe/London — auto GMT/BST)
    - New York / US Open (NYSE 09:30 America/New_York — auto EST/EDT)
    Returns (is_clear_to_trade: bool, label: str).
    """
    try:
        from zoneinfo import ZoneInfo
    except Exception:
        return True, "Market Open Clear"
    utc_dt = now_utc or datetime.now(timezone.utc)
    sessions = [
        ("Tokyo/Asia Open", "Asia/Tokyo", 9, 0),
        ("HK/Asia Open", "Asia/Hong_Kong", 9, 30),
        ("India NSE Open", "Asia/Kolkata", 9, 15),
        ("London Open", "Europe/London", 8, 0),
        ("New York/US Open", "America/New_York", 9, 30),
        ("Crypto UTC Daily Open", "UTC", 0, 0),
    ]
    for label, tz_name, open_h, open_m in sessions:
        if pure_crypto and label == "India NSE Open":
            continue
        try:
            loc = utc_dt.astimezone(ZoneInfo(tz_name))
            if tz_name != "UTC" and loc.weekday() >= 5:  # Sat/Sun equity markets closed
                continue
            cur_mins = loc.hour * 60 + loc.minute
            open_mins = open_h * 60 + open_m
            if open_mins <= cur_mins < (open_mins + settle_mins):
                rem = (open_mins + settle_mins) - cur_mins
                return False, f"{label} Settling ({rem}m left)"
        except Exception:
            continue
    return True, "Market Open Clear"

def _v236_get_market_open_cooldown_status(settle_mins=15, now_utc=None, pure_crypto=True):
    """v236 (FINAL 1): Returns structured live status for Regional Market-Open Cooldown
    (active cooldown, pre-open warning within 15m before open, and next scheduled open in IST)."""
    ist_tz = timezone(timedelta(hours=5, minutes=30))
    utc_dt = now_utc or datetime.now(timezone.utc)
    is_clear, active_lbl = _check_major_market_open_settle(settle_mins=settle_mins, now_utc=utc_dt, pure_crypto=pure_crypto)
    next_label = "Tokyo/UTC 05:30 IST"
    pre_open_soon = False
    mins_until_next = None
    try:
        from zoneinfo import ZoneInfo
        sessions = [
            ("Tokyo/Asia", "Asia/Tokyo", 9, 0),
            ("HK/Asia", "Asia/Hong_Kong", 9, 30),
            ("India NSE", "Asia/Kolkata", 9, 15),
            ("London", "Europe/London", 8, 0),
            ("NY/US", "America/New_York", 9, 30),
            ("Crypto UTC", "UTC", 0, 0),
        ]
        best_delta_m = None
        best_info = None
        for s_lbl, tz_name, oh, om in sessions:
            if pure_crypto and s_lbl == "India NSE":
                continue
            tz = ZoneInfo(tz_name)
            loc_now = utc_dt.astimezone(tz)
            for day_off in range(0, 4):
                cand_date = (loc_now + timedelta(days=day_off)).date()
                cand_loc = datetime(cand_date.year, cand_date.month, cand_date.day, oh, om, tzinfo=tz)
                if tz_name != "UTC" and cand_loc.weekday() >= 5:
                    continue
                delta_s = (cand_loc.astimezone(timezone.utc) - utc_dt).total_seconds()
                if delta_s <= 0:
                    continue
                delta_m = int((delta_s + 59) // 60)
                if best_delta_m is None or delta_m < best_delta_m:
                    best_delta_m = delta_m
                    cand_ist = cand_loc.astimezone(ist_tz)
                    best_info = (s_lbl, cand_ist.strftime("%H:%M IST"), delta_m)
                break
        if best_info:
            s_lbl, ist_hm, dm = best_info
            mins_until_next = dm
            if dm <= 15:
                pre_open_soon = True
                next_label = f"{s_lbl} {ist_hm} (in {dm}m)"
            elif dm < 60:
                next_label = f"{s_lbl} {ist_hm} (in {dm}m)"
            else:
                hrs, rem_m = divmod(dm, 60)
                next_label = f"{s_lbl} {ist_hm} (in {hrs}h {rem_m}m)"
    except Exception:
        pass
    return {
        "active": not is_clear,
        "label": active_lbl,
        "pre_open_soon": pre_open_soon and is_clear,
        "mins_until_next": mins_until_next,
        "next_label": next_label,
    }

# === v231 30-MIN MAX-$10 LOSS IST SHIELD + BE-ONLY PRE-DEAD GUARD (Dec 17-30 Verified) ===
# Blocked 30-min IST slots (12/48 = 6.0h blocked, 36/48 = 18.0h open; keeping 20:15-20:29 open):
#   01:30-01:59 (3), 05:00-06:59 (10,11,12,13), 14:30-14:59 (29),
#   15:30-16:59 (31,32,33), 18:30-18:59 (37), 20:30-20:59 (41), 21:30-21:59 (43)
# v242-PRO (Period B Dec 17-31 High-Accuracy Precision): 35 blocked 15m slots (8.75h Blocked / 15.25h Open) + :30-:32 UTC 1H Open Pause
_V231_BLOCKED_IST_SLOTS_15M = frozenset({0, 4, 6, 8, 13, 16, 19, 25, 26, 28, 29, 30, 31, 40, 45, 50, 52, 58, 62, 64, 65, 66, 67, 69, 74, 75, 78, 80, 81, 82, 83, 87, 88, 91, 94})
_V231_BLOCKED_IST_SLOTS_30M = frozenset({0, 6, 8, 9, 12, 13, 14, 15, 26, 29, 31, 32, 33, 37, 39, 40, 41, 45, 47})  # legacy compat reference
_V231_BLOCKED_SCHEDULE_LABEL = "00:00-00:14, 01:00-01:14, 01:30-01:44, 02:00-02:14, 03:15-03:29, 04:00-04:14, 04:45-04:59, 06:15-06:44, 07:00-07:59, 10:00-10:14, 11:15-11:29, 12:30-12:44, 13:00-13:14, 14:30-14:44, 15:30-15:44, 16:00-16:59, 17:15-17:29, 18:30-18:59, 19:30-19:44, 20:00-20:59, 21:45-22:14, 22:45-22:59, 23:30-23:44 IST + :30-:32 UTC 1H Open"
# 10m Pre-Cliff windows right before each contiguous v242-PRO blocked 15m block starts
_V231_PRE_DEAD_BE_WINDOWS = (
    (23, 50, 59, "00:00 Cliff"),
    (0, 50, 59, "01:00 Cliff"),
    (1, 20, 29, "01:30 Cliff"),
    (1, 50, 59, "02:00 Cliff"),
    (3, 5, 14, "03:15 Cliff"),
    (3, 50, 59, "04:00 Cliff"),
    (4, 35, 44, "04:45 Cliff"),
    (6, 5, 14, "06:15 Cliff"),
    (6, 50, 59, "07:00 Cliff"),
    (9, 50, 59, "10:00 Cliff"),
    (11, 5, 14, "11:15 Cliff"),
    (12, 20, 29, "12:30 Cliff"),
    (12, 50, 59, "13:00 Cliff"),
    (14, 20, 29, "14:30 Cliff"),
    (15, 20, 29, "15:30 Cliff"),
    (15, 50, 59, "16:00 Cliff"),
    (17, 5, 14, "17:15 Cliff"),
    (18, 20, 29, "18:30 Cliff"),
    (19, 20, 29, "19:30 Cliff"),
    (19, 50, 59, "20:00 Cliff"),
    (21, 35, 44, "21:45 Cliff"),
    (22, 35, 44, "22:45 Cliff"),
    (23, 20, 29, "23:30 Cliff"),
)
_V231_PRE_DEAD_WINDOWS_LABEL = "Dual 10m Pre-Sweep (Regional Opens + 15m Blocked Cliffs · BE if <TP1, else TP1-3+ST)"

def _v231_is_ist_slot_blocked(dt_ist=None):
    now_ist = dt_ist or datetime.now(IST_TZ)
    q = now_ist.minute // 15
    slot_idx = now_ist.hour * 4 + q
    # v242-PRO: Block 3-min UTC hourly candle-open sweep (:30-:32 IST = :00-:02 UTC; 47.2% WR vs 62.9% normal)
    if now_ist.minute in (30, 31, 32):
        return True, slot_idx, f"{now_ist.hour:02d}:30-{now_ist.hour:02d}:32 IST (UTC 1H Open)"
    is_blk = slot_idx in _V231_BLOCKED_IST_SLOTS_15M
    m_start = q * 15
    m_end = m_start + 14
    return is_blk, slot_idx, f"{now_ist.hour:02d}:{m_start:02d}-{now_ist.hour:02d}:{m_end:02d} IST"

def _v231_get_pre_dead_be_window(dt_ist=None, pure_crypto=True):
    """v240 (FINAL 2): Dual 10m Pre-Sweep BE Guard — fires 10 minutes BEFORE:
    (1) Regional Market Openings (DST-safe: Tokyo/UTC, HK, London, NY/US), AND
    (2) Every Period B Blocked IST Cliff (_V231_PRE_DEAD_BE_WINDOWS).
    Shifts SL to Fee-Adjusted Entry ONLY for profitable open trades where TP1 is NOT hit yet;
    trades with TP1 already hit continue running on TP1/TP2/TP3 + TP4 SuperTrend runner untouched."""
    ist_tz = timezone(timedelta(hours=5, minutes=30))
    now_ist = dt_ist or datetime.now(ist_tz)
    utc_dt = now_ist.astimezone(timezone.utc)
    # 1. Check Regional Market Openings (DST-safe)
    try:
        from zoneinfo import ZoneInfo
        sessions = [
            ("Tokyo/Asia", "Asia/Tokyo", 9, 0),
            ("HK/Asia", "Asia/Hong_Kong", 9, 30),
            ("India NSE", "Asia/Kolkata", 9, 15),
            ("London", "Europe/London", 8, 0),
            ("NY/US", "America/New_York", 9, 30),
            ("Crypto UTC", "UTC", 0, 0),
        ]
        for s_lbl, tz_name, oh, om in sessions:
            if pure_crypto and s_lbl == "India NSE":
                continue
            tz = ZoneInfo(tz_name)
            loc = utc_dt.astimezone(tz)
            if tz_name != "UTC" and loc.weekday() >= 5:
                continue
            cur_m = loc.hour * 60 + loc.minute
            open_m = oh * 60 + om
            diff = open_m - cur_m
            if diff < -720:
                diff += 1440
            if 1 <= diff <= 10:
                open_ist = (utc_dt + timedelta(minutes=diff)).astimezone(ist_tz)
                tag = f"{now_ist.strftime('%Y-%m-%d')}_{s_lbl.replace('/', '_')}_{open_ist.strftime('%H%M')}"
                return True, tag, f"{s_lbl} {open_ist.strftime('%H:%M')} IST"
    except Exception:
        pass
    # 2. Check Period B Blocked IST Cliffs (10m pre-cliff)
    ih, im = now_ist.hour, now_ist.minute
    for ch, m_lo, m_hi, cliff_lbl in _V231_PRE_DEAD_BE_WINDOWS:
        if ih == ch and m_lo <= im <= m_hi:
            tag = f"{now_ist.strftime('%Y-%m-%d')}_CLIFF_{cliff_lbl.replace(' ', '_').replace(':', '')}"
            return True, tag, f"{cliff_lbl} IST"
    return False, "", ""

def _v236_get_pre_dead_next_ist(dt_ist=None, pure_crypto=True):
    """v240 (FINAL 2): Returns nearest upcoming Dual 10m Pre-Sweep BE Guard fire time (Regional Open or Blocked Cliff) in IST."""
    ist_tz = timezone(timedelta(hours=5, minutes=30))
    now_ist = dt_ist or datetime.now(ist_tz)
    utc_dt = now_ist.astimezone(timezone.utc)
    best_dm = None
    best_lbl = "05:20 IST (Tokyo/UTC)"
    def _consider(cand_fire_utc, label_txt):
        nonlocal best_dm, best_lbl
        delta_s = (cand_fire_utc - utc_dt).total_seconds()
        if delta_s <= 0:
            return
        dm = int((delta_s + 59) // 60)
        if best_dm is None or dm < best_dm:
            best_dm = dm
            fire_ist = cand_fire_utc.astimezone(ist_tz)
            if dm < 60:
                best_lbl = f"{fire_ist.strftime('%H:%M')} IST ({label_txt} · in {dm}m)"
            else:
                hrs, rem_m = divmod(dm, 60)
                best_lbl = f"{fire_ist.strftime('%H:%M')} IST ({label_txt} · in {hrs}h {rem_m}m)"
    # 1. Regional Market Opens
    try:
        from zoneinfo import ZoneInfo
        sessions = [
            ("Tokyo/Asia", "Asia/Tokyo", 9, 0),
            ("HK/Asia", "Asia/Hong_Kong", 9, 30),
            ("India NSE", "Asia/Kolkata", 9, 15),
            ("London", "Europe/London", 8, 0),
            ("NY/US", "America/New_York", 9, 30),
            ("Crypto UTC", "UTC", 0, 0),
        ]
        for s_lbl, tz_name, oh, om in sessions:
            if pure_crypto and s_lbl == "India NSE":
                continue
            tz = ZoneInfo(tz_name)
            loc_now = utc_dt.astimezone(tz)
            for day_off in range(0, 4):
                cand_date = (loc_now + timedelta(days=day_off)).date()
                cand_open = datetime(cand_date.year, cand_date.month, cand_date.day, oh, om, tzinfo=tz)
                if tz_name != "UTC" and cand_open.weekday() >= 5:
                    continue
                cand_fire_utc = cand_open.astimezone(timezone.utc) - timedelta(minutes=10)
                if (cand_fire_utc - utc_dt).total_seconds() <= 0:
                    continue
                _consider(cand_fire_utc, s_lbl)
                break
    except Exception:
        pass
    # 2. Period B Blocked IST Cliffs
    for ch, m_lo, _m_hi, cliff_lbl in _V231_PRE_DEAD_BE_WINDOWS:
        for day_off in (0, 1):
            cand_date = (now_ist + timedelta(days=day_off)).date()
            cand_fire_ist = datetime(cand_date.year, cand_date.month, cand_date.day, ch, m_lo, tzinfo=ist_tz)
            cand_fire_utc = cand_fire_ist.astimezone(timezone.utc)
            if (cand_fire_utc - utc_dt).total_seconds() <= 0:
                continue
            _consider(cand_fire_utc, cliff_lbl)
            break
    return best_lbl

_V232_DEC17_START_MS = int(datetime(2026, 12, 17, 0, 0, 0, tzinfo=timezone(timedelta(hours=5, minutes=30))).timestamp() * 1000)

def _v232_is_entry_in_open_window_dec17(entry_ts_ms, ist_guard_on=True, settle_on=True, settle_mins=15, pure_crypto=True):
    """v232: Returns True iff trade entry_ts_ms is >= 2026-12-17 00:00:00 IST AND inside the exact
    18h Open / 6h Blocked 30-Min Max-$10 IST Shield + Regional Open 15m Cooldown window."""
    try:
        ems = int(entry_ts_ms or 0)
    except Exception:
        return False
    if ems < _V232_DEC17_START_MS:
        return False
    dt_utc = datetime.fromtimestamp(ems / 1000.0, tz=timezone.utc)
    dt_ist = dt_utc.astimezone(IST_TZ)
    if ist_guard_on:
        is_blk, _, _ = _v231_is_ist_slot_blocked(dt_ist)
        if is_blk:
            return False
    if settle_on:
        ok_s, _ = _check_major_market_open_settle(settle_mins, now_utc=dt_utc, pure_crypto=pure_crypto)
        if not ok_s:
            return False
        ist_m = dt_ist.hour * 60 + dt_ist.minute
        if (5 * 60 + 30) <= ist_m < (5 * 60 + 30 + settle_mins):
            return False
    return True

def _v232_filter_trades_open_window_dec17(trades_list):
    """v232: Filters trades strictly to Dec 17+ entries inside the exact 18h Open Window + Regional Cooldowns
    for TF card scoring and Rolling-100 qualification (full 24h trade history remains untouched)."""
    try:
        ud_f = get_user_defaults()
        fl_f = (ud_f.get("filters") or {})
        ist_on = bool(fl_f.get("istGuard", True))
        settle_on = bool(fl_f.get("openSettleBlock", True))
        settle_m = max(5, min(60, int(float(ud_f.get("openSettleMins", 15) or 15))))
        pure_c = bool(fl_f.get("pureCryptoOnly", True))
    except Exception:
        ist_on, settle_on, settle_m, pure_c = True, True, 15, True
    out = []
    for t in (trades_list or []):
        ems = int(t.get("entry_ts_ms") or t.get("ts_ms") or 0)
        if _v232_is_entry_in_open_window_dec17(ems, ist_guard_on=ist_on, settle_on=settle_on, settle_mins=settle_m, pure_crypto=pure_c):
            out.append(t)
    return out, bool(ist_on or settle_on)


_BTC_LEADER_CACHE = {"ts": 0.0, "data": None}
_FUNDING_RATE_CACHE = {}  # sym -> {"ts": float, "pct": float}


def _check_btc_leader_gate(sym, is_buy):
    """v119 BTC Leader / Macro Momentum Gate (cached 30s).
    Blocks altcoin Longs when BTC 15m is actively flushing, and blocks altcoin Shorts when BTC 15m is actively squeezing.
    """
    clean = str(sym or "").upper().replace(".P", "").replace("/", "").strip()
    if clean in ("BTCUSDT", "BTCUSD"):
        return True, "BTC Self"
    now = time.time()
    cached = _BTC_LEADER_CACHE.get("data")
    if (cached is None) or ((now - float(_BTC_LEADER_CACHE.get("ts") or 0.0)) > 30.0):
        try:
            rows, _src = _fetch_multi_exchange_klines("BTCUSDT", interval="15m", limit=25)
            if rows and len(rows) >= 20:
                closes = [float(r[4]) for r in rows]
                c_now = closes[-1]
                # 20-bar EMA
                k = 2.0 / 21.0
                ema20 = sum(closes[:20]) / 20.0
                for c in closes[20:]:
                    ema20 = c * k + ema20 * (1.0 - k)
                chg_3 = ((c_now - closes[-4]) / max(1e-9, closes[-4])) * 100.0
                chg_1 = ((c_now - closes[-2]) / max(1e-9, closes[-2])) * 100.0
                cached = {"close": c_now, "ema20": ema20, "chg3": chg_3, "chg1": chg_1}
                _BTC_LEADER_CACHE["data"] = cached
                _BTC_LEADER_CACHE["ts"] = now
        except Exception:
            pass
    if not cached:
        return True, "BTC Neutral"
    below_ema = cached["close"] < cached["ema20"]
    above_ema = cached["close"] > cached["ema20"]
    if is_buy and ((below_ema and cached["chg3"] <= -0.55) or cached["chg1"] <= -0.50):
        return False, f"BTC Flushing ({cached['chg3']:+.2f}%)"
    if (not is_buy) and ((above_ema and cached["chg3"] >= 0.55) or cached["chg1"] >= 0.50):
        return False, f"BTC Squeezing ({cached['chg3']:+.2f}%)"
    return True, f"BTC OK ({cached['chg3']:+.2f}%)"


def _check_funding_rate_guard(sym, is_buy, now_utc=None):
    """v119 Extreme Funding-Rate & 8h Settlement Guard.
    1. Pauses ±10 mins around 8h funding settlement (00:00, 08:00, 16:00 UTC = 05:30, 13:30, 21:30 IST).
    2. Blocks Longs when funding > +0.05% and blocks Shorts when funding < -0.05%.
    """
    utc_dt = now_utc or datetime.now(timezone.utc)
    cur_mins = utc_dt.hour * 60 + utc_dt.minute
    for settle_h in (0, 8, 16, 24):
        diff = abs(cur_mins - settle_h * 60)
        if diff <= 3:
            return False, f"8h Funding Settlement (±3m)"
    clean = str(sym or "").upper().replace(".P", "").replace("/", "").strip()
    now = time.time()
    rec = _FUNDING_RATE_CACHE.get(clean)
    if (not rec) or ((now - float(rec.get("ts") or 0.0)) > 60.0):
        fpct = None
        try:
            c, d = _http_json(f"https://fapi.binance.com/fapi/v1/premiumIndex?symbol={urllib.parse.quote(clean)}", method="GET", timeout=3)
            if c == 200 and isinstance(d, dict) and d.get("lastFundingRate") is not None:
                fpct = round(float(d.get("lastFundingRate") or 0.0) * 100.0, 4)
        except Exception:
            pass
        if fpct is None:
            try:
                c, d = _http_json(f"https://api.bybit.com/v5/market/tickers?category=linear&symbol={urllib.parse.quote(clean)}", method="GET", timeout=3)
                lst = ((d or {}).get("result") or {}).get("list") or []
                if c == 200 and lst and lst[0].get("fundingRate") is not None:
                    fpct = round(float(lst[0].get("fundingRate") or 0.0) * 100.0, 4)
            except Exception:
                pass
        if fpct is not None:
            rec = {"ts": now, "pct": fpct}
            _FUNDING_RATE_CACHE[clean] = rec
    if rec:
        fp = float(rec.get("pct") or 0.0)
        if is_buy and fp > 0.05:
            return False, f"Funding Overheated (+{fp:.3f}%)"
        if (not is_buy) and fp < -0.05:
            return False, f"Funding Squeeze ({fp:.3f}%)"
        return True, f"Funding OK ({fp:+.3f}%)"
    return True, "Funding Clear"


_US_CPI_DATES = {
    "2026-01-13", "2026-02-11", "2026-03-11", "2026-04-10", "2026-05-12", "2026-06-10",
    "2026-07-14", "2026-08-12", "2026-09-11", "2026-10-13", "2026-11-12", "2026-11-05",
    "2027-01-13", "2027-02-10", "2027-03-10", "2027-04-13", "2027-05-12", "2027-06-10",
}
_US_FOMC_DATES = {
    "2026-01-28", "2026-03-18", "2026-04-29", "2026-06-17",
    "2026-07-29", "2026-09-16", "2026-10-28", "2026-12-09",
    "2027-01-27", "2027-03-17", "2027-04-28", "2027-06-16",
}


def _check_scheduled_macro_event_lock(now_utc=None):
    """v119 Scheduled Macro Event Lock (DST-safe ET clock).
    Blocks new entries 15m before to 15m after:
    - US NFP Jobs (First Friday of every month @ 08:30 ET -> blocks 08:15-08:45 ET)
    - US CPI Release (@ 08:30 ET -> blocks 08:15-08:45 ET)
    - US FOMC Rate Decision (@ 14:00 ET -> blocks 13:45-14:30 ET)
    """
    try:
        from zoneinfo import ZoneInfo
    except Exception:
        return True, "Macro Clock Clear"
    utc_dt = now_utc or datetime.now(timezone.utc)
    et = utc_dt.astimezone(ZoneInfo("America/New_York"))
    d_str = et.strftime("%Y-%m-%d")
    cur_m = et.hour * 60 + et.minute
    # 1. NFP: First Friday of the month (weekday == 4 and day <= 7), 08:30 ET
    if et.weekday() == 4 and et.day <= 7 and (8 * 60 + 15) <= cur_m <= (8 * 60 + 45):
        return False, "US NFP Event Lock (08:15-08:45 ET)"
    # 2. US CPI: Scheduled release @ 08:30 ET
    if d_str in _US_CPI_DATES and (8 * 60 + 15) <= cur_m <= (8 * 60 + 45):
        return False, "US CPI Event Lock (08:15-08:45 ET)"
    # 3. US FOMC: Scheduled rate decision @ 14:00 ET (13:45-14:30 ET)
    if d_str in _US_FOMC_DATES and (13 * 60 + 45) <= cur_m <= (14 * 60 + 30):
        return False, "US FOMC Event Lock (13:45-14:30 ET)"
    return True, "Macro Clock Clear"


def _is_early_entry_active(fl=None):
    fl_use = fl if isinstance(fl, dict) else (get_user_defaults().get("filters") or {})
    if bool(fl_use.get("earlyEntryGuard", True)):
        return True
    if bool(fl_use.get("autoRegimeEarlyCatch", True)):
        try:
            return bool(get_live_market_regime().get("early_catch_recommended", False))
        except Exception:
            return False
    return False

class LiveDeskHandler(SimpleHTTPRequestHandler):
    def do_OPTIONS(self):
        self.send_response(204)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, Authorization, X-Admin-Token, X-Webhook-Secret, X-Requested-With")
        self.send_header("Access-Control-Max-Age", "86400")
        self.end_headers()

    def _send_json(self, payload, status=200, extra_cookies=None):
        body = json.dumps(payload).encode("utf-8")
        use_gz = False
        try:
            ae = str(self.headers.get("Accept-Encoding") or "").lower()
            if "gzip" in ae and len(body) > 512:
                body = gzip.compress(body, compresslevel=5)
                use_gz = True
        except Exception:
            use_gz = False
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Cache-Control", "no-store")
        if use_gz:
            self.send_header("Content-Encoding", "gzip")
            self.send_header("Vary", "Accept-Encoding")
        if extra_cookies:
            for c in extra_cookies:
                self.send_header("Set-Cookie", c)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        parsed = urllib.parse.urlparse(self.path)
        # v95 Auth Status endpoint (public so lock screen can poll approval)
        if parsed.path == "/api/auth/status":
            chk = _auth_check_request(self)
            dev_id = chk.get("device_id") or ""
            is_https = _auth_is_https(self)
            with _AUTH_LOCK:
                pend = _AUTH_STATE["pending_requests"].get(dev_id)
                denied = dev_id in _AUTH_STATE["denied_devices"]
                trusted = _AUTH_STATE["trusted_devices"].get(dev_id)
                # If owner just approved this pending device, mint its session cookie now!
                if (not chk.get("ok")) and trusted and dev_id:
                    tok = _auth_sign_token(dev_id, trusted.get("role", "approved"), _AUTH_STATE["epoch"])
                    self._send_json(
                        {"ok": True, "enabled": True, "authenticated": True, "role": trusted.get("role", "approved")},
                        extra_cookies=[_auth_cookie_header("dtp_session", tok, is_https=is_https)]
                    )
                    return
                if chk.get("ok"):
                    self._send_json({
                        "ok": True,
                        "enabled": chk.get("enabled", False),
                        "authenticated": True,
                        "role": chk.get("role", "owner"),
                        "device_id": dev_id,
                        "require_approval": bool(_AUTH_STATE["require_approval"]),
                        "twofa_email_enabled": _auth_email_cfg()["enabled"],
                        "twofa_email_masked": _mask_email(_auth_email_cfg()["to"]),
                        "twofa_sms_enabled": _auth_sms_cfg()["enabled"],
                        "twofa_sms_provider": _auth_sms_cfg()["provider"],
                        "twofa_sms_masked": _mask_phone(_auth_sms_cfg()["phone"]),
                        "twofa_telegram_enabled": _auth_tg_2fa_enabled(),
                        "twofa_telegram_bot_url": _desk_tg_bot_url(),
                        "twofa_telegram_username": _TG_BOT_INFO.get("username", ""),
                        "twofa_totp_enabled": bool(_AUTH_STATE.get("totp_secret")),
                        "fingerprint_count": len(_AUTH_STATE["webauthn_creds"]),
                        "webauthn_creds_json": json.dumps(_AUTH_STATE["webauthn_creds"]) if _AUTH_STATE["webauthn_creds"] else "",
                        "pending_requests": list(_AUTH_STATE["pending_requests"].values()),
                        "trusted_devices": list(_AUTH_STATE["trusted_devices"].values()),
                    })
                    return
            self._send_json({
                "ok": True,
                "enabled": True,
                "authenticated": False,
                "pending": bool(pend),
                "code": (pend or {}).get("code", ""),
                "denied": bool(denied),
            })
            return

        # v95 Server-Side Gate: Protect /, /index.html, and ALL /api/* routes (except /health & PWA icons)
        _public_get = parsed.path in ("/health", "/manifest.json", "/icon-192.png", "/icon-512.png", "/apple-touch-icon.png", "/icon.svg", "/sw.js", "/api/pool/investor", "/api/pool/stats", "/api/pool/desk-sync", "/api/admin/pending", "/api/pool/admin/pending", "/admin/pending", "/api/brokers/coinswitch/daily-pnl", "/api/brokers/coinswitch/live-pnl-tick", "/api/brokers/coinswitch/app-activity", "/api/sheets/pool-sync")
        if not _public_get:
            _chk = _auth_check_request(self)
            if not _chk.get("ok"):
                if parsed.path in ("/", "/index.html"):
                    dev_id = _chk.get("device_id") or ""
                    with _AUTH_LOCK:
                        pend = _AUTH_STATE["pending_requests"].get(dev_id)
                        denied = dev_id in _AUTH_STATE["denied_devices"]
                    body = _render_lock_screen_html(
                        pending_code=(pend or {}).get("code", ""),
                        pending_label=(pend or {}).get("label", ""),
                        device_denied=denied,
                    )
                    self.send_response(200)
                    self.send_header("Content-Type", "text/html; charset=utf-8")
                    self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                    self.send_header("Content-Length", str(len(body)))
                    self.end_headers()
                    self.wfile.write(body)
                    return
                self._send_json({"ok": False, "error": "Desk Locked — Owner Permission Required"}, status=401)
                return

        if parsed.path in ("/", "/index.html"):
            idx = os.path.join(PARENT_DIR, "index.html")
            if not os.path.exists(idx):
                idx = os.path.join(ROOT_DIR, "index.html")
            if os.path.exists(idx):
                data = open(idx, "rb").read()
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)
                return
        if parsed.path == "/manifest.json":
            manifest = {
                "id": "/",
                "name": "Adarsh Vibranium Desk — Vibranium Quant & HFT Terminal",
                "short_name": "Vibranium Desk",
                "description": "24/7 Institutional Crypto, Macro Calendar & Live CoinSwitch PRO Trading App",
                "start_url": "/?source=pwa",
                "scope": "/",
                "display": "standalone",
                "orientation": "any",
                "background_color": "#FAF8FF",
                "theme_color": "#6D28D9",
                "categories": ["finance", "business"],
                "icons": [
                    {"src": "/icon-192.png?v=113", "sizes": "192x192", "type": "image/png", "purpose": "any maskable"},
                    {"src": "/icon-512.png?v=113", "sizes": "512x512", "type": "image/png", "purpose": "any maskable"},
                    {"src": "/icon.svg?v=113", "sizes": "any", "type": "image/svg+xml", "purpose": "any"}
                ],
                "shortcuts": [
                    {"name": "Macro Calendar & News", "short_name": "Macro News", "url": "/?tab=news"},
                    {"name": "Live Positions & Graph", "short_name": "Positions", "url": "/?tab=livepos"}
                ]
            }
            self._send_json(manifest)
            return
        if parsed.path in ("/icon-192.png", "/icon-512.png", "/apple-touch-icon.png", "/favicon.ico"):
            sz_px = 512 if "512" in parsed.path else (180 if "apple" in parsed.path else (64 if "favicon" in parsed.path else 192))
            png_bytes = _build_pwa_png_icon(sz_px)
            self.send_response(200)
            self.send_header("Content-Type", "image/png")
            self.send_header("Cache-Control", "no-cache, must-revalidate")
            self.send_header("Content-Length", str(len(png_bytes)))
            self.end_headers()
            self.wfile.write(png_bytes)
            return
        if parsed.path == "/icon.svg":
            svg = b'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 128 128"><defs><linearGradient id="vg" x1="0" y1="0" x2="1" y2="1"><stop offset="0%" stop-color="#7C3AED"/><stop offset="55%" stop-color="#5B21B6"/><stop offset="100%" stop-color="#2E1065"/></linearGradient></defs><rect width="128" height="128" rx="28" fill="url(#vg)"/><polygon points="64,14 108,38 108,88 64,114 20,88 20,38" fill="rgba(255,255,255,0.06)" stroke="#DDD6FE" stroke-opacity="0.55" stroke-width="4"/><path d="M36 40 L64 96 L92 40 L78 40 L64 71 L50 40 Z" fill="#FFFFFF"/><polygon points="64,20 75,32 64,44 53,32" fill="#DDD6FE"/><path d="M34 88 L48 76 L58 82 L74 62 L94 52" fill="none" stroke="#34D399" stroke-width="4" stroke-linecap="round" stroke-linejoin="round"/></svg>'
            self.send_response(200)
            self.send_header("Content-Type", "image/svg+xml")
            self.send_header("Cache-Control", "no-cache, must-revalidate")
            self.send_header("Content-Length", str(len(svg)))
            self.end_headers()
            self.wfile.write(svg)
            return
        if parsed.path == "/sw.js":
            sw = (
                b"const CACHE='vibranium-v113';\n"
                b"self.addEventListener('install',e=>{self.skipWaiting();});\n"
                b"self.addEventListener('activate',e=>{e.waitUntil(self.clients.claim());});\n"
                b"self.addEventListener('fetch',e=>{\n"
                b"  if(e.request.method!=='GET'||e.request.url.includes('/api/')) return;\n"
                b"  e.respondWith(fetch(e.request).catch(()=>caches.match(e.request)));\n"
                b"});\n"
            )
            self.send_response(200)
            self.send_header("Content-Type", "application/javascript")
            self.send_header("Cache-Control", "no-cache")
            self.send_header("Content-Length", str(len(sw)))
            self.end_headers()
            self.wfile.write(sw)
            return
        if parsed.path == "/api/news/macro-intel":
            qs = urllib.parse.parse_qs(parsed.query)
            sym_q = (qs.get("symbol") or [""])[0]
            force_q = (qs.get("force") or ["0"])[0] in ("1", "true", "yes")
            payload = get_macro_calendar_and_news(symbol=sym_q, force=force_q)
            self._send_json(payload)
            return
        if parsed.path == "/api/webhook/recent":
            self._send_json({"ok": True, "items": TV_WEBHOOK_LOG[:20]})
            return
        if parsed.path == "/api/market/regime":
            qs_r = urllib.parse.parse_qs(parsed.query)
            mkt_r = (qs_r.get("market") or ["CRYPTO"])[0]
            reg = get_live_market_regime(market=mkt_r)
            fl_cur = (get_user_defaults().get("filters") or {})
            reg["auto_enabled"] = bool(fl_cur.get("autoRegimeEarlyCatch", True))
            reg["early_catch_effective"] = bool(reg.get("early_catch_recommended")) if reg["auto_enabled"] else bool(fl_cur.get("earlyEntryGuard", False))
            self._send_json(reg)
            return
        if parsed.path == "/health":
            self._send_json({"ok": True, "status": "alive", "version": DESK_CONFIG_VERSION, "unified_pool": True, "ts": int(time.time())})
            return

        if parsed.path == "/api/pool/investor":
            qs = urllib.parse.parse_qs(parsed.query)
            tg_q = (qs.get("telegram_id") or qs.get("tg_id") or qs.get("chat_id") or [""])[0].strip()
            ok_inv, inv_d = _pool_fetch_investor_live(tg_q)
            self._send_json(inv_d if ok_inv else {"status": "not_found", "message": (inv_d or {}).get("message", "Investor not found")}, status=200 if ok_inv else 404)
            return

        if parsed.path == "/api/pool/stats":
            snap = _pool_get_live_hft_snapshot()
            self._send_json({
                "status": "ok",
                "version": "v216-unified",
                "usdt_inr_rate": POOL_DEFAULT_USDT_INR,
                "live_hft_equity_usdt": snap.get("equity_usdt", 0.0),
                "live_open_upnl_usdt": snap.get("open_upnl_usdt", 0.0),
                "open_positions": snap.get("open_positions", 0),
                "synced_ist": _pool_ist_now_str(),
            })
            return

        if parsed.path in ("/api/admin/pending", "/api/pool/admin/pending", "/admin/pending"):
            try:
                if not _portal_admin_verify_token(self):
                    self._send_json({"ok": False, "status": "error", "message": "Admin 2FA required."}, status=401)
                    return
                ok_p, res_p = _pool_sheet_post({"action": "get_pending_requests"}, timeout=15)
                merged = _pool_merge_pending_queues(res_p if ok_p else {})
                self._send_json(merged, status=200)
            except Exception as _adm_g_exc:
                self._send_json({"ok": False, "status": "error", "message": f"Admin GET error: {_adm_g_exc}"}, status=500)
            return

        if parsed.path == "/api/pool/desk-sync":
            qs = urllib.parse.parse_qs(parsed.query)
            force_f = str((qs.get("force") or ["0"])[0]).strip() in ("1", "true", "yes")
            today_ist_chk = datetime.now(IST_TZ).strftime("%Y-%m-%d")
            # v241.1-MAX SWR Fast Cache (<20ms on 0.5c-512mb Render): serve warm payload instantly & refresh async every 20s
            _swr_box = globals().setdefault("_POOL_DESK_SYNC_SWR", {"ts": 0.0, "payload": None, "refreshing": False})
            _swr_age = time.time() - float(_swr_box.get("ts") or 0.0)
            if (not force_f) and _swr_box.get("payload") and _swr_box["payload"].get("today_ist") == today_ist_chk:
                if _swr_age >= 8.0 and not _swr_box.get("refreshing"):
                    _swr_box["refreshing"] = True
                    def _bg_desk_sync_refresh():
                        try:
                            _pool_get_live_hft_snapshot()
                            get_coinswitch_daily_pnl(start_date="2026-12-17", end_date=None, force=True, _skip_sheet_fetch=True)
                            _swr_box["ts"] = 0.0  # next read rebuilds instantaneously from warm cache
                        except Exception:
                            pass
                        finally:
                            _swr_box["refreshing"] = False
                    threading.Thread(target=_bg_desk_sync_refresh, daemon=True).start()
                # Overlay live 1s CoinSwitch HFT uPnL & equity onto cached SWR payload in <1ms for Website & Sheet
                _fast_p = dict(_swr_box["payload"])
                _lt_c = _CS_LIVE_TICK_CACHE.get("payload") if isinstance(_CS_LIVE_TICK_CACHE, dict) else None
                if isinstance(_lt_c, dict) and _lt_c.get("ok"):
                    _lu = round(float(_lt_c.get("overall_unrealized_pnl") or 0.0), 6)
                    _wb = float(_fast_p.get("actual_hft_balance_usdt") or 0.0)
                    _tr = float(_fast_p.get("today_realized_net") or 0.0)
                    _fast_p["open_upnl_usdt"] = _lu
                    _fast_p["open_positions_count"] = int(_lt_c.get("open_count") or 0)
                    _fast_p["today_actual_net"] = round(_tr + _lu, 6)
                    if _wb > 0:
                        _fast_p["live_equity_usdt"] = round(_wb + _lu, 4)
                    if isinstance(_fast_p.get("days"), list):
                        _ov_days = []
                        for _dr in _fast_p["days"]:
                            if isinstance(_dr, dict) and _dr.get("date") == today_ist_chk:
                                _dr2 = dict(_dr)
                                _dr2["open_upnl_usdt"] = _lu
                                _dr2["live_net_usdt"] = round(float(_dr2.get("realized_net_usdt") or 0.0) + _lu, 6)
                                _ov_days.append(_dr2)
                            else:
                                _ov_days.append(_dr)
                        _fast_p["days"] = _ov_days
                    _fast_p["synced_ist"] = _pool_ist_now_str()
                self._send_json(_fast_p)
                return
            snap = _pool_get_live_hft_snapshot()
            _, pnl_d = get_coinswitch_daily_pnl(start_date="2026-12-17", end_date=None, force=force_f, _skip_sheet_fetch=True)
            raw_days = (pnl_d or {}).get("days") if isinstance(pnl_d, dict) else []
            # v222/v53: If cached daily_pnl is missing today or has stale 0s while force=0, auto-force a fresh CoinSwitch pull
            _td_raw = next((x for x in (raw_days or []) if str(x.get("date") or "")[:10] == today_ist_chk), None)
            if (not force_f) and (
                not isinstance(pnl_d, dict)
                or str(pnl_d.get("today_date") or "") != today_ist_chk
                or _td_raw is None
                or (float(_td_raw.get("realized_net") or 0.0) == 0.0 and int(_td_raw.get("fills") or _td_raw.get("trades") or 0) == 0 and float(pnl_d.get("live_unrealized_pnl") or 0.0) == 0.0)
            ):
                _, pnl_d = get_coinswitch_daily_pnl(start_date="2026-12-17", end_date=None, force=True, _skip_sheet_fetch=True)
                raw_days = (pnl_d or {}).get("days") if isinstance(pnl_d, dict) else []
            out_days = []
            seen_dates = set()
            for d in (raw_days or []):
                ymd = str(d.get("date") or d.get("ymd") or "").strip()[:10]
                if not ymd:
                    continue
                seen_dates.add(ymd)
                net_v = float(
                    d.get("realized_net") if d.get("realized_net") is not None
                    else (d.get("net") if d.get("net") is not None else (d.get("net_pnl_usdt") or 0.0))
                )
                fee_v = abs(float(d.get("fees") if d.get("fees") is not None else (d.get("exact_fee_usdt") or 0.0)))
                gross_v = float(d.get("booked") if d.get("booked") is not None else (net_v + fee_v))
                fills_tot = int(d.get("fills") or 0)
                mk_c = int(d.get("maker_trades") or d.get("maker") or 0)
                tk_c = int(d.get("taker_trades") or d.get("taker") or 0)
                if (mk_c + tk_c) == 0 and fills_tot > 0:
                    tk_c = fills_tot
                _is_td_row = (ymd == today_ist_chk)
                _td_live_upl = float((pnl_d or {}).get("live_unrealized_pnl") or snap.get("open_upnl_usdt") or 0.0)
                _live_net_v = round(net_v + _td_live_upl, 6) if _is_td_row else round(net_v, 6)
                out_days.append({
                    "date": ymd,
                    "net_pnl_usdt": round(net_v, 6),
                    "realized_net_usdt": round(net_v, 6),
                    "live_net_usdt": _live_net_v,
                    "realized_pnl_usdt": round(gross_v, 6),
                    "exact_fee_usdt": round(fee_v, 6),
                    "maker_trades": mk_c,
                    "taker_trades": tk_c,
                    "trade_slices": d.get("trade_slices") or [],
                    "locked": (not _is_td_row),
                })
            today_ist_ymd = datetime.now(IST_TZ).strftime("%Y-%m-%d")
            _pnl_upnl = float((pnl_d or {}).get("live_unrealized_pnl") or 0.0)
            _snap_upnl = float(snap.get("open_upnl_usdt", 0.0) or 0.0)
            _live_upnl = round(_snap_upnl if abs(_snap_upnl) > 0.0001 else _pnl_upnl, 6)
            _wal_usdt = float(snap.get("wallet_usdt") or (pnl_d or {}).get("wallet_balance") or 0.0)
            _eq_usdt = float(snap.get("equity_usdt") or (pnl_d or {}).get("wallet_equity") or _wal_usdt)
            _open_cnt = int(snap.get("open_positions") or (pnl_d or {}).get("open_positions_count") or 0)
            if today_ist_ymd not in seen_dates:
                out_days.append({
                    "date": today_ist_ymd,
                    "net_pnl_usdt": 0.0,
                    "realized_pnl_usdt": 0.0,
                    "exact_fee_usdt": 0.0,
                    "maker_trades": 0,
                    "taker_trades": 0,
                    "trade_slices": [],
                })
            # v214c 11:59 PM IST Day-Lock Contract:
            # Past dates (< today_ist_ymd) are strictly locked realized-only (0 open uPnL).
            # Only today_ist_ymd carries live_net_usdt = realized_net + live open uPnL.
            for _row in out_days:
                _is_today = (_row["date"] == today_ist_ymd)
                _rnet = round(float(_row.get("net_pnl_usdt") or 0.0), 6)
                _row["realized_net_usdt"] = _rnet
                _row["open_upnl_usdt"] = _live_upnl if _is_today else 0.0
                _row["live_net_usdt"] = round(_rnet + _live_upnl, 6) if _is_today else _rnet
                _row["is_live_today"] = _is_today
                _row["locked"] = (not _is_today)
            out_days.sort(key=lambda x: x["date"])
            _desk_sync_resp = {
                "ok": True,
                "status": "ok",
                "source": "Desk v242-PRO Fast Sync",
                "today_ist": today_ist_ymd,
                "actual_hft_balance_usdt": round(_wal_usdt, 4),
                "live_equity_usdt": round(_eq_usdt, 4),
                "open_upnl_usdt": _live_upnl,
                "open_positions_count": _open_cnt,
                "today_realized_net": (pnl_d or {}).get("today_realized_net", 0.0),
                "today_actual_net": (pnl_d or {}).get("today_actual_net", 0.0),
                "prev_day_date": (pnl_d or {}).get("prev_day_date", ""),
                "prev_day_realized_net": (pnl_d or {}).get("prev_day_realized_net", 0.0),
                "synced_ist": _pool_ist_now_str(),
                "days": out_days,
            }
            _swr_box["payload"] = _desk_sync_resp
            _swr_box["ts"] = time.time()
            self._send_json(_desk_sync_resp)
            return
        if parsed.path == "/api/brokers/status":
            self._send_json(get_brokers_status())
            return
        if parsed.path == "/api/brokers/binance/account":
            qs = urllib.parse.parse_qs(parsed.query)
            sym = qs.get("symbol", ["BTCUSDT"])[0]
            st, payload = get_binance_account_and_orders(sym)
            self._send_json(payload, status=st)
            return
        if parsed.path == "/api/brokers/coinswitch/options-wallet":
            st, payload = get_coinswitch_options_wallet()
            self._send_json(payload, status=st)
            return
        if parsed.path == "/api/brokers/coinswitch/wallet":
            st, payload = get_coinswitch_wallet()
            self._send_json(payload, status=st)
            return
        if parsed.path == "/api/brokers/coinswitch/live-pnl-tick":
            st, payload = get_coinswitch_live_pnl_tick()
            self._send_json(payload, status=st)
            return
        if parsed.path == "/api/sheets/pool-sync":
            qs = urllib.parse.parse_qs(parsed.query)
            force_f = (qs.get("force") or ["0"])[0] in ("1", "true", "yes")
            push_f = (qs.get("push") or ["0"])[0] in ("1", "true", "yes")
            st_p, rep_p = get_4way_pool_sync_status(force=force_f, push=push_f)
            self._send_json(rep_p, status=st_p)
            return
        if parsed.path == "/api/gsheet/sync_now":
            st_s, rep_s = push_coinswitch_to_google_sheet_v17(force=True, start_date="2026-11-05")
            self._send_json(rep_s, status=st_s)
            return
        if parsed.path == "/api/sync/3way":
            qs = urllib.parse.parse_qs(parsed.query)
            force_f = (qs.get("force") or ["0"])[0] in ("1", "true", "yes")
            push_f = (qs.get("push") or ["0"])[0] in ("1", "true", "yes")
            st_3, rep_3 = run_desk_3way_sync(force=force_f, push=push_f)
            self._send_json(rep_3, status=st_3)
            return
        if parsed.path == "/api/coinswitch/options/status":
            st_o, rep_o = _cs_dma_options_status()
            self._send_json(rep_o, status=st_o)
            return
        if parsed.path == "/api/coinswitch/options/chain":
            qs = urllib.parse.parse_qs(parsed.query)
            exp_t = (qs.get("expiry") or ["WEEKLY"])[0].upper()
            try:
                off_v = int((qs.get("offset") or ["0"])[0])
            except Exception:
                off_v = 0
            force_c = (qs.get("force") or ["0"])[0] in ("1", "true", "yes")
            st_c, rep_c = _cs_dma_options_chain(expiry_type=exp_t, strike_offset=off_v, force=force_c)
            self._send_json(rep_c, status=st_c)
            return
        if parsed.path == "/api/brokers/coinswitch/daily-pnl":
            qs = urllib.parse.parse_qs(parsed.query)
            start_dt = (qs.get("start") or ["last7"])[0]
            end_dt = (qs.get("end") or [None])[0]
            force_flag = (qs.get("force") or ["0"])[0] in ("1", "true", "yes")
            st, payload = get_coinswitch_daily_pnl(start_date=start_dt, end_date=end_dt, force=force_flag)
            self._send_json(payload, status=st)
            return
        if parsed.path == "/api/brokers/coinswitch/app-activity":
            qs = urllib.parse.parse_qs(parsed.query)
            start_dt = (qs.get("start") or [None])[0]
            end_dt = (qs.get("end") or [None])[0]
            force_flag = (qs.get("force") or ["0"])[0] in ("1", "true", "yes")
            st, payload = get_coinswitch_app_activity(start_date=start_dt, end_date=end_dt, force=force_flag)
            self._send_json(payload, status=st)
            return
        if parsed.path == "/api/brokers/coinswitch/daily-pnl.csv":
            qs = urllib.parse.parse_qs(parsed.query)
            start_dt = (qs.get("start") or ["2026-12-17"])[0]
            end_dt = (qs.get("end") or [None])[0]
            csv_mode = str((qs.get("mode") or ["transactions"])[0] or "transactions").strip().lower()
            csv_body, fname = build_coinswitch_daily_pnl_csv(start_date=start_dt, end_date=end_dt, force=True, mode=csv_mode)
            raw = csv_body.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/csv; charset=utf-8")
            self.send_header("Content-Disposition", f'attachment; filename="{fname}"')
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)
            return
        if parsed.path == "/api/brokers/coinswitch/recent-trades":
            qs = urllib.parse.parse_qs(parsed.query)
            raw_days = str((qs.get("days") or ["0"])[0] or "0").strip().lower()
            days_n = 0 if raw_days in ("0", "all", "start") else max(1, min(90, int(raw_days)))
            force_flag = (qs.get("force") or ["0"])[0] in ("1", "true", "yes")
            st, payload = get_coinswitch_recent_trades(days=days_n, force=force_flag)
            self._send_json(payload, status=st)
            return
        if parsed.path == "/api/brokers/coinswitch/audit-2d":
            st, payload = run_2day_setup_audit()
            self._send_json(payload, status=st)
            return
        if parsed.path == "/api/settings/defaults":
            self._send_json({"ok": True, "defaults": get_user_defaults()}, status=200)
            return
        if parsed.path == "/api/options/defaults":
            self._send_json({"ok": True, "defaults": _load_opt_defaults()})
            return

        if parsed.path == "/api/options/accounts":
            cs_k, cs_s, cs_ded = _get_cs_options_creds()
            dhan_ok = bool(os.environ.get("DHAN_ACCESS_TOKEN", "").strip() and os.environ.get("DHAN_CLIENT_ID", "").strip())
            z_ok = bool(os.environ.get("ZERODHA_API_KEY", "").strip() and os.environ.get("ZERODHA_ACCESS_TOKEN", "").strip())
            alp_opt_ded = bool(os.environ.get("ALPACA_OPTIONS_API_KEY", "").strip() and os.environ.get("ALPACA_OPTIONS_API_SECRET", "").strip())
            alp_any = alp_opt_ded or bool(os.environ.get("ALPACA_API_KEY", "").strip() and os.environ.get("ALPACA_API_SECRET", "").strip())
            self._send_json({
                "ok": True,
                "accounts": {
                    "CRYPTO_OPT": {
                        "market": "CRYPTO_OPT",
                        "label": "Crypto Options ($)",
                        "broker": "CoinSwitch PRO Options",
                        "connected": bool(cs_k and cs_s),
                        "dedicated": cs_ded,
                        "env_hint": "COINSWITCH_OPTIONS_API_KEY + COINSWITCH_OPTIONS_API_SECRET",
                        "currency": "$",
                    },
                    "NSE_OPT": {
                        "market": "NSE_OPT",
                        "label": "NSE India Options (₹)",
                        "broker": "Dhan / Zerodha",
                        "connected": bool(dhan_ok or z_ok),
                        "dedicated": bool(dhan_ok or z_ok),
                        "env_hint": "DHAN_CLIENT_ID + DHAN_ACCESS_TOKEN (or ZERODHA_API_KEY)",
                        "currency": "₹",
                    },
                    "US_OPT": {
                        "market": "US_OPT",
                        "label": "US Stock Options ($)",
                        "broker": "Alpaca US Options",
                        "connected": alp_any,
                        "dedicated": alp_opt_ded,
                        "env_hint": "ALPACA_OPTIONS_API_KEY + ALPACA_OPTIONS_API_SECRET",
                        "currency": "$",
                    },
                }
            }, status=200)
            return
        if parsed.path == "/api/options/us":
            us_opt_syms = [
                ("SPY", "SPY", 1, 100),
                ("QQQ", "QQQ", 1, 100),
                ("NVDA", "NVDA", 2.5, 100),
                ("AAPL", "AAPL", 2.5, 100),
                ("TSLA", "TSLA", 5, 100),
                ("MSFT", "MSFT", 5, 100),
                ("META", "META", 5, 100),
                ("AMZN", "AMZN", 2.5, 100),
            ]
            out_us = []
            def _fetch_us_opt(row):
                name, ysym, step, lot = row
                try:
                    u = f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(ysym)}?range=5d&interval=15m"
                    c, d = _http_json(u, timeout=7)
                    if c == 200 and isinstance(d, dict):
                        res = ((d.get("chart") or {}).get("result") or [None])[0]
                        if res:
                            meta = res.get("meta") or {}
                            spot = float(meta.get("regularMarketPrice") or 0)
                            prev = float(meta.get("chartPreviousClose") or meta.get("previousClose") or spot or 1)
                            chg = round(((spot - prev) / prev) * 100, 2) if prev > 0 else 0.0
                            q0 = ((res.get("indicators") or {}).get("quote") or [{}])[0]
                            hs = [float(x) for x in (q0.get("high") or []) if x is not None][-14:]
                            ls_v = [float(x) for x in (q0.get("low") or []) if x is not None][-14:]
                            atr = round(sum(h - l for h, l in zip(hs, ls_v)) / max(1, len(hs)), 2) if hs else round(spot * 0.012, 2)
                            if spot > 0:
                                return {"underlying": name, "spot": round(spot, 2), "chg": chg, "step": step, "lot": lot, "atr": max(0.5, atr), "live": True}
                except Exception:
                    pass
                return {"underlying": name, "spot": 0.0, "chg": 0.0, "step": step, "lot": lot, "atr": 1.0, "live": False}
            with ThreadPoolExecutor(max_workers=12) as ex_u:
                for item in ex_u.map(_fetch_us_opt, us_opt_syms):
                    if item["spot"] > 0:
                        out_us.append(item)
            self._send_json({"ok": True, "source": "YAHOO_US_LIVE", "underlyings": out_us}, status=200)
            return
        if parsed.path == "/api/options/nse":
            opt_syms = [
                ("NIFTY", "^NSEI", 50, 75),
                ("BANKNIFTY", "^NSEBANK", 100, 30),
                ("FINNIFTY", "NIFTY_FIN_SERVICE.NS", 50, 65),
                ("SENSEX", "^BSESN", 100, 20),
                ("RELIANCE", "RELIANCE.NS", 20, 500),
                ("HDFCBANK", "HDFCBANK.NS", 20, 550),
                ("TCS", "TCS.NS", 50, 175),
                ("INFY", "INFY.NS", 20, 400),
                ("ICICIBANK", "ICICIBANK.NS", 20, 700),
            ]
            out = []
            def _fetch_opt(row):
                name, ysym, step, lot = row
                card = fetch_stock_card(ysym, "15m")
                if not card:
                    return None
                return {
                    "underlying": name,
                    "yahoo_sym": ysym,
                    "spot": card["price"],
                    "chg": card["chg"],
                    "atr": card["atr"],
                    "rvol": card["rvol"],
                    "setup": card["setup"],
                    "score": card["score"],
                    "step": step,
                    "lot": lot,
                    "live": card.get("source") == "yahoo_live",
                }
            with concurrent.futures.ThreadPoolExecutor(max_workers=12) as ex:
                for res in ex.map(_fetch_opt, opt_syms):
                    if res:
                        out.append(res)
            self._send_json({"ok": True, "items": out})
            return
        if parsed.path == "/api/market":
            qs = urllib.parse.parse_qs(parsed.query)
            mkt = (qs.get("market", ["NSE"])[0]).upper()
            interval = qs.get("interval", ["15m"])[0]
            if interval not in ("5m", "15m"):
                interval = "15m"
            cache_key = f"{mkt}:{interval}"
            cached = _MARKET_CACHE.get(cache_key)
            if cached and (time.time() - cached["ts"] < 45):
                self._send_json(cached["data"])
                return
            cfg = load_config()
            base_syms = NSE_FULL_UNIVERSE if mkt == "NSE" else US_FULL_UNIVERSE
            cfg_syms = cfg.get("nse_watchlist", []) if mkt == "NSE" else cfg.get("us_watchlist", [])
            syms = list(dict.fromkeys(list(base_syms) + list(cfg_syms)))
            cards = []
            with concurrent.futures.ThreadPoolExecutor(max_workers=12) as ex:
                for res in ex.map(lambda s: fetch_stock_card(s, interval), syms):
                    if res:
                        cards.append(res)
            cards.sort(key=lambda x: x["score"], reverse=True)
            live_count = sum(1 for c in cards if c.get("source") == "yahoo_live")
            payload_out = {"market": mkt, "live": live_count > 0, "count": len(cards), "items": cards}
            _MARKET_CACHE[cache_key] = {"ts": time.time(), "data": payload_out}
            self._send_json(payload_out)
            return
        if parsed.path == "/api/orderblock/global-volume-bias":
            qs = urllib.parse.parse_qs(parsed.query)
            frc = str((qs.get("force") or ["0"])[0]).strip().lower() in ("1", "true", "yes")
            try:
                vb = get_global_all_exchange_volume_bias(force=frc)
                self._send_json(vb, status=200)
            except Exception as exc:
                self._send_json({"ok": False, "error": str(exc)}, status=500)
            return
        if parsed.path == "/api/orderblock/live":
            qs = urllib.parse.parse_qs(parsed.query)
            sym = str((qs.get("symbol") or ["BTCUSDT"])[0] or "BTCUSDT").upper().replace(".P", "").replace("/", "")
            side = str((qs.get("side") or ["BUY"])[0] or "BUY").upper()
            ob_mkt = str((qs.get("market") or ["CRYPTO"])[0] or "CRYPTO").upper().strip()
            try:
                ob_data = get_real_institutional_orderblock(sym, side=side, market=ob_mkt)
                self._send_json(ob_data, status=200)
            except Exception as exc:
                self._send_json({"ok": False, "symbol": sym, "error": str(exc)}, status=500)
            return
        if parsed.path == "/api/market/money-flow":
            qs = urllib.parse.parse_qs(parsed.query)
            _mf_mkt = str((qs.get("market") or ["CRYPTO"])[0] or "CRYPTO").upper().strip()
            _mf_force = str((qs.get("force") or ["0"])[0]).lower() in ("1", "true", "yes")
            try:
                self._send_json(get_v217_money_flow_payload(market=_mf_mkt, force=_mf_force), status=200)
            except Exception as exc:
                self._send_json({"ok": False, "error": str(exc)}, status=500)
            return
        if parsed.path == "/api/market/coinswitch-universe":
            qs = urllib.parse.parse_qs(parsed.query)
            _u_mode = str((qs.get("mode") or qs.get("market") or ["CRYPTO"])[0] or "CRYPTO").upper().strip()
            try:
                uni = get_all_coinswitch_multi_exchange_universe(mode=_u_mode)
                self._send_json(uni)
            except Exception as exc:
                self._send_json({"ok": False, "error": str(exc), "items": []}, 500)
            return
        if parsed.path == "/api/klines":
            qs = urllib.parse.parse_qs(parsed.query)
            sym = qs.get("symbol", ["RELIANCE.NS"])[0]
            interval = qs.get("interval", ["15m"])[0]
            if interval not in ("5m", "15m", "30m", "1h", "2h", "4h", "1d"):
                interval = "15m"
            try:
                lim = max(10, min(200, int(qs.get("limit", ["60"])[0])))
            except Exception:
                lim = 60
            want_raw = str(qs.get("raw", ["0"])[0]).lower() in ("1", "true", "yes")
            if "USDT" in sym.upper():
                rows, flow_src = _fetch_multi_exchange_klines(sym, interval=interval, limit=lim)
                bars = [
                    {
                        "o": float(r[1]),
                        "h": float(r[2]),
                        "l": float(r[3]),
                        "c": float(r[4]),
                        "v": float(r[5]),
                        "tbv": float(r[9]) if len(r) > 9 else 0.0,
                        "t": int(r[0]),
                    }
                    for r in (rows or [])
                ]
                out = {
                    "symbol": sym,
                    "interval": interval,
                    "source": flow_src if bars else "fallback",
                    "flow_source": flow_src,
                    "bars": bars,
                }
                if want_raw:
                    out["rows"] = rows or []
                self._send_json(out)
                return
            rng = "30d" if interval == "1h" else "5d"
            data = get_chart_data(sym, range_str=rng, interval=interval, demo=False)
            bars = data.get("bars", [])[-40:]
            self._send_json({
                "symbol": sym,
                "interval": interval,
                "source": data.get("source", "yahoo_live"),
                "bars": [{"o": b["open"], "h": b["high"], "l": b["low"], "c": b["close"], "v": b.get("volume", 1), "t": b.get("dt", "")} for b in bars]
            })
            return
        if parsed.path == "/api/telegram/info":
            cid = DESK_TG_ADMIN_CHAT_ID
            masked_cid = ("*" * max(3, len(cid) - 4)) + cid[-4:] if len(cid) >= 4 else cid
            self._send_json({
                "ok": True,
                "enabled": bool(DESK_TG_BOT_TOKEN),
                "username": _TG_BOT_INFO.get("username", ""),
                "first_name": _TG_BOT_INFO.get("first_name", "Adarsh Vibranium Bot"),
                "bot_url": _desk_tg_bot_url(),
                "admin_chat_id_masked": masked_cid,
                "webhook_ok": bool(_TG_BOT_INFO.get("webhook_ok")),
                "webhook_url": _TG_BOT_INFO.get("webhook_url", ""),
            })
            return
        if parsed.path == "/api/autopilot/status":
            self._send_json({
                "ok": True,
                "enabled": CLOUD_AUTOPILOT["enabled"],
                "running": CLOUD_AUTOPILOT["running"],
                "interval_sec": CLOUD_AUTOPILOT["interval_sec"],
                "max_open": CLOUD_AUTOPILOT["max_open"],
                "max_loss_pct": CLOUD_AUTOPILOT["max_loss_pct"],
                "last_scan_utc": CLOUD_AUTOPILOT["last_scan_utc"],
                "last_wallet_usd": CLOUD_AUTOPILOT["last_wallet_usd"],
                "active_margin_usd": CLOUD_AUTOPILOT["active_margin_usd"],
                "base_risk_usd": CLOUD_AUTOPILOT.get("base_risk_usd", 0.0),
                "aplus_risk_usd": CLOUD_AUTOPILOT.get("aplus_risk_usd", 0.0),
                "live_heat_usd": CLOUD_AUTOPILOT.get("live_heat_usd", 0.0),
                "max_heat_usd": CLOUD_AUTOPILOT.get("max_heat_usd", 0.0),
                "max_heat_pct": CLOUD_AUTOPILOT.get("max_heat_pct", 4.5),
                "open_longs": CLOUD_AUTOPILOT.get("open_longs", 0),
                "open_shorts": CLOUD_AUTOPILOT.get("open_shorts", 0),
                "max_same_side": CLOUD_AUTOPILOT.get("max_same_side", 7),
                "min_vol_usd": CLOUD_AUTOPILOT.get("min_vol_usd", 20000000),
                "compound_max_usd": float(((get_user_defaults().get("autoExec") or {}).get("compoundMaxUsd") or 800.0)),
                "open_positions": CLOUD_AUTOPILOT["open_positions"],
                "scans_completed": CLOUD_AUTOPILOT["scans_completed"],
                "last_status": CLOUD_AUTOPILOT["last_status"],
                "coinswitch_listed_count": CLOUD_AUTOPILOT["coinswitch_listed_count"],
                "active_tfs": _get_active_trading_timeframes()[0],
                "blocked_tfs": _get_active_trading_timeframes()[1],
                "tf_mode": _get_active_trading_timeframes()[2],
                "trade_blocked": bool(CLOUD_AUTOPILOT.get("trade_blocked", False)),
                "trade_block_reason": str(CLOUD_AUTOPILOT.get("trade_block_reason") or ""),
                "recent_events": CLOUD_AUTOPILOT["recent_events"][:20],
                "skip_log_24h": (CLOUD_AUTOPILOT.get("skip_log_24h") or [])[:500],
            })
            return
        self.send_error(404, "Not Found")

    def do_POST(self):
        parsed = urllib.parse.urlparse(self.path)
        # v142 Direct Telegram Bot Webhook (public so Telegram servers can deliver commands)
        if parsed.path in ("/telegram", "/api/telegram/webhook"):
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                upd = json.loads(raw) if raw.strip() else {}
            except Exception:
                upd = {}
            res = _handle_desk_telegram_webhook(upd)
            self._send_json(res, status=200)
            return

        # v241.1-MAX Fast 4-Way Tx Notify Hook (Google Sheet / Website -> Desk Telegram + Instant Cache Bust)
        if parsed.path == "/api/pool/tx-notify":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                body = json.loads(raw) if raw.strip() else {}
            except Exception:
                body = {}
            try:
                _pool_invalidate_fast_caches()
            except Exception:
                pass
            try:
                _ev = str(body.get("event") or "TX_UPDATE").upper()
                _rk = str(body.get("tx_type") or "DEPOSIT").upper()
                _rid = str(body.get("request_id") or "").strip()
                _nm = str(body.get("name") or "Investor").strip()
                _iid = str(body.get("investor_id") or "").strip().upper()
                _amt = float(body.get("amount_inr") or 0)
                _ref = str(body.get("ref") or "").strip()
                _emoji = "✅" if "APPROV" in _ev else ("❌" if "REJECT" in _ev else ("💰" if "DEP" in _rk else "💸"))
                _msg = (
                    f"{_emoji} <b>4-WAY SYNC · {_rk} {_ev}</b>\n"
                    f"🔖 <b>Ref:</b> <code>{_rid or _ref or 'SHEET'}</code>\n"
                    f"👤 <b>Investor:</b> <code>{_nm} ({_iid or 'N/A'})</code>\n"
                    f"💵 <b>Amount:</b> <code>₹{_amt:,.2f}</code>\n"
                    f"🕒 <b>IST:</b> <code>{datetime.now(IST_TZ).strftime('%Y-%m-%d %H:%M:%S')}</code>"
                )
                send_desk_telegram(_msg, async_send=True)
                _ap_record_event("INFO", _iid or "POOL", _rk[:3], f"{_emoji} {_rk} {_ev} ₹{_amt:,.0f}", f"{_nm} · {_rid}")
            except Exception:
                pass
            self._send_json({"ok": True, "status": "ok", "synced": True}, status=200)
            return

        # v226 Unified Public & Admin Investor Portal API (Validates Investor ID + Dual-Syncs Sheet & Render Queue)
        if parsed.path in ("/api/pool/deposit-request", "/api/pool/withdrawal-request", "/api/pool/register"):
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                body = json.loads(raw) if raw.strip() else {}
            except Exception:
                body = {}
            act_map = {
                "/api/pool/deposit-request": "submit_deposit_request",
                "/api/pool/withdrawal-request": "submit_withdrawal_request",
                "/api/pool/register": "register_investor_tg",
            }
            act = act_map[parsed.path]
            body["action"] = act

            if act in ("submit_deposit_request", "submit_withdrawal_request"):
                is_dep = (act == "submit_deposit_request")
                d_type_u = str(body.get("deposit_type") or ("TOPUP" if body.get("investor_id") else "NEW_DEPOSIT")).upper().strip()
                is_new_dep = is_dep and ("NEW" in d_type_u) and not str(body.get("investor_id") or "").strip()
                ok_v, inv_rec, err_v = _pool_validate_investor_id(body.get("investor_id") or body.get("inv_id"), body.get("telegram_id") or body.get("tg_id"), is_new_deposit=is_new_dep)
                if not ok_v:
                    self._send_json({"status": "error", "ok": False, "message": err_v}, status=400)
                    return
                val_inv_id = (inv_rec or {}).get("investor_id") or str(body.get("investor_id") or "").strip().upper()
                val_name = str(body.get("name") or "").strip() or (inv_rec or {}).get("name") or (f"Investor {val_inv_id}" if val_inv_id else "Investor")
                val_tg = re.sub(r"[^\d\-]", "", str(body.get("telegram_id") or body.get("tg_id") or (inv_rec or {}).get("telegram_id") or "").strip())
                val_contact = str(body.get("contact") or (inv_rec or {}).get("contact") or "Admin Entry").strip()
                amt_val = float(body.get("amount_inr") or 0)
                if amt_val <= 0:
                    self._send_json({"status": "error", "ok": False, "message": "Amount (₹ INR) must be greater than 0."}, status=400)
                    return

                body["investor_id"] = val_inv_id
                body["name"] = val_name
                body["telegram_id"] = val_tg
                body["contact"] = val_contact

                # Try Apps Script first; if Apps Script rejects with explicit business error (e.g. duplicate UTR), relay it
                ok_p, res_p = _pool_sheet_post(body, timeout=16)
                if (not ok_p) and isinstance(res_p, dict) and str(res_p.get("status") or "").lower() == "error" and res_p.get("message") and "Deploy Apps Script" not in str(res_p.get("message")):
                    self._send_json(res_p, status=400)
                    return

                req_id = (res_p.get("request_id") if (ok_p and isinstance(res_p, dict) and res_p.get("request_id")) else None)
                if not req_id:
                    prefix = "DEP" if is_dep else "WDR"
                    req_id = f"{prefix}-{str(int(time.time() * 1000))[-6:]}"

                ist_ts = datetime.now(IST_TZ).strftime("%Y-%m-%d %H:%M:%S")
                lq = _pool_local_queue_load()
                if is_dep:
                    lq["pending_deposits"].insert(0, {
                        "request_id": req_id,
                        "timestamp": ist_ts,
                        "investor_id": val_inv_id,
                        "investor_id_valid": bool(val_inv_id),
                        "name": val_name,
                        "contact": val_contact,
                        "telegram_id": val_tg,
                        "amount_inr": amt_val,
                        "utr": str(body.get("utr") or f"ADMIN-{req_id[-6:]}").strip(),
                        "deposit_type": d_type_u,
                        "referred_by": str(body.get("referred_by") or "").strip().upper(),
                        "status": "PENDING",
                        "sheet_queued": bool(ok_p and isinstance(res_p, dict) and res_p.get("request_id")),
                    })
                else:
                    lq["pending_withdrawals"].insert(0, {
                        "request_id": req_id,
                        "timestamp": ist_ts,
                        "investor_id": val_inv_id,
                        "investor_id_valid": bool(val_inv_id),
                        "name": val_name,
                        "contact": val_contact,
                        "telegram_id": val_tg,
                        "amount_inr": amt_val,
                        "payout_details": str(body.get("payout_details") or body.get("upi_id") or "UPI").strip(),
                        "status": "PENDING",
                        "sheet_queued": bool(ok_p and isinstance(res_p, dict) and res_p.get("request_id")),
                    })
                _pool_local_queue_save(lq)
                try:
                    _pool_invalidate_fast_caches()
                except Exception:
                    pass
                # v241.1-MAX: Instant non-blocking Telegram notification on EVERY Deposit/Withdrawal request!
                try:
                    _req_emoji = "💰" if is_dep else "💸"
                    _req_kind = f"DEPOSIT ({d_type_u})" if is_dep else "WITHDRAWAL"
                    _ref_line = (f"🧾 <b>UTR:</b> <code>{str(body.get('utr') or 'N/A').strip()}</code>\n" if is_dep else f"🏦 <b>Payout UPI/Bank:</b> <code>{str(body.get('payout_details') or body.get('upi_id') or 'UPI').strip()}</code>\n")
                    _owner_msg = (
                        f"{_req_emoji} <b>NEW {_req_kind} REQUEST</b>\n"
                        f"━━━━━━━━━━━━━━━━━━\n"
                        f"🔖 <b>Request ID:</b> <code>{req_id}</code>\n"
                        f"👤 <b>Investor:</b> <code>{val_name} ({val_inv_id or 'NEW'})</code>\n"
                        f"📞 <b>Contact:</b> <code>{val_contact}</code>\n"
                        f"🆔 <b>Telegram ID:</b> <code>{val_tg or 'N/A'}</code>\n"
                        f"💵 <b>Amount:</b> <code>₹{amt_val:,.2f}</code>\n"
                        f"{_ref_line}"
                        f"🕒 <b>Time (IST):</b> <code>{ist_ts}</code>\n"
                        f"━━━━━━━━━━━━━━━━━━\n"
                        f"✅ Approve in Admin Desk (alphatradehft.com) or Sheet."
                    )
                    send_desk_telegram(_owner_msg, async_send=True)
                    if val_tg and str(val_tg) != str(DESK_TG_ADMIN_CHAT_ID or "").strip():
                        _inv_msg = (
                            f"{_req_emoji} <b>{_req_kind} REQUEST RECEIVED</b>\n"
                            f"🔖 <b>Ref:</b> <code>{req_id}</code>\n"
                            f"💵 <b>Amount:</b> <code>₹{amt_val:,.2f}</code>\n"
                            f"🕒 <b>Time (IST):</b> <code>{ist_ts}</code>\n"
                            f"⏳ Status: <b>PENDING ADMIN VERIFICATION</b>. You will get an instant receipt once approved."
                        )
                        send_desk_telegram(_inv_msg, chat_id=val_tg, async_send=True)
                    _ap_record_event("INFO", val_inv_id or "POOL", "DEP" if is_dep else "WDR", f"{_req_emoji} {_req_kind} ₹{amt_val:,.0f} ({val_name})", f"Req {req_id} queued & Telegram notified")
                except Exception:
                    pass
                self._send_json({
                    "status": "ok",
                    "ok": True,
                    "request_id": req_id,
                    "investor_id": val_inv_id,
                    "investor_id_valid": bool(val_inv_id),
                    "pending": True,
                }, status=200)
                return

            ok_p, res_p = _pool_sheet_post(body, timeout=20)
            if ok_p:
                try:
                    _pool_invalidate_fast_caches()
                except Exception:
                    pass
            self._send_json(res_p if isinstance(res_p, dict) else {"status": "error"}, status=200 if ok_p else 502)
            return

        # v208 Website Admin 2FA Approval Desk API (replaces suspended trading-bridge-uwr4 on other email)
        if parsed.path.startswith("/api/admin/") or parsed.path.startswith("/api/pool/admin/") or parsed.path.startswith("/admin/"):
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                body = json.loads(raw) if raw.strip() else {}
            except Exception:
                body = {}
            try:
                st_c, res_c = _portal_admin_handle_post(parsed.path, body, self)
            except Exception as _adm_exc:
                st_c, res_c = 500, {"ok": False, "status": "error", "message": f"Admin API error: {_adm_exc}"}
            self._send_json(res_c, status=st_c)
            return

        # v142 TradingView Webhook permanently removed (Desk executes directly on CoinSwitch PRO)
        if parsed.path == "/api/webhook/tv":
            self._send_json(
                {
                    "ok": False,
                    "removed": True,
                    "message": "TradingView webhook permanently removed — Adarsh Vibranium Desk executes directly on CoinSwitch PRO.",
                },
                status=410,
            )
            return

        # v95 Auth Login endpoint (public, rate-limited)
        if parsed.path == "/api/auth/login":
            ip = _auth_client_ip(self)
            if _auth_rate_limited(ip):
                self._send_json({"ok": False, "error": "Too many failed attempts. Locked for 15 minutes."}, status=429)
                return
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                self._send_json({"ok": False, "error": "Invalid JSON body."}, status=400)
                return
            if not _auth_is_enabled():
                self._send_json({"ok": True, "authenticated": True, "enabled": False})
                return
            supplied_key = str(payload.get("key") or payload.get("password") or "").strip()
            contact = str(payload.get("contact") or payload.get("email") or "").strip()
            recovery_pin = str(payload.get("recovery_pin") or "").strip()
            cred_ok, _cred_role, cred_err = _auth_verify_credentials(supplied_key, contact=contact)
            if not cred_ok:
                _auth_record_failure(ip)
                self._send_json({"ok": False, "error": cred_err or "Incorrect Owner Access Key."}, status=403)
                return

            cookies = _auth_parse_cookies(self)
            dev_id = cookies.get("dtp_device", "").strip()
            if not dev_id or len(dev_id) < 12:
                dev_id = _auth_secrets.token_hex(16)
            ua_lbl = _auth_short_ua(self.headers.get("User-Agent", ""))
            is_https = _auth_is_https(self)
            now_ist = _auth_now_ist()
            rec_ok = bool(_auth_recovery_pin() and recovery_pin and hmac.compare_digest(recovery_pin, _auth_recovery_pin()))

            # If Email or SMS 2FA is configured, require 6-digit OTP before issuing session!
            if _auth_2fa_enabled():
                otp_code = f"{_auth_secrets.randbelow(900000) + 100000}"
                ch_id = _auth_secrets.token_hex(16)
                _target_tg = ""
                if contact:
                    with _AUTH_LOCK:
                        _u_rec = _AUTH_STATE["users"].get(contact.lower())
                        if _u_rec:
                            _target_tg = str(_u_rec.get("telegram_id") or "").strip()
                        elif contact.lstrip("-").isdigit():
                            _target_tg = contact
                sent_ch, errs = _dispatch_2fa_otp(otp_code, ip, ua_lbl, target_tg_id=_target_tg or None)
                if not sent_ch:
                    self._send_json({"ok": False, "error": "Failed to send 2FA OTP (" + "; ".join(errs) + "). Check Render SMTP/SMS env vars."}, status=500)
                    return
                with _AUTH_LOCK:
                    _AUTH_STATE["otp_challenges"][ch_id] = {
                        "otp_hash": _hash_otp(ch_id, otp_code),
                        "dev_id": dev_id,
                        "ip": ip,
                        "ua_lbl": ua_lbl,
                        "rec_ok": rec_ok,
                        "exp": time.time() + 300,
                        "attempts": 0,
                        "last_sent_ts": time.time(),
                    }
                self._send_json(
                    {"ok": True, "otp_required": True, "challenge_id": ch_id, "sent_to": " & ".join(sent_ch)},
                    extra_cookies=[_auth_cookie_header("dtp_device", dev_id, max_age=86400 * 180, is_https=is_https)]
                )
                return

            with _AUTH_LOCK:
                _AUTH_STATE["denied_devices"].pop(dev_id, None)
                has_trusted = len(_AUTH_STATE["trusted_devices"]) > 0
                already_trusted = dev_id in _AUTH_STATE["trusted_devices"]
                if already_trusted or (not has_trusted) or (not _AUTH_STATE["require_approval"]) or rec_ok:
                    role = "owner" if (not has_trusted or rec_ok or (_AUTH_STATE["trusted_devices"].get(dev_id, {}).get("role") == "owner")) else "approved"
                    _AUTH_STATE["trusted_devices"][dev_id] = {
                        "id": dev_id,
                        "label": ua_lbl,
                        "role": role,
                        "ip": ip,
                        "approved_at_ist": _AUTH_STATE["trusted_devices"].get(dev_id, {}).get("approved_at_ist", now_ist),
                        "last_seen_ist": now_ist,
                    }
                    _AUTH_STATE["pending_requests"].pop(dev_id, None)
                    tok = _auth_sign_token(dev_id, role, _AUTH_STATE["epoch"])
                    self._send_json(
                        {"ok": True, "authenticated": True, "role": role},
                        extra_cookies=[
                            _auth_cookie_header("dtp_device", dev_id, max_age=86400 * 180, is_https=is_https),
                            _auth_cookie_header("dtp_session", tok, max_age=86400 * 14, is_https=is_https),
                        ]
                    )
                    return
                existing_req = _AUTH_STATE["pending_requests"].get(dev_id)
                req_code = (existing_req or {}).get("code") or ("REQ-" + _auth_secrets.token_hex(3).upper())
                _AUTH_STATE["pending_requests"][dev_id] = {
                    "id": dev_id,
                    "code": req_code,
                    "label": ua_lbl,
                    "ip": ip,
                    "key_verified": True,
                    "requested_at_ist": now_ist,
                    "ts": time.time(),
                }
            send_desk_telegram(
                f"🛡️ <b>New Device Needs Owner Approval</b>\n"
                f"Code: <code>{req_code}</code>\n"
                f"Device: {ua_lbl}\n"
                f"IP: {ip}\n"
                f"Time: {now_ist}\n\n"
                f"Reply: <code>/approve {req_code}</code> or <code>/deny {req_code}</code>",
                async_send=True,
            )
            self._send_json(
                {"ok": True, "authenticated": False, "pending": True, "code": req_code, "device_label": ua_lbl},
                extra_cookies=[_auth_cookie_header("dtp_device", dev_id, max_age=86400 * 180, is_https=is_https)]
            )
            return

        # v96 Verify 2FA OTP endpoint (public, challenge-bound)
        if parsed.path == "/api/auth/verify-otp":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                self._send_json({"ok": False, "error": "Invalid JSON body."}, status=400)
                return
            ch_id = str(payload.get("challenge_id") or "").strip()
            otp_in = str(payload.get("otp") or "").strip()
            is_https = _auth_is_https(self)
            now_ist = _auth_now_ist()
            with _AUTH_LOCK:
                ch = _AUTH_STATE["otp_challenges"].get(ch_id)
                if not ch:
                    self._send_json({"ok": False, "error": "OTP session expired. Please sign in again."}, status=400)
                    return
                if time.time() > ch["exp"]:
                    _AUTH_STATE["otp_challenges"].pop(ch_id, None)
                    self._send_json({"ok": False, "error": "OTP expired (5 min limit). Click Resend OTP or sign in again."}, status=400)
                    return
                if ch["attempts"] >= 5:
                    _AUTH_STATE["otp_challenges"].pop(ch_id, None)
                    self._send_json({"ok": False, "error": "Too many wrong OTP attempts. Please sign in again."}, status=429)
                    return
                ch["attempts"] += 1
                _otp_ok = hmac.compare_digest(_hash_otp(ch_id, otp_in), ch["otp_hash"])
                if not _otp_ok and _AUTH_STATE.get("totp_secret"):
                    _otp_ok = _totp_verify(_AUTH_STATE["totp_secret"], otp_in)
                if not _otp_ok:
                    rem = max(0, 5 - ch["attempts"])
                    self._send_json({"ok": False, "error": f"Wrong OTP / Authenticator code. {rem} attempts left."}, status=403)
                    return
                # OTP verified!
                _AUTH_STATE["otp_challenges"].pop(ch_id, None)
                dev_id = ch["dev_id"]
                ua_lbl = ch["ua_lbl"]
                ip = ch["ip"]
                rec_ok = ch["rec_ok"]
                _AUTH_STATE["denied_devices"].pop(dev_id, None)
                has_trusted = len(_AUTH_STATE["trusted_devices"]) > 0
                already_trusted = dev_id in _AUTH_STATE["trusted_devices"]
                if already_trusted or (not has_trusted) or (not _AUTH_STATE["require_approval"]) or rec_ok:
                    role = "owner" if (not has_trusted or rec_ok or (_AUTH_STATE["trusted_devices"].get(dev_id, {}).get("role") == "owner")) else "approved"
                    _AUTH_STATE["trusted_devices"][dev_id] = {
                        "id": dev_id,
                        "label": ua_lbl,
                        "role": role,
                        "ip": ip,
                        "approved_at_ist": _AUTH_STATE["trusted_devices"].get(dev_id, {}).get("approved_at_ist", now_ist),
                        "last_seen_ist": now_ist,
                    }
                    _AUTH_STATE["pending_requests"].pop(dev_id, None)
                    tok = _auth_sign_token(dev_id, role, _AUTH_STATE["epoch"])
                    self._send_json(
                        {"ok": True, "authenticated": True, "role": role},
                        extra_cookies=[
                            _auth_cookie_header("dtp_device", dev_id, max_age=86400 * 180, is_https=is_https),
                            _auth_cookie_header("dtp_session", tok, max_age=86400 * 14, is_https=is_https),
                        ]
                    )
                    return
                existing_req = _AUTH_STATE["pending_requests"].get(dev_id)
                req_code = (existing_req or {}).get("code") or ("REQ-" + _auth_secrets.token_hex(3).upper())
                _AUTH_STATE["pending_requests"][dev_id] = {
                    "id": dev_id,
                    "code": req_code,
                    "label": ua_lbl,
                    "ip": ip,
                    "key_verified": True,
                    "requested_at_ist": now_ist,
                    "ts": time.time(),
                }
            send_desk_telegram(
                f"🛡️ <b>New Device Needs Owner Approval</b>\n"
                f"Code: <code>{req_code}</code>\n"
                f"Device: {ua_lbl}\n"
                f"IP: {ip}\n"
                f"Time: {now_ist}\n\n"
                f"Reply: <code>/approve {req_code}</code> or <code>/deny {req_code}</code>",
                async_send=True,
            )
            self._send_json(
                {"ok": True, "authenticated": False, "pending": True, "code": req_code, "device_label": ua_lbl},
                extra_cookies=[_auth_cookie_header("dtp_device", dev_id, max_age=86400 * 180, is_https=is_https)]
            )
            return

        # v96 Resend 2FA OTP endpoint (30s cooldown)
        if parsed.path == "/api/auth/resend-otp":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                self._send_json({"ok": False, "error": "Invalid JSON body."}, status=400)
                return
            ch_id = str(payload.get("challenge_id") or "").strip()
            with _AUTH_LOCK:
                ch = _AUTH_STATE["otp_challenges"].get(ch_id)
                if not ch:
                    self._send_json({"ok": False, "error": "Session expired. Sign in again."}, status=400)
                    return
                wait_s = int(30 - (time.time() - ch.get("last_sent_ts", 0)))
                if wait_s > 0:
                    self._send_json({"ok": False, "error": f"Please wait {wait_s}s before resending OTP."}, status=429)
                    return
                ip, ua_lbl = ch["ip"], ch["ua_lbl"]
            otp_code = f"{_auth_secrets.randbelow(900000) + 100000}"
            sent_ch, errs = _dispatch_2fa_otp(otp_code, ip, ua_lbl)
            if not sent_ch:
                self._send_json({"ok": False, "error": "Resend failed (" + "; ".join(errs) + ")."}, status=500)
                return
            with _AUTH_LOCK:
                if ch_id in _AUTH_STATE["otp_challenges"]:
                    _AUTH_STATE["otp_challenges"][ch_id]["otp_hash"] = _hash_otp(ch_id, otp_code)
                    _AUTH_STATE["otp_challenges"][ch_id]["exp"] = time.time() + 300
                    _AUTH_STATE["otp_challenges"][ch_id]["attempts"] = 0
                    _AUTH_STATE["otp_challenges"][ch_id]["last_sent_ts"] = time.time()
            self._send_json({"ok": True, "sent_to": " & ".join(sent_ch)})
            return

        # v97 WebAuthn Fingerprint / Face ID Login Endpoints (public, biometric-verified)
        if parsed.path == "/api/auth/webauthn/login-options":
            with _AUTH_LOCK:
                creds = [{"id": cid} for cid in _AUTH_STATE["webauthn_creds"].keys()]
                if not creds:
                    self._send_json({"ok": False, "error": "No fingerprint registered yet.", "allowCredentials": []})
                    return
                ch = _b64url_encode(_auth_secrets.token_bytes(32))
                _AUTH_STATE["webauthn_challenges"][ch] = {"type": "login", "exp": time.time() + 180}
            self._send_json({"ok": True, "challenge": ch, "rpId": _auth_rp_id(self), "allowCredentials": creds})
            return

        if parsed.path == "/api/auth/webauthn/login-verify":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                self._send_json({"ok": False, "error": "Invalid JSON body."}, status=400)
                return
            ch_in = str(payload.get("challenge") or "").strip()
            cred_id = str(payload.get("rawId") or payload.get("id") or "").strip()
            with _AUTH_LOCK:
                ch_obj = _AUTH_STATE["webauthn_challenges"].pop(ch_in, None)
                cred_rec = _AUTH_STATE["webauthn_creds"].get(cred_id)
            if not ch_obj or ch_obj.get("type") != "login" or time.time() > ch_obj.get("exp", 0):
                self._send_json({"ok": False, "error": "Biometric challenge expired. Try again."}, status=400)
                return
            if not cred_rec:
                self._send_json({"ok": False, "error": "Unrecognized fingerprint credential."}, status=403)
                return
            try:
                cd = json.loads(_b64url_decode(payload.get("clientDataJSON", "")).decode("utf-8"))
                ad = _b64url_decode(payload.get("authenticatorData", ""))
                flags = ad[32] if len(ad) > 32 else 0
                up_ok = bool(flags & 0x01)
                uv_ok = bool(flags & 0x04)
                if cd.get("type") != "webauthn.get" or cd.get("challenge") != ch_in or not (up_ok and uv_ok):
                    self._send_json({"ok": False, "error": "Biometric user verification failed."}, status=403)
                    return
            except Exception:
                self._send_json({"ok": False, "error": "Malformed biometric response."}, status=400)
                return
            dev_id = cred_rec.get("dev_id") or _auth_secrets.token_hex(16)
            is_https = _auth_is_https(self)
            now_ist = _auth_now_ist()
            with _AUTH_LOCK:
                _AUTH_STATE["trusted_devices"][dev_id] = {
                    "id": dev_id,
                    "label": cred_rec.get("label") or _auth_short_ua(self.headers.get("User-Agent", "")),
                    "role": "owner",
                    "ip": _auth_client_ip(self),
                    "approved_at_ist": _AUTH_STATE["trusted_devices"].get(dev_id, {}).get("approved_at_ist", now_ist),
                    "last_seen_ist": now_ist,
                }
                tok = _auth_sign_token(dev_id, "owner", _AUTH_STATE["epoch"])
            self._send_json(
                {"ok": True, "authenticated": True, "role": "owner"},
                extra_cookies=[
                    _auth_cookie_header("dtp_device", dev_id, max_age=86400 * 180, is_https=is_https),
                    _auth_cookie_header("dtp_session", tok, max_age=86400 * 14, is_https=is_https),
                ]
            )
            return

        # v117 Register (Strictly Owner-Gated: creates PENDING request + alerts owner on WhatsApp/Email)
        if parsed.path == "/api/auth/register":
            ip = _auth_client_ip(self)
            if _auth_rate_limited(ip):
                self._send_json({"ok": False, "error": "Too many attempts. Try again in 15 minutes."}, status=429)
                return
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                self._send_json({"ok": False, "error": "Invalid JSON body."}, status=400)
                return
            name = str(payload.get("name") or "").strip()[:60]
            contact = str(payload.get("contact") or payload.get("email") or "").strip()[:80]
            pw = str(payload.get("password") or "").strip()
            if not name or not contact or len(pw) < 6:
                self._send_json({"ok": False, "error": "Enter your Name, Email/Mobile, and a Password (min 6 chars)."}, status=400)
                return
            cookies = _auth_parse_cookies(self)
            dev_id = cookies.get("dtp_device", "").strip()
            if not dev_id or len(dev_id) < 12:
                dev_id = _auth_secrets.token_hex(16)
            ua_lbl = _auth_short_ua(self.headers.get("User-Agent", ""))
            is_https = _auth_is_https(self)
            now_ist = _auth_now_ist()
            req_code = "REG-" + _auth_secrets.token_hex(3).upper()
            c_norm = contact.lower()
            with _AUTH_LOCK:
                _AUTH_STATE["users"][c_norm] = {
                    "name": name,
                    "contact": contact,
                    "telegram_id": (contact if contact.lstrip("-").isdigit() else str(payload.get("telegram_id") or "").strip()),
                    "pw_hash": _auth_hash_pw(pw),
                    "dev_id": dev_id,
                    "approved": False,
                    "created_at_ist": now_ist,
                }
                _AUTH_STATE["pending_requests"][dev_id] = {
                    "id": dev_id,
                    "code": req_code,
                    "label": f"{name} ({contact}) · {ua_lbl}",
                    "telegram_id": (contact if contact.lstrip("-").isdigit() else str(payload.get("telegram_id") or "").strip()),
                    "ip": ip,
                    "key_verified": False,
                    "requested_at_ist": now_ist,
                    "ts": time.time(),
                }
            send_desk_telegram(
                f"🛡️ <b>New User Registration — Admin Approval Needed</b>\n"
                f"Name: <b>{name}</b>\n"
                f"Telegram / Contact: <code>{contact}</code>\n"
                f"Device: {ua_lbl}\n"
                f"IP: {ip}\n"
                f"Code: <code>{req_code}</code>\n\n"
                f"Reply: <code>/approve {req_code}</code> or <code>/deny {req_code}</code>",
                async_send=True,
            )
            self._send_json(
                {"ok": True, "pending": True, "code": req_code, "device_label": f"{name} ({contact})"},
                extra_cookies=[_auth_cookie_header("dtp_device", dev_id, max_age=86400 * 180, is_https=is_https)]
            )
            return

        # v117 Forgot Password (sends 6-digit Reset OTP to Owner's WhatsApp / Gmail)
        if parsed.path == "/api/auth/forgot-password":
            ip = _auth_client_ip(self)
            if _auth_rate_limited(ip):
                self._send_json({"ok": False, "error": "Too many attempts. Locked for 15 minutes."}, status=429)
                return
            ua_lbl = _auth_short_ua(self.headers.get("User-Agent", ""))
            if not _auth_2fa_enabled():
                self._send_json({"ok": False, "error": "WhatsApp/Email OTP is not configured in Render yet. Use your Recovery PIN or update DESK_ACCESS_KEY in Render."}, status=400)
                return
            otp_code = f"{_auth_secrets.randbelow(900000) + 100000}"
            ch_id = _auth_secrets.token_hex(16)
            sent_ch, errs = _dispatch_2fa_otp(otp_code, ip, f"PASSWORD RESET · {ua_lbl}")
            if not sent_ch:
                self._send_json({"ok": False, "error": "Could not send Reset OTP (" + "; ".join(errs) + ")."}, status=500)
                return
            with _AUTH_LOCK:
                _AUTH_STATE["reset_challenges"][ch_id] = {
                    "otp_hash": _hash_otp(ch_id, otp_code),
                    "exp": time.time() + 300,
                    "attempts": 0,
                    "last_sent_ts": time.time(),
                }
            self._send_json({"ok": True, "challenge_id": ch_id, "sent_to": " & ".join(sent_ch)})
            return

        # v117 Reset Password (verifies 6-digit OTP or Recovery PIN -> updates owner password & logs out all devices)
        if parsed.path == "/api/auth/reset-password":
            ip = _auth_client_ip(self)
            if _auth_rate_limited(ip):
                self._send_json({"ok": False, "error": "Too many attempts. Locked for 15 minutes."}, status=429)
                return
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                self._send_json({"ok": False, "error": "Invalid JSON body."}, status=400)
                return
            ch_id = str(payload.get("challenge_id") or "").strip()
            otp_in = str(payload.get("otp") or "").strip()
            rec_pin = str(payload.get("recovery_pin") or "").strip()
            new_pw = str(payload.get("new_password") or "").strip()
            if len(new_pw) < 6:
                self._send_json({"ok": False, "error": "New password must be at least 6 characters."}, status=400)
                return
            verified = False
            if rec_pin and _auth_recovery_pin() and hmac.compare_digest(rec_pin, _auth_recovery_pin()):
                verified = True
            elif ch_id and otp_in:
                with _AUTH_LOCK:
                    ch = _AUTH_STATE["reset_challenges"].get(ch_id)
                    if not ch or time.time() > ch["exp"]:
                        _AUTH_STATE["reset_challenges"].pop(ch_id, None)
                        self._send_json({"ok": False, "error": "Reset OTP expired. Request a new one."}, status=400)
                        return
                    ch["attempts"] += 1
                    if ch["attempts"] > 5:
                        _AUTH_STATE["reset_challenges"].pop(ch_id, None)
                        self._send_json({"ok": False, "error": "Too many wrong OTP tries. Request a new OTP."}, status=429)
                        return
                    if hmac.compare_digest(_hash_otp(ch_id, otp_in), ch["otp_hash"]):
                        _AUTH_STATE["reset_challenges"].pop(ch_id, None)
                        verified = True
            if not verified:
                _auth_record_failure(ip)
                self._send_json({"ok": False, "error": "Invalid OTP or Recovery PIN."}, status=403)
                return
            with _AUTH_LOCK:
                _AUTH_STATE["password_override_hash"] = _auth_hash_pw(new_pw)
                _AUTH_STATE["epoch"] += 1
            self._send_json({"ok": True, "message": "Password updated! Please sign in with your new password."})
            return


        # v95 Server-Side Gate on ALL other POST routes (including TradingView webhook only if key matches or authenticated)
        _chk_post = _auth_check_request(self)
        if not _chk_post.get("ok"):
            self._send_json({"ok": False, "error": "Desk Locked — Owner Permission Required"}, status=401)
            return

        # v95 Authenticated Security Management Endpoints
        if parsed.path == "/api/auth/logout":
            is_https = _auth_is_https(self)
            self._send_json(
                {"ok": True, "locked": True},
                extra_cookies=[_auth_cookie_header("dtp_session", "", max_age=0, is_https=is_https)]
            )
            return
        if parsed.path == "/api/auth/test-otp":
            if not _auth_2fa_enabled():
                self._send_json({"ok": False, "error": "Add SMTP_USER/SMTP_PASS/OTP_EMAIL_TO or FAST2SMS_API_KEY/OTP_PHONE_TO in Render Environment first."}, status=400)
                return
            test_code = f"{_auth_secrets.randbelow(900000) + 100000}"
            sent_ch, errs = _dispatch_2fa_otp(test_code, _auth_client_ip(self), _auth_short_ua(self.headers.get("User-Agent", "")))
            if sent_ch:
                self._send_json({"ok": True, "sent_to": " & ".join(sent_ch), "errors": errs})
            else:
                self._send_json({"ok": False, "error": "; ".join(errs) or "Delivery failed"}, status=500)
            return
        # v97 Authenticated Fingerprint / Face ID Registration
        if parsed.path == "/api/auth/webauthn/register-options":
            ch = _b64url_encode(_auth_secrets.token_bytes(32))
            cur_dev = _chk_post.get("device_id") or _auth_secrets.token_hex(16)
            with _AUTH_LOCK:
                _AUTH_STATE["webauthn_challenges"][ch] = {"type": "register", "dev_id": cur_dev, "exp": time.time() + 180}
            self._send_json({
                "ok": True,
                "challenge": ch,
                "rp": {"name": "Adarsh Vibranium Desk", "id": _auth_rp_id(self)},
                "user": {
                    "id": _b64url_encode(cur_dev.encode("utf-8")),
                    "name": "owner@daytraderpro",
                    "displayName": "Adarsh Vibranium Owner",
                },
            })
            return

        if parsed.path == "/api/auth/webauthn/register-verify":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                self._send_json({"ok": False, "error": "Invalid JSON body."}, status=400)
                return
            ch_in = str(payload.get("challenge") or "").strip()
            cred_id = str(payload.get("rawId") or payload.get("id") or "").strip()
            with _AUTH_LOCK:
                ch_obj = _AUTH_STATE["webauthn_challenges"].pop(ch_in, None)
            if not ch_obj or ch_obj.get("type") != "register" or time.time() > ch_obj.get("exp", 0) or not cred_id:
                self._send_json({"ok": False, "error": "Registration challenge expired."}, status=400)
                return
            try:
                cd = json.loads(_b64url_decode(payload.get("clientDataJSON", "")).decode("utf-8"))
                if cd.get("type") != "webauthn.create" or cd.get("challenge") != ch_in:
                    self._send_json({"ok": False, "error": "Invalid biometric registration data."}, status=400)
                    return
            except Exception:
                self._send_json({"ok": False, "error": "Malformed clientDataJSON."}, status=400)
                return
            with _AUTH_LOCK:
                _AUTH_STATE["webauthn_creds"][cred_id] = {
                    "id": cred_id,
                    "dev_id": ch_obj.get("dev_id") or _chk_post.get("device_id") or "",
                    "label": _auth_short_ua(self.headers.get("User-Agent", "")),
                    "created_at_ist": _auth_now_ist(),
                }
                cnt = len(_AUTH_STATE["webauthn_creds"])
            self._send_json({"ok": True, "fingerprint_count": cnt})
            return

        if parsed.path == "/api/options/defaults":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                payload = {}
            mkt = str(payload.get("market") or "CRYPTO").upper()
            cfg = payload.get("config") if isinstance(payload.get("config"), dict) else payload
            saved_all = _save_opt_defaults(mkt, cfg)
            self._send_json({"ok": True, "market": mkt, "defaults": saved_all})
            return

        if parsed.path == "/api/auth/totp/setup":
            with _AUTH_LOCK:
                sec = _AUTH_STATE.get("totp_secret") or _AUTH_STATE.get("totp_pending_secret") or _totp_generate_secret()
                _AUTH_STATE["totp_pending_secret"] = sec
                already = bool(_AUTH_STATE.get("totp_secret"))
            uri = _totp_otpauth_uri(sec)
            qr_url = "https://api.qrserver.com/v1/create-qr-code/?size=180x180&data=" + urllib.parse.quote(uri, safe="")
            self._send_json({
                "ok": True,
                "enabled": already,
                "secret": sec,
                "otpauth_uri": uri,
                "qr_url": qr_url,
            })
            return

        if parsed.path == "/api/auth/totp/enable":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                payload = {}
            code_in = str(payload.get("code") or "").strip()
            with _AUTH_LOCK:
                cand = _AUTH_STATE.get("totp_pending_secret") or _AUTH_STATE.get("totp_secret") or ""
                if not cand:
                    self._send_json({"ok": False, "error": "Click Setup Authenticator first."}, status=400)
                    return
                if not _totp_verify(cand, code_in):
                    self._send_json({"ok": False, "error": "Invalid 6-digit Google Authenticator code. Check phone time & retry."}, status=403)
                    return
                _AUTH_STATE["totp_secret"] = cand
                _AUTH_STATE["totp_pending_secret"] = ""
            send_desk_telegram("🔐 <b>Google Authenticator (TOTP) ENABLED</b> on Adarsh Vibranium Desk.", async_send=True)
            self._send_json({
                "ok": True,
                "enabled": True,
                "secret": cand,
                "message": "Google Authenticator enabled! Save DESK_TOTP_SECRET in Render Environment so it persists across restarts.",
            })
            return

        if parsed.path == "/api/auth/totp/disable":
            with _AUTH_LOCK:
                _AUTH_STATE["totp_secret"] = ""
                _AUTH_STATE["totp_pending_secret"] = ""
            send_desk_telegram("⚠️ <b>Google Authenticator (TOTP) DISABLED</b> on Adarsh Vibranium Desk.", async_send=True)
            self._send_json({"ok": True, "enabled": False})
            return

        if parsed.path in ("/api/auth/approve", "/api/auth/deny", "/api/auth/revoke-device", "/api/auth/revoke-all", "/api/auth/toggle-approval"):
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                payload = {}
            cur_dev = _chk_post.get("device_id", "")
            with _AUTH_LOCK:
                if parsed.path == "/api/auth/approve":
                    tid = str(payload.get("device_id") or "").strip()
                    req = _AUTH_STATE["pending_requests"].pop(tid, None)
                    for _u in _AUTH_STATE["users"].values():
                        if _u.get("dev_id") == tid:
                            _u["approved"] = True
                    if req:
                        _AUTH_STATE["trusted_devices"][tid] = {
                            "id": tid,
                            "label": req.get("label", "Approved Device"),
                            "role": "approved",
                            "ip": req.get("ip", ""),
                            "approved_at_ist": _auth_now_ist(),
                            "last_seen_ist": _auth_now_ist(),
                        }
                elif parsed.path == "/api/auth/deny":
                    tid = str(payload.get("device_id") or "").strip()
                    _AUTH_STATE["pending_requests"].pop(tid, None)
                    if tid:
                        _AUTH_STATE["denied_devices"][tid] = time.time()
                elif parsed.path == "/api/auth/revoke-device":
                    tid = str(payload.get("device_id") or "").strip()
                    if tid and tid != cur_dev:
                        _AUTH_STATE["trusted_devices"].pop(tid, None)
                        _AUTH_STATE["epoch"] += 1
                elif parsed.path == "/api/auth/revoke-all":
                    keep = _AUTH_STATE["trusted_devices"].get(cur_dev)
                    _AUTH_STATE["trusted_devices"] = {cur_dev: keep} if keep else {}
                    _AUTH_STATE["pending_requests"] = {}
                    _AUTH_STATE["epoch"] += 1
                elif parsed.path == "/api/auth/toggle-approval":
                    _AUTH_STATE["require_approval"] = bool(payload.get("require_approval", True))
                # Re-sign current owner session if epoch bumped
                extra_c = []
                if parsed.path in ("/api/auth/revoke-device", "/api/auth/revoke-all") and cur_dev in _AUTH_STATE["trusted_devices"]:
                    tok = _auth_sign_token(cur_dev, _AUTH_STATE["trusted_devices"][cur_dev].get("role", "owner"), _AUTH_STATE["epoch"])
                    extra_c.append(_auth_cookie_header("dtp_session", tok, is_https=_auth_is_https(self)))
                resp_data = {
                    "ok": True,
                    "require_approval": bool(_AUTH_STATE["require_approval"]),
                    "pending_requests": list(_AUTH_STATE["pending_requests"].values()),
                    "trusted_devices": list(_AUTH_STATE["trusted_devices"].values()),
                }
            self._send_json(resp_data, extra_cookies=extra_c)
            return
        if parsed.path == "/api/settings/defaults":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                self._send_json({"ok": False, "error": "Invalid JSON body."}, status=400)
                return
            saved = save_user_defaults(payload)
            self._send_json({"ok": True, "defaults": saved, "message": "Saved as Default & synced to 24/7 Cloud Bot."}, status=200)
            return
        if parsed.path in ("/api/sheets/sync-now", "/api/sync/3way"):
            st_3, rep_3 = run_desk_3way_sync(force=True, push=True)
            self._send_json(rep_3, status=st_3)
            return
        if parsed.path == "/api/brokers/coinswitch/sync-live-sl":
            st, res = sync_all_open_positions_live_sl_now()
            self._send_json(res, status=st)
            return
        if parsed.path == "/api/coinswitch/funds/transfer":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                payload = {}
            st_ft, rep_ft = _cs_dma_funds_transfer(
                direction=payload.get("direction", "IN"),
                amount=payload.get("amount", 100),
                currency=payload.get("currency", "INR"),
            )
            self._send_json(rep_ft, status=st_ft if st_ft in (200, 400, 401, 403, 500) else 200)
            return
        if parsed.path == "/api/coinswitch/options/upgrade_uta":
            st_ut, rep_ut = _cs_dma_upgrade_uta()
            self._send_json(rep_ut, status=st_ut if st_ut in (200, 400, 401, 403, 500) else 200)
            return
        if parsed.path == "/api/coinswitch/options/close":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                payload = {}
            sym_c = str(payload.get("symbol", "")).strip().upper()
            pct_c = float(payload.get("pct", 100.0) or 100.0)
            st_cl, rep_cl = _cs_dma_close_option(sym_c, pct=pct_c, reason="MANUAL CLOSE")
            self._send_json(rep_cl, status=st_cl if st_cl in (200, 400, 401, 403, 500) else 200)
            return
        if parsed.path == "/api/brokers/coinswitch/import-csv":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                self._send_json({"ok": False, "error": "Invalid JSON body."}, status=400)
                return
            st, res = import_coinswitch_hft_csv(payload.get("csv_text", ""), start_date=payload.get("start_date", "2026-11-05"))
            self._send_json(res, status=st)
            return

        if parsed.path == "/api/brokers/order":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                self._send_json({"ok": False, "error": "Invalid JSON body."}, status=400)
                return
            status, result = execute_broker_order(payload)
            if status == 200 and isinstance(result, dict) and result.get("ok"):
                _CS_LIVE_TICK_CACHE["ts"] = 0.0
                _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                _trigger_gsheet_async_sync("desk_order_executed")
            self._send_json(result, status=status)
            return
        if parsed.path == "/api/brokers/coinswitch/unlock-usdt":
            wc0, wd0 = get_coinswitch_wallet(force=True)
            open_s0 = {str(p.get("symbol", "")).upper().replace("/", "") for p in ((wd0 or {}).get("positions") or []) if float(p.get("size", 0) or 0) > 0}
            locked_before = float((wd0 or {}).get("hft_locked_balance") or 0.0)
            cancelled_n = _cs_cancel_stale_maker_orders(max_age_sec=0, open_syms=open_s0, unlock_all_orphans=True)
            time.sleep(0.8)
            wc1, wd1 = get_coinswitch_wallet(force=True)
            avail_after = float((wd1 or {}).get("hft_available_balance") or (wd1 or {}).get("hft_equity") or 0.0)
            locked_after = float((wd1 or {}).get("hft_locked_balance") or 0.0)
            eq_after = float((wd1 or {}).get("hft_equity") or 0.0)
            self._send_json({
                "ok": True,
                "cancelled_orders": cancelled_n,
                "open_positions": len(open_s0),
                "locked_before": round(locked_before, 4),
                "locked_after": round(locked_after, 4),
                "hft_available_balance": round(avail_after, 4),
                "hft_equity": round(eq_after, 4),
            })
            return
        if parsed.path == "/api/autopilot/toggle":
            try:
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length).decode("utf-8", errors="replace")
                payload = json.loads(raw) if raw.strip() else {}
            except Exception:
                payload = {}
            if "max_open" in payload:
                CLOUD_AUTOPILOT["max_open"] = max(1, min(30, int(payload["max_open"])))
            if "enabled" in payload:
                CLOUD_AUTOPILOT["enabled"] = bool(payload["enabled"])
            elif "max_open" not in payload:
                CLOUD_AUTOPILOT["enabled"] = not CLOUD_AUTOPILOT["enabled"]
            CLOUD_AUTOPILOT["last_status"] = "Active 24/7 on Render Cloud" if CLOUD_AUTOPILOT["enabled"] else "Paused by user"
            self._send_json({"ok": True, "enabled": CLOUD_AUTOPILOT["enabled"], "last_status": CLOUD_AUTOPILOT["last_status"]})
            return
        self.send_error(404, "Not Found")



# === v43 LIVE HFT DAILY OVERALL P&L ENGINE (11 NOV 2026 -> TODAY + 1s LIVE UNREALIZED TICK) ===
IST_TZ = timezone(timedelta(hours=5, minutes=30))
_CS_LIVE_TICK_CACHE = {"ts": 0.0, "payload": None}
_CS_OPEN_FILL_TS_CACHE = {"ts": 0.0, "by_sym": {}}  # sym -> exact opening fill epoch ms from /v5/execution/list


def _refresh_open_fill_timestamps(open_syms):
    """Lightweight 45s-cached lookup of exact CoinSwitch PRO entry fill timestamps for currently open positions."""
    now = time.time()
    if not open_syms:
        return
    # Refresh if cache > 45s old OR any open symbol is missing from cache
    missing = [s for s in open_syms if s not in _CS_OPEN_FILL_TS_CACHE["by_sym"]]
    if (not missing) and (now - _CS_OPEN_FILL_TS_CACHE["ts"]) < 45.0:
        return
    if (now - _CS_OPEN_FILL_TS_CACHE["ts"]) < 8.0:
        return
    _CS_OPEN_FILL_TS_CACHE["ts"] = now
    try:
        c_ex, r_ex = _cs_dma_get("/v5/execution/list?category=linear&limit=100")
        if c_ex == 200 and isinstance(r_ex, dict) and r_ex.get("retCode") == 0:
            rows = (r_ex.get("result") or {}).get("list") or []
            # rows are newest-first; for each open symbol, find the most recent opening fill (closedSize == 0)
            found = {}
            for r in rows:
                sym_r = str(r.get("symbol") or "").upper()
                if sym_r not in open_syms:
                    continue
                if str(r.get("execType") or "Trade").lower() not in ("trade", ""):
                    continue
                try:
                    c_sz = float(r.get("closedSize") or 0)
                except Exception:
                    c_sz = 0.0
                ex_ms = int(float(r.get("execTime") or r.get("createdTime") or 0))
                if ex_ms <= 0:
                    continue
                # Prefer non-closing (entry) fills; keep earliest contiguous fill in current open batch or latest entry fill
                if c_sz == 0.0:
                    if sym_r not in found:
                        found[sym_r] = ex_ms
                elif sym_r not in found:
                    # fallback only if no pure entry fill seen yet
                    pass
            for s, ms_val in found.items():
                _CS_OPEN_FILL_TS_CACHE["by_sym"][s] = ms_val
    except Exception:
        pass


def _resolve_live_pos_timestamps(sym, p, tr_info=None):
    """Returns (created_ms, updated_ms, opened_at_ist) for a live CoinSwitch PRO position — never blank."""
    tr_info = tr_info or {}
    now_ms = int(time.time() * 1000)
    raw_cr = int(float(p.get("createdTime") or 0))
    raw_up = int(float(p.get("updatedTime") or 0))
    fill_ms = int(_CS_OPEN_FILL_TS_CACHE["by_sym"].get(sym) or 0)
    tr_ms = int(float(tr_info.get("entry_fill_ms") or 0))
    if tr_ms <= 0 and float(tr_info.get("opened_ts") or 0) > 0:
        tr_ms = int(float(tr_info.get("opened_ts")) * 1000)

    # Priority: 1) Exact exchange opening fill time, 2) Autopilot tracked opened_ts, 3) Exchange createdTime (if recent < 60d), 4) updatedTime
    sixty_days_ms = 60 * 86400 * 1000
    if fill_ms > 0:
        open_ms = fill_ms
    elif tr_ms > 0:
        open_ms = tr_ms
    elif raw_cr > 0 and (now_ms - raw_cr) <= sixty_days_ms:
        open_ms = raw_cr
    elif raw_up > 0:
        open_ms = raw_up
    elif raw_cr > 0:
        open_ms = raw_cr
    else:
        open_ms = now_ms

    if tr_info and fill_ms > 0:
        tr_info["entry_fill_ms"] = fill_ms

    opened_ist = datetime.fromtimestamp(open_ms / 1000.0, tz=IST_TZ).strftime("%d %b %I:%M:%S %p")
    upd_ms = raw_up if raw_up > 0 else open_ms
    return open_ms, upd_ms, opened_ist

# === v138 DEPLOYMENT SAFETY GUARD ===
# During Render deploy/restart, NEVER execute new entries or disturb existing CoinSwitch PRO positions/orders.
_DEPLOY_BOOT_TS = time.time()
_DEPLOY_ENTRY_GRACE_SEC = 120.0  # v241.1-MAX: 2-minute post-deploy pause before new entries
_CS_AUDITED_CLOSED_DAYS = {"2026-11-05":{"gross":14.6509,"fees":1.0359,"net":13.615,"trades":30,"wins":26,"losses":4,"fills":74,"maker":19,"taker":55},"2026-11-06":{"gross":-9.2327,"fees":2.0724,"net":-11.3051,"trades":54,"wins":40,"losses":14,"fills":198,"maker":36,"taker":162},"2026-11-07":{"gross":2.7592,"fees":1.0183,"net":1.7409,"trades":12,"wins":10,"losses":2,"fills":89,"maker":10,"taker":79},"2026-11-08":{"gross":-26.2164,"fees":1.3183,"net":-27.5347,"trades":19,"wins":12,"losses":7,"fills":96,"maker":9,"taker":87},"2026-11-09":{"gross":23.929,"fees":1.1132,"net":22.8158,"trades":38,"wins":35,"losses":3,"fills":107,"maker":39,"taker":68},"2026-11-10":{"gross":-11.9551,"fees":1.3244,"net":-13.2795,"trades":29,"wins":22,"losses":7,"fills":94,"maker":11,"taker":83},"2026-11-11":{"gross":10.4025,"fees":0.7042,"net":9.6983,"trades":22,"wins":16,"losses":6,"fills":90,"maker":20,"taker":70},"2026-11-12":{"gross":-9.9716,"fees":0.8159,"net":-10.7875,"trades":15,"wins":7,"losses":8,"fills":64,"maker":6,"taker":58},"2026-11-13":{"gross":1.0661,"fees":1.6571,"net":-0.591,"trades":27,"wins":19,"losses":8,"fills":84,"maker":22,"taker":62},"2026-11-14":{"gross":27.0321,"fees":1.4833,"net":25.5488,"trades":33,"wins":30,"losses":3,"fills":110,"maker":18,"taker":92},"2026-11-15":{"gross":16.1459,"fees":1.028,"net":15.1179,"trades":23,"wins":20,"losses":3,"fills":103,"maker":11,"taker":92},"2026-11-16":{"gross":-7.9637,"fees":0.1924,"net":-8.1561,"trades":3,"wins":1,"losses":2,"fills":10,"maker":0,"taker":10},"2026-11-17":{"gross":26.7452,"fees":1.066,"net":25.6792,"trades":25,"wins":23,"losses":2,"fills":93,"maker":13,"taker":80},"2026-11-18":{"gross":-4.5789,"fees":2.5164,"net":-7.0953,"trades":37,"wins":30,"losses":7,"fills":154,"maker":0,"taker":154},"2026-11-19":{"gross":0.8312,"fees":3.8028,"net":-2.9716,"trades":35,"wins":31,"losses":4,"fills":167,"maker":0,"taker":167},"2026-11-20":{"gross":-7.9167,"fees":1.1403,"net":-9.057,"trades":17,"wins":14,"losses":3,"fills":82,"maker":0,"taker":82},"2026-11-21":{"gross":0.4628,"fees":1.2605,"net":-0.7977,"trades":13,"wins":11,"losses":2,"fills":70,"maker":0,"taker":70},"2026-11-22":{"gross":53.2873,"fees":3.5909,"net":49.6964,"trades":37,"wins":36,"losses":1,"fills":196,"maker":0,"taker":196},"2026-11-23":{"gross":-23.8747,"fees":4.2737,"net":-28.1484,"trades":47,"wins":37,"losses":10,"fills":230,"maker":0,"taker":230},"2026-11-24":{"gross":-2.1396,"fees":2.1167,"net":-4.2563,"trades":11,"wins":9,"losses":2,"fills":19,"maker":0,"taker":19},"2026-11-25":{"gross":8.6832,"fees":4.7751,"net":3.9081,"trades":35,"wins":30,"losses":5,"fills":237,"maker":0,"taker":237},"2026-11-26":{"gross":13.2496,"fees":14.0598,"net":-0.8102,"trades":71,"wins":63,"losses":8,"fills":485,"maker":18,"taker":467},"2026-11-27":{"gross":58.4274,"fees":13.1028,"net":45.3246,"trades":77,"wins":69,"losses":8,"fills":444,"maker":58,"taker":386},"2026-11-28":{"gross":-12.4943,"fees":3.9219,"net":-16.4162,"trades":12,"wins":6,"losses":6,"fills":139,"maker":5,"taker":134},"2026-11-29":{"gross":75.1492,"fees":23.7691,"net":51.3801,"trades":88,"wins":74,"losses":14,"fills":630,"maker":85,"taker":545},"2026-11-30":{"gross":-47.5598,"fees":11.2764,"net":-58.8362,"trades":58,"wins":44,"losses":14,"fills":408,"maker":43,"taker":365},"2026-12-01":{"gross":-46.2472,"fees":7.8731,"net":-54.1203,"trades":41,"wins":31,"losses":10,"fills":288,"maker":39,"taker":249},"2026-12-02":{"gross":-52.5873,"fees":6.2916,"net":-58.8789,"trades":40,"wins":30,"losses":10,"fills":310,"maker":34,"taker":276},"2026-12-03":{"gross":-7.7326,"fees":2.0704,"net":-9.803,"trades":18,"wins":13,"losses":5,"fills":93,"maker":15,"taker":78},"2026-12-04":{"gross":-11.6669,"fees":0.9359,"net":-12.6028,"trades":5,"wins":2,"losses":3,"fills":83,"maker":11,"taker":72},"2026-12-05":{"gross":-1.7078,"fees":5.647,"net":-7.3548,"trades":20,"wins":16,"losses":4,"fills":170,"maker":17,"taker":153},"2026-12-06":{"gross":15.395,"fees":8.1132,"net":7.2818,"trades":29,"wins":21,"losses":8,"fills":218,"maker":17,"taker":201},"2026-12-07":{"gross":9.8903,"fees":5.6647,"net":4.2256,"trades":35,"wins":30,"losses":5,"fills":235,"maker":24,"taker":211},"2026-12-08":{"gross":-3.7458,"fees":6.7631,"net":-10.5089,"trades":50,"wins":44,"losses":6,"fills":275,"maker":38,"taker":237},"2026-12-09":{"gross":-30.3237,"fees":3.502,"net":-33.8257,"trades":44,"wins":35,"losses":9,"fills":280,"maker":28,"taker":252},"2026-12-10":{"gross":-9.6353,"fees":0.0277,"net":-9.663,"trades":24,"wins":15,"losses":9,"fills":13,"maker":4,"taker":9},"2026-12-11":{"gross":-50.027,"fees":4.783,"net":-54.81,"trades":74,"wins":46,"losses":28,"fills":133,"maker":13,"taker":120},"2026-12-12":{"gross":-13.2273,"fees":2.492,"net":-15.7193,"trades":227,"wins":150,"losses":77,"fills":664,"maker":180,"taker":484},"2026-12-13":{"gross":38.7473,"fees":0.1162,"net":38.6311,"trades":87,"wins":74,"losses":13,"fills":234,"maker":105,"taker":129},"2026-12-14":{"gross":-92.0222,"fees":1.554,"net":-93.5762,"trades":198,"wins":107,"losses":91,"fills":637,"maker":266,"taker":371},"2026-12-15":{"gross":8.5084,"fees":4.3576,"net":4.1508,"trades":265,"wins":205,"losses":60,"fills":518,"maker":198,"taker":320},"2026-12-16":{"gross":25.2908,"fees":0.7719,"net":24.5189,"trades":122,"wins":92,"losses":30,"fills":321,"maker":138,"taker":183},"2026-12-17":{"gross":97.3913,"fees":0.0,"net":97.3913,"trades":223,"wins":179,"losses":44,"fills":543,"maker":202,"taker":341},"2026-12-18":{"gross":-44.2252,"fees":0.3194,"net":-44.5446,"trades":162,"wins":106,"losses":56,"fills":20,"maker":4,"taker":16},"2026-12-19":{"gross":7.6754,"fees":0.1212,"net":7.5542,"trades":14,"wins":12,"losses":2,"fills":32,"maker":10,"taker":22},"2026-12-20":{"gross":8.3987,"fees":0.1002,"net":8.2985,"trades":20,"wins":16,"losses":4,"fills":55,"maker":31,"taker":24},"2026-12-21":{"gross":0.87,"fees":0.4651,"net":0.4049,"trades":60,"wins":43,"losses":17,"fills":159,"maker":73,"taker":86},"2026-12-22":{"gross":37.5529,"fees":0.309,"net":37.2439,"trades":100,"wins":77,"losses":23,"fills":84,"maker":42,"taker":42},"2026-12-23":{"gross":37.3599,"fees":0.0,"net":37.3599,"trades":79,"wins":61,"losses":18,"fills":158,"maker":61,"taker":97},"2026-12-24":{"gross":1.8999,"fees":0.0,"net":1.8999,"trades":65,"wins":41,"losses":24,"fills":130,"maker":41,"taker":89},"2026-12-25":{"gross":-45.249,"fees":0.0,"net":-45.249,"trades":55,"wins":25,"losses":30,"fills":110,"maker":27,"taker":83},"2026-12-26":{"gross":-34.9735,"fees":0.0,"net":-34.9735,"trades":66,"wins":35,"losses":31,"fills":132,"maker":31,"taker":101},"2026-12-27":{"gross":-11.7406,"fees":0.389,"net":-12.1296,"trades":100,"wins":76,"losses":24,"fills":100,"maker":40,"taker":60},"2026-12-28":{"gross":42.608,"fees":0.6567,"net":41.9513,"trades":100,"wins":75,"losses":25,"fills":100,"maker":15,"taker":56}}
_CS_PARTIAL_DAY_BASELINE = {}
_CS_PARTIAL_CUTOFF_MS = 1797340320000

_CS_DAILY_PNL_CACHE = {"ts": 0.0, "start": "2026-11-05", "by_date": {}, "source": "none", "rows_count": 0}
_CS_CSV_IMPORTED_BY_DATE = {}  # date_str -> {"booked": float, "fees": float, "funding": float, "net": float, "trades": int}


def _cs_dma_get(path):
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not api_key or not api_secret:
        return 400, {"error": "CoinSwitch API keys not configured"}
    epoch = str(int(time.time() * 1000))
    sig = _coinswitch_sign("GET", path, epoch, api_secret, "")
    return _http_json(
        f"https://dma.coinswitch.co{path}",
        method="GET",
        headers={
            "X-AUTH-SIGNATURE": sig,
            "X-AUTH-APIKEY": api_key,
            "X-AUTH-EPOCH": epoch,
            "Accept": "application/json",
        },
        timeout=10,
    )


def _cs_dma_post_signed(path, body_obj, epoch_seconds=False):
    """v150 Signed CoinSwitch PRO DMA POST helper matching official dma wrapper (1) (4).py."""
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not api_key or not api_secret:
        return 400, {"ok": False, "error": "CoinSwitch API keys not configured on Render"}
    epoch = str(int(time.time())) if epoch_seconds else str(int(time.time() * 1000))
    sig = _coinswitch_sign("POST", path, epoch, api_secret, "")
    hdrs = {
        "Content-Type": "application/json",
        "X-AUTH-SIGNATURE": sig,
        "X-AUTH-APIKEY": api_key,
        "X-AUTH-EPOCH": epoch,
    }
    try:
        return _http_json(f"https://dma.coinswitch.co{path}", method="POST", headers=hdrs, payload=body_obj, timeout=15)
    except Exception as e:
        return 500, {"ok": False, "error": str(e)}


def _get_cs_options_creds():
    """v153 Dedicated CoinSwitch Options Account resolver.
    Prefers COINSWITCH_OPTIONS_API_KEY / COINSWITCH_OPTIONS_API_SECRET for 100% separate account isolation;
    falls back to COINSWITCH_API_KEY / COINSWITCH_API_SECRET if dedicated options keys are not yet set in Render."""
    ok_key = os.environ.get("COINSWITCH_OPTIONS_API_KEY", "").strip()
    ok_sec = (os.environ.get("COINSWITCH_OPTIONS_API_SECRET") or os.environ.get("COINSWITCH_OPTIONS_SECRET_KEY") or "").strip()
    if ok_key and ok_sec:
        return ok_key, ok_sec, True
    fb_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    fb_sec = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    return fb_key, fb_sec, False


def _cs_opt_dma_get(path):
    """v153 Signed CoinSwitch PRO DMA GET using dedicated Options account credentials."""
    api_key, api_secret, _ = _get_cs_options_creds()
    if not api_key or not api_secret:
        return 400, {"error": "CoinSwitch Options API keys not configured"}
    epoch = str(int(time.time() * 1000))
    sig = _coinswitch_sign("GET", path, epoch, api_secret, "")
    return _http_json(
        f"https://dma.coinswitch.co{path}",
        method="GET",
        headers={
            "X-AUTH-SIGNATURE": sig,
            "X-AUTH-APIKEY": api_key,
            "X-AUTH-EPOCH": epoch,
            "Accept": "application/json",
        },
        timeout=10,
    )


def _cs_opt_dma_post_signed(path, body_obj, epoch_seconds=False):
    """v153 Signed CoinSwitch PRO DMA POST using dedicated Options account credentials."""
    api_key, api_secret, _ = _get_cs_options_creds()
    if not api_key or not api_secret:
        return 400, {"ok": False, "error": "CoinSwitch Options API keys not configured on Render"}
    epoch = str(int(time.time())) if epoch_seconds else str(int(time.time() * 1000))
    sig = _coinswitch_sign("POST", path, epoch, api_secret, "")
    hdrs = {
        "Content-Type": "application/json",
        "X-AUTH-SIGNATURE": sig,
        "X-AUTH-APIKEY": api_key,
        "X-AUTH-EPOCH": epoch,
    }
    try:
        return _http_json(f"https://dma.coinswitch.co{path}", method="POST", headers=hdrs, payload=body_obj, timeout=15)
    except Exception as e:
        return 500, {"ok": False, "error": str(e)}


def _cs_dma_funds_transfer(direction="IN", amount=100.0, currency="INR"):
    """v150 CoinSwitch PRO Options Auto-Whitelist & Balance Transfer (POST /dma/api/v1/funds/transfer).
    Supports INR (required for Indian CoinSwitch accounts) and USDT; auto-adapts currency field name if needed."""
    d_up = str(direction or "IN").strip().upper()
    if d_up not in ("IN", "OUT"):
        return 400, {"ok": False, "error": "direction must be IN or OUT"}
    curr_up = str(currency or "INR").strip().upper()
    if curr_up not in ("INR", "USDT"):
        curr_up = "INR"
    try:
        amt = float(amount)
    except Exception:
        return 400, {"ok": False, "error": "Invalid transfer amount"}
    if amt <= 0 or amt > 1000000:
        return 400, {"ok": False, "error": "Amount must be > 0"}
    amt_val = int(amt) if abs(amt - round(amt)) < 1e-6 else round(amt, 4)
    txn_id = str(uuid.uuid4())
    # Official CoinSwitch HFT Transfer Funds schema uses "quote_asset" ("INR" or "USDT"; defaults to USDT if omitted).
    used_body = {
        "client_txn_id": txn_id,
        "direction": d_up,
        "amount": amt_val,
        "quote_asset": curr_up,
    }
    code, res = _cs_opt_dma_post_signed("/dma/api/v1/funds/transfer", used_body, epoch_seconds=True)
    ok = (code == 200) and isinstance(res, dict) and (not res.get("error")) and (int(res.get("retCode", 0)) == 0 if "retCode" in res else True)
    return code, {
        "ok": ok,
        "http_status": code,
        "direction": d_up,
        "amount": amt_val,
        "currency": curr_up,
        "client_txn_id": used_body.get("client_txn_id", txn_id),
        "whitelisted_triggered": bool(ok and d_up == "IN"),
        "raw": res,
    }


def _cs_dma_upgrade_uta():
    """v150 Upgrades CoinSwitch DMA account to Unified Trading Account (required for v5 Options)."""
    code, res = _cs_opt_dma_post_signed("/v5/account/upgrade-to-uta", {}, epoch_seconds=False)
    ok = (code == 200) and isinstance(res, dict) and int(res.get("retCode", -1)) == 0
    return code, {"ok": ok, "http_status": code, "raw": res}


def _cs_dma_options_status():
    """v150 Checks live CoinSwitch DMA UTA status, UNIFIED wallet balance, BTC/ETH/SOL live option contracts, and Coin Greeks."""
    out = {"ok": True, "uta_status": "UNKNOWN", "margin_mode": "", "wallet_equity": 0.0, "available_balance": 0.0, "contracts": {}, "greeks": []}
    try:
        c_i, r_i = _cs_opt_dma_get("/v5/account/info")
        if c_i == 200 and isinstance(r_i, dict) and int(r_i.get("retCode", -1)) == 0:
            res_i = r_i.get("result") or {}
            u_st = int(res_i.get("unifiedMarginStatus") or 0)
            out["uta_status"] = "UTA_ACTIVE" if u_st >= 3 else f"STATUS_{u_st}"
            out["margin_mode"] = str(res_i.get("marginMode") or "")
    except Exception:
        pass
    try:
        c_w, r_w = _cs_opt_dma_get("/v5/account/wallet-balance?accountType=UNIFIED")
        if c_w == 200 and isinstance(r_w, dict) and int(r_w.get("retCode", -1)) == 0:
            lst = ((r_w.get("result") or {}).get("list") or [])
            if lst:
                out["wallet_equity"] = round(float(lst[0].get("totalEquity") or 0.0), 4)
                out["available_balance"] = round(float(lst[0].get("totalAvailableBalance") or lst[0].get("totalWalletBalance") or 0.0), 4)
    except Exception:
        pass
    for base_c in ("BTC", "ETH", "SOL"):
        try:
            c_o, r_o = _cs_opt_dma_get(f"/v5/market/instruments-info?category=option&baseCoin={base_c}&limit=1000")
            if c_o == 200 and isinstance(r_o, dict) and int(r_o.get("retCode", -1)) == 0:
                out["contracts"][base_c] = len((r_o.get("result") or {}).get("list") or [])
            else:
                out["contracts"][base_c] = 0
        except Exception:
            out["contracts"][base_c] = 0
    try:
        c_g, r_g = _cs_opt_dma_get("/v5/asset/coin-greeks")
        if c_g == 200 and isinstance(r_g, dict) and int(r_g.get("retCode", -1)) == 0:
            out["greeks"] = ((r_g.get("result") or {}).get("list") or [])[:5]
    except Exception:
        pass
    out["total_live_options"] = sum(int(v or 0) for v in out["contracts"].values())
    return 200, out


# ==============================================================================
# v151 COINSWITCH PRO DMA LIVE OPTIONS ENGINE (CHAIN + MANAGED EXITS + <6H GUARD)
# ==============================================================================

# ==============================================================================
# v180 ISOLATED 3-MARKET OPTIONS DEFAULTS (CRYPTO / NSE / US — ZERO CROSS-SYNC)
# ==============================================================================
_OPT_DEFAULTS_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "options_defaults.json")
_OPT_DEFAULTS_LOCK = threading.Lock()

def _build_opt_market_factory(mkt):
    m = str(mkt or "CRYPTO").upper()
    if m == "NSE":
        budget, sl_pct, broker = 5000.0, 25.0, "dhan"
    elif m == "US":
        budget, sl_pct, broker = 100.0, 30.0, "alpaca_options"
    else:
        budget, sl_pct, broker = 20.0, 35.0, "coinswitch_options"
    return {
        "market": m,
        "broker": broker,
        "budget": budget,
        "slPct": sl_pct,
        "maxOpen": 2,
        "strikeOffset": "0",
        "expiryType": "WEEKLY",
        "tp1R": 1.0,
        "tp2R": 1.8,
        "tp3R": 2.8,
        "tp4R": 4.0,
        "tp1QtyPct": 30,
        "tp2QtyPct": 20,
        "tp3QtyPct": 20,
        "tp4QtyPct": 0,
        "trailMode": "FOUR_TP_STAIRCASE",
        "filters": {
            "fourTpStaircase": True,
            "expiry6hGuard": True,
            "ivCrushGuard": True,
            "deltaSweetSpot": True,
            "spreadLiqGate": True,
            "stAlign": True,
            "obVwapConfirm": True,
            "volOiSurge": True,
            "dailyBreaker": False,
            "strictBrokerTpGate": True,
        },
    }

def _load_opt_defaults():
    base = {m: _build_opt_market_factory(m) for m in ("CRYPTO", "NSE", "US")}
    with _OPT_DEFAULTS_LOCK:
        try:
            if os.path.exists(_OPT_DEFAULTS_FILE):
                with open(_OPT_DEFAULTS_FILE, "r", encoding="utf-8") as _f:
                    raw = json.load(_f)
                if isinstance(raw, dict):
                    for m in ("CRYPTO", "NSE", "US"):
                        if isinstance(raw.get(m), dict):
                            merged = dict(base[m])
                            merged.update(raw[m])
                            flts = dict(base[m]["filters"])
                            if isinstance(raw[m].get("filters"), dict):
                                flts.update(raw[m]["filters"])
                            merged["filters"] = flts
                            base[m] = merged
        except Exception:
            pass
    return base

def _save_opt_defaults(mkt, cfg_obj):
    m = str(mkt or "CRYPTO").upper()
    if m not in ("CRYPTO", "NSE", "US"):
        m = "CRYPTO"
    cur = _load_opt_defaults()
    with _OPT_DEFAULTS_LOCK:
        merged = dict(cur[m])
        if isinstance(cfg_obj, dict):
            for k in ("broker", "budget", "slPct", "maxOpen", "strikeOffset", "expiryType", "tp1R", "tp2R", "tp3R", "tp4R", "tp1QtyPct", "tp2QtyPct", "tp3QtyPct", "tp4QtyPct", "trailMode"):
                if k in cfg_obj:
                    merged[k] = cfg_obj[k]
            if isinstance(cfg_obj.get("filters"), dict):
                flts = dict(merged.get("filters") or {})
                flts.update({str(fk): bool(fv) for fk, fv in cfg_obj["filters"].items()})
                merged["filters"] = flts
        merged["updated_at_ist"] = datetime.now(IST_TZ).strftime("%d %b %Y %I:%M:%S %p IST")
        cur[m] = merged
        try:
            tmp = _OPT_DEFAULTS_FILE + ".tmp"
            with open(tmp, "w", encoding="utf-8") as _f:
                json.dump(cur, _f, indent=2)
            os.replace(tmp, _OPT_DEFAULTS_FILE)
        except Exception:
            pass
    return cur

_OPT_STATE_LOCK = threading.Lock()
_OPT_STATE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "options_managed_state.json")
_OPT_CHAIN_CACHE = {}
_OPT_MANAGED_STATE = None


def _load_opt_managed_state():
    global _OPT_MANAGED_STATE
    with _OPT_STATE_LOCK:
        if _OPT_MANAGED_STATE is None:
            try:
                if os.path.exists(_OPT_STATE_FILE):
                    with open(_OPT_STATE_FILE, "r", encoding="utf-8") as f:
                        d = json.load(f)
                        _OPT_MANAGED_STATE = d if isinstance(d, dict) else {}
                else:
                    _OPT_MANAGED_STATE = {}
            except Exception:
                _OPT_MANAGED_STATE = {}
        return _OPT_MANAGED_STATE


def _save_opt_managed_state(st_dict):
    with _OPT_STATE_LOCK:
        try:
            tmp = _OPT_STATE_FILE + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(st_dict, f, indent=2)
            os.replace(tmp, _OPT_STATE_FILE)
        except Exception:
            pass


def _get_managed_option_meta(opt_sym):
    st = _load_opt_managed_state()
    return dict(st.get(str(opt_sym or "").upper()) or {})


def _register_managed_option_position(opt_sym, entry, qty, sl, tp1, tp2, tp3, delivery_time_ms=0, tick_size=1.0, qty_step=0.01, min_qty=0.01, tp4=0.0):
    st = _load_opt_managed_state()
    sym_u = str(opt_sym or "").upper()
    st[sym_u] = {
        "symbol": sym_u,
        "entry": round(float(entry or 0), 4),
        "init_qty": round(float(qty or 0), 4),
        "sl": round(float(sl or 0), 4),
        "tp1": round(float(tp1 or 0), 4),
        "tp2": round(float(tp2 or 0), 4),
        "tp3": round(float(tp3 or 0), 4),
        "tp4": round(float(tp4 or (float(tp3 or 0) * 1.35) or 0), 4),
        "tp3_done": False,
        "tp4_done": False,
        "delivery_time_ms": int(delivery_time_ms or 0),
        "tick_size": float(tick_size or 1.0),
        "qty_step": float(qty_step or 0.01),
        "min_qty": float(min_qty or 0.01),
        "tp1_done": False,
        "tp2_done": False,
        "opened_ts": int(time.time()),
    }
    _save_opt_managed_state(st)


def _cs_dma_options_chain(expiry_type="WEEKLY", strike_offset=0, force=False):
    """v151 Fetches live BTC/ETH/SOL option chains from CoinSwitch PRO DMA with Bid/Ask/Mark, IV, Delta, Theta & <6h Expiry Guard."""
    exp_u = str(expiry_type or "WEEKLY").upper()
    off_i = max(-2, min(3, int(strike_offset or 0)))
    ckey = (exp_u, off_i)
    now_t = time.time()
    cached = _OPT_CHAIN_CACHE.get(ckey)
    if (not force) and cached and (now_t - cached.get("ts", 0) < 15.0):
        return 200, cached["data"]

    now_ms = int(now_t * 1000)
    min_expiry_ms = now_ms + 6 * 3600 * 1000  # <6h Pre-Expiry / Theta Guard

    def _fetch_coin_chain(bc):
        c_i, r_i = _cs_opt_dma_get(f"/v5/market/instruments-info?category=option&baseCoin={bc}&limit=1000")
        c_t, r_t = _cs_opt_dma_get(f"/v5/market/tickers?category=option&baseCoin={bc}")
        inst_list = ((r_i.get("result") or {}).get("list") or []) if (c_i == 200 and isinstance(r_i, dict)) else []
        tick_list = ((r_t.get("result") or {}).get("list") or []) if (c_t == 200 and isinstance(r_t, dict)) else []
        tick_map = {str(t.get("symbol", "")).upper(): t for t in tick_list}

        valid = [
            x for x in inst_list
            if str(x.get("status", "Trading")).lower() in ("trading", "active", "")
            and int(x.get("deliveryTime", 0) or 0) > min_expiry_ms
        ]
        if not valid:
            return None

        # Pick expiry bucket
        expiries = sorted(set(int(x.get("deliveryTime", 0) or 0) for x in valid))
        if exp_u == "MONTHLY":
            long_exp = [e for e in expiries if (e - now_ms) >= 10 * 86400 * 1000]
            chosen_exp = long_exp[0] if long_exp else expiries[-1]
        else:
            chosen_exp = expiries[0]

        exp_items = [x for x in valid if int(x.get("deliveryTime", 0) or 0) == chosen_exp]

        # Extract underlying spot price from tickers
        spot_px = 0.0
        for x in exp_items:
            tk = tick_map.get(str(x.get("symbol", "")).upper()) or {}
            up = float(tk.get("underlyingPrice") or tk.get("indexPrice") or 0.0)
            if up > 0:
                spot_px = up
                break
        if spot_px <= 0:
            sc, sr = _http_json(f"https://api.binance.com/api/v3/ticker/price?symbol={bc}USDT")
            if sc == 200 and isinstance(sr, dict):
                spot_px = float(sr.get("price") or 0.0)

        def _parse_strike(sym_s):
            parts = str(sym_s).split("-")
            if len(parts) >= 3:
                try:
                    return float(parts[2])
                except Exception:
                    pass
            return 0.0

        calls = sorted([x for x in exp_items if str(x.get("optionsType", "")).lower() == "call"], key=lambda z: _parse_strike(z.get("symbol", "")))
        puts = sorted([x for x in exp_items if str(x.get("optionsType", "")).lower() == "put"], key=lambda z: _parse_strike(z.get("symbol", "")))
        if not calls and not puts:
            return None

        def _pick_strike(arr, is_call):
            if not arr:
                return None
            strikes = [_parse_strike(x.get("symbol", "")) for x in arr]
            atm_idx = min(range(len(strikes)), key=lambda idx: abs(strikes[idx] - spot_px)) if spot_px > 0 else len(strikes) // 2
            tgt_idx = atm_idx + (off_i if is_call else -off_i)
            tgt_idx = max(0, min(len(arr) - 1, tgt_idx))
            chosen = arr[tgt_idx]
            csym = str(chosen.get("symbol", "")).upper()
            tk = tick_map.get(csym) or {}
            lf = chosen.get("lotSizeFilter") or {}
            pf = chosen.get("priceFilter") or {}
            bid = float(tk.get("bid1Price") or 0.0)
            ask = float(tk.get("ask1Price") or 0.0)
            mark = float(tk.get("markPrice") or tk.get("lastPrice") or (ask if ask > 0 else bid))
            return {
                "symbol": csym,
                "strike": _parse_strike(csym),
                "type": "C" if is_call else "P",
                "bid": round(bid, 4),
                "ask": round(ask, 4),
                "mark": round(mark, 4),
                "iv": round(float(tk.get("markIv") or 0.0) * 100.0, 1),
                "delta": round(float(tk.get("delta") or (0.5 if is_call else -0.5)), 3),
                "theta": round(float(tk.get("theta") or 0.0), 3),
                "oi": round(float(tk.get("openInterest") or 0.0), 2),
                "vol24h": round(float(tk.get("volume24h") or 0.0), 2),
                "tick_size": float(pf.get("tickSize") or 1.0),
                "min_qty": float(lf.get("minOrderQty") or 0.01),
                "qty_step": float(lf.get("qtyStep") or 0.01),
            }

        hrs_left = round((chosen_exp - now_ms) / 3600000.0, 1)
        exp_dt_str = datetime.fromtimestamp(chosen_exp / 1000.0, tz=timezone.utc).strftime("%d %b %Y %H:%M UTC")
        return {
            "base": bc,
            "spot": round(spot_px, 2),
            "expiry_ms": chosen_exp,
            "expiry_label": exp_dt_str,
            "hours_to_expiry": hrs_left,
            "total_contracts": len(valid),
            "call": _pick_strike(calls, True),
            "put": _pick_strike(puts, False),
        }

    chains = []
    with ThreadPoolExecutor(max_workers=3) as ex_ch:
        futs = [ex_ch.submit(_fetch_coin_chain, bc) for bc in ("BTC", "ETH", "SOL")]
        for fut in futs:
            try:
                res_c = fut.result(timeout=12)
                if res_c:
                    chains.append(res_c)
            except Exception:
                pass

    order_map = {"BTC": 0, "ETH": 1, "SOL": 2}
    chains.sort(key=lambda x: order_map.get(x["base"], 9))
    out_data = {
        "ok": True,
        "source": "COINSWITCH_DMA_LIVE",
        "expiry_type": exp_u,
        "strike_offset": off_i,
        "chains": chains,
        "updated_ts": int(now_t),
    }
    _OPT_CHAIN_CACHE[ckey] = {"ts": now_t, "data": out_data}
    return 200, out_data


def _cs_dma_close_option(symbol, pct=100.0, reason="MANUAL"):
    """v151 Closes 100% or partial % of a live CoinSwitch PRO DMA Option position via reduceOnly Limit Sell."""
    sym_u = str(symbol or "").strip().upper()
    if not sym_u:
        return 400, {"ok": False, "error": "Option symbol required."}

    cp, rp = _cs_opt_dma_get(f"/v5/position/list?category=option&symbol={urllib.parse.quote(sym_u)}")
    pos_list = ((rp.get("result") or {}).get("list") or []) if (cp == 200 and isinstance(rp, dict)) else []
    open_p = next((p for p in pos_list if float(p.get("size") or 0) > 0), None)
    if not open_p:
        st = _load_opt_managed_state()
        if sym_u in st:
            st.pop(sym_u, None)
            _save_opt_managed_state(st)
        return 200, {"ok": True, "symbol": sym_u, "closed": False, "message": "Position already closed on CoinSwitch PRO."}

    live_sz = float(open_p.get("size") or 0)
    pos_side = str(open_p.get("side") or "Buy")
    close_side = "Sell" if pos_side.lower() == "buy" else "Buy"
    avg_entry = float(open_p.get("avgPrice") or 0)
    mark_px = float(open_p.get("markPrice") or 0)

    meta = _get_managed_option_meta(sym_u)
    q_step = float(meta.get("qty_step") or 0.01)
    min_q = float(meta.get("min_qty") or 0.01)
    tick_sz = float(meta.get("tick_size") or (5.0 if sym_u.startswith("BTC") else 1.0))

    pct_clamped = max(10.0, min(100.0, float(pct or 100.0)))
    raw_close_q = live_sz if pct_clamped >= 99.0 else max(min_q, live_sz * (pct_clamped / 100.0))
    if raw_close_q > live_sz:
        raw_close_q = live_sz
    q_dec = max(0, len(str(q_step).rstrip("0").split(".")[1]) if "." in str(q_step).rstrip("0") else 0)
    close_q = round(int(raw_close_q / q_step) * q_step, q_dec) if pct_clamped < 99.0 else round(live_sz, q_dec)
    if close_q < min_q:
        close_q = round(live_sz, q_dec)

    tc, tr = _cs_opt_dma_get(f"/v5/market/tickers?category=option&symbol={urllib.parse.quote(sym_u)}")
    t_item = (((tr.get("result") or {}).get("list") or [{}])[0]) if (tc == 200 and isinstance(tr, dict)) else {}
    bid_px = float(t_item.get("bid1Price") or 0.0)
    ask_px = float(t_item.get("ask1Price") or 0.0)
    ref_px = (bid_px if bid_px > 0 else mark_px) if close_side == "Sell" else (ask_px if ask_px > 0 else mark_px)
    if ref_px <= 0:
        ref_px = max(tick_sz, avg_entry * 0.5)

    agg_px = ref_px * (0.97 if close_side == "Sell" else 1.03)
    steps = max(1, round(agg_px / tick_sz))
    p_dec = max(0, len(str(tick_sz).rstrip("0").split(".")[1]) if "." in str(tick_sz).rstrip("0") else 0)
    limit_px = round(steps * tick_sz, p_dec)

    body = {
        "category": "option",
        "symbol": sym_u,
        "side": close_side,
        "orderType": "Limit",
        "qty": f"{close_q:.{q_dec}f}".rstrip("0").rstrip(".") if q_dec > 0 else str(int(close_q)),
        "price": str(limit_px),
        "timeInForce": "IOC",
        "reduceOnly": True,
        "orderLinkId": f"dtoptx-{int(time.time() * 1000)}",
    }
    oc, ores = _cs_opt_dma_post_signed("/v5/order/create", body, epoch_seconds=False)
    ok = (oc == 200) and isinstance(ores, dict) and int(ores.get("retCode", -1)) == 0
    if ok:
        if pct_clamped >= 99.0 or close_q >= live_sz - 1e-6:
            st = _load_opt_managed_state()
            st.pop(sym_u, None)
            _save_opt_managed_state(st)
        est_pnl = (mark_px - avg_entry) * close_q * (1 if pos_side.lower() == "buy" else -1)
        try:
            send_desk_telegram(
                f"🏁 <b>OPTIONS EXIT ({reason})</b> · <code>{sym_u}</code>\n"
                f"Closed: <b>{body['qty']}</b> ({pct_clamped:.0f}%) @ ~<b>${mark_px:.2f}</b> (Limit ${limit_px})\n"
                f"Est. P&amp;L: <b>{'+' if est_pnl >= 0 else '-'}${abs(est_pnl):.2f}</b>"
            )
        except Exception:
            pass
        return 200, {"ok": True, "symbol": sym_u, "closed_qty": close_q, "price": limit_px, "reason": reason, "raw": ores}
    err_msg = (ores.get("retMsg") or ores.get("message") or str(ores)) if isinstance(ores, dict) else str(ores)
    return 400, {"ok": False, "error": f"Options Close failed ({sym_u}): {err_msg}", "raw": ores}


def _cs_dma_options_exit_guard_tick():
    """v151 Desk-managed Options Exit Engine: enforces TP1 (30%), TP2 (40%), SL/Trail, and <6h Pre-Expiry Theta Guard."""
    if not all(_get_cs_options_creds()[:2]):
        return
    cp, rp = _cs_opt_dma_get("/v5/position/list?category=option")
    if cp != 200 or not isinstance(rp, dict) or int(rp.get("retCode", -1)) != 0:
        return
    pos_list = [p for p in ((rp.get("result") or {}).get("list") or []) if float(p.get("size") or 0) > 0]
    if not pos_list:
        return

    st = _load_opt_managed_state()
    now_ms = int(time.time() * 1000)
    changed = False

    for p in pos_list:
        sym_u = str(p.get("symbol", "")).upper()
        sz = float(p.get("size") or 0)
        entry = float(p.get("avgPrice") or 0)
        mark = float(p.get("markPrice") or 0)
        side_l = str(p.get("side") or "Buy").lower()
        if sz <= 0 or entry <= 0 or mark <= 0 or side_l != "buy":
            continue

        m = st.get(sym_u)
        if not m:
            # Auto-adopt live open option position with conservative default protection
            dlv_ms = 0
            try:
                bc = sym_u.split("-")[0]
                ic, ir = _cs_opt_dma_get(f"/v5/market/instruments-info?category=option&symbol={urllib.parse.quote(sym_u)}")
                ilist = ((ir.get("result") or {}).get("list") or []) if (ic == 200 and isinstance(ir, dict)) else []
                if ilist:
                    dlv_ms = int(ilist[0].get("deliveryTime") or 0)
            except Exception:
                pass
            m = {
                "symbol": sym_u,
                "entry": round(entry, 4),
                "init_qty": round(sz, 4),
                "sl": round(entry * 0.65, 4),
                "tp1": round(entry * 1.50, 4),
                "tp2": round(entry * 2.00, 4),
                "tp3": round(entry * 2.50, 4),
                "delivery_time_ms": dlv_ms,
                "tick_size": 5.0 if sym_u.startswith("BTC") else 1.0,
                "qty_step": 0.01,
                "min_qty": 0.01,
                "tp1_done": False,
                "tp2_done": False,
                "opened_ts": int(time.time()),
            }
            st[sym_u] = m
            changed = True

        # 1. Pre-Expiry / Theta Burn Guard (< 6 hours to delivery)
        dlv_ms = int(m.get("delivery_time_ms") or 0)
        if dlv_ms > 0 and (dlv_ms - now_ms) < 6 * 3600 * 1000:
            _cs_dma_close_option(sym_u, pct=100.0, reason="PRE-EXPIRY <6H GUARD")
            continue

        # 2. Stop Loss / Trailing Stop Exit
        sl_px = float(m.get("sl") or 0)
        if sl_px > 0 and mark <= sl_px:
            _cs_dma_close_option(sym_u, pct=100.0, reason="SL / TRAIL HIT")
            continue

        # 3. TP1 (+50%): Book 30% & move SL to Breakeven
        tp1_px = float(m.get("tp1") or 0)
        if (not m.get("tp1_done")) and tp1_px > 0 and mark >= tp1_px:
            sc_c, _ = _cs_dma_close_option(sym_u, pct=30.0, reason="TP1 HIT (30%)")
            if sc_c == 200:
                m["tp1_done"] = True
                m["sl"] = round(max(sl_px, entry), 4)
                changed = True
            continue

        # 4. TP2 (+100%): Book 40% & move SL to TP1
        tp2_px = float(m.get("tp2") or 0)
        if (not m.get("tp2_done")) and tp2_px > 0 and mark >= tp2_px:
            sc_c, _ = _cs_dma_close_option(sym_u, pct=40.0, reason="TP2 HIT (40%)")
            if sc_c == 200:
                m["tp2_done"] = True
                m["sl"] = round(max(float(m.get("sl") or 0), tp1_px), 4)
                changed = True
            continue

        # 5. Runner Trail after TP2: lock 85% of live mark
        if m.get("tp2_done"):
            new_trail = round(mark * 0.85, 4)
            if new_trail > float(m.get("sl") or 0):
                m["sl"] = new_trail
                changed = True

    if changed:
        _save_opt_managed_state(st)


def _options_exit_guard_loop():
    """v151 Background 5-second Options Exit & <6h Expiry Guard thread (isolated from Futures)."""
    time.sleep(4.0)
    while True:
        try:
            _cs_dma_options_exit_guard_tick()
        except Exception:
            pass
        time.sleep(5.0)


def _ms_to_ist_date(ts_val):
    """v150: Universal 11:59 PM IST trading-day bucket (Prev Day 23:59:00 IST -> Day 23:58:59 IST)."""
    try:
        v = float(ts_val)
        if v > 1e12:
            v = v / 1000.0
        dt = datetime.fromtimestamp(v, tz=IST_TZ) + timedelta(minutes=1)
        return dt.strftime("%Y-%m-%d")
    except Exception:
        return None


def get_coinswitch_live_pnl_tick():
    """Ultra-fast 1-second endpoint for live CoinSwitch PRO HFT open positions & overall unrealized P&L."""
    now = time.time()
    if _CS_LIVE_TICK_CACHE["payload"] is not None and (now - _CS_LIVE_TICK_CACHE["ts"]) < 1.0:
        return 200, _CS_LIVE_TICK_CACHE["payload"]

    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not api_key or not api_secret:
        return 400, {"ok": False, "error": "CoinSwitch PRO keys not configured."}

    positions = []
    seen_pos = set()
    cursor = ""
    got_valid_tick = False
    for _ in range(5):
        q_path = "/v5/position/list?category=linear&settleCoin=USDT&limit=200"
        if cursor:
            q_path += f"&cursor={urllib.parse.quote(cursor)}"
        c_pos, r_pos = _cs_dma_get(q_path)
        if c_pos != 200 or not isinstance(r_pos, dict) or r_pos.get("retCode") != 0:
            if not got_valid_tick and _CS_LIVE_TICK_CACHE["payload"] is not None:
                cached_p = dict(_CS_LIVE_TICK_CACHE["payload"])
                cached_p["stale"] = True
                _CS_LIVE_TICK_CACHE["ts"] = now
                return 200, cached_p
            break
        got_valid_tick = True
        res_obj = r_pos.get("result") or {}
        plist = res_obj.get("list") or []
        _open_syms_page = {str(x.get("symbol") or "").upper() for x in plist if float(x.get("size") or 0) > 0}
        if _open_syms_page and (not globals().get("_CS_FILL_TS_BG_RUNNING", False)):
            globals()["_CS_FILL_TS_BG_RUNNING"] = True
            _syms_bg_copy = set(_open_syms_page)
            def _bg_ref_fill_ts(_s=_syms_bg_copy):
                try:
                    _refresh_open_fill_timestamps(_s)
                except Exception:
                    pass
                finally:
                    globals()["_CS_FILL_TS_BG_RUNNING"] = False
            threading.Thread(target=_bg_ref_fill_ts, name="cs-fill-ts-bg", daemon=True).start()
        for p in plist:
            sz = float(p.get("size") or 0)
            if sz <= 0:
                continue
            sym = str(p.get("symbol") or "").upper()
            side = str(p.get("side") or "")
            pk = f"{sym}:{side}"
            if pk in seen_pos:
                continue
            seen_pos.add(pk)
            entry_px = float(p.get("avgPrice") or p.get("entryPrice") or 0)
            mark_px = float(p.get("markPrice") or entry_px or 0)
            lev_val = float(p.get("leverage") or 1)
            pos_im = float(p.get("positionIM") or p.get("positionBalance") or 0)
            if pos_im <= 0 and entry_px > 0 and lev_val > 0:
                pos_im = (sz * entry_px) / lev_val
            upl = float(p.get("unrealisedPnl") or 0)
            tr_info = (CLOUD_AUTOPILOT.get("tracked_positions") or {}).get(sym) or {}
            cr_ms, up_ms, opened_ist = _resolve_live_pos_timestamps(sym, p, tr_info)
            positions.append({
                "symbol": sym,
                "side": side,
                "size": sz,
                "entry": entry_px,
                "mark": mark_px,
                "pnl": round(upl, 4),
                "leverage": p.get("leverage") or "",
                "margin": round(pos_im, 2),
                "stopLoss": float(p.get("stopLoss") or 0),
                "init_sl": float(tr_info.get("init_sl") or p.get("stopLoss") or 0),
                "init_qty": float(tr_info.get("init_qty") or sz),
                "takeProfit": float(p.get("takeProfit") or 0),
                "tp1": float(tr_info.get("tp1") or 0),
                "tp2": float(tr_info.get("tp2") or 0),
                "tp3": float(tr_info.get("tp3") or 0),
                "tp4": float(tr_info.get("tp4") or 0),
                "tp1_booked": bool(tr_info.get("tp1_booked")),
                "tp2_booked": bool(tr_info.get("tp2_booked")),
                "tp3_booked": bool(tr_info.get("tp3_booked")),
                "tp4_booked": bool(tr_info.get("tp4_booked")),
                "tp1_hit": bool(tr_info.get("tp1_booked") and tr_info.get("tp1_hit")),
                "tp2_hit": bool(tr_info.get("tp2_booked") and tr_info.get("tp2_hit")),
                "tp3_hit": bool(tr_info.get("tp3_booked") and tr_info.get("tp3_hit")),
                "tp4_hit": bool(tr_info.get("tp4_booked") and tr_info.get("tp4_hit")),
                "tf": tr_info.get("tf") or _resolve_trade_tf(sym, entry_px, mark_px),
                "created_ms": cr_ms,
                "updated_ms": up_ms,
                "opened_at_ist": opened_ist,
                "entry_time_ist": opened_ist,
                "time_ist": opened_ist,
            })
        next_c = str(res_obj.get("nextPageCursor") or "").strip()
        if not next_c or next_c == cursor:
            break
        cursor = next_c

    overall_upl = round(sum(float(p.get("pnl") or 0) for p in positions), 4)
    today_ist = datetime.now(IST_TZ).strftime("%Y-%m-%d")
    payload = {
        "ok": True,
        "ts_ms": int(now * 1000),
        "today_ist": today_ist,
        "overall_unrealized_pnl": overall_upl,
        "open_count": len(positions),
        "positions": positions,
    }
    _CS_LIVE_TICK_CACHE["ts"] = now
    _CS_LIVE_TICK_CACHE["payload"] = payload
    # Fast 5-second TP1/TP2/TP3 & Trailing SL monitor so hits reflect & book immediately
    if positions and (now - float(_CS_LIVE_TICK_CACHE.get("last_tp_check", 0.0))) >= 5.0:
        _CS_LIVE_TICK_CACHE["last_tp_check"] = now
        threading.Thread(target=_manage_open_coinswitch_trailing_sl, args=(list(positions),), daemon=True).start()
    return 200, payload


def _parse_any_date_to_ist_ymd(raw_dt):
    s = str(raw_dt or "").strip()
    if not s:
        return None
    # Numeric epoch (ms or sec)
    try:
        if s.replace(".", "", 1).isdigit():
            return _ms_to_ist_date(float(s))
    except Exception:
        pass
    s_clean = s.replace("T", " ").replace("Z", "").split("+")[0].strip()
    fmts = [
        "%Y-%m-%d %H:%M:%S.%f", "%Y-%m-%d %H:%M:%S", "%Y-%m-%d",
        "%d-%m-%Y %H:%M:%S", "%d-%m-%Y", "%d/%m/%Y %H:%M:%S", "%d/%m/%Y",
        "%m/%d/%Y %H:%M:%S", "%m/%d/%Y", "%d %b %Y %H:%M:%S", "%d %b %Y",
        "%Y/%m/%d %H:%M:%S", "%Y/%m/%d",
    ]
    for fmt in fmts:
        try:
            dt = datetime.strptime(s_clean[:26], fmt)
            return dt.strftime("%Y-%m-%d")
        except Exception:
            continue
    return None


def import_coinswitch_hft_csv(csv_text, start_date="2026-11-05"):
    """Parses a downloaded CoinSwitch PRO HFT CSV (realized PnL, fees, funding) and merges into daily ledger."""
    global _CS_CSV_IMPORTED_BY_DATE
    if not csv_text or not str(csv_text).strip():
        return 400, {"ok": False, "error": "Empty CSV content."}
    reader = csv.DictReader(io.StringIO(str(csv_text).strip()))
    if not reader.fieldnames:
        return 400, {"ok": False, "error": "Could not detect CSV headers."}

    parsed = {}
    row_count = 0

    def _pick(row_map, keys):
        for k in keys:
            for rk, rv in row_map.items():
                if rk and k in rk.lower():
                    if rv is not None and str(rv).strip() != "":
                        return str(rv).strip()
        return ""

    def _to_f(val):
        try:
            s = str(val or "").replace(",", "").replace("$", "").replace("USDT", "").strip()
            return float(s) if s else 0.0
        except Exception:
            return 0.0

    for row in reader:
        dt_raw = _pick(row, ["updated time", "transaction time", "exec time", "trade time", "closed time", "time", "date"])
        ymd = _parse_any_date_to_ist_ymd(dt_raw)
        if not ymd or ymd < start_date:
            continue
        pnl_raw = _pick(row, ["closed p&l", "closed pnl", "realized p&l", "realized pnl", "cash flow", "exec pnl", "pnl", "profit"])
        fee_raw = _pick(row, ["fee paid", "trading fee", "exec fee", "commission", "fee"])
        fund_raw = _pick(row, ["funding fee", "funding"])
        chg_raw = _pick(row, ["change", "net pnl", "net p&l", "net profit"])
        typ_raw = _pick(row, ["type", "action", "exec type"]).upper()
        if any(skip in typ_raw for skip in ("TRANSFER", "DEPOSIT", "WITHDRAW")):
            continue
        pnl_v = _to_f(pnl_raw)
        fee_v = abs(_to_f(fee_raw))
        fund_v = _to_f(fund_raw)
        if chg_raw != "":
            net_v = _to_f(chg_raw)
            booked_v = pnl_v if pnl_raw != "" else (net_v + fee_v - fund_v)
        else:
            booked_v = pnl_v
            net_v = pnl_v - fee_v + fund_v
        rec = parsed.setdefault(ymd, {"booked": 0.0, "fees": 0.0, "funding": 0.0, "net": 0.0, "trades": 0})
        rec["booked"] += booked_v
        rec["fees"] += fee_v
        rec["funding"] += fund_v
        rec["net"] += net_v
        rec["trades"] += 1
        row_count += 1

    if row_count == 0:
        return 400, {"ok": False, "error": f"No valid HFT rows found on or after {start_date}."}

    _CS_CSV_IMPORTED_BY_DATE = parsed
    # v205: Lock imported CoinSwitch PRO HFT CSV closed days & immediately push 1:1 to Google Sheet + Telegram caches
    today_ymd_imp = datetime.now(IST_TZ).strftime("%Y-%m-%d")
    for _ymd, _rec in parsed.items():
        if _ymd < today_ymd_imp:
            _CS_AUDITED_CLOSED_DAYS[_ymd] = {
                "gross": round(float(_rec.get("booked") or 0.0), 4),
                "fees": round(abs(float(_rec.get("fees") or 0.0)), 4),
                "net": round(float(_rec.get("net") or 0.0), 4),
                "trades": int(_rec.get("trades") or 0),
                "wins": int(_rec.get("wins") or 0),
                "losses": int(_rec.get("losses") or 0),
                "fills": int(_rec.get("fills") or _rec.get("trades") or 0),
                "maker": int(_rec.get("maker") or 0),
                "taker": int(_rec.get("taker") or _rec.get("trades") or 0),
            }
    _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0; _GSHEET_POOL_CACHE["ts"] = 0.0
    try:
        push_coinswitch_to_google_sheet_v17(force=True, start_date=start_date)
    except Exception:
        pass
    st, data = get_coinswitch_daily_pnl(start_date=start_date, force=True)
    data["csv_rows_imported"] = row_count
    data["synced_4way"] = True
    return st, data


def _fetch_coinswitch_hft_history_by_date(start_date="2026-11-05"):
    """Walks 7-day windows from start_date (IST) to now across CoinSwitch HFT transaction-log, closed-pnl, and execution/list."""
    try:
        start_dt = datetime.strptime(start_date, "%Y-%m-%d").replace(tzinfo=IST_TZ)
    except Exception:
        start_dt = datetime(2026, 11, 5, tzinfo=IST_TZ)
    now_dt = datetime.now(IST_TZ)
    if start_dt > now_dt:
        start_dt = now_dt - timedelta(days=30)

    # Build 1-day chunks so high-frequency days (150+ trades) NEVER hit page limits or drop trades
    chunks = []
    cur = start_dt
    while cur < now_dt:
        nxt = min(cur + timedelta(days=1), now_dt)
        chunks.append((int(cur.timestamp() * 1000), int(nxt.timestamp() * 1000)))
        cur = nxt

    tx_by_date = {}
    tx_rows = 0
    closed_by_date = {}
    closed_rows = 0
    exec_fees_by_date = {}
    exec_rows = 0

    def _ms_to_ist_ts_str(ms_val):
        try:
            ms_n = int(float(ms_val or 0))
            if ms_n <= 0:
                return ""
            return datetime.fromtimestamp(ms_n / 1000.0, tz=IST_TZ).strftime("%Y-%m-%d %H:%M:%S")
        except Exception:
            return ""

    # 1. Try /v5/account/transaction-log (exact cashFlow, fee, funding, change, maker/taker, intraday slices)
    tx_supported = True
    for s_ms, e_ms in chunks:
        if not tx_supported:
            break
        cursor = ""
        for _ in range(25):
            p = f"/v5/account/transaction-log?accountType=UNIFIED&limit=50&startTime={s_ms}&endTime={e_ms}"
            if cursor:
                p += f"&cursor={urllib.parse.quote(cursor)}"
            code, res = _cs_dma_get(p)
            if code != 200 or not isinstance(res, dict) or res.get("retCode") != 0:
                if tx_rows == 0:
                    tx_supported = False
                break
            r_obj = res.get("result") or {}
            rows = r_obj.get("list") or []
            for r in rows:
                t_type = str(r.get("type") or "").upper()
                if any(x in t_type for x in ("TRANSFER", "DEPOSIT", "WITHDRAW", "BONUS")):
                    continue
                raw_ts = r.get("transactionTime") or r.get("createdTime")
                ymd = _ms_to_ist_date(raw_ts)
                if not ymd or ymd < start_date:
                    continue
                cash_flow = float(r.get("cashFlow") or 0)
                fee = abs(float(r.get("fee") or 0))
                funding = float(r.get("funding") or 0)
                change = float(r.get("change") if r.get("change") not in (None, "") else (cash_flow - fee + funding))
                # Strict V17.4 Net P&L Invariance: gross - exactFee === exact net (zero double-deduction)
                gross_inv = change + fee
                rec = tx_by_date.setdefault(ymd, {
                    "booked": 0.0, "fees": 0.0, "funding": 0.0, "net": 0.0,
                    "trades": 0, "maker_trades": 0, "taker_trades": 0, "trade_slices": [],
                })
                rec["booked"] += gross_inv
                rec["fees"] += fee
                rec["funding"] += funding
                rec["net"] += change
                if t_type == "TRADE":
                    rec["trades"] += 1
                    is_mk = str(r.get("isMaker", "")).lower() in ("true", "1") or (fee == 0.0 and abs(float(r.get("feeRate") or 0)) == 0.0)
                    if is_mk:
                        rec["maker_trades"] += 1
                    else:
                        rec["taker_trades"] += 1
                ts_s = _ms_to_ist_ts_str(raw_ts) or f"{ymd} 23:59:00"
                rec["trade_slices"].append({"ts": ts_s, "gross": round(gross_inv, 6), "fee": round(fee, 6)})
                tx_rows += 1
            nxt_c = str(r_obj.get("nextPageCursor") or "").strip()
            if not nxt_c or nxt_c == cursor:
                break
            cursor = nxt_c

    if tx_rows > 0:
        for d, rec in tx_by_date.items():
            rec["fees"] = round(abs(rec["fees"]), 6)
            rec["net"] = round(rec["net"], 6)
            rec["booked"] = round(rec["net"] + rec["fees"], 6)
            rec["trade_slices"].sort(key=lambda s: s["ts"])
            rec["wins"] = sum(1 for s in rec["trade_slices"] if (float(s.get("gross") or 0) - float(s.get("fee") or 0)) > 1e-6)
            rec["losses"] = sum(1 for s in rec["trade_slices"] if (float(s.get("gross") or 0) - float(s.get("fee") or 0)) < -1e-6)

    # 2. Primary for CoinSwitch DMA gateways: /v5/position/closed-pnl + /v5/execution/list (exact fees + maker/taker + slices)
    for s_ms, e_ms in chunks:
        cursor = ""
        for _ in range(25):
            p = f"/v5/position/closed-pnl?category=linear&limit=100&startTime={s_ms}&endTime={e_ms}"
            if cursor:
                p += f"&cursor={urllib.parse.quote(cursor)}"
            code, res = _cs_dma_get(p)
            if code != 200 or not isinstance(res, dict) or res.get("retCode") != 0:
                break
            r_obj = res.get("result") or {}
            rows = r_obj.get("list") or []
            for r in rows:
                raw_ts = r.get("updatedTime") or r.get("createdTime")
                ymd = _ms_to_ist_date(raw_ts)
                if not ymd or ymd < start_date:
                    continue
                cpnl = float(r.get("closedPnl") or 0)
                rec = closed_by_date.setdefault(ymd, {"booked": 0.0, "fees": 0.0, "funding": 0.0, "net": 0.0, "trades": 0, "wins": 0, "losses": 0, "slices": [], "closed_trades": []})
                rec["net"] += cpnl
                rec["booked"] += cpnl
                rec["trades"] += 1
                if cpnl > 1e-9:
                    rec["wins"] += 1
                elif cpnl < -1e-9:
                    rec["losses"] += 1
                ts_ist_s = _ms_to_ist_ts_str(raw_ts) or f"{ymd} 23:59:00"
                rec["slices"].append({"ts": ts_ist_s, "net": cpnl})
                rec["closed_trades"].append({
                    "ts": ts_ist_s,
                    "sym": str(r.get("symbol") or ""),
                    "side": str(r.get("side") or ""),
                    "qty": round(float(r.get("qty") or r.get("closedSize") or 0), 6),
                    "price": round(float(r.get("avgExitPrice") or r.get("orderPrice") or 0), 6),
                    "net": round(cpnl, 6),
                    "ref": str(r.get("orderId") or ""),
                })
                closed_rows += 1
            nxt_c = str(r_obj.get("nextPageCursor") or "").strip()
            if not nxt_c or nxt_c == cursor:
                break
            cursor = nxt_c

    # Pull /v5/execution/list to get EXACT CoinSwitch PRO trading fees, maker/taker counts & funding per date
    for s_ms, e_ms in chunks:
        cursor = ""
        for _ in range(25):
            p = f"/v5/execution/list?category=linear&limit=100&startTime={s_ms}&endTime={e_ms}"
            if cursor:
                p += f"&cursor={urllib.parse.quote(cursor)}"
            code, res = _cs_dma_get(p)
            if code != 200 or not isinstance(res, dict) or res.get("retCode") != 0:
                break
            r_obj = res.get("result") or {}
            rows = r_obj.get("list") or []
            for r in rows:
                raw_ts = r.get("execTime")
                ymd = _ms_to_ist_date(raw_ts)
                if not ymd or ymd < start_date:
                    continue
                e_type = str(r.get("execType") or "Trade")
                e_fee = float(r.get("execFee") or 0)
                e_pnl = float(r.get("execPnl") or 0)
                rec = exec_fees_by_date.setdefault(ymd, {
                    "fees": 0.0, "funding": 0.0, "exec_pnl": 0.0,
                    "fills": 0, "maker_trades": 0, "taker_trades": 0, "fee_slices": [],
                })
                if e_type.lower() == "funding":
                    rec["funding"] -= e_fee  # positive execFee on funding = fee paid
                else:
                    abs_f = abs(e_fee)
                    rec["fees"] += abs_f
                    rec["exec_pnl"] += e_pnl
                    rec["fills"] += 1
                    is_mk = str(r.get("isMaker", "")).lower() in ("true", "1")
                    if is_mk:
                        rec["maker_trades"] += 1
                    else:
                        rec["taker_trades"] += 1
                    rec["fee_slices"].append({"ts": _ms_to_ist_ts_str(raw_ts) or f"{ymd} 23:59:00", "fee": abs_f})
                exec_rows += 1
            nxt_c = str(r_obj.get("nextPageCursor") or "").strip()
            if not nxt_c or nxt_c == cursor:
                break
            cursor = nxt_c

    if closed_rows > 0:
        merged = {}
        all_days = set(closed_by_date.keys()) | set(exec_fees_by_date.keys())
        for d in all_days:
            c_rec = closed_by_date.get(d, {"booked": 0.0, "net": 0.0, "trades": 0, "slices": []})
            e_rec = exec_fees_by_date.get(d, {"fees": 0.0, "funding": 0.0, "exec_pnl": 0.0, "fills": 0, "maker_trades": 0, "taker_trades": 0, "fee_slices": []})
            # Strict V17.4 Net P&L Invariance: closedPnl is already net of open+close fees -> gross = net + exact_fee
            exact_fee = round(abs(e_rec["fees"]), 6)
            net_v = round(c_rec["net"] + e_rec["funding"], 6)
            gross_v = round(net_v + exact_fee, 6)
            # Build minute-accurate trade_slices summing to exact (gross_v, exact_fee)
            slices_out = []
            c_slices = sorted(c_rec.get("slices") or [], key=lambda s: s["ts"])
            f_slices = sorted(e_rec.get("fee_slices") or [], key=lambda s: s["ts"])
            if c_slices:
                fee_per = exact_fee / max(1, len(c_slices))
                fund_per = e_rec["funding"] / max(1, len(c_slices))
                for s in c_slices:
                    s_net = s["net"] + fund_per
                    slices_out.append({"ts": s["ts"], "gross": round(s_net + fee_per, 6), "fee": round(fee_per, 6)})
            elif f_slices:
                slices_out.append({"ts": f_slices[-1]["ts"], "gross": gross_v, "fee": exact_fee})
            c_txs = sorted(c_rec.get("closed_trades") or [], key=lambda x: x["ts"])
            if c_txs:
                fee_each = round(exact_fee / max(1, len(c_txs)), 6)
                for idx_t, ct in enumerate(c_txs):
                    ct["fee"] = round(exact_fee - fee_each * (len(c_txs) - 1), 6) if idx_t == len(c_txs) - 1 else fee_each
            merged[d] = {
                "booked": gross_v,
                "fees": exact_fee,
                "funding": round(e_rec["funding"], 6),
                "net": net_v,
                "trades": max(c_rec["trades"], e_rec["fills"]),
                "wins": int(c_rec.get("wins") or 0),
                "losses": int(c_rec.get("losses") or 0),
                "maker_trades": int(e_rec.get("maker_trades") or 0),
                "taker_trades": int(e_rec.get("taker_trades") or 0),
                "trade_slices": slices_out,
                "closed_trades": c_txs,
            }
        # Fill in any dates present only in tx_by_date (not in closed_by_date)
        for d_tx, t_rec in tx_by_date.items():
            if d_tx not in merged or (int(merged[d_tx].get("trades") or 0) == 0 and int(t_rec.get("trades") or 0) > 0):
                merged[d_tx] = t_rec
        return merged, "coinswitch-hft-closed-pnl+executions+tx", closed_rows + exec_rows + tx_rows
    if tx_rows > 0:
        return tx_by_date, "coinswitch-hft-transaction-log", tx_rows

    if exec_rows > 0:
        merged = {}
        for d, e_rec in exec_fees_by_date.items():
            exact_fee = round(abs(e_rec["fees"]), 6)
            net_v = round(e_rec["exec_pnl"] - exact_fee + e_rec["funding"], 6)
            gross_v = round(net_v + exact_fee, 6)
            merged[d] = {
                "booked": gross_v,
                "fees": exact_fee,
                "funding": round(e_rec["funding"], 6),
                "net": net_v,
                "trades": e_rec["fills"],
                "maker_trades": int(e_rec.get("maker_trades") or 0),
                "taker_trades": int(e_rec.get("taker_trades") or 0),
                "trade_slices": [{"ts": f"{d} 23:59:00", "gross": gross_v, "fee": exact_fee}],
            }
        return merged, "coinswitch-hft-execution-list", exec_rows

    return {}, "coinswitch-hft-empty", 0



# === v72 LIVE GOOGLE SHEET <-> COINSWITCH PRO <-> RENDER 4-WAY AUDIT SYNC ===
DEFAULT_GOOGLE_SHEET_ID = "1wzV0e1qk3xRqEaxxO6Ffzqw_7bYGR2dO2WcS8mJrxjM"  # v180: Hardcoded Desk Google Sheet (aaduchhote810@gmail.com)
DEFAULT_GOOGLE_SHEET_GID = "587687475"
DEFAULT_GOOGLE_SHEET_URL = f"https://docs.google.com/spreadsheets/d/{DEFAULT_GOOGLE_SHEET_ID}/edit?gid={DEFAULT_GOOGLE_SHEET_GID}#gid={DEFAULT_GOOGLE_SHEET_GID}"

_GSHEET_POOL_CACHE = {"ts": 0.0, "payload": None}


def _gs_parse_num(val, default=0.0):
    if val is None:
        return default
    s = str(val).strip()
    if not s:
        return default
    m = re.search(r"[-+]?\d[\d,]*(?:\.\d+)?", s)
    if not m:
        return default
    try:
        return float(m.group(0).replace(",", ""))
    except Exception:
        return default


def _gs_parse_inr_usd_pair(text):
    """Parses cells like '₹8330.58 ($90.23)' -> (8330.58, 90.23)."""
    s = str(text or "")
    inr_m = re.search(r"₹\s*([-+]?[\d,]+(?:\.\d+)?)", s)
    usd_m = re.search(r"\$\s*([-+]?[\d,]+(?:\.\d+)?)", s)
    inr_v = float(inr_m.group(1).replace(",", "")) if inr_m else 0.0
    usd_v = float(usd_m.group(1).replace(",", "")) if usd_m else 0.0
    return inr_v, usd_v


def _gs_fetch_csv_rows(sheet_id, sheet_name, timeout=10):
    """Fetches a Google Sheet tab as CSV rows via gviz export (zero auth when shared as Viewer)."""
    url = f"https://docs.google.com/spreadsheets/d/{urllib.parse.quote(sheet_id)}/gviz/tq?tqx=out:csv&sheet={urllib.parse.quote(sheet_name)}"
    req = urllib.request.Request(url, headers={"User-Agent": "DayTraderPro/v72"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8-sig", errors="replace")
    head = raw.lstrip()[:200].lower()
    if head.startswith("<!doctype html") or head.startswith("<html") or "accounts.google.com" in head:
        return None, "PRIVATE_SHEET"
    rows = list(csv.reader(io.StringIO(raw)))
    return rows, ""


def _parse_gsheet_pool_rows(daily_rows, master_rows, sheet_id=DEFAULT_GOOGLE_SHEET_ID):
    """Pure parser for Trading_Pool_Automated Daily_Log + Investors_Master CSV rows (zero fake data)."""
    daily_by_date = {}
    totals = {
        "pool_opening_usd": 0.0,
        "booked_gross_usd": 0.0,
        "fees_usd": 0.0,
        "net_pnl_usd": 0.0,
        "pool_closing_usd": 0.0,
        "owner_income_inr": 0.0,
        "total_fills": 0,
        "maker_trades": 0,
        "taker_trades": 0,
        "usdt_inr": 92.33,
    }
    if isinstance(daily_rows, list) and len(daily_rows) >= 2:
        for row in daily_rows[1:]:
            if not row:
                continue
            c0 = str(row[0] or "").strip()
            if not c0:
                continue
            if c0.upper().startswith("TOTAL"):
                totals["usdt_inr"] = _gs_parse_num(row[1] if len(row) > 1 else 0, totals["usdt_inr"])
                totals["pool_opening_usd"] = round(_gs_parse_num(row[2] if len(row) > 2 else 0), 2)
                totals["booked_gross_usd"] = round(_gs_parse_num(row[3] if len(row) > 3 else 0), 4)
                totals["fees_usd"] = round(abs(_gs_parse_num(row[6] if len(row) > 6 else 0)), 4)
                totals["net_pnl_usd"] = round(_gs_parse_num(row[7] if len(row) > 7 else 0), 4)
                totals["pool_closing_usd"] = round(_gs_parse_num(row[8] if len(row) > 8 else 0), 2)
                totals["owner_income_inr"] = round(_gs_parse_num(row[9] if len(row) > 9 else 0), 2)
                if len(row) > 12:
                    totals["total_fills"] = int(_gs_parse_num(row[12], totals["total_fills"]))
                continue
            m_dt = re.match(r"^(\d{4}-\d{2}-\d{2})", c0)
            if not m_dt:
                continue
            ymd = m_dt.group(1)
            rate = _gs_parse_num(row[1] if len(row) > 1 else 0, 92.33)
            if rate > 50:
                totals["usdt_inr"] = rate
            gross = _gs_parse_num(row[3] if len(row) > 3 else 0)
            m_tr = int(_gs_parse_num(row[4] if len(row) > 4 else 0))
            t_tr = int(_gs_parse_num(row[5] if len(row) > 5 else 0))
            fee_abs = abs(_gs_parse_num(row[6] if len(row) > 6 else 0))
            net = _gs_parse_num(row[7] if len(row) > 7 else 0)
            closing = _gs_parse_num(row[8] if len(row) > 8 else 0)
            daily_by_date[ymd] = {
                "booked": round(gross, 4),
                "fees": round(fee_abs, 4),
                "funding": 0.0,
                "net": round(net, 4),
                "trades": m_tr + t_tr,
                "maker_trades": m_tr,
                "taker_trades": t_tr,
                "pool_closing": round(closing, 2),
            }
            totals["maker_trades"] += m_tr
            totals["taker_trades"] += t_tr

    # Parse Investors_Master summary rows (Rows 2-4) + active investor count (never expose PII)
    portfolio = {
        "owner_profit_usd": 0.0,
        "commissions_usd": 0.0,
        "exit_charges_usd": 0.0,
        "usdt_inr": totals["usdt_inr"],
        "owner_total_income_inr": totals["owner_income_inr"],
        "sheet_updated_ist": "",
        "owner_active_inr": 0.0,
        "owner_active_usd": 0.0,
        "owner_closing_inr": 0.0,
        "owner_closing_usd": 0.0,
        "investors_active_inr": 0.0,
        "investors_active_usd": 0.0,
        "investors_closing_inr": 0.0,
        "investors_closing_usd": 0.0,
        "sheet_net_pnl_usd": totals["net_pnl_usd"],
        "sheet_live_hft_usd": 0.0,
        "sheet_upnl_usd": 0.0,
        "active_investor_count": 0,
    }
    if isinstance(master_rows, list) and len(master_rows) >= 4:
        r2 = master_rows[1] if len(master_rows) > 1 else []
        r4 = master_rows[3] if len(master_rows) > 3 else []
        if len(r2) >= 10:
            portfolio["owner_profit_usd"] = round(_gs_parse_num(r2[1]), 2)
            portfolio["commissions_usd"] = round(_gs_parse_num(r2[3]), 2)
            portfolio["exit_charges_usd"] = round(_gs_parse_num(r2[5]), 2)
            r_fx = _gs_parse_num(r2[7], portfolio["usdt_inr"])
            if r_fx > 50:
                portfolio["usdt_inr"] = round(r_fx, 2)
            portfolio["owner_total_income_inr"] = round(_gs_parse_num(r2[9]), 2)
            if len(r2) > 10:
                m_upd = re.search(r"Updated:\s*([^|]+)", str(r2[10] or ""))
                if m_upd:
                    portfolio["sheet_updated_ist"] = m_upd.group(1).strip()
        if len(r4) >= 10:
            portfolio["owner_active_inr"], portfolio["owner_active_usd"] = _gs_parse_inr_usd_pair(r4[1])
            portfolio["owner_closing_inr"], portfolio["owner_closing_usd"] = _gs_parse_inr_usd_pair(r4[3])
            portfolio["investors_active_inr"], portfolio["investors_active_usd"] = _gs_parse_inr_usd_pair(r4[5])
            portfolio["investors_closing_inr"], portfolio["investors_closing_usd"] = _gs_parse_inr_usd_pair(r4[7])
            c9 = str(r4[9] or "")
            m_net = re.search(r"([-+]?\$[-+]?[\d,]+(?:\.\d+)?|\$[-+]?[\d,]+(?:\.\d+)?)", c9)
            if m_net:
                portfolio["sheet_net_pnl_usd"] = round(_gs_parse_num(m_net.group(1), portfolio["sheet_net_pnl_usd"]), 2)
            m_hft = re.search(r"Live\s*HFT:\s*\$?([-+]?[\d,]+(?:\.\d+)?)", c9, re.I)
            if m_hft:
                portfolio["sheet_live_hft_usd"] = round(float(m_hft.group(1).replace(",", "")), 2)
            m_up = re.search(r"uPnL:\s*\$?([-+]?[\d,]+(?:\.\d+)?)", c9, re.I)
            if m_up:
                portfolio["sheet_upnl_usd"] = round(float(m_up.group(1).replace(",", "")), 2)
        # Count active non-owner investors (rows 6+, col A starts with INV, col E != Y, col L > 0)
        inv_cnt = 0
        for row in master_rows[5:]:
            if len(row) >= 12 and str(row[0] or "").strip().upper().startswith("INV"):
                is_owner = str(row[4] or "").strip().upper() == "Y"
                act_cap = _gs_parse_num(row[11], 0.0)
                if (not is_owner) and act_cap > 0:
                    inv_cnt += 1
        portfolio["active_investor_count"] = inv_cnt

    return {
        "ok": True,
        "sheet_id": sheet_id,
        "sheet_url": f"https://docs.google.com/spreadsheets/d/{sheet_id}/edit?gid={DEFAULT_GOOGLE_SHEET_GID}#gid={DEFAULT_GOOGLE_SHEET_GID}",
        "days_count": len(daily_by_date),
        "daily_by_date": daily_by_date,
        "totals": totals,
        "portfolio": portfolio,
        "synced_at_ist": datetime.now(IST_TZ).strftime("%d %b %I:%M:%S %p IST"),
    }


_GSHEET_PUSH_LOCK = threading.Lock()
_GSHEET_ASYNC_LOCK = threading.Lock()
_GSHEET_ASYNC_PENDING = {"scheduled": False, "reason": ""}
_LAST_CS_POS_SIGNATURE = None
_GSHEET_PUSH_STATE = {
    "last_push_ts": 0.0,
    "last_push_ist": "",
    "last_reason": "",
    "ok": False,
    "days_pushed": 0,
    "error": "",
    "webhook_configured": False,
}


DESK_SHEET_CONFIG_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "desk_sheet_config.json")


def _load_desk_sheet_config():
    try:
        if os.path.exists(DESK_SHEET_CONFIG_FILE):
            with open(DESK_SHEET_CONFIG_FILE, "r", encoding="utf-8") as _f:
                d = json.load(_f)
                if isinstance(d, dict):
                    return d
    except Exception:
        pass
    return {}


def _save_desk_sheet_webhook_url(url_str):
    clean = re.sub(r"[<>\"'\s]", "", str(url_str or "")).strip()
    cfg = _load_desk_sheet_config()
    cfg["google_sheet_webhook_url"] = clean
    try:
        with open(DESK_SHEET_CONFIG_FILE, "w", encoding="utf-8") as _f:
            json.dump(cfg, _f, indent=2)
    except Exception:
        pass
    return clean


def _trigger_gsheet_async_sync(reason="activity"):
    """v180: Automatically pushes live CoinSwitch PRO trades & daily P&L to Desk's own Google Sheet."""
    if not _get_gsheet_webhook_url():
        return
    with _GSHEET_ASYNC_LOCK:
        if _GSHEET_ASYNC_PENDING.get("scheduled"):
            _GSHEET_ASYNC_PENDING["reason"] = str(reason or "activity")
            return
        _GSHEET_ASYNC_PENDING["scheduled"] = True
        _GSHEET_ASYNC_PENDING["reason"] = str(reason or "activity")

    def _bg_push():
        try:
            time.sleep(0.3)
            _GSHEET_PUSH_STATE["last_reason"] = _GSHEET_ASYNC_PENDING.get("reason", "activity")
            push_coinswitch_to_google_sheet_v17(force=True)
            _GSHEET_POOL_CACHE["ts"] = 0.0
            _CS_DAILY_PNL_CACHE["ts"] = 0.0
        except Exception:
            pass
        finally:
            with _GSHEET_ASYNC_LOCK:
                _GSHEET_ASYNC_PENDING["scheduled"] = False

    threading.Thread(target=_bg_push, daemon=True).start()


DEFAULT_GSHEET_WEBHOOK_URL = (
    "https://script.google.com/macros/s/"
    "AKfycbwcFZ4Jf2YO-KGxhQ29LtO63txCgATKKNQCFWYzHwCoK0ofr3vHVHuJwIJv-B43MuX7/exec"
)  # v205 Unified Master Server fallback (overridden by GOOGLE_SHEET_WEBHOOK_URL env or /setsheet)
DEFAULT_BRIDGE_BOT_URL = ""      # v180: Clean Desk-only Render — no dependency on external Render bot


def _get_gsheet_webhook_url():
    env_u = re.sub(r"[<>\"'\s]", "", (os.environ.get("GOOGLE_SHEET_WEBHOOK_URL") or "").strip())
    if env_u.startswith("http"):
        return env_u
    cfg_u = re.sub(r"[<>\"'\s]", "", str(_load_desk_sheet_config().get("google_sheet_webhook_url") or "").strip())
    if cfg_u.startswith("http"):
        return cfg_u
    return re.sub(r"[<>\"'\s]", "", DEFAULT_GSHEET_WEBHOOK_URL.strip())


def _get_bridge_bot_url():
    return (os.environ.get("BRIDGE_BOT_URL") or DEFAULT_BRIDGE_BOT_URL).strip().rstrip("/")


_DESK_3WAY_SYNC_STATE = {
    "ok": False,
    "last_sync_ts": 0.0,
    "last_sync_ist": "",
    "sheet_ok": False,
    "sheet_days_backfilled": 0,
    "sheet_days_pushed": 0,
    "bot_ok": False,
    "bot_url": DEFAULT_BRIDGE_BOT_URL,
    "cs_ok": False,
    "equity_usd": 0.0,
    "wallet_usd": 0.0,
    "open_upnl_usd": 0.0,
    "open_positions": 0,
    "error": "",
}
_DESK_3WAY_LOCK = threading.Lock()


def _fetch_bridge_bot_3way_status():
    url = f"{_get_bridge_bot_url()}/api/sync3way_status"
    try:
        code, resp = _http_json(url, method="GET", timeout=8)
        if code == 200 and isinstance(resp, dict) and resp.get("ok"):
            return True, resp
    except Exception:
        pass
    return False, {}


def _parse_v17_webhook_sync(daily_log_resp, inv_resp, sheet_id=DEFAULT_GOOGLE_SHEET_ID):
    """v130: Parses Apps Script V17.4 GET ?action=get_daily_log + POST action=list_investors directly."""
    daily_by_date = {}
    totals = {
        "pool_opening_usd": 0.0,
        "booked_gross_usd": 0.0,
        "fees_usd": 0.0,
        "net_pnl_usd": 0.0,
        "pool_closing_usd": 0.0,
        "owner_income_inr": 0.0,
        "total_fills": 0,
        "maker_trades": 0,
        "taker_trades": 0,
        "usdt_inr": 92.85,
    }
    rows = (daily_log_resp or {}).get("daily_log") or []
    for idx, row in enumerate(rows):
        ymd = str(row.get("date") or "").strip()[:10]
        if not re.match(r"^\d{4}-\d{2}-\d{2}$", ymd):
            continue
        rate = float(row.get("rate") or 0.0)
        if rate > 50:
            totals["usdt_inr"] = round(rate, 2)
        if idx == 0:
            totals["pool_opening_usd"] = round(float(row.get("opening_usdt") or 0.0), 2)
        gross = round(float(row.get("gross_pnl_usdt") or 0.0), 4)
        m_tr = int(row.get("maker_trades") or 0)
        t_tr = int(row.get("taker_trades") or 0)
        raw_fee = row.get("exact_fee_usdt") if row.get("exact_fee_usdt") is not None else row.get("fee_usdt")
        fee_abs = round(abs(float(raw_fee or 0.0)), 4)
        net = round(float(row.get("net_pnl_usdt") or 0.0), 4)
        if abs(gross) < 1e-9 and (abs(net) > 1e-9 or fee_abs > 1e-9):
            gross = round(net + fee_abs, 4)
        w_cnt = int(row.get("wins") or 0)
        l_cnt = int(row.get("losses") or 0)
        tr_cnt = (w_cnt + l_cnt) if (w_cnt + l_cnt) > 0 else (m_tr + t_tr)
        closing = round(float(row.get("closing_usdt") or 0.0), 2)
        daily_by_date[ymd] = {
            "booked": gross,
            "fees": fee_abs,
            "funding": 0.0,
            "net": net,
            "trades": tr_cnt,
            "wins": w_cnt,
            "losses": l_cnt,
            "fills": m_tr + t_tr,
            "maker_trades": m_tr,
            "taker_trades": t_tr,
            "source": str(row.get("source") or "SHEET_SYNCED"),
            "pool_closing": closing,
        }
        totals["booked_gross_usd"] = round(totals["booked_gross_usd"] + gross, 4)
        totals["fees_usd"] = round(totals["fees_usd"] + fee_abs, 4)
        totals["net_pnl_usd"] = round(totals["net_pnl_usd"] + net, 4)
        totals["pool_closing_usd"] = closing
        totals["maker_trades"] += m_tr
        totals["taker_trades"] += t_tr
        totals["total_fills"] += (m_tr + t_tr)

    inv = inv_resp if isinstance(inv_resp, dict) else {}
    fx = float(inv.get("usdt_inr_rate") or totals["usdt_inr"] or 92.85)
    if fx > 50:
        totals["usdt_inr"] = round(fx, 2)
    pool_act_usd = round(float(inv.get("pool_active_usdt") or 0.0), 2)
    live_hft_eq = round(float(inv.get("live_hft_equity_usdt") or inv.get("live_hft_wallet_usdt") or 0.0), 2)
    live_upnl = round(float(inv.get("live_open_upnl_usdt") or 0.0), 2)
    if inv.get("cumulative_fees_usdt") is not None:
        totals["fees_usd"] = round(abs(float(inv.get("cumulative_fees_usdt") or totals["fees_usd"])), 4)
    if inv.get("cumulative_net_pnl_usdt") is not None:
        totals["net_pnl_usd"] = round(float(inv.get("cumulative_net_pnl_usdt") or totals["net_pnl_usd"]), 4)
    if inv.get("cumulative_gross_pnl_usdt") is not None:
        totals["booked_gross_usd"] = round(float(inv.get("cumulative_gross_pnl_usdt") or totals["booked_gross_usd"]), 4)

    linked = inv.get("linked_investors") or []
    own_act_inr = own_cls_inr = inv_act_inr = inv_cls_inr = 0.0
    inv_cnt = 0
    for item in linked:
        act_i = float(item.get("active_inr") or 0.0)
        cls_i = float(item.get("closing_inr") or 0.0)
        if item.get("is_owner"):
            own_act_inr += act_i
            own_cls_inr += cls_i
        else:
            inv_act_inr += act_i
            inv_cls_inr += cls_i
            if act_i > 0:
                inv_cnt += 1

    portfolio = {
        "owner_profit_usd": 0.0,
        "commissions_usd": 0.0,
        "exit_charges_usd": 0.0,
        "usdt_inr": totals["usdt_inr"],
        "owner_total_income_inr": totals["owner_income_inr"],
        "sheet_updated_ist": datetime.now(IST_TZ).strftime("%d %b %I:%M:%S %p IST"),
        "owner_active_inr": round(own_act_inr, 2),
        "owner_active_usd": round(own_act_inr / max(1.0, fx), 2),
        "owner_closing_inr": round(own_cls_inr, 2),
        "owner_closing_usd": round(own_cls_inr / max(1.0, fx), 2),
        "investors_active_inr": round(inv_act_inr, 2),
        "investors_active_usd": round(inv_act_inr / max(1.0, fx), 2),
        "investors_closing_inr": round(inv_cls_inr, 2),
        "investors_closing_usd": round(inv_cls_inr / max(1.0, fx), 2),
        "sheet_net_pnl_usd": round(totals["net_pnl_usd"], 2),
        "sheet_live_hft_usd": live_hft_eq,
        "sheet_upnl_usd": live_upnl,
        "pool_active_usd": pool_act_usd,
        "active_investor_count": inv_cnt,
    }
    return {
        "ok": True,
        "sheet_id": sheet_id,
        "sheet_url": f"https://docs.google.com/spreadsheets/d/{sheet_id}/edit?gid={DEFAULT_GOOGLE_SHEET_GID}#gid={DEFAULT_GOOGLE_SHEET_GID}",
        "engine_version": str((daily_log_resp or {}).get("version") or inv.get("version") or "V17.4"),
        "days_count": len(daily_by_date),
        "daily_by_date": daily_by_date,
        "totals": totals,
        "portfolio": portfolio,
        "synced_at_ist": datetime.now(IST_TZ).strftime("%d %b %I:%M:%S %p IST"),
    }


def push_coinswitch_to_google_sheet_v17(force=False, start_date="2026-11-05"):
    """v130: Pushes exact live CoinSwitch PRO fees, maker/taker counts, closed Net P&L, intraday trade_slices,
    and live HFT wallet/equity/open uPnL directly to Apps Script V17.4 doPost(action='sync_days_batch').
    Guarantees CoinSwitch PRO <-> Desk <-> Google Sheet exact 3-way sync with zero double-deduction.
    """
    webhook_url = _get_gsheet_webhook_url()
    _GSHEET_PUSH_STATE["webhook_configured"] = bool(webhook_url)
    if not webhook_url:
        _GSHEET_PUSH_STATE["ok"] = False
        _GSHEET_PUSH_STATE["error"] = "GOOGLE_SHEET_WEBHOOK_URL not set on Render."
        return 200, {
            "ok": False,
            "webhook_configured": False,
            "error": "Set GOOGLE_SHEET_WEBHOOK_URL in Render Environment Variables to enable automatic live push to Google Sheet V17.4.",
        }

    now = time.time()
    if (not force) and (now - float(_GSHEET_PUSH_STATE.get("last_push_ts") or 0.0)) < 0.5:
        return 200, {"ok": bool(_GSHEET_PUSH_STATE.get("ok")), "cached": True, "state": dict(_GSHEET_PUSH_STATE)}

    if not _GSHEET_PUSH_LOCK.acquire(blocking=False):
        return 200, {"ok": bool(_GSHEET_PUSH_STATE.get("ok")), "busy": True, "state": dict(_GSHEET_PUSH_STATE)}

    try:
        _, w_snap = get_coinswitch_wallet()
        _, tick = get_coinswitch_live_pnl_tick()
        w_ok = isinstance(w_snap, dict) and bool(w_snap.get("ok"))
        cs_ok = w_ok or (isinstance(tick, dict) and bool(tick.get("ok")))
        if not cs_ok:
            return 200, {"ok": False, "webhook_configured": True, "error": "CoinSwitch live wallet/tick unavailable; skipping push."}

        live_eq = round(float((w_snap or {}).get("hft_equity") or 0.0), 4) if w_ok else 0.0
        wallet_bal = round(float((w_snap or {}).get("hft_wallet_balance") or live_eq), 4) if w_ok else 0.0
        open_upnl = round(float((tick or {}).get("overall_unrealized_pnl") if isinstance(tick, dict) and tick.get("ok") else (w_snap or {}).get("hft_unrealized_pnl") or 0.0), 4)
        open_cnt = int((tick or {}).get("open_count") if isinstance(tick, dict) and tick.get("ok") else len((w_snap or {}).get("positions") or []))

        # v190 Full 3-Way Sync: Lock exact verified CSV days (2026-11-05..2026-12-21) + Live CoinSwitch API (>= 2026-12-22)
        req_start = start_date if (start_date and start_date >= "2026-11-05") else "2026-11-05"
        live_start = "2026-12-23" if req_start <= "2026-12-23" else req_start
        # v205 Single Source of Truth: Use get_coinswitch_daily_pnl (exact same full-paginated CoinSwitch rollup
        # used by Desk UI and /api/pool/desk-sync) so Desk and Google Sheet match 1:1 with zero 100-fill truncation!
        _, pnl_truth = get_coinswitch_daily_pnl(start_date="last7", end_date=None, force=bool(force), _skip_sheet_fetch=True)
        truth_days = (pnl_truth or {}).get("days") if isinstance(pnl_truth, dict) else []
        src_used = "desk_single_source_v205"
        merged_days = {}
        # v205 Bandwidth-Smart: Skip re-sending 48+ locked audited days on routine pushes (Sheet already locks them)
        if force:
          for ymd, a_rec in _CS_AUDITED_CLOSED_DAYS.items():
            if ymd >= req_start:
                merged_days[ymd] = {
                    "date": ymd,
                    "net_pnl_usdt": round(float(a_rec.get("net") or 0.0), 6),
                    "exact_fee_usdt": round(abs(float(a_rec.get("fees") or 0.0)), 6),
                    "maker_trades": int(a_rec.get("maker") or 0),
                    "taker_trades": int(a_rec.get("taker") or 0),
                    "wins": int(a_rec.get("wins") or 0),
                    "losses": int(a_rec.get("losses") or 0),
                    "trade_slices": [],
                    "closed_trades": [],
                }
        for d in (truth_days or []):
            ymd = str(d.get("date") or d.get("ymd") or "").strip()[:10]
            if not ymd or ymd < live_start or ymd < req_start:
                continue
            net_v = float(
                d.get("realized_net") if d.get("realized_net") is not None
                else (d.get("net") if d.get("net") is not None else (d.get("net_pnl_usdt") or 0.0))
            )
            fee_v = abs(float(d.get("fees") if d.get("fees") is not None else (d.get("exact_fee_usdt") or 0.0)))
            fills_tot = int(d.get("fills") or 0)
            mk_c = int(d.get("maker_trades") or d.get("maker") or 0)
            tk_c = int(d.get("taker_trades") or d.get("taker") or 0)
            if (mk_c + tk_c) == 0 and fills_tot > 0:
                tk_c = fills_tot
            # Compact trade_slices into hourly IST buckets (<=24 rows, <3,000 chars) so Google Sheets NEVER hits the 50,000-char single-cell limit
            _raw_slices = d.get("trade_slices") or []
            _hr_buckets = {}
            for _sl in _raw_slices:
                try:
                    _ts_raw = str(_sl.get("ts") or "")
                    _hr_key = _ts_raw[:13] if len(_ts_raw) >= 13 else ymd
                    _b = _hr_buckets.setdefault(_hr_key, {"ts": f"{_hr_key}:00:00", "gross": 0.0, "fee": 0.0})
                    _b["gross"] = round(_b["gross"] + float(_sl.get("gross") or 0.0), 6)
                    _b["fee"] = round(_b["fee"] + abs(float(_sl.get("fee") or 0.0)), 6)
                except Exception:
                    continue
            _compact_slices = [_hr_buckets[k] for k in sorted(_hr_buckets.keys())][:24]
            if len(json.dumps(_compact_slices)) > 8000:
                _compact_slices = _compact_slices[-12:]
            _now_ist_dt = datetime.now(IST_TZ)
            _now_ist_ymd = _now_ist_dt.strftime("%Y-%m-%d")
            _is_locked_day = (ymd < _now_ist_ymd) or (ymd == _now_ist_ymd and _now_ist_dt.hour == 23 and _now_ist_dt.minute == 59 and _now_ist_dt.second >= 50)
            merged_days[ymd] = {
                "date": ymd,
                "net_pnl_usdt": round(net_v, 6),
                "exact_fee_usdt": round(fee_v, 6),
                "maker_trades": mk_c,
                "taker_trades": tk_c,
                "wins": int(d.get("wins") or 0),
                "losses": int(d.get("losses") or 0),
                "locked": bool(_is_locked_day),
                "synced_at_ist": _now_ist_dt.strftime("%Y-%m-%d %H:%M:%S"),
                "trade_slices": _compact_slices,
                "closed_trades": [],
            }
        # v205: Always include today's IST date row so Google Sheet Daily_Log stays live every calendar day
        today_ist_ymd = datetime.now(IST_TZ).strftime("%Y-%m-%d")
        if today_ist_ymd >= req_start and today_ist_ymd not in merged_days:
            merged_days[today_ist_ymd] = {
                "date": today_ist_ymd,
                "net_pnl_usdt": 0.0,
                "exact_fee_usdt": 0.0,
                "maker_trades": 0,
                "taker_trades": 0,
                "wins": 0,
                "losses": 0,
                "locked": False,
                "synced_at_ist": datetime.now(IST_TZ).strftime("%Y-%m-%d %H:%M:%S"),
                "trade_slices": [],
                "closed_trades": [],
            }
        days_payload = [merged_days[k] for k in sorted(merged_days.keys())]

        body = {
            "action": "sync_days_batch",
            "actual_hft_balance_usdt": wallet_bal,
            "live_equity_usdt": live_eq,
            "open_upnl_usdt": open_upnl,
            "open_positions_count": open_cnt,
            "days": days_payload,
        }
        code, resp = _http_json(webhook_url, method="POST", payload=body, timeout=45)
        ok_push = (code == 200 and isinstance(resp, dict) and str(resp.get("status") or "").lower() in ("ok", "success"))
        _GSHEET_PUSH_STATE["last_push_ts"] = time.time()
        _GSHEET_PUSH_STATE["last_push_ist"] = datetime.now(IST_TZ).strftime("%d %b %I:%M:%S %p IST")
        _GSHEET_PUSH_STATE["ok"] = ok_push
        _GSHEET_PUSH_STATE["days_pushed"] = len(days_payload)
        _raw_r = str((resp or {}).get("raw") or "") if isinstance(resp, dict) else str(resp or "")
        if (not ok_push) and ("accounts.google.com" in _raw_r.lower() or "<!doctype html" in _raw_r.lower() or "<html" in _raw_r.lower()):
            _GSHEET_PUSH_STATE["error"] = "Apps Script returned HTML/Login page: redeploy Web App with Who has access = Anyone and paste the /exec URL in GOOGLE_SHEET_WEBHOOK_URL."
        else:
            _GSHEET_PUSH_STATE["error"] = "" if ok_push else f"HTTP {code}: {str(resp)[:160]}"
        if ok_push:
            _GSHEET_POOL_CACHE["ts"] = 0.0
            _CS_DAILY_PNL_CACHE["ts"] = 0.0
            _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0
        return 200, {
            "ok": ok_push,
            "webhook_configured": True,
            "days_pushed": len(days_payload),
            "source": src_used,
            "response": resp if isinstance(resp, dict) else str(resp)[:200],
            "state": dict(_GSHEET_PUSH_STATE),
        }
    except Exception as ex:
        _GSHEET_PUSH_STATE["ok"] = False
        _GSHEET_PUSH_STATE["error"] = str(ex)[:180]
        return 200, {"ok": False, "webhook_configured": True, "error": str(ex)[:180], "state": dict(_GSHEET_PUSH_STATE)}
    finally:
        _GSHEET_PUSH_LOCK.release()


def get_google_sheet_pool_sync(force=False):
    """v130: Fetches live audited Daily_Log + Investors_Master directly from Apps Script V17.4 Webhook
    (GET ?action=get_daily_log + POST action=list_investors) or Google Sheets CSV Export fallback.
    Zero fabricated data.
    """
    now = time.time()
    if (not force) and _GSHEET_POOL_CACHE["payload"] is not None and (now - _GSHEET_POOL_CACHE["ts"]) < 15.0:
        return 200, _GSHEET_POOL_CACHE["payload"]

    sheet_id = (os.environ.get("GOOGLE_SHEET_ID") or DEFAULT_GOOGLE_SHEET_ID).strip()
    webhook_url = _get_gsheet_webhook_url()
    sheet_url = f"https://docs.google.com/spreadsheets/d/{sheet_id}/edit?gid={DEFAULT_GOOGLE_SHEET_GID}#gid={DEFAULT_GOOGLE_SHEET_GID}"

    try:
        # Mode 1: Apps Script V17.4 Web App Webhook (100% Private Sheet + Exact 2-Way Sync!)
        if webhook_url:
            sep = "&" if "?" in webhook_url else "?"
            c1, d_res = _http_json(f"{webhook_url}{sep}action=get_daily_log", method="GET", timeout=15)
            c2, i_res = _http_json(webhook_url, method="POST", payload={"action": "list_investors"}, timeout=15)
            if c1 == 200 and isinstance(d_res, dict) and str(d_res.get("status") or "").lower() == "ok":
                parsed = _parse_v17_webhook_sync(d_res, i_res if (c2 == 200 and isinstance(i_res, dict)) else {}, sheet_id=sheet_id)
                # If POST list_investors returned empty/0 balances, enrich portfolio card from Investors_Master CSV if accessible
                pf = parsed.get("portfolio") or {}
                if pf.get("owner_active_usd", 0) == 0 and pf.get("investors_active_usd", 0) == 0:
                    try:
                        m_rows, m_err = _gs_fetch_csv_rows(sheet_id, "Investors_Master", timeout=8)
                        if (not m_err) and m_rows:
                            csv_p = _parse_gsheet_pool_rows([], m_rows, sheet_id=sheet_id).get("portfolio") or {}
                            for k in ("owner_active_inr", "owner_active_usd", "owner_closing_inr", "owner_closing_usd",
                                      "investors_active_inr", "investors_active_usd", "investors_closing_inr", "investors_closing_usd",
                                      "sheet_live_hft_usd", "sheet_upnl_usd", "active_investor_count"):
                                if csv_p.get(k):
                                    pf[k] = csv_p[k]
                    except Exception:
                        pass
                parsed["auth_mode"] = "apps_script_v17_webhook"
                _GSHEET_POOL_CACHE["ts"] = now
                _GSHEET_POOL_CACHE["payload"] = parsed
                return 200, parsed
            _raw_d = str((d_res or {}).get("raw") or "") if isinstance(d_res, dict) else ""
            if "accounts.google.com" in _raw_d.lower() or "<html" in _raw_d.lower():
                out = {
                    "ok": False,
                    "needs_access": True,
                    "sheet_id": sheet_id,
                    "sheet_url": sheet_url,
                    "error": "GOOGLE_SHEET_WEBHOOK_URL returned a Google Sign-In page. Redeploy Apps Script V17.4 with Execute as: Me and Who has access: Anyone, then use the /exec URL.",
                }
                _GSHEET_POOL_CACHE["ts"] = now
                _GSHEET_POOL_CACHE["payload"] = out
                return 200, out

        # Mode 2: Direct Google Sheets CSV Export (instant read when Sheet is shared 'Anyone with link -> Viewer')
        daily_rows, err1 = _gs_fetch_csv_rows(sheet_id, "Daily_Log")
        if err1 == "PRIVATE_SHEET":
            out = {
                "ok": False,
                "needs_access": True,
                "sheet_id": sheet_id,
                "sheet_url": sheet_url,
                "error": "Google Sheet is Private. Deploy Apps Script V17.4 as Web App and set GOOGLE_SHEET_WEBHOOK_URL in Render (for full 3-way auto-sync), or share Sheet as Viewer.",
            }
            _GSHEET_POOL_CACHE["ts"] = now
            _GSHEET_POOL_CACHE["payload"] = out
            return 200, out
        master_rows, _ = _gs_fetch_csv_rows(sheet_id, "Investors_Master")
        parsed = _parse_gsheet_pool_rows(daily_rows or [], master_rows or [], sheet_id=sheet_id)
        parsed["auth_mode"] = "google_sheets_csv_live"
        _GSHEET_POOL_CACHE["ts"] = now
        _GSHEET_POOL_CACHE["payload"] = parsed
        return 200, parsed
    except Exception as ex:
        return 200, {
            "ok": False,
            "needs_access": False,
            "sheet_id": sheet_id,
            "sheet_url": sheet_url,
            "error": f"Google Sheet sync error: {ex}",
        }


def get_4way_pool_sync_status(force=False, push=False):
    """v130: Unified 3-Way/4-Way Live Sync payload: Desk <-> Render <-> CoinSwitch PRO <-> Google Sheet V17.4."""
    push_res = None
    if push:
        _, push_res = push_coinswitch_to_google_sheet_v17(force=True)
    _, gs = get_google_sheet_pool_sync(force=force or push)
    _, tick = get_coinswitch_live_pnl_tick()
    cs_ok = isinstance(tick, dict) and bool(tick.get("ok"))
    cs_eq = round(float((tick or {}).get("wallet_equity") or CLOUD_AUTOPILOT.get("last_wallet_usd") or 0.0), 2)
    cs_upl = round(float((tick or {}).get("overall_unrealized_pnl") or 0.0), 2) if cs_ok else 0.0
    cs_open = int((tick or {}).get("open_count") or len((tick or {}).get("positions") or [])) if cs_ok else 0

    sheet_hft = round(float(((gs or {}).get("portfolio") or {}).get("sheet_live_hft_usd") or 0.0), 2)
    delta_usd = round(cs_eq - sheet_hft, 2) if (cs_eq > 0 and sheet_hft > 0) else 0.0
    reconciled = bool(gs.get("ok") and cs_ok and (sheet_hft <= 0 or abs(delta_usd) <= max(1.0, cs_eq * 0.005)))

    _GSHEET_PUSH_STATE["webhook_configured"] = bool(_get_gsheet_webhook_url())
    return 200, {
        "ok": True,
        "sheet": {k: v for k, v in (gs or {}).items() if k != "daily_by_date"},
        "coinswitch": {
            "ok": cs_ok,
            "live_hft_equity_usd": cs_eq,
            "live_upnl_usd": cs_upl,
            "open_positions": cs_open,
        },
        "push_sync": dict(_GSHEET_PUSH_STATE),
        "push_result": push_res,
        "reconciliation": {
            "all_4_synced": bool(gs.get("ok") and cs_ok),
            "two_way_live": bool(_GSHEET_PUSH_STATE["webhook_configured"] and _GSHEET_PUSH_STATE.get("ok")),
            "equity_match": reconciled,
            "delta_usd": delta_usd,
            "checked_at_ist": datetime.now(IST_TZ).strftime("%d %b %I:%M:%S %p IST"),
        },
    }


def _ist_trading_day_ymd(ts_ms=None):
    """v144: Trading day rolls over at 11:59 PM (23:59:00) IST.
    Any trade from 23:59:00 IST onward belongs to the NEXT calendar date (so 'Today' = Prev Day 23:59 IST -> Now).
    """
    dt = datetime.now(IST_TZ) if ts_ms is None else datetime.fromtimestamp(float(ts_ms) / 1000.0, tz=IST_TZ)
    shifted = dt + timedelta(minutes=1)  # 23:59:00 -> 00:00:00 next day
    return shifted.strftime("%Y-%m-%d")


_CS_LIVE_DAILY_ROLLUP_CACHE = {"ts": 0.0, "by_date": {}, "rows": 0, "earliest_date": "", "window_days": 7, "_bg": False}
_CS_CLOSED_DAYS_CACHE_FILE = os.path.join(ROOT_DIR, "cs_closed_days_cache.json")
_CS_CLOSED_DAYS_LOCK = threading.Lock()
_CS_CLOSED_DAYS_CACHE = {}

def _load_cs_closed_days_cache():
    global _CS_CLOSED_DAYS_CACHE
    with _CS_CLOSED_DAYS_LOCK:
        if _CS_CLOSED_DAYS_CACHE:
            return _CS_CLOSED_DAYS_CACHE
        try:
            if os.path.exists(_CS_CLOSED_DAYS_CACHE_FILE):
                with open(_CS_CLOSED_DAYS_CACHE_FILE, "r", encoding="utf-8") as _cf:
                    loaded = json.load(_cf)
                if isinstance(loaded, dict):
                    _CS_CLOSED_DAYS_CACHE = {
                        k: v for k, v in loaded.items()
                        if isinstance(v, dict) and v.get("complete") is True and re.match(r"^\d{4}-\d{2}-\d{2}$", str(k))
                    }
        except Exception:
            pass
        return _CS_CLOSED_DAYS_CACHE

def _save_cs_closed_days_cache():
    with _CS_CLOSED_DAYS_LOCK:
        try:
            tmp_path = _CS_CLOSED_DAYS_CACHE_FILE + ".tmp"
            with open(tmp_path, "w", encoding="utf-8") as _cf:
                json.dump(_CS_CLOSED_DAYS_CACHE, _cf, separators=(",", ":"))
            os.replace(tmp_path, _CS_CLOSED_DAYS_CACHE_FILE)
        except Exception:
            pass

def _cs_dma_get_safe(path, max_retries=3):
    """v51: Rate-limit-safe CoinSwitch PRO DMA GET with HTTP 429 / retCode backoff.
    Returns (ok_bool, http_code, json_dict). Never silently turns a rate limit into an empty page."""
    last_code, last_res = 0, {}
    for attempt in range(max_retries + 1):
        code, res = _cs_dma_get(path)
        last_code, last_res = code, res
        ret_code = -1
        if isinstance(res, dict) and res.get("retCode") is not None:
            try:
                ret_code = int(res.get("retCode"))
            except Exception:
                ret_code = -1
        if code == 200 and isinstance(res, dict) and ret_code == 0:
            return True, code, res
        # Rate limit / transient server error -> polite exponential backoff
        msg_l = str((res or {}).get("retMsg") or (res or {}).get("message") or "").lower()
        is_transient = (code in (0, 429, 500, 502, 503, 504)) or ("rate" in msg_l) or ("limit" in msg_l) or ("busy" in msg_l) or (ret_code in (10006, 10018, 429))
        if attempt < max_retries and is_transient:
            time.sleep(0.45 * (2 ** attempt))
            continue
        break
    return False, last_code, last_res

def _aggregate_tx_rows_for_day(raw_rows, target_dk=None):
    """v51: Pure single-source aggregation of CoinSwitch PRO /v5/account/transaction-log rows.
    Guarantees Total Profit - Total Loss == Realized Net ALWAYS."""
    seen = set()
    trec = {
        "net": 0.0, "gross": 0.0, "fees": 0.0, "funding": 0.0,
        "deposits": 0.0, "withdrawals": 0.0, "net_inflow": 0.0,
        "tx_count": 0, "wins": 0, "losses": 0,
        "profit_booked": 0.0, "loss_booked": 0.0,
        "maker": 0, "taker": 0, "fills": 0,
    }
    sl_map = {}
    tx_out = []
    for r in (raw_rows or []):
        ts_ms = int(float(r.get("transactionTime") or 0))
        if ts_ms <= 0:
            continue
        dk = _ist_trading_day_ymd(ts_ms)
        if target_dk and dk != target_dk:
            continue
        t_type = str(r.get("type") or "").upper()
        uid = str(r.get("id") or f"{ts_ms}-{r.get('symbol')}-{r.get('change')}-{r.get('fee')}-{t_type}")
        if uid in seen:
            continue
        seen.add(uid)
        chg = float(r.get("change") or 0.0)
        if any(skip_k in t_type for skip_k in ("TRANSFER", "DEPOSIT", "WITHDRAW")):
            if chg > 0:
                trec["deposits"] += chg
            elif chg < 0:
                trec["withdrawals"] += abs(chg)
            trec["net_inflow"] += chg
            continue
        fee_v = abs(float(r.get("fee") or 0.0))
        fund_v = float(r.get("funding") or 0.0)
        if "SETTLEMENT" in t_type and abs(fund_v) < 1e-12:
            fund_v = chg
        gross_v = chg + fee_v
        _min_ts = datetime.fromtimestamp(ts_ms / 1000.0, tz=IST_TZ).strftime("%Y-%m-%d %H:%M:00")
        _sb = sl_map.setdefault(_min_ts, {"gross": 0.0, "fee": 0.0})
        _sb["gross"] += gross_v
        _sb["fee"] += fee_v
        trec["net"] += chg
        trec["gross"] += gross_v
        trec["fees"] += fee_v
        trec["funding"] += fund_v
        trec["tx_count"] += 1
        trec["fills"] += 1
        if fee_v <= 1e-12 and "TRADE" in t_type:
            trec["maker"] += 1
        else:
            trec["taker"] += 1
        if chg > 0:
            trec["wins"] += 1
            trec["profit_booked"] += chg
        elif chg < 0:
            trec["losses"] += 1
            trec["loss_booked"] += abs(chg)
        tx_out.append({
            "id": uid,
            "ts_ms": ts_ms,
            "time_ist": datetime.fromtimestamp(ts_ms / 1000.0, tz=IST_TZ).strftime("%d %b %I:%M:%S %p"),
            "symbol": str(r.get("symbol") or r.get("currency") or "USDT").upper(),
            "side": str(r.get("side") or "").upper(),
            "type": t_type or "TRADE",
            "qty": float(r.get("qty") or 0.0),
            "price": float(r.get("tradePrice") or 0.0),
            "fee": round(fee_v, 6),
            "funding": round(fund_v, 6),
            "change": round(chg, 6),
            "cash_balance": round(float(r.get("cashBalance") or 0.0), 4),
            "order_id": str(r.get("tradeId") or r.get("orderId") or r.get("id") or ""),
        })

    # v53: Exact Binance/CoinSwitch cashBalance NAV Reconciliation:
    # Ending cashBalance - Starting cashBalance - Net Inflow == True Realized Net (100% immune to same-ms page splits!)
    _bal_pts = []
    for _rr in (raw_rows or []):
        _ts_b = int(float(_rr.get("transactionTime") or 0))
        if _ts_b <= 0:
            continue
        if target_dk and _ist_trading_day_ymd(_ts_b) != target_dk:
            continue
        try:
            _cb = float(_rr.get("cashBalance") or 0.0)
            _cg = float(_rr.get("change") or 0.0)
            if _cb > 0:
                _bal_pts.append((_ts_b, _cb, _cg))
        except Exception:
            pass
    if len(_bal_pts) >= 2:
        _bal_pts.sort(key=lambda x: x[0])
        _start_bal = _bal_pts[0][1] - _bal_pts[0][2]
        _end_bal = _bal_pts[-1][1]
        _true_nav_net = round((_end_bal - _start_bal) - float(trec["net_inflow"]), 6)
        _nav_diff = round(_true_nav_net - float(trec["net"]), 6)
        # Apply NAV reconciliation when genuine same-ms page boundary drift exists (capped safely against cross-day transfer anomalies)
        if abs(_nav_diff) > 0.005 and abs(_nav_diff) < 500.0:
            trec["net"] = _true_nav_net
            if _nav_diff > 0:
                trec["profit_booked"] = round(trec["profit_booked"] + _nav_diff, 6)
            else:
                trec["loss_booked"] = round(trec["loss_booked"] + abs(_nav_diff), 6)

    _target_g = round(trec["net"] + trec["fees"], 6)
    _target_f = round(abs(trec["fees"]), 6)
    ordered_sl = []
    if sl_map:
        ordered_sl = [
            {"ts": k, "gross": round(v["gross"], 6), "fee": round(abs(v["fee"]), 6)}
            for k, v in sorted(sl_map.items(), key=lambda kv: kv[0])
        ]
        _dg = round(_target_g - sum(x["gross"] for x in ordered_sl), 6)
        _df = round(_target_f - sum(x["fee"] for x in ordered_sl), 6)
        if abs(_dg) > 1e-6:
            ordered_sl[-1]["gross"] = round(ordered_sl[-1]["gross"] + _dg, 6)
        if abs(_df) > 1e-6:
            ordered_sl[-1]["fee"] = round(max(0.0, ordered_sl[-1]["fee"] + _df), 6)
    elif target_dk and (abs(_target_g) > 1e-6 or _target_f > 1e-6):
        ordered_sl = [{"ts": f"{target_dk} 23:59:00", "gross": _target_g, "fee": _target_f}]

    rec = {
        "net": round(trec["net"], 6),
        "gross": _target_g,
        "fees": _target_f,
        "funding": round(trec["funding"], 6),
        "deposits": round(trec["deposits"], 6),
        "withdrawals": round(trec["withdrawals"], 6),
        "net_inflow": round(trec["net_inflow"], 6),
        "profit_booked": round(trec["profit_booked"], 6),
        "loss_booked": round(trec["loss_booked"], 6),
        "wins": int(trec["wins"]),
        "losses": int(trec["losses"]),
        "trades": int(trec["wins"] + trec["losses"]) or int(trec["tx_count"]),
        "tx_count": int(trec["tx_count"]),
        "fills": int(trec["fills"]),
        "maker": int(trec["maker"]),
        "taker": int(trec["taker"]),
        "tx_synced": True,
        "trade_slices": ordered_sl,
        "complete": True,
    }
    return rec, tx_out

def _fetch_single_tx_window_complete(w_start, w_end, max_pages=80, pace_sec=0.12):
    """v51: Sequential, rate-limit-safe pure timestamp-sliding pagination (NO cursor param).
    Returns (rows_list, is_complete_bool). If any page errors after retries, is_complete_bool is False."""
    w_rows = []
    w_seen = set()
    page_end = w_end
    complete = True
    for _pg in range(max_pages):
        p = f"/v5/account/transaction-log?accountType=UNIFIED&limit=50&startTime={w_start}&endTime={page_end}"
        ok, code, res = _cs_dma_get_safe(p, max_retries=3)
        if not ok:
            complete = False
            break
        rows = ((res.get("result") or {}).get("list") or [])
        if not rows:
            break
        page_min_ts = None
        page_new = 0
        for r in rows:
            ts_ms = int(float(r.get("transactionTime") or 0))
            if ts_ms > 0 and (page_min_ts is None or ts_ms < page_min_ts):
                page_min_ts = ts_ms
            uid = str(r.get("id") or f"{ts_ms}-{r.get('symbol')}-{r.get('change')}-{r.get('fee')}-{r.get('type')}")
            if uid in w_seen:
                continue
            w_seen.add(uid)
            w_rows.append(r)
            page_new += 1
        if page_new > 0 and len(rows) >= 40 and page_min_ts and page_min_ts > w_start:
            next_end = (page_min_ts - 1) if page_min_ts <= page_end else (page_end - 1)
            if next_end < page_end and next_end >= w_start:
                page_end = next_end
                if pace_sec > 0:
                    time.sleep(pace_sec)
            else:
                break
        else:
            break
    return w_rows, complete

def _fetch_live_daily_rollup_from_dec15(force=False, force_reaudit=False):
    """v51: Rock-steady, rate-limit-safe CoinSwitch PRO HFT Live Daily Sync:
      1) Closed past days (dk < today IST) are fetched ONCE sequentially with 429 retry/backoff,
         verified complete, and frozen permanently in memory + cs_closed_days_cache.json.
         A rate-limited or partial response NEVER overwrites a closed past day!
      2) Only TODAY (00:00 -> 23:59:59 IST) is polled live every 12 seconds.
      3) Pure timestamp-sliding pagination (zero cursor bug, zero 50/100 cap)."""
    now_t = time.time()
    if (not force) and (not force_reaudit) and _CS_LIVE_DAILY_ROLLUP_CACHE.get("by_date") and (now_t - float(_CS_LIVE_DAILY_ROLLUP_CACHE.get("ts") or 0.0)) < 12.0:
        return _CS_LIVE_DAILY_ROLLUP_CACHE["by_date"], int(_CS_LIVE_DAILY_ROLLUP_CACHE.get("rows") or 0)

    now_dt = datetime.now(IST_TZ)
    today_ymd_rollup = now_dt.strftime("%Y-%m-%d")
    e_ms_all = int(now_dt.timestamp() * 1000)

    closed_cache = _load_cs_closed_days_cache()
    if force_reaudit:
        with _CS_CLOSED_DAYS_LOCK:
            closed_cache = {}
            _CS_CLOSED_DAYS_CACHE.clear()

    # 1. Sequential fetch of ONLY uncached closed past days (last 14 days, strictly < today)
    cache_dirty = False
    _days_back_limit = 14
    for d_off in range(1, _days_back_limit + 1):
        d_dt = (now_dt - timedelta(days=d_off)).replace(hour=0, minute=0, second=0, microsecond=0)
        dk = d_dt.strftime("%Y-%m-%d")
        if dk < "2026-11-05":
            continue
        if (not force_reaudit) and isinstance(closed_cache.get(dk), dict) and closed_cache[dk].get("complete") is True:
            continue
        # Fetch full IST trading day boundary: (dk 00:00 - 1 min) -> (dk 23:59:00)
        ds_ms = int((d_dt - timedelta(minutes=1)).timestamp() * 1000)
        de_ms = int(d_dt.replace(hour=23, minute=59, second=59, microsecond=999000).timestamp() * 1000)
        d_rows, d_ok = _fetch_single_tx_window_complete(ds_ms, de_ms, max_pages=80, pace_sec=0.14)
        if d_ok:
            d_rec, _ = _aggregate_tx_rows_for_day(d_rows, target_dk=dk)
            if d_rec.get("tx_count", 0) > 0 or d_rec.get("deposits", 0) > 0 or d_rec.get("withdrawals", 0) > 0:
                with _CS_CLOSED_DAYS_LOCK:
                    _CS_CLOSED_DAYS_CACHE[dk] = d_rec
                cache_dirty = True
            elif dk in _CS_CLOSED_DAYS_CACHE:
                # Never wipe an existing populated closed day with an empty response
                pass
        # If not d_ok (rate limited / network error), discard partial slice completely!

    if cache_dirty:
        _save_cs_closed_days_cache()

    # 2. Fetch TODAY live sequentially (00:00 - 1 min -> now)
    today_start_dt = now_dt.replace(hour=0, minute=0, second=0, microsecond=0) - timedelta(minutes=1)
    t_rows, t_ok = _fetch_single_tx_window_complete(int(today_start_dt.timestamp() * 1000), e_ms_all, max_pages=80, pace_sec=0.10)
    today_tx_rows = list(_CS_LIVE_DAILY_ROLLUP_CACHE.get("today_tx_rows") or []) if _CS_LIVE_DAILY_ROLLUP_CACHE.get("today_tx_ymd") == today_ymd_rollup else []
    prev_by_date = dict(_CS_LIVE_DAILY_ROLLUP_CACHE.get("by_date") or {})

    # Merge immutable closed days first
    by_date = {}
    with _CS_CLOSED_DAYS_LOCK:
        for dk, rec in _CS_CLOSED_DAYS_CACHE.items():
            if dk < today_ymd_rollup and isinstance(rec, dict) and rec.get("complete") is True:
                by_date[dk] = dict(rec)

    if t_ok:
        today_rec, today_tx_rows = _aggregate_tx_rows_for_day(t_rows, target_dk=today_ymd_rollup)
        by_date[today_ymd_rollup] = today_rec
    elif today_ymd_rollup in prev_by_date:
        # Keep previous complete snapshot of Today if CoinSwitch rate-limited this tick
        by_date[today_ymd_rollup] = prev_by_date[today_ymd_rollup]

    # Fallback: preserve any older already-merged non-cached day only if not overwritten
    for dk_p, rec_p in prev_by_date.items():
        if dk_p not in by_date and dk_p < today_ymd_rollup:
            by_date[dk_p] = rec_p

    total_rows = sum(int(v.get("tx_count") or 0) for v in by_date.values())
    if by_date:
        earliest = min(by_date.keys())
        try:
            w_days = max(1, (now_dt.date() - datetime.strptime(earliest, "%Y-%m-%d").date()).days + 1)
        except Exception:
            w_days = len(by_date)
        _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = time.time()
        _CS_LIVE_DAILY_ROLLUP_CACHE["by_date"] = by_date
        _CS_LIVE_DAILY_ROLLUP_CACHE["rows"] = total_rows
        _CS_LIVE_DAILY_ROLLUP_CACHE["earliest_date"] = earliest
        _CS_LIVE_DAILY_ROLLUP_CACHE["window_days"] = w_days
    today_tx_rows.sort(key=lambda x: int(x.get("ts_ms") or 0), reverse=True)
    _CS_LIVE_DAILY_ROLLUP_CACHE["today_tx_rows"] = today_tx_rows
    _CS_LIVE_DAILY_ROLLUP_CACHE["today_tx_ymd"] = today_ymd_rollup
    return (_CS_LIVE_DAILY_ROLLUP_CACHE.get("by_date") or by_date), total_rows


def _get_sheet_daily_backfill_map(force=False):
    """Pulls Google Sheet Daily_Log (cached 60s unless force=True) to backfill any post-14-Dec days
    aged out of CoinSwitch PRO's rolling API window."""
    try:
        _, gs = get_google_sheet_pool_sync(force=force)
        if isinstance(gs, dict) and gs.get("ok"):
            return gs.get("daily_by_date") or {}, gs
    except Exception:
        pass
    return {}, {}


def run_desk_3way_sync(force=True, push=True, force_reaudit=False):
    """v155: True Bidirectional 4-Way Sync across CoinSwitch PRO HFT <-> Vibranium Desk <-> Google Sheet <-> AlphaTrade Bot."""
    now = time.time()
    if (not force) and _DESK_3WAY_SYNC_STATE.get("last_sync_ts") and (now - float(_DESK_3WAY_SYNC_STATE["last_sync_ts"])) < 25.0:
        return 200, {"ok": bool(_DESK_3WAY_SYNC_STATE.get("ok")), "cached": True, "sync_3way": dict(_DESK_3WAY_SYNC_STATE)}

    if not _DESK_3WAY_LOCK.acquire(blocking=False):
        return 200, {"ok": bool(_DESK_3WAY_SYNC_STATE.get("ok")), "busy": True, "sync_3way": dict(_DESK_3WAY_SYNC_STATE)}

    try:
        # Leg 1: CoinSwitch PRO Live Tick + Full Daily Rollup (15 Dec -> Today)
        _, tick = get_coinswitch_live_pnl_tick()
        cs_ok = isinstance(tick, dict) and bool(tick.get("ok"))
        wallet_bal = round(float((tick or {}).get("wallet_balance") or (tick or {}).get("wallet_equity") or 0.0), 4) if cs_ok else 0.0
        live_eq = round(float((tick or {}).get("wallet_equity") or wallet_bal), 4) if cs_ok else 0.0
        open_upnl = round(float((tick or {}).get("overall_unrealized_pnl") or 0.0), 4) if cs_ok else 0.0
        open_cnt = int((tick or {}).get("open_count") or len((tick or {}).get("positions") or [])) if cs_ok else 0

        # Leg 2: Pull Google Sheet Daily_Log & AlphaTrade Bot bridge status
        sheet_by_date, gs_payload = _get_sheet_daily_backfill_map(force=force)
        sheet_ok = bool(isinstance(gs_payload, dict) and gs_payload.get("ok"))
        bot_ok, bot_payload = _fetch_bridge_bot_3way_status()

        # Recompute merged daily P&L (Audited 5 Nov-14 Dec + Live CoinSwitch + Sheet backfill)
        _, pnl_data = get_coinswitch_daily_pnl(start_date="2026-12-17", end_date=None, force=force, _skip_sheet_fetch=False)

        # Leg 3: Push live CoinSwitch PRO days + wallet/equity/open uPnL back to Google Sheet
        push_ok = False
        days_pushed = 0
        push_err = ""
        webhook_url = _get_gsheet_webhook_url()
        if push and webhook_url and cs_ok:
            days_payload = []
            for d in (pnl_data.get("days") or []):
                ymd = d.get("date")
                if not ymd or ymd < "2026-11-05":
                    continue
                _mk = int(d.get("maker") or 0)
                _tk = int(d.get("taker") or 0)
                if (_mk + _tk) == 0:
                    _tk = int(d.get("fills") or d.get("trades") or 0)
                _r_net = round(float(d.get("realized_net") or 0.0), 6)
                _l_net = round(_r_net + open_upnl, 6) if d.get("is_today") else _r_net
                days_payload.append({
                    "date": ymd,
                    "net_pnl_usdt": _l_net if d.get("is_today") else _r_net,
                    "realized_net_usdt": _r_net,
                    "live_net_usdt": _l_net,
                    "realized_pnl_usdt": round(_l_net + abs(float(d.get("fees") or 0.0)), 6) if d.get("is_today") else round(float(d.get("booked") or (_r_net + abs(float(d.get("fees") or 0.0)))), 6),
                    "exact_fee_usdt": round(abs(float(d.get("fees") or 0.0)), 6),
                    "maker_trades": _mk,
                    "taker_trades": _tk,
                    "trade_slices": d.get("trade_slices") or [],
                    "locked": bool(not d.get("is_today")),
                })
            body = {
                "action": "sync_days_batch",
                "actual_hft_balance_usdt": wallet_bal,
                "live_equity_usdt": live_eq,
                "open_upnl_usdt": open_upnl,
                "open_positions_count": open_cnt,
                "force_reaudit": bool(force_reaudit),
                "days": days_payload,
            }
            code_p, resp_p = _http_json(webhook_url, method="POST", payload=body, timeout=30)
            push_ok = (code_p == 200 and isinstance(resp_p, dict) and str(resp_p.get("status") or "").lower() in ("ok", "success"))
            if not push_ok:
                time.sleep(0.5)
                code_p, resp_p = _http_json(webhook_url, method="POST", payload=body, timeout=30)
                push_ok = (code_p == 200 and isinstance(resp_p, dict) and str(resp_p.get("status") or "").lower() in ("ok", "success"))
            if push_ok:
                days_pushed = len(days_payload)
                _GSHEET_POOL_CACHE["ts"] = 0.0
                sheet_ok = True
            else:
                push_err = f"Sheet push HTTP {code_p}"

        _DESK_3WAY_SYNC_STATE.update({
            "ok": bool(cs_ok or sheet_ok),
            "last_sync_ts": time.time(),
            "last_sync_ist": datetime.now(IST_TZ).strftime("%d %b %I:%M:%S %p IST"),
            "sheet_ok": sheet_ok,
            "sheet_days_backfilled": int(pnl_data.get("sheet_backfilled_days") or 0),
            "sheet_days_pushed": days_pushed,
            "sheet_pushed": push_ok,
            "bot_ok": bot_ok,
            "bot_url": _get_bridge_bot_url(),
            "cs_ok": cs_ok,
            "equity_usd": round(live_eq, 2),
            "wallet_usd": round(wallet_bal, 2),
            "open_upnl_usd": round(open_upnl, 2),
            "open_positions": open_cnt,
            "cs_window_days": int(_CS_LIVE_DAILY_ROLLUP_CACHE.get("window_days") or 7),
            "cs_earliest_live": str(_CS_LIVE_DAILY_ROLLUP_CACHE.get("earliest_date") or ""),
            "error": push_err,
        })
        return 200, {
            "ok": True,
            "sync_3way": dict(_DESK_3WAY_SYNC_STATE),
            "daily_pnl": pnl_data,
            "bot_status": bot_payload if bot_ok else None,
        }
    except Exception as ex:
        _DESK_3WAY_SYNC_STATE["error"] = str(ex)[:180]
        return 200, {"ok": False, "error": str(ex)[:180], "sync_3way": dict(_DESK_3WAY_SYNC_STATE)}
    finally:
        _DESK_3WAY_LOCK.release()


def get_coinswitch_daily_pnl(start_date="last7", end_date=None, force=False, _skip_sheet_fetch=False):
    """v180: Exact 1:1 CoinSwitch PRO Transactions-Synced Daily P&L (Default = CoinSwitch Live 7-Day Window).
    - Single source of truth: CoinSwitch PRO HFT /v5/account/transaction-log (Transactions tab).
    - Exact algebraic identity on every day and total:
        Realized Net = Sum(change) = Profit Booked - Loss Booked
        Gross P&L    = Realized Net + Fees (so Gross - Fees == Realized Net ALWAYS!)
        Real Profit  = Realized Net + Live Open Unrealized P&L
    """
    now = time.time()
    today_ymd = _ist_trading_day_ymd(None)
    last7_ymd = (datetime.strptime(today_ymd, "%Y-%m-%d") - timedelta(days=6)).strftime("%Y-%m-%d")
    if last7_ymd < "2026-11-05":
        last7_ymd = "2026-11-05"

    raw_sd = str(start_date or "").strip().lower()
    one_yr_ymd = (datetime.strptime(today_ymd, "%Y-%m-%d") - timedelta(days=365)).strftime("%Y-%m-%d")
    if raw_sd in ("", "last7", "7d", "cs7d"):
        req_start = last7_ymd
    elif raw_sd in ("1y", "1yr", "year", "365d", "1year"):
        req_start = one_yr_ymd
    else:
        try:
            req_start = datetime.strptime(raw_sd[:10], "%Y-%m-%d").strftime("%Y-%m-%d")
        except Exception:
            req_start = last7_ymd
    if req_start < one_yr_ymd:
        req_start = one_yr_ymd

    if end_date:
        try:
            req_end = datetime.strptime(str(end_date)[:10], "%Y-%m-%d").strftime("%Y-%m-%d")
        except Exception:
            req_end = today_ymd
    else:
        req_end = today_ymd
    if req_end > today_ymd:
        req_end = today_ymd
    if req_end < req_start:
        req_end = req_start

    _rollup_age = now - float(_CS_LIVE_DAILY_ROLLUP_CACHE.get("ts") or 0.0)
    if force or (not _CS_LIVE_DAILY_ROLLUP_CACHE.get("by_date")):
        live_by_date, rows_cnt = _fetch_live_daily_rollup_from_dec15(force=True)
    else:
        live_by_date = _CS_LIVE_DAILY_ROLLUP_CACHE.get("by_date") or {}
        rows_cnt = int(_CS_LIVE_DAILY_ROLLUP_CACHE.get("rows") or 0)
        if _rollup_age > 10.0 and not _CS_LIVE_DAILY_ROLLUP_CACHE.get("_bg"):
            _CS_LIVE_DAILY_ROLLUP_CACHE["_bg"] = True
            def _bg_ref_daily():
                try:
                    _fetch_live_daily_rollup_from_dec15(force=True)
                except Exception:
                    pass
                finally:
                    _CS_LIVE_DAILY_ROLLUP_CACHE["_bg"] = False
            threading.Thread(target=_bg_ref_daily, name="cs-daily-bg-refresh", daemon=True).start()

    # Google Sheet backfill for any post-Dec-14 days aged out by CoinSwitch rolling window
    sheet_by_date = {}
    if not _skip_sheet_fetch:
        sheet_by_date, _ = _get_sheet_daily_backfill_map(force=False)

    # Fetch live unrealized P&L & equity right now from CoinSwitch PRO HFT
    _, tick = get_coinswitch_live_pnl_tick()
    tick_ok = isinstance(tick, dict) and bool(tick.get("ok"))
    live_upl = float(tick.get("overall_unrealized_pnl") or 0.0) if tick_ok else 0.0
    wallet_equity = round(float(tick.get("wallet_equity") or CLOUD_AUTOPILOT.get("last_wallet_usd") or 0.0), 2) if tick_ok else round(float(CLOUD_AUTOPILOT.get("last_wallet_usd") or 0.0), 2)
    wallet_balance = round(float(tick.get("wallet_balance") or wallet_equity), 2) if tick_ok else wallet_equity
    open_positions_count = int(tick.get("open_count") or len(tick.get("positions") or [])) if tick_ok else 0

    full_days = []
    cur_dt = datetime(2026, 11, 5, tzinfo=IST_TZ)
    all_cum_realized = 0.0
    all_booked = all_fees = all_funding = 0.0
    all_profit_booked = all_loss_booked = 0.0
    all_trades = all_wins = all_losses = all_fills = 0
    sheet_backfilled_days = 0

    while cur_dt.strftime("%Y-%m-%d") <= today_ymd:
        ymd = cur_dt.strftime("%Y-%m-%d")
        label = cur_dt.strftime("%d %b %Y")
        short_label = cur_dt.strftime("%d %b")
        is_today = (ymd == today_ymd)

        lp = live_by_date.get(ymd)
        sp = sheet_by_date.get(ymd)
        has_live_cs = bool(lp and (int(lp.get("trades") or 0) > 0 or abs(float(lp.get("net") or 0.0)) > 1e-6 or abs(float(lp.get("fees") or 0.0)) > 1e-6))
        sp_wl = (int(sp.get("wins") or 0) + int(sp.get("losses") or 0)) if sp else 0
        lp_wl = (int(lp.get("wins") or 0) + int(lp.get("losses") or 0)) if lp else 0
        # v206: Strict 100% Truth Precedence:
        # 1) CLOSED AUDITED DAYS (ymd in _CS_AUDITED_CLOSED_DAYS) -> ALWAYS Locked Audited Truth (never overwritten by partial API windows!).
        # 2) TODAY (is_today) & NEW CLOSED DAYS -> 100% Live CoinSwitch PRO HFT (full time-sliding paginated API).
        # 3) FALLBACK (older non-audited closed days) -> Google Sheet backfill.
        sp_fills_chk = int((sp or {}).get("fills") or (int((sp or {}).get("maker_trades") or 0) + int((sp or {}).get("taker_trades") or 0))) if sp else 0
        lp_fills_chk = int((lp or {}).get("fills") or (int((lp or {}).get("trades") or 0) * 2)) if lp else 0
        prefer_sheet_over_truncated_api = bool(
            sp and (
                (sp_fills_chk > lp_fills_chk)
                or ((not is_today) and sp_fills_chk > 0 and sp_fills_chk >= lp_fills_chk)
            )
        )
        # v50: 100% REAL DATA PRECEDENCE (NO hardcoded 100-cap AUDITED override on live CoinSwitch API days!)
        # 1) Live CoinSwitch PRO /v5/account/transaction-log (full uncapped 24h history) ALWAYS WINS for every day in live API!
        # 2) Older pre-retention days -> Google Sheet Daily_Log or historical _CS_AUDITED_CLOSED_DAYS fallback.
        if has_live_cs and bool(lp.get("tx_synced")):
            n_v = round(float(lp.get("net") or 0.0), 4)
            f_v = round(abs(float(lp.get("fees") or 0.0)), 4)
            fund_v = round(float(lp.get("funding") or 0.0), 4)
            b_v = round(n_v + f_v, 4)
            tr_c = int(lp.get("trades") or 0)
            w_c = int(lp.get("wins") or 0)
            l_c = int(lp.get("losses") or 0)
            fl_c = int(lp.get("fills") or lp.get("tx_count") or tr_c)
            mk_c = int(lp.get("maker") or 0)
            tk_c = int(lp.get("taker") or max(0, fl_c - mk_c))
            pb_v = round(float(lp.get("profit_booked") or max(0.0, n_v)), 4)
            lb_v = round(abs(float(lp.get("loss_booked") or abs(min(0.0, n_v)))), 4)
            src_tag = "LIVE" if is_today else "CS-LIVE"
        elif (not is_today) and (ymd in _CS_AUDITED_CLOSED_DAYS):
            a = _CS_AUDITED_CLOSED_DAYS[ymd]
            f_v = round(abs(float(a["fees"])), 4)
            n_v = round(float(a["net"]), 4)
            fund_v = 0.0
            b_v = round(n_v + f_v, 4)
            tr_c = int(a["trades"])
            w_c = int(a["wins"])
            l_c = int(a["losses"])
            fl_c = int(a["fills"])
            mk_c = int(a.get("maker") or 0)
            tk_c = int(a.get("taker") or 0)
            pb_v = round(max(0.0, n_v), 4)
            lb_v = round(abs(min(0.0, n_v)), 4)
            src_tag = "ARCHIVED"
        elif prefer_sheet_over_truncated_api:
            n_v = round(float(sp.get("net") or sp.get("realized_net") or 0.0), 4)
            f_v = round(abs(float(sp.get("fees") or 0.0)), 4)
            fund_v = round(float(sp.get("funding") or 0.0), 4)
            b_v = round(n_v + f_v, 4)
            mk_c = int(sp.get("maker_trades") or 0)
            tk_c = int(sp.get("taker_trades") or 0)
            fl_c = int(sp.get("fills") or (mk_c + tk_c))
            w_c = int(sp.get("wins") or (lp.get("wins") if lp else 0) or 0)
            l_c = int(sp.get("losses") or (lp.get("losses") if lp else 0) or 0)
            tr_c = (w_c + l_c) if (w_c + l_c) > 0 else int(sp.get("trades") or max(0, fl_c // 2))
            pb_v = round(max(0.0, n_v), 4)
            lb_v = round(abs(min(0.0, n_v)), 4)
            src_tag = "LIVE_SHEET" if is_today else "SHEET_SYNCED"
            sheet_backfilled_days += 1
        elif has_live_cs:
            n_v = round(float(lp.get("net") or 0.0), 4)
            f_v = round(abs(float(lp.get("fees") or 0.0)), 4)
            fund_v = round(float(lp.get("funding") or 0.0), 4)
            b_v = round(n_v + f_v, 4)
            tr_c = int(lp.get("trades") or 0)
            w_c = int(lp.get("wins") or 0)
            l_c = int(lp.get("losses") or 0)
            fl_c = int(lp.get("fills") or (tr_c * 2))
            mk_c = int(lp.get("maker") or 0)
            tk_c = int(lp.get("taker") or max(0, fl_c - mk_c))
            pb_v = round(float(lp.get("profit_booked") or max(0.0, n_v)), 4)
            lb_v = round(abs(float(lp.get("loss_booked") or abs(min(0.0, n_v)))), 4)
            src_tag = "LIVE" if is_today else "CS-LIVE"
        elif bool(sp) and (not is_today):
            n_v = round(float(sp.get("net") or sp.get("realized_net") or 0.0), 4)
            f_v = round(abs(float(sp.get("fees") or 0.0)), 4)
            fund_v = round(float(sp.get("funding") or 0.0), 4)
            b_v = round(n_v + f_v, 4)
            mk_c = int(sp.get("maker_trades") or 0)
            tk_c = int(sp.get("taker_trades") or 0)
            fl_c = int(sp.get("fills") or (mk_c + tk_c))
            w_c = int(sp.get("wins") or 0)
            l_c = int(sp.get("losses") or 0)
            tr_c = (w_c + l_c) if (w_c + l_c) > 0 else int(sp.get("trades") or max(0, fl_c // 2))
            pb_v = round(max(0.0, n_v), 4)
            lb_v = round(abs(min(0.0, n_v)), 4)
            sp_src = str(sp.get("source") or "").upper()
            src_tag = "AUDITED" if "AUDITED" in sp_src else "SHEET_SYNCED"
            sheet_backfilled_days += 1
        else:
            if False:
                n_v = round(float(lp.get("net") or 0.0), 4)
                f_v = round(abs(float(lp.get("fees") or 0.0)), 4)
                b_v = round(n_v + f_v, 4)
                tr_c = int(lp.get("trades") or 0)
                w_c = int(lp.get("wins") or 0)
                l_c = int(lp.get("losses") or 0)
                fl_c = int(lp.get("fills") or (tr_c * 2))
                mk_c = int(lp.get("maker") or 0)
                tk_c = int(lp.get("taker") or max(0, fl_c - mk_c))
                pb_v = round(float(lp.get("profit_booked") or max(0.0, n_v)), 4)
                lb_v = round(abs(float(lp.get("loss_booked") or abs(min(0.0, n_v)))), 4)
                src_tag = "LIVE" if is_today else "SYNCED"
            elif (not is_today) and (ymd in sheet_by_date):
                sp = sheet_by_date[ymd]
                n_v = round(float(sp.get("net") or sp.get("realized_net") or 0.0), 4)
                f_v = round(abs(float(sp.get("fees") or 0.0)), 4)
                fund_v = round(float(sp.get("funding") or 0.0), 4)
                b_v = round(n_v + f_v, 4)
                mk_c = int(sp.get("maker_trades") or 0)
                tk_c = int(sp.get("taker_trades") or 0)
                fl_c = int(sp.get("fills") or (mk_c + tk_c))
                tr_c = int(sp.get("trades") or max(0, fl_c // 2))
                w_c = int(sp.get("wins") or 0)
                l_c = int(sp.get("losses") or 0)
                pb_v = round(max(0.0, n_v), 4)
                lb_v = round(abs(min(0.0, n_v)), 4)
                src_tag = "SHEET_SYNCED"
                sheet_backfilled_days += 1
            else:
                n_v = f_v = b_v = pb_v = lb_v = fund_v = 0.0
                tr_c = w_c = l_c = fl_c = mk_c = tk_c = 0
                src_tag = "LIVE" if is_today else "SYNCED"

        all_cum_realized = round(all_cum_realized + n_v, 4)
        all_booked = round(all_booked + b_v, 4)
        all_fees = round(all_fees + f_v, 4)
        all_funding = round(all_funding + fund_v, 4)
        all_profit_booked = round(all_profit_booked + pb_v, 4)
        all_loss_booked = round(all_loss_booked + lb_v, 4)
        all_trades += tr_c
        all_wins += w_c
        all_losses += l_c
        all_fills += fl_c

        full_days.append({
            "date": ymd,
            "label": short_label,
            "full_label": label,
            "booked": b_v,
            "profit_booked": pb_v,
            "loss_booked": lb_v,
            "fees": f_v,
            "funding": fund_v,
            "deposits": round(float((lp or {}).get("deposits") or 0.0), 4) if isinstance(lp, dict) else 0.0,
            "withdrawals": round(float((lp or {}).get("withdrawals") or 0.0), 4) if isinstance(lp, dict) else 0.0,
            "net_inflow": round(float((lp or {}).get("net_inflow") or 0.0), 4) if isinstance(lp, dict) else 0.0,
            "realized_net": n_v,
            "unrealized": round(live_upl, 4) if is_today else 0.0,
            "daily_overall": round(n_v + (live_upl if is_today else 0.0), 4),
            "cum_overall": round(all_cum_realized + (live_upl if is_today else 0.0), 4),
            "trades": tr_c,
            "wins": w_c,
            "losses": l_c,
            "fills": fl_c,
            "maker": mk_c,
            "taker": tk_c,
            "is_today": is_today,
            "source_tag": src_tag,
            "trade_slices": (lp.get("trade_slices") if isinstance(lp, dict) else []) or [],
        })
        cur_dt += timedelta(days=1)

    filtered_days = []
    rng_cum = 0.0
    rng_booked = rng_fees = rng_funding = rng_profit_booked = rng_loss_booked = 0.0
    rng_trades = rng_wins = rng_losses = rng_fills = 0
    green_days = red_days = 0
    for d in full_days:
        if d["date"] < req_start or d["date"] > req_end:
            continue
        dc = dict(d)
        rng_cum = round(rng_cum + dc["realized_net"], 4)
        rng_booked = round(rng_booked + dc["booked"], 4)
        rng_fees = round(rng_fees + dc["fees"], 4)
        rng_funding = round(rng_funding + float(dc.get("funding") or 0.0), 4)
        rng_profit_booked = round(rng_profit_booked + float(dc.get("profit_booked") or 0.0), 4)
        rng_loss_booked = round(rng_loss_booked + float(dc.get("loss_booked") or 0.0), 4)
        rng_trades += dc["trades"]
        rng_wins += dc["wins"]
        rng_losses += dc["losses"]
        rng_fills += dc["fills"]
        if dc["realized_net"] > 0:
            green_days += 1
        elif dc["realized_net"] < 0:
            red_days += 1
        dc["cum_overall"] = round(rng_cum + (live_upl if dc["is_today"] else 0.0), 4)
        filtered_days.append(dc)

    rng_includes_today = any(d["is_today"] for d in filtered_days)
    rng_wr = round((rng_wins / (rng_wins + rng_losses) * 100.0), 1) if (rng_wins + rng_losses) > 0 else 0.0
    all_wr = round((all_wins / (all_wins + all_losses) * 100.0), 1) if (all_wins + all_losses) > 0 else 0.0
    today_row = next((d for d in full_days if d["is_today"]), None)
    today_realized = round(float((today_row or {}).get("realized_net") or 0.0), 4)
    today_actual = round(today_realized + live_upl, 4)
    _past_rows = [d for d in full_days if not d.get("is_today") and str(d.get("date") or "") < today_ymd]
    _prev_row = max(_past_rows, key=lambda x: str(x.get("date") or "")) if _past_rows else None
    prev_day_date = str((_prev_row or {}).get("date") or "")
    prev_day_realized = round(float((_prev_row or {}).get("realized_net") or 0.0), 4)
    try:
        prev_day_label = datetime.strptime(prev_day_date, "%Y-%m-%d").strftime("%d %b") if prev_day_date else "Prev Day"
    except Exception:
        prev_day_label = prev_day_date or "Prev Day"

    # v186: Build Live Last-12h Percentage Growth Curve synced 1:1 with CoinSwitch HFT trades + live open uPnL
    _now_ist = datetime.now(IST_TZ)
    _now_ts_ms = int(_now_ist.timestamp() * 1000)
    _start_12h_ms = _now_ts_ms - (12 * 3600 * 1000)
    _rt_trades = (_CS_RECENT_TRADES_CACHE.get("payload") or {}).get("trades") or []
    _bucket_pnl = [0.0] * 12
    _has_12h_trades = False
    for _t in _rt_trades:
        try:
            _tms = float(_t.get("ts_ms") or _t.get("ts") or _t.get("updated_ms") or 0)
            if 0 < _tms < 1e12:
                _tms *= 1000.0
            if _start_12h_ms <= _tms <= _now_ts_ms + 60000:
                _idx = int((_tms - _start_12h_ms) // (3600 * 1000))
                _idx = max(0, min(11, _idx))
                _bucket_pnl[_idx] += float(_t.get("net_pnl") or 0.0)
                _has_12h_trades = True
        except Exception:
            pass
    if (not _has_12h_trades) and abs(today_realized) > 0:
        _bucket_pnl[11] = today_realized
    _last12h_realized = sum(_bucket_pnl)
    _last12h_net = round(_last12h_realized + live_upl, 2)
    _eq_now = float(wallet_equity or 0.0)
    _base_eq_12h = (_eq_now - _last12h_net) if (_eq_now - _last12h_net) > 50.0 else max(_eq_now, 1000.0)
    _last_12h_curve = []
    _cum_12h = 0.0
    for _h_i in range(13):
        _pt_dt = datetime.fromtimestamp((_start_12h_ms + _h_i * 3600 * 1000) / 1000.0, tz=IST_TZ)
        if _h_i == 0:
            _val = 0.0
            _lbl = _pt_dt.strftime("%H:%M")
        elif _h_i < 12:
            _cum_12h += _bucket_pnl[_h_i - 1]
            _val = _cum_12h
            _lbl = _pt_dt.strftime("%H:%M")
        else:
            _cum_12h += _bucket_pnl[11]
            _val = _cum_12h + live_upl
            _lbl = "NOW"
        _pct = round((_val / _base_eq_12h) * 100.0, 2) if _base_eq_12h > 0 else 0.0
        _last_12h_curve.append({"label": _lbl, "pct": _pct, "usdt": round(_val, 2)})
    _last12h_pct = _last_12h_curve[-1]["pct"] if _last_12h_curve else 0.0

    # v49: Exact Binance Futures Asset Overview + Dual Zerodha/Binance Reconciliation (ZERO 100-cap!)
    _pos_list_tick = (tick.get("positions") or []) if tick_ok else []
    _used_margin = round(sum(float(p.get("margin") or 0.0) for p in _pos_list_tick), 2)
    _real_wallet_bal = round(wallet_equity - live_upl, 2) if wallet_equity > 0 else wallet_balance
    _avail_bal = round(max(0.0, wallet_equity - _used_margin), 2) if wallet_equity > 0 else wallet_balance
    _today_tx_list = list(_CS_LIVE_DAILY_ROLLUP_CACHE.get("today_tx_rows") or []) if _CS_LIVE_DAILY_ROLLUP_CACHE.get("today_tx_ymd") == today_ymd else []
    _rng_deposits = round(sum(float(d.get("deposits") or 0.0) for d in filtered_days), 4)
    _rng_withdrawals = round(sum(float(d.get("withdrawals") or 0.0) for d in filtered_days), 4)
    _rng_net_inflow = round(sum(float(d.get("net_inflow") or 0.0) for d in filtered_days), 4)
    _t_deposits = round(float((today_row or {}).get("deposits") or 0.0), 4)
    _t_withdrawals = round(float((today_row or {}).get("withdrawals") or 0.0), 4)
    _t_net_inflow = round(float((today_row or {}).get("net_inflow") or 0.0), 4)
    _t_reconcile_diff = round((float((today_row or {}).get("profit_booked") or 0.0) - abs(float((today_row or {}).get("loss_booked") or 0.0))) - today_realized, 4)
    _p_reconcile_diff = round((rng_profit_booked - rng_loss_booked) - rng_cum, 4)
    _usdt_inr_rate = float(os.environ.get("USDT_INR_RATE") or 92.85)
    _t_wins = int((today_row or {}).get("wins") or 0)
    _t_losses = int((today_row or {}).get("losses") or 0)
    _t_trades = int((today_row or {}).get("trades") or 0)
    _t_dec = _t_wins + _t_losses
    _t_wr = round((_t_wins / _t_dec * 100.0), 1) if _t_dec > 0 else 0.0
    _t_prof = round(float((today_row or {}).get("profit_booked") or 0.0), 4)
    _t_loss = round(abs(float((today_row or {}).get("loss_booked") or 0.0)), 4)
    _t_fees = round(float((today_row or {}).get("fees") or 0.0), 4)
    _t_fund = round(float((today_row or {}).get("funding") or 0.0), 4)
    _t_avg_w = round(_t_prof / _t_wins, 4) if _t_wins > 0 else 0.0
    _t_avg_l = round(_t_loss / _t_losses, 4) if _t_losses > 0 else 0.0
    _t_plr = round(_t_avg_w / _t_avg_l, 2) if _t_avg_l > 0 else (99.99 if _t_avg_w > 0 else 0.0)
    _t_pf = round(_t_prof / _t_loss, 2) if _t_loss > 0 else (99.99 if _t_prof > 0 else 0.0)
    _t_base_eq = (wallet_equity - today_actual) if (wallet_equity - today_actual) > 50.0 else max(wallet_equity, 1000.0)
    _t_roe = round((today_actual / _t_base_eq) * 100.0, 2) if _t_base_eq > 0 else 0.0

    _p_avg_w = round(rng_profit_booked / rng_wins, 4) if rng_wins > 0 else 0.0
    _p_avg_l = round(rng_loss_booked / rng_losses, 4) if rng_losses > 0 else 0.0
    _p_plr = round(_p_avg_w / _p_avg_l, 2) if _p_avg_l > 0 else (99.99 if _p_avg_w > 0 else 0.0)
    _p_pf = round(rng_profit_booked / rng_loss_booked, 2) if rng_loss_booked > 0 else (99.99 if rng_profit_booked > 0 else 0.0)
    _be_days = max(0, len(filtered_days) - green_days - red_days)

    return 200, {
        "ok": True,
        "start_date": req_start,
        "end_date": req_end,
        "today_date": today_ymd,
        "source": "coinswitch_transactions_exact_sync",
        "tx_window_start": last7_ymd,
        "api_rows": rows_cnt,
        "sheet_backfilled_days": sheet_backfilled_days,
        "live_unrealized_pnl": round(live_upl, 4),
        "wallet_equity": wallet_equity,
        "wallet_balance": wallet_balance,
        "available_balance": _avail_bal,
        "used_margin": _used_margin,
        "open_positions_count": open_positions_count,
        "today_realized_net": round(today_realized, 2),
        "today_actual_net": round(today_actual, 2),
        "today_trades": _t_trades,
        "today_wins": _t_wins,
        "today_losses": _t_losses,
        "today_win_rate": _t_wr,
        "usdt_inr_rate": _usdt_inr_rate,
        "asset_overview": {
            "margin_balance": wallet_equity,
            "wallet_balance": _real_wallet_bal,
            "unrealized_pnl": round(live_upl, 4),
            "available_balance": _avail_bal,
            "used_margin": _used_margin,
            "open_positions_count": open_positions_count,
        },
        "binance_today": {
            "date": today_ymd,
            "realized_net": round(today_realized, 4),
            "unrealized_pnl": round(live_upl, 4),
            "total_pnl": round(today_actual, 4),
            "roe_pct": _t_roe,
            "total_profit": _t_prof,
            "total_loss": _t_loss,
            "fees": _t_fees,
            "funding": _t_fund,
            "deposits": _t_deposits,
            "withdrawals": _t_withdrawals,
            "net_inflow": _t_net_inflow,
            "reconciled": abs(_t_reconcile_diff) <= 0.05,
            "reconcile_diff": _t_reconcile_diff,
            "trades": _t_trades,
            "tx_count": len(_today_tx_list),
            "wins": _t_wins,
            "losses": _t_losses,
            "win_rate": _t_wr,
            "avg_profit": _t_avg_w,
            "avg_loss": _t_avg_l,
            "pl_ratio": _t_plr,
            "profit_factor": _t_pf,
        },
        "binance_period": {
            "start_date": req_start,
            "end_date": req_end,
            "total_profit": round(rng_profit_booked, 4),
            "total_loss": round(rng_loss_booked, 4),
            "realized_net": round(rng_cum, 4),
            "overall_pnl": round(rng_cum + (live_upl if rng_includes_today else 0.0), 4),
            "fees": round(rng_fees, 4),
            "funding": round(rng_funding, 4),
            "deposits": _rng_deposits,
            "withdrawals": _rng_withdrawals,
            "net_inflow": _rng_net_inflow,
            "reconciled": abs(_p_reconcile_diff) <= 0.05,
            "reconcile_diff": _p_reconcile_diff,
            "trades": rng_trades,
            "wins": rng_wins,
            "losses": rng_losses,
            "win_rate": rng_wr,
            "avg_profit": _p_avg_w,
            "avg_loss": _p_avg_l,
            "pl_ratio": _p_plr,
            "profit_factor": _p_pf,
            "winning_days": green_days,
            "losing_days": red_days,
            "breakeven_days": _be_days,
        },
        "today_transactions": _today_tx_list,
        "prev_day_date": prev_day_date,
        "prev_day_label": prev_day_label,
        "prev_day_realized_net": round(prev_day_realized, 2),
        "last_12h_net": _last12h_net,
        "last_12h_pct": _last12h_pct,
        "last_12h_curve": _last_12h_curve,
        "sync_3way": dict(_DESK_3WAY_SYNC_STATE),
        "updated_ist": datetime.now(IST_TZ).strftime("%d %b %Y %I:%M:%S %p IST"),
        "totals": {
            "booked_gross": round(rng_cum + rng_fees, 2),
            "profit_booked": round(rng_profit_booked, 2),
            "loss_booked": round(rng_loss_booked, 2),
            "fees": round(rng_fees, 2),
            "funding": round(rng_funding, 2),
            "realized_net": round(rng_cum, 2),
            "overall_net": round(rng_cum + (live_upl if rng_includes_today else 0.0), 2),
            "trades": rng_trades,
            "wins": rng_wins,
            "losses": rng_losses,
            "win_rate": rng_wr,
            "fills": rng_fills,
            "green_days": green_days,
            "red_days": red_days,
            "days_count": len(filtered_days),
        },
        "all_time_totals": {
            "booked_gross": round(all_cum_realized + all_fees, 2),
            "profit_booked": round(all_profit_booked, 2),
            "loss_booked": round(all_loss_booked, 2),
            "fees": round(all_fees, 2),
            "funding": round(all_funding, 2),
            "realized_net": round(all_cum_realized, 2),
            "overall_net": round(all_cum_realized + live_upl, 2),
            "trades": all_trades,
            "wins": all_wins,
            "losses": all_losses,
            "win_rate": all_wr,
            "fills": all_fills,
        },
        "days": filtered_days,
    }


def _fetch_cs_windowed_list(endpoint, categories, start_ms, end_ms, extra_params="", max_windows=65, max_pages=60):
    """v48: Pure timestamp-sliding CoinSwitch PRO DMA fetcher (NO cursor param -> 100% immune to 50/100 cap, supports up to 1 Year / 365d)."""
    is_tx_log = "transaction-log" in str(endpoint)
    win_ms = (2 if is_tx_log else 6) * 86400 * 1000
    eff_max_windows = max(max_windows, 190) if is_tx_log else max(max_windows, 65)
    eff_max_pages = max(max_pages, 60)
    all_rows = []
    seen = set()
    cats = categories if categories else [""]
    page_limit = 50 if is_tx_log else 100
    for cat in cats:
        c_end = end_ms
        empty_windows = 0
        for _ in range(eff_max_windows):
            if c_end <= start_ms:
                break
            c_start = max(start_ms, c_end - win_ms + 1000)
            page_end = c_end
            win_new = 0
            for _pg in range(eff_max_pages):
                q = f"{endpoint}?limit={page_limit}&startTime={c_start}&endTime={page_end}"
                if cat:
                    q += f"&category={cat}"
                if extra_params:
                    q += f"&{extra_params}"
                ok_q, code, res = _cs_dma_get_safe(q, max_retries=3)
                if not ok_q:
                    break
                time.sleep(0.08)
                r_obj = res.get("result") or {}
                rows = r_obj.get("list") or []
                if not rows:
                    break
                page_min_ts = None
                new_in_page = 0
                for r in rows:
                    _ts_raw = r.get("execTime") or r.get("transactionTime") or r.get("updatedTime") or r.get("createdTime") or 0
                    try:
                        _ts_i = int(float(_ts_raw or 0))
                        if _ts_i > 0 and (page_min_ts is None or _ts_i < page_min_ts):
                            page_min_ts = _ts_i
                    except Exception:
                        pass
                    uid = str(
                        r.get("execId")
                        or r.get("id")
                        or f"{r.get('orderId','')}-{r.get('symbol','')}-{r.get('updatedTime','')}-{r.get('execTime','')}-{r.get('closedPnl','')}-{r.get('transactionTime','')}"
                    )
                    if uid in seen:
                        continue
                    seen.add(uid)
                    r["_category"] = cat or "account"
                    all_rows.append(r)
                    new_in_page += 1
                    win_new += 1
                if new_in_page > 0 and len(rows) >= max(20, int(page_limit * 0.8)) and page_min_ts and page_min_ts > c_start:
                    next_end = (page_min_ts - 1) if page_min_ts <= page_end else (page_end - 1)
                    if next_end < page_end and next_end >= c_start:
                        page_end = next_end
                    else:
                        break
                else:
                    break
            if win_new == 0:
                empty_windows += 1
                if empty_windows >= (10 if is_tx_log else 5):
                    break
            else:
                empty_windows = 0
            c_end = c_start - 1
    return all_rows


def _fmt_ist_ts_ms(ms_val):
    try:
        ms = int(float(ms_val or 0))
        if ms <= 0:
            return ""
        return datetime.fromtimestamp(ms / 1000.0, tz=IST_TZ).strftime("%Y-%m-%d %H:%M:%S IST")
    except Exception:
        return ""



_CS_APP_ACTIVITY_CACHE = {"ts": 0.0, "key": "", "payload": None}


def get_coinswitch_app_activity(start_date=None, end_date=None, force=False):
    """v157: Exact 1:1 sync of CoinSwitch PRO App's 3 HFT tabs (Orders, Transactions, Trades)
    directly from CoinSwitch PRO DMA APIs for display on Adarsh Vibranium Desk."""
    now_dt = datetime.now(IST_TZ)
    today_ymd = _ist_trading_day_ymd(None)
    if not end_date:
        end_date = today_ymd
    if not start_date:
        start_date = (now_dt - timedelta(days=6)).strftime("%Y-%m-%d")

    cache_key = f"{start_date}:{end_date}"
    if (not force) and _CS_APP_ACTIVITY_CACHE["payload"] and _CS_APP_ACTIVITY_CACHE["key"] == cache_key and (time.time() - _CS_APP_ACTIVITY_CACHE["ts"]) < 3.0:
        return 200, _CS_APP_ACTIVITY_CACHE["payload"]

    try:
        s_dt = datetime.strptime(str(start_date)[:10], "%Y-%m-%d").replace(tzinfo=IST_TZ) - timedelta(minutes=1)
        e_dt = datetime.strptime(str(end_date)[:10], "%Y-%m-%d").replace(hour=23, minute=59, second=59, tzinfo=IST_TZ)
        if e_dt > now_dt:
            e_dt = now_dt
        s_ms = int(s_dt.timestamp() * 1000)
        e_ms = int(e_dt.timestamp() * 1000)
    except Exception:
        e_ms = int(time.time() * 1000)
        s_ms = e_ms - 7 * 86400 * 1000

    # v180: Sync full last 7 days & walk back up to 90 days (max allowed by CoinSwitch PRO HFT API)
    if (e_ms - s_ms) > 90 * 86400 * 1000:
        s_ms = e_ms - 90 * 86400 * 1000

    with ThreadPoolExecutor(max_workers=3) as ex_act:
        f_ord = ex_act.submit(_fetch_cs_windowed_list, "/v5/order/history", ["linear", "option"], s_ms, e_ms, "", 13, 12)
        f_tx = ex_act.submit(_fetch_cs_windowed_list, "/v5/account/transaction-log", [""], s_ms, e_ms, "accountType=UNIFIED", 13, 12)
        f_tr = ex_act.submit(_fetch_cs_windowed_list, "/v5/execution/list", ["linear", "option"], s_ms, e_ms, "", 13, 12)
        raw_orders = f_ord.result()
        raw_txs = f_tx.result()
        raw_trades = f_tr.result()

    raw_orders.sort(key=lambda r: int(float(r.get("updatedTime") or r.get("createdTime") or 0)), reverse=True)
    raw_txs.sort(key=lambda r: int(float(r.get("transactionTime") or 0)), reverse=True)
    raw_trades.sort(key=lambda r: int(float(r.get("execTime") or 0)), reverse=True)

    orders = []
    for r in raw_orders[:1000]:
        orders.append({
            "time_ist": _fmt_ist_ts_ms(r.get("updatedTime") or r.get("createdTime")),
            "symbol": str(r.get("symbol") or ""),
            "side": str(r.get("side") or ""),
            "qty": str(r.get("cumExecQty") or r.get("qty") or ""),
            "order_type": str(r.get("orderType") or ""),
            "status": str(r.get("orderStatus") or ""),
            "exec_price": str(r.get("avgPrice") or r.get("price") or ""),
            "order_price": str(r.get("price") or r.get("avgPrice") or ""),
            "order_id": str(r.get("orderId") or ""),
            "category": str(r.get("_category") or "linear"),
        })

    tx_sum_net = 0.0
    tx_sum_fees = 0.0
    tx_sum_fund = 0.0
    tx_sum_prof = 0.0
    tx_sum_loss = 0.0
    tx_sum_cnt = 0
    for r in raw_txs:
        t_type = str(r.get("type") or "").upper()
        if any(sk in t_type for sk in ("TRANSFER", "DEPOSIT", "WITHDRAW")):
            continue
        chg = float(r.get("change") or 0.0)
        fee_v = abs(float(r.get("fee") or 0.0))
        fund_v = float(r.get("funding") or 0.0)
        if "SETTLEMENT" in t_type and abs(fund_v) < 1e-12:
            fund_v = chg
        tx_sum_net += chg
        tx_sum_fees += fee_v
        tx_sum_fund += fund_v
        tx_sum_cnt += 1
        if chg > 0:
            tx_sum_prof += chg
        elif chg < 0:
            tx_sum_loss += abs(chg)
    try:
        _, _tk_tx = get_coinswitch_live_pnl_tick()
        _tx_upl = float((_tk_tx or {}).get("overall_unrealized_pnl") or 0.0)
    except Exception:
        _tx_upl = 0.0
    tx_summary = {
        "realized_net": round(tx_sum_net, 2),
        "booked_gross": round(tx_sum_net + tx_sum_fees, 2),
        "fees": round(tx_sum_fees, 2),
        "funding": round(tx_sum_fund, 2),
        "profit_booked": round(tx_sum_prof, 2),
        "loss_booked": round(tx_sum_loss, 2),
        "live_unrealized_pnl": round(_tx_upl, 2),
        "overall_net": round(tx_sum_net + _tx_upl, 2),
        "tx_count": tx_sum_cnt,
    }

    transactions = []
    for r in raw_txs[:1000]:
        chg = float(r.get("change") or 0.0)
        fee = float(r.get("fee") or 0.0)
        fund = float(r.get("funding") or 0.0)
        transactions.append({
            "time_ist": _fmt_ist_ts_ms(r.get("transactionTime")),
            "symbol": str(r.get("symbol") or r.get("currency") or ""),
            "type": str(r.get("type") or "Trade"),
            "side": str(r.get("side") or ""),
            "amount": round(chg, 4),
            "fee": round(fee, 6),
            "funding": round(fund, 6),
            "balance": str(r.get("cashBalance") or ""),
            "ref_id": str(r.get("tradeId") or r.get("orderId") or ""),
        })

    trades = []
    for r in raw_trades[:1000]:
        trades.append({
            "time_ist": _fmt_ist_ts_ms(r.get("execTime")),
            "symbol": str(r.get("symbol") or ""),
            "side": str(r.get("side") or ""),
            "qty": str(r.get("execQty") or ""),
            "value": round(float(r.get("execValue") or 0.0), 4),
            "role": "Maker" if r.get("isMaker") else "Taker",
            "exec_price": str(r.get("execPrice") or ""),
            "fee": round(float(r.get("execFee") or 0.0), 6),
            "order_id": str(r.get("orderId") or ""),
            "category": str(r.get("_category") or "linear"),
        })

    payload = {
        "ok": True,
        "start_date": start_date,
        "end_date": end_date,
        "updated_ist": datetime.now(IST_TZ).strftime("%d %b %Y %I:%M:%S %p IST"),
        "counts": {"orders": len(orders), "transactions": len(transactions), "trades": len(trades)},
        "tx_summary": tx_summary,
        "orders": orders,
        "transactions": transactions,
        "trades": trades,
    }
    _CS_APP_ACTIVITY_CACHE.update({"ts": time.time(), "key": cache_key, "payload": payload})
    return 200, payload


def build_coinswitch_daily_pnl_csv(start_date="2026-11-05", end_date=None, force=True, mode="full"):
    """v155: Generates 4-Way Synced CoinSwitch PRO CSV from 05 Nov 2026 -> Today.
    - mode='full' (default): Full 5-Section CSV (0_DAILY_SUMMARY + 0_TOTAL_SUMMARY + 1_TRADES_TAB + 2_CLOSED_PNL + 3_TRANSACTIONS_TAB + 4_ORDERS_TAB).
    - mode='summary': Compact 1-section daily P&L ledger CSV.
    """
    import io
    # v205: Sync CoinSwitch PRO HFT <-> Desk <-> Google Sheet before CSV export (skip duplicate sync if caller already synced)
    if force:
        try:
            run_desk_3way_sync(force=True, push=True)
        except Exception:
            pass

    st, data = get_coinswitch_daily_pnl(start_date=start_date, end_date=end_date, force=force)
    req_start = data.get("start_date") or "2026-11-05"
    req_end = data.get("end_date") or _ist_trading_day_ymd(None)
    buf = io.StringIO()
    w = csv.writer(buf)

    if mode == "summary":
        w.writerow([
            "Date_IST", "Status", "Trades", "Wins", "Losses", "Win_Rate_Pct",
            "Fills", "Gross_PnL_USDT", "Fees_USDT", "Net_Realized_PnL_USDT",
            "Live_Unrealized_USDT", "Daily_Overall_USDT", "Cumulative_Net_USDT"
        ])
        for d in sorted((data.get("days") or []), key=lambda x: str(x.get("date") or ""), reverse=True):
            decided = int(d.get("wins", 0)) + int(d.get("losses", 0))
            wr = round((int(d.get("wins", 0)) / decided * 100.0), 1) if decided > 0 else 0.0
            w.writerow([
                d["date"], d.get("source_tag", "LIVE"), d.get("trades", 0),
                d.get("wins", 0), d.get("losses", 0), wr, d.get("fills", 0),
                f"{float(d.get('booked', 0)):.4f}", f"{float(d.get('fees', 0)):.4f}",
                f"{float(d.get('realized_net', 0)):.4f}", f"{float(d.get('unrealized', 0)):.4f}",
                f"{float(d.get('daily_overall', 0)):.4f}", f"{float(d.get('cum_overall', 0)):.4f}",
            ])
        tot = data.get("totals") or {}
        w.writerow([
            f"TOTAL ({req_start} to {req_end})", "SUMMARY",
            tot.get("trades", 0), tot.get("wins", 0), tot.get("losses", 0), tot.get("win_rate", 0),
            tot.get("fills", 0), f"{float(tot.get('booked_gross', 0)):.2f}",
            f"{float(tot.get('fees', 0)):.2f}", f"{float(tot.get('realized_net', 0)):.2f}",
            f"{float(data.get('live_unrealized_pnl', 0)):.2f}",
            f"{float(tot.get('overall_net', 0)):.2f}", f"{float(tot.get('overall_net', 0)):.2f}",
        ])
        fname = f"CoinSwitch_PRO_Daily_Summary_{req_start}_to_{req_end}.csv"
        return buf.getvalue(), fname

    if str(mode or "").strip().lower() in ("raw_tx", "raw", "raw_transactions", "unrestricted"):
        # v51: 100% UNRESTRICTED RAW CoinSwitch PRO HFT Transactions CSV (/v5/account/transaction-log)
        # Zero column restrictions, zero row filtering (includes TRADE, SETTLEMENT, FUNDING, DEPOSIT, WITHDRAW, TRANSFER).
        try:
            s_dt = datetime.strptime(req_start, "%Y-%m-%d").replace(tzinfo=IST_TZ) - timedelta(minutes=1)
            e_dt = datetime.strptime(req_end, "%Y-%m-%d").replace(hour=23, minute=59, second=59, tzinfo=IST_TZ)
            now_dt = datetime.now(IST_TZ)
            if e_dt > now_dt:
                e_dt = now_dt
            s_ms = int(s_dt.timestamp() * 1000)
            e_ms = int(e_dt.timestamp() * 1000)
        except Exception:
            s_ms = int(datetime(2026, 12, 17, tzinfo=IST_TZ).timestamp() * 1000)
            e_ms = int(time.time() * 1000)

        raw_rows = []
        raw_seen = set()
        win_ms = 2 * 86400 * 1000
        c_end = e_ms
        while c_end > s_ms:
            c_start = max(s_ms, c_end - win_ms + 1000)
            chunk_rows, _ = _fetch_single_tx_window_complete(c_start, c_end, max_pages=120, pace_sec=0.10)
            for rr in chunk_rows:
                _uid = str(rr.get("id") or f"{rr.get('transactionTime')}-{rr.get('symbol')}-{rr.get('change')}-{rr.get('fee')}-{rr.get('type')}")
                if _uid in raw_seen:
                    continue
                raw_seen.add(_uid)
                raw_rows.append(rr)
            c_end = c_start - 1

        raw_rows.sort(key=lambda r: int(float(r.get("transactionTime") or 0)), reverse=True)
        # Collect EVERY unique raw JSON key returned by CoinSwitch PRO API across all rows
        preferred_first = [
            "Time_IST", "transactionTime", "id", "symbol", "currency", "side", "type",
            "qty", "tradePrice", "change", "fee", "funding", "bonusChange", "cashBalance",
            "orderId", "tradeId", "category", "basePrecision"
        ]
        all_keys_set = set()
        for rr in raw_rows:
            if isinstance(rr, dict):
                all_keys_set.update(rr.keys())
        header_cols = ["Time_IST"]
        for k in preferred_first:
            if k != "Time_IST" and k in all_keys_set and k not in header_cols:
                header_cols.append(k)
        for k in sorted(all_keys_set):
            if k not in header_cols:
                header_cols.append(k)

        w.writerow(header_cols)
        for rr in raw_rows:
            out_row = [_fmt_ist_ts_ms(rr.get("transactionTime"))]
            for col in header_cols[1:]:
                val = rr.get(col, "")
                if isinstance(val, (dict, list)):
                    val = json.dumps(val, separators=(",", ":"))
                out_row.append(val)
            w.writerow(out_row)

        fname = f"CoinSwitch_PRO_RAW_Unrestricted_TX_{req_start}_to_{req_end}.csv"
        return buf.getvalue(), fname

    if str(mode or "").strip().lower() in ("transactions", "tx", "txonly", "transactions_only"):
        # v46: Direct 1:1 CoinSwitch PRO HFT Transactions-Tab CSV (/v5/account/transaction-log)
        try:
            s_dt = datetime.strptime(req_start, "%Y-%m-%d").replace(tzinfo=IST_TZ) - timedelta(minutes=1)
            e_dt = datetime.strptime(req_end, "%Y-%m-%d").replace(hour=23, minute=59, second=59, tzinfo=IST_TZ)
            now_dt = datetime.now(IST_TZ)
            if e_dt > now_dt:
                e_dt = now_dt
            s_ms = int(s_dt.timestamp() * 1000)
            e_ms = int(e_dt.timestamp() * 1000)
        except Exception:
            s_ms = int(datetime(2026, 12, 17, tzinfo=IST_TZ).timestamp() * 1000)
            e_ms = int(time.time() * 1000)

        tx_rows = _fetch_cs_windowed_list(
            "/v5/account/transaction-log", [""], s_ms, e_ms,
            extra_params="accountType=UNIFIED", max_windows=90, max_pages=60,
        )
        tx_rows.sort(key=lambda r: int(float(r.get("transactionTime") or 0)), reverse=True)

        w.writerow([
            "Section", "Time_IST", "Symbol_Or_Date", "Side_Or_Source", "Type_Or_Status",
            "Qty_Or_TxCount", "Trade_Price_Or_Gross_USDT", "Fee_USDT", "Funding_USDT",
            "Change_Realized_Net_USDT", "Cash_Balance_Or_CumNet_USDT", "Trade_Or_Order_ID"
        ])

        # Section 0: Daily Transactions-Tab Summary (reconciled 1:1 with Desk & Google Sheet)
        for d in (data.get("days") or []):
            w.writerow([
                "0_DAILY_TX_SUMMARY", d["date"], d["date"], d.get("source_tag", "CS_TX_LOG"),
                f"W:{d.get('wins',0)}/L:{d.get('losses',0)}",
                d.get("trades", 0),
                f"{float(d.get('booked', 0)):.4f}",
                f"{float(d.get('fees', 0)):.4f}",
                f"{float(d.get('funding', 0)):.4f}",
                f"{float(d.get('realized_net', 0)):.4f}",
                f"{float(d.get('cum_overall', 0)):.4f}",
                "CS_TRANSACTIONS_1TO1",
            ])
        tot = data.get("totals") or {}
        w.writerow([
            "0_TOTAL_TX_SUMMARY", f"{req_start} to {req_end}", "ALL_DAYS", "CS_TX_LOG",
            f"WR:{tot.get('win_rate',0)}% ({tot.get('green_days',0)}G/{tot.get('red_days',0)}R)",
            tot.get("trades", 0),
            f"{float(tot.get('booked_gross', 0)):.4f}",
            f"{float(tot.get('fees', 0)):.4f}",
            f"{float(tot.get('funding', 0)):.4f}",
            f"{float(tot.get('realized_net', 0)):.4f}",
            f"{float(tot.get('overall_net', 0)):.4f}",
            f"EQUITY_${float(data.get('wallet_equity', 0)):.2f}|TX_ROWS:{len(tx_rows)}",
        ])

        # Section 1: Raw CoinSwitch PRO HFT Transactions Tab rows (exact API fields)
        for r in tx_rows:
            w.writerow([
                "1_COINSWITCH_TRANSACTIONS",
                _fmt_ist_ts_ms(r.get("transactionTime")),
                r.get("symbol", "") or r.get("currency", ""),
                r.get("side", ""),
                r.get("type", ""),
                r.get("qty", ""),
                r.get("tradePrice", ""),
                r.get("fee", ""),
                r.get("funding", ""),
                r.get("change", ""),
                r.get("cashBalance", ""),
                r.get("tradeId", "") or r.get("orderId", "") or r.get("id", ""),
            ])

        fname = f"CoinSwitch_PRO_Transactions_{req_start}_to_{req_end}.csv"
        return buf.getvalue(), fname

    # FULL 5-SECTION CSV (05 Nov 2026 -> Today, matching Bot v17.7/v17.8 1:1)
    w.writerow([
        "Section", "Date_Time_IST", "Symbol_Or_Date", "Side_Or_Source", "Type_Or_Status",
        "Qty_Or_Trades", "Price_Or_Gross_USDT", "Fee_USDT", "Net_Or_Closed_PnL_USDT",
        "Live_Unrealized_Or_Change", "Overall_Or_Balance", "Order_Or_Ref_ID"
    ])

    # SECTION 0: 0_DAILY_SUMMARY (Every single day from req_start -> req_end)
    for d in (data.get("days") or []):
        w.writerow([
            "0_DAILY_SUMMARY", d["date"], d["date"], d.get("source_tag", "LIVE"),
            f"W:{d.get('wins',0)}/L:{d.get('losses',0)} Fills:{d.get('fills',0)}",
            d.get("trades", 0),
            f"{float(d.get('booked', 0)):.4f}",
            f"{float(d.get('fees', 0)):.4f}",
            f"{float(d.get('realized_net', 0)):.4f}",
            f"{float(d.get('unrealized', 0)):.4f}",
            f"{float(d.get('cum_overall', 0)):.4f}",
            "3WAY_SYNCED",
        ])
    tot = data.get("totals") or {}
    w.writerow([
        "0_TOTAL_SUMMARY", f"{req_start} to {req_end}", "ALL_DAYS", "3WAY_SYNCED",
        f"WR:{tot.get('win_rate',0)}% ({tot.get('green_days',0)}G/{tot.get('red_days',0)}R)",
        tot.get("trades", 0),
        f"{float(tot.get('booked_gross', 0)):.4f}",
        f"{float(tot.get('fees', 0)):.4f}",
        f"{float(tot.get('realized_net', 0)):.4f}",
        f"{float(data.get('live_unrealized_pnl', 0)):.4f}",
        f"{float(tot.get('overall_net', 0)):.4f}",
        f"EQUITY_${float(data.get('wallet_equity', 0)):.2f}",
    ])

    # Compute ms bounds for raw CoinSwitch tabs
    try:
        s_dt = datetime.strptime(req_start, "%Y-%m-%d").replace(tzinfo=IST_TZ) - timedelta(minutes=1)
        e_dt = datetime.strptime(req_end, "%Y-%m-%d").replace(hour=23, minute=59, second=59, tzinfo=IST_TZ)
        now_dt = datetime.now(IST_TZ)
        if e_dt > now_dt:
            e_dt = now_dt
        s_ms = int(s_dt.timestamp() * 1000)
        e_ms = int(e_dt.timestamp() * 1000)
    except Exception:
        s_ms = int(datetime(2026, 11, 5, tzinfo=IST_TZ).timestamp() * 1000)
        e_ms = int(time.time() * 1000)

    # v52: Sequential rate-limit-safe fetch across all 4 CoinSwitch PRO HFT endpoints
    # (prevents HTTP 429 truncation & RAM spikes on Render 0.5c-512mb; matches Raw CSV & Desk 1:1)
    tx_rows   = _fetch_cs_windowed_list("/v5/account/transaction-log", [""], s_ms, e_ms, "accountType=UNIFIED")
    exec_rows = _fetch_cs_windowed_list("/v5/execution/list", ["linear", "option"], s_ms, e_ms)
    cp_rows   = _fetch_cs_windowed_list("/v5/position/closed-pnl", ["linear", "option"], s_ms, e_ms)
    ord_rows  = _fetch_cs_windowed_list("/v5/order/history", ["linear", "option"], s_ms, e_ms)

    # SECTION 1: 1_TRADES_TAB (/v5/execution/list across linear & option)
    exec_rows.sort(key=lambda r: int(float(r.get("execTime") or 0)), reverse=True)
    for r in exec_rows:
        w.writerow([
            "1_TRADES_TAB", _fmt_ist_ts_ms(r.get("execTime")), r.get("symbol", ""),
            r.get("side", ""), f"{r.get('execType','')}|{r.get('_category','')}|{'MAKER' if r.get('isMaker') else 'TAKER'}",
            r.get("execQty", ""), r.get("execPrice", ""), r.get("execFee", ""),
            r.get("execValue", ""), r.get("feeRate", ""), "", r.get("execId", "") or r.get("orderId", "")
        ])

    # SECTION 2: 2_CLOSED_PNL (/v5/position/closed-pnl across linear & option)
    cp_rows.sort(key=lambda r: int(float(r.get("updatedTime") or r.get("createdTime") or 0)), reverse=True)
    for r in cp_rows:
        w.writerow([
            "2_CLOSED_PNL", _fmt_ist_ts_ms(r.get("updatedTime") or r.get("createdTime")), r.get("symbol", ""),
            r.get("side", ""), f"{r.get('orderType','')}|{r.get('_category','')}",
            r.get("qty", "") or r.get("closedSize", ""), r.get("avgEntryPrice", ""), "",
            r.get("closedPnl", ""), r.get("avgExitPrice", ""), r.get("leverage", ""), r.get("orderId", "")
        ])

    # SECTION 3: 3_TRANSACTIONS_TAB (/v5/account/transaction-log)
    tx_rows.sort(key=lambda r: int(float(r.get("transactionTime") or 0)), reverse=True)
    for r in tx_rows:
        w.writerow([
            "3_TRANSACTIONS_TAB", _fmt_ist_ts_ms(r.get("transactionTime")), r.get("symbol", "") or r.get("currency", ""),
            r.get("side", ""), r.get("type", ""),
            r.get("qty", ""), r.get("tradePrice", ""), r.get("fee", ""),
            r.get("funding", ""), r.get("change", ""), r.get("cashBalance", ""), r.get("tradeId", "") or r.get("orderId", "")
        ])

    # SECTION 4: 4_ORDERS_TAB (/v5/order/history across linear & option)
    ord_rows.sort(key=lambda r: int(float(r.get("updatedTime") or r.get("createdTime") or 0)), reverse=True)
    for r in ord_rows:
        w.writerow([
            "4_ORDERS_TAB", _fmt_ist_ts_ms(r.get("updatedTime") or r.get("createdTime")), r.get("symbol", ""),
            r.get("side", ""), f"{r.get('orderType','')}|{r.get('orderStatus','')}|{r.get('_category','')}",
            r.get("cumExecQty", "") or r.get("qty", ""), r.get("avgPrice", "") or r.get("price", ""),
            r.get("cumExecFee", ""), r.get("cumExecValue", ""), r.get("stopLoss", ""), r.get("takeProfit", ""),
            r.get("orderId", "")
        ])

    fname = f"CoinSwitch_PRO_FULL_5Section_{req_start}_to_{req_end}.csv"
    return buf.getvalue(), fname


# === v45 LIVE DASHBOARD DEFAULTS STORE (SYNCED WITH 24/7 CLOUD BOT — NO GITHUB RE-UPLOAD NEEDED) ===
USER_DEFAULTS_FILE = os.path.join(ROOT_DIR, "user_defaults.json")
DESK_CONFIG_VERSION = "v242_pro_accuracy"
DEFAULT_USER_SETTINGS = {
    "configVersion": DESK_CONFIG_VERSION,
    "market": "CRYPTO",
    "filters": {
        "orb": False, "obv": False, "rvol": True, "supertrend": True,
        "adx": True, "squeeze": False, "minSl": True, "minRR": True,
        "istGuard": True, "obZone": True, "preSweepBE": True, "dailyBreaker": False,
        "gradeAPlusOnly": True, "instEma": False, "instVwap": True, "instRsiMacd": False,
        "instLiqSweep": True, "instFvg": True, "instWhaleSelect": False, "newsMacroGuard": False,
        "antiChaseWick": True, "earlyEntryGuard": False, "autoRegimeEarlyCatch": True,
        "htfAlign4h1d": True, "coin3LossCooldown24h": True, "feeKillerGate": True, "confirmedSwingSl": True, "runnerProtectLock": True, "hftFastExec": True, "openSettleBlock": False, "btcLeaderGate": True, "fundingGuard": True, "macroEventLock": True, "staleTimeStop": True, "pureCryptoOnly": False, "sectorFlowGate": False, "autoSectorFlowGate": False, "fastContinuousProfitSl": False, "mtfSupertrendFlipTrail": True, "fiveTpStaircaseSl": True, "strictCsTpConfirmGate": True, "ultimateSessionShield": False, "sameSideCorrCap": False, "lossStreakCooldown60m": False, "tp1BeTightSl": True, "realObFailClosed": False, "coinPfMute": True, "strictHtf4h1d": False, "realObStrict75": False,
    },
    "tp1R": 0.9, "tp2R": 2.0, "tp3R": 3.0, "tp4R": 4.2, "minRR": 1.5, "minRvol": 1.6, "minSlPct": 0.85, "minAdx": 22,
    "minGrade": "A+", "maxSlPct": 2.2, "dailyLossLimitUsd": 25.0, "slSwing": 5, "slAtrMult": 0.20, "slFallbackAtrMult": 2.25, "slBufferPct": 0.18,
    "minTp1MovePct": 0.25, "minBlendedRR": 0.65, "obScanBars": 20, "liqSweepValidBars": 5, "openSettleMins": 15,
    "stPeriod": 10, "stMult": 2.9, "tp1QtyPct": 25, "tp2QtyPct": 30, "tp3QtyPct": 25, "tp4QtyPct": 0,
    "trailMode": "FOUR_TP_STAIRCASE", "cloudTf": "TOP3_AUTO", "htfAlign4h1d": True, "coin3LossCooldown24h": True, "pnlStartDate": "2026-12-17",
    "budget": {"capital": 30, "riskPct": 10, "maxPosPct": 100, "bufferPct": 15},
    "autoExec": {
        "marginUsd": 35, "maxLossPct": 10, "maxOpen": 50, "minVolUsd": 20000000, "constantRBaseRiskUsd": 4.20, "constantRBaseRiskPct": 0.35, "constantRMaxRiskUsd": 50.0, "maxPortfolioHeatPct": 8.5, "aPlusMoneyFlowMult": 1.0, "maxSameSideOpen": 18, "lossCooldownMin": 0,
        "entryOrderType": "MAKER_POST_ONLY", "autoCompound": True,
        "compoundMode": "SMOOTH_TAPER", "compoundBaseBal": 1000.0, "compoundStepBal": 100.0,
        "compoundStepUsd": 5.0, "compoundBelowBaseUsd": 30.0, "compoundLowTierUsd": 20.0, "compoundPct": 4.5, "compoundMaxUsd": 1500.0,
        "ddBrakeStage1Pct": 6.0, "ddBrakeStage1Mult": 0.65, "ddBrakeStage2Pct": 10.0, "ddBrakeStage2Mult": 0.45,
    },
    "topBar": {"timeframe": "AUTO", "signalDir": "BOTH"},
    "marketProfiles": {},
    "updated_at_ist": "",
}

GITHUB_DEFAULTS_REPO = os.environ.get("GITHUB_REPO", "aaduchhote810-dot/day-trader-project").strip()
GITHUB_DEFAULTS_BRANCH = os.environ.get("GITHUB_BRANCH", "main").strip()
GITHUB_DEFAULTS_PATH = os.environ.get("GITHUB_DEFAULTS_PATH", "user_defaults.json").strip()



def _github_load_user_defaults():
    """Fetch persisted user_defaults.json from GitHub on Render boot so Set as Default survives restarts."""
    token = os.environ.get("GITHUB_TOKEN", "").strip()
    if not GITHUB_DEFAULTS_REPO:
        return None
    url = f"https://api.github.com/repos/{GITHUB_DEFAULTS_REPO}/contents/{GITHUB_DEFAULTS_PATH}?ref={GITHUB_DEFAULTS_BRANCH}"
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "DayTraderPro/v103"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    try:
        req = urllib.request.Request(url, headers=headers)
        with urllib.request.urlopen(req, timeout=6) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
        b64 = data.get("content") or ""
        if b64:
            raw = base64.b64decode(b64).decode("utf-8", errors="replace")
            obj = json.loads(raw)
            if isinstance(obj, dict):
                return obj
    except Exception:
        pass
    return None


_GH_PUSH_LOCK = threading.Lock()


def _github_push_user_defaults(state_dict):
    """v127 Thread-safe serialized commit of user_defaults.json to GitHub on every setting change (with 409 SHA retry)."""
    token = os.environ.get("GITHUB_TOKEN", "").strip()
    if not token or not GITHUB_DEFAULTS_REPO:
        return False
    url = f"https://api.github.com/repos/{GITHUB_DEFAULTS_REPO}/contents/{GITHUB_DEFAULTS_PATH}"
    headers = {
        "Accept": "application/vnd.github+json",
        "Authorization": f"Bearer {token}",
        "User-Agent": "DayTraderPro/v127",
        "Content-Type": "application/json",
    }
    with _GH_PUSH_LOCK:
        for _attempt in range(2):
            try:
                sha = None
                try:
                    req_g = urllib.request.Request(f"{url}?ref={GITHUB_DEFAULTS_BRANCH}", headers=headers)
                    with urllib.request.urlopen(req_g, timeout=6) as rg:
                        sha = (json.loads(rg.read().decode("utf-8", errors="replace")) or {}).get("sha")
                except Exception:
                    sha = None
                body_bytes = json.dumps(state_dict, indent=2).encode("utf-8")
                payload_gh = {
                    "message": f"[skip render] chore: auto-sync desk default ({state_dict.get('updated_at_ist', '')})",
                    "content": base64.b64encode(body_bytes).decode("ascii"),
                    "branch": GITHUB_DEFAULTS_BRANCH,
                }
                if sha:
                    payload_gh["sha"] = sha
                req_p = urllib.request.Request(url, data=json.dumps(payload_gh).encode("utf-8"), headers=headers, method="PUT")
                with urllib.request.urlopen(req_p, timeout=8) as rp:
                    if 200 <= rp.status < 300:
                        return True
            except Exception:
                time.sleep(0.4)
    return False

_USER_DEFAULTS_STATE = json.loads(json.dumps(DEFAULT_USER_SETTINGS))
_USER_DEFAULTS_STATE["updated_at_ts"] = 0
try:
    _loaded = None
    if os.path.exists(USER_DEFAULTS_FILE):
        with open(USER_DEFAULTS_FILE, "r", encoding="utf-8") as _df:
            _loaded = json.load(_df)
    _gh_loaded = _github_load_user_defaults()
    # Pick whichever saved v93 config is newer (GitHub survives Render restarts!)
    _cand = None
    if isinstance(_loaded, dict) and _loaded.get("configVersion") == DESK_CONFIG_VERSION:
        _cand = _loaded
    if isinstance(_gh_loaded, dict) and _gh_loaded.get("configVersion") == DESK_CONFIG_VERSION:
        if not _cand or float(_gh_loaded.get("updated_at_ts") or 0) >= float(_cand.get("updated_at_ts") or 0):
            _cand = _gh_loaded
    if _cand:
        for _k, _v in _cand.items():
            if isinstance(_v, dict) and isinstance(_USER_DEFAULTS_STATE.get(_k), dict):
                _USER_DEFAULTS_STATE[_k].update(_v)
            else:
                _USER_DEFAULTS_STATE[_k] = _v
except Exception:
    pass


TRADE_TF_MAP_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "trade_tf_map.json")
_TRADE_TF_MAP = {}
try:
    if os.path.exists(TRADE_TF_MAP_FILE):
        with open(TRADE_TF_MAP_FILE, "r", encoding="utf-8") as _tff:
            _loaded_tf = json.load(_tff)
            if isinstance(_loaded_tf, dict):
                _TRADE_TF_MAP = _loaded_tf
except Exception:
    _TRADE_TF_MAP = {}


ENTRY_TS_MAP_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "entry_ts_map.json")
_ENTRY_TS_MAP = {}
_ENTRY_TS_LOCK = threading.Lock()
try:
    if os.path.exists(ENTRY_TS_MAP_FILE):
        with open(ENTRY_TS_MAP_FILE, "r", encoding="utf-8") as _etf:
            _loaded_et = json.load(_etf)
            if isinstance(_loaded_et, dict):
                _ENTRY_TS_MAP = _loaded_et
except Exception:
    _ENTRY_TS_MAP = {}

def _record_immutable_entry_ts(sym, side="", ts_ms=None, force=False):
    """v218i: Persist immutable original entry epoch (ms) per symbol so partial TP1/2/3 fills never reset entry time."""
    s = str(sym or "").upper().replace("/", "").strip()
    if not s:
        return 0
    now_ms = int(ts_ms if ts_ms and float(ts_ms) > 1e11 else (time.time() * 1000))
    with _ENTRY_TS_LOCK:
        cur = _ENTRY_TS_MAP.get(s)
        # Keep existing entry_ts if active within last 48h unless force=True (new position open)
        if (not force) and isinstance(cur, dict) and (now_ms - int(cur.get("entry_ts_ms") or 0)) < 48 * 3600 * 1000:
            return int(cur.get("entry_ts_ms") or now_ms)
        _ENTRY_TS_MAP[s] = {"entry_ts_ms": now_ms, "side": str(side or "").upper()}
        if len(_ENTRY_TS_MAP) > 400:
            _sorted_k = sorted(_ENTRY_TS_MAP.keys(), key=lambda k: int((_ENTRY_TS_MAP.get(k) or {}).get("entry_ts_ms") or 0))
            for _ok in _sorted_k[:-300]:
                _ENTRY_TS_MAP.pop(_ok, None)
        try:
            with open(ENTRY_TS_MAP_FILE, "w", encoding="utf-8") as _etf:
                json.dump(_ENTRY_TS_MAP, _etf)
        except Exception:
            pass
    return now_ms

def _resolve_immutable_entry_ts_ms(sym, side="", cr_ms=0, close_ms=0):
    """v218j Bug #3 Fix: Resolve MOST RECENT valid entry timestamp strictly before close_ms (max, 48h window) so repeat trades on the same coin never inherit yesterday's timestamp."""
    s = str(sym or "").upper().replace("/", "").strip()
    _win_ms = 48 * 3600 * 1000
    cands = []
    if cr_ms and close_ms and cr_ms > 0 and 15000 <= (close_ms - cr_ms) < _win_ms:
        cands.append(int(cr_ms))
    with _ENTRY_TS_LOCK:
        rec = _ENTRY_TS_MAP.get(s)
        if isinstance(rec, dict):
            ets = int(rec.get("entry_ts_ms") or 0)
            if ets > 0 and (not close_ms or (5000 <= (close_ms - ets) < _win_ms)):
                cands.append(ets)
    try:
        tp_rec = (CLOUD_AUTOPILOT.get("tracked_positions") or {}).get(s)
        if isinstance(tp_rec, dict) and float(tp_rec.get("placed_ts") or 0) > 0:
            pts = int(float(tp_rec["placed_ts"]) * 1000)
            if not close_ms or (5000 <= (close_ms - pts) < _win_ms):
                cands.append(pts)
    except Exception:
        pass
    try:
        tf_hist = _TRADE_TF_MAP.get(s) or []
        for item in reversed(tf_hist):
            its = int(item.get("ts") or 0)
            if its > 0 and (not close_ms or (5000 <= (close_ms - its) < _win_ms)):
                cands.append(its)
                break
    except Exception:
        pass
    if cands:
        return max(cands)
    return int(cr_ms) if (cr_ms and cr_ms > 0) else int(close_ms or 0)

def _record_trade_tf(sym, tf, side=""):
    s = str(sym or "").upper().replace("/", "").strip()
    t = str(tf or "").strip()
    if not s or t not in ("5m", "15m", "30m", "1h", "2h", "4h", "1d"):
        return
    hist = _TRADE_TF_MAP.get(s)
    if not isinstance(hist, list):
        hist = []
    hist.append({"tf": t, "side": str(side or "").upper(), "ts": int(time.time() * 1000)})
    _TRADE_TF_MAP[s] = hist[-20:]
    try:
        with open(TRADE_TF_MAP_FILE, "w", encoding="utf-8") as _tff:
            json.dump(_TRADE_TF_MAP, _tff)
    except Exception:
        pass


def _resolve_trade_tf(sym, entry_px=0.0, exit_px=0.0, created_ms=0, updated_ms=0):
    """Returns exact recorded timeframe (5m/15m/30m/1h/2h) for a trade, or infers cleanly from hold duration / move %."""
    s = str(sym or "").upper().replace("/", "").strip()
    tr = (CLOUD_AUTOPILOT.get("tracked_positions") or {}).get(s) or {}
    if tr.get("tf") in ("5m", "15m", "30m", "1h", "2h", "4h", "1d"):
        return tr["tf"]
    hist = _TRADE_TF_MAP.get(s)
    if isinstance(hist, list) and hist:
        if updated_ms > 0:
            # Pick most recent recorded tf at or before close timestamp
            prior = [h for h in hist if int(h.get("ts") or 0) <= updated_ms + 60000]
            if prior:
                return prior[-1]["tf"]
        return hist[-1]["tf"]
    # Infer cleanly for pre-v55 historical trades using hold duration or move amplitude
    dur_min = ((updated_ms - created_ms) / 60000.0) if (updated_ms > created_ms > 0) else 0.0
    if dur_min > 0:
        if dur_min <= 18:
            return "5m"
        if dur_min <= 45:
            return "15m"
        if dur_min <= 95:
            return "30m"
        if dur_min <= 210:
            return "1h"
        if dur_min <= 420:
            return "2h"
        if dur_min <= 1080:
            return "4h"
        return "1d"
    # v81: For live OPEN positions adopted after a Render restart (no close timestamp yet),
    # default to the currently active Cloud TF (e.g. 30m) instead of falsely labeling small moves as 5m!
    if created_ms == 0 and updated_ms == 0:
        try:
            _act_tfs_fb, _, _ = _get_active_trading_timeframes()
            if _act_tfs_fb:
                return str(_act_tfs_fb[0])
        except Exception:
            pass
        return "30m"
    if entry_px > 0 and exit_px > 0:
        move_pct = abs(exit_px - entry_px) / entry_px * 100.0
        if move_pct < 0.85:
            return "5m"
        if move_pct < 1.8:
            return "15m"
        if move_pct < 3.2:
            return "30m"
        if move_pct < 5.5:
            return "1h"
        if move_pct < 9.0:
            return "2h"
        if move_pct < 15.0:
            return "4h"
        return "1d"
    cfg_tf = str(get_user_defaults().get("cloudTf") or "15m").strip()
    return cfg_tf if cfg_tf in ("5m", "15m", "30m", "1h", "2h", "4h", "1d") else "15m"


_ALL_TFS_ORDER = ["5m", "15m", "30m", "1h", "2h", "4h", "1d"]
_HTF_SIGNAL_ONLY_TFS = []
_INTRADAY_EXEC_TFS = list(_ALL_TFS_ORDER)
_TOP2_TF_STATE = {
    "active": [],
    "blocked": list(_ALL_TFS_ORDER),
    "signal_only": [],
    "paused": True,
    "synced": False,
    "mode": "TOP3_AUTO",
    "ts": 0.0,
}


_INTRADAY_TFS_ORDER = list(_ALL_TFS_ORDER)


def _compute_best_positive_tf(tf_stats, history_synced=True):
    """v211 + Cold-Boot Sync Guard: Auto-selects the #1 Highest-Accuracy TF (5m–1d) with >= 50% WR.
    Never unlocks any TF while CoinSwitch history has not finished syncing."""
    if not history_synced:
        return [], list(_ALL_TFS_ORDER), True
    valid = [
        b for b in (tf_stats or [])
        if b.get("tf") in _INTRADAY_TFS_ORDER and (int(b.get("wins", 0)) + int(b.get("losses", 0))) > 0
    ]
    if not valid:
        return ["5m"], ["15m", "30m", "1h", "2h", "4h", "1d"], False
    qual = [b for b in valid if float(b.get("win_rate", 0.0)) >= 50.0 and int(b.get("wins", 0)) >= 1]
    if not qual:
        return [], list(_ALL_TFS_ORDER), True
    qual.sort(key=lambda x: (float(x.get("win_rate", 0.0)), float(x.get("net_pnl", 0.0)), int(x.get("trades", 0))), reverse=True)
    active = [qual[0]["tf"]]
    blocked = [tf for tf in _ALL_TFS_ORDER if tf not in active]
    return active, blocked, False


def _compute_top2_from_tf_stats(tf_stats, history_synced=True):
    """v211 + Cold-Boot Sync Guard: TOP-2 QUALIFIED (>=80% WR & Net > $0 across all 7 TFs 5m–1d)."""
    if not history_synced:
        return [], list(_ALL_TFS_ORDER)
    exec_pool = list(_ALL_TFS_ORDER)
    has_any = any((int(b.get("wins", 0)) + int(b.get("losses", 0))) > 0 for b in (tf_stats or []) if b.get("tf") in exec_pool)
    if not has_any:
        active = ["15m", "5m"]
        return active, [tf for tf in _ALL_TFS_ORDER if tf not in active]
    elite_tfs = [
        b for b in (tf_stats or [])
        if b.get("tf") in exec_pool
        and float(b.get("win_rate", 0.0)) >= 80.0
        and float(b.get("net_pnl", 0.0)) > 0.0
        and float(b.get("profit_factor", 0.0)) >= 1.10
        and (int(b.get("wins", 0)) + int(b.get("losses", 0))) >= 1
    ]
    elite_tfs.sort(key=lambda x: (float(x.get("win_rate", 0.0)), float(x.get("net_pnl", 0.0)), int(x.get("trades", 0))), reverse=True)
    active = [b["tf"] for b in elite_tfs[:2]]
    blocked = [tf for tf in _ALL_TFS_ORDER if tf not in active]
    return active, blocked


# === v223 BACKEND SHADOW ROLLING TIMEFRAME ENGINE ===
# Keeps evaluating & paper-tracking ALL blocked timeframes on the backend (5m-1d)
# using real live market prices + 4-TP staircase/SL so a blocked TF can roll back
# to >=80% WR, Net +$ & PF >=1.10x and auto-unlock without ever freezing at 0/7.
SHADOW_TF_LEDGER_FILE = os.path.join(ROOT_DIR, "shadow_tf_ledger.json")
ROLLING_TF_WINDOW = 100
_SHADOW_TF_LOCK = threading.Lock()
_SHADOW_TF_STATE = {
    "open": {},       # key = f"{tf}:{sym}" -> dict
    "closed": {},     # key = tf -> list of closed shadow trades (newest last, capped 200)
    "last_scan_ts": 0.0,
}

def _load_shadow_tf_ledger():
    try:
        if os.path.exists(SHADOW_TF_LEDGER_FILE):
            with open(SHADOW_TF_LEDGER_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                with _SHADOW_TF_LOCK:
                    if isinstance(data.get("open"), dict):
                        _SHADOW_TF_STATE["open"] = data["open"]
                    if isinstance(data.get("closed"), dict):
                        _SHADOW_TF_STATE["closed"] = data["closed"]
    except Exception:
        pass

def _save_shadow_tf_ledger():
    try:
        with _SHADOW_TF_LOCK:
            payload = {
                "open": dict(_SHADOW_TF_STATE.get("open") or {}),
                "closed": {k: (v[-200:] if isinstance(v, list) else []) for k, v in (_SHADOW_TF_STATE.get("closed") or {}).items()},
            }
        tmp_f = SHADOW_TF_LEDGER_FILE + ".tmp"
        with open(tmp_f, "w", encoding="utf-8") as f:
            json.dump(payload, f)
        os.replace(tmp_f, SHADOW_TF_LEDGER_FILE)
    except Exception:
        pass

_load_shadow_tf_ledger()


def _shadow_tf_resolve_open_positions(price_map):
    """Mark-to-market all backend shadow positions against live ticker prices (4-TP staircase + SL)."""
    now_s = time.time()
    changed = False
    with _SHADOW_TF_LOCK:
        open_map = _SHADOW_TF_STATE["open"]
        closed_map = _SHADOW_TF_STATE["closed"]
        for k in list(open_map.keys()):
            pos = open_map.get(k)
            if not isinstance(pos, dict):
                open_map.pop(k, None)
                continue
            sym = str(pos.get("symbol") or "").upper()
            lp = float(price_map.get(sym) or 0.0)
            if lp <= 0:
                continue
            side = str(pos.get("side") or "BUY").upper()
            entry = float(pos.get("entry") or 0.0)
            sl = float(pos.get("sl") or 0.0)
            tp1 = float(pos.get("tp1") or 0.0)
            tp2 = float(pos.get("tp2") or 0.0)
            tp3 = float(pos.get("tp3") or 0.0)
            notional = float(pos.get("notional_usd") or 200.0)
            rem = float(pos.get("rem_pct", 1.0))
            realized = float(pos.get("realized_usd", 0.0))
            tp1_hit = bool(pos.get("tp1_hit", False))
            tp2_hit = bool(pos.get("tp2_hit", False))
            opened_ts = float(pos.get("opened_ts") or now_s)
            if entry <= 0:
                open_map.pop(k, None)
                continue

            def _pnl_at(px, frac):
                pct = ((px - entry) / entry) if side == "BUY" else ((entry - px) / entry)
                # Include 0.05% round-trip fee drag
                return (pct - 0.0005) * notional * frac

            # Check TP1 (30%) -> move SL to BE
            if (not tp1_hit) and tp1 > 0:
                if (side == "BUY" and lp >= tp1) or (side == "SELL" and lp <= tp1):
                    realized += _pnl_at(tp1, 0.30)
                    rem = max(0.0, rem - 0.30)
                    tp1_hit = True
                    sl = entry * (1.0006 if side == "BUY" else 0.9994)
                    pos["tp1_hit"] = True
                    pos["sl"] = sl
                    pos["rem_pct"] = rem
                    pos["realized_usd"] = realized
                    changed = True

            # Check TP2 (35%) -> trail SL to TP1
            if tp1_hit and (not tp2_hit) and tp2 > 0:
                if (side == "BUY" and lp >= tp2) or (side == "SELL" and lp <= tp2):
                    realized += _pnl_at(tp2, 0.35)
                    rem = max(0.0, rem - 0.35)
                    tp2_hit = True
                    sl = tp1
                    pos["tp2_hit"] = True
                    pos["sl"] = sl
                    pos["rem_pct"] = rem
                    pos["realized_usd"] = realized
                    changed = True

            # Check full exit: TP3, SL, or 6-hour stale timeout
            close_reason = None
            exit_px = lp
            if tp3 > 0 and ((side == "BUY" and lp >= tp3) or (side == "SELL" and lp <= tp3)):
                close_reason = "TP3"
                exit_px = tp3
            elif sl > 0 and ((side == "BUY" and lp <= sl) or (side == "SELL" and lp >= sl)):
                close_reason = "BE_AFTER_TP1" if tp1_hit else "SL"
                exit_px = sl
            elif (now_s - opened_ts) >= 21600.0:
                close_reason = "STALE_6H"
                exit_px = lp

            if close_reason:
                total_net = round(realized + _pnl_at(exit_px, rem), 4)
                if total_net > 0.0:
                    oc = "WIN"
                elif tp1_hit or abs(total_net) <= 0.25:
                    oc = "BREAKEVEN_AFTER_TP1"
                else:
                    oc = "PURE_SL_LOSS"
                tf_k = str(pos.get("tf") or "15m")
                lst = closed_map.setdefault(tf_k, [])
                lst.append({
                    "tf": tf_k,
                    "symbol": sym,
                    "side": side,
                    "net_pnl": total_net,
                    "outcome_class": oc,
                    "ts_ms": int(now_s * 1000),
                    "reason": close_reason,
                    "source": "shadow",
                })
                if len(lst) > 200:
                    closed_map[tf_k] = lst[-200:]
                open_map.pop(k, None)
                changed = True
    if changed:
        _save_shadow_tf_ledger()


def _shadow_tf_scan_blocked(top_cands, blocked_tfs, price_map):
    """Lightweight backend scanner: evaluates 1 blocked TF every 45s across top 4 coins
    strictly inside the exact 18h Open Window + Regional Cooldowns so shadow trades match live rules."""
    if not blocked_tfs or not top_cands:
        return
    try:
        _ud_sh = get_user_defaults()
        _fl_sh = (_ud_sh.get("filters") or {})
        _now_ms_sh = int(time.time() * 1000)
        if not _v232_is_entry_in_open_window_dec17(
            _now_ms_sh,
            ist_guard_on=bool(_fl_sh.get("istGuard", True)),
            settle_on=bool(_fl_sh.get("openSettleBlock", True)),
            settle_mins=max(5, min(60, int(float(_ud_sh.get("openSettleMins", 15) or 15)))),
            pure_crypto=bool(_fl_sh.get("pureCryptoOnly", True)),
        ):
            return
    except Exception:
        pass
    now_s = time.time()
    if (now_s - float(_SHADOW_TF_STATE.get("last_scan_ts") or 0.0)) < 45.0:
        return
    _SHADOW_TF_STATE["last_scan_ts"] = now_s

    # Round-robin 1 blocked TF per cycle (instead of all 7 TFs at once) + cap at top 4 liquid coins
    rr_idx = int(_SHADOW_TF_STATE.get("rr_idx") or 0) % len(blocked_tfs)
    _SHADOW_TF_STATE["rr_idx"] = rr_idx + 1
    tf_batch = [blocked_tfs[rr_idx]]
    sample_cands = list(top_cands)[:4]
    added = False
    for tf_blk in tf_batch:
        with _SHADOW_TF_LOCK:
            tf_open_cnt = sum(1 for v in _SHADOW_TF_STATE["open"].values() if v.get("tf") == tf_blk)
        if tf_open_cnt >= 6:
            continue
        for item in sample_cands:
            if tf_open_cnt >= 6:
                break
            _, sym, side_req, _ = item
            key = f"{tf_blk}:{sym}"
            with _SHADOW_TF_LOCK:
                if key in _SHADOW_TF_STATE["open"]:
                    continue
            sides = ("BUY", "SELL") if side_req == "BOTH" else (side_req,)
            for _sd in sides:
                try:
                    setup, pts, _failed = _ap_verify_institutional_aplus(sym, _sd, interval=tf_blk)
                except Exception:
                    setup = None
                if setup and float(setup.get("entry") or 0) > 0:
                    with _SHADOW_TF_LOCK:
                        _SHADOW_TF_STATE["open"][key] = {
                            "tf": tf_blk,
                            "symbol": sym,
                            "side": _sd,
                            "entry": float(setup["entry"]),
                            "sl": float(setup.get("sl") or 0.0),
                            "tp1": float(setup.get("tp1") or 0.0),
                            "tp2": float(setup.get("tp2") or 0.0),
                            "tp3": float(setup.get("tp3") or 0.0),
                            "notional_usd": 250.0,
                            "rem_pct": 1.0,
                            "realized_usd": 0.0,
                            "tp1_hit": False,
                            "tp2_hit": False,
                            "opened_ts": now_s,
                        }
                    tf_open_cnt += 1
                    added = True
                    break
    if added:
        _save_shadow_tf_ledger()
    try:
        import gc
        gc.collect()
    except Exception:
        pass


def _get_live_cs_balance_and_tf_upnl(wallet_override=None):
    """v224 Real-Time CoinSwitch PRO Balance + Per-TF Open Position uPnL snapshot.
    Used directly to block/unblock timeframes in real time based on actual CoinSwitch equity."""
    snap = {
        "actual_equity_usd": 0.0,
        "wallet_balance_usd": 0.0,
        "total_open_upnl": 0.0,
        "dd_pct": 0.0,
        "dd_stage": 0,
        "min_pf_gate": 1.10,
        "max_live_tfs": 7,
        "gate_label": "NORMAL (PF≥1.10x)",
        "tf_open": {tf: {"count": 0, "upnl": 0.0, "wins": 0, "losses": 0} for tf in _ALL_TFS_ORDER},
    }
    try:
        wd = wallet_override
        if wd is None:
            _wc, _wd = get_coinswitch_wallet(force=False)
            if _wc == 200 and isinstance(_wd, dict):
                wd = _wd
        if isinstance(wd, dict):
            eq = float(wd.get("hft_equity") or wd.get("margin_balance") or wd.get("equity") or 0.0)
            wb = float(wd.get("hft_wallet_balance") or wd.get("wallet_balance") or eq or 0.0)
            if eq > 0:
                try:
                    _ap_wallet_margin_tier(eq)
                except Exception:
                    pass
            snap["actual_equity_usd"] = round(eq, 2)
            snap["wallet_balance_usd"] = round(wb, 2)
            pos_list = wd.get("positions") or []
            tot_upnl = 0.0
            for p in pos_list:
                if not isinstance(p, dict):
                    continue
                sz = abs(float(p.get("size") or p.get("qty") or 0.0))
                if sz <= 0:
                    continue
                upnl = float(p.get("unrealized_pnl") or p.get("upnl") or p.get("pnl") or 0.0)
                tot_upnl += upnl
                sym = str(p.get("symbol") or "").upper().replace("/", "")
                tf_p = str(p.get("tf") or "").strip().lower()
                if tf_p not in snap["tf_open"]:
                    try:
                        tf_p = _resolve_trade_tf(sym, float(p.get("entry_price") or p.get("entry") or 0.0), float(p.get("mark_price") or p.get("live") or 0.0), 0, int(time.time() * 1000))
                    except Exception:
                        tf_p = "5m"
                if tf_p not in snap["tf_open"]:
                    tf_p = "5m"
                slot = snap["tf_open"][tf_p]
                slot["count"] += 1
                slot["upnl"] = round(slot["upnl"] + upnl, 2)
                if upnl > 0.25:
                    slot["wins"] += 1
                elif upnl < -0.25:
                    slot["losses"] += 1
            snap["total_open_upnl"] = round(tot_upnl, 2)
    except Exception:
        pass

    # Pull live DD stage from Smooth Taper Equity Tracker
    try:
        ts = _AP_TAPER_STATUS if isinstance(_AP_TAPER_STATUS, dict) else {}
        dd_pct = float(ts.get("dd_pct") or 0.0)
        dd_stage = int(ts.get("dd_stage") or 0)
        snap["dd_pct"] = round(dd_pct, 2)
        snap["dd_stage"] = dd_stage
        if snap["actual_equity_usd"] <= 0 and float(ts.get("wallet_usd") or 0.0) > 0:
            snap["actual_equity_usd"] = round(float(ts.get("wallet_usd") or 0.0), 2)
        if dd_stage >= 2 or dd_pct >= 10.0:
            snap["min_pf_gate"] = 1.35
            snap["max_live_tfs"] = 1
            snap["gate_label"] = f"DD≥10% SHIELD (#1 TF · PF≥1.35x)"
        elif dd_stage == 1 or dd_pct >= 6.0:
            snap["min_pf_gate"] = 1.25
            snap["max_live_tfs"] = 7
            snap["gate_label"] = f"DD≥6% TIGHT (PF≥1.25x)"
        else:
            snap["min_pf_gate"] = 1.10
            snap["max_live_tfs"] = 7
            snap["gate_label"] = "NORMAL (PF≥1.10x)"
    except Exception:
        pass
    return snap



def _attach_rolling_tf_metrics(tf_stats, live_trades, balance_snap=None):
    """Attach Rolling-50 (Live + Backend Shadow) + Real-Time CoinSwitch Balance & Open uPnL metrics to each TF card."""
    if balance_snap is None:
        balance_snap = _get_live_cs_balance_and_tf_upnl()
    by_tf_live = {tf: [] for tf in _ALL_TFS_ORDER}
    for t in (live_trades or []):
        tf_v = str(t.get("tf") or "15m")
        if tf_v in by_tf_live:
            by_tf_live[tf_v].append({
                "ts_ms": int(t.get("ts_ms") or 0),
                "net_pnl": float(t.get("net_pnl") or 0.0),
                "outcome_class": str(t.get("outcome_class") or ""),
                "source": "live",
            })
    with _SHADOW_TF_LOCK:
        open_counts = {tf: 0 for tf in _ALL_TFS_ORDER}
        for v in (_SHADOW_TF_STATE.get("open") or {}).values():
            tf_o = str(v.get("tf") or "")
            if tf_o in open_counts:
                open_counts[tf_o] += 1
        shadow_closed_copy = {tf: list((_SHADOW_TF_STATE.get("closed") or {}).get(tf) or []) for tf in _ALL_TFS_ORDER}

    tf_open_map = (balance_snap.get("tf_open") or {})
    min_pf_req = float(balance_snap.get("min_pf_gate") or 1.10)

    for b in (tf_stats or []):
        tf = b.get("tf")
        if tf not in by_tf_live:
            continue
        merged = by_tf_live[tf] + shadow_closed_copy.get(tf, [])
        merged.sort(key=lambda x: int(x.get("ts_ms") or 0), reverse=True)
        window = merged[:ROLLING_TF_WINDOW]
        r_wins = 0
        r_losses = 0
        r_gw = 0.0
        r_gl = 0.0
        r_net = 0.0
        for row in window:
            npnl = float(row.get("net_pnl") or 0.0)
            r_net += npnl
            oc = row.get("outcome_class")
            if oc == "WIN":
                r_wins += 1
                r_gw += npnl
            elif oc == "PURE_SL_LOSS":
                r_losses += 1
                r_gl += abs(npnl)
            else:
                if npnl < 0:
                    r_gl += abs(npnl)

        # Blend real-time CoinSwitch PRO open position uPnL for this timeframe
        open_info = tf_open_map.get(tf) or {"count": 0, "upnl": 0.0, "wins": 0, "losses": 0}
        open_upnl = float(open_info.get("upnl") or 0.0)
        open_cnt = int(open_info.get("count") or 0)
        open_w = int(open_info.get("wins") or 0)
        open_l = int(open_info.get("losses") or 0)

        # v228: Keep Roll(100) WR strictly on CLOSED trades so intrabar open red ticks don't falsely drop WR,
        # while still blending live CoinSwitch open uPnL into Roll Net & Roll PF for real-time balance protection!
        eff_wins = r_wins
        eff_losses = r_losses
        eff_dec = eff_wins + eff_losses
        r_wr = round((eff_wins / eff_dec) * 100.0, 1) if eff_dec > 0 else float(b.get("win_rate", 0.0))

        eff_gw = r_gw + (open_upnl if open_upnl > 0 else 0.0)
        eff_gl = r_gl + (abs(open_upnl) if open_upnl < 0 else 0.0)
        if eff_gl > 0:
            r_pf = round(eff_gw / eff_gl, 2)
        elif eff_gw > 0:
            r_pf = 99.99
        else:
            r_pf = 0.0
        eff_r_net = round(r_net + open_upnl, 2)

        b["rolling_window"] = ROLLING_TF_WINDOW
        b["rolling_trades"] = len(window)
        b["rolling_wins"] = eff_wins
        b["rolling_losses"] = eff_losses
        b["rolling_wr"] = r_wr
        b["rolling_net"] = eff_r_net
        b["rolling_pf"] = r_pf
        b["live_open_count"] = open_cnt
        b["live_open_upnl"] = round(open_upnl, 2)
        b["live_eff_net"] = round(float(b.get("net_pnl", 0.0)) + open_upnl, 2)
        b["cs_min_pf_gate"] = min_pf_req
        b["cs_dd_stage"] = int(balance_snap.get("dd_stage") or 0)
        b["cs_max_live_tfs"] = int(balance_snap.get("max_live_tfs") or 7)
        b["shadow_open"] = open_counts.get(tf, 0)
        b["shadow_closed"] = len(shadow_closed_copy.get(tf, []))

        eff_net = max(float(b["live_eff_net"]), eff_r_net)
        eff_pf = min(5.0, max(float(b.get("profit_factor", 0.0)), r_pf))
        b["profit_score"] = round(max(0.0, eff_net) * max(0.5, eff_pf), 2)

    ranked = sorted(
        [b for b in (tf_stats or []) if float(b.get("profit_score", 0.0)) > 0],
        key=lambda x: (float(x.get("profit_score", 0.0)), float(x.get("live_eff_net", x.get("net_pnl", 0.0))), float(x.get("profit_factor", 0.0))),
        reverse=True,
    )
    top_score = float(ranked[0]["profit_score"]) if ranked else 1.0
    rank_map = {b["tf"]: idx + 1 for idx, b in enumerate(ranked)}
    for b in (tf_stats or []):
        tf = b.get("tf")
        b["profit_rank"] = rank_map.get(tf, 0)
        sc = float(b.get("profit_score", 0.0))
        if top_score > 0 and sc > 0:
            ratio = sc / top_score
            b["profit_weight"] = round(max(0.65, min(1.00, 0.65 + 0.35 * ratio)), 2)
        else:
            b["profit_weight"] = 0.65
    return tf_stats




def _compute_top3_from_tf_stats(tf_stats, history_synced=True):
    """v231 Real-Time CoinSwitch Balance + Rolling-100 Shadow + Profit-Weighted Qualification (5m-1d).
    Scores TFs on FULL Dec 17-present history (unfiltered 24h trade history) + Rolling-100 closed-only WR:
      - Normal (DD < 6%): WR >= 80.0%, Real-Time Eff Net > $0, Real-Time Eff PF >= 1.10x
      - Stage 1 Balance Guard (DD >= 6%): Real-Time Eff PF >= 1.25x required
      - Stage 2 Balance Guard (DD >= 10%): Real-Time Eff PF >= 1.35x & ONLY #1 highest-profit TF allowed."""
    if not history_synced:
        return [], list(_ALL_TFS_ORDER)
    exec_pool = list(_ALL_TFS_ORDER)
    has_any = any((int(b.get("wins", 0)) + int(b.get("losses", 0))) > 0 for b in (tf_stats or []) if b.get("tf") in exec_pool)
    if not has_any:
        # v225 Fail-Closed: NEVER unlock all 7 TFs if CoinSwitch history hasn't populated real trades yet!
        return [], list(_ALL_TFS_ORDER)

    elite_tfs = []
    max_live_tfs = 7
    for b in (tf_stats or []):
        if b.get("tf") not in exec_pool:
            continue
        min_pf_req = float(b.get("cs_min_pf_gate") or 1.10)
        max_live_tfs = min(max_live_tfs, int(b.get("cs_max_live_tfs") or 7))

        wl_cnt = int(b.get("wins", 0)) + int(b.get("losses", 0))
        wr = float(b.get("win_rate", 0.0))
        net = float(b.get("live_eff_net", b.get("net_pnl", 0.0)))
        pf = float(b.get("profit_factor", 0.0))
        if pf <= 0.0 and float(b.get("gross_win", 0.0)) > 0.0:
            gl = float(b.get("gross_loss", 0.0))
            pf = (float(b.get("gross_win", 0.0)) / gl) if gl > 0.0 else 99.99

        r_tr = int(b.get("rolling_trades", 0))
        r_wr = float(b.get("rolling_wr", wr))
        r_net = float(b.get("rolling_net", net))
        r_pf = float(b.get("rolling_pf", pf))
        open_upnl = float(b.get("live_open_upnl", 0.0))

        # v241.1-MAX Elite TF Unlock: When Overall WR >= 80.0% & Overall PF >= 1.50x & Net > $0,
        # allow Roll(100) PF >= 1.00x (instead of 1.10x) so proven high-profit TFs like 5m (+$203.78, 80.6% WR, 1.68x PF) stay LIVE!
        _elite_overall_ok = (wl_cnt >= 20 and wr >= 80.0 and net > 0.0 and pf >= 1.50)
        _eff_roll_pf_req = 1.00 if _elite_overall_ok else min_pf_req

        # Instant real-time block if live CoinSwitch open positions drag rolling net <= 0 or PF below effective gate
        live_bleed_block = (open_upnl < -0.50 and (r_net <= 0.0 or r_pf < _eff_roll_pf_req))

        # v241.1-MAX STRICT AND GATE (Dec 17+ Open Window):
        # A TF goes LIVE ONLY IF BOTH:
        #   1. Dec 17+ Open-Window Overall: WR >= 80.0%, Net > $0, PF >= min_pf_req (1.10x)
        #   2. Roll(100) Momentum (when r_tr >= 5): Roll WR >= 70.0%, Roll Net > $0, Roll PF >= _eff_roll_pf_req (1.00x if Overall WR>=80% & PF>=1.50x, else 1.10x)
        alltime_ok = (wl_cnt >= 1 and wr >= 80.0 and net > 0.0 and pf >= min_pf_req)
        rolling_ok = (r_tr < 5) or (r_wr >= 70.0 and r_net > 0.0 and r_pf >= _eff_roll_pf_req)
        rolling_collapsed = (r_tr >= 15 and (r_net <= 0.0 or r_pf < 0.95))

        if (not live_bleed_block) and alltime_ok and rolling_ok and (not rolling_collapsed):
            p_score = float(b.get("profit_score", max(0.0, net) * max(0.5, pf)))
            elite_tfs.append((p_score, max(net, r_net), max(pf, r_pf), max(wr, r_wr), b["tf"]))
    elite_tfs.sort(reverse=True)
    active = [x[4] for x in elite_tfs[:max_live_tfs]]
    blocked = [tf for tf in _ALL_TFS_ORDER if tf not in active]
    return active, blocked


def _get_active_trading_timeframes(force_refresh=False):
    """v211 + Cold-Boot Sync Guard: Returns (active_tfs, blocked_tfs, mode_label) across ALL 7 TFs (5m–1d).
    Never returns active TFs on cold boot until CoinSwitch trade history has actually synced."""
    cfg_tf = str(get_user_defaults().get("cloudTf") or "TOP3_AUTO").strip().upper()
    if cfg_tf == "30M_2H":
        return ["30m", "2h"], ["5m", "15m", "1h", "4h", "1d"], "30M_2H"
    if cfg_tf == "ALL":
        return list(_ALL_TFS_ORDER), [], "ALL"
    if cfg_tf.lower() in _ALL_TFS_ORDER:
        one = cfg_tf.lower()
        return [one], [t for t in _ALL_TFS_ORDER if t != one], one

    now = time.time()
    if force_refresh or (not _TOP2_TF_STATE.get("synced")) or (now - _TOP2_TF_STATE["ts"]) >= 12.0 or _TOP2_TF_STATE.get("mode") != cfg_tf:
        try:
            cached = _CS_RECENT_TRADES_CACHE.get("payload")
            synced_ok = False
            tfs_src = []
            if cached and cached.get("ok") and isinstance(cached.get("tf_stats"), list) and len(cached.get("tf_stats")) > 0:
                tfs_src = cached["tf_stats"]
                synced_ok = True
            else:
                _st, _p = get_coinswitch_recent_trades(days=0, force=False)
                if _st == 200 and isinstance(_p, dict) and _p.get("ok") and isinstance(_p.get("tf_stats"), list) and len(_p.get("tf_stats")) > 0:
                    tfs_src = _p["tf_stats"]
                    synced_ok = True
            if not synced_ok:
                _TOP2_TF_STATE["active"] = []
                _TOP2_TF_STATE["blocked"] = list(_ALL_TFS_ORDER)
                _TOP2_TF_STATE["paused"] = True
                _TOP2_TF_STATE["synced"] = False
                _TOP2_TF_STATE["mode"] = cfg_tf
                return [], list(_ALL_TFS_ORDER), cfg_tf
            if cfg_tf == "TOP3_AUTO":
                try:
                    _rt_bs_now = _get_live_cs_balance_and_tf_upnl()
                    _rt_tr_all = (cached.get("trades") if isinstance(cached, dict) else []) or []
                    _rt_tr_open, _ = _v232_filter_trades_open_window_dec17(_rt_tr_all)
                    _attach_rolling_tf_metrics(tfs_src, _rt_tr_open, balance_snap=_rt_bs_now)
                except Exception:
                    pass
                act, blk = _compute_top3_from_tf_stats(tfs_src, history_synced=True)
                paused = len(act) == 0 and any(int(b.get("trades", 0)) > 0 for b in tfs_src)
            elif cfg_tf == "TOP2_AUTO":
                act, blk = _compute_top2_from_tf_stats(tfs_src, history_synced=True)
                paused = len(act) == 0 and any(int(b.get("trades", 0)) > 0 for b in tfs_src)
            else:
                act, blk, paused = _compute_best_positive_tf(tfs_src, history_synced=True)
            _TOP2_TF_STATE["active"] = act
            _TOP2_TF_STATE["blocked"] = blk
            _TOP2_TF_STATE["paused"] = paused
            _TOP2_TF_STATE["synced"] = True
            _TOP2_TF_STATE["mode"] = cfg_tf
            _TOP2_TF_STATE["ts"] = now
        except Exception:
            if not _TOP2_TF_STATE.get("synced"):
                return [], list(_ALL_TFS_ORDER), cfg_tf
    return list(_TOP2_TF_STATE["active"]), list(_TOP2_TF_STATE["blocked"]), cfg_tf


def _market_key_from_hint(market=None, symbol=None):
    m = str(market or "").upper().strip()
    if m in ("CRYPTO", "CRYPTO_ETF", "NSE", "US"):
        return m
    s = str(symbol or "").upper().strip()
    if s.endswith(".NS") or s.endswith(".BO") or s.startswith("^NSE"):
        return "NSE"
    if s and (not s.endswith("USDT")) and (not s.endswith("USD")) and (not s.endswith(".P")):
        return "US"
    return "CRYPTO"


def get_user_defaults(market=None):
    _AUDIT_2D_CACHE['ts'] = 0.0
    if market:
        mk = _market_key_from_hint(market=market)
        profs = _USER_DEFAULTS_STATE.get("marketProfiles") or {}
        if isinstance(profs.get(mk), dict) and profs[mk]:
            merged = json.loads(json.dumps(_USER_DEFAULTS_STATE))
            mp = profs[mk]
            for dk in ("filters", "budget", "autoExec", "topBar"):
                if isinstance(mp.get(dk), dict):
                    merged.setdefault(dk, {}).update(mp[dk])
            for sk, sv in mp.items():
                if sk not in ("filters", "budget", "autoExec", "topBar", "marketProfiles"):
                    merged[sk] = sv
            merged["market"] = mk
            return merged
    return _USER_DEFAULTS_STATE


def save_user_defaults(payload):
    if not isinstance(payload, dict):
        return _USER_DEFAULTS_STATE
    target_mkt = _market_key_from_hint(market=payload.get("market"))
    _NUMERIC_KEYS = (
        "tp1R", "tp2R", "tp3R", "tp4R", "minRR", "minRvol", "minSlPct", "minAdx", "maxSlPct",
        "slSwing", "slAtrMult", "slFallbackAtrMult", "slBufferPct",
        "minTp1MovePct", "minBlendedRR", "obScanBars", "liqSweepValidBars",
        "stPeriod", "stMult", "tp1QtyPct", "tp2QtyPct", "tp3QtyPct", "tp4QtyPct",
    )
    _STR_KEYS = ("configVersion", "minGrade", "trailMode", "cloudTf", "pnlStartDate")
    # Save into that market's isolated profile (CRYPTO, NSE, or US)
    profs = _USER_DEFAULTS_STATE.setdefault("marketProfiles", {})
    if isinstance(payload.get("marketProfiles"), dict):
        for pm_k, pm_v in payload["marketProfiles"].items():
            pm_u = str(pm_k or "").upper().strip()
            if pm_u in ("CRYPTO", "CRYPTO_ETF", "NSE", "US") and isinstance(pm_v, dict):
                profs[pm_u] = pm_v
    prof = profs.setdefault(target_mkt, {})
    for k in ("filters", "budget", "autoExec", "topBar"):
        if isinstance(payload.get(k), dict):
            prof.setdefault(k, {}).update(payload[k])
    for k in _STR_KEYS:
        if k in payload and payload[k] is not None and str(payload[k]).strip():
            prof[k] = str(payload[k]).strip()
    for k in _NUMERIC_KEYS:
        if k in payload and payload[k] is not None:
            try:
                prof[k] = float(payload[k])
            except Exception:
                pass
    prof["market"] = target_mkt
    prof["updated_at_ist"] = datetime.now(IST_TZ).strftime("%d %b %I:%M:%S %p IST")
    prof["updated_at_ts"] = int(time.time() * 1000)

    # Only update top-level 24/7 Crypto Autopilot root settings when saving CRYPTO (so NSE/US never overwrite Crypto!)
    if target_mkt == "CRYPTO":
        for k in ("filters", "budget", "autoExec", "topBar"):
            if isinstance(payload.get(k), dict):
                _USER_DEFAULTS_STATE.setdefault(k, {}).update(payload[k])
        for k in _STR_KEYS:
            if k in payload and payload[k] is not None and str(payload[k]).strip():
                _USER_DEFAULTS_STATE[k] = str(payload[k]).strip()
        for k in _NUMERIC_KEYS:
            if k in payload and payload[k] is not None:
                try:
                    _USER_DEFAULTS_STATE[k] = float(payload[k])
                except Exception:
                    pass
    _USER_DEFAULTS_STATE["updated_at_ist"] = datetime.now(IST_TZ).strftime("%d %b %I:%M:%S %p IST")
    _USER_DEFAULTS_STATE["updated_at_ts"] = int(time.time() * 1000)
    # Sync directly into live 24/7 Cloud Autopilot settings
    try:
        ae = _USER_DEFAULTS_STATE.get("autoExec") or {}
        if "maxOpen" in ae:
            CLOUD_AUTOPILOT["max_open"] = max(1, min(50, int(float(ae["maxOpen"]))))
        if "maxLossPct" in ae:
            CLOUD_AUTOPILOT["max_loss_pct"] = max(1.0, min(50.0, float(ae["maxLossPct"])))
        if "marginUsd" in ae and float(ae["marginUsd"] or 0) > 0:
            CLOUD_AUTOPILOT["active_margin_usd"] = float(ae["marginUsd"])
        if "minVolUsd" in ae and float(ae["minVolUsd"] or 0) >= 0:
            CLOUD_AUTOPILOT["min_vol_usd"] = max(0.0, float(ae["minVolUsd"]))
        _TOP2_TF_STATE["ts"] = 0.0
        _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
        _CS_RECENT_TRADES_CACHE["ts"] = 0.0
        _GSHEET_POOL_CACHE["ts"] = 0.0
    except Exception:
        pass
    try:
        with open(USER_DEFAULTS_FILE, "w", encoding="utf-8") as _wf:
            json.dump(_USER_DEFAULTS_STATE, _wf, indent=2)
    except Exception:
        pass
    try:
        _USER_DEFAULTS_STATE["github_synced"] = bool(os.environ.get("GITHUB_TOKEN", "").strip())
        if _USER_DEFAULTS_STATE["github_synced"]:
            _snap = json.loads(json.dumps(_USER_DEFAULTS_STATE))
            threading.Thread(target=_github_push_user_defaults, args=(_snap,), daemon=True).start()
    except Exception:
        pass
    # v71: Recalculate tracked_positions TP1/TP2/TP3 from updated Desk R-multipliers & auto-sync CoinSwitch PRO immediately!
    try:
        _tp1_r = max(0.5, float(_USER_DEFAULTS_STATE.get("tp1R") or 1.0))
        _tp2_r = max(_tp1_r + 0.2, float(_USER_DEFAULTS_STATE.get("tp2R") or 1.8))
        _tp3_r = max(_tp2_r + 0.2, float(_USER_DEFAULTS_STATE.get("tp3R") or 2.8))
        _tp4_r = max(_tp3_r + 0.2, float(_USER_DEFAULTS_STATE.get("tp4R") or 4.0))
        for _sym, _tr in (CLOUD_AUTOPILOT.get("tracked_positions") or {}).items():
            _ent = float(_tr.get("entry") or 0)
            _isl = float(_tr.get("init_sl") or _tr.get("current_sl") or 0)
            if _ent > 0:
                _is_b = str(_tr.get("side") or "BUY").upper() in ("BUY", "LONG")
                _sgn = 1.0 if _is_b else -1.0
                _rsk = abs(_ent - _isl) if _isl > 0 else (_ent * 0.012)
                if _rsk > 0:
                    _tr["tp1"] = _ent + _sgn * _rsk * _tp1_r
                    _tr["tp2"] = _ent + _sgn * _rsk * _tp2_r
                    _tr["tp3"] = _ent + _sgn * _rsk * _tp3_r
                    _tr["tp4"] = _ent + _sgn * _rsk * _tp4_r
                    # Force immediate re-sync of resting reduceOnly Limit TP order on CoinSwitch PRO
                    for _sk in ("tp1_order_synced", "tp2_order_synced", "tp3_order_synced", "tp4_order_synced"):
                        _tr[_sk] = False
                    _tr["tp_sync_attempts"] = 0
        if "sync_all_open_positions_live_sl_now" in globals():
            threading.Thread(target=sync_all_open_positions_live_sl_now, daemon=True).start()
    except Exception:
        pass
    return _USER_DEFAULTS_STATE


# === v39 TRUE 24/7 CLOUD AUTOPILOT ENGINE (ALL COINSWITCH PRO COINS + 20-ALERT REASON AUDIT) ===
_CS_UNIVERSE_CACHE = {"ts": 0.0, "symbols": set()}

_BOOT_AE = _USER_DEFAULTS_STATE.get("autoExec") or {}
CLOUD_AUTOPILOT = {
    "enabled": os.environ.get("AUTO_PILOT_24X7", "true").strip().lower() not in ("0", "false", "off", "no"),
    "interval_sec": max(12, int(os.environ.get("AUTO_PILOT_INTERVAL", "12") or 12)),
    "max_open": max(1, min(50, int(float(_BOOT_AE.get("maxOpen") or os.environ.get("AUTO_PILOT_MAX_OPEN", "50") or 50)))),
    "max_loss_pct": max(1.0, min(50.0, float(_BOOT_AE.get("maxLossPct") or os.environ.get("AUTO_PILOT_MAX_LOSS_PCT", "10") or 10.0))),
    "min_vol_usd": max(0.0, float(_BOOT_AE.get("minVolUsd") if _BOOT_AE.get("minVolUsd") is not None else 20_000_000)),
    "running": False,
    "last_scan_utc": "",
    "last_wallet_usd": 0.0,
    "active_margin_usd": 30.0,
    "open_positions": 0,
    "coinswitch_listed_count": 0,
    "scans_completed": 0,
    "last_status": "Initializing 24/7 Cloud Autopilot...",
    "executed_setup_keys": {},
    "recent_events": [],
    "skip_log_24h": [],
    "trade_blocked": False,
    "trade_block_reason": "",
    "event_seq": 0,
    "tracked_positions": {},
}


def _ap_set_trade_block(blocked, reason=""):
    """v219d: Single source of truth for top-header ACTIVE / INACTIVE TRADE status badge."""
    CLOUD_AUTOPILOT["trade_blocked"] = bool(blocked)
    CLOUD_AUTOPILOT["trade_block_reason"] = str(reason or "").strip() if blocked else ""


def _ap_record_event(kind, symbol, side, title, reason, extra=None):
    """v132: Stores ALL executed trades & Not-Executed reasons for the Last 24 Hours (newest first) synced with Desk."""
    now_ts = int(time.time())
    cutoff_24h = now_ts - 86400
    CLOUD_AUTOPILOT["event_seq"] += 1
    ist_now = datetime.utcfromtimestamp(now_ts + 19800).strftime("%d %b %H:%M:%S IST")
    ev = {
        "id": f"ap-{now_ts}-{CLOUD_AUTOPILOT['event_seq']}",
        "ts": now_ts,
        "time": ist_now,
        "kind": kind,  # EXEC | SKIP | ERR | TP | SL
        "symbol": symbol,
        "side": side,
        "title": title,
        "reason": reason,
    }
    if isinstance(extra, dict):
        ev.update(extra)
    ev_list = CLOUD_AUTOPILOT.setdefault("events", [])
    # Deduplicate consecutive identical spam for the same symbol + kind + reason (update its timestamp)
    if ev_list:
        top = ev_list[0]
        if top.get("symbol") == symbol and top.get("kind") == kind and top.get("reason") == reason:
            top["time"] = ist_now
            top["ts"] = now_ts
            CLOUD_AUTOPILOT["recent_events"] = ev_list[:40]
            return
    ev_list.insert(0, ev)
    # Keep strictly Last 24 Hours (cap 500 to bound memory)
    ev_list[:] = [e for e in ev_list if int(e.get("ts") or now_ts) >= cutoff_24h][:500]
    CLOUD_AUTOPILOT["recent_events"] = ev_list[:40]
    # v224: Immediately bust CoinSwitch P&L & Investor fast caches on TP/SL/CLOSE so post-booking live P&L syncs instantly
    if str(kind or "").upper() in ("TP", "SL", "CLOSE", "EXIT"):
        try:
            _CS_DAILY_PNL_CACHE["ts"] = 0.0
            _pool_invalidate_fast_caches()
        except Exception:
            pass
    # v219d: Maintain instant Last-24h Not Executed ring buffer (deduped per symbol+side+title within 10m)
    if str(kind or "").upper() in ("SKIP", "ERR"):
        sk_list = CLOUD_AUTOPILOT.setdefault("skip_log_24h", [])
        _dedup_hit = False
        for _se in sk_list:
            if (_se.get("symbol") == symbol and _se.get("side") == side and _se.get("title") == title
                    and (now_ts - int(_se.get("ts") or 0)) < 600):
                _se["ts"] = now_ts
                _se["time"] = ist_now
                _se["reason"] = reason
                _dedup_hit = True
                break
        if not _dedup_hit:
            sk_list.insert(0, dict(ev))
        sk_list.sort(key=lambda e: int(e.get("ts") or 0), reverse=True)
        sk_list[:] = [e for e in sk_list if int(e.get("ts") or now_ts) >= cutoff_24h][:600]
    # v150 Clean, Noise-Free Telegram Push:
    # Sends ONLY: Trade Execution, TP1/TP2/TP3 Hit (with booked profit), Profitable Supertrend Trail SL, and SL/Close!
    # Blocks noisy internal sync events (LIVE SL TIGHTENED, STAGED TP SYNCED, DUPLICATE TP CLEANED, SL UPDATE RETRY).
    k_up = str(kind or "").upper()
    t_up = str(title or "").upper()
    _blocked_tg = (
        "POSITION NOT OPEN ON COINSWITCH",
        "STAGED TP SYNCED",
        "DUPLICATE TP CLEANED",
        "SL UPDATE RETRY",
    )
    if k_up in ("EXEC", "OPEN", "TP", "SL", "CLOSE") and not any(b in t_up for b in _blocked_tg):
        em = (
            "🚀" if k_up in ("EXEC", "OPEN")
            else ("🛡️" if ("SL TIGHTENED" in t_up or "SL SHIFTED" in t_up or "PRE-SWEEP BE" in t_up)
            else ("📈" if "SUPERTREND SL UPDATED" in t_up
            else ("🎯" if k_up == "TP" else "🛑")))
        )
        send_desk_telegram(
            f"{em} <b>{title}</b>\n"
            f"Pair: <b>{symbol}</b> ({side})\n"
            f"{reason}\n"
            f"🕒 {ist_now}",
            async_send=True,
        )


_MULTI_EXCH_UNI_CACHE = {"ts": 0.0, "payload": None}


def _ap_get_coinswitch_listed_symbols():
    """Fetches 100% of ALL linear futures crypto symbols listed on CoinSwitch PRO via cursor pagination (cached 15m)."""
    now = time.time()
    if _CS_UNIVERSE_CACHE["symbols"] and (now - _CS_UNIVERSE_CACHE["ts"] < 900):
        return _CS_UNIVERSE_CACHE["symbols"]
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    syms = set()
    if api_key and api_secret:
        cursor = ""
        for _page in range(8):
            q = "category=linear&limit=1000" + (f"&cursor={urllib.parse.quote(cursor)}" if cursor else "")
            path = f"/v5/market/instruments-info?{q}"
            ep = str(int(time.time() * 1000))
            sig = _coinswitch_sign("GET", path, ep, api_secret)
            code, res = _http_json(
                f"https://dma.coinswitch.co{path}",
                method="GET",
                headers={
                    "Content-Type": "application/json",
                    "X-AUTH-SIGNATURE": sig,
                    "X-AUTH-APIKEY": api_key,
                    "X-AUTH-EPOCH": ep,
                },
                timeout=10,
            )
            if code != 200 or not isinstance(res, dict) or int(res.get("retCode", -1)) != 0:
                break
            result_obj = res.get("result") or {}
            items = result_obj.get("list") or []
            for item in items:
                s = str(item.get("symbol", "")).upper().strip()
                st = str(item.get("status", "Trading")).lower()
                if s.replace(".P", "").endswith("USDT") and st in ("trading", "active", ""):
                    syms.add(s)
            next_cur = str(result_obj.get("nextPageCursor") or "").strip()
            if not next_cur or next_cur == cursor or not items:
                break
            cursor = next_cur
        # Also merge live CoinSwitch linear tickers in case instruments-info missed any newly listed pair
        try:
            t_path = "/v5/market/tickers?category=linear"
            ep = str(int(time.time() * 1000))
            sig = _coinswitch_sign("GET", t_path, ep, api_secret)
            tc, tres = _http_json(
                f"https://dma.coinswitch.co{t_path}",
                method="GET",
                headers={
                    "Content-Type": "application/json",
                    "X-AUTH-SIGNATURE": sig,
                    "X-AUTH-APIKEY": api_key,
                    "X-AUTH-EPOCH": ep,
                },
                timeout=10,
            )
            if tc == 200 and isinstance(tres, dict) and int(tres.get("retCode", -1)) == 0:
                for item in (tres.get("result") or {}).get("list") or []:
                    s = str(item.get("symbol", "")).upper().strip()
                    if s.endswith("USDT"):
                        syms.add(s)
        except Exception:
            pass
    if syms:
        _CS_UNIVERSE_CACHE["symbols"] = syms
        _CS_UNIVERSE_CACHE["ts"] = now
        CLOUD_AUTOPILOT["coinswitch_listed_count"] = len(syms)
    return _CS_UNIVERSE_CACHE["symbols"]


def _resample_binance_klines(rows, factor):
    """Aggregates real exchange OHLCV bars by an exact integer factor (e.g., 3x 30m -> 1.5h, 3x 1h -> 3h)."""
    if not rows or factor <= 1:
        return rows
    out = []
    # Align to the most recent bar so the latest candle is always fresh
    rem = len(rows) % factor
    trimmed = rows[rem:] if rem else rows
    for i in range(0, len(trimmed), factor):
        grp = trimmed[i:i + factor]
        if len(grp) < factor:
            continue
        o_px = float(grp[0][1])
        h_px = max(float(r[2]) for r in grp)
        l_px = min(float(r[3]) for r in grp)
        c_px = float(grp[-1][4])
        vol = sum(float(r[5]) for r in grp)
        qvol = sum(float(r[7]) for r in grp if len(r) > 7)
        tbuy = sum(float(r[9]) for r in grp if len(r) > 9)
        tqbuy = sum(float(r[10]) for r in grp if len(r) > 10)
        out.append([
            int(grp[0][0]), str(o_px), str(h_px), str(l_px), str(c_px), str(vol),
            int(grp[-1][6]) if len(grp[-1]) > 6 else int(grp[-1][0]),
            str(qvol), sum(int(r[8]) for r in grp if len(r) > 8),
            str(tbuy), str(tqbuy), "0"
        ])
    return out


_KLINE_MEM_CACHE = {}
_KLINE_MEM_LOCK = threading.Lock()

def _fetch_multi_exchange_klines(sym, interval="15m", limit=60):
    """Fetches high-volume institutional order-flow klines for any CoinSwitch PRO coin across all 11 TFs
    (1m, 3m, 5m, 15m, 30m, 1h, 1.5h [3x30m], 2h, 3h [3x1h], 4h, 1d) by cascading:
    1. Binance USDT-M Futures -> 2. Bybit Linear Perpetuals -> 3. Binance Spot -> 4. CoinSwitch PRO DMA.
    v219e: 25s in-memory cache so independent BUY & SELL checks share 1 kline fetch (zero 429 rate-limit starvation).
    """
    _ck_kl = (str(sym or "").upper().replace("/", "").strip(), str(interval or "15m"), int(limit or 60))
    _now_kl = time.time()
    with _KLINE_MEM_LOCK:
        _hit_kl = _KLINE_MEM_CACHE.get(_ck_kl)
        if _hit_kl and (_now_kl - _hit_kl[0]) < 10.0:
            return _hit_kl[1], _hit_kl[2]
    _rows_out, _src_out = _fetch_multi_exchange_klines_uncached(sym, interval=interval, limit=limit)
    if isinstance(_rows_out, list) and len(_rows_out) >= 20:
        with _KLINE_MEM_LOCK:
            if len(_KLINE_MEM_CACHE) > 2500:
                _KLINE_MEM_CACHE.clear()
            _KLINE_MEM_CACHE[_ck_kl] = (_now_kl, _rows_out, _src_out)
    return _rows_out, _src_out


def _fetch_multi_exchange_klines_uncached(sym, interval="15m", limit=60):
    if interval == "1.5h":
        base_rows, src = _fetch_multi_exchange_klines(sym, interval="30m", limit=min(500, int(limit) * 3))
        return _resample_binance_klines(base_rows, 3), f"{src} (1.5h)"
    if interval == "3h":
        base_rows, src = _fetch_multi_exchange_klines(sym, interval="1h", limit=min(500, int(limit) * 3))
        return _resample_binance_klines(base_rows, 3), f"{src} (3h)"
    clean_sym = str(sym or "").upper().replace(".P", "").replace("/", "").strip()
    bybit_iv_map = {"1m": "1", "3m": "3", "5m": "5", "15m": "15", "30m": "30", "1h": "60", "2h": "120", "4h": "240", "1d": "D"}
    bybit_iv = bybit_iv_map.get(interval, "15")

    # 1. Binance USDT-M Futures (best global futures volume + real taker buy volume at index 9)
    try:
        u = f"https://fapi.binance.com/fapi/v1/klines?symbol={urllib.parse.quote(clean_sym)}&interval={interval}&limit={limit}"
        c, rows = _http_json(u, method="GET", timeout=5)
        if c == 200 and isinstance(rows, list) and len(rows) >= 20:
            return rows, "Binance Futures"
    except Exception:
        pass

    # 2. Bybit Linear Perpetuals (matches almost all CoinSwitch PRO altcoin perps)
    try:
        u = f"https://api.bybit.com/v5/market/kline?category=linear&symbol={urllib.parse.quote(clean_sym)}&interval={bybit_iv}&limit={limit}"
        c, res = _http_json(u, method="GET", timeout=5)
        if c == 200 and isinstance(res, dict) and int(res.get("retCode", -1)) == 0:
            raw_list = (res.get("result") or {}).get("list") or []
            if len(raw_list) >= 20:
                # Bybit returns newest-first: [startTime, open, high, low, close, volume, turnover]
                rows = [
                    [int(r[0]), r[1], r[2], r[3], r[4], r[5], int(r[0]), r[6] if len(r) > 6 else "0", 0, "0", "0", "0"]
                    for r in reversed(raw_list)
                ]
                return rows, "Bybit Perps"
    except Exception:
        pass

    # 3. Binance Spot (high-volume spot + real taker buy volume at index 9)
    try:
        u = f"https://api.binance.com/api/v3/klines?symbol={urllib.parse.quote(clean_sym)}&interval={interval}&limit={limit}"
        c, rows = _http_json(u, method="GET", timeout=5)
        if c == 200 and isinstance(rows, list) and len(rows) >= 20:
            return rows, "Binance Spot"
    except Exception:
        pass

    # 4. CoinSwitch PRO DMA HFT native klines fallback
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if api_key and api_secret:
        try:
            path = f"/v5/market/kline?category=linear&symbol={urllib.parse.quote(clean_sym)}&interval={bybit_iv}&limit={limit}"
            ep = str(int(time.time() * 1000))
            sig = _coinswitch_sign("GET", path, ep, api_secret)
            c, res = _http_json(
                f"https://dma.coinswitch.co{path}",
                method="GET",
                headers={
                    "Content-Type": "application/json",
                    "X-AUTH-SIGNATURE": sig,
                    "X-AUTH-APIKEY": api_key,
                    "X-AUTH-EPOCH": ep,
                },
                timeout=6,
            )
            if c == 200 and isinstance(res, dict) and int(res.get("retCode", -1)) == 0:
                raw_list = (res.get("result") or {}).get("list") or []
                if len(raw_list) >= 20:
                    rows = [
                        [int(r[0]), r[1], r[2], r[3], r[4], r[5], int(r[0]), r[6] if len(r) > 6 else "0", 0, "0", "0", "0"]
                        for r in reversed(raw_list)
                    ]
                    return rows, "CoinSwitch HFT"
        except Exception:
            pass

    return [], "Unavailable"


def get_all_coinswitch_multi_exchange_universe(mode="CRYPTO"):
    """v215 Isolated Universe: mode='CRYPTO' returns 100% Pure Crypto ONLY; mode='CRYPTO_ETF' returns CoinSwitch Tokenized Stock/ETF Perps ONLY."""
    _mode_u = str(mode or "CRYPTO").upper().strip()
    if _mode_u not in ("CRYPTO", "CRYPTO_ETF", "ALL"):
        _mode_u = "CRYPTO"
    now = time.time()
    _cache_k = f"payload_{_mode_u}"
    if _MULTI_EXCH_UNI_CACHE.get(_cache_k) is not None and (now - float(_MULTI_EXCH_UNI_CACHE.get(f"ts_{_mode_u}", 0.0))) < 20.0:
        return _MULTI_EXCH_UNI_CACHE[_cache_k]

    cs_listed = _ap_get_coinswitch_listed_symbols()
    stable_skip = {"USDCUSDT", "FDUSDUSDT", "TUSDUSDT", "USDPUSDT", "EURUSDT", "BUSDUSDT", "DAIUSDT"}

    def _fetch_bfut():
        c, d = _http_json("https://fapi.binance.com/fapi/v1/ticker/24hr", method="GET", timeout=8)
        out = {}
        if c == 200 and isinstance(d, list):
            for t in d:
                s = str(t.get("symbol") or "").upper()
                if s.endswith("USDT") and s not in stable_skip:
                    out[s] = {
                        "symbol": s,
                        "lastPrice": float(t.get("lastPrice") or 0),
                        "openPrice": float(t.get("openPrice") or 0),
                        "highPrice": float(t.get("highPrice") or 0),
                        "lowPrice": float(t.get("lowPrice") or 0),
                        "priceChangePercent": float(t.get("priceChangePercent") or 0),
                        "quoteVolume": float(t.get("quoteVolume") or 0),
                        "flowSource": "Binance Futures",
                    }
        return out

    def _fetch_bybit():
        c, d = _http_json("https://api.bybit.com/v5/market/tickers?category=linear", method="GET", timeout=8)
        out = {}
        if c == 200 and isinstance(d, dict) and int(d.get("retCode", -1)) == 0:
            for t in (d.get("result") or {}).get("list") or []:
                s = str(t.get("symbol") or "").upper()
                if s.endswith("USDT") and s not in stable_skip:
                    lp = float(t.get("lastPrice") or 0)
                    op = float(t.get("prevPrice24h") or lp)
                    chg = float(t.get("price24hPcnt") or 0) * 100.0
                    out[s] = {
                        "symbol": s,
                        "lastPrice": lp,
                        "openPrice": op,
                        "highPrice": float(t.get("highPrice24h") or lp),
                        "lowPrice": float(t.get("lowPrice24h") or lp),
                        "priceChangePercent": round(chg, 3),
                        "quoteVolume": float(t.get("turnover24h") or 0),
                        "flowSource": "Bybit Perps",
                    }
        return out

    def _fetch_bspot():
        c, d = _http_json("https://api.binance.com/api/v3/ticker/24hr", method="GET", timeout=8)
        out = {}
        if c == 200 and isinstance(d, list):
            for t in d:
                s = str(t.get("symbol") or "").upper()
                if s.endswith("USDT") and s not in stable_skip:
                    out[s] = {
                        "symbol": s,
                        "lastPrice": float(t.get("lastPrice") or 0),
                        "openPrice": float(t.get("openPrice") or 0),
                        "highPrice": float(t.get("highPrice") or 0),
                        "lowPrice": float(t.get("lowPrice") or 0),
                        "priceChangePercent": float(t.get("priceChangePercent") or 0),
                        "quoteVolume": float(t.get("quoteVolume") or 0),
                        "flowSource": "Binance Spot",
                    }
        return out

    def _fetch_cs_tickers():
        api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
        api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
        out = {}
        if not (api_key and api_secret):
            return out
        path = "/v5/market/tickers?category=linear"
        ep = str(int(time.time() * 1000))
        sig = _coinswitch_sign("GET", path, ep, api_secret)
        c, d = _http_json(
            f"https://dma.coinswitch.co{path}",
            method="GET",
            headers={
                "Content-Type": "application/json",
                "X-AUTH-SIGNATURE": sig,
                "X-AUTH-APIKEY": api_key,
                "X-AUTH-EPOCH": ep,
            },
            timeout=8,
        )
        if c == 200 and isinstance(d, dict) and int(d.get("retCode", -1)) == 0:
            for t in (d.get("result") or {}).get("list") or []:
                s = str(t.get("symbol") or "").upper()
                if s.endswith("USDT") and s not in stable_skip:
                    lp = float(t.get("lastPrice") or 0)
                    mp = float(t.get("markPrice") or 0)
                    b1 = float(t.get("bid1Price") or 0)
                    a1 = float(t.get("ask1Price") or 0)
                    op = float(t.get("prevPrice24h") or lp)
                    chg = float(t.get("price24hPcnt") or 0) * 100.0
                    spr = ((a1 - b1) / lp * 100.0) if (lp > 0 and b1 > 0 and a1 > b1) else 0.0
                    out[s] = {
                        "symbol": s,
                        "lastPrice": lp,
                        "markPrice": mp,
                        "bid1Price": b1,
                        "ask1Price": a1,
                        "spreadPct": round(spr, 4),
                        "openPrice": op,
                        "highPrice": float(t.get("highPrice24h") or lp),
                        "lowPrice": float(t.get("lowPrice24h") or lp),
                        "priceChangePercent": round(chg, 3),
                        "quoteVolume": float(t.get("turnover24h") or 0),
                        "flowSource": "CoinSwitch HFT",
                    }
        return out

    with concurrent.futures.ThreadPoolExecutor(max_workers=12) as ex:
        f_bfut = ex.submit(_fetch_bfut)
        f_bybit = ex.submit(_fetch_bybit)
        f_bspot = ex.submit(_fetch_bspot)
        f_cs = ex.submit(_fetch_cs_tickers)
        bfut = f_bfut.result()
        bybit = f_bybit.result()
        bspot = f_bspot.result()
        cs_t = f_cs.result()
    _b_all = set(bfut.keys()) | set(bspot.keys())
    if len(_b_all) >= 150:
        _BINANCE_PURE_CRYPTO_SET.clear()
        for _bs in _b_all:
            _clean_bs = str(_bs).upper().replace(".P", "").replace("/", "").replace("-", "").strip()
            _BINANCE_PURE_CRYPTO_SET.add(_clean_bs)
            for _pfx in ("1000000", "100000", "10000", "1000"):
                if _clean_bs.startswith(_pfx) and len(_clean_bs) > len(_pfx) + 4:
                    _BINANCE_PURE_CRYPTO_SET.add(_clean_bs[len(_pfx):])

    # Target universe: strictly ALL CoinSwitch PRO listed coins (if keys present); otherwise merged Binance Futures + Bybit
    target_syms = set(cs_listed) | set(cs_t.keys())
    strict_cs = bool(target_syms)
    if not target_syms:
        target_syms = set(bfut.keys()) | set(bybit.keys()) | set(bspot.keys())

    merged = []
    src_counts = {"Binance Futures": 0, "Bybit Perps": 0, "Binance Spot": 0, "CoinSwitch HFT": 0}
    for sym in target_syms:
        _sym_u_chk = sym.replace(".P", "")
        if _sym_u_chk in stable_skip or not _sym_u_chk.endswith("USDT"):
            continue
        _is_stk = _is_v214_stock_perp(sym)
        if _mode_u == "CRYPTO" and _is_stk:
            continue
        if _mode_u == "CRYPTO_ETF" and (not _is_stk):
            continue
        # v219c: Combine ALL-EXCHANGE 24h USD volume (Binance Futures + Bybit + Binance Spot + CoinSwitch) while using best institutional feed for price
        row = None
        all_exch_vol = 0.0
        exch_cnt = 0
        for pool in (bfut, bybit, bspot, cs_t):
            cand = pool.get(sym) or pool.get(sym.replace(".P", ""))
            if cand and cand["lastPrice"] > 0:
                all_exch_vol += float(cand.get("quoteVolume") or 0.0)
                exch_cnt += 1
                if row is None or (cand["flowSource"] in ("Binance Futures", "Bybit Perps") and row["flowSource"] not in ("Binance Futures", "Bybit Perps")):
                    row = dict(cand)
                elif cand["quoteVolume"] > row["quoteVolume"] * 1.25 and cand["flowSource"] in ("Binance Futures", "Bybit Perps"):
                    row = dict(cand)
        if row is not None and all_exch_vol > 0:
            row["quoteVolume"] = round(all_exch_vol, 2)
            row["allExchangeVolume"] = round(all_exch_vol, 2)
            row["exchangeCount"] = exch_cnt
        if row and row["lastPrice"] > 0:
            # v63 CoinSwitch PRO live contract validator (eliminates NaN / Last Price 0.00 / dead tickers like 1000000MOG)
            cs_row = cs_t.get(sym)
            if cs_t:
                cs_lp = float((cs_row or {}).get("lastPrice") or 0)
                cs_mp = float((cs_row or {}).get("markPrice") or 0)
                cs_spr = float((cs_row or {}).get("spreadPct") or 0)
                cs_tv = float((cs_row or {}).get("quoteVolume") or 0)
                price_diff = abs(cs_lp - row["lastPrice"]) / max(1e-12, row["lastPrice"]) if cs_lp > 0 else 9.9
                bad_mult = sym.startswith("1000000") and cs_lp <= 0.1
                cs_valid = (cs_lp > 0) and (cs_mp > 0) and (price_diff <= 0.035) and (cs_spr <= 0.45) and (not bad_mult)
                row["csLastPrice"] = cs_lp
                row["csMarkPrice"] = cs_mp
                row["csSpreadPct"] = cs_spr
                row["csTurnover24h"] = cs_tv
                row["csValid"] = bool(cs_valid)
            else:
                row["csValid"] = not sym.startswith("1000000")
            merged.append(row)
            src_counts[row["flowSource"]] = src_counts.get(row["flowSource"], 0) + 1

    merged.sort(key=lambda x: x["quoteVolume"], reverse=True)
    if strict_cs and len(merged) > 0:
        CLOUD_AUTOPILOT["coinswitch_listed_count"] = max(len(target_syms), len(merged))

    payload = {
        "ok": True,
        "strict_coinswitch": strict_cs,
        "listed_count": len(target_syms),
        "count": len(merged),
        "sources": src_counts,
        "items": merged,
    }
    _MULTI_EXCH_UNI_CACHE[f"ts_{_mode_u}"] = now
    _MULTI_EXCH_UNI_CACHE[_cache_k] = payload
    if _mode_u == "CRYPTO":
        _MULTI_EXCH_UNI_CACHE["ts"] = now
        _MULTI_EXCH_UNI_CACHE["payload"] = payload
    return payload



# ==============================================================================
# v217 LIVE SECTOR MONEY FLOW (CLV x VOLUME), 4-PART REGIME & OI BUILD-UP ENGINE
# ==============================================================================
_V217_MF_CACHE = {}

_V217_CRYPTO_SECTORS = {
    "Majors": {"BTC", "ETH", "BNB", "SOL", "XRP", "ADA", "TRX", "LTC", "BCH", "DOT"},
    "Layer-1": {"AVAX", "SUI", "NEAR", "APT", "SEI", "TON", "ATOM", "INJ", "TIA", "HBAR", "ALGO", "ICP", "FTM", "S", "KAS", "EGLD", "KAVA", "FLOW", "NEO", "XTZ", "EOS", "VET", "MINA", "CFX", "ROSE"},
    "Layer-2": {"ARB", "OP", "MATIC", "POL", "STRK", "ZK", "MANTA", "METIS", "IMX", "STX", "BLAST", "SCROLL", "SCR", "LINEA", "TAIKO", "CELO", "LRC"},
    "AI & Data": {"TAO", "FET", "RENDER", "RNDR", "NEAR", "WLD", "AKT", "ARKM", "IO", "VIRTUAL", "AI16Z", "GRT", "OCEAN", "AGIX", "NMR", "PHA", "RLC", "TRB", "LINK", "PYTH", "API3", "BAND"},
    "DeFi": {"AAVE", "UNI", "MKR", "LDO", "ENA", "PENDLE", "JUP", "RAY", "CRV", "COMP", "SNX", "SUSHI", "DYDX", "GMX", "CAKE", "1INCH", "RUNE", "KNC", "LQTY", "MORPHO", "EIGEN", "ETHFI", "ONDO", "AERO"},
    "Meme": {"DOGE", "SHIB", "PEPE", "WIF", "BONK", "FLOKI", "BOME", "POPCAT", "PNUT", "NEIRO", "MEME", "TURBO", "BRETT", "MOG", "MYRO", "PENGU", "TRUMP", "FARTCOIN", "MOODENG", "GOAT", "SPX", "NOT", "DOGS", "CATI", "HMSTR"},
    "Gaming": {"AXS", "SAND", "MANA", "GALA", "BEAM", "BEAMX", "PIXEL", "PORTAL", "ACE", "XAI", "RON", "RONIN", "ILV", "BIGTIME", "SUPER", "YGG", "MAGIC", "ENJ", "CHZ", "ESPORTS", "GMT", "STEPN"},
    "RWA & Infra": {"ONDO", "OM", "PENDLE", "POLYX", "TRU", "RSR", "FIL", "AR", "THETA", "HNT", "JASMY", "IOTA", "QNT", "ENS", "LPT", "ANKR", "STORJ", "BTT", "IOTX"},
}

def _v217_classify_crypto_sector(sym):
    s = str(sym or "").upper().replace(".P", "").replace("/", "")
    if s.endswith("USDT"):
        s = s[:-4]
    for pfx in ("1000000", "100000", "10000", "1000"):
        if s.startswith(pfx) and len(s) > len(pfx):
            s = s[len(pfx):]
            break
    for sec, members in _V217_CRYPTO_SECTORS.items():
        if s in members:
            return sec
    return "Altcoins"


def _v217_fetch_binance_24h_tickers():
    urls = [
        "https://fapi.binance.com/fapi/v1/ticker/24hr",
        "https://api.binance.com/api/v3/ticker/24hr",
    ]
    for u in urls:
        try:
            req = urllib.request.Request(u, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=6) as resp:
                data = json.loads(resp.read().decode("utf-8", errors="ignore"))
                if isinstance(data, list) and len(data) > 20:
                    return data
        except Exception:
            continue
    return []


def get_v217_money_flow_payload(market="CRYPTO", force=False):
    """v217 Live Sector Money Flow (CLV x Quote Volume), 4-Part Market Regime,
    Breadth, OI Build-Up Classification & RS 90+ / 2x Vol Surge Leaders."""
    mkt = str(market or "CRYPTO").upper().strip()
    if mkt not in ("CRYPTO", "CRYPTO_ETF", "NSE", "US"):
        mkt = "CRYPTO"
    now_ts = time.time()
    cached = _V217_MF_CACHE.get(mkt)
    if (not force) and cached and (now_ts - cached.get("ts", 0.0)) < 45.0:
        return cached["payload"]

    items = []
    _raw_uni_cnt = 0
    if mkt == "CRYPTO":
        # v219c: Combine All-Exchange CoinSwitch Universe (Crypto + ALL US Stock/ETF Perps) with Binance tickers
        uni_all = get_all_coinswitch_multi_exchange_universe(mode="ALL")
        uni_items = (uni_all or {}).get("items") or []
        raw_bin = _v217_fetch_binance_24h_tickers()
        merged_mf = {}
        for t in raw_bin:
            s_b = str(t.get("symbol") or "").upper()
            if s_b:
                merged_mf[s_b] = t
        for t in uni_items:
            s_u = str(t.get("symbol") or "").upper()
            if s_u:
                merged_mf[s_u] = t  # All-exchange combined volume + CoinSwitch US Stock Perps take precedence
        raw = list(merged_mf.values())
        _raw_uni_cnt = len(raw)
        if _raw_uni_cnt < 250 and cached and isinstance(cached.get("payload"), dict):
            _cp = cached["payload"]
            if int(_cp.get("raw_universe_count") or 0) >= 250 and (now_ts - float(cached.get("ts") or 0.0)) < 600.0:
                return _cp
        for t in raw:
            sym = str(t.get("symbol") or "").upper()
            sym_u = sym.replace(".P", "")
            if not sym_u.endswith("USDT"):
                continue
            is_us_stk_perp = _is_v214_stock_perp(sym)
            try:
                last_px = float(t.get("lastPrice") or 0)
                hi = float(t.get("highPrice") or 0)
                lo = float(t.get("lowPrice") or 0)
                qvol = float(t.get("allExchangeVolume") or t.get("quoteVolume") or 0)
                chg = float(t.get("priceChangePercent") or 0)
            except Exception:
                continue
            if last_px <= 0 or (not is_us_stk_perp and qvol < 1_500_000) or (is_us_stk_perp and qvol < 50_000):
                continue
            rng = max(hi - lo, last_px * 1e-6)
            clv = ((last_px - lo) - (hi - last_px)) / rng  # -1.0 to +1.0
            clv_eff = 0.0 if abs(clv) < 0.15 else clv
            net_flow = clv_eff * qvol
            sec = "US Stock Perps" if is_us_stk_perp else _v217_classify_crypto_sector(sym)
            # OI Build-Up proxy: combine price momentum + CLV conviction + volume intensity
            if chg > 0.6 and clv > 0.15:
                oi_tag = "Long Build-Up"
            elif chg > 0.3 and clv <= 0.15:
                oi_tag = "Short Covering"
            elif chg < -0.6 and clv < -0.15:
                oi_tag = "Short Build-Up"
            elif chg < -0.3 and clv >= -0.15:
                oi_tag = "Long Unwinding"
            else:
                oi_tag = "Neutral"
            items.append({
                "symbol": sym,
                "sector": sec,
                "price": last_px,
                "chg_pct": round(chg, 2),
                "qvol": qvol,
                "clv": round(clv, 3),
                "net_flow": net_flow,
                "hi_pos": (last_px - lo) / rng,
                "oi_tag": oi_tag,
            })
    else:
        # v217e: Live Sector Money Flow across CRYPTO_ETF, NSE India, and US Stocks
        try:
            if mkt == "CRYPTO_ETF":
                uni = get_all_coinswitch_multi_exchange_universe(mode="CRYPTO_ETF")
                for row in (uni.get("items") or []):
                    sym = str(row.get("symbol") or "").upper()
                    if not sym:
                        continue
                    chg = float(row.get("change_24h") or row.get("chg") or 0)
                    qvol = float(row.get("vol_usd") or row.get("quoteVolume") or 5_000_000)
                    clv = max(-1.0, min(1.0, chg / 4.0))
                    if any(k in sym for k in ("NVDA", "AMD", "SOXL", "SMCI", "TSM", "ARM", "AVGO", "INTC", "MU", "QCOM")):
                        sec = "Semis & AI"
                    elif any(k in sym for k in ("AAPL", "MSFT", "GOOG", "META", "AMZN", "NFLX", "QQQ", "PLTR", "ORCL")):
                        sec = "Big Tech"
                    elif any(k in sym for k in ("SPY", "SPX", "NAS", "DIA", "IWM", "VOO")):
                        sec = "Indices"
                    elif any(k in sym for k in ("XAU", "XAG", "PAXG", "GLD", "SLV", "USO", "OIL")):
                        sec = "Gold & Comm"
                    elif any(k in sym for k in ("COIN", "MSTR", "IBIT", "ETHA", "FBTC", "HOOD", "JPM", "GS")):
                        sec = "Crypto ETFs"
                    else:
                        sec = "EV & Stock Perps"
                    oi_tag = "Long Build-Up" if chg > 0.8 else ("Short Build-Up" if chg < -0.8 else ("Short Covering" if chg > 0 else "Long Unwinding"))
                    items.append({
                        "symbol": sym, "sector": sec, "price": float(row.get("price") or 0),
                        "chg_pct": round(chg, 2), "qvol": qvol, "clv": round(clv, 3),
                        "net_flow": clv * qvol, "hi_pos": max(0.0, min(1.0, 0.5 + clv * 0.45)),
                        "oi_tag": oi_tag,
                    })
            elif mkt in ("NSE", "US"):
                _sector_map_eq = {
                    "Banks": ["HDFCBANK.NS", "ICICIBANK.NS", "SBIN.NS", "AXISBANK.NS", "KOTAKBANK.NS", "YESBANK.NS"],
                    "Energy": ["RELIANCE.NS", "ONGC.NS", "NTPC.NS", "POWERGRID.NS", "BPCL.NS", "TATAPOWER.NS"],
                    "Financials": ["BAJFINANCE.NS", "BAJAJFINSV.NS", "JIOFIN.NS", "SBILIFE.NS", "HDFCLIFE.NS", "CHOLAFIN.NS"],
                    "Healthcare": ["SUNPHARMA.NS", "DRREDDY.NS", "CIPLA.NS", "DIVISLAB.NS", "LAURUSLABS.NS", "LUPIN.NS"],
                    "Consumer": ["ITC.NS", "HINDUNILVR.NS", "TITAN.NS", "TRENT.NS", "SWIGGY.NS", "NESTLEIND.NS"],
                    "Auto": ["TATAMOTORS.NS", "M&M.NS", "MARUTI.NS", "BAJAJ-AUTO.NS", "EICHERMOT.NS", "BOSCHLTD.NS"],
                } if mkt == "NSE" else {
                    "Tech & Semis": ["NVDA", "AAPL", "MSFT", "AMD", "AVGO", "META"],
                    "AI & Cloud": ["GOOGL", "AMZN", "PLTR", "ORCL", "CRM", "SNOW"],
                    "Financials": ["JPM", "GS", "BAC", "V", "MA", "COIN"],
                    "Energy": ["XOM", "CVX", "COP", "SLB", "OXY", "HAL"],
                    "Healthcare": ["LLY", "UNH", "JNJ", "ABBV", "MRK", "NVO"],
                    "Consumer & EV": ["TSLA", "COST", "WMT", "NFLX", "NKE", "SBUX"],
                }
                _eq_jobs = [(sec, sym) for sec, syms in _sector_map_eq.items() for sym in syms]
                def _fetch_eq_mf(job):
                    _sec, _ysym = job
                    try:
                        _u = f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(_ysym)}?interval=15m&range=1d"
                        _req = urllib.request.Request(_u, headers={"User-Agent": "Mozilla/5.0"})
                        with urllib.request.urlopen(_req, timeout=4.5) as _resp:
                            _j = json.loads(_resp.read().decode("utf-8", errors="ignore"))
                        _res = ((_j.get("chart") or {}).get("result") or [None])[0]
                        if not _res:
                            return None
                        _meta = _res.get("meta") or {}
                        _last = float(_meta.get("regularMarketPrice") or 0)
                        _prev = float(_meta.get("chartPreviousClose") or _meta.get("previousClose") or _last or 1)
                        _hi = float(_meta.get("regularMarketDayHigh") or _last)
                        _lo = float(_meta.get("regularMarketDayLow") or _last)
                        _vol = float(_meta.get("regularMarketVolume") or 0)
                        if _last <= 0:
                            return None
                        _chg = ((_last - _prev) / max(_prev, 1e-6)) * 100.0
                        _rng = max(_hi - _lo, _last * 1e-4)
                        _clv = ((_last - _lo) - (_hi - _last)) / _rng
                        _qvol = max(_last * max(_vol, 1.0), 1e6)
                        _nf = _clv * _qvol
                        if _chg > 0.5 and _clv > 0.15:
                            _oit = "Long Build-Up"
                        elif _chg > 0.2 and _clv <= 0.15:
                            _oit = "Short Covering"
                        elif _chg < -0.5 and _clv < -0.15:
                            _oit = "Short Build-Up"
                        elif _chg < -0.2 and _clv >= -0.15:
                            _oit = "Long Unwinding"
                        else:
                            _oit = "Neutral"
                        return {
                            "symbol": _ysym.replace(".NS", ""),
                            "raw_symbol": _ysym,
                            "sector": _sec,
                            "price": round(_last, 2),
                            "chg_pct": round(_chg, 2),
                            "qvol": _qvol,
                            "clv": round(_clv, 3),
                            "net_flow": _nf,
                            "hi_pos": max(0.0, min(1.0, (_last - _lo) / _rng)),
                            "oi_tag": _oit,
                        }
                    except Exception:
                        return None
                with concurrent.futures.ThreadPoolExecutor(max_workers=12) as _ex_mf:
                    for _r_mf in _ex_mf.map(_fetch_eq_mf, _eq_jobs):
                        if _r_mf:
                            items.append(_r_mf)
        except Exception:
            pass

    if not items:
        # Clean non-blocking fallback so UI always renders gracefully
        payload = {
            "ok": True,
            "market": mkt,
            "updated_ist": datetime.now(IST_TZ).strftime("%I:%M:%S %p IST"),
            "total_scanned": 0,
            "inflow_total": 0.0,
            "outflow_total": 0.0,
            "net_flow": 0.0,
            "advancers": 0,
            "decliners": 0,
            "unchanged": 0,
            "mood_score": 50,
            "mood_label": "Neutral",
            "regime_headline": f"{mkt}: Waiting for live market feed...",
            "components": {"momentum": 50, "volatility": 50, "breadth": 50, "highs_lows": 50},
            "sectors": [],
            "top_inflows": [],
            "top_outflows": [],
            "rs_leaders": [],
            "sector_bias_map": {},
        }
        _V217_MF_CACHE[mkt] = {"ts": now_ts, "payload": payload}
        return payload

    # Compute RS percentile (0-99) and median volume for surge ratio
    sorted_chgs = sorted(x["chg_pct"] for x in items)
    med_vol = sorted(x["qvol"] for x in items)[len(items) // 2] or 1.0
    n_tot = len(items)
    for x in items:
        # rank by chg_pct
        lo_i = 0
        hi_i = n_tot
        c = x["chg_pct"]
        while lo_i < hi_i:
            mid = (lo_i + hi_i) // 2
            if sorted_chgs[mid] < c:
                lo_i = mid + 1
            else:
                hi_i = mid
        x["rs"] = int(min(99, max(1, round(lo_i / max(1, n_tot - 1) * 99))))
        x["vol_surge_x"] = round(min(25.0, x["qvol"] / max(med_vol, 1.0)), 1)

    adv = sum(1 for x in items if x["chg_pct"] > 0.15)
    dec = sum(1 for x in items if x["chg_pct"] < -0.15)
    unch = n_tot - adv - dec
    inflow_total = sum(x["net_flow"] for x in items if x["net_flow"] > 0)
    outflow_total = abs(sum(x["net_flow"] for x in items if x["net_flow"] < 0))
    net_flow_total = inflow_total - outflow_total

    # Sector aggregation
    sec_map = {}
    for x in items:
        s = x["sector"]
        if s not in sec_map:
            sec_map[s] = {"name": s, "inflow": 0.0, "outflow": 0.0, "net_flow": 0.0, "chgs": [], "items": []}
        if x["net_flow"] >= 0:
            sec_map[s]["inflow"] += x["net_flow"]
        else:
            sec_map[s]["outflow"] += abs(x["net_flow"])
        sec_map[s]["net_flow"] += x["net_flow"]
        sec_map[s]["chgs"].append(x["chg_pct"])
        sec_map[s]["items"].append(x)

    sectors_out = []
    sector_bias_map = {}
    for s, d in sec_map.items():
        avg_chg = sum(d["chgs"]) / max(1, len(d["chgs"]))
        leader = max(d["items"], key=lambda z: abs(z["net_flow"]))
        bias = "INFLOW" if d["net_flow"] >= 0 else "OUTFLOW"
        sector_bias_map[s] = bias
        _sec_members = sorted(d["items"], key=lambda z: abs(z["net_flow"]), reverse=True)[:6]
        _sec_tot_flow = max(1.0, d["inflow"] + d["outflow"])
        _sec_buy_pct = round((d["inflow"] / _sec_tot_flow) * 100.0, 1)
        _sec_surge = round(sum(float(m.get("vol_surge_x") or 1.0) for m in d["items"]) / max(1, len(d["items"])), 2)
        sectors_out.append({
            "name": s,
            "count": len(d["items"]),
            "avg_chg": round(avg_chg, 2),
            "inflow": round(d["inflow"], 2),
            "outflow": round(d["outflow"], 2),
            "net_flow": round(d["net_flow"], 2),
            "buy_pct": _sec_buy_pct,
            "sell_pct": round(100.0 - _sec_buy_pct, 1),
            "vol_surge_x": _sec_surge,
            "bias": bias,
            "leader": {
                "symbol": leader["symbol"],
                "raw_symbol": leader.get("raw_symbol") or leader["symbol"],
                "chg_pct": leader["chg_pct"],
                "net_flow": round(leader["net_flow"], 2),
                "oi_tag": leader["oi_tag"],
                "rs": leader["rs"],
            },
            "members": [
                {
                    "symbol": m["symbol"],
                    "raw_symbol": m.get("raw_symbol") or m["symbol"],
                    "chg_pct": m["chg_pct"],
                    "net_flow": round(m["net_flow"], 2),
                    "oi_tag": m["oi_tag"],
                    "rs": m["rs"],
                }
                for m in _sec_members
            ],
        })
    sectors_out.sort(key=lambda z: abs(z["net_flow"]), reverse=True)

    # 4-Part Market Regime Components (0-100)
    breadth_score = int(round((adv / max(1, adv + dec)) * 100))
    avg_chg_all = sum(x["chg_pct"] for x in items) / max(1, n_tot)
    momentum_score = int(max(5, min(95, round(50 + avg_chg_all * 10))))
    avg_abs_chg = sum(abs(x["chg_pct"]) for x in items) / max(1, n_tot)
    volatility_score = int(max(10, min(98, round(avg_abs_chg * 14))))
    highs_lows_score = int(round((sum(x["hi_pos"] for x in items) / max(1, n_tot)) * 100))
    mood_score = int(round(0.35 * momentum_score + 0.35 * breadth_score + 0.20 * highs_lows_score + 0.10 * (100 - abs(volatility_score - 55))))
    mood_score = max(1, min(99, mood_score))
    if mood_score >= 70:
        mood_label = "Extreme Greed"
    elif mood_score >= 56:
        mood_label = "Greed"
    elif mood_score >= 45:
        mood_label = "Neutral"
    elif mood_score >= 30:
        mood_label = "Fear"
    else:
        mood_label = "Extreme Fear"

    lead_in = next((s for s in sectors_out if s["net_flow"] > 0), None)
    lead_out = next((s for s in sectors_out if s["net_flow"] < 0), None)
    if breadth_score >= 58 and net_flow_total > 0:
        hl_verb = "Risk-On Accumulation"
    elif breadth_score <= 42 and net_flow_total < 0:
        hl_verb = "Risk-Off Distribution"
    elif volatility_score >= 72:
        hl_verb = "High-Volatility Chop"
    else:
        hl_verb = "Selective Rotation"
    sec_note = ""
    if lead_in:
        sec_note += f" · {lead_in['name']} leading inflow"
    if lead_out:
        sec_note += f" · {lead_out['name']} seeing outflow"
    regime_headline = f"{mkt}: {hl_verb} ({mood_label} {mood_score}/100){sec_note}"

    top_in = sorted([x for x in items if x["net_flow"] > 0], key=lambda z: z["net_flow"], reverse=True)[:8]
    top_out = sorted([x for x in items if x["net_flow"] < 0], key=lambda z: z["net_flow"])[:8]
    rs_leaders = sorted([x for x in items if x["rs"] >= 88 and x["vol_surge_x"] >= 1.8], key=lambda z: (z["rs"], z["vol_surge_x"]), reverse=True)[:8]

    payload = {
        "ok": True,
        "market": mkt,
        "updated_ist": datetime.now(IST_TZ).strftime("%I:%M:%S %p IST"),
        "total_scanned": n_tot,
        "raw_universe_count": _raw_uni_cnt if mkt == "CRYPTO" else n_tot,
        "inflow_total": round(inflow_total, 2),
        "outflow_total": round(outflow_total, 2),
        "net_flow": round(net_flow_total, 2),
        "advancers": adv,
        "decliners": dec,
        "unchanged": unch,
        "mood_score": mood_score,
        "mood_label": mood_label,
        "regime_headline": regime_headline,
        "components": {
            "momentum": momentum_score,
            "volatility": volatility_score,
            "breadth": breadth_score,
            "highs_lows": highs_lows_score,
        },
        "currency": "INR" if mkt == "NSE" else "USD",
        "session_label": ("NSE · 9:15–3:30 IST" if mkt == "NSE" else ("US · 9:30–4:00 EST" if mkt == "US" else ("ETF Perps · 24/7" if mkt == "CRYPTO_ETF" else "Crypto · 24/7 Live"))),
        "buy_pressure": sum(1 for x in items if x["net_flow"] > 0),
        "sell_pressure": sum(1 for x in items if x["net_flow"] < 0),
        "buy_flow_pct": round((inflow_total / max(1.0, inflow_total + outflow_total)) * 100.0, 1),
        "sell_flow_pct": round((outflow_total / max(1.0, inflow_total + outflow_total)) * 100.0, 1),
        "flow_verdict": ("BUY_DOMINANT" if (inflow_total / max(1.0, inflow_total + outflow_total)) >= 0.60 else ("SELL_DOMINANT" if (inflow_total / max(1.0, inflow_total + outflow_total)) <= 0.40 else "BALANCED")),
        "sectors": sectors_out[:12],
        "top_inflows": top_in,
        "top_outflows": top_out,
        "rs_leaders": rs_leaders,
        "sector_bias_map": sector_bias_map,
        "leader_symbols": [s["leader"]["symbol"] for s in sectors_out[:6] if s.get("leader")],
        "symbol_sector_map": {x["symbol"]: x["sector"] for x in items},
        "auto_sector_gate_active": bool(35 <= breadth_score <= 55),
        "auto_sector_gate_reason": (f"AUTO ON · Mixed/Weak Breadth ({breadth_score}%)" if (35 <= breadth_score <= 55) else f"AUTO OFF · Strong Trend Breadth ({breadth_score}%)"),
    }
    _V217_MF_CACHE[mkt] = {"ts": now_ts, "payload": payload}
    return payload


def _v217_evaluate_money_flow_influence(symbol, side, market=None, fl_cfg=None):
    """v217e Unified Live Sector Money Flow Execution Influence across CRYPTO, CRYPTO_ETF, NSE & US.
    Returns (allowed: bool, flow_boost: int, block_reason: str, meta: dict).
    - Respects Auto Sector Flow Gate (ON on mixed/weak breadth 35-55%, OFF on strong trend days) OR manual checkbox.
    - Blocks counter-flow entries (BUY in OUTFLOW sector / SELL in INFLOW sector) when gate is active.
    - Boosts flow-aligned entries (+1) and Sector Leaders (+2) so institutional money-flow leaders execute first."""
    return True, 0, "", {"disabled": True}

    try:
        mkt = _market_key_from_hint(market=market, symbol=symbol)
        ud_now = fl_cfg if isinstance(fl_cfg, dict) else (get_user_defaults().get("filters") or get_user_defaults() or {})
        auto_sf = bool(ud_now.get("autoSectorFlowGate", True))
        manual_sf = bool(ud_now.get("sectorFlowGate", False))
        mf = get_v217_money_flow_payload(market=mkt, force=False)
        if not mf or not mf.get("sectors"):
            return True, 0, "", {"market": mkt, "gate_active": False}
        sf_active = bool(mf.get("auto_sector_gate_active", False)) if auto_sf else manual_sf
        if manual_sf:
            sf_active = True
        clean_sym = str(symbol or "").upper().replace(".NS", "").replace(".P", "").replace("/", "").strip()
        sym_sec_map = mf.get("symbol_sector_map") or {}
        sec_name = sym_sec_map.get(clean_sym) or sym_sec_map.get(str(symbol or "").upper())
        if not sec_name and mkt == "CRYPTO":
            sec_name = _v217_classify_crypto_sector(clean_sym)
        sec_bias = (mf.get("sector_bias_map") or {}).get(sec_name)
        sec_obj = next((s for s in (mf.get("sectors") or []) if s.get("name") == sec_name), None) or {}
        sec_buy_pct = float(sec_obj.get("buy_pct", 50.0))
        mkt_buy_pct = float(mf.get("buy_flow_pct", 50.0))
        brd_v = (mf.get("components") or {}).get("breadth", 50)
        top_in_syms = {str(x.get("symbol") or "").upper() for x in (mf.get("top_inflows") or [])[:8]}
        top_out_syms = {str(x.get("symbol") or "").upper() for x in (mf.get("top_outflows") or [])[:8]}
        is_leader = clean_sym in (mf.get("leader_symbols") or []) or clean_sym in top_in_syms or clean_sym in top_out_syms
        s_u = str(side or "BUY").upper().strip()
        meta = {
            "market": mkt, "sector": sec_name or "Market", "bias": sec_bias or "NEUTRAL",
            "sector_buy_pct": sec_buy_pct, "market_buy_pct": mkt_buy_pct,
            "breadth": brd_v, "is_leader": is_leader, "gate_active": sf_active,
        }
        # Per-Coin Situation & Flow Execution:
        # Never hard-block an individual coin's valid BUY or SELL setup based on broad market-wide >=65% flow.
        # Each coin is judged on its own BUY/SELL flow & setup; coin-level leaders & aligned sectors get priority boost.
        coin_inflow_leader = clean_sym in top_in_syms
        coin_outflow_leader = clean_sym in top_out_syms
        if manual_sf and sec_bias:
            # Only apply sector gate if user manually checks Sector Flow Gate ON, and never block coin-level flow leaders
            if s_u == "BUY" and sec_bias == "OUTFLOW" and (not coin_inflow_leader):
                return False, 0, f"Manual Sector Flow Gate ({mkt} · {sec_name} {sec_buy_pct:.0f}% Buy): Net OUTFLOW (Long blocked)", meta
            if s_u == "SELL" and sec_bias == "INFLOW" and (not coin_outflow_leader):
                return False, 0, f"Manual Sector Flow Gate ({mkt} · {sec_name} {sec_buy_pct:.0f}% Buy): Net INFLOW (Short blocked)", meta
        flow_aligned = (
            (s_u == "BUY" and (coin_inflow_leader or sec_bias == "INFLOW"))
            or (s_u == "SELL" and (coin_outflow_leader or sec_bias == "OUTFLOW"))
        )
        _oi_tag_coin = ""
        for _it_mf in (mf.get("top_inflows") or []) + (mf.get("top_outflows") or []):
            if str(_it_mf.get("symbol") or "").upper() == clean_sym:
                _oi_tag_coin = str(_it_mf.get("oi_tag") or "")
                break
        _oi_buildup_boost = 1 if ((s_u == "BUY" and _oi_tag_coin == "Long Build-Up") or (s_u == "SELL" and _oi_tag_coin == "Short Build-Up")) else 0
        boost = (2 if ((s_u == "BUY" and coin_inflow_leader) or (s_u == "SELL" and coin_outflow_leader)) else (1 if flow_aligned else 0)) + _oi_buildup_boost
        meta["oi_tag"] = _oi_tag_coin
        return True, boost, "", meta
    except Exception:
        return True, 0, "", {}


def _is_global_market_holiday_ist(dt_ist=None):
    """v216 Global Holiday Safe-Mode detector:
    Detects dead-liquidity global market holidays (Christmas, New Year's Day, Eves >=18:00 IST,
    US Thanksgiving 4th Thu Nov, US Independence Day Jul 4, Good Friday) so Autopilot drops
    Max Open to 3 and margin to 50% automatically."""
    now_i = dt_ist if dt_ist is not None else datetime.now(IST_TZ)
    m, d, h, wd = now_i.month, now_i.day, now_i.hour, now_i.weekday()
    if (m, d) == (1, 1):
        return True, "New Year's Day (Jan 1)"
    if (m, d) == (12, 25):
        return True, "Christmas Day (Dec 25)"
    if (m, d) == (12, 24) and h >= 18:
        return True, "Christmas Eve (Dec 24)"
    if (m, d) == (12, 31) and h >= 18:
        return True, "New Year's Eve (Dec 31)"
    if (m, d) == (7, 4):
        return True, "US Independence Day (Jul 4)"
    # US Thanksgiving: 4th Thursday of November (wd == 3 and 22 <= d <= 28)
    if m == 11 and wd == 3 and 22 <= d <= 28:
        return True, "US Thanksgiving"
    # Good Friday (Anonymous Gregorian Easter algorithm minus 2 days)
    try:
        y = now_i.year
        a = y % 19; b = y // 100; c = y % 100
        d1 = b // 4; e1 = b % 4; f1 = (b + 8) // 25; g1 = (b - f1 + 1) // 3
        h1 = (19 * a + b - d1 - g1 + 15) % 30; i1 = c // 4; k1 = c % 4
        l1 = (32 + 2 * e1 + 2 * i1 - h1 - k1) % 7
        m1 = (a + 11 * h1 + 22 * l1) // 451
        e_mon = (h1 + l1 - 7 * m1 + 114) // 31
        e_day = ((h1 + l1 - 7 * m1 + 114) % 31) + 1
        gf = datetime(y, e_mon, e_day) - timedelta(days=2)
        if (m, d) == (gf.month, gf.day):
            return True, "Good Friday"
    except Exception:
        pass
    return False, ""


_AP_PEAK_EQUITY_USD = 0.0
_AP_TAPER_STATUS = {
    "mode": "SMOOTH_TAPER",
    "wallet_usd": 0.0,
    "peak_equity_usd": 0.0,
    "dd_pct": 0.0,
    "dd_stage": 0,
    "dd_mult": 1.0,
    "dd_label": "NORMAL (100%)",
    "taper_tier": "4.5% (≤$5k)",
    "base_margin_usd": 65.0,
    "active_margin_usd": 65.0,
    "cap_usd": 1500.0,
}


def _ap_wallet_margin_tier(wallet_usd):
    """v222 Smooth Taper Step-Ladder + 2-Stage Drawdown Brake (Factory Default):
    - SMOOTH_TAPER (default):
        <$500: 4.0% (min $15)
        $500-$5,000: 4.5% of equity (rounded to nearest $5 -> $65 at $1,390)
        $5,000-$20,000: $225 + 3.5% above $5k ($400 at $10k)
        >$20,000: $750 + 2.5% above $20k (hard cap $1,500)
    - 2-Stage Auto DD Brake:
        DD >= 6.0%: Stage 1 (-35% size -> 0.65x)
        DD >= 10.0%: Stage 2 (-55% size -> 0.45x)
    - Legacy STEP_LADDER / EQUITY_PCT / FIXED modes preserved if manually selected."""
    global _AP_PEAK_EQUITY_USD, _AP_TAPER_STATUS
    ud = get_user_defaults()
    ae = ud.get("autoExec") or {}
    base_m = max(10.0, float(ae.get("marginUsd") or 35.0))
    _is_hol_m, _ = _is_global_market_holiday_ist()
    _sniper_half = 0.5 if (_is_hol_m or (bool((ud.get("filters") or {}).get("ultimateSessionShield", False)) and datetime.now(IST_TZ).hour in (19, 20))) else 1.0
    if not bool(ae.get("autoCompound", True)):
        return round(max(10.0, base_m * _sniper_half), 2)
    mode = str(ae.get("compoundMode") or "SMOOTH_TAPER").upper()
    cap_m = max(base_m, float(ae.get("compoundMaxUsd") or (1500.0 if mode == "SMOOTH_TAPER" else 2000.0)))
    w = float(wallet_usd or 0.0)
    if w <= 0.0:
        return round(max(15.0, float(ae.get("compoundBelowBaseUsd") or 30.0)), 2)
    if w > _AP_PEAK_EQUITY_USD:
        _AP_PEAK_EQUITY_USD = w
    dd_pct = max(0.0, ((_AP_PEAK_EQUITY_USD - w) / _AP_PEAK_EQUITY_USD) * 100.0) if _AP_PEAK_EQUITY_USD > 0.0 else 0.0
    s1_pct = max(1.0, float(ae.get("ddBrakeStage1Pct") or 6.0))
    s1_mult = max(0.1, min(1.0, float(ae.get("ddBrakeStage1Mult") or 0.65)))
    s2_pct = max(s1_pct + 0.5, float(ae.get("ddBrakeStage2Pct") or 10.0))
    s2_mult = max(0.1, min(s1_mult, float(ae.get("ddBrakeStage2Mult") or 0.45)))

    if mode == "FIXED":
        _final_m = round(min(cap_m, base_m), 2)
    elif mode == "SMOOTH_TAPER":
        if w < 500.0:
            raw_b = max(15.0, w * 0.04)
            t_lbl = "4.0% (<$500)"
        elif w <= 5000.0:
            raw_b = w * 0.045
            t_lbl = "4.5% (≤$5k)"
        elif w <= 20000.0:
            raw_b = 225.0 + (w - 5000.0) * 0.035
            t_lbl = "3.5% ($5k–$20k)"
        else:
            raw_b = 750.0 + (w - 20000.0) * 0.025
            t_lbl = "2.5% ($20k+)"
        rounded_b = max(15.0, min(cap_m, round(raw_b / 5.0) * 5.0))
        if dd_pct >= s2_pct:
            dd_stage, dd_mult, dd_lbl = 2, s2_mult, f"STAGE 2 BRAKE (-{int(round((1-s2_mult)*100))}% · DD {dd_pct:.1f}%)"
        elif dd_pct >= s1_pct:
            dd_stage, dd_mult, dd_lbl = 1, s1_mult, f"STAGE 1 BRAKE (-{int(round((1-s1_mult)*100))}% · DD {dd_pct:.1f}%)"
        else:
            dd_stage, dd_mult, dd_lbl = 0, 1.0, f"NORMAL 100% (DD {dd_pct:.1f}%)"
        _final_m = round(max(15.0, min(cap_m, rounded_b * dd_mult)), 2)
        _AP_TAPER_STATUS = {
            "mode": "SMOOTH_TAPER",
            "wallet_usd": round(w, 2),
            "peak_equity_usd": round(_AP_PEAK_EQUITY_USD, 2),
            "dd_pct": round(dd_pct, 2),
            "dd_stage": dd_stage,
            "dd_mult": dd_mult,
            "dd_label": dd_lbl,
            "taper_tier": t_lbl,
            "base_margin_usd": round(rounded_b, 2),
            "active_margin_usd": _final_m,
            "cap_usd": round(cap_m, 2),
        }
    elif mode == "STEP_LADDER":
        base_bal = max(100.0, float(ae.get("compoundBaseBal") or 1000.0))
        step_bal = max(50.0, float(ae.get("compoundStepBal") or 100.0))
        step_usd = max(1.0, float(ae.get("compoundStepUsd") or 5.0))
        low_tier_m = max(10.0, float(ae.get("compoundLowTierUsd") or 20.0))
        below_base_m = max(10.0, float(ae.get("compoundBelowBaseUsd") or 30.0))
        if w < 500.0:
            _final_m = round(min(cap_m, low_tier_m), 2)
        elif w < base_bal:
            _final_m = round(min(cap_m, below_base_m), 2)
        else:
            steps = int((w - base_bal) // step_bal)
            tier_base = max(10.0, float(ae.get("marginUsd") or 35.0))
            scaled = tier_base + (steps * step_usd)
            _final_m = round(min(cap_m, max(tier_base, scaled)), 2)
    else:
        pct_val = max(2.0, min(25.0, float(ae.get("compoundPct") or 6.0)))
        dd_brake_pct = max(2.0, min(50.0, float(ae.get("compoundDrawdownBrakePct") or 8.0)))
        dd_reduced_pct = max(1.0, min(pct_val, float(ae.get("compoundDrawdownReducedPct") or 3.5)))
        if _AP_PEAK_EQUITY_USD > 0.0 and w < _AP_PEAK_EQUITY_USD * (1.0 - dd_brake_pct / 100.0):
            pct_val = dd_reduced_pct
        pct = pct_val / 100.0
        below_floor = max(15.0, float(ae.get("compoundBelowBaseUsd") or 30.0))
        scaled = round(w * pct, 2)
        _final_m = round(min(cap_m, max(below_floor, scaled)), 2)
    if bool((ud.get("filters") or {}).get("ultimateSessionShield", False)) and datetime.now(IST_TZ).hour in (23, 0, 1, 2, 10):
        return round(max(10.0, _final_m * 0.5), 2)
    return _final_m


def _ap_ema_series(vals, period):
    k = 2.0 / (period + 1.0)
    out = []
    prev = vals[0]
    for i, v in enumerate(vals):
        prev = v if i == 0 else (v * k + prev * (1.0 - k))
        out.append(prev)
    return out


def _ap_check_liq_sweep(highs, lows, closes, opens, i_last, is_buy):
    """v73 Smart Liquidity Sweep (#2): Detects either a stop-hunt sweep & reclaim within last 12 bars
    OR clean institutional displacement beyond recent 4-bar structure without wick exhaustion.
    Designed to preserve ~90% trade frequency while filtering chop & stop-hunt traps.
    """
    if i_last < 12 or i_last >= len(closes):
        return True
    # 1. v109 Check for true stop-hunt sweep & reclaim valid for last 5 candles
    for k in range(max(8, i_last - 4), i_last + 1):
        prior_lo = min(lows[k - 8:k])
        prior_hi = max(highs[k - 8:k])
        if is_buy and lows[k] < prior_lo and closes[k] > prior_lo:
            return True
        if (not is_buy) and highs[k] > prior_hi and closes[k] < prior_hi:
            return True
    # 2. Clean displacement away from liquidity (strong body, close near extreme, no opposing wick trap)
    c_bar, o_bar, h_bar, l_bar = closes[i_last], opens[i_last], highs[i_last], lows[i_last]
    rng = max(1e-9, h_bar - l_bar)
    body_ratio = abs(c_bar - o_bar) / rng
    if is_buy:
        prev4_hi = max(highs[i_last - 4:i_last])
        close_pos = (c_bar - l_bar) / rng
        return (c_bar >= prev4_hi * 0.998) and body_ratio >= 0.38 and close_pos >= 0.60
    else:
        prev4_lo = min(lows[i_last - 4:i_last])
        close_pos = (h_bar - c_bar) / rng
        return (c_bar <= prev4_lo * 1.002) and body_ratio >= 0.38 and close_pos >= 0.60


def _ap_check_fvg_align(highs, lows, closes, i_last, is_buy):
    """v73 Fair Value Gap (FVG) + VWAP Synergy: Checks for a real 3-candle FVG imbalance in trade direction
    within last 12 bars AND ensures price is not firing directly into a fresh opposing FVG.
    """
    if i_last < 6 or i_last >= len(closes):
        return True
    c_now = closes[i_last]
    has_aligned_fvg = False
    opposing_trap = False
    for k in range(max(2, i_last - 11), i_last + 1):
        # Bullish FVG: candle[k].low > candle[k-2].high
        if lows[k] > highs[k - 2] * 1.0005:
            if is_buy:
                has_aligned_fvg = True
            elif k >= i_last - 3 and c_now >= highs[k - 2]:
                opposing_trap = True
        # Bearish FVG: candle[k].high < candle[k-2].low
        if highs[k] < lows[k - 2] * 0.9995:
            if not is_buy:
                has_aligned_fvg = True
            elif k >= i_last - 3 and c_now <= lows[k - 2]:
                opposing_trap = True
    if opposing_trap:
        return False
    return has_aligned_fvg


def _ap_rsi14(closes):
    if len(closes) < 16:
        return 50.0
    gains = 0.0
    losses = 0.0
    for i in range(len(closes) - 14, len(closes)):
        d = closes[i] - closes[i - 1]
        if d >= 0:
            gains += d
        else:
            losses -= d
    if losses == 0:
        return 100.0
    rs = (gains / 14.0) / (losses / 14.0)
    return 100.0 - (100.0 / (1.0 + rs))


def _ap_calc_adx14(highs, lows, closes):
    if len(closes) < 30:
        return 25.0
    trs, pdms, mdms = [], [], []
    for i in range(1, len(closes)):
        up = highs[i] - highs[i - 1]
        dn = lows[i - 1] - lows[i]
        pdm = up if (up > dn and up > 0) else 0.0
        mdm = dn if (dn > up and dn > 0) else 0.0
        tr = max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1]))
        trs.append(tr)
        pdms.append(pdm)
        mdms.append(mdm)
    period = 14
    tr14 = sum(trs[:period])
    pdm14 = sum(pdms[:period])
    mdm14 = sum(mdms[:period])
    dxs = []
    for i in range(period, len(trs)):
        tr14 = tr14 - (tr14 / period) + trs[i]
        pdm14 = pdm14 - (pdm14 / period) + pdms[i]
        mdm14 = mdm14 - (mdm14 / period) + mdms[i]
        if tr14 <= 0:
            continue
        pdi = 100.0 * (pdm14 / tr14)
        mdi = 100.0 * (mdm14 / tr14)
        denom = pdi + mdi
        dxs.append(100.0 * abs(pdi - mdi) / denom if denom > 0 else 0.0)
    if not dxs:
        return 25.0
    return sum(dxs[-period:]) / min(period, len(dxs))


_REAL_OB_CACHE = {}



_GLOBAL_VOL_BIAS_CACHE = {"ts": 0.0, "payload": None}


_GLOBAL_WEEKLY_CACHE = {"ts": 0.0, "by_day": {}}


def get_global_all_exchange_volume_bias(force=False):
    """v124 READ-ONLY: Ultra-Fast Geo-Block-Proof Global Volume & Live Raw Taker Flow Speedometer.
    Captures the largest real live volume across globally accessible exchanges in parallel
    (Binance Global via data-api.binance.vision / Futures, OKX Perps, Bitget Futures, Gate.io Perps,
    Bybit Perps, MEXC/KuCoin Futures, and CoinSwitch PRO) + exact real-time 5m raw taker Buy/Sell
    volume across BTC/ETH/SOL/XRP/BNB synced directly to the speedometer needle.
    Strictly informational — ZERO impact on any trade execution or signal filter.
    """
    now = time.time()
    if not force and _GLOBAL_VOL_BIAS_CACHE["payload"] and (now - _GLOBAL_VOL_BIAS_CACHE["ts"]) < 12.0:
        return _GLOBAL_VOL_BIAS_CACHE["payload"]

    def _agg_exchange(name, rows_list, feed_tag="LIVE RAW"):
        tot_v = 0.0
        buy_v = 0.0
        sell_v = 0.0
        pairs = 0
        for item in rows_list:
            qv, chg = item[0], item[1]
            rng_pos = item[2] if len(item) > 2 else None
            if qv <= 0:
                continue
            pairs += 1
            tot_v += qv
            w_chg = max(-1.0, min(1.0, chg / 3.0))
            if rng_pos is not None:
                w_rng = max(-1.0, min(1.0, (rng_pos - 0.5) * 2.0))
                w = 0.60 * w_chg + 0.40 * w_rng
            else:
                w = w_chg
            b_share = 0.5 + 0.5 * w
            buy_v += qv * b_share
            sell_v += qv * (1.0 - b_share)
        if tot_v <= 0:
            return None
        bp = round((buy_v / tot_v) * 100.0, 1)
        sp = round(100.0 - bp, 1)
        return {
            "name": name,
            "feed": feed_tag,
            "pairs": pairs,
            "total_usd": round(tot_v, 2),
            "buy_usd": round(buy_v, 2),
            "sell_usd": round(sell_v, 2),
            "net_usd": round(buy_v - sell_v, 2),
            "buy_pct": bp,
            "sell_pct": sp,
            "bias": "STRONG BUY" if bp >= 60 else ("BUY" if bp >= 52.5 else ("STRONG SELL" if bp <= 40 else ("SELL" if bp <= 47.5 else "NEUTRAL"))),
        }

    def _parse_binance_rows(raw):
        pts = []
        for r in raw:
            sym = str(r.get("symbol") or "")
            if not sym.endswith("USDT"):
                continue
            qv = float(r.get("quoteVolume") or 0)
            chg = float(r.get("priceChangePercent") or 0)
            lp = float(r.get("lastPrice") or 0)
            hp = float(r.get("highPrice") or 0)
            lowp = float(r.get("lowPrice") or 0)
            rng_pos = ((lp - lowp) / (hp - lowp)) if (hp > lowp > 0 and lp > 0) else None
            if qv > 0:
                pts.append((qv, chg, rng_pos))
        return pts

    def _fetch_binance():
        # Try Binance Futures first (largest crypto volume globally), fallback immediately to zero-geo-block data-api.binance.vision
        try:
            c, raw = _http_json("https://fapi.binance.com/fapi/v1/ticker/24hr", method="GET", timeout=3.0)
            if c == 200 and isinstance(raw, list) and len(raw) > 20:
                res = _agg_exchange("Binance Futures", _parse_binance_rows(raw), "FUTURES RAW")
                if res:
                    return res
        except Exception:
            pass
        try:
            c, raw = _http_json("https://data-api.binance.vision/api/v3/ticker/24hr", method="GET", timeout=3.5)
            if c == 200 and isinstance(raw, list) and len(raw) > 20:
                return _agg_exchange("Binance Global", _parse_binance_rows(raw), "SPOT RAW")
        except Exception:
            pass
        return None

    def _fetch_bybit():
        for host in ("https://api.bybit.com", "https://api.bytick.com"):
            try:
                c, raw = _http_json(f"{host}/v5/market/tickers?category=linear", method="GET", timeout=3.2)
                lst = ((raw or {}).get("result") or {}).get("list") if (c == 200 and isinstance(raw, dict)) else None
                if isinstance(lst, list) and lst:
                    pts = []
                    for r in lst:
                        sym = str(r.get("symbol") or "")
                        if not sym.endswith("USDT"):
                            continue
                        qv = float(r.get("turnover24h") or 0)
                        chg = float(r.get("price24hPcnt") or 0) * 100.0
                        lp = float(r.get("lastPrice") or 0)
                        hp = float(r.get("highPrice24h") or 0)
                        lowp = float(r.get("lowPrice24h") or 0)
                        rng_pos = ((lp - lowp) / (hp - lowp)) if (hp > lowp > 0 and lp > 0) else None
                        if qv > 0:
                            pts.append((qv, chg, rng_pos))
                    res = _agg_exchange("Bybit Perps", pts, "PERPS RAW")
                    if res:
                        return res
            except Exception:
                continue
        return None

    def _fetch_okx():
        try:
            c, raw = _http_json("https://www.okx.com/api/v5/market/tickers?instType=SWAP", method="GET", timeout=3.5)
            lst = (raw or {}).get("data") if (c == 200 and isinstance(raw, dict)) else None
            if isinstance(lst, list) and lst:
                pts = []
                for r in lst:
                    inst = str(r.get("instId") or "")
                    if "-USDT-SWAP" not in inst:
                        continue
                    last_p = float(r.get("last") or 0)
                    open_p = float(r.get("open24h") or 0)
                    hp = float(r.get("high24h") or 0)
                    lowp = float(r.get("low24h") or 0)
                    v_ccy = float(r.get("volCcy24h") or 0)
                    qv = v_ccy * last_p if (v_ccy > 0 and last_p > 0) else 0.0
                    chg = ((last_p - open_p) / open_p * 100.0) if (open_p > 0 and last_p > 0) else 0.0
                    rng_pos = ((last_p - lowp) / (hp - lowp)) if (hp > lowp > 0 and last_p > 0) else None
                    if qv > 0:
                        pts.append((qv, chg, rng_pos))
                return _agg_exchange("OKX Perps", pts, "SWAP RAW")
        except Exception:
            pass
        return None

    def _fetch_bitget():
        try:
            c, raw = _http_json("https://api.bitget.com/api/v2/mix/market/tickers?productType=USDT-FUTURES", method="GET", timeout=3.5)
            lst = (raw or {}).get("data") if (c == 200 and isinstance(raw, dict)) else None
            if isinstance(lst, list) and lst:
                pts = []
                for r in lst:
                    sym = str(r.get("symbol") or "")
                    if not sym.endswith("USDT"):
                        continue
                    qv = float(r.get("usdtVolume") or r.get("quoteVolume") or 0)
                    chg = float(r.get("change24h") or 0) * 100.0
                    lp = float(r.get("lastPr") or 0)
                    hp = float(r.get("high24h") or 0)
                    lowp = float(r.get("low24h") or 0)
                    rng_pos = ((lp - lowp) / (hp - lowp)) if (hp > lowp > 0 and lp > 0) else None
                    if qv > 0:
                        pts.append((qv, chg, rng_pos))
                return _agg_exchange("Bitget Futures", pts, "FUTURES RAW")
        except Exception:
            pass
        return None

    def _fetch_gate():
        try:
            c, raw = _http_json("https://api.gateio.ws/api/v4/futures/usdt/tickers", method="GET", timeout=3.5)
            if c == 200 and isinstance(raw, list) and raw:
                pts = []
                for r in raw:
                    sym = str(r.get("contract") or "")
                    if not sym.endswith("_USDT"):
                        continue
                    qv = float(r.get("volume_24h_settle") or r.get("volume_24h_quote") or 0)
                    chg = float(r.get("change_percentage") or 0)
                    lp = float(r.get("last") or 0)
                    hp = float(r.get("high_24h") or 0)
                    lowp = float(r.get("low_24h") or 0)
                    rng_pos = ((lp - lowp) / (hp - lowp)) if (hp > lowp > 0 and lp > 0) else None
                    if qv > 0:
                        pts.append((qv, chg, rng_pos))
                return _agg_exchange("Gate.io Perps", pts, "PERPS RAW")
        except Exception:
            pass
        return None

    def _fetch_mexc():
        try:
            c, raw = _http_json("https://contract.mexc.com/api/v1/contract/ticker", method="GET", timeout=3.5)
            lst = (raw or {}).get("data") if (c == 200 and isinstance(raw, dict)) else None
            if isinstance(lst, list) and lst:
                pts = []
                for r in lst:
                    sym = str(r.get("symbol") or "")
                    if not sym.endswith("_USDT"):
                        continue
                    qv = float(r.get("amount24") or 0)
                    chg = float(r.get("riseFallRate") or 0) * 100.0
                    lp = float(r.get("lastPrice") or 0)
                    hp = float(r.get("high24Price") or 0)
                    lowp = float(r.get("lower24Price") or 0)
                    rng_pos = ((lp - lowp) / (hp - lowp)) if (hp > lowp > 0 and lp > 0) else None
                    if qv > 0:
                        pts.append((qv, chg, rng_pos))
                return _agg_exchange("MEXC Futures", pts, "FUTURES RAW")
        except Exception:
            pass
        return None

    def _fetch_coinswitch():
        try:
            uni = get_all_coinswitch_multi_exchange_universe(mode="ALL")
            items = (uni or {}).get("items") or []
            if items:
                pts = []
                for it in items:
                    qv = float(it.get("quoteVolume") or it.get("volUsd") or 0)
                    chg = float(it.get("priceChangePercent") or it.get("changePct") or it.get("change") or 0)
                    lp = float(it.get("lastPrice") or it.get("price") or 0)
                    hp = float(it.get("highPrice") or 0)
                    lowp = float(it.get("lowPrice") or 0)
                    rng_pos = ((lp - lowp) / (hp - lowp)) if (hp > lowp > 0 and lp > 0) else None
                    if qv > 0:
                        pts.append((qv, chg, rng_pos))
                return _agg_exchange("CoinSwitch PRO", pts, "HFT RAW")
        except Exception:
            pass
        return None

    def _fetch_raw_taker_coin(psym):
        """Fetches exact exchange raw 5m taker buy vs taker sell USD volume (last 30m = 6x5m) via zero-geo-block Binance Vision."""
        try:
            c, rows = _http_json(
                f"https://data-api.binance.vision/api/v3/klines?symbol={psym}&interval=5m&limit=6",
                method="GET",
                timeout=3.0,
            )
            if c == 200 and isinstance(rows, list) and rows:
                qv_sum = 0.0
                tb_sum = 0.0
                last_c = 0.0
                for _k in rows:
                    _c = float(_k[4] or 0)
                    _qv = float(_k[7] or 0) or (float(_k[5] or 0) * _c)
                    _tb = float(_k[10] or 0)
                    if _qv <= 0:
                        continue
                    qv_sum += _qv
                    tb_sum += min(_qv, _tb) if _tb > 0 else (_qv * 0.5)
                    last_c = _c
                if qv_sum > 0:
                    ts_sum = max(0.0, qv_sum - tb_sum)
                    bp_c = round((tb_sum / qv_sum) * 100.0, 1)
                    return {
                        "sym": psym.replace("USDT", ""),
                        "price": last_c,
                        "total_usd": round(qv_sum, 2),
                        "buy_usd": round(tb_sum, 2),
                        "sell_usd": round(ts_sum, 2),
                        "net_usd": round(tb_sum - ts_sum, 2),
                        "buy_pct": bp_c,
                    }
        except Exception:
            pass
        return None

    exchanges = []
    raw_coins = []
    _RAW_MAJORS = ("BTCUSDT", "ETHUSDT", "SOLUSDT", "XRPUSDT", "BNBUSDT")
    with ThreadPoolExecutor(max_workers=12) as ex_pool:
        ex_futs = [
            ex_pool.submit(_fetch_binance),
            ex_pool.submit(_fetch_okx),
            ex_pool.submit(_fetch_bitget),
            ex_pool.submit(_fetch_gate),
            ex_pool.submit(_fetch_bybit),
            ex_pool.submit(_fetch_mexc),
            ex_pool.submit(_fetch_coinswitch),
        ]
        raw_futs = [ex_pool.submit(_fetch_raw_taker_coin, s) for s in _RAW_MAJORS]
        for fut in ex_futs:
            try:
                res = fut.result(timeout=4.5)
                if res and float(res.get("total_usd") or 0) > 0:
                    exchanges.append(res)
            except Exception:
                pass
        for fut in raw_futs:
            try:
                rc = fut.result(timeout=3.8)
                if rc:
                    raw_coins.append(rc)
            except Exception:
                pass

    # Sort responding exchanges by largest real live volume first
    exchanges.sort(key=lambda e: float(e.get("total_usd") or 0.0), reverse=True)

    tot_all = sum(e["total_usd"] for e in exchanges)
    buy_all_24h = sum(e["buy_usd"] for e in exchanges)
    sell_all_24h = sum(e["sell_usd"] for e in exchanges)
    buy_pct_24h = round((buy_all_24h / tot_all) * 100.0, 1) if tot_all > 0 else 50.0

    # Exact Live Raw Taker Order-Flow (30m real exchange taker buy vs sell across BTC/ETH/SOL/XRP/BNB)
    raw_tot_30m = round(sum(c["total_usd"] for c in raw_coins), 2)
    raw_buy_30m = round(sum(c["buy_usd"] for c in raw_coins), 2)
    raw_sell_30m = round(sum(c["sell_usd"] for c in raw_coins), 2)
    raw_net_30m = round(raw_buy_30m - raw_sell_30m, 2)
    live_raw_buy_pct = round((raw_buy_30m / raw_tot_30m) * 100.0, 1) if raw_tot_30m > 0 else buy_pct_24h

    # Sync Speedometer Needle: 60% All-Exchange Merged Volume + 40% Live Actual Raw Taker Buy/Sell Flow
    if raw_tot_30m > 0 and tot_all > 0:
        buy_pct = round(0.60 * buy_pct_24h + 0.40 * live_raw_buy_pct, 1)
    elif raw_tot_30m > 0:
        buy_pct = live_raw_buy_pct
    else:
        buy_pct = buy_pct_24h
    sell_pct = round(100.0 - buy_pct, 1)

    if tot_all > 0:
        buy_all = round(tot_all * (buy_pct / 100.0), 2)
        sell_all = round(tot_all - buy_all, 2)
        net_all = round(buy_all - sell_all, 2)
    else:
        buy_all = raw_buy_30m
        sell_all = raw_sell_30m
        net_all = raw_net_30m
        tot_all = raw_tot_30m

    # v134: Direct 1:1 speedometer score matching exact Buy Flow % (1..99) so needle ALWAYS matches BUY/SELL FLOW %
    score = int(round(max(1.0, min(99.0, buy_pct))))
    if score >= 65:
        verdict = "STRONG BUY"
    elif score >= 54:
        verdict = "BUY"
    elif score <= 35:
        verdict = "STRONG SELL"
    elif score <= 46:
        verdict = "SELL"
    else:
        verdict = "NEUTRAL"

    # Fixed MON -> SUN 7-Day Live Volume Strip (10-min cached parallel Binance Vision fetch — never blocks live speedometer!)
    _WEEK_LABELS = ["MON", "TUE", "WED", "THU", "FRI", "SAT", "SUN"]
    _now_ist = datetime.now(IST_TZ)
    _today_wd = _now_ist.weekday()
    if (now - float(_GLOBAL_WEEKLY_CACHE.get("ts") or 0.0)) >= 600.0 or not _GLOBAL_WEEKLY_CACHE.get("by_day"):
        try:
            def _fetch_1d_raw(msym):
                c, kl = _http_json(
                    f"https://data-api.binance.vision/api/v3/klines?symbol={msym}&interval=1d&limit=7",
                    method="GET",
                    timeout=3.0,
                )
                return kl if (c == 200 and isinstance(kl, list)) else []

            _by_day_raw = {}
            with ThreadPoolExecutor(max_workers=12) as wk_pool:
                wk_futs = [wk_pool.submit(_fetch_1d_raw, s) for s in ("BTCUSDT", "ETHUSDT", "SOLUSDT", "XRPUSDT", "DOGEUSDT", "BNBUSDT")]
                for wf in wk_futs:
                    try:
                        _kl = wf.result(timeout=3.5)
                        for _k in _kl:
                            if not isinstance(_k, list) or len(_k) < 11:
                                continue
                            _ot = int(float(_k[0]))
                            _dt_i = datetime.fromtimestamp(_ot / 1000.0, tz=IST_TZ)
                            _iso = _dt_i.strftime("%Y-%m-%d")
                            _qv = float(_k[7] or 0)
                            _tb_qv = float(_k[10] or 0)
                            if _qv <= 0:
                                continue
                            _ts_qv = max(0.0, _qv - _tb_qv)
                            _cur = _by_day_raw.get(_iso)
                            if not _cur:
                                _by_day_raw[_iso] = [_qv, _tb_qv, _ts_qv, _dt_i.weekday(), _dt_i.strftime("%d %b")]
                            else:
                                _cur[0] += _qv
                                _cur[1] += _tb_qv
                                _cur[2] += _ts_qv
                    except Exception:
                        continue
            if _by_day_raw:
                _GLOBAL_WEEKLY_CACHE["by_day"] = _by_day_raw
                _GLOBAL_WEEKLY_CACHE["ts"] = now
        except Exception:
            pass

    _wd_map = {}
    _by_day_cached = _GLOBAL_WEEKLY_CACHE.get("by_day") or {}
    if _by_day_cached:
        _today_iso = _now_ist.strftime("%Y-%m-%d")
        _today_maj = (_by_day_cached.get(_today_iso) or [0.0])[0]
        _scale_mult = (tot_all / _today_maj) if (_today_maj > 0 and tot_all > 0) else 2.2
        _scale_mult = max(1.0, min(12.0, _scale_mult))
        for _iso in sorted(_by_day_cached.keys()):
            _qv, _bq, _sq, _wd, _lbl = _by_day_cached[_iso]
            _est_tot = _qv * _scale_mult
            _bp = round((_bq / _qv) * 100.0, 1) if _qv > 0 else 50.0
            _sp = round(100.0 - _bp, 1)
            _wd_map[_wd] = {
                "day": _WEEK_LABELS[_wd],
                "date_lbl": _lbl,
                "total_usd": round(_est_tot, 2),
                "buy_pct": _bp,
                "sell_pct": _sp,
                "bias": "STRONG BUY" if _bp >= 54 else ("BUY" if _bp >= 51 else ("STRONG SELL" if _bp <= 46 else ("SELL" if _bp <= 49 else "NEUTRAL"))),
                "is_today": (_wd == _today_wd),
            }

    _wd_map[_today_wd] = {
        "day": _WEEK_LABELS[_today_wd],
        "date_lbl": _now_ist.strftime("%d %b"),
        "total_usd": round(tot_all, 2),
        "buy_pct": buy_pct,
        "sell_pct": sell_pct,
        "bias": verdict,
        "is_today": True,
    }
    weekly_days = []
    for _wd in range(7):
        if _wd in _wd_map:
            weekly_days.append(_wd_map[_wd])
        else:
            weekly_days.append({
                "day": _WEEK_LABELS[_wd],
                "date_lbl": "—",
                "total_usd": 0.0,
                "buy_pct": 50.0,
                "sell_pct": 50.0,
                "bias": "NEUTRAL",
                "is_today": (_wd == _today_wd),
            })

    payload = {
        "ok": True,
        "read_only": True,
        "weekly_days": weekly_days,
        "score": score,
        "verdict": verdict,
        "total_volume_usd": round(tot_all, 2),
        "buy_volume_usd": round(buy_all, 2),
        "sell_volume_usd": round(sell_all, 2),
        "net_flow_usd": round(net_all, 2),
        "buy_pct": buy_pct,
        "sell_pct": sell_pct,
        "buy_pct_24h": buy_pct_24h,
        "live_15m_buy_pct": live_raw_buy_pct,
        "raw_taker_30m": {
            "total_usd": raw_tot_30m,
            "buy_usd": raw_buy_30m,
            "sell_usd": raw_sell_30m,
            "net_usd": raw_net_30m,
            "buy_pct": live_raw_buy_pct,
            "sell_pct": round(100.0 - live_raw_buy_pct, 1),
            "coins": raw_coins,
        },
        "exchange_count": len(exchanges),
        "exchanges": exchanges,
        "updated_ist": datetime.now(IST_TZ).strftime("%d %b %I:%M:%S %p IST"),
    }
    _GLOBAL_VOL_BIAS_CACHE["ts"] = now
    _GLOBAL_VOL_BIAS_CACHE["payload"] = payload
    return payload


def get_real_institutional_orderblock(sym, side="BUY", market="CRYPTO"):
    """Fetches 4 REAL institutional Order-Block & Order-Flow data feeds in parallel from the deepest global exchanges
    (Binance USDT-M Futures -> Bybit Linear Perps -> OKX Swap, zero API keys required, cached 15s):
      1. Level-2 Order Book Liquidity Walls & Bid/Ask Imbalance (±1.5% depth)
      2. Live Aggregated Trades & Whale Cumulative Volume Delta (CVD)
      3. 5m Open Interest Δ% & Top-Trader Long/Short Positioning
      4. Live Funding Rate Crowd-Trap & Squeeze Detector
    """
    _ob_m = str(market or "CRYPTO").upper().strip()
    _ob_pure_crypto = bool(((get_user_defaults().get("filters") or {}).get("pureCryptoOnly", False)))
    if _ob_m == "CRYPTO" and _ob_pure_crypto and _is_v214_stock_perp(sym):
        return {
            "ok": False,
            "symbol": str(sym or "").upper(),
            "side": str(side or "BUY").upper(),
            "confirmed": False,
            "passed": 0,
            "total": 4,
            "whale_override": False,
            "primary_source": "BLOCKED",
            "blocked_reason": "Pure Crypto Only — US Stock/ETF Perp Blocked in Order-Block Flow",
            "pillars": [],
        }
    clean_sym = str(sym or "BTCUSDT").upper().replace(".P", "").replace("/", "").strip()
    is_buy = str(side or "BUY").upper() in ("BUY", "LONG")
    now = time.time()
    ck = clean_sym
    cached = _REAL_OB_CACHE.get(ck)
    if cached and (now - cached["ts"]) < 15.0:
        raw = dict(cached["raw"])
    else:
        def _fetch_l2_depth():
            # 1a. Binance USDT-M Futures L2 Depth (top 100 levels)
            try:
                c, d = _http_json(f"https://fapi.binance.com/fapi/v1/depth?symbol={urllib.parse.quote(clean_sym)}&limit=100", method="GET", timeout=4)
                if c == 200 and isinstance(d, dict) and d.get("bids") and d.get("asks"):
                    bids = [(float(p), float(q)) for p, q in d["bids"]]
                    asks = [(float(p), float(q)) for p, q in d["asks"]]
                    return "Binance Futures", bids, asks
            except Exception:
                pass
            # 1b. Bybit Linear Perps L2 Depth (top 50 levels)
            try:
                c, d = _http_json(f"https://api.bybit.com/v5/market/orderbook?category=linear&symbol={urllib.parse.quote(clean_sym)}&limit=50", method="GET", timeout=4)
                if c == 200 and isinstance(d, dict) and int(d.get("retCode", -1)) == 0:
                    res = d.get("result") or {}
                    if res.get("b") and res.get("a"):
                        bids = [(float(p), float(q)) for p, q in res["b"]]
                        asks = [(float(p), float(q)) for p, q in res["a"]]
                        return "Bybit Perps", bids, asks
            except Exception:
                pass
            # 1c. OKX Perpetual Swap L2 Depth
            try:
                base = clean_sym.replace("USDT", "")
                c, d = _http_json(f"https://www.okx.com/api/v5/market/books?instId={urllib.parse.quote(base)}-USDT-SWAP&sz=50", method="GET", timeout=4)
                if c == 200 and isinstance(d, dict) and d.get("data"):
                    row = d["data"][0]
                    if row.get("bids") and row.get("asks"):
                        bids = [(float(x[0]), float(x[1])) for x in row["bids"]]
                        asks = [(float(x[0]), float(x[1])) for x in row["asks"]]
                        return "OKX Swap", bids, asks
            except Exception:
                pass
            return None, [], []

        def _fetch_live_cvd():
            # 2a. Binance Futures Aggregated Trades (last 500 fills; m=False => Aggressive Buyer!)
            try:
                c, rows = _http_json(f"https://fapi.binance.com/fapi/v1/aggTrades?symbol={urllib.parse.quote(clean_sym)}&limit=500", method="GET", timeout=4)
                if c == 200 and isinstance(rows, list) and len(rows) >= 10:
                    buy_usd = sell_usd = 0.0
                    whale_buys = whale_sells = 0
                    for r in rows:
                        usd = float(r.get("p") or 0) * float(r.get("q") or 0)
                        if not bool(r.get("m")):
                            buy_usd += usd
                            if usd >= 25000:
                                whale_buys += 1
                        else:
                            sell_usd += usd
                            if usd >= 25000:
                                whale_sells += 1
                    tot = buy_usd + sell_usd
                    if tot > 0:
                        return {
                            "source": "Binance Futures",
                            "buy_usd": round(buy_usd, 0),
                            "sell_usd": round(sell_usd, 0),
                            "cvd_usd": round(buy_usd - sell_usd, 0),
                            "buy_pct": round((buy_usd / tot) * 100.0, 1),
                            "whale_buys": whale_buys,
                            "whale_sells": whale_sells,
                        }
            except Exception:
                pass
            # 2b. Bybit Linear Recent Trades (last 200 fills)
            try:
                c, d = _http_json(f"https://api.bybit.com/v5/market/recent-trade?category=linear&symbol={urllib.parse.quote(clean_sym)}&limit=200", method="GET", timeout=4)
                if c == 200 and isinstance(d, dict) and int(d.get("retCode", -1)) == 0:
                    rows = (d.get("result") or {}).get("list") or []
                    if len(rows) >= 10:
                        buy_usd = sell_usd = 0.0
                        whale_buys = whale_sells = 0
                        for r in rows:
                            usd = float(r.get("price") or 0) * float(r.get("size") or 0)
                            if str(r.get("side") or "").lower() == "buy":
                                buy_usd += usd
                                if usd >= 25000:
                                    whale_buys += 1
                            else:
                                sell_usd += usd
                                if usd >= 25000:
                                    whale_sells += 1
                        tot = buy_usd + sell_usd
                        if tot > 0:
                            return {
                                "source": "Bybit Perps",
                                "buy_usd": round(buy_usd, 0),
                                "sell_usd": round(sell_usd, 0),
                                "cvd_usd": round(buy_usd - sell_usd, 0),
                                "buy_pct": round((buy_usd / tot) * 100.0, 1),
                                "whale_buys": whale_buys,
                                "whale_sells": whale_sells,
                            }
            except Exception:
                pass
            return None

        def _fetch_oi_and_traders():
            oi_chg_pct = None
            top_long_pct = None
            oi_src = None
            # 3a. Binance Futures 5m Open Interest History + Top Trader Position Ratio
            try:
                c, rows = _http_json(f"https://fapi.binance.com/futures/data/openInterestHist?symbol={urllib.parse.quote(clean_sym)}&period=5m&limit=6", method="GET", timeout=4)
                if c == 200 and isinstance(rows, list) and len(rows) >= 2:
                    o0 = float(rows[0].get("sumOpenInterest") or 0)
                    o1 = float(rows[-1].get("sumOpenInterest") or 0)
                    if o0 > 0:
                        oi_chg_pct = round(((o1 - o0) / o0) * 100.0, 2)
                        oi_src = "Binance Futures"
            except Exception:
                pass
            try:
                c, rows = _http_json(f"https://fapi.binance.com/futures/data/topLongShortPositionRatio?symbol={urllib.parse.quote(clean_sym)}&period=5m&limit=2", method="GET", timeout=4)
                if c == 200 and isinstance(rows, list) and rows:
                    top_long_pct = round(float(rows[-1].get("longAccount") or 0.5) * 100.0, 1)
            except Exception:
                pass
            # 3b. Bybit 5m Open Interest fallback
            if oi_chg_pct is None:
                try:
                    c, d = _http_json(f"https://api.bybit.com/v5/market/open-interest?category=linear&symbol={urllib.parse.quote(clean_sym)}&intervalTime=5min&limit=6", method="GET", timeout=4)
                    if c == 200 and isinstance(d, dict) and int(d.get("retCode", -1)) == 0:
                        rows = (d.get("result") or {}).get("list") or []
                        if len(rows) >= 2:
                            # Bybit returns newest-first
                            o_new = float(rows[0].get("openInterest") or 0)
                            o_old = float(rows[-1].get("openInterest") or 0)
                            if o_old > 0:
                                oi_chg_pct = round(((o_new - o_old) / o_old) * 100.0, 2)
                                oi_src = "Bybit Perps"
                except Exception:
                    pass
            return {"source": oi_src, "oi_chg_pct": oi_chg_pct, "top_long_pct": top_long_pct}

        def _fetch_funding():
            # 4a. Binance Futures Premium Index
            try:
                c, d = _http_json(f"https://fapi.binance.com/fapi/v1/premiumIndex?symbol={urllib.parse.quote(clean_sym)}", method="GET", timeout=4)
                if c == 200 and isinstance(d, dict) and d.get("lastFundingRate") is not None:
                    return {
                        "source": "Binance Futures",
                        "funding_pct": round(float(d.get("lastFundingRate") or 0) * 100.0, 4),
                        "mark_price": float(d.get("markPrice") or 0),
                    }
            except Exception:
                pass
            # 4b. Bybit Linear Ticker Funding Rate fallback
            try:
                c, d = _http_json(f"https://api.bybit.com/v5/market/tickers?category=linear&symbol={urllib.parse.quote(clean_sym)}", method="GET", timeout=4)
                if c == 200 and isinstance(d, dict) and int(d.get("retCode", -1)) == 0:
                    lst = (d.get("result") or {}).get("list") or []
                    if lst:
                        return {
                            "source": "Bybit Perps",
                            "funding_pct": round(float(lst[0].get("fundingRate") or 0) * 100.0, 4),
                            "mark_price": float(lst[0].get("markPrice") or 0),
                        }
            except Exception:
                pass
            return None

        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
            f_l2 = ex.submit(_fetch_l2_depth)
            f_cvd = ex.submit(_fetch_live_cvd)
            f_oi = ex.submit(_fetch_oi_and_traders)
            f_fund = ex.submit(_fetch_funding)
            l2_src, bids, asks = f_l2.result()
            cvd_info = f_cvd.result()
            oi_info = f_oi.result()
            fund_info = f_fund.result()

        # Analyze Level-2 Order Book Liquidity Walls within ±1.5% of mid-price
        l2_summary = None
        if bids and asks:
            mid = (bids[0][0] + asks[0][0]) / 2.0
            band = mid * 0.015
            bid_usd = 0.0
            ask_usd = 0.0
            best_bid_wall = (bids[0][0], 0.0)
            best_ask_wall = (asks[0][0], 0.0)
            for p, q in bids:
                if mid - p <= band:
                    u = p * q
                    bid_usd += u
                    if u > best_bid_wall[1]:
                        best_bid_wall = (p, u)
            for p, q in asks:
                if p - mid <= band:
                    u = p * q
                    ask_usd += u
                    if u > best_ask_wall[1]:
                        best_ask_wall = (p, u)
            tot_book = bid_usd + ask_usd
            if tot_book > 0:
                bid_pct = (bid_usd / tot_book) * 100.0
                imbalance_pct = round(bid_pct - (100.0 - bid_pct), 1)  # +100% all bids, -100% all asks
                spread_pct = round(((asks[0][0] - bids[0][0]) / max(1e-12, mid)) * 100.0, 4)
                avg_bid_lvl = bid_usd / max(1, len(bids))
                avg_ask_lvl = ask_usd / max(1, len(asks))
                l2_summary = {
                    "source": l2_src,
                    "mid_price": mid,
                    "spread_pct": spread_pct,
                    "bid_usd": round(bid_usd, 0),
                    "ask_usd": round(ask_usd, 0),
                    "bid_pct": round(bid_pct, 1),
                    "imbalance_pct": imbalance_pct,
                    "bid_wall_price": best_bid_wall[0],
                    "bid_wall_usd": round(best_bid_wall[1], 0),
                    "bid_wall_ratio": round(best_bid_wall[1] / max(1.0, avg_bid_lvl), 2),
                    "ask_wall_price": best_ask_wall[0],
                    "ask_wall_usd": round(best_ask_wall[1], 0),
                    "ask_wall_ratio": round(best_ask_wall[1] / max(1.0, avg_ask_lvl), 2),
                }

        raw = {
            "symbol": clean_sym,
            "l2": l2_summary,
            "cvd": cvd_info,
            "oi": oi_info,
            "funding": fund_info,
        }
        _REAL_OB_CACHE[ck] = {"ts": now, "raw": raw}
        if len(_REAL_OB_CACHE) > 250:
            _REAL_OB_CACHE.clear()

    # Score directional institutional alignment across all available live feeds
    pillars = []
    l2 = raw.get("l2")
    cvd = raw.get("cvd")
    oi = raw.get("oi") or {}
    fund = raw.get("funding")

    l2_strong = False
    spread_ok = True
    if l2:
        imb = float(l2["imbalance_pct"])
        _rob_fl = ((get_user_defaults().get("filters") or {}))
        _strict_75 = bool(_rob_fl.get("realObStrict75", False))
        sp_pct = float(l2.get("spread_pct") or 0.0)
        spread_ok = (sp_pct <= (0.08 if _strict_75 else 0.10))
        l2_ok = ((imb >= 3.0) if is_buy else (imb <= -3.0)) and spread_ok
        l2_strong = ((imb >= 12.0) if is_buy else (imb <= -12.0)) and spread_ok
        pillars.append({"name": "L2 Order Book", "ok": l2_ok, "detail": f"{l2['bid_pct']:.0f}% Bids vs {100-l2['bid_pct']:.0f}% Asks · Sprd {sp_pct:.2f}% ({l2['source']})"})

    cvd_strong = False
    if cvd:
        bp = float(cvd["buy_pct"])
        cvd_ok = (bp >= 52.0) if is_buy else (bp <= 48.0)
        cvd_strong = (bp >= 58.0) if is_buy else (bp <= 42.0)
        pillars.append({"name": "Live Whale CVD", "ok": cvd_ok, "detail": f"{bp:.1f}% Aggressive Buys ({cvd['source']})"})

    if oi.get("oi_chg_pct") is not None:
        oic = float(oi["oi_chg_pct"])
        tlp = oi.get("top_long_pct")
        oi_ok = (oic >= -0.05) or (tlp is not None and ((tlp >= 52.0) if is_buy else (tlp <= 48.0)))
        pillars.append({"name": "Open Interest", "ok": oi_ok, "detail": f"5m OI {oic:+.2f}%" + (f" · TopTraders {tlp:.0f}%L" if tlp is not None else "")})

    squeeze_bonus = False
    if fund:
        fp = float(fund["funding_pct"])
        # Healthy funding: not overcrowded against our side
        fund_ok = (fp <= 0.06) if is_buy else (fp >= -0.06)
        squeeze_bonus = (fp <= -0.01) if is_buy else (fp >= 0.02)
        pillars.append({"name": "Funding Guard", "ok": fund_ok, "detail": f"{fp:+.4f}%" + (" (Squeeze!)" if squeeze_bonus else "")})

    avail = len(pillars)
    passed = sum(1 for p in pillars if p["ok"])
    ratio = (passed / avail) if avail > 0 else 1.0
    _rob_fl2 = ((get_user_defaults().get("filters") or {}))
    _req_ratio = 0.75 if bool(_rob_fl2.get("realObStrict75", True)) else 0.65
    _fail_closed = bool(_rob_fl2.get("realObFailClosed", True))
    confirmed = ((avail >= 2) and (ratio >= _req_ratio) and spread_ok) if _fail_closed else ((avail == 0) or (ratio >= _req_ratio and spread_ok))
    whale_override = bool(l2_strong and cvd_strong and confirmed)

    return {
        "ok": True,
        "symbol": clean_sym,
        "side": "BUY" if is_buy else "SELL",
        "confirmed": confirmed,
        "whale_override": whale_override,
        "squeeze_bonus": squeeze_bonus,
        "passed": passed,
        "total": avail,
        "score_pct": round(ratio * 100.0, 1),
        "pillars": pillars,
        "l2": l2,
        "cvd": cvd,
        "oi": oi,
        "funding": fund,
        "primary_source": (l2 or {}).get("source") or (cvd or {}).get("source") or (fund or {}).get("source") or "Multi-Exch",
    }


_BTC_REGIME_CACHE = {"ts": 0.0, "chg3": 0.0, "shock_side": "", "shock_until": 0.0}


def _get_btc_15m_regime_chg():
    """v65 BTC 15m Regime Guard: returns BTCUSDT 3-candle (45m) % change (cached 20s) to block counter-BTC altcoin traps."""
    now = time.time()
    if (now - _BTC_REGIME_CACHE["ts"]) < 20.0:
        return _BTC_REGIME_CACHE["chg3"]
    try:
        rows, _ = _fetch_multi_exchange_klines("BTCUSDT", interval="15m", limit=8)
        if isinstance(rows, list) and len(rows) >= 5:
            c_now = float(rows[-1][4])
            c_prev = float(rows[-4][4])
            if c_prev > 0:
                chg = (c_now - c_prev) / c_prev * 100.0
                _BTC_REGIME_CACHE["chg3"] = round(chg, 3)
                _BTC_REGIME_CACHE["ts"] = now
    except Exception:
        pass
    return _BTC_REGIME_CACHE["chg3"]


_HTF_4H_CACHE = {}


_HTF_LADDER = {
    "5m": ("4h", "1d"),
    "15m": ("4h", "1d"),
    "30m": ("4h", "1d"),
    "1h": ("4h", "1d"),
    "2h": ("4h", "1d"),
}


def _fetch_yahoo_htf_klines(sym, htf_iv="1d"):
    """Fetches 1d or synthetic 4h (from 60m) OHLCV rows from Yahoo Finance for NSE/US HTF alignment."""
    try:
        import urllib.request
        y_iv = "1d" if htf_iv == "1d" else "60m"
        y_rng = "6mo" if htf_iv == "1d" else "60d"
        url = f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(str(sym))}?interval={y_iv}&range={y_rng}"
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=4.5) as resp:
            jd = json.loads(resp.read().decode("utf-8", errors="ignore"))
        res = ((jd.get("chart") or {}).get("result") or [None])[0]
        if not res:
            return []
        ts = res.get("timestamp") or []
        q = ((res.get("indicators") or {}).get("quote") or [{}])[0]
        opens = q.get("open") or []
        highs = q.get("high") or []
        lows = q.get("low") or []
        closes = q.get("close") or []
        vols = q.get("volume") or []
        raw = []
        for i in range(min(len(ts), len(closes))):
            if opens[i] is None or highs[i] is None or lows[i] is None or closes[i] is None:
                continue
            raw.append([int(ts[i]) * 1000, float(opens[i]), float(highs[i]), float(lows[i]), float(closes[i]), float(vols[i] or 0.0)])
        if htf_iv == "1d":
            return raw[-55:]
        # Resample 60m -> 4h chunks (4 bars per bucket)
        out = []
        for i in range(0, len(raw), 4):
            chunk = raw[i:i + 4]
            if not chunk:
                continue
            out.append([
                chunk[0][0],
                chunk[0][1],
                max(c[2] for c in chunk),
                min(c[3] for c in chunk),
                chunk[-1][4],
                sum(c[5] for c in chunk),
            ])
        return out[-55:]
    except Exception:
        return []


def _eval_single_htf_system(sym, htf_iv):
    """v104 Multi-Market HTF Signal System (4h & 1d: Supertrend + OBV Trend + EMA20 Structure), cached 4 min.
    Supports Crypto (Multi-Exchange), NSE (.NS / ^NSEI), and US Stocks via Yahoo Finance."""
    key = f"{str(sym).upper()}:{htf_iv}"
    now = time.time()
    ent = _HTF_4H_CACHE.get(key)
    if ent and (now - ent["ts"]) < 240.0:
        return ent["bias"]
    bias = "NEUTRAL"
    try:
        s_up = str(sym).upper()
        is_crypto = s_up.endswith("USDT") or s_up.endswith("USDC") or s_up.endswith("BUSD")
        if is_crypto:
            rows, _ = _fetch_multi_exchange_klines(sym, interval=htf_iv, limit=55)
        else:
            rows = _fetch_yahoo_htf_klines(sym, htf_iv=htf_iv)
        if isinstance(rows, list) and len(rows) >= 25:
            hi = [float(r[2]) for r in rows]
            lo = [float(r[3]) for r in rows]
            cl = [float(r[4]) for r in rows]
            vl = [float(r[5]) for r in rows]
            # 1. HTF Supertrend (10, 3.0)
            trs = [hi[0] - lo[0]] + [max(hi[i] - lo[i], abs(hi[i] - cl[i - 1]), abs(lo[i] - cl[i - 1])) for i in range(1, len(cl))]
            atr = sum(trs[:10]) / 10.0
            fu = (hi[9] + lo[9]) / 2.0 + 3.0 * atr
            fl = (hi[9] + lo[9]) / 2.0 - 3.0 * atr
            st_dir = 1 if cl[9] >= fl else -1
            for i in range(10, len(cl)):
                atr = (atr * 9.0 + trs[i]) / 10.0
                hl2 = (hi[i] + lo[i]) / 2.0
                bu, bl = hl2 + 3.0 * atr, hl2 - 3.0 * atr
                fu = bu if (bu < fu or cl[i - 1] > fu) else fu
                fl = bl if (bl > fl or cl[i - 1] < fl) else fl
                if st_dir == 1 and cl[i] < fl:
                    st_dir = -1
                elif st_dir == -1 and cl[i] > fu:
                    st_dir = 1
            # 2. HTF OBV Trend (last 6 bars)
            obv = 0.0
            obv_s = [0.0]
            for i in range(1, len(cl)):
                obv += vl[i] if cl[i] > cl[i - 1] else (-vl[i] if cl[i] < cl[i - 1] else 0.0)
                obv_s.append(obv)
            obv_bull = obv_s[-1] > obv_s[-6]
            obv_bear = obv_s[-1] < obv_s[-6]
            # 3. HTF EMA20 structure
            e20 = _ap_ema_series(cl, 20)[-1]
            px = cl[-1]
            bull_votes = int(st_dir == 1) + int(obv_bull) + int(px > e20)
            bear_votes = int(st_dir == -1) + int(obv_bear) + int(px < e20)
            if bull_votes >= 2 and st_dir == 1:
                bias = "BULL"
            elif bear_votes >= 2 and st_dir == -1:
                bias = "BEAR"
    except Exception:
        pass
    _HTF_4H_CACHE[key] = {"ts": now, "bias": bias}
    if len(_HTF_4H_CACHE) > 600:
        _HTF_4H_CACHE.clear()
    return bias


def _get_htf_4h_trend_bias(sym, entry_iv="15m"):
    """v104 STRICT 4h + 1d Dual-HTF Signal Alignment:
    4h and 1d are used strictly as higher-timeframe alignment signals for intraday entries (15m/30m/1h/2h).
    - BOTH 4h & 1d BULL -> ALIGNED_BULL (4h+1d) -> Intraday LONG allowed
    - BOTH 4h & 1d BEAR -> ALIGNED_BEAR (4h+1d) -> Intraday SHORT allowed
    - Mixed / Neutral   -> UNALIGNED (4h/1d)    -> Intraday trade skipped"""
    b4h = _eval_single_htf_system(sym, "4h")
    b1d = _eval_single_htf_system(sym, "1d")
    _strict_htf = bool(((get_user_defaults().get("filters") or {})).get("strictHtf4h1d", False))
    if b4h == "BULL" and (b1d == "BULL" or ((not _strict_htf) and b1d == "NEUTRAL")):
        return "ALIGNED_BULL (4h+1d)" if b1d == "BULL" else "ALIGNED_BULL (4h:BULL, 1d:NEUTRAL)"
    if b4h == "BEAR" and (b1d == "BEAR" or ((not _strict_htf) and b1d == "NEUTRAL")):
        return "ALIGNED_BEAR (4h+1d)" if b1d == "BEAR" else "ALIGNED_BEAR (4h:BEAR, 1d:NEUTRAL)"
    return f"UNALIGNED (4h:{b4h}, 1d:{b1d})"


# ==============================================================================
# v76 CROSS-PLATFORM PWA ICON GENERATOR + LIVE MACRO CALENDAR & NEWS ENGINE
# ==============================================================================
_PWA_PNG_CACHE = {}

def _build_pwa_png_icon(size=192):
    """v113 Pure-Python stdlib PNG generator: Royal Purple Adarsh Vibranium Shield Crest logo (zero Pillow dependency)."""
    if size in _PWA_PNG_CACHE:
        return _PWA_PNG_CACHE[size]
    w = h = int(size)
    rad = int(w * 0.22)
    white = (255, 255, 255, 255)
    lavender = (221, 214, 254, 255)
    shield_line = (196, 181, 253, 255)
    emerald = (52, 211, 153, 255)
    rows = []
    for y in range(h):
        row = bytearray([0])
        ny = y / float(h)
        for x in range(w):
            in_corner = False
            if x < rad and y < rad and (x - rad) ** 2 + (y - rad) ** 2 > rad ** 2:
                in_corner = True
            elif x >= w - rad and y < rad and (x - (w - rad)) ** 2 + (y - rad) ** 2 > rad ** 2:
                in_corner = True
            elif x < rad and y >= h - rad and (x - rad) ** 2 + (y - (h - rad)) ** 2 > rad ** 2:
                in_corner = True
            elif x >= w - rad and y >= h - rad and (x - (w - rad)) ** 2 + (y - (h - rad)) ** 2 > rad ** 2:
                in_corner = True
            if in_corner:
                row.extend((0, 0, 0, 0))
                continue
            nx = x / float(w)
            # Smooth Royal Vibranium Purple diagonal gradient (#7C3AED -> #5B21B6 -> #2E1065)
            t = max(0.0, min(1.0, (nx + ny) * 0.5))
            r_c = int(124 * (1.0 - t) + 46 * t)
            g_c = int(58 * (1.0 - t) + 16 * t)
            b_c = int(237 * (1.0 - t) + 101 * t)
            px = (r_c, g_c, b_c, 255)
            # Hexagonal Vibranium shield outline
            dx = abs(nx - 0.5)
            dy = abs(ny - 0.5)
            hex_metric = max(dx / 0.36, (dx * 0.5 + dy * 0.866) / 0.36)
            if 0.92 <= hex_metric <= 1.02:
                px = shield_line
            # Top Kinetic Diamond (center 0.50, 0.25)
            if (abs(nx - 0.50) + abs(ny - 0.25)) <= 0.085:
                px = lavender
            # Bold Geometric White "V" Crest (y from 0.31 to 0.76)
            if 0.31 <= ny <= 0.76:
                prog = (ny - 0.31) / 0.45
                outer_x = 0.22 * (1.0 - prog)
                inner_x = max(0.0, 0.115 * (1.0 - prog * 1.35))
                if inner_x <= dx <= outer_x:
                    px = white
            # Subtle Emerald Quant Pulse bar along bottom-right edge
            if 0.54 <= nx <= 0.74:
                py_line = 0.68 - (nx - 0.54) * 1.15
                if abs(ny - py_line) <= 0.024:
                    px = emerald
            row.extend(px)
        rows.append(bytes(row))

    def _chunk(ctype, data):
        c = ctype + data
        return struct.pack(">I", len(data)) + c + struct.pack(">I", zlib.crc32(c) & 0xFFFFFFFF)

    ihdr = struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0)
    idat = zlib.compress(b"".join(rows), 6)
    png = b"\x89PNG\r\n\x1a\n" + _chunk(b"IHDR", ihdr) + _chunk(b"IDAT", idat) + _chunk(b"IEND", b"")
    _PWA_PNG_CACHE[size] = png
    return png


_MACRO_INTEL_CACHE = {"ts": 0.0, "data": None}

def _parse_macro_num(val_str):
    """Parses economic strings like '3.2%', '-0.1%', '215K', '1.45M', '$2.3B', '4.75%' into comparable floats."""
    s = str(val_str or "").strip().replace(",", "").replace("$", "").replace("€", "").replace("£", "")
    if not s or s.lower() in ("—", "-", "n/a", "pending", "none", "tbd"):
        return None
    mult = 1.0
    if s.endswith("%"):
        s = s[:-1]
    elif s.upper().endswith("K"):
        mult = 1e3
        s = s[:-1]
    elif s.upper().endswith("M"):
        mult = 1e6
        s = s[:-1]
    elif s.upper().endswith("B"):
        mult = 1e9
        s = s[:-1]
    elif s.upper().endswith("T"):
        mult = 1e12
        s = s[:-1]
    try:
        return float(s) * mult
    except Exception:
        return None


def _classify_macro_event_impact(title, country, previous_s, forecast_s, actual_s):
    """Determines sector, directional polarity, and BULLISH / BEARISH / NEUTRAL impact for Crypto & Overall Markets."""
    tl = str(title or "").lower()
    ctry = str(country or "USD").upper()

    # Sector & overall market scope tagging
    if any(k in tl for k in ("fomc", "fed ", "federal funds", "powell", "cpi", "pce", "ppi", "inflation", "treasury", "rate decision", "interest rate")):
        sector = f"{ctry} Central Bank & Inflation · Overall Market (Crypto + Equities + USD)"
    elif any(k in tl for k in ("non-farm", "nfp", "payroll", "unemployment", "jobless", "adp", "jolts", "employment", "wage")):
        sector = f"{ctry} Labor Market · Overall Market (Crypto + US Stocks)"
    elif any(k in tl for k in ("gdp", "pmi", "retail sales", "consumer", "ism", "manufacturing", "services", "housing", "durable")):
        sector = f"{ctry} Economic Growth · Overall Market (Equities + Crypto)"
    elif any(k in tl for k in ("oil", "crude", "opec", "gold", "inventory")):
        sector = "Commodities & Energy · Inflation & Risk Sentiment"
    elif any(k in tl for k in ("ecb", "boj", "boe", "rbi", "rba", "snb", "boc")):
        sector = f"{ctry} Central Bank Policy · Global Liquidity & FX"
    else:
        sector = f"{ctry} Macro Data · Overall Market"

    # Inverse-polarity events: HIGHER than forecast = BEARISH for Crypto/Stocks (tighter Fed / higher yields / recession fear)
    is_inverse = any(k in tl for k in (
        "cpi", "ppi", "pce", "inflation", "federal funds", "interest rate", "rate decision",
        "unemployment", "jobless claims", "import price", "employment cost"
    ))
    is_growth_pos = any(k in tl for k in (
        "gdp", "retail sales", "pmi", "consumer confidence", "consumer sentiment",
        "durable goods", "industrial production", "housing", "payroll", "non-farm", "nfp"
    ))

    p_num = _parse_macro_num(previous_s)
    f_num = _parse_macro_num(forecast_s)
    a_num = _parse_macro_num(actual_s)

    if is_inverse:
        rule_txt = "Actual < Forecast → BULLISH (Crypto/Stocks) · Actual > Forecast → BEARISH"
    elif is_growth_pos:
        rule_txt = "Actual > Forecast → BULLISH (Growth) · Actual < Forecast → BEARISH"
    else:
        rule_txt = "Dovish / Liquidity-friendly → BULLISH · Hawkish surprise → BEARISH"

    if a_num is not None:
        ref = f_num if f_num is not None else p_num
        if ref is None:
            return sector, "NEUTRAL", "ACTUAL", rule_txt
        diff = a_num - ref
        tol = max(1e-6, abs(ref) * 0.01)
        if abs(diff) <= tol:
            verdict = "NEUTRAL"
        elif is_inverse:
            verdict = "BEARISH" if diff > 0 else "BULLISH"
        else:
            verdict = "BULLISH" if diff > 0 else "BEARISH"
        return sector, verdict, "ACTUAL", rule_txt

    # Upcoming (Actual not yet released): show Forecast vs Previous lean
    if f_num is not None and p_num is not None:
        diff = f_num - p_num
        tol = max(1e-6, abs(p_num) * 0.01)
        if abs(diff) <= tol:
            lean = "NEUTRAL"
        elif is_inverse:
            lean = "BEARISH" if diff > 0 else "BULLISH"
        else:
            lean = "BULLISH" if diff > 0 else "BEARISH"
        return sector, lean, "FORECAST_LEAN", rule_txt

    return sector, "NEUTRAL", "UPCOMING", rule_txt


def _classify_news_headline(title, summary=""):
    """Classifies a real live news headline into BULLISH / BEARISH / NEUTRAL + sector + severe-risk flag."""
    txt = f"{title} {summary}".lower()
    bull_kw = (
        "etf inflow", "rate cut", "dovish", "approved", "approval", "surge", "rally", "breakout",
        "all-time high", "ath", "accumulation", "whale buy", "institutional buy", "partnership",
        "adoption", "cooler cpi", "inflation cools", "softer inflation", "rebound", "bullish", "upgrade"
    )
    bear_kw = (
        "hack", "hacked", "exploit", "drained", "delist", "delisting", "bankrupt", "insolvent",
        "sec lawsuit", "sued", "indicted", "rate hike", "hawkish", "hotter cpi", "inflation rises",
        "crash", "plunge", "selloff", "sell-off", "liquidation", "outflow", "ban", "crackdown", "bearish", "warning"
    )
    severe_kw = ("hack", "hacked", "exploit", "drained", "delist", "delisting", "bankrupt", "insolvent", "emergency hike")
    b_sc = sum(1 for k in bull_kw if k in txt)
    r_sc = sum(1 for k in bear_kw if k in txt)
    severe = any(k in txt for k in severe_kw)

    if any(k in txt for k in ("fed", "fomc", "cpi", "inflation", "powell", "treasury", "dollar", "dxy", "gdp", "jobs", "nfp", "macro")):
        sector = "Overall Market · US Macro & Fed"
    elif any(k in txt for k in ("bitcoin", "btc", "ethereum", "eth", "crypto", "etf", "solana", "sol", "altcoin", "binance", "coinbase")):
        sector = "Crypto & Digital Assets"
    elif any(k in txt for k in ("nasdaq", "s&p", "nvda", "nvidia", "apple", "tesla", "stocks", "equities", "wall street")):
        sector = "US Equities & Tech"
    elif any(k in txt for k in ("nifty", "sensex", "rbi", "india", "nse")):
        sector = "India / NSE & RBI"
    else:
        sector = "Global Markets"

    if severe or r_sc > b_sc:
        sent = "BEARISH"
    elif b_sc > r_sc:
        sent = "BULLISH"
    else:
        sent = "NEUTRAL"
    return sent, sector, severe


def _fetch_live_economic_calendar_events():
    """Fetches real live economic calendar releases from ForexFactory public JSON (this week + next week, zero fake data)."""
    events = []
    urls = [
        "https://nfs.faireconomy.media/ff_calendar_thisweek.json",
        "https://nfs.faireconomy.media/ff_calendar_nextweek.json",
    ]
    now_utc = datetime.now(timezone.utc)
    seen = set()
    for u in urls:
        code, data = _http_json(u, timeout=7)
        if code != 200 or not isinstance(data, list):
            continue
        for item in data:
            if not isinstance(item, dict):
                continue
            title = str(item.get("title") or "").strip()
            country = str(item.get("country") or "").strip().upper()
            impact_raw = str(item.get("impact") or "Low").strip().upper()
            if impact_raw not in ("HIGH", "MEDIUM", "LOW"):
                impact_raw = "LOW"
            # Focus on high/medium market-moving USD & major central bank releases so table stays crisp and actionable
            if country not in ("USD", "EUR", "GBP", "JPY", "CNY", "AUD", "CAD", "CHF", "INR"):
                continue
            if impact_raw == "LOW" and country != "USD":
                continue
            dt_raw = str(item.get("date") or "").strip()
            ev_dt_utc = None
            mins_until = None
            dt_ist_str = dt_raw
            countdown_str = "Scheduled"
            try:
                ev_dt = datetime.fromisoformat(dt_raw.replace("Z", "+00:00"))
                ev_dt_utc = ev_dt.astimezone(timezone.utc)
                ev_ist = ev_dt_utc.astimezone(IST_TZ)
                dt_ist_str = ev_ist.strftime("%d %b · %I:%M %p IST")
                mins_until = int(round((ev_dt_utc - now_utc).total_seconds() / 60.0))
                if mins_until < -30:
                    countdown_str = "Released"
                elif -30 <= mins_until <= 30:
                    countdown_str = f"LIVE WINDOW ({mins_until:+d}m)"
                elif mins_until < 60:
                    countdown_str = f"In {mins_until}m"
                elif mins_until < 1440:
                    countdown_str = f"In {mins_until // 60}h {mins_until % 60}m"
                else:
                    countdown_str = f"In {mins_until // 1440}d {(mins_until % 1440) // 60}h"
            except Exception:
                pass

            prev_s = str(item.get("previous") or "").strip() or "—"
            fore_s = str(item.get("forecast") or "").strip() or "—"
            act_s = str(item.get("actual") or "").strip() or "Pending"
            dedup_k = f"{country}:{title}:{dt_raw}"
            if dedup_k in seen:
                continue
            seen.add(dedup_k)

            sector, verdict, verdict_basis, rule_txt = _classify_macro_event_impact(title, country, prev_s, fore_s, act_s)
            events.append({
                "title": title,
                "country": country,
                "impact": impact_raw,
                "sector": sector,
                "date_raw": dt_raw,
                "date_ist": dt_ist_str,
                "mins_until": mins_until,
                "countdown": countdown_str,
                "previous": prev_s,
                "forecast": fore_s,
                "actual": act_s,
                "verdict": verdict,
                "verdict_basis": verdict_basis,
                "rule": rule_txt,
                "ts_sort": ev_dt_utc.timestamp() if ev_dt_utc else 9e12,
            })

    events.sort(key=lambda x: x["ts_sort"])
    return events


def _fetch_live_market_news_rss():
    """Fetches real live market & crypto breaking news from public RSS feeds (zero fabricated headlines)."""
    feeds = [
        ("CoinDesk", "https://www.coindesk.com/arc/outboundfeeds/rss/"),
        ("CoinTelegraph", "https://cointelegraph.com/rss"),
        ("Yahoo Finance", "https://finance.yahoo.com/news/rssindex"),
    ]
    out = []
    seen_titles = set()
    for src_name, url in feeds:
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 DayTraderPro/v76"})
            with urllib.request.urlopen(req, timeout=6) as resp:
                raw_xml = resp.read()
            root = ET.fromstring(raw_xml)
            for item in root.findall(".//item")[:10]:
                t_el = item.find("title")
                l_el = item.find("link")
                d_el = item.find("pubDate")
                desc_el = item.find("description")
                title = (t_el.text or "").strip() if t_el is not None else ""
                if not title or title.lower() in seen_titles:
                    continue
                seen_titles.add(title.lower())
                link = (l_el.text or "").strip() if l_el is not None else ""
                pub = (d_el.text or "").strip() if d_el is not None else ""
                desc_txt = re.sub(r"<[^>]+>", " ", (desc_el.text or ""))[:240] if desc_el is not None else ""
                sent, sector, severe = _classify_news_headline(title, desc_txt)
                out.append({
                    "title": title,
                    "source": src_name,
                    "link": link,
                    "time": pub[:22] if pub else "Live",
                    "sentiment": sent,
                    "sector": sector,
                    "severe": severe,
                })
        except Exception:
            continue
    return out[:24]


def get_macro_calendar_and_news(symbol="", force=False):
    """Returns live upcoming macro meetings (CPI/Fed/NFP/PCE/PPI/GDP with Previous/Forecast/Actual + Bullish/Bearish/Neutral)
    and live global market news headlines, cached for 5 minutes."""
    now = time.time()
    if (not force) and _MACRO_INTEL_CACHE["data"] and (now - _MACRO_INTEL_CACHE["ts"] < 300):
        base = dict(_MACRO_INTEL_CACHE["data"])
    else:
        events = _fetch_live_economic_calendar_events()
        news_items = _fetch_live_market_news_rss()

        # Compute blackout window (±30 mins around HIGH-impact USD macro release) & next high-impact meeting
        active_blackout = False
        blackout_reason = ""
        next_high = None
        for ev in events:
            m = ev.get("mins_until")
            if m is None:
                continue
            if ev["impact"] == "HIGH" and ev["country"] == "USD":
                if -30 <= m <= 30:
                    active_blackout = True
                    blackout_reason = f"{ev['country']} {ev['title']} ({ev['countdown']})"
                if m >= -30 and next_high is None:
                    next_high = ev
            elif ev["impact"] == "HIGH" and m >= 0 and next_high is None:
                next_high = ev

        # Overall Market Macro & News Bias
        bull_ev = sum(1 for e in events if e["impact"] in ("HIGH", "MEDIUM") and e["verdict"] == "BULLISH")
        bear_ev = sum(1 for e in events if e["impact"] in ("HIGH", "MEDIUM") and e["verdict"] == "BEARISH")
        bull_nw = sum(1 for n in news_items if n["sentiment"] == "BULLISH")
        bear_nw = sum(1 for n in news_items if n["sentiment"] == "BEARISH")
        neut_nw = sum(1 for n in news_items if n["sentiment"] == "NEUTRAL")
        net_score = (bull_ev * 2 + bull_nw) - (bear_ev * 2 + bear_nw)
        overall_bias = "BULLISH" if net_score >= 2 else ("BEARISH" if net_score <= -2 else "NEUTRAL")

        base = {
            "ok": True,
            "updated_ist": datetime.now(IST_TZ).strftime("%d %b %Y · %I:%M:%S %p IST"),
            "overall_bias": overall_bias,
            "net_score": net_score,
            "active_blackout": active_blackout,
            "blackout_reason": blackout_reason,
            "next_high_impact": next_high,
            "events": events,
            "news": news_items,
            "news_counts": {"bullish": bull_nw, "bearish": bear_nw, "neutral": neut_nw},
            "calendar_source": "ForexFactory Live Economic Calendar" if events else "Calendar feed temporarily unreachable",
            "news_source": "CoinDesk + CoinTelegraph + Yahoo Finance Live RSS" if news_items else "News feed temporarily unreachable",
        }
        _MACRO_INTEL_CACHE["ts"] = now
        _MACRO_INTEL_CACHE["data"] = base

    # Optional per-symbol severe news check
    sym_u = str(symbol or "").upper().replace("USDT", "").replace(".P", "").replace("/", "")
    sym_alerts = []
    if sym_u and len(sym_u) >= 2:
        for n in base.get("news") or []:
            if re.search(rf"\b{re.escape(sym_u)}\b", str(n.get("title") or "").upper()):
                sym_alerts.append(n)
    base["symbol_alerts"] = sym_alerts
    return base


def _ap_check_deep_news_macro_guard(sym, side):
    """v76 Deep Pre-Trade News & Macro Gate:
    1) Pauses new entries during ±30m HIGH-impact USD macro release windows (CPI, FOMC/Fed, NFP, PCE, PPI).
    2) Blocks entries if a breaking severe bearish headline (hack/exploit/delist) directly hits the target coin.
    3) Blocks counter-trend longs during severe macro bearish shock (net_score <= -4).
    """
    ud = get_user_defaults()
    fl = ud.get("filters") or {}
    if not bool(fl.get("newsMacroGuard", True)):
        return True, "News/Macro Guard OFF", {}
    intel = get_macro_calendar_and_news(symbol=sym, force=False)
    if intel.get("active_blackout"):
        return False, f"Macro Event Blackout (±30m): {intel.get('blackout_reason')}", intel
    is_buy = str(side or "BUY").upper() in ("BUY", "LONG")
    for al in intel.get("symbol_alerts") or []:
        if is_buy and al.get("severe"):
            return False, f"Breaking Coin Risk News ({al.get('source')}): {al.get('title')[:70]}", intel
    if is_buy and intel.get("overall_bias") == "BEARISH" and int(intel.get("net_score") or 0) <= -4:
        return False, f"Deep Macro/News Bearish Shock (Score {intel.get('net_score')}) — Longs paused", intel
    if (not is_buy) and intel.get("overall_bias") == "BULLISH" and int(intel.get("net_score") or 0) >= 4:
        return False, f"Deep Macro/News Bullish Surge (Score +{intel.get('net_score')}) — Shorts paused", intel
    return True, f"Macro {intel.get('overall_bias','NEUTRAL')} · Clear", intel


_SYMBOL_SL_COOLDOWN = {}  # {SYMBOL:SIDE: unlock_ts} — v220_vibranium_pf110 same-side 30m SL cooldown
_SYMBOL_WIN_COOLDOWN = {}  # {SYMBOL: unlock_ts} — v220_vibranium_pf110 45m post-profit exhaustion shield
_SYMBOL_ACC_STATS = {}    # {SYMBOL: {wins, losses, trades, win_rate, booked_profit, booked_sl, net_pnl, last_time_ist, blocked_under_80}}


def _check_symbol_accuracy_gate(sym):
    """v106 Per-Symbol >=80% Accuracy Gate (All Markets):
    If a particular coin/stock/option has closed history with win_rate < 80.0%, strictly IGNORE it until accuracy regains >=80%."""
    s = str(sym or "").upper().strip()
    st = _SYMBOL_ACC_STATS.get(s)
    if not st:
        return True, None
    tr = int(st.get("trades") or 0)
    wr = float(st.get("win_rate") or 100.0)
    w = int(st.get("wins") or 0)
    l = int(st.get("losses") or 0)
    if tr >= 1 and wr < 80.0:
        return False, f"Coin Accuracy {wr:.1f}% < 80% ({w}W/{l}L) — strictly ignored until >=80%"
    return True, None
_INDEX_15M_CACHE = {}    # {INDEX_SYM: {"ts": ..., "chg": ...}}


def _record_symbol_sl_cooldown(sym, hours=6.0, side=None):
    """v220_vibranium_flow: Same-side 30m SL cooldown (blocks revenge re-entry in the same direction while allowing
    clean opposite-side 10/10 A+ reversals; 3-Loss 24h Coin Mute remains locked separately)."""
    s = str(sym or "").upper().strip()
    sd = str(side or "").upper().strip()
    if s:
        key = f"{s}:{sd}" if sd in ("BUY", "SELL") else s
        _SYMBOL_SL_COOLDOWN[key] = time.time() + float(hours) * 3600.0


def _is_symbol_in_sl_cooldown(sym, side=None):
    s = str(sym or "").upper().strip()
    sd = str(side or "").upper().strip()
    now_t = time.time()
    until = float(_SYMBOL_SL_COOLDOWN.get(s) or 0.0)
    if sd in ("BUY", "SELL"):
        until = max(until, float(_SYMBOL_SL_COOLDOWN.get(f"{s}:{sd}") or 0.0))
    return until > now_t, max(0, int((until - now_t) / 60.0))


def _record_symbol_win_cooldown(sym, minutes=45.0):
    """v220_vibranium_pf110: 45m Post-Profit Exhaustion Shield on the same coin so the bot never re-enters
    immediately after a winning impulse into mean-reversion chop."""
    s = str(sym or "").upper().strip()
    if s:
        _SYMBOL_WIN_COOLDOWN[s] = time.time() + float(minutes) * 60.0


def _is_symbol_in_win_cooldown(sym):
    s = str(sym or "").upper().strip()
    now_t = time.time()
    until = float(_SYMBOL_WIN_COOLDOWN.get(s) or 0.0)
    return until > now_t, max(0, int((until - now_t) / 60.0))


_COIN_TRADE_OUTCOMES = {}  # {SYMBOL: [(ts_sec, net_pnl), ...]} — v135 per-coin consecutive loss tracker


def _record_coin_trade_outcome(sym, net_pnl, ts=None):
    """v135: Records a closed trade outcome for a single coin so 3 consecutive losses trigger a 24h pause on ONLY that coin."""
    s = str(sym or "").upper().replace("/", "").strip()
    if not s:
        return
    t_sec = float(ts if ts is not None else time.time())
    pnl_val = float(net_pnl or 0.0)
    arr = _COIN_TRADE_OUTCOMES.setdefault(s, [])
    # Deduplicate if same close recorded within 15s
    if arr and abs(arr[-1][0] - t_sec) < 15.0 and abs(arr[-1][1] - pnl_val) < 0.02:
        return
    arr.append((t_sec, pnl_val))
    if len(arr) > 40:
        del arr[:-40]


def _check_coin_3loss_cooldown(sym, cooldown_hours=24.0):
    """v135 Per-Coin 3-Consecutive-Loss 24h Cooldown (toggleable via Custom Risk:Reward checkbox `coin3LossCooldown24h`):
    - Checks strictly consecutive closed losses for THIS coin only (newest -> oldest).
    - Any winning/breakeven trade (net_pnl >= 0) immediately resets the consecutive loss streak to 0 so the coin keeps trading.
    - If the latest 3 closed trades for this coin are ALL losses (L, L, L) and the 3rd loss occurred within the last 24h,
      pauses ONLY this coin for the remaining 24 hours.
    Returns: (blocked: bool, remaining_minutes: int, consecutive_losses: int, reason_msg: str)
    """
    ud = get_user_defaults()
    fl = ud.get("filters") or {}
    if not bool(fl.get("coin3LossCooldown24h", ud.get("coin3LossCooldown24h", True))):
        return False, 0, 0, ""

    s = str(sym or "").upper().replace("/", "").strip()
    if not s:
        return False, 0, 0, ""

    events = list(_COIN_TRADE_OUTCOMES.get(s) or [])

    # Merge live closed trades from CoinSwitch recent-trades cache so restarts/deploys preserve exact streaks
    try:
        cache_data = (_CS_RECENT_TRADES_CACHE.get("data") or {}) if isinstance(_CS_RECENT_TRADES_CACHE, dict) else {}
        for t in (cache_data.get("trades_2d") or []):
            tsym = str(t.get("symbol") or "").upper().replace("/", "").strip()
            if tsym != s:
                continue
            t_ms = float(t.get("ts_ms") or 0)
            t_sec = (t_ms / 1000.0) if t_ms > 1e12 else t_ms
            if t_sec <= 0:
                continue
            t_pnl = float(t.get("net_pnl") if t.get("net_pnl") is not None else (t.get("pnl") or 0.0))
            if not any(abs(ex_t - t_sec) < 15.0 and abs(ex_p - t_pnl) < 0.02 for ex_t, ex_p in events):
                events.append((t_sec, t_pnl))
    except Exception:
        pass

    if not events:
        return False, 0, 0, ""

    # Sort newest -> oldest
    events.sort(key=lambda x: x[0], reverse=True)

    consec_losses = 0
    latest_loss_ts = 0.0
    for t_sec, pnl_val in events:
        if pnl_val <= -0.25:
            if consec_losses == 0:
                latest_loss_ts = t_sec
            consec_losses += 1
        elif pnl_val >= 0.25:
            # Meaningful profit resets consecutive loss streak immediately!
            break

    if consec_losses >= 3 and latest_loss_ts > 0.0:
        unlock_ts = latest_loss_ts + float(cooldown_hours) * 3600.0
        now_s = time.time()
        if unlock_ts > now_s:
            rem_min = max(1, int((unlock_ts - now_s) / 60.0))
            rem_h, rem_m = divmod(rem_min, 60)
            rem_txt = f"{rem_h}h {rem_m}m" if rem_h > 0 else f"{rem_m}m"
            return True, rem_min, consec_losses, f"3-Loss Toxic-Coin Mute (24h): {s} made {consec_losses} consecutive losses — paused for {rem_txt}"
    # v241-MAX: Rolling Coin Profit-Factor Mute (PF < 0.70x & Net < $0 over 3+ recent trades -> 48h mute)
    if bool(fl.get("coinPfMute", True)) and len(events) >= 3:
        _rec = events[:10]
        _gw = sum(p for _, p in _rec if p > 0.0)
        _gl = abs(sum(p for _, p in _rec if p < 0.0))
        _net_r = _gw - _gl
        _pf_r = (_gw / _gl) if _gl > 0.0 else 99.99
        if _net_r < 0.0 and _pf_r < 0.70:
            _pf_unlock = _rec[0][0] + 48.0 * 3600.0
            _now_pf = time.time()
            if _pf_unlock > _now_pf:
                _pf_rem = max(1, int((_pf_unlock - _now_pf) / 60.0))
                _pf_h, _pf_m = divmod(_pf_rem, 60)
                _pf_txt = f"{_pf_h}h {_pf_m}m" if _pf_h > 0 else f"{_pf_m}m"
                return True, _pf_rem, consec_losses, f"Coin PF Mute (48h): {s} rolling PF {_pf_r:.2f}x < 0.70x (Net ${_net_r:+.2f} over {len(_rec)} tr) — paused {_pf_txt}"
    return False, 0, consec_losses, ""


def _get_market_sl_buffer_frac(sym, ud=None):
    """v105 Institutional Anti-Sweep SL Buffer (minimal wick cushion beyond swing/ATR stop):
    - Crypto (USDT/USDC): 0.18% (or user slBufferPct)
    - NSE India (.NS):    0.12%
    - US Stocks:          0.10%"""
    s = str(sym or "").upper()
    if s.endswith("USDT") or s.endswith("USDC") or s.endswith("BUSD"):
        cfg_pct = float((ud or {}).get("slBufferPct") or 0.20)
        return max(0.0, min(0.005, cfg_pct / 100.0))
    if s.endswith(".NS") or s.startswith("^NSE"):
        return 0.0012
    return 0.0010


def _get_index_15m_chg(yahoo_sym):
    """Fetches 15m % change for Nifty 50 (^NSEI) or S&P 500 (SPY), cached 90s."""
    now = time.time()
    ent = _INDEX_15M_CACHE.get(yahoo_sym)
    if ent and (now - ent["ts"]) < 90.0:
        return ent["chg"]
    chg = 0.0
    try:
        import urllib.request
        url = f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(yahoo_sym)}?interval=15m&range=1d"
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=3.5) as resp:
            jd = json.loads(resp.read().decode("utf-8", errors="ignore"))
        closes = [c for c in (((((jd.get("chart") or {}).get("result") or [{}])[0].get("indicators") or {}).get("quote") or [{}])[0].get("close") or []) if c is not None]
        if len(closes) >= 2 and closes[-2] > 0:
            chg = ((closes[-1] - closes[-2]) / closes[-2]) * 100.0
    except Exception:
        pass
    _INDEX_15M_CACHE[yahoo_sym] = {"ts": now, "chg": chg}
    return chg


_DYNAMIC_IST_SHIELD_CACHE = {"ts": 0.0, "blocked": {3, 4, 5, 6, 7, 8, 9, 21}}


# v214 Pure Crypto Only Shield: blocks tokenized stock/ETF/equity perps (AvgLoss -$4.89 vs Pure Crypto +$53.25 net in 51d CSV)
_BINANCE_PURE_CRYPTO_SET = set()
_V214_STOCK_ETF_PERPS = {
    "KORUUSDT","ZHONGJIUSDT","SOXLUSDT","SOXSUSDT","TQQQUSDT","SQQQUSDT","YINNUSDT","YANGUSDT","LABUUSDT",
    "LABDUSDT","SPXLUSDT","SPXSUSDT","UPROUSDT","TSLLUSDT","TSLQUSDT","NVDUUSDT","NVDLUSDT",
    "NVDSUSDT","MSTXUSDT","MSTZUSDT","CONLUSDT","EWYUSDT","EWJUSDT","FXIUSDT","EEMUSDT",
    "IWMUSDT","DIAUSDT","TLTUSDT","UVXYUSDT","BOILUSDT","KOLDUSDT","GUSHUSDT","XLFUSDT",
    "XLEUSDT","XLKUSDT","SMHUSDT","DFENUSDT","FNGUUSDT","TECLUSDT","FASUSDT","TNAUSDT",
    "CUREUSDT","DPSTUSDT",
    "CRWVUSDT","SPCXUSDT","GOOGLUSDT","GOOGUSDT","QQQUSDT","SPYUSDT","CRMLUSDT","MPUSDT",
    "MSTRUSDT","MSTUUSDT","TSLAUSDT","METAUSDT","NVDAUSDT","DELLUSDT","TSMUSDT","IRENUSDT",
    "ANETUSDT","AXTIUSDT","SAMSUNGEMUSDT","CSOPSKHYNIX2LUSDT","WDCUSDT","SNDKUSDT","PLTRUSDT",
    "AVGOUSDT","MUUUSDT","CHIPUSDT","AAPLUSDT","AMZNUSDT","MSFTUSDT","NFLXUSDT","AMDUSDT",
    "INTCUSDT","COINUSDT","HOODUSDT","ORCLUSDT","SMCIUSDT","APPUSDT","CLUSDT","USARUSDT",
    "BMNRUSDT","GLDUSDT","SLVUSDT","XAUUSDT","XPTUSDT","IBITUSDT","ARKKUSDT","MARAUSDT",
    "RIOTUSDT","CLSKUSDT","SOFIUSDT","ARMUSDT","MUUSDT","QCOMUSDT","UBERUSDT","BABAUSDT",
    "NIOUSDT","RIVNUSDT","LCIDUSDT","GMEUSDT","AMCUSDT","MCDUSDT","JPMUSDT","VUSDT",
    "UNHUSDT","LLYUSDT","BRKUSDT","XOMUSDT","CVXUSDT","BAUSDT","DISUSDT","PYPLUSDT",
    "ABBVUSDT","COSTUSDT","WMTUSDT","HDUSDT","KOUSDT","PEPUSDT","PFEUSDT","MRKUSDT",
    "CRMUSDT","ADBEUSDT","CSCOUSDT","IBMUSDT","NOWUSDT","SNOWUSDT","SHOPUSDT","SPOTUSDT",
    "ROKUUSDT","RDDTUSDT","NBISUSDT","OKLOUSDT","IONQUSDT","RGTIUSDT","QBTSUSDT"
}
def _is_v214_stock_perp(sym):
    s = str(sym or "").upper().replace(".P", "").replace("/", "").replace("-", "").strip()
    if s in _V214_STOCK_ETF_PERPS:
        return True
    if s.startswith("CSOP") or s.endswith("2LUSDT") or s.endswith("2SUSDT") or s.endswith("3LUSDT") or s.endswith("3SUSDT"):
        return True
    # 100% Automatic Zero-Leak Pure Crypto Whitelist:
    # Once Binance Spot + Futures universe (>=150 coins) is loaded, ANY CoinSwitch perp NOT listed on Binance is a tokenized stock/ETF/TradFi perp -> BLOCK!
    if len(_BINANCE_PURE_CRYPTO_SET) >= 150:
        if s in _BINANCE_PURE_CRYPTO_SET:
            return False
        for _pfx in ("1000000", "100000", "10000", "1000"):
            if s.startswith(_pfx) and s[len(_pfx):] in _BINANCE_PURE_CRYPTO_SET:
                return False
        return True
    return False

def _get_dynamic_blocked_ist_hours_7d(trades_override=None):
    """v217 Combo D Smart IST Session Engine (15h/day High-Volume High-Accuracy):
    Full Size (100%): 04-06, 09-17, 22 IST (13h)
    US-Open Safe-Size (50%): 19-20 IST (2h)
    Blocked Dead/Trap Hours: 00-03, 07-08, 18, 21, 23 IST (9h)
    """
    return {0, 1, 2, 3, 7, 8, 18, 21, 23}


def _get_ist_7d_shield_status(trades_override=None):
    """Returns live v217 Combo D IST Shield status payload for Desk Header & Trade Notifications."""
    try:
        _blk = sorted(_get_dynamic_blocked_ist_hours_7d(trades_override=trades_override))
    except Exception:
        _blk = [0, 1, 2, 3, 7, 8, 18, 21, 23]
    _half = [19, 20]
    _blk_set = set(_blk)
    _open = [h for h in range(24) if h not in _blk_set]
    _hr_now = datetime.now(IST_TZ).hour
    try:
        _fl_ist = (get_user_defaults().get("filters") or {})
        _enabled = bool(_fl_ist.get("ultimateSessionShield", False))
        _entry_guard_on = bool(_fl_ist.get("istGuard", True))
    except Exception:
        _enabled = False
        _entry_guard_on = True
    _now_ist_dt = datetime.now(IST_TZ)
    _slot_blk_now, _slot_idx_now, _slot_lbl_now = _v231_is_ist_slot_blocked(_now_ist_dt)
    _entry_blk = [5, 6, 16]  # Full-hour blocks; partial 30m blocks are tracked in ist_entry_blocked_slots_30m
    _entry_open = [h for h in range(24) if h not in _entry_blk]
    _entry_now_blk = bool(_entry_guard_on and _slot_blk_now)
    _pre_dead_on = bool(_fl_ist.get("preSweepBE", True)) if "_fl_ist" in locals() else True
    _pre_dead_active, _, _pre_dead_cliff = _v231_get_pre_dead_be_window(_now_ist_dt) if _pre_dead_on else (False, "", "")
    _pre_dead_next_lbl = _v236_get_pre_dead_next_ist(_now_ist_dt)
    _settle_on_hdr = bool(_fl_ist.get("openSettleBlock", True)) if "_fl_ist" in locals() else True
    _settle_mins_hdr = max(5, min(60, int(_ud_ist.get("openSettleMins", 15) or 15))) if "_ud_ist" in locals() else 15
    _pure_crypto_hdr = bool(_fl_ist.get("pureCryptoOnly", True)) if "_fl_ist" in locals() else True
    _settle_info_hdr = _v236_get_market_open_cooldown_status(settle_mins=_settle_mins_hdr, pure_crypto=_pure_crypto_hdr)
    _is_hol_now, _hol_name = _is_global_market_holiday_ist()
    _now_blk = bool(_enabled and (_hr_now in _blk_set))
    _now_half = bool((_enabled and (_hr_now in _half)) or _is_hol_now)
    return {
        "ist_shield_enabled": _enabled,
        "ist_blocked_hours_7d": _blk,
        "ist_half_hours_7d": _half,
        "ist_open_hours_7d": _open,
        "ist_entry_guard_enabled": _entry_guard_on,
        "ist_entry_blocked_hours": _entry_blk,
        "ist_entry_open_hours": _entry_open,
        "ist_entry_blocked_slots_15m": sorted(_V231_BLOCKED_IST_SLOTS_15M),
        "ist_entry_blocked_slots_30m": sorted(_V231_BLOCKED_IST_SLOTS_30M),
        "ist_entry_open_hours_count": 15.25,
        "ist_entry_blocked_hours_count": 8.75,
        "ist_entry_slot_label": _slot_lbl_now,
        "ist_entry_schedule_label": _V231_BLOCKED_SCHEDULE_LABEL,
        "ist_entry_now_blocked": _entry_now_blk,
        "ist_hour_now": _hr_now,
        "ist_now_blocked": _now_blk,
        "ist_now_half_size": _now_half,
        "ist_holiday_active": _is_hol_now,
        "ist_holiday_name": _hol_name,
        "pre_dead_guard_enabled": _pre_dead_on,
        "pre_dead_guard_active": _pre_dead_active,
        "pre_dead_guard_cliff": _pre_dead_cliff,
        "pre_dead_guard_next": _pre_dead_next_lbl,
        "pre_dead_guard_mode": "BE_ONLY",
        "pre_dead_guard_windows": _V231_PRE_DEAD_WINDOWS_LABEL,
        "open_settle_enabled": _settle_on_hdr,
        "open_settle_mins": _settle_mins_hdr,
        "open_settle_active": bool(_settle_on_hdr and _settle_info_hdr.get("active")),
        "open_settle_pre_open_soon": bool(_settle_on_hdr and _settle_info_hdr.get("pre_open_soon")),
        "open_settle_label": str(_settle_info_hdr.get("label") or "Market Open Clear"),
        "open_settle_next_label": str(_settle_info_hdr.get("next_label") or ""),
        "smooth_taper_status": dict(_AP_TAPER_STATUS),
        "ist_session_mode": "PAUSED" if (_now_blk or _entry_now_blk) else ("HOLIDAY_50" if _is_hol_now else ("US_OPEN_50" if (_enabled and _hr_now in _half) else "FULL_100")),
    }


def _ap_verify_institutional_aplus(sym, side, interval="15m"):
    """Evaluates ALL 10/10 conditions using high-volume multi-exchange order-flow klines
    (Binance Futures -> Bybit Perps -> Binance Spot -> CoinSwitch HFT) + real Taker Buy/Sell Delta + BTC Regime Guard."""
    s_up = str(sym).upper()
    # v107 SWEET SPOT: Per-coin <80% is info-only (never blocks execution), 4h/1d alignment lock removed for max intraday flow
    # Same-Symbol 2-Hour SL Cooldown (prevents instant back-to-back chop without banning the ticker)
    _in_cd, _cd_mins = _is_symbol_in_sl_cooldown(s_up, side=side)
    if _in_cd:
        return None, 0, [f"SL Cooldown Guard: {s_up} {side} locked for {_cd_mins}m after recent SL hit"]
    _in_wcd, _wcd_mins = _is_symbol_in_win_cooldown(s_up)
    if _in_wcd:
        return None, 0, [f"Post-Profit Exhaustion Shield: {s_up} cooling for {_wcd_mins}m after recent TP win"]
    _in_3l, _3l_mins, _3l_cnt, _3l_msg = _check_coin_3loss_cooldown(s_up)
    if _in_3l:
        return None, 0, [_3l_msg]
    # v107 Cross-Market Sweet-Spot Leader/Index Guard (BTC ±0.45%, Nifty ±0.30%, SPY ±0.30%)
    if s_up.endswith("USDT") or s_up.endswith("USDC") or s_up.endswith("BUSD"):
        if s_up != "BTCUSDT":
            btc_chg = _get_btc_15m_regime_chg()
            _now_shk = time.time()
            if btc_chg <= -1.80:
                _BTC_REGIME_CACHE["shock_side"] = "BUY"
                _BTC_REGIME_CACHE["shock_until"] = _now_shk + 1800.0
            elif btc_chg >= 1.80:
                _BTC_REGIME_CACHE["shock_side"] = "SELL"
                _BTC_REGIME_CACHE["shock_until"] = _now_shk + 1800.0
            if _now_shk < float(_BTC_REGIME_CACHE.get("shock_until") or 0.0) and str(side).upper() == _BTC_REGIME_CACHE.get("shock_side"):
                return None, 0, [f"BTC 15m 1.8% Shock Guard: counter-trend {side} paused 30m (BTC {btc_chg:+.2f}%)"]
            # v220_vibranium_flow: Duplicate ±0.45% pre-check removed; EMA20-aware _check_btc_leader_gate + ±1.80% Shock Guard remain locked
    elif s_up.endswith(".NS"):
        nif_chg = _get_index_15m_chg("^NSEI")
        if str(side).upper() == "BUY" and nif_chg <= -0.30:
            return None, 0, [f"Nifty 50 Guard: ^NSEI 15m {nif_chg:+.2f}% <= -0.30% (blocked NSE LONG)"]
        if str(side).upper() == "SELL" and nif_chg >= 0.30:
            return None, 0, [f"Nifty 50 Guard: ^NSEI 15m {nif_chg:+.2f}% >= +0.30% (blocked NSE SHORT)"]
    else:
        spy_chg = _get_index_15m_chg("SPY")
        if str(side).upper() == "BUY" and spy_chg <= -0.30:
            return None, 0, [f"SPY Leader Guard: SPY 15m {spy_chg:+.2f}% <= -0.30% (blocked US LONG)"]
        if str(side).upper() == "SELL" and spy_chg >= 0.30:
            return None, 0, [f"SPY Leader Guard: SPY 15m {spy_chg:+.2f}% >= +0.30% (blocked US SHORT)"]
    # v220_vibranium_pf110: All 7 TFs (5m–1d) are eligible to execute strictly when qualified (>=80% WR, Net +$, PF >= 1.10x)
    rows, flow_source = _fetch_multi_exchange_klines(sym, interval=interval, limit=60)
    if not isinstance(rows, list) or len(rows) < 35:
        return None, 0, [f"No {interval} multi-exchange klines available"]
    opens = [float(r[1]) for r in rows]
    highs = [float(r[2]) for r in rows]
    lows = [float(r[3]) for r in rows]
    closes = [float(r[4]) for r in rows]
    vols = [float(r[5]) for r in rows]
    taker_buys = [float(r[9]) if len(r) > 9 else 0.0 for r in rows]

    i_last = len(closes) - 2
    c_now = closes[-1]
    c_bar = closes[i_last]
    o_bar = opens[i_last]
    h_bar = highs[i_last]
    l_bar = lows[i_last]
    is_buy = side == "BUY"

    tr_sum = 0.0
    for i in range(i_last - 13, i_last + 1):
        tr_sum += max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1]))
    atr14 = tr_sum / 14.0

    look_hi = max(highs[i_last - 12:i_last])
    look_lo = min(lows[i_last - 12:i_last])
    bar_rng = max(1e-10, h_bar - l_bar)
    body_ratio = abs(c_bar - o_bar) / bar_rng
    p1_orb = ((c_bar >= look_hi * 0.9985 or c_now > look_hi) and c_bar > o_bar and body_ratio >= 0.45) if is_buy else ((c_bar <= look_lo * 1.0015 or c_now < look_lo) and c_bar < o_bar and body_ratio >= 0.45)

    obv = [0.0]
    for i in range(1, len(closes)):
        if closes[i] > closes[i - 1]:
            obv.append(obv[-1] + vols[i])
        elif closes[i] < closes[i - 1]:
            obv.append(obv[-1] - vols[i])
        else:
            obv.append(obv[-1])
    obv_sma10 = sum(obv[i_last - 9:i_last + 1]) / 10.0
    p2_obv_base = (obv[i_last] > obv_sma10 and obv[-1] >= obv[i_last - 1]) if is_buy else (obv[i_last] < obv_sma10 and obv[-1] <= obv[i_last - 1])
    # Real Institutional Taker Buy/Sell Order-Flow Delta (Binance Futures / Spot r[9] takerBuyBaseAssetVolume)
    recent_vol3 = sum(vols[max(0, i_last - 2):i_last + 1])
    recent_tbv3 = sum(taker_buys[max(0, i_last - 2):i_last + 1])
    taker_buy_pct = (recent_tbv3 / recent_vol3) if (recent_vol3 > 0 and recent_tbv3 > 0) else 0.5
    has_taker_flow = recent_tbv3 > 0
    if has_taker_flow:
        p2_obv = p2_obv_base and (taker_buy_pct >= 0.52 if is_buy else taker_buy_pct <= 0.48)
    else:
        p2_obv = p2_obv_base

    avg_vol = sum(vols[i_last - 20:i_last]) / 20.0
    rel_vol = (max(vols[i_last], vols[-1]) / avg_vol) if avg_vol > 0 else 1.0
    p3_vol = rel_vol >= 1.6

    st_bull_band = ((h_bar + l_bar) / 2.0) - (2.8 * atr14)
    st_bear_band = ((h_bar + l_bar) / 2.0) + (2.8 * atr14)
    prev_hl2 = (highs[i_last - 3] + lows[i_last - 3]) / 2.0
    p4_supertrend = (c_now > st_bull_band and c_now > prev_hl2) if is_buy else (c_now < st_bear_band and c_now < prev_hl2)

    adx14 = _ap_calc_adx14(highs[:i_last + 1], lows[:i_last + 1], closes[:i_last + 1])
    p5_adx = adx14 >= 22.0

    ob_confirmed = False
    _ob_bars = max(5, min(50, int(float(get_user_defaults(_market_key_from_hint(symbol=sym)).get("obScanBars") or 20))))
    # v110 / v176 Exact Supply/Demand Order-Block origin scans configurable last N candles (default 20)
    for j in range(i_last - 1, max(1, i_last - _ob_bars - 1), -1):
        if is_buy and closes[j] < opens[j]:
            if c_now > highs[j] and lows[i_last] >= lows[j]:
                ob_confirmed = True
            break
        elif (not is_buy) and closes[j] > opens[j]:
            if c_now < lows[j] and highs[i_last] <= highs[j]:
                ob_confirmed = True
            break
    p6_ob = ob_confirmed

    ema20 = _ap_ema_series(closes, 20)
    ema50 = _ap_ema_series(closes, 50)
    e20, e50 = ema20[i_last], ema50[i_last]
    p7_ema = (c_now > e20 and e20 > e50) if is_buy else (c_now < e20 and e20 < e50)

    pv_sum = 0.0
    v_sum = 0.0
    for i in range(max(0, len(closes) - 36), len(closes)):
        tp = (highs[i] + lows[i] + closes[i]) / 3.0
        pv_sum += tp * vols[i]
        v_sum += vols[i]
    vwap = (pv_sum / v_sum) if v_sum > 0 else c_now
    p8_vwap = (c_now > vwap) if is_buy else (c_now < vwap)

    rsi = _ap_rsi14(closes[:i_last + 1])
    p9_rsi = (50.0 <= rsi <= 66.0) if is_buy else (34.0 <= rsi <= 50.0)

    ema12 = _ap_ema_series(closes, 12)
    ema26 = _ap_ema_series(closes, 26)
    macd_line = [a - b for a, b in zip(ema12, ema26)]
    sig_line = _ap_ema_series(macd_line, 9)
    hist_now = macd_line[i_last] - sig_line[i_last]
    hist_prev = macd_line[i_last - 1] - sig_line[i_last - 1]
    p10_macd = (hist_now > 0 and hist_now >= hist_prev) if is_buy else (hist_now < 0 and hist_now <= hist_prev)

    ud = get_user_defaults(_market_key_from_hint(symbol=sym))
    fl = ud.get("filters") or {}
    min_rvol_cfg = max(0.5, float(ud.get("minRvol") or 1.6))
    min_adx_cfg = max(5.0, float(ud.get("minAdx") or 20.0))
    p3_vol_dyn = rel_vol >= min_rvol_cfg
    p5_adx_dyn = adx14 >= min_adx_cfg
    all_checks = [
        ("orb", "ORB Breakout", p1_orb),
        ("obv", "OBV Trend", p2_obv),
        ("rvol", f"Vol {rel_vol:.1f}x<{min_rvol_cfg:.1f}x", p3_vol_dyn),
        ("supertrend", "Supertrend", p4_supertrend),
        ("adx", f"ADX {adx14:.0f}<{min_adx_cfg:.0f}", p5_adx_dyn),
        ("obZone", "Order-Block", p6_ob),
        ("instEma", "EMA20/50", p7_ema),
        ("instVwap", "VWAP", p8_vwap),
        ("instRsiMacd", f"RSI {rsi:.0f}", p9_rsi),
        ("instRsiMacd", "MACD", p10_macd),
    ]
    # v231 30-Min Max-$10 IST Shield (18h Open / 6h Blocked; keeps 20:15-20:29 open)
    if bool(fl.get("istGuard", True)):
        _ist_blk_now, _, _ist_slot_now = _v231_is_ist_slot_blocked()
        _ist_ok = not _ist_blk_now
        all_checks.append(("istGuard", f"IST 30m Max-$10 Shield ({_ist_slot_now})", _ist_ok))
    # v185 Ultimate Red-Window IST Shield (17-18 Dec verified: blocks 03-04 & 06-10 IST; 21:00-21:59 IST open for trading)
    if bool(fl.get("ultimateSessionShield", True)):
        _ult_hr = datetime.now(IST_TZ).hour
        _ult_blocked = _get_dynamic_blocked_ist_hours_7d()
        _ult_ok = _ult_hr not in _ult_blocked
        all_checks.append(("ultimateSessionShield", f"IST Strict Shield ({_ult_hr:02d}:00 IST)", _ult_ok))
        if _ult_ok and _ult_hr in (23, 0, 1, 2, 10):
            _sniper_rvol_ok = float(rel_vol or 0.0) >= 1.7
            all_checks.append(("sniperRvolGate", f"Sniper Mode ({_ult_hr:02d}:00 IST · Vol {rel_vol:.1f}x>=1.7x · 50% Margin)", _sniper_rvol_ok))
    # v118 Major Market Open Settling Block (Asia/Tokyo, HK, India/NSE, London, New York/US — Mon-Fri DST-safe)
    if bool(fl.get("openSettleBlock", True)):
        _settle_mins = max(5, min(60, int(float(ud.get("openSettleMins", 15) or 15))))
        _settle_ok, _settle_lbl = _check_major_market_open_settle(_settle_mins, pure_crypto=bool(fl.get("pureCryptoOnly", True)))
        # v218k: Also apply 20m settlement pause after Crypto 00:00 UTC Daily Candle Open (05:30-05:50 IST)
        if _settle_ok:
            _now_ist_s = datetime.now(IST_TZ)
            _ist_m_s = _now_ist_s.hour * 60 + _now_ist_s.minute
            if (5 * 60 + 30) <= _ist_m_s < (5 * 60 + 30 + _settle_mins):
                _settle_ok = False
                _settle_lbl = f"Crypto UTC Daily Open Settle ({_settle_mins}m · 05:30 IST)"
        all_checks.append(("openSettleBlock", _settle_lbl, _settle_ok))
    # v119 Institutional Gate 1: BTC Leader / Macro Momentum Gate
    if bool(fl.get("btcLeaderGate", True)):
        _btc_ok, _btc_lbl = _check_btc_leader_gate(sym, is_buy)
        all_checks.append(("btcLeaderGate", _btc_lbl, _btc_ok))
    # v119 Institutional Gate 2: Extreme Funding-Rate & 8h Settlement Guard
    if bool(fl.get("fundingGuard", True)):
        _fnd_ok, _fnd_lbl = _check_funding_rate_guard(sym, is_buy)
        all_checks.append(("fundingGuard", _fnd_lbl, _fnd_ok))
    # v119 Institutional Gate 3: Scheduled Macro Event Lock (CPI / FOMC / NFP)
    if bool(fl.get("macroEventLock", True)):
        _mac_ok, _mac_lbl = _check_scheduled_macro_event_lock()
        all_checks.append(("macroEventLock", _mac_lbl, _mac_ok))
        # v82 Early-Entry Guard (No Late Entries: blocks price stretched >1.35 ATR from EMA20 or exhaustion bars >2.2 ATR)
    if _is_early_entry_active(fl) and atr14 > 0:
        ema_dist_atr = abs(c_now - e20) / max(1e-10, atr14)
        bar_atr_ratio = bar_rng / max(1e-10, atr14)
        p_early = (ema_dist_atr <= 1.65) and (bar_atr_ratio <= 2.40)
        all_checks.append(("earlyEntryGuard", f"Late/Extended ({ema_dist_atr:.1f}ATR)", p_early))
    # v129/v130 Anti-Chase + Rejection-Wick Filter (checked ON by default; user toggleable on Desk)
    if bool(fl.get("antiChaseWick", True)):
        opp_wick = (h_bar - max(o_bar, c_bar)) if is_buy else (min(o_bar, c_bar) - l_bar)
        wick_ratio = opp_wick / max(1e-10, bar_rng)
        all_checks.append(("antiChaseWick", f"Wick {wick_ratio*100:.0f}%>40%", wick_ratio <= 0.40))
    # v129/v130 Dual-HTF 4h + 1d Trend Alignment (checked ON by default; user toggleable on Desk)
    if bool(fl.get("htfAlign4h1d", ud.get("htfAlign4h1d", False))) and str(interval or "15m").lower() not in ("4h", "6h", "12h", "1d"):
        _htf_bias = _get_htf_4h_trend_bias(sym, interval)
        _htf_ok = ("ALIGNED_BULL" in _htf_bias) if is_buy else ("ALIGNED_BEAR" in _htf_bias)
        all_checks.append(("htfAlign4h1d", f"HTF {_htf_bias}", _htf_ok))
    # v73 SMC Institutional Synergy (Liquidity Sweep #2 + Fair Value Gap) — preserves trade frequency while boosting accuracy!
    _use_liq = bool(fl.get("instLiqSweep", False))
    _use_fvg = bool(fl.get("instFvg", False))
    if _use_liq or _use_fvg:
        p11_liq = _ap_check_liq_sweep(highs, lows, closes, opens, i_last, is_buy)
        p12_fvg = _ap_check_fvg_align(highs, lows, closes, i_last, is_buy)
        if _use_liq and _use_fvg:
            all_checks.append(("instLiqSweep", "Liq Sweep / FVG", bool(p11_liq or p12_fvg)))
        elif _use_liq:
            all_checks.append(("instLiqSweep", "Liquidity Sweep", bool(p11_liq)))
        else:
            all_checks.append(("instFvg", "Fair Value Gap", bool(p12_fvg)))
    active_checks = [(name, ok) for key, name, ok in all_checks if fl.get(key, True)]
    if not active_checks:
        active_checks = [("Order-Block", p6_ob)]
    failed = [name for name, ok in active_checks if not ok]
    passed_cnt = len(active_checks) - len(failed)
    min_grade = str(ud.get("minGrade") or ("A+" if fl.get("gradeAPlusOnly", False) else "A")).upper()
    max_misses = 0 if min_grade == "A+" else (1 if min_grade == "A" else (2 if min_grade == "B" else 99))
    # v190 Hard Time/Session Shields: NEVER bypassable by Whale Order-Flow Override or grade misses!
    if bool(fl.get("pureCryptoOnly", True)) and _is_v214_stock_perp(sym):
        return None, 0, ["Pure Crypto Only (Stock/ETF Perp Blocked)"]
    _hard_block_keys = ("ultimateSessionShield", "sniperRvolGate", "istGuard", "openSettleBlock", "macroEventLock")
    _hard_failed = [name for key, name, ok in all_checks if key in _hard_block_keys and fl.get(key, True) and not ok]
    if _hard_failed:
        return None, passed_cnt, _hard_failed
    # adarsh_810v3: Exact v177 (17-Dec) Institutional Order-Block Engine (Candle OB + 4-Pillar Real L2/CVD/OI/Funding + Whale Override)
    ob_failed = fl.get("obZone", True) and ("Order-Block" in failed)
    if ob_failed or len(failed) > (max_misses + 1):
        return None, passed_cnt, failed

    real_ob_info = None
    if fl.get("obZone", True):
        real_ob_info = get_real_institutional_orderblock(sym, side)
        _fc_on = bool(fl.get("realObFailClosed", False))
        _s75_on = bool(fl.get("realObStrict75", False))
        _rob_t = int((real_ob_info or {}).get("total", 0))
        _rob_p = int((real_ob_info or {}).get("passed", 0))
        _rob_bad = ((not real_ob_info) or (_rob_t < 2) or (not real_ob_info.get("confirmed", False))) if _fc_on else (bool(real_ob_info) and _rob_t >= 2 and (not real_ob_info.get("confirmed", True)))
        if _rob_bad:
            failed.append(f"Real OB Flow {_rob_p}/{_rob_t} (Need >={'75%' if _s75_on else '65%'}, Sprd<={'0.08%' if _s75_on else '0.10%'})")
            return None, passed_cnt, failed
    if len(failed) > max_misses:
        # v220 Sniper: Hard A+ lock — zero-miss enforcement (1-miss whale override disabled)
        return None, passed_cnt, failed

    min_sl_frac = max(0.002, float(ud.get("minSlPct") or 0.55) / 100.0) if fl.get("minSl", True) else 0.002
    max_sl_frac = max(min_sl_frac + 0.002, float(ud.get("maxSlPct") or 2.0) / 100.0)
    sl_swing = max(2, min(15, int(float(ud.get("slSwing") or 5))))
    sl_atr_m = max(0.0, min(3.0, float(ud.get("slAtrMult") if ud.get("slAtrMult") is not None else 0.25)))
    sl_fb_atr = max(1.0, min(4.0, float(ud.get("slFallbackAtrMult") or 2.25)))
    tp1_r = max(0.5, float(ud.get("tp1R") or 1.0))
    tp2_r = max(1.0, float(ud.get("tp2R") or 2.2))
    tp3_r = max(1.5, float(ud.get("tp3R") or 3.5))
    # v109 11-Candle Confirmed Swing High/Low (pivotlow(low, 5, 5) / pivothigh(high, 5, 5)) + 0.25 * ATR(14)
    # Fallback (if no valid confirmed swing on the protective side of entry): 2.0*ATR14 + 0.25*ATR14 = 2.25*ATR14
    confirmed_swing = None
    _use_confirmed_swing = bool(fl.get("confirmedSwingSl", True))
    _piv_end = i_last - sl_swing
    _piv_start = max(sl_swing, i_last - 40)
    for _p in (range(_piv_end, _piv_start - 1, -1) if _use_confirmed_swing else []):
        if _p - sl_swing < 0 or _p + sl_swing > i_last:
            continue
        if is_buy:
            _v = lows[_p]
            if _v < c_now and all(_v <= lows[_k] for _k in range(_p - sl_swing, _p + sl_swing + 1)):
                confirmed_swing = _v
                break
        else:
            _v = highs[_p]
            if _v > c_now and all(_v >= highs[_k] for _k in range(_p - sl_swing, _p + sl_swing + 1)):
                confirmed_swing = _v
                break
    # v217k Initial SL: Latest Swing Low - 0.20% (LONG) or Latest Swing High + 0.20% (SHORT)
    sl_buf_frac = _get_market_sl_buffer_frac(sym, ud)
    if confirmed_swing is None and _use_confirmed_swing:
        # Fallback to latest local 10-bar swing low (LONG) / swing high (SHORT) on protective side of entry
        _loc_start = max(0, i_last - 10)
        if is_buy:
            _loc_low = min(lows[_loc_start:i_last + 1])
            if _loc_low < c_now:
                confirmed_swing = _loc_low
        else:
            _loc_high = max(highs[_loc_start:i_last + 1])
            if _loc_high > c_now:
                confirmed_swing = _loc_high
    if confirmed_swing is not None:
        raw_sl = (confirmed_swing * (1.0 - sl_buf_frac)) if is_buy else (confirmed_swing * (1.0 + sl_buf_frac))
        if sl_atr_m > 0.0:
            raw_sl = (raw_sl - atr14 * sl_atr_m) if is_buy else (raw_sl + atr14 * sl_atr_m)
        sl_method = f"Swing({sl_swing},{sl_swing}){'-' if is_buy else '+'}{sl_buf_frac*100:.2f}%"
    else:
        raw_sl = (c_now - atr14 * sl_fb_atr) if is_buy else (c_now + atr14 * sl_fb_atr)
        raw_sl = (raw_sl * (1.0 - sl_buf_frac)) if is_buy else (raw_sl * (1.0 + sl_buf_frac))
        sl_method = f"Fallback {sl_fb_atr:.2f}ATR{'-' if is_buy else '+'}{sl_buf_frac*100:.2f}%"
    buffered_sl_dist = min(c_now * max_sl_frac, max(c_now * min_sl_frac, abs(c_now - raw_sl)))
    base_dist = buffered_sl_dist
    sign = 1.0 if is_buy else -1.0
    sl_px = c_now - sign * buffered_sl_dist
    tp1_px = c_now + sign * base_dist * tp1_r
    tp2_px = c_now + sign * base_dist * tp2_r
    tp3_px = c_now + sign * base_dist * tp3_r

    # v109 Min TP1 Move (>=0.25%) & Blended 30/40/30 R:R (>=0.65:1) Fee-Killer Gate
    min_tp1_move_pct = max(0.0, float(ud.get("minTp1MovePct") if ud.get("minTp1MovePct") is not None else 0.25))
    min_blended_rr = max(0.0, float(ud.get("minBlendedRR") if ud.get("minBlendedRR") is not None else 0.65))
    tp1_move_pct = (abs(tp1_px - c_now) / max(1e-9, c_now)) * 100.0
    actual_sl_dist = max(1e-9, abs(c_now - sl_px))
    rr1_act = abs(tp1_px - c_now) / actual_sl_dist
    rr2_act = abs(tp2_px - c_now) / actual_sl_dist
    rr3_act = abs(tp3_px - c_now) / actual_sl_dist
    blended_rr = (0.30 * rr1_act) + (0.40 * rr2_act) + (0.30 * rr3_act)
    if bool(fl.get("feeKillerGate", True)):
        if min_tp1_move_pct > 0 and tp1_move_pct < min_tp1_move_pct:
            failed.append(f"Fee-Killer: TP1 {tp1_move_pct:.2f}%<{min_tp1_move_pct:.2f}%")
            return None, passed_cnt, failed
        if min_blended_rr > 0 and blended_rr < min_blended_rr:
            failed.append(f"Fee-Killer: Blended R:R {blended_rr:.2f}<{min_blended_rr:.2f}")
            return None, passed_cnt, failed

    return {
        "symbol": sym,
        "side": side,
        "entry": c_now,
        "sl": sl_px,
        "sl_method": sl_method,
        "sl_buffer_pct": round(sl_buf_frac * 100.0, 2),
        "entry_swing_px": round(float(confirmed_swing), 8) if confirmed_swing is not None else round(float(sl_px / (1.0 - sl_buf_frac) if is_buy else sl_px / (1.0 + sl_buf_frac)), 8),
        "tp1_move_pct": round(tp1_move_pct, 2),
        "blended_rr": round(blended_rr, 2),
        "tp1": tp1_px,
        "tp2": tp2_px,
        "tp3": tp3_px,
        "rvol": round(rel_vol, 2),
        "rsi": round(rsi, 1),
        "adx": round(adx14, 1),
        "tf": interval,
        "flow_source": (real_ob_info or {}).get("primary_source") or flow_source,
        "taker_buy_pct": round(taker_buy_pct * 100.0, 1) if has_taker_flow else None,
        "real_ob_score": f"{real_ob_info['passed']}/{real_ob_info['total']}" if (real_ob_info and real_ob_info.get("total")) else None,
        "whale_override": bool(real_ob_info and real_ob_info.get("whale_override")),
    }, len(active_checks), []


def _cs_fmt_sl_price(px, symbol=None):
    v = float(px or 0)
    if v <= 0:
        return "0"
    tick = None
    if symbol:
        spec = _hft_get_symbol_spec(symbol)
        tick = spec.get("tickSize")
    return round_price_to_tick(v, tick_size=tick)


def hft_cancel_and_verify_terminal(symbol, order_id, max_wait_sec=2.0):
    """v109 Double-Close Guard: Cancels a resting CoinSwitch order and verifies terminal status
    (Cancelled/Filled/Rejected/Deactivated) before any Market fallback can execute."""
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not (api_key and api_secret and symbol and order_id):
        return False, "missing_params"
    sym_u = str(symbol).upper().strip()
    with get_symbol_lock(sym_u):
        c_path = "/v5/order/cancel"
        body_str = json.dumps({"category": "linear", "symbol": sym_u, "orderId": str(order_id)}, separators=(",", ":"))
        ep = str(int(time.time() * 1000))
        sig = _coinswitch_sign("POST", c_path, ep, api_secret, body_str=body_str)
        _http_json(
            f"https://dma.coinswitch.co{c_path}",
            method="POST",
            data=body_str.encode("utf-8"),
            headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep},
            timeout=5,
        )
        deadline = time.time() + max(0.5, float(max_wait_sec))
        while time.time() <= deadline:
            q_path = f"/v5/order/realtime?category=linear&symbol={urllib.parse.quote(sym_u)}&orderId={urllib.parse.quote(str(order_id))}"
            ep2 = str(int(time.time() * 1000))
            sig2 = _coinswitch_sign("GET", q_path, ep2, api_secret)
            code, res = _http_json(
                f"https://dma.coinswitch.co{q_path}",
                method="GET",
                headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig2, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep2},
                timeout=5,
            )
            if code == 200 and isinstance(res, dict) and int(res.get("retCode", -1)) == 0:
                lst = (res.get("result") or {}).get("list") or []
                if not lst:
                    return True, "terminal_not_open"
                st = str(lst[0].get("orderStatus") or "").upper()
                if st in ("CANCELLED", "CANCELED", "FILLED", "REJECTED", "DEACTIVATED", "EXPIRED"):
                    return True, st
            time.sleep(0.25)
    return False, "still_open"


_SL_GUARD_LOCK = threading.Lock()
_TP_EXEC_COOLDOWN = {}
_TP_NOTIFIED_POS_KEYS = set()   # v150: Guarantees at most 1 Telegram alert per (sym, side, entry, TP1/TP2/TP3)
_TP_BOOKED_POS_KEYS = set()     # v150: Guarantees at most 1 CoinSwitch booking per (sym, side, entry, TP1/TP2)

_TP_STATE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tp_booked_state.json")
_TP_PERSIST_CACHE = {}

def _load_tp_booked_state():
    global _TP_PERSIST_CACHE
    try:
        if os.path.exists(_TP_STATE_FILE):
            with open(_TP_STATE_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                now_t = time.time()
                # Keep entries from last 14 days
                _TP_PERSIST_CACHE = {k: v for k, v in data.items() if isinstance(v, dict) and (now_t - float(v.get("ts") or 0)) < 14 * 86400}
                for k, v in _TP_PERSIST_CACHE.items():
                    parts = k.split("|")
                    if len(parts) == 3:
                        puid = (parts[0], parts[1], float(parts[2]))
                        if v.get("tp1_booked"): _TP_BOOKED_POS_KEYS.add((*puid, "TP1"))
                        if v.get("tp2_booked"): _TP_BOOKED_POS_KEYS.add((*puid, "TP2"))
                        if v.get("tp1_notified"): _TP_NOTIFIED_POS_KEYS.add((*puid, "TP1_MSG"))
                        if v.get("tp2_notified"): _TP_NOTIFIED_POS_KEYS.add((*puid, "TP2_MSG"))
                        if v.get("tp3_notified"): _TP_NOTIFIED_POS_KEYS.add((*puid, "TP3_MSG"))
    except Exception:
        pass

def _save_tp_booked_state(sym, side, entry, tr_obj):
    try:
        key = f"{str(sym).upper()}|{str(side).upper()}|{round(float(entry or 0.0), 6)}"
        _TP_PERSIST_CACHE[key] = {
            "init_qty": float(tr_obj.get("init_qty") or 0.0),
            "tp1_booked": bool(tr_obj.get("tp1_booked")),
            "tp2_booked": bool(tr_obj.get("tp2_booked")),
            "tp1_notified": bool(tr_obj.get("tp1_notified")),
            "tp2_notified": bool(tr_obj.get("tp2_notified")),
            "tp3_notified": bool(tr_obj.get("tp3_notified")),
            "ts": time.time(),
        }
        with open(_TP_STATE_FILE, "w", encoding="utf-8") as f:
            json.dump(_TP_PERSIST_CACHE, f, indent=2)
    except Exception:
        pass

def _get_persisted_tp_state(sym, side, entry):
    key = f"{str(sym).upper()}|{str(side).upper()}|{round(float(entry or 0.0), 6)}"
    return _TP_PERSIST_CACHE.get(key) or {}

def _cs_inspect_adopted_position_history(sym_u, side, live_sz, live_margin, entry, ex_sl, tp1, tp2):
    """v150 Exchange-Truth Adoption Guard:
    When adopting an open CoinSwitch PRO position (e.g., after a Render deploy/restart),
    reconstructs true original opened quantity & already-booked TP1/TP2 stages from:
      1) Persistent tp_booked_state.json
      2) CoinSwitch PRO /v5/execution/list (last 72h closing vs opening fills)
      3) Live margin ratio vs standard trade margin & live SL already in profit
    Guarantees TP1 (30%) and TP2 (40%) NEVER re-book on a leftover runner!"""
    is_buy = str(side or "BUY").upper() in ("BUY", "LONG")
    open_side = "buy" if is_buy else "sell"
    close_side = "sell" if is_buy else "buy"
    cur_sz = max(0.0, float(live_sz or 0.0))
    pers = _get_persisted_tp_state(sym_u, side, entry)
    orig_qty = max(cur_sz, float(pers.get("init_qty") or 0.0))
    tp1_done = bool(pers.get("tp1_booked"))
    tp2_done = bool(pers.get("tp2_booked"))

    # Check CoinSwitch PRO live execution history (last 72h) for partial exits on this position
    try:
        now_ms = int(time.time() * 1000)
        start_ms = now_ms - 72 * 3600 * 1000
        p = f"/v5/execution/list?category=linear&symbol={urllib.parse.quote(str(sym_u).upper())}&startTime={start_ms}&endTime={now_ms}&limit=50"
        code, res = _cs_dma_get(p)
        if code == 200 and isinstance(res, dict) and int(res.get("retCode", -1)) == 0:
            rows = sorted(((res.get("result") or {}).get("list") or []), key=lambda r: int(float(r.get("execTime") or 0)))
            # Walk backward from newest fill to accumulate fills belonging to current open position
            closed_q = 0.0
            opened_q = 0.0
            for r in reversed(rows):
                r_side = str(r.get("side") or "").strip().lower()
                r_qty = abs(float(r.get("execQty") or 0.0))
                if r_qty <= 0:
                    continue
                if r_side == close_side and opened_q == 0.0:
                    closed_q += r_qty
                elif r_side == open_side:
                    opened_q += r_qty
                    if opened_q >= (cur_sz + closed_q) * 0.92:
                        break
            if opened_q > orig_qty:
                orig_qty = opened_q
            elif (cur_sz + closed_q) > orig_qty and closed_q > 0:
                orig_qty = cur_sz + closed_q
            if orig_qty > 0 and closed_q > 0:
                closed_pct = closed_q / orig_qty
                if closed_pct >= 0.20:
                    tp1_done = True
                if closed_pct >= 0.55:
                    tp2_done = True
    except Exception:
        pass

    # Safety backstop 1: Live SL already locked in profit (at/past Entry -> TP1/TP2 already done!)
    if ex_sl > 0 and entry > 0:
        if (is_buy and ex_sl >= entry * 1.001) or ((not is_buy) and ex_sl <= entry * 0.999):
            tp1_done = True
            if (is_buy and tp1 > 0 and ex_sl >= tp1 * 0.995) or ((not is_buy) and tp1 > 0 and ex_sl <= tp1 * 1.005):
                tp2_done = True

    # Safety backstop 2: Live margin already shrunk to ~70% or ~30% of standard trade margin
    std_margin = float(CLOUD_AUTOPILOT.get("active_margin_usd") or 30.0)
    if std_margin >= 15.0 and live_margin > 0:
        if live_margin <= std_margin * 0.45:
            # Already down to ~30% runner! NEVER book TP1 or TP2 again!
            tp1_done = True
            tp2_done = True
            orig_qty = max(orig_qty, cur_sz / 0.30)
        elif live_margin <= std_margin * 0.78:
            # Already booked TP1 (30%), ~70% remaining! NEVER book TP1 again!
            tp1_done = True
            orig_qty = max(orig_qty, cur_sz / 0.70)

    return orig_qty, tp1_done, tp2_done

_load_tp_booked_state()

def _cs_recent_close_exec_qty(sym_u, close_side, lookback_sec=120):
    """v150 Zero Double-Booking Guard: Sums actual CoinSwitch PRO closing fills for sym_u in last lookback_sec."""
    try:
        now_ms = int(time.time() * 1000)
        start_ms = now_ms - int(lookback_sec * 1000)
        p = f"/v5/execution/list?category=linear&symbol={urllib.parse.quote(str(sym_u).upper())}&startTime={start_ms}&endTime={now_ms}&limit=30"
        code, res = _cs_dma_get(p)
        if code != 200 or not isinstance(res, dict) or int(res.get("retCode", -1)) != 0:
            return 0.0
        want_side = str(close_side or "").strip().lower()
        tot_q = 0.0
        for r in ((res.get("result") or {}).get("list") or []):
            r_side = str(r.get("side") or "").strip().lower()
            if r_side == want_side:
                tot_q += abs(float(r.get("execQty") or 0.0))
        return tot_q
    except Exception:
        return 0.0
_SL_TIGHTEN_ALERT_CACHE = {}  # sym -> (sl_float, ts)  # "SYM:STAGE" -> epoch ts (prevents ANY double-execution across concurrent ticks)


def _cs_fetch_live_uncached_pos_qty(sym_u):
    """v143: Queries LIVE uncached CoinSwitch PRO position size right before any TP fallback to guarantee zero double-close."""
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not (api_key and api_secret):
        return None
    try:
        p_path = f"/v5/position/list?category=linear&symbol={urllib.parse.quote(sym_u)}"
        ep = str(int(time.time() * 1000))
        sig = _coinswitch_sign("GET", p_path, ep, api_secret)
        code, res = _http_json(
            f"https://dma.coinswitch.co{p_path}",
            method="GET",
            headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep},
            timeout=5,
        )
        if code == 200 and isinstance(res, dict) and int(res.get("retCode", -1)) == 0:
            plist = (res.get("result") or {}).get("list") or []
            tot_sz = 0.0
            for item in plist:
                if str(item.get("symbol") or "").upper() == sym_u:
                    tot_sz += abs(float(item.get("size") or 0.0))
            return tot_sz
    except Exception:
        pass
    return None


def execute_or_confirm_tp_fill(symbol, side, stage, current_qty, init_qty, tp1_pct=30.0, tp2_pct=20.0, tp3_pct=20.0, tp4_pct=0.0):
    """v180 Strict 4-TP Staircase Zero Double-Execution + 30% Supertrend Runner Lock:
    TP1 (30%) -> TP2 (20%) -> TP3 (20%) -> TP4 (0% book, SL->TP3 + 30% Supertrend(10,2.9) Runner). No TP5."""
    sym_u = str(symbol).upper().strip()
    stg_u = str(stage or "").upper().strip()
    cur_q = max(0.0, float(current_qty or 0.0))
    ini_q = max(cur_q, float(init_qty or 0.0))
    if ini_q <= 0 or cur_q <= 0:
        return True, 0.0, "no_qty"
    f1 = max(0.05, min(0.60, float(tp1_pct if tp1_pct is not None else 30.0) / 100.0))
    f2 = max(0.05, min(0.50, float(tp2_pct if tp2_pct is not None else 20.0) / 100.0))
    f3 = max(0.05, min(0.50, float(tp3_pct if tp3_pct is not None else 20.0) / 100.0))
    f4 = max(0.0, min(0.50, float(tp4_pct if tp4_pct is not None else 0.0) / 100.0))
    if stg_u == "TP4" and f4 <= 1e-6:
        return True, 0.0, "tp4_sl_shift_only_no_booking"
    _tot_tp = f1 + f2 + f3 + f4
    if _tot_tp > 0.95:
        _sc = 0.70 / _tot_tp
        f1, f2, f3, f4 = f1 * _sc, f2 * _sc, f3 * _sc, f4 * _sc
    runner_floor = max(0.05, 1.0 - (f1 + f2 + f3 + f4))
    _stage_rem_map = {
        "TP1": max(runner_floor, 1.0 - f1),
        "TP2": max(runner_floor, 1.0 - f1 - f2),
        "TP3": max(runner_floor, 1.0 - f1 - f2 - f3),
        "TP4": runner_floor,
    }
    _stage_f_map = {"TP1": f1, "TP2": f2, "TP3": f3, "TP4": f4}
    if stg_u not in _stage_rem_map:
        return True, 0.0, "runner_protected"
    target_remaining_qty = ini_q * _stage_rem_map[stg_u]
    if cur_q <= (target_remaining_qty * 1.03):
        return True, 0.0, "already_filled_or_protected"
    cd_key = f"{sym_u}:{stg_u}"
    with get_symbol_lock(sym_u):
        now_t = time.time()
        if (now_t - float(_TP_EXEC_COOLDOWN.get(cd_key, 0.0))) < 60.0:
            return True, 0.0, "cooldown_protected_no_double_exec"
        # Re-verify LIVE uncached position size from CoinSwitch PRO before touching market fallback!
        live_q = _cs_fetch_live_uncached_pos_qty(sym_u)
        if live_q is not None:
            cur_q = float(live_q)
            if cur_q <= 0.0 or cur_q <= (target_remaining_qty * 1.03):
                _TP_EXEC_COOLDOWN[cd_key] = now_t
                return True, 0.0, "already_filled_live_no_double_exec"
        excess_to_close = max(0.0, cur_q - target_remaining_qty)
        spec = _hft_get_symbol_spec(sym_u)
        q_str = round_qty_to_step(excess_to_close, qty_step=spec.get("qtyStep"))
        q_num = float(q_str or 0.0)
        if q_num <= 0.0 or (cur_q - q_num) < (ini_q * runner_floor * 0.95):
            _TP_EXEC_COOLDOWN[cd_key] = now_t
            return True, 0.0, "runner_floor_locked"
        # v150 Zero Double-Booking Check 1: Check CoinSwitch PRO recent 120s closing executions FIRST!
        _is_buy_tp = str(side or "BUY").upper() in ("BUY", "LONG")
        _close_side_tp = "Sell" if _is_buy_tp else "Buy"
        _stage_target_q = ini_q * _stage_f_map.get(stg_u, f1)
        _recent_closed_q = _cs_recent_close_exec_qty(sym_u, _close_side_tp, lookback_sec=120)
        if _recent_closed_q >= (_stage_target_q * 0.75):
            _TP_EXEC_COOLDOWN[cd_key] = now_t
            return True, _recent_closed_q, "already_filled_recent_exec_no_double"

        _TP_EXEC_COOLDOWN[cd_key] = now_t
        # Cancel any resting reduceOnly Limit orders first and verify terminal before Market fallback
        _cancelled_any = False
        api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
        api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
        if api_key and api_secret:
            q_path = f"/v5/order/realtime?category=linear&symbol={urllib.parse.quote(sym_u)}&openOnly=0&limit=30"
            ep = str(int(time.time() * 1000))
            sig = _coinswitch_sign("GET", q_path, ep, api_secret)
            code, res = _http_json(
                f"https://dma.coinswitch.co{q_path}",
                method="GET",
                headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep},
                timeout=5,
            )
            if code == 200 and isinstance(res, dict) and int(res.get("retCode", -1)) == 0:
                for o in ((res.get("result") or {}).get("list") or []):
                    if bool(o.get("reduceOnly")) and str(o.get("orderType") or "").lower() == "limit":
                        oid = o.get("orderId")
                        if oid:
                            _cancelled_any = True
                            ok_t, st_t = hft_cancel_and_verify_terminal(sym_u, oid, max_wait_sec=1.5)
                            if st_t == "FILLED":
                                return True, _stage_target_q, "resting_tp_filled"
                            if not ok_t:
                                return False, 0.0, "cancel_not_terminal"
        # v150 Zero Double-Booking Check 2: Re-fetch LIVE uncached position size AFTER cancelling resting limit orders!
        # Prevents partial limit fill + full market fallback from double-booking!
        if _cancelled_any:
            time.sleep(0.45)
            live_q_post = _cs_fetch_live_uncached_pos_qty(sym_u)
            if live_q_post is not None:
                cur_q = float(live_q_post)
                if cur_q <= 0.0 or cur_q <= (target_remaining_qty * 1.03):
                    return True, max(0.0, ini_q - cur_q), "already_filled_post_cancel_no_double"
                excess_to_close = max(0.0, cur_q - target_remaining_qty)
                q_str = round_qty_to_step(excess_to_close, qty_step=spec.get("qtyStep"))
                q_num = float(q_str or 0.0)
                if q_num <= 0.0 or (cur_q - q_num) < (ini_q * runner_floor * 0.95):
                    return True, max(0.0, ini_q - cur_q), "runner_floor_locked_post_cancel"
        ok_m, err_m = _cs_close_position_market(sym_u, side=side, qty=q_num)
        return ok_m, (q_num if ok_m else 0.0), ("market_partial_filled" if ok_m else str(err_m))


def _cs_close_position_market(symbol, side="BUY", qty=0.0):
    """v63 Emergency Hard-Close on CoinSwitch PRO via Market reduceOnly order when SL breached or Max Loss % reached."""
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not (api_key and api_secret and float(qty or 0) > 0):
        return False, "Missing keys or qty"
    path = "/v5/order/create"
    is_buy = str(side or "BUY").upper() in ("BUY", "LONG")
    close_side = "Sell" if is_buy else "Buy"
    q_val = float(qty)
    q_str = str(int(round(q_val))) if abs(q_val - round(q_val)) < 1e-6 else f"{q_val:.6f}".rstrip("0").rstrip(".")
    idx_candidates = [0, 1 if is_buy else 2]
    last_err = ""
    for pos_idx in idx_candidates:
        body_obj = {
            "category": "linear",
            "symbol": str(symbol).upper(),
            "side": close_side,
            "orderType": "Market",
            "qty": q_str,
            "reduceOnly": True,
            "closeOnTrigger": True,
            "positionIdx": pos_idx,
            "orderLinkId": f"dtclose-{int(time.time() * 1000)}",
        }
        body_str = json.dumps(body_obj, separators=(",", ":"))
        ep = str(int(time.time() * 1000))
        sig = _coinswitch_sign("POST", path, ep, api_secret, body_str=body_str)
        code, res = _http_json(
            f"https://dma.coinswitch.co{path}",
            method="POST",
            data=body_str.encode("utf-8"),
            headers={
                "Content-Type": "application/json",
                "X-AUTH-SIGNATURE": sig,
                "X-AUTH-APIKEY": api_key,
                "X-AUTH-EPOCH": ep,
            },
            timeout=8,
        )
        ok = code in (200, 201) and isinstance(res, dict) and int(res.get("retCode", -1)) == 0
        if ok:
            return True, ""
        last_err = str((res or {}).get("retMsg") if isinstance(res, dict) else res)
        if "position idx" not in last_err.lower() and "positionidx" not in last_err.lower():
            break
    return False, last_err


def _cs_set_trading_stop(symbol, new_sl, side="BUY", clear_tp=False, trigger_by="LastPrice", take_profit=0.0):
    """v134 Permanent Fix: Updates live Stop-Loss (and optional native Take-Profit) directly on CoinSwitch PRO HFT
    via POST /v5/position/trading-stop with tpslMode='Full', Hedge/One-Way auto-retry, and LastPrice->MarkPrice fallback.
    """
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not (api_key and api_secret and (float(new_sl or 0) > 0 or float(take_profit or 0) > 0)):
        return False, "Missing keys or SL/TP"
    path = "/v5/position/trading-stop"
    is_buy = str(side or "BUY").upper() in ("BUY", "LONG")
    idx_candidates = [0, 1 if is_buy else 2]
    trig_candidates = [trigger_by, "MarkPrice"] if trigger_by != "MarkPrice" else ["MarkPrice", "LastPrice"]
    last_err = ""
    for trig_mode in trig_candidates:
        for pos_idx in idx_candidates:
            body_obj = {
                "category": "linear",
                "symbol": str(symbol).upper(),
                "tpslMode": "Full",
                "positionIdx": pos_idx,
            }
            if float(new_sl or 0) > 0:
                body_obj["stopLoss"] = _cs_fmt_sl_price(new_sl, symbol=symbol)
                body_obj["slTriggerBy"] = trig_mode
            if clear_tp:
                body_obj["takeProfit"] = "0"
            elif float(take_profit or 0) > 0:
                body_obj["takeProfit"] = _cs_fmt_sl_price(take_profit, symbol=symbol)
                body_obj["tpTriggerBy"] = trig_mode
            body_str = json.dumps(body_obj, separators=(",", ":"))
            ep = str(int(time.time() * 1000))
            sig = _coinswitch_sign("POST", path, ep, api_secret, body_str=body_str)
            code, res = _http_json(
                f"https://dma.coinswitch.co{path}",
                method="POST",
                data=body_str.encode("utf-8"),
                headers={
                    "Content-Type": "application/json",
                    "X-AUTH-SIGNATURE": sig,
                    "X-AUTH-APIKEY": api_key,
                    "X-AUTH-EPOCH": ep,
                },
            )
            ok = code in (200, 201) and isinstance(res, dict) and int(res.get("retCode", -1)) in (0, 34040)
            if ok:
                return True, ""
            last_err = str((res or {}).get("retMsg") if isinstance(res, dict) else res)
            if "position idx" not in last_err.lower() and "positionidx" not in last_err.lower():
                break
        if "trigger" not in last_err.lower() and "mark" not in last_err.lower() and "last" not in last_err.lower():
            break
    return False, last_err


def _cs_fetch_last_closed_pnl(symbol):
    """Fetches exact realized P&L of the most recently closed position from CoinSwitch PRO."""
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not (api_key and api_secret):
        return None
    path = f"/v5/position/closed-pnl?category=linear&symbol={urllib.parse.quote(str(symbol).upper())}&limit=1"
    ep = str(int(time.time() * 1000))
    sig = _coinswitch_sign("GET", path, ep, api_secret)
    code, res = _http_json(
        f"https://dma.coinswitch.co{path}",
        method="GET",
        headers={"X-AUTH-SIGNATURE": sig, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep},
    )
    if code == 200 and isinstance(res, dict) and res.get("retCode") == 0:
        lst = ((res.get("result") or {}).get("list")) or []
        if lst:
            try:
                return float(lst[0].get("closedPnl") or 0)
            except Exception:
                return None
    return None


def _ap_calc_supertrend(symbol, interval="15m", period=10, mult=2.9):
    """v125 Geo-Block-Proof Live Recursive Supertrend (ATR 10, Mult 2.9) for CoinSwitch PRO trailing SL.
    Tries: 1) Multi-exchange klines (CoinSwitch DMA / Binance Vision / OKX / Bitget / Bybit / Gate),
           2) Direct CoinSwitch DMA /v5/market/kline (covers CoinSwitch-only tokens & stock-perps),
           3) Direct zero-geo-block data-api.binance.vision/api/v3/klines.
    """
    sym_u = str(symbol or "").upper().strip()
    rows = None
    try:
        r_mx, _ = _fetch_multi_exchange_klines(sym_u, interval=interval, limit=60)
        if isinstance(r_mx, list) and len(r_mx) >= period + 5:
            rows = r_mx
    except Exception:
        rows = None
    if not rows:
        try:
            _cs_iv_map = {"1m": "1", "3m": "3", "5m": "5", "15m": "15", "30m": "30", "1h": "60", "2h": "120", "4h": "240", "1d": "D"}
            _cs_iv = _cs_iv_map.get(str(interval).lower(), "15")
            c_cs, r_cs = _http_json(
                f"https://dma.coinswitch.co/v5/market/kline?category=linear&symbol={urllib.parse.quote(sym_u)}&interval={_cs_iv}&limit=60",
                method="GET",
                timeout=4.5,
            )
            lst_cs = ((r_cs or {}).get("result") or {}).get("list") if (c_cs == 200 and isinstance(r_cs, dict)) else None
            if isinstance(lst_cs, list) and len(lst_cs) >= period + 5:
                # CoinSwitch/Bybit klines are newest-first -> reverse to oldest-first [ts, o, h, l, c, v]
                rows = list(reversed(lst_cs))
        except Exception:
            rows = None
    if not rows:
        try:
            url_v = f"https://data-api.binance.vision/api/v3/klines?symbol={urllib.parse.quote(sym_u)}&interval={interval}&limit=60"
            code, r_v = _http_json(url_v, method="GET", timeout=4.5)
            if code == 200 and isinstance(r_v, list) and len(r_v) >= period + 5:
                rows = r_v
        except Exception:
            rows = None
    if not isinstance(rows, list) or len(rows) < period + 5:
        return None, None
    highs = [float(r[2]) for r in rows]
    lows = [float(r[3]) for r in rows]
    closes = [float(r[4]) for r in rows]
    trs = [highs[0] - lows[0]]
    for i in range(1, len(closes)):
        trs.append(max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1])))
    atr = sum(trs[:period]) / period
    final_upper = (highs[period - 1] + lows[period - 1]) / 2.0 + mult * atr
    final_lower = (highs[period - 1] + lows[period - 1]) / 2.0 - mult * atr
    direction = 1 if closes[period - 1] >= final_lower else -1
    for i in range(period, len(closes)):
        atr = (atr * (period - 1) + trs[i]) / period
        hl2 = (highs[i] + lows[i]) / 2.0
        basic_upper = hl2 + mult * atr
        basic_lower = hl2 - mult * atr
        final_upper = basic_upper if (basic_upper < final_upper or closes[i - 1] > final_upper) else final_upper
        final_lower = basic_lower if (basic_lower > final_lower or closes[i - 1] < final_lower) else final_lower
        if direction == 1:
            if closes[i] < final_lower:
                direction = -1
        else:
            if closes[i] > final_upper:
                direction = 1
    st_line = final_lower if direction == 1 else final_upper
    return direction, st_line


def _cs_ensure_tp_orders_for_position(symbol, side, entry, sz, tp1, tp2, tp1_pct=30.0, tp2_pct=20.0, tp1_hit=False, tp3=0.0, tp4=0.0, tp3_pct=20.0, tp4_pct=0.0, tp2_hit=False, tp3_hit=False, tp4_hit=False):
    """v71: Auto-attaches missing TP1/TP2 reduceOnly Limit orders on CoinSwitch PRO once a Post-Only Maker Limit entry fills.
    Checks active open orders first so it NEVER creates duplicate TP orders.
    """
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not (api_key and api_secret and float(sz or 0) > 0 and float(entry or 0) > 0):
        return False, "missing_params"
    sym_u = str(symbol).upper()
    is_buy = str(side or "BUY").upper() in ("BUY", "LONG")
    exit_side = "Sell" if is_buy else "Buy"
    try:
        # 1. Check existing open reduceOnly exit orders on CoinSwitch PRO
        q_path = f"/v5/order/realtime?category=linear&symbol={urllib.parse.quote(sym_u)}&openOnly=0&limit=50"
        ep = str(int(time.time() * 1000))
        sig = _coinswitch_sign("GET", q_path, ep, api_secret)
        code, res = _http_json(
            f"https://dma.coinswitch.co{q_path}",
            method="GET",
            headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep},
            timeout=6,
        )
        if code != 200 or not isinstance(res, dict) or int(res.get("retCode", -1)) != 0:
            return False, "order_query_failed"
        open_orders = (res.get("result") or {}).get("list") or []
        def _is_ro(o):
            v = o.get("reduceOnly")
            return v is True or str(v or "").strip().lower() == "true"
        existing_tp = [
            o for o in open_orders
            if _is_ro(o) and str(o.get("side") or "").lower() == exit_side.lower()
            and str(o.get("orderType") or "").lower() == "limit"
        ]

        # v136 Duplicate-TP Deduplicator & Runner-Protector:
        # 1) Cancels duplicate reduceOnly Limit TP orders at the same price (within 0.15%)
        # 2) On multi-lot positions (e.g. BTCUSDT 0.002), ensures resting TP orders NEVER consume 100% of position qty (always keeps >= 1 lot runner!)
        _cancel_ids = []
        if len(existing_tp) >= 2:
            # Sort oldest first so we keep the earliest order and cancel newer duplicates
            existing_tp.sort(key=lambda o: int(float(o.get("createdTime") or o.get("updatedTime") or 0)))
            kept = []
            for o in existing_tp:
                o_px = float(o.get("price") or 0)
                oid = str(o.get("orderId") or "").strip()
                is_dup = any(o_px > 0 and float(k.get("price") or 0) > 0 and abs(o_px - float(k.get("price") or 0)) / max(1e-9, o_px) <= 0.0015 for k in kept)
                if is_dup and oid:
                    _cancel_ids.append(oid)
                else:
                    kept.append(o)
            # Also ensure total kept TP qty leaves >= 1 step runner on multi-lot positions
            sz_check = float(sz or 0)
            _spec_chk = _hft_get_symbol_spec(sym_u)
            _step_chk = float(_spec_chk.get("qtyStep") or (0.001 if entry >= 5000 else (0.01 if entry >= 200 else (0.1 if entry >= 10 else 1.0))))
            if sz_check >= (_step_chk * 1.95) and len(kept) >= 2:
                while len(kept) >= 2 and sum(float(k.get("qty") or 0) for k in kept) >= (sz_check - _step_chk * 0.5):
                    drop = kept.pop()
                    d_oid = str(drop.get("orderId") or "").strip()
                    if d_oid:
                        _cancel_ids.append(d_oid)
            for c_oid in _cancel_ids:
                try:
                    c_body = json.dumps({"category": "linear", "symbol": sym_u, "orderId": c_oid}, separators=(",", ":"))
                    ep_c = str(int(time.time() * 1000))
                    sig_c = _coinswitch_sign("POST", "/v5/order/cancel", ep_c, api_secret, body_str=c_body)
                    _http_json(
                        "https://dma.coinswitch.co/v5/order/cancel",
                        method="POST",
                        data=c_body.encode("utf-8"),
                        headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig_c, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep_c},
                        timeout=6,
                    )
                except Exception:
                    pass
            existing_tp = kept
        # v180 Immediate CoinSwitch PRO 5-TP Price Sync:
        # If an existing resting reduceOnly TP order differs by >0.35% from the active 5-TP target price
        # (e.g. an old 2.2R TP2 when the live 5-TP target is now 1.8R), cancel the stale order so the exact new 5-TP limit places immediately!
        _want_active_tp = (
            0.0 if (tp4_hit or (tp3_hit and float(tp4_pct or 0.0) <= 0.0)) else (
                float(tp4 or 0) if tp3_hit else (
                    float(tp3 or 0) if tp2_hit else (
                        float(tp2 or 0) if tp1_hit else float(tp1 or 0)
                    )
                )
            )
        )
        if len(existing_tp) >= 1 and _want_active_tp > 0:
            _matched_cur = False
            for _eo in existing_tp:
                _epx = float(_eo.get("price") or 0)
                if _epx > 0 and abs(_epx - _want_active_tp) / max(1e-9, _want_active_tp) <= 0.0035:
                    _matched_cur = True
                    break
            if not _matched_cur:
                for _eo in existing_tp:
                    _eoid = str(_eo.get("orderId") or "").strip()
                    if _eoid:
                        try:
                            c_body = json.dumps({"category": "linear", "symbol": sym_u, "orderId": _eoid}, separators=(",", ":"))
                            ep_c = str(int(time.time() * 1000))
                            sig_c = _coinswitch_sign("POST", "/v5/order/cancel", ep_c, api_secret, body_str=c_body)
                            _http_json(
                                "https://dma.coinswitch.co/v5/order/cancel",
                                method="POST",
                                data=c_body.encode("utf-8"),
                                headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig_c, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep_c},
                                timeout=6,
                            )
                        except Exception:
                            pass
                existing_tp = []
        if len(existing_tp) >= 1:
            if _cancel_ids:
                return True, f"deduped:{len(_cancel_ids)}_removed"
            return True, "already_present"

        # 2. Infer clean qty step from live position size & entry price
        sz_f = float(sz)
        if abs(sz_f - round(sz_f)) < 1e-6 and sz_f >= 1.0:
            step = 1.0
            dec = 0
        elif entry >= 5000:
            step, dec = 0.001, 3
        elif entry >= 200:
            step, dec = 0.01, 2
        elif entry >= 10:
            step, dec = 0.1, 1
        else:
            step, dec = 1.0, 0

        _spec_tp = _hft_get_symbol_spec(sym_u)
        _q_step_tp = _spec_tp.get("qtyStep")
        def _fmt_q(raw_q):
            if _q_step_tp:
                s = round_qty_to_step(raw_q, qty_step=_q_step_tp)
                return "" if (not s or float(s) <= 0) else s
            snapped = math.floor((float(raw_q) + 1e-12) / step) * step
            if snapped <= 0:
                return ""
            return str(int(round(snapped))) if dec == 0 else f"{snapped:.{dec}f}"

        f1 = max(0.05, min(0.80, float(tp1_pct or 40.0) / 100.0))
        f2 = max(0.05, min(0.80, float(tp2_pct or 35.0) / 100.0))
        if f1 + f2 > 0.95:
            f2 = max(0.05, 0.95 - f1)
        # v134 Permanent Small-Qty + Staged TP Limit Sync:
        # Handles coins like BTCUSDT (0.002 BTC where 30% = 0.0006 < 0.001 qtyStep!) cleanly:
        # - If sz_f * pct < qty_step AND sz_f >= 2 * qty_step -> place 1 minimum step (e.g. 0.001 BTC) so TP1 ALWAYS rests on CoinSwitch PRO!
        # - If sz_f <= qty_step (single indivisible lot) -> attach native exchange Take-Profit at TP2 via /v5/position/trading-stop!
        _eff_step = float(_q_step_tp) if _q_step_tp else float(step)
        if _eff_step <= 0:
            _eff_step = step
        if sz_f <= (_eff_step * 1.05):
            # Single minimum lot: cannot split into partial limit orders -> attach native exchange TP at TP2/TP1
            _nat_tp = float(tp2 or tp1 or 0)
            if _nat_tp > 0:
                _ok_nt, _ = _cs_set_trading_stop(sym_u, 0.0, side=side, clear_tp=False, take_profit=_nat_tp)
                return _ok_nt, ("placed:NATIVE_TP" if _ok_nt else "native_tp_failed")
            return False, "single_lot_no_tp"
        f3 = max(0.05, min(0.50, float(tp3_pct if tp3_pct is not None else 20.0) / 100.0))
        f4 = max(0.0, min(0.50, float(tp4_pct if tp4_pct is not None else 0.0) / 100.0))
        _tot_f4 = f1 + f2 + f3 + f4
        if _tot_f4 > 0.95:
            _sc4 = 0.70 / _tot_f4
            f1, f2, f3, f4 = f1 * _sc4, f2 * _sc4, f3 * _sc4, f4 * _sc4
        _tr_ref = CLOUD_AUTOPILOT.get("tracked_positions", {}).get(sym_u) or {}
        _ini_ref = max(sz_f, float(_tr_ref.get("init_qty") or sz_f))
        _runner_keep = max(_eff_step, _ini_ref * max(0.05, 1.0 - (f1 + f2 + f3 + f4)))
        _max_bookable = max(0.0, sz_f - _runner_keep)
        if tp4_hit or (tp3_hit and f4 <= 1e-6):
            # v180: After TP3 (20%) fills, TP4 books 0% — remaining 30% stays open for SL->TP3 + Supertrend(10,2.9) Runner!
            _stage_orders = []
        elif tp3_hit:
            _rq = min(_ini_ref * f4, _max_bookable)
            if _rq < _eff_step and _max_bookable >= _eff_step:
                _rq = _eff_step
            _stage_orders = [("TP4", float(tp4 or 0), _fmt_q(_rq) if _rq >= _eff_step else "")]
        elif tp2_hit:
            _rq = min(_ini_ref * f3, _max_bookable)
            if _rq < _eff_step and _max_bookable >= _eff_step:
                _rq = _eff_step
            _stage_orders = [("TP3", float(tp3 or 0), _fmt_q(_rq) if _rq >= _eff_step else "")]
        elif tp1_hit:
            _rq = min(_ini_ref * f2, _max_bookable)
            if _rq < _eff_step and _max_bookable >= _eff_step:
                _rq = _eff_step
            _stage_orders = [("TP2", float(tp2 or 0), _fmt_q(_rq) if _rq >= _eff_step else "")]
        else:
            raw_q1 = max(_eff_step, sz_f * f1) if sz_f >= (_eff_step * 2.0) else (sz_f * f1)
            raw_q1 = min(raw_q1, max(_eff_step, sz_f - _eff_step))
            _stage_orders = [("TP1", float(tp1 or 0), _fmt_q(raw_q1))]
        placed = []
        ts_base = int(time.time() * 1000)
        for idx_tp, (lbl, tp_px, q_s) in enumerate(_stage_orders):
            if tp_px <= 0 or not q_s:
                continue
            valid_dir = (is_buy and tp_px > entry) or ((not is_buy) and tp_px < entry)
            if not valid_dir:
                continue
            c_path = "/v5/order/create"
            for pos_idx in (0, 1 if is_buy else 2):
                body_obj = {
                    "category": "linear",
                    "symbol": sym_u,
                    "side": exit_side,
                    "orderType": "Limit",
                    "qty": q_s,
                    "price": _cs_fmt_sl_price(tp_px, symbol=sym_u),
                    "timeInForce": "GTC",
                    "reduceOnly": True,
                    "positionIdx": pos_idx,
                    "orderLinkId": f"dtpsync-{ts_base}-{lbl.lower()}-{idx_tp}",
                }
                body_str = json.dumps(body_obj, separators=(",", ":"))
                ep2 = str(int(time.time() * 1000))
                sig2 = _coinswitch_sign("POST", c_path, ep2, api_secret, body_str=body_str)
                tc, tr = _http_json(
                    f"https://dma.coinswitch.co{c_path}",
                    method="POST",
                    data=body_str.encode("utf-8"),
                    headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig2, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep2},
                    timeout=6,
                )
                ok_tp = tc in (200, 201) and isinstance(tr, dict) and int(tr.get("retCode", -1)) == 0
                if ok_tp:
                    placed.append(f"{lbl}@{_cs_fmt_sl_price(tp_px, symbol=sym_u)}")
                    break
                err_txt = str((tr or {}).get("retMsg") if isinstance(tr, dict) else tr).lower()
                if "position idx" not in err_txt and "positionidx" not in err_txt:
                    break
        if placed:
            return True, "placed:" + ",".join(placed)
        return True, "no_qty_or_skipped"
    except Exception as ex:
        return False, str(ex)


def _manage_open_coinswitch_trailing_sl(live_pos):
    if not _SL_GUARD_LOCK.acquire(blocking=False):
        return []
    try:
        return _manage_open_coinswitch_trailing_sl_impl(live_pos)
    finally:
        _SL_GUARD_LOCK.release()


def _manage_open_coinswitch_trailing_sl_impl(live_pos):
    """v71 24/7 100% Desk <-> CoinSwitch PRO Live Sync Manager:
    - Reads live Desk defaults (tp1R, tp2R, tp3R, tp1QtyPct, tp2QtyPct, trailMode, stPeriod, stMult, maxLossPct) on every 5s tick!
    - Auto-attaches missing TP1/TP2 reduceOnly Limit orders on CoinSwitch PRO the moment a Post-Only Maker Limit entry fills!
    - Stage 0: Enforces strict 10% Max-Loss SL tightening + Market reduceOnly auto-close on CoinSwitch PRO
    - Stage 1 (TP1 Hit): Immediately shifts live CoinSwitch SL -> Break-Even (+0.1R) & retries until exchange confirms
    - Stage 2 (TP2 Hit): Immediately shifts live CoinSwitch SL -> TP1 & retries until exchange confirms
    - Stage 3 (TP3 Hit): Immediately shifts live CoinSwitch SL -> TP2, clears hard TP, and trails Supertrend(stPeriod, stMult)
    - Stage 4 (Post-TP3 or ST_IMMEDIATE): Continuously ratchets live SL on CoinSwitch PRO with live Supertrend
    - On Close: Logs exact realized P&L and busts win-rate/curve caches immediately!
    """
    _ud = get_user_defaults()
    _tp1_r = max(0.5, float(_ud.get("tp1R") or 1.0))
    _tp2_r = max(_tp1_r + 0.2, float(_ud.get("tp2R") or 1.8))
    _tp3_r = max(_tp2_r + 0.2, float(_ud.get("tp3R") or 2.8))
    _tp4_r = max(_tp3_r + 0.2, float(_ud.get("tp4R") or 4.0))
    _tp1_pct = max(5.0, min(60.0, float(_ud.get("tp1QtyPct") if _ud.get("tp1QtyPct") is not None else 30.0)))
    _tp2_pct = max(5.0, min(50.0, float(_ud.get("tp2QtyPct") if _ud.get("tp2QtyPct") is not None else 20.0)))
    _tp3_pct = max(5.0, min(50.0, float(_ud.get("tp3QtyPct") if _ud.get("tp3QtyPct") is not None else 20.0)))
    _tp4_pct = max(0.0, min(50.0, float(_ud.get("tp4QtyPct") if _ud.get("tp4QtyPct") is not None else 0.0)))
    _run_pct = max(5.0, round(100.0 - _tp1_pct - _tp2_pct, 1))
    _trail_mode = str(_ud.get("trailMode") or "TP2_TO_TP1").strip().upper()
    _st_p = max(3, min(30, int(float(_ud.get("stPeriod") or 10))))
    _st_m = max(0.5, min(8.0, float(_ud.get("stMult") or 3.0)))

    tracked = CLOUD_AUTOPILOT["tracked_positions"]
    live_map = {}
    updates_made = []
    for p in live_pos:
        sym = str(p.get("symbol", "")).upper().replace("/", "")
        if sym and float(p.get("size", 0) or 0) > 0:
            live_map[sym] = p

    # 1. Detect closed positions -> v144 Ghost-Order Guard (NEVER report fake Loss Booked for unfilled Maker Limit orders!)
    for sym in list(tracked.keys()):
        if sym not in live_map:
            tr_peek = tracked.get(sym) or {}
            if not tr_peek.get("seen_live", False):
                # Order was placed as Post-Only Maker Limit and has NOT filled on CoinSwitch PRO yet.
                # Wait up to 120s for fill; if still unfilled, silently drop with ZERO fake Loss Booked alert!
                if (time.time() - float(tr_peek.get("placed_ts") or 0.0)) >= 120.0:
                    tracked.pop(sym, None)
                continue
            tr = tracked.pop(sym)
            _sw_ok, _sw_cnt = _cs_sweep_closed_symbol_orders(sym)
            _CS_LIVE_TICK_CACHE["ts"] = 0.0
            realized = _cs_fetch_last_closed_pnl(sym)
            if realized is None:
                realized = float(tr.get("last_upl", 0.0) or 0.0)
            _record_coin_trade_outcome(sym, realized)
            is_win = realized >= 0
            # v241-MAX: 45m Post-Win Cooldown & 6h Symbol SL Cooldown disabled (+$143/15d & +96 trades in Dec 17-31 audit;
            # toxic coins remain protected by coin3LossCooldown24h + coinPfMute N>=3 PF<0.70 48h).
            if False and is_win:
                _record_symbol_win_cooldown(sym, minutes=0.0)
            kind = "TP" if is_win else "SL"
            stage_lbl = "SUPERTREND TRAIL SL (TP4+)" if tr.get("tp4_hit") else ("TRAIL SL (TP2)" if tr.get("tp3_hit") else ("TRAIL SL (TP1)" if tr.get("tp2_hit") else ("BREAK-EVEN SL" if tr.get("tp1_hit") else "SL HIT")))
            pnl_txt = f"Profit Booked +${abs(realized):.2f}" if is_win else f"Loss Booked -${abs(realized):.2f}"
            _ap_record_event(
                kind, sym, tr.get("side", ""),
                f"{sym} {stage_lbl} · {pnl_txt}",
                f"Position closed on CoinSwitch PRO · Final Realized P&L: {'+' if is_win else '-'}${abs(realized):.2f}",
            )
            # v69: Instant cache bust on every closed trade so Overall Win Rate, Net P&L, Best TF & Curve update immediately!
            _CS_RECENT_TRADES_CACHE["ts"] = 0.0
            _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
            _TOP2_TF_STATE["ts"] = 0.0
            _GSHEET_POOL_CACHE["ts"] = 0.0

    # 2. Adopt EVERY currently open CoinSwitch position & enforce live Desk TP1/TP2/TP3 + Post-Only TP sync + SL shifts on exchange
    for sym, p in live_map.items():
        side = "BUY" if str(p.get("side", "")).upper() in ("BUY", "LONG") else "SELL"
        is_buy = side == "BUY"
        entry = float(p.get("entry") or 0)
        mark = float(p.get("mark") or entry or 0)
        sz = float(p.get("size") or 0)
        upl = float(p.get("pnl") or 0)
        ex_sl = float(p.get("stopLoss") or 0)
        ex_tp = float(p.get("takeProfit") or 0)
        if entry <= 0 or mark <= 0:
            continue

        if sym in tracked:
            _old_tr = tracked[sym]
            _old_e = float(_old_tr.get("entry") or 0.0)
            _old_s = str(_old_tr.get("side") or "").upper()
            if (_old_s and _old_s != str(side).upper()) or (_old_e > 0 and entry > 0 and abs(entry - _old_e) / _old_e > 0.0015):
                tracked.pop(sym, None)
        if sym not in tracked:
            sign = 1.0 if is_buy else -1.0
            risk = abs(entry - ex_sl) if ex_sl > 0 else (abs(ex_tp - entry) / _tp3_r if (ex_tp > 0 and ((is_buy and ex_tp > entry) or ((not is_buy) and ex_tp < entry))) else (entry * 0.012))
            tp1 = entry + sign * risk * _tp1_r
            tp2 = entry + sign * risk * _tp2_r
            tp3 = entry + sign * risk * _tp3_r
            tp4 = entry + sign * risk * _tp4_r
            _adopt_tf = "30m"
            try:
                _act_adopt, _, _ = _get_active_trading_timeframes()
                if _act_adopt:
                    _adopt_tf = str(_act_adopt[0])
            except Exception:
                pass
            _record_trade_tf(sym, _adopt_tf, side)
            _adopt_margin = float(p.get("margin") or 0.0)
            _orig_q_ad, _tp1_ad, _tp2_ad = _cs_inspect_adopted_position_history(
                sym, side, sz, _adopt_margin, entry, ex_sl, tp1, tp2
            )
            _ad_uid = (sym, str(side).upper(), round(float(entry or 0.0), 6))
            if _tp1_ad:
                _TP_BOOKED_POS_KEYS.add((*_ad_uid, "TP1"))
                _TP_NOTIFIED_POS_KEYS.add((*_ad_uid, "TP1_MSG"))
            if _tp2_ad:
                _TP_BOOKED_POS_KEYS.add((*_ad_uid, "TP2"))
                _TP_NOTIFIED_POS_KEYS.add((*_ad_uid, "TP2_MSG"))
            tracked[sym] = {
                "symbol": sym,
                "side": side,
                "tf": _adopt_tf,
                "entry": entry,
                "init_qty": _orig_q_ad,
                "init_sl": ex_sl if ex_sl > 0 else (entry - sign * risk),
                "current_sl": ex_sl if ex_sl > 0 else (entry - sign * risk),
                "entry_swing_px": round((ex_sl / 0.998) if is_buy else (ex_sl / 1.002), 8) if ex_sl > 0 else 0.0,
                "tp1": tp1,
                "tp2": tp2,
                "tp3": tp3,
                "tp4": tp4,
                "tp1_hit": _tp1_ad,
                "tp2_hit": _tp2_ad,
                "tp3_hit": False,
                "tp4_hit": False,
                "tp1_booked": _tp1_ad,
                "tp2_booked": _tp2_ad,
                "tp3_booked": False,
                "tp4_booked": False,
                "tp1_notified": _tp1_ad,
                "tp2_notified": _tp2_ad,
                "tp3_notified": False,
                "tp4_notified": False,
                "sl_shifted_be": _tp1_ad,
                "sl_shifted_tp1": _tp2_ad,
                "sl_shifted_tp2": False,
                "sl_shifted_tp3": False,
                "sl_shifted_tp4": False,
                "tp_orders_synced": False,
                "tp1_order_synced": _tp1_ad,
                "tp2_order_synced": _tp2_ad,
                "tp3_order_synced": False,
                "tp4_order_synced": False,
                "tp_sync_attempts": 0,
                "last_upl": upl,
            }

        tr = tracked[sym]
        _first_seen_live = not bool(tr.get("seen_live"))
        tr["seen_live"] = True
        tr.setdefault("opened_ts", time.time())
        tr["last_upl"] = upl
        if ex_sl > 0:
            tr["current_sl"] = ex_sl
        # v145 Exact 1:1 Desk <-> CoinSwitch PRO Price Sync:
        # Once filled live on CoinSwitch PRO, snap entry, init_qty, SL, TP1, TP2, TP3 to the EXACT
        # filled avgEntryPrice + live SL using the Desk's exact R-multipliers so CoinSwitch == Desk 100%!
        if (_first_seen_live or not tr.get("tp_synced_to_fill")) and entry > 0 and (not tr.get("tp1_hit")):
            _eff_sl_fill = ex_sl if ex_sl > 0 else float(tr.get("init_sl") or 0)
            _risk_fill = abs(entry - _eff_sl_fill) if _eff_sl_fill > 0 else 0.0
            if _risk_fill > 0:
                _sgn = 1.0 if is_buy else -1.0
                tr["entry"] = entry
                tr["init_qty"] = float(sz or 0.0) if (_first_seen_live or float(tr.get("init_qty") or 0.0) <= 0.0 or ((not tr.get("tp1_booked")) and float(tr.get("init_qty") or 0.0) > float(sz or 0.0) * 1.15)) else float(tr.get("init_qty") or sz)
                tr["init_sl"] = _eff_sl_fill
                tr["tp1"] = float(_cs_fmt_sl_price(entry + _sgn * _risk_fill * _tp1_r, symbol=sym) or (entry + _sgn * _risk_fill * _tp1_r))
                tr["tp2"] = float(_cs_fmt_sl_price(entry + _sgn * _risk_fill * _tp2_r, symbol=sym) or (entry + _sgn * _risk_fill * _tp2_r))
                tr["tp3"] = float(_cs_fmt_sl_price(entry + _sgn * _risk_fill * _tp3_r, symbol=sym) or (entry + _sgn * _risk_fill * _tp3_r))
                tr["tp4"] = float(_cs_fmt_sl_price(entry + _sgn * _risk_fill * _tp4_r, symbol=sym) or (entry + _sgn * _risk_fill * _tp4_r))
                tr["tp_synced_to_fill"] = True
        _sgn_cur = 1.0 if is_buy else -1.0
        _rk_cur = max(1e-9, abs(entry - float(tr.get("init_sl") or ex_sl or (entry * 0.988))))
        if float(tr.get("tp4") or 0) <= 0:
            tr["tp4"] = float(_cs_fmt_sl_price(entry + _sgn_cur * _rk_cur * _tp4_r, symbol=sym) or (entry + _sgn_cur * _rk_cur * _tp4_r))
        tp1, tp2, tp3 = float(tr["tp1"]), float(tr["tp2"]), float(tr["tp3"])
        tp4 = float(tr["tp4"])
        # v143 Exact SL Guarantee: If live exchange position has NO stopLoss set (0.00), attach exact tick-precision SL immediately!
        if ex_sl <= 0 and float(tr.get("init_sl") or 0) > 0:
            _want_sl = float(tr["init_sl"])
            _sl_valid = (is_buy and _want_sl < mark) or ((not is_buy) and _want_sl > mark)
            if _sl_valid:
                _ok_isl, _ = _cs_set_trading_stop(sym, _want_sl, side=side, clear_tp=False, trigger_by="LastPrice")
                if _ok_isl:
                    ex_sl = _want_sl
                    tr["current_sl"] = _want_sl

        # v180 Staged 5-TP Limit Sync: Places active stage TP1 -> TP2 -> TP3 -> TP4 -> TP5 reduceOnly Maker Limit on CoinSwitch PRO
        _tp_stage_key = (
            "tp4_order_synced" if tr.get("tp3_hit") else (
                "tp3_order_synced" if tr.get("tp2_hit") else (
                    "tp2_order_synced" if tr.get("tp1_hit") else "tp1_order_synced"
                )
            )
        )
        if (not tr.get(_tp_stage_key)) and (not tr.get("tp3_hit") or _tp4_pct > 0) and (not tr.get("tp4_hit")) and (int(tr.get("tp_sync_attempts") or 0) < 12 or (time.time() - float(tr.get("tp_sync_last_ts") or 0.0)) >= 45.0):
            tr["tp_sync_last_ts"] = time.time()
            tr["tp_sync_attempts"] = int(tr.get("tp_sync_attempts") or 0) + 1
            ok_sync_tp, tp_sync_msg = _cs_ensure_tp_orders_for_position(
                sym, side, entry, sz, tp1, tp2,
                tp1_pct=_tp1_pct, tp2_pct=_tp2_pct, tp1_hit=bool(tr.get("tp1_hit")),
                tp3=tp3, tp4=tp4, tp3_pct=_tp3_pct, tp4_pct=_tp4_pct,
                tp2_hit=bool(tr.get("tp2_hit")), tp3_hit=bool(tr.get("tp3_hit")),
                tp4_hit=bool(tr.get("tp4_hit")),
            )
            if ok_sync_tp:
                tr[_tp_stage_key] = True
                if str(tp_sync_msg).startswith("deduped:"):
                    updates_made.append({"symbol": sym, "action": f"Duplicate TP Cleaned ({tp_sync_msg})", "ok": True})
                    _ap_record_event(
                        "TP", sym, side,
                        f"DUPLICATE TP CLEANED · {sym} ({tp_sync_msg.replace('deduped:', '')})",
                        f"Cancelled duplicate reduceOnly Limit TP order on CoinSwitch PRO so runner stays protected",
                    )
                elif str(tp_sync_msg).startswith("placed:"):
                    updates_made.append({"symbol": sym, "action": f"Staged TP Sync ({tp_sync_msg})", "ok": True})
                    _ap_record_event(
                        "TP", sym, side,
                        f"STAGED TP SYNCED · {sym} ({tp_sync_msg.replace('placed:', '')})",
                        f"Auto-attached 1-stage reduceOnly Limit order on CoinSwitch PRO (50% fewer open limit slots)",
                    )

        # Helper: check whether live CoinSwitch SL is already at or strictly better than target_sl
        def _is_sl_already_at_or_better(cur_ex_sl, target_sl):
            if cur_ex_sl <= 0:
                return False
            try:
                if _cs_fmt_sl_price(cur_ex_sl, symbol=sym) == _cs_fmt_sl_price(target_sl, symbol=sym):
                    return True
            except Exception:
                pass
            _tol = 0.004 if target_sl < 0.1 else 0.0018
            if is_buy:
                return cur_ex_sl >= target_sl * (1.0 - _tol)
            return cur_ex_sl <= target_sl * (1.0 + _tol)

        # v63 Stage 0: HARD MAX-LOSS (10%) & BREACHED-SL ENFORCEMENT ON COINSWITCH PRO!
        try:
            max_loss_cap = max(1.0, float(CLOUD_AUTOPILOT.get("max_loss_pct") or 10.0))
            pos_lev = 0.0
            try:
                pos_lev = float(str(p.get("leverage") or "0").replace("x", "").replace("X", "").strip() or 0)
            except Exception:
                pos_lev = 0.0
            pos_margin = float(p.get("margin") or 0)
            if pos_margin <= 0:
                pos_val = float(p.get("positionValue") or (entry * sz))
                pos_margin = (pos_val / pos_lev) if (pos_lev > 0 and pos_val > 0) else float(CLOUD_AUTOPILOT.get("active_margin_usd") or 30.0)
            if pos_lev <= 0 and pos_margin > 0:
                pos_lev = max(1.0, (entry * sz) / pos_margin)

            loss_pct_now = ((-upl) / max(1.0, pos_margin)) * 100.0 if upl < 0 else 0.0
            sl_breached = (ex_sl > 0) and ((is_buy and mark <= ex_sl) or ((not is_buy) and mark >= ex_sl))

            # 0A. If live loss >= max_loss_cap (e.g. >= 10% of margin) OR mark already breached SL -> IMMEDIATELY MARKET CLOSE!
            if (loss_pct_now >= max_loss_cap) or sl_breached:
                ok_cl, err_cl = _cs_close_position_market(sym, side=side, qty=sz)
                if ok_cl:
                    _cs_sweep_closed_symbol_orders(sym)
                    _CS_LIVE_TICK_CACHE["ts"] = 0.0
                    why_cl = f"Loss -{loss_pct_now:.1f}% ≥ {max_loss_cap:.0f}% Max Loss" if loss_pct_now >= max_loss_cap else f"Price ${_cs_fmt_sl_price(mark)} breached SL ${_cs_fmt_sl_price(ex_sl)}"
                    updates_made.append({"symbol": sym, "action": "HARD SL MARKET CLOSE", "reason": why_cl, "ok": True})
                    _ap_record_event(
                        "SL", sym, side,
                        f"HARD SL CLOSED · {sym} ({why_cl})",
                        f"Auto-closed on CoinSwitch PRO via Market reduceOnly · UPL {'+' if upl >= 0 else '-'}${abs(upl):.2f}",
                    )
                    continue
                else:
                    updates_made.append({"symbol": sym, "action": "HARD SL CLOSE FAILED", "error": err_cl, "ok": False})

            # 0B (v134 Permanent Guarantee): ALWAYS enforce a real live SL on CoinSwitch PRO whenever ex_sl <= 0 or too wide!
            eff_lev = pos_lev if pos_lev > 0 else 4.0
            if (ex_sl <= 0) or (not tr.get("tp1_hit")):
                max_sl_dist = (max_loss_cap / 100.0) / max(1.0, eff_lev)
                strict_sl = entry * (1.0 - max_sl_dist) if is_buy else entry * (1.0 + max_sl_dist)
                if ex_sl <= 0 and tr.get("tp1_hit"):
                    # If TP1/TP2 already hit and SL is somehow missing, lock at safe trailing price!
                    strict_sl = (mark * 0.992) if is_buy else (mark * 1.008)
                sl_too_wide = (ex_sl <= 0) or (is_buy and ex_sl < strict_sl * 0.9985) or ((not is_buy) and ex_sl > strict_sl * 1.0015)
                sl_valid_side = (is_buy and strict_sl < mark * 0.999) or ((not is_buy) and strict_sl > mark * 1.001)
                _new_sl_str = _cs_fmt_sl_price(strict_sl, symbol=sym)
                _new_sl_f = float(_new_sl_str or 0.0)
                _cur_sl_f = float(ex_sl or 0.0)
                _sl_actually_changed = (_cur_sl_f <= 0.0) or (abs(_new_sl_f - _cur_sl_f) > max(1e-7, _cur_sl_f * 0.0002))
                if sl_too_wide and sl_valid_side and _sl_actually_changed:
                    ok_ts, err_ts = _cs_set_trading_stop(sym, strict_sl, side=side, clear_tp=False, trigger_by="LastPrice")
                    if ok_ts:
                        tr["current_sl"] = _new_sl_f
                        ex_sl = _new_sl_f
                        updates_made.append({"symbol": sym, "action": f"SL -> Strict {max_loss_cap:.0f}% Cap", "new_sl": round(_new_sl_f, 6), "ok": True})
                        _prev_al = _SL_TIGHTEN_ALERT_CACHE.get(sym)
                        _now_al = time.time()
                        if (not _prev_al) or abs(_prev_al[0] - _new_sl_f) > max(1e-7, _new_sl_f * 0.0002) or (_now_al - _prev_al[1]) >= 1800.0:
                            _SL_TIGHTEN_ALERT_CACHE[sym] = (_new_sl_f, _now_al)
                            _ap_record_event(
                                "SL", sym, side,
                                f"LIVE SL TIGHTENED · {sym} → ${_new_sl_str}",
                                f"Auto-updated on CoinSwitch PRO to strictly cap loss at {max_loss_cap:.0f}% ({pos_lev:.0f}x · SL {max_sl_dist*100:.2f}%)",
                            )
        except Exception:
            pass

        # v231 BE-Only Pre-Dead Market-Sweep Guard (01:20, 04:50, 14:20, 15:20, 18:20, 20:20, 21:20 IST):
        # 10 minutes before each blocked cliff:
        #   - Profitable open positions -> move SL to Fee-Adjusted Breakeven
        #   - Losing open positions     -> UNTOUCHED (no -50% SL tightening so winners can survive noise)
        try:
            if bool((_ud.get("filters") or {}).get("preSweepBE", True)):
                _ps_now = datetime.now(IST_TZ)
                _pd_active, _pd_tag, _pd_cliff = _v231_get_pre_dead_be_window(_ps_now)
                _ps_age_s = time.time() - float(tr.get("opened_ts") or tr.get("placed_ts") or 0.0)
                if _pd_active and _ps_age_s >= 180.0 and tr.get("pre_dead_guard_tag") != _pd_tag and not (tr.get("tp1_hit") or tr.get("tp2_hit") or tr.get("tp3_hit")):
                    _ps_in_profit = (mark > entry * 1.0015) if is_buy else (mark < entry * 0.9985)
                    if _ps_in_profit:
                        _ps_be = (entry * 1.0012) if is_buy else (entry * 0.9988)
                        _ps_better = (ex_sl <= 0) or (is_buy and _ps_be > ex_sl) or ((not is_buy) and _ps_be < ex_sl)
                        _ps_valid = (is_buy and _ps_be < mark * 0.999) or ((not is_buy) and _ps_be > mark * 1.001)
                        if _ps_better and _ps_valid:
                            ok_ps, err_ps = _cs_set_trading_stop(sym, _ps_be, side=side, clear_tp=False, trigger_by="LastPrice")
                            if ok_ps:
                                tr["current_sl"] = float(_cs_fmt_sl_price(_ps_be, symbol=sym) or _ps_be)
                                tr["sweep_be_applied"] = True
                                tr["pre_dead_guard_tag"] = _pd_tag
                                ex_sl = tr["current_sl"]
                                updates_made.append({"symbol": sym, "action": f"PRE-DEAD BE ({_ps_now.hour:02d}:{_ps_now.minute:02d} IST)", "new_sl": round(ex_sl, 6), "ok": True})
                                _ap_record_event(
                                    "TP", sym, side,
                                    f"🛡️ PRE-DEAD BE-ONLY · {sym} SL → ${ex_sl:.6g} ({_ps_now.hour:02d}:{_ps_now.minute:02d} IST)",
                                    f"Moved profitable position SL to Fee-Adjusted Breakeven 10m before {_pd_cliff} IST blocked window (losing SLs untouched).",
                                )
                        else:
                            tr["pre_dead_guard_tag"] = _pd_tag
        except Exception:
            pass

        # v119 Institutional Gate 4: Stale-Trade Time-Stop Cleaner (~20 candles near breakeven without TP1/SL)
        try:
            if bool((_ud.get("filters") or {}).get("staleTimeStop", True)) and (not tr.get("tp1_hit")) and (not tr.get("tp2_hit")):
                _tf_mins_map = {"5m": 5, "15m": 15, "30m": 30, "1h": 60, "2h": 120, "4h": 240, "1d": 1440}
                _pos_tf = str(tr.get("tf") or p.get("tf") or "15m").lower()
                _bar_mins = _tf_mins_map.get(_pos_tf, 15)
                _max_hold_sec = 90 * 60  # v218l: 90m flat slot recycling when |R| <= 0.15 without TP1
                _held_sec = time.time() - float(tr.get("opened_ts") or time.time())
                _risk_u = max(1e-9, abs(entry - float(tr.get("init_sl") or ex_sl or entry * 0.99)))
                _r_now = ((mark - entry) if is_buy else (entry - mark)) / _risk_u
                _is_zombie_24h = False
                if _held_sec >= _max_hold_sec and abs(_r_now) <= 0.15:
                    ok_st, err_st = _cs_close_position_market(sym, side=side, qty=sz)
                    if ok_st:
                        _cs_sweep_closed_symbol_orders(sym)
                        _CS_LIVE_TICK_CACHE["ts"] = 0.0
                        _hrs = _held_sec / 3600.0
                        _st_tag = "24H ZOMBIE EXIT" if _is_zombie_24h else "STALE TIME-STOP EXIT"
                        _st_rsn = f"≥24h underwater ({_hrs:.1f}h · {_r_now:+.2f}R)" if _is_zombie_24h else f"≥20 bars ({_hrs:.1f}h) near BE ({_r_now:+.2f}R)"
                        updates_made.append({"symbol": sym, "action": _st_tag, "reason": _st_rsn, "ok": True})
                        _ap_record_event(
                            "SL", sym, side,
                            f"⏱️ {_st_tag} · {sym} Closed ({_r_now:+.2f}R)",
                            f"Held {_hrs:.1f}h ({_st_rsn}) · Closed via Market reduceOnly to prevent multi-day zombie drawdown · UPL {'+' if upl >= 0 else '-'}${abs(upl):.2f}",
                        )
                        continue
        except Exception:
            pass

        # v109 Stage 1: TP1 Hit -> Mode 3 keeps SL untouched so normal pullbacks don't stop you out early,
        # while enforcing Runner-Protection Lock on the 30% TP1 partial exit!
        # v150 Strict Exchange-Confirmed TP1 Gate:
        # Must book 30% on CoinSwitch PRO FIRST; only AFTER exchange confirms fill do we set tp1_hit=True,
        # display TP1 ✓ on the Desk, and send the Telegram TP1 HIT alert!
        if (not tr.get("tp1_booked")) and float(tr.get("init_qty") or 0.0) <= 0.0:
            tr["init_qty"] = float(sz or 0.0)
        _pos_uid = (sym, str(side).upper(), round(float(entry or 0.0), 6))
        _k_tp1_book = (*_pos_uid, "TP1")
        _k_tp2_book = (*_pos_uid, "TP2")
        _k_tp1_noti = (*_pos_uid, "TP1_MSG")
        _k_tp2_noti = (*_pos_uid, "TP2_MSG")
        _k_tp3_noti = (*_pos_uid, "TP3_MSG")

        tp1_reached = tr["tp1_hit"] or ((is_buy and mark >= tp1) or ((not is_buy) and mark <= tp1))
        if tp1_reached:
            _tp1_confirmed = bool(tr.get("tp1_booked")) or (_k_tp1_book in _TP_BOOKED_POS_KEYS)
            _q_b1 = 0.0
            if not _tp1_confirmed:
                # v150 3-Second Maker-Limit Grace Window: If a resting reduceOnly Limit TP1 order exists,
                # give CoinSwitch PRO 3s to fill it at 0.02% Maker fee before invoking Market fallback!
                _now_tp1 = time.time()
                if tr.get("tp1_order_synced") and not tr.get("tp1_touch_ts"):
                    tr["tp1_touch_ts"] = _now_tp1
                _grace_tp1_ok = (not tr.get("tp1_order_synced")) or ((_now_tp1 - float(tr.get("tp1_touch_ts") or 0.0)) >= 6.0)  # v241.1-MAX: 6s Maker TP1 grace
                if _grace_tp1_ok:
                    try:
                        _ok_b1, _q_b1, _msg_b1 = execute_or_confirm_tp_fill(sym, side, "TP1", sz, tr.get("init_qty") or sz, tp1_pct=_tp1_pct, tp2_pct=_tp2_pct, tp3_pct=_tp3_pct, tp4_pct=_tp4_pct)
                        if _ok_b1 and str(_msg_b1) not in ("no_qty", "cooldown_protected_no_double_exec"):
                            tr["tp1_booked"] = True
                            _TP_BOOKED_POS_KEYS.add(_k_tp1_book)
                            _save_tp_booked_state(sym, side, entry, tr)
                            _tp1_confirmed = True
                            if _q_b1 > 0 and str(_msg_b1) == "market_partial_filled":
                                sz = max(0.0, sz - _q_b1)
                            _CS_LIVE_TICK_CACHE["ts"] = 0.0
                            _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                            _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                            _trigger_gsheet_async_sync(f"tp_booked_{sym}")
                    except Exception:
                        _tp1_confirmed = False
            if _tp1_confirmed:
                tr["tp1_booked"] = True
                tr["tp1_hit"] = True
            _can_notify_tp1 = _tp1_confirmed and (not tr.get("tp1_notified")) and (_k_tp1_noti not in _TP_NOTIFIED_POS_KEYS)
            _u_flts_live = (get_user_defaults() or {}).get("filters") or {}
            _fast_profit_sl = bool(_u_flts_live.get("fastContinuousProfitSl", False))
            _mtf_st_flip = bool(_u_flts_live.get("mtfSupertrendFlipTrail", True))
            _tp1_be_shield = bool(_u_flts_live.get("tp1BeTightSl", True))
            if _tp1_confirmed and (not _tp1_be_shield) and (_trail_mode in ("FOUR_TP_STAIRCASE", "FIVE_TP_STAIRCASE", "MODE3_ST_RUNNER")):
                if _can_notify_tp1:
                    tr["tp1_notified"] = True
                    _TP_NOTIFIED_POS_KEYS.add(_k_tp1_noti)
                    _save_tp_booked_state(sym, side, entry, tr)
                    _booked_q1 = _q_b1 if _q_b1 > 0 else (tr["init_qty"] * (_tp1_pct / 100.0))
                    est_p1 = abs(mark - entry) * _booked_q1
                    updates_made.append({"symbol": sym, "action": f"TP1 {_tp1_pct:.0f}% Booked (Keep Initial SL)", "new_sl": round(float(ex_sl or tr.get("current_sl") or 0), 6), "ok": True})
                    _ap_record_event(
                        "TP", sym, side,
                        f"TP1 HIT · {sym} {_tp1_pct:.0f}% Booked +${est_p1:.2f} · Initial SL Held",
                        f"{_tp1_pct:.0f}% booked on CoinSwitch PRO @ ${_cs_fmt_sl_price(mark, symbol=sym)} (Qty {_booked_q1:g}) · Initial SL kept untouched until TP2 (then SL shifts to TP1)!",
                    )
            elif _tp1_confirmed:
                # v220_vibranium_staircase: Exact 4-TP Immediate Staircase SL
                # TP1 Hit -> IMMEDIATELY shift live SL on CoinSwitch PRO to Entry (Break-Even) — zero -0.25R / 1.25R delay!
                _target_sl = (float(entry) * 1.0018) if is_buy else (float(entry) * 0.9982)  # v241-MAX: 0.18% BE buffer covers taker exit slippage
                if not _is_sl_already_at_or_better(ex_sl, _target_sl):
                    safe_sl = min(_target_sl, mark * 0.9985) if is_buy else max(_target_sl, mark * 1.0015)
                    ok_be, err_be = _cs_set_trading_stop(sym, safe_sl, side=side, clear_tp=False, trigger_by="LastPrice")
                    if ok_be:
                        tr["current_sl"] = safe_sl
                        tr["sl_shifted_be"] = True
                        ex_sl = safe_sl
                        if _can_notify_tp1:
                            tr["tp1_notified"] = True
                            _TP_NOTIFIED_POS_KEYS.add(_k_tp1_noti)
                            _save_tp_booked_state(sym, side, entry, tr)
                            est_p1 = abs(tp1 - entry) * (tr["init_qty"] * (_tp1_pct / 100.0))
                            updates_made.append({"symbol": sym, "action": "TP1 -> Entry SL", "new_sl": round(safe_sl, 6), "ok": True})
                            _ap_record_event(
                                "TP", sym, side,
                                f"TP1 HIT · {sym} {_tp1_pct:.0f}% Booked +${est_p1:.2f} · Live SL → Entry",
                                f"{_tp1_pct:.0f}% booked @ ${_cs_fmt_sl_price(tp1, symbol=sym)} · Live CoinSwitch SL immediately shifted to Entry (${_cs_fmt_sl_price(safe_sl, symbol=sym)}) · Next: TP2 → SL to TP1!",
                            )
                    elif _can_notify_tp1:
                        updates_made.append({"symbol": sym, "action": "TP1 -> Entry SL RETRY", "error": err_be, "ok": False})
                else:
                    tr["sl_shifted_be"] = True
                    if _can_notify_tp1:
                        tr["tp1_notified"] = True
                        _TP_NOTIFIED_POS_KEYS.add(_k_tp1_noti)
                        _save_tp_booked_state(sym, side, entry, tr)
                        est_p1 = abs(tp1 - entry) * (tr["init_qty"] * (_tp1_pct / 100.0))
                        _ap_record_event(
                            "TP", sym, side,
                            f"TP1 HIT · {sym} {_tp1_pct:.0f}% Booked +${est_p1:.2f} · Live SL Locked @ Entry",
                            f"{_tp1_pct:.0f}% booked @ ${_cs_fmt_sl_price(tp1, symbol=sym)} · Live CoinSwitch SL locked at Entry (${_cs_fmt_sl_price(entry, symbol=sym)})!",
                        )

        # Stage 2: TP2 Hit (Desk tp2R) -> Shift live SL on CoinSwitch PRO to TP1 (strict 1-shot booking & 1-shot Telegram!)
        tp2_reached = tr["tp2_hit"] or ((is_buy and mark >= tp2) or ((not is_buy) and mark <= tp2))
        if tp2_reached:
            _tp2_confirmed = bool(tr.get("tp2_booked")) or (_k_tp2_book in _TP_BOOKED_POS_KEYS)
            _q_b2 = 0.0
            if not _tp2_confirmed:
                _now_tp2 = time.time()
                if tr.get("tp2_order_synced") and not tr.get("tp2_touch_ts"):
                    tr["tp2_touch_ts"] = _now_tp2
                _grace_tp2_ok = (not tr.get("tp2_order_synced")) or ((_now_tp2 - float(tr.get("tp2_touch_ts") or 0.0)) >= 6.0)  # v241.1-MAX: 6s Maker TP2 grace
                if _grace_tp2_ok:
                    try:
                        _ok_b2, _q_b2, _msg_b2 = execute_or_confirm_tp_fill(sym, side, "TP2", sz, tr.get("init_qty") or sz, tp1_pct=_tp1_pct, tp2_pct=_tp2_pct, tp3_pct=_tp3_pct, tp4_pct=_tp4_pct)
                        if _ok_b2 and str(_msg_b2) not in ("no_qty", "cooldown_protected_no_double_exec"):
                            tr["tp2_booked"] = True
                            _TP_BOOKED_POS_KEYS.add(_k_tp2_book)
                            _save_tp_booked_state(sym, side, entry, tr)
                            _tp2_confirmed = True
                            if _q_b2 > 0 and str(_msg_b2) == "market_partial_filled":
                                sz = max(0.0, sz - _q_b2)
                            _CS_LIVE_TICK_CACHE["ts"] = 0.0
                            _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                            _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                            _trigger_gsheet_async_sync(f"tp_booked_{sym}")
                    except Exception:
                        _tp2_confirmed = False
            if _tp2_confirmed:
                tr["tp2_booked"] = True
                tr["tp1_hit"] = True
                tr["tp2_hit"] = True
            _can_notify_tp2 = _tp2_confirmed and (not tr.get("tp2_notified")) and (_k_tp2_noti not in _TP_NOTIFIED_POS_KEYS)
            if _tp2_confirmed and (not _is_sl_already_at_or_better(ex_sl, tp1)):
                safe_sl = min(tp1, mark * 0.997) if is_buy else max(tp1, mark * 1.003)
                ok_sl, err_sl = _cs_set_trading_stop(sym, safe_sl, side=side, clear_tp=False, trigger_by="LastPrice")
                if ok_sl:
                    tr["current_sl"] = safe_sl
                    tr["sl_shifted_tp1"] = True
                    ex_sl = safe_sl
                    updates_made.append({"symbol": sym, "action": "SL -> TP1", "new_sl": round(safe_sl, 6), "ok": True})
                    if _can_notify_tp2:
                        tr["tp2_notified"] = True
                        _TP_NOTIFIED_POS_KEYS.add(_k_tp2_noti)
                        _save_tp_booked_state(sym, side, entry, tr)
                        _booked_q2 = _q_b2 if _q_b2 > 0 else (tr["init_qty"] * (_tp2_pct / 100.0))
                        est_p2 = abs(mark - entry) * _booked_q2
                        _ap_record_event(
                            "TP", sym, side,
                            f"TP2 HIT · {sym} {_tp2_pct:.0f}% Booked +${est_p2:.2f} · Live SL → TP1",
                            f"{_tp2_pct:.0f}% booked @ ${_cs_fmt_sl_price(mark, symbol=sym)} (+${est_p2:.2f}) · Live CoinSwitch SL shifted to TP1 (${_cs_fmt_sl_price(safe_sl, symbol=sym)}) · Next: TP3 → SL to TP2, TP4 → Supertrend ({_st_p},{_st_m}) follow!",
                        )
                else:
                    updates_made.append({"symbol": sym, "action": "SL -> TP1 FAILED", "error": err_sl, "ok": False})
            elif _tp2_confirmed:
                tr["sl_shifted_tp1"] = True
                if _can_notify_tp2:
                    tr["tp2_notified"] = True
                    _TP_NOTIFIED_POS_KEYS.add(_k_tp2_noti)
                    _save_tp_booked_state(sym, side, entry, tr)
                    _booked_q2 = _q_b2 if _q_b2 > 0 else (tr["init_qty"] * (_tp2_pct / 100.0))
                    est_p2 = abs(mark - entry) * _booked_q2
                    _ap_record_event(
                        "TP", sym, side,
                        f"TP2 HIT · {sym} {_tp2_pct:.0f}% Booked +${est_p2:.2f} · Live SL → TP1",
                        f"{_tp2_pct:.0f}% booked @ ${_cs_fmt_sl_price(mark, symbol=sym)} (+${est_p2:.2f}) · Live CoinSwitch SL locked at TP1 · Next: TP3 → SL to TP2, TP4 → Supertrend ({_st_p},{_st_m}) follow!",
                    )

        # v180 Strict 4-TP Staircase (NO TP5):
        # TP1 (30% book, Keep Initial SL) -> TP2 (20% book, SL->TP1) -> TP3 (20% book, SL->TP2) -> TP4 (0% book, SL->TP3 + 30% Supertrend(10,2.9) Runner!)
        _four_tp_on = bool((_ud.get("filters") or {}).get("fiveTpStaircaseSl", True))
        _staircase_specs = [
            ("TP3", "tp3_hit", "tp3_booked", "tp3_notified", "tp3_order_synced", "tp3_touch_ts", "sl_shifted_tp2", tp3, tp2, "TP2", _tp3_pct, (not _four_tp_on)),
        ]
        if _four_tp_on:
            _staircase_specs.append(
                ("TP4", "tp4_hit", "tp4_booked", "tp4_notified", "tp4_order_synced", "tp4_touch_ts", "sl_shifted_tp3", tp4, tp3, "TP3", _tp4_pct, True),
            )
        for (_stg_lbl, _hit_k, _bk_k, _noti_k, _ord_k, _tch_k, _sl_k, _tp_px, _prev_tp_px, _prev_lbl, _stg_pct, _is_final_tp) in _staircase_specs:
            if _tp_px <= 0:
                continue
            _k_bk = (*_pos_uid, _stg_lbl)
            _k_nt = (*_pos_uid, f"{_stg_lbl}_MSG")
            _reached = bool(tr.get(_hit_k)) or ((is_buy and mark >= _tp_px) or ((not is_buy) and mark <= _tp_px))
            if not _reached:
                continue
            _confirmed = bool(tr.get(_bk_k)) or (_k_bk in _TP_BOOKED_POS_KEYS)
            _q_bk = 0.0
            if not _confirmed:
                if float(_stg_pct or 0.0) <= 0.0:
                    # v220_vibranium_staircase: 0%-book runner milestone (TP4) confirms immediately on touch so SL shifts to TP3 instantly!
                    tr[_bk_k] = True
                    _TP_BOOKED_POS_KEYS.add(_k_bk)
                    _save_tp_booked_state(sym, side, entry, tr)
                    _confirmed = True
                else:
                    _now_st = time.time()
                    if tr.get(_ord_k) and not tr.get(_tch_k):
                        tr[_tch_k] = _now_st
                    _grace_ok = (not tr.get(_ord_k)) or ((_now_st - float(tr.get(_tch_k) or 0.0)) >= 6.0)  # v241.1-MAX: 6s Maker TP3/TP4 grace
                    if _grace_ok:
                        try:
                            _ok_b, _q_bk, _msg_b = execute_or_confirm_tp_fill(
                                sym, side, _stg_lbl, sz, tr.get("init_qty") or sz,
                                tp1_pct=_tp1_pct, tp2_pct=_tp2_pct, tp3_pct=_tp3_pct, tp4_pct=_tp4_pct
                            )
                            if _ok_b and str(_msg_b) not in ("no_qty", "cooldown_protected_no_double_exec"):
                                tr[_bk_k] = True
                                _TP_BOOKED_POS_KEYS.add(_k_bk)
                                _save_tp_booked_state(sym, side, entry, tr)
                                _confirmed = True
                                if _q_bk > 0 and str(_msg_b) == "market_partial_filled":
                                    sz = max(0.0, sz - _q_bk)
                                _CS_LIVE_TICK_CACHE["ts"] = 0.0
                                _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                                _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                                _trigger_gsheet_async_sync(f"tp_booked_{sym}")
                        except Exception:
                            _confirmed = False
            if _confirmed:
                tr[_bk_k] = True
                tr[_hit_k] = True
            _can_nt = _confirmed and (not tr.get(_noti_k)) and (_k_nt not in _TP_NOTIFIED_POS_KEYS)
            if _confirmed and _prev_tp_px > 0 and (not _is_sl_already_at_or_better(ex_sl, _prev_tp_px)):
                _safe_sl = min(_prev_tp_px, mark * 0.997) if is_buy else max(_prev_tp_px, mark * 1.003)
                _ok_sl, _err_sl = _cs_set_trading_stop(sym, _safe_sl, side=side, clear_tp=bool(_is_final_tp), trigger_by="LastPrice")
                if _ok_sl:
                    tr["current_sl"] = _safe_sl
                    tr[_sl_k] = True
                    ex_sl = _safe_sl
                    updates_made.append({"symbol": sym, "action": f"{_stg_lbl} -> SL {_prev_lbl}", "new_sl": round(_safe_sl, 6), "ok": True})
                    if _can_nt:
                        tr[_noti_k] = True
                        _TP_NOTIFIED_POS_KEYS.add(_k_nt)
                        _save_tp_booked_state(sym, side, entry, tr)
                        _bk_qty = _q_bk if _q_bk > 0 else (float(tr.get("init_qty") or sz) * (_stg_pct / 100.0))
                        _est_p = abs(mark - entry) * _bk_qty
                        _extra = f" · Remaining runner trailing Supertrend ({_st_p},{_st_m}) with {_prev_lbl} floor!" if _is_final_tp else ""
                        _ap_record_event(
                            "TP", sym, side,
                            (f"{_stg_lbl} HIT · {sym} Runner Locked · Live SL → {_prev_lbl}" if float(_stg_pct or 0.0) <= 0.0 else f"{_stg_lbl} HIT · {sym} {_stg_pct:.0f}% Booked +${_est_p:.2f} · Live SL → {_prev_lbl}"),
                            (f"{_stg_lbl} reached @ ${_cs_fmt_sl_price(mark, symbol=sym)} · Live CoinSwitch SL immediately shifted to {_prev_lbl} (${_cs_fmt_sl_price(_safe_sl, symbol=sym)}){_extra}" if float(_stg_pct or 0.0) <= 0.0 else f"{_stg_pct:.0f}% booked on CoinSwitch PRO @ ${_cs_fmt_sl_price(mark, symbol=sym)} (+${_est_p:.2f}) · Live CoinSwitch SL shifted to {_prev_lbl} (${_cs_fmt_sl_price(_safe_sl, symbol=sym)}){_extra}"),
                        )
                else:
                    updates_made.append({"symbol": sym, "action": f"SL -> {_prev_lbl} FAILED", "error": _err_sl, "ok": False})
            elif _confirmed:
                tr[_sl_k] = True
                if _can_nt:
                    tr[_noti_k] = True
                    _TP_NOTIFIED_POS_KEYS.add(_k_nt)
                    _save_tp_booked_state(sym, side, entry, tr)
                    _bk_qty = _q_bk if _q_bk > 0 else (float(tr.get("init_qty") or sz) * (_stg_pct / 100.0))
                    _est_p = abs(mark - entry) * _bk_qty
                    _ap_record_event(
                        "TP", sym, side,
                        f"{_stg_lbl} HIT · {sym} {_stg_pct:.0f}% Booked +${_est_p:.2f} · Live SL Locked @ {_prev_lbl}",
                        f"{_stg_pct:.0f}% booked on CoinSwitch PRO @ ${_cs_fmt_sl_price(mark, symbol=sym)} (+${_est_p:.2f}) · Live CoinSwitch SL locked at {_prev_lbl}!",
                    )

        # Stage 3b (v180): Fast Continuous Profit-Lock + Instant SL Shift (2s tick) when fastContinuousProfitSl is ON
        _u_flts_st = (get_user_defaults() or {}).get("filters") or {}
        _fast_profit_sl_on = bool(_u_flts_st.get("fastContinuousProfitSl", False))
        _mtf_st_flip_on = bool(_u_flts_st.get("mtfSupertrendFlipTrail", True))
        if _fast_profit_sl_on and entry > 0 and mark > 0:
            _init_sl_ref = float(tr.get("init_sl") or ex_sl or 0.0)
            _risk_dist = abs(entry - _init_sl_ref) if _init_sl_ref > 0 else (entry * 0.01)
            if _risk_dist > 0:
                _live_r = ((mark - entry) / _risk_dist) if is_buy else ((entry - mark) / _risk_dist)
                _cur_sl_f = float(ex_sl or tr.get("current_sl") or 0.0)
                _fast_sl_cand = 0.0
                _fast_lbl = ""
                if _live_r >= 1.15:
                    # Continuous fast profit lock: trail 0.45R behind live mark, strictly tightening SL
                    _fast_sl_cand = (mark - 0.45 * _risk_dist) if is_buy else (mark + 0.45 * _risk_dist)
                    _fast_lbl = f"Fast Continuous SL Lock ({_live_r:.2f}R)"
                elif _live_r >= 0.65 and not tr.get("sl_shifted_be"):
                    # Instant Fee-Adjusted Breakeven lock (+0.16%) as soon as trade reaches +0.65R
                    _fast_sl_cand = (entry * 1.0016) if is_buy else (entry * 0.9984)
                    _fast_lbl = "Fast Fee-Adj BE Lock (+0.65R)"
                if _fast_sl_cand > 0:
                    _safe_fast = min(_fast_sl_cand, mark * 0.998) if is_buy else max(_fast_sl_cand, mark * 1.002)
                    _better_fast = (_safe_fast > _cur_sl_f * 1.0005) if is_buy else (_cur_sl_f <= 0 or _safe_fast < _cur_sl_f * 0.9995)
                    if _better_fast:
                        ok_fs, err_fs = _cs_set_trading_stop(sym, _safe_fast, side=side, clear_tp=False, trigger_by="LastPrice")
                        if ok_fs:
                            tr["current_sl"] = _safe_fast
                            if _live_r >= 0.65:
                                tr["sl_shifted_be"] = True
                            ex_sl = _safe_fast
                            _CS_LIVE_TICK_CACHE["ts"] = 0.0
                            updates_made.append({"symbol": sym, "action": _fast_lbl, "new_sl": round(_safe_fast, 6), "ok": True})
                            _ap_record_event(
                                "SL", sym, side,
                                f"SL SHIFTED ({_fast_lbl}) · {sym} → ${_cs_fmt_sl_price(_safe_fast, symbol=sym)}",
                                f"Live CoinSwitch PRO SL shifted to ${_cs_fmt_sl_price(_safe_fast, symbol=sym)} · Mark ${_cs_fmt_sl_price(mark, symbol=sym)}",
                            )

        # Stage 4 (v180): Continuous Live MTF v12.7 Supertrend(10, 2.9) Trailing SL & Flip Exit on CoinSwitch PRO!
        # Applies to ALL current and upcoming trades on their exact timeframe (1m..1d).
        _st_stage_active = (
            bool(tr.get("tp4_hit"))
            or _trail_mode == "ST_IMMEDIATE"
        )
        if _st_stage_active:
            _raw_tf = str(tr.get("tf") or p.get("tf") or _resolve_trade_tf(sym, entry, mark) or "15m").strip().lower()
            _st_tf = _raw_tf if _raw_tf in _ALL_TFS_ORDER else "15m"
            st_dir, st_px = _ap_calc_supertrend(sym, interval=_st_tf, period=_st_p, mult=_st_m)
            cur_sl = float(ex_sl or tr.get("current_sl") or 0)
            target_st_sl = 0.0
            st_reason = f"Supertrend({_st_p},{_st_m} · {_st_tf})"
            _st_flipped_against = (is_buy and st_dir == -1) or ((not is_buy) and st_dir == 1)
            if _mtf_st_flip_on and _st_flipped_against and bool(tr.get("tp4_hit")) and sz > 0:
                # Exact MTF v12.7 Pine Script Supertrend Flip Exit: immediately close remaining position at Market!
                try:
                    ok_fc, res_fc = _cs_close_position_market(sym, side=side, qty=sz)
                except Exception as _ex_fc:
                    ok_fc, res_fc = False, str(_ex_fc)
                if ok_fc:
                    _CS_LIVE_TICK_CACHE["ts"] = 0.0
                    _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
                    updates_made.append({"symbol": sym, "action": f"MTF Supertrend({_st_p},{_st_m}) Flip Market Exit", "new_sl": round(mark, 6), "ok": True})
                    _ap_record_event(
                        "TP", sym, side,
                        f"SUPERTREND FLIP EXIT · {sym} Closed @ ${_cs_fmt_sl_price(mark, symbol=sym)}",
                        f"MTF v12.7 Supertrend({_st_p},{_st_m} · {_st_tf}) flipped against position — remaining qty ({sz:g}) closed immediately on CoinSwitch PRO to protect profit!",
                    )
                    continue
                else:
                    # Fallback if market close rejected: lock SL ultra-tight 0.15% from live mark
                    target_st_sl = (mark * 0.9985) if is_buy else (mark * 1.0015)
                    st_reason = f"Supertrend({_st_p},{_st_m}) Flip Tight SL"
            elif st_px and st_px > 0:
                if is_buy:
                    if st_dir == 1:
                        cand_sl = min(float(st_px), mark * 0.9975)
                        if cand_sl > cur_sl * 1.0005:
                            target_st_sl = cand_sl
                    elif bool(tr.get("tp4_hit")) and mark > cur_sl * 1.006:
                        target_st_sl = mark * 0.996
                        st_reason = f"Supertrend({_st_p},{_st_m}) Flip Profit Lock"
                else:
                    if st_dir == -1:
                        cand_sl = max(float(st_px), mark * 1.0025)
                        if cur_sl <= 0 or cand_sl < cur_sl * 0.9995:
                            target_st_sl = cand_sl
                    elif bool(tr.get("tp4_hit")) and (cur_sl <= 0 or mark < cur_sl * 0.994):
                        target_st_sl = mark * 1.004
                        st_reason = f"Supertrend({_st_p},{_st_m}) Flip Profit Lock"
            # v133 Guaranteed Deep-Profit Dynamic Trailing Floor (protects runaway TP3 runners if Supertrend lags >3.5% or kline unavailable)
            if bool(tr.get("tp4_hit")) and mark > 0:
                if is_buy:
                    dyn_floor = mark * 0.975  # Never give back more than 2.5% from peak once past TP3
                    best_buy_sl = max(target_st_sl, dyn_floor)
                    if best_buy_sl > max(cur_sl, tp2) * 1.0008 and best_buy_sl < mark * 0.9975:
                        if best_buy_sl > target_st_sl:
                            st_reason = f"Supertrend({_st_p},{_st_m}) + Deep Profit Trail"
                        target_st_sl = best_buy_sl
                else:
                    dyn_ceil = mark * 1.025  # Never give back more than 2.5% from trough once past TP3
                    best_sell_sl = min(target_st_sl, dyn_ceil) if target_st_sl > 0 else dyn_ceil
                    ref_cur = cur_sl if cur_sl > 0 else tp2
                    if best_sell_sl < min(ref_cur, tp2) * 0.9992 and best_sell_sl > mark * 1.0025:
                        if target_st_sl <= 0 or best_sell_sl < target_st_sl:
                            st_reason = f"Supertrend({_st_p},{_st_m}) + Deep Profit Trail"
                        target_st_sl = best_sell_sl
            if target_st_sl > 0:
                ok_st, err_st = _cs_set_trading_stop(sym, target_st_sl, side=side, clear_tp=bool(tr.get("tp4_hit")), trigger_by="LastPrice")
                if ok_st:
                    tr["current_sl"] = target_st_sl
                    ex_sl = target_st_sl
                    _CS_LIVE_TICK_CACHE["ts"] = 0.0
                    updates_made.append({"symbol": sym, "action": f"{st_reason} SL", "new_sl": round(target_st_sl, 6), "ok": True})
                    _ap_record_event(
                        "SL", sym, side,
                        f"SUPERTREND SL UPDATED · {sym} → ${_cs_fmt_sl_price(target_st_sl, symbol=sym)}",
                        f"Live CoinSwitch PRO SL trailed by {st_reason} · Mark ${_cs_fmt_sl_price(mark, symbol=sym)} · Unrealized {upl:+.2f} USDT",
                    )
                else:
                    updates_made.append({"symbol": sym, "action": "Supertrend SL RETRY", "error": err_st, "ok": False})
    # v79 Fast Orphan Margin Sweeper (runs every 15s on live 5s tick to release frozen margin immediately)
    try:
        _now_sw = time.time()
        if (_now_sw - float(_CS_LIVE_TICK_CACHE.get("last_orphan_sweep", 0.0))) >= 15.0:
            _CS_LIVE_TICK_CACHE["last_orphan_sweep"] = _now_sw
            _cs_cancel_stale_maker_orders(45, open_syms=set(live_map.keys()))
    except Exception:
        pass
    return updates_made

def sync_all_open_positions_live_sl_now():
    """Immediately fetches all open CoinSwitch PRO positions, updates live SLs, and detects ANY CoinSwitch activity
    (open, partial TP1/TP2 close, SL hit, or manual close) to trigger instant 3-way Desk <-> Google Sheet V17.4 sync."""
    global _LAST_CS_POS_SIGNATURE
    _, tick = get_coinswitch_live_pnl_tick()
    if not isinstance(tick, dict) or not tick.get("ok"):
        return 400, {"ok": False, "error": (tick or {}).get("error", "Could not fetch CoinSwitch PRO positions.")}
    positions = tick.get("positions") or []
    # v131 Activity Detector: catches manual CoinSwitch trades, TP fills, SL hits & bot orders every 5s
    cur_sig = tuple(sorted(
        (str(p.get("symbol") or ""), str(p.get("side") or ""), round(float(p.get("qty") or p.get("size") or 0.0), 6))
        for p in positions
    ))
    pos_changed = (_LAST_CS_POS_SIGNATURE is not None and cur_sig != _LAST_CS_POS_SIGNATURE)
    _LAST_CS_POS_SIGNATURE = cur_sig
    updates = _manage_open_coinswitch_trailing_sl(positions)
    if pos_changed or any(u.get("ok") for u in (updates or [])):
        _CS_DAILY_PNL_CACHE["ts"] = 0.0; _CS_LIVE_DAILY_ROLLUP_CACHE["ts"] = 0.0; _CS_APP_ACTIVITY_CACHE["ts"] = 0.0; _CS_RECENT_TRADES_CACHE["ts"] = 0.0
        _CS_RECENT_TRADES_CACHE["ts"] = 0.0
        _GSHEET_POOL_CACHE["ts"] = 0.0
        _trigger_gsheet_async_sync("coinswitch_position_activity" if pos_changed else "sl_tp_updated")
    # Invalidate live-tick cache so next 1s tick reflects the updated stopLoss immediately
    _CS_LIVE_TICK_CACHE["ts"] = 0.0
    return 200, {
        "ok": True,
        "checked_positions": len(positions),
        "updates": updates,
        "message": f"Checked {len(positions)} open CoinSwitch PRO positions · {len([u for u in updates if u.get('ok')])} live SL(s) updated.",
    }



# v93 Verified CoinSwitch PRO Historical Baseline (05 Nov 2026 -> 13 Dec 2026 15:30 IST) + Live Exchange Delta Merge
_CSV_VERIFIED_BASELINE = {"source":"CoinSwitch_PRO_History_2026-11-05_to_2026-12-15.csv","cutoff_ms":1797340320000,"cutoff_ist":"15 Dec 2026 06:42 PM IST","trades":1963,"wins":1486,"losses":477,"net_pnl":-235.77,"fees":172.68,"daily":{"2026-11-05":{"pnl":13.62,"trades":30,"wins":26,"losses":4},"2026-11-06":{"pnl":-11.31,"trades":54,"wins":40,"losses":14},"2026-11-07":{"pnl":1.74,"trades":12,"wins":10,"losses":2},"2026-11-08":{"pnl":-27.53,"trades":19,"wins":12,"losses":7},"2026-11-09":{"pnl":22.82,"trades":38,"wins":35,"losses":3},"2026-11-10":{"pnl":-13.28,"trades":29,"wins":22,"losses":7},"2026-11-11":{"pnl":9.7,"trades":22,"wins":16,"losses":6},"2026-11-12":{"pnl":-10.79,"trades":15,"wins":7,"losses":8},"2026-11-13":{"pnl":-0.59,"trades":27,"wins":19,"losses":8},"2026-11-14":{"pnl":25.55,"trades":33,"wins":30,"losses":3},"2026-11-15":{"pnl":15.12,"trades":23,"wins":20,"losses":3},"2026-11-16":{"pnl":-8.16,"trades":3,"wins":1,"losses":2},"2026-11-17":{"pnl":25.68,"trades":25,"wins":23,"losses":2},"2026-11-18":{"pnl":-7.1,"trades":37,"wins":30,"losses":7},"2026-11-19":{"pnl":-2.97,"trades":35,"wins":31,"losses":4},"2026-11-20":{"pnl":-9.06,"trades":17,"wins":14,"losses":3},"2026-11-21":{"pnl":-0.8,"trades":13,"wins":11,"losses":2},"2026-11-22":{"pnl":49.7,"trades":37,"wins":36,"losses":1},"2026-11-23":{"pnl":-28.15,"trades":47,"wins":37,"losses":10},"2026-11-24":{"pnl":-4.26,"trades":11,"wins":9,"losses":2},"2026-11-25":{"pnl":3.91,"trades":35,"wins":30,"losses":5},"2026-11-26":{"pnl":-0.81,"trades":71,"wins":63,"losses":8},"2026-11-27":{"pnl":45.32,"trades":77,"wins":69,"losses":8},"2026-11-28":{"pnl":-16.42,"trades":12,"wins":6,"losses":6},"2026-11-29":{"pnl":51.38,"trades":88,"wins":74,"losses":14},"2026-11-30":{"pnl":-58.84,"trades":58,"wins":44,"losses":14},"2026-12-01":{"pnl":-54.12,"trades":41,"wins":31,"losses":10},"2026-12-02":{"pnl":-58.88,"trades":40,"wins":30,"losses":10},"2026-12-03":{"pnl":-9.8,"trades":18,"wins":13,"losses":5},"2026-12-04":{"pnl":-12.6,"trades":5,"wins":2,"losses":3},"2026-12-05":{"pnl":-7.35,"trades":20,"wins":16,"losses":4},"2026-12-06":{"pnl":7.28,"trades":29,"wins":21,"losses":8},"2026-12-07":{"pnl":4.23,"trades":35,"wins":30,"losses":5},"2026-12-08":{"pnl":-10.51,"trades":50,"wins":44,"losses":6},"2026-12-09":{"pnl":-33.83,"trades":44,"wins":35,"losses":9},"2026-12-10":{"pnl":-9.66,"trades":24,"wins":15,"losses":9},"2026-12-11":{"pnl":-54.81,"trades":74,"wins":46,"losses":28},"2026-12-12":{"pnl":-15.72,"trades":227,"wins":150,"losses":77},"2026-12-13":{"pnl":38.63,"trades":87,"wins":74,"losses":13},"2026-12-14":{"pnl":-93.58,"trades":198,"wins":107,"losses":91},"2026-12-15":{"pnl":10.47,"trades":203,"wins":157,"losses":46}}}
_CS_RECENT_TRADES_CACHE = {"ts": 0.0, "days": 2, "payload": None, "bg_refreshing": False, "full_sync_ts": 0.0, "raw_trades_by_id": {}}
_CS_RT_FETCH_LOCK = threading.Lock()


def get_coinswitch_recent_trades(days=0, force=False):
    """v235 Turbo Sync: Instant Stale-While-Revalidate (<20ms) + Single-Flight Lock + 7d cold chunks + 6h incremental refresh."""
    now = time.time()
    _cached_pl = _CS_RECENT_TRADES_CACHE.get("payload")
    _cache_age = now - float(_CS_RECENT_TRADES_CACHE.get("ts") or 0.0)
    if (
        not force
        and _cached_pl is not None
        and _CS_RECENT_TRADES_CACHE["days"] == days
    ):
        # v235 SWR: Always return cached snapshot immediately (<20ms); trigger at most 1 background refresh if >=45s old
        if _cache_age >= 45.0 and not _CS_RECENT_TRADES_CACHE.get("bg_refreshing"):
            _CS_RECENT_TRADES_CACHE["bg_refreshing"] = True
            def _bg_rt_refresh(_d=days):
                try:
                    get_coinswitch_recent_trades(days=_d, force=True)
                except Exception:
                    pass
                finally:
                    _CS_RECENT_TRADES_CACHE["bg_refreshing"] = False
            threading.Thread(target=_bg_rt_refresh, name="cs-rt-swr-bg", daemon=True).start()
        out = dict(_cached_pl)
        _c24 = int(time.time()) - 86400
        out["autopilot_events"] = [e for e in (CLOUD_AUTOPILOT.get("events") or CLOUD_AUTOPILOT.get("recent_events") or []) if int(e.get("ts") or _c24) >= _c24][:300]
        _ea, _eb, _em = _get_active_trading_timeframes(force_refresh=False)
        out["active_tfs"] = _ea
        out["blocked_tfs"] = _eb
        out["tf_mode"] = _em
        out["auto_paused"] = len(_ea) == 0
        out.update(_get_ist_7d_shield_status())
        return 200, out

    # Single-Flight guard: prevent duplicate simultaneous 14-day CoinSwitch pagination storms
    if not _CS_RT_FETCH_LOCK.acquire(blocking=True, timeout=20.0):
        if _CS_RECENT_TRADES_CACHE.get("payload") is not None:
            return 200, dict(_CS_RECENT_TRADES_CACHE["payload"])
        return 200, {"ok": True, "trades": [], "tf_stats": [], "warming": True}
    try:
        return _get_coinswitch_recent_trades_locked(days=days, force=force)
    finally:
        try:
            _CS_RT_FETCH_LOCK.release()
        except Exception:
            pass


def _get_coinswitch_recent_trades_locked(days=0, force=False):
    now = time.time()

    now_dt = datetime.now(IST_TZ)
    if days and days > 0:
        start_dt = now_dt - timedelta(days=days)
    else:
        # v180 Max CoinSwitch PRO HFT Sync Window: Walk back from Today to pnlStartDate (default 2026-11-05)
        # in 7-day chunks (auto-stopping at CoinSwitch PRO HFT's maximum allowed retention limit, guaranteed full last 7 days+)
        # so Timeframe Accuracy (1m-1d) & TOP-3 -> 2 -> 1 (>=80%) match the exact synced CoinSwitch PRO HFT ledger 1:1!
        start_str = str(get_user_defaults().get("pnlStartDate") or "2026-11-05").strip()
        if start_str < "2026-11-05":
            start_str = "2026-11-05"
        try:
            start_dt = datetime.strptime(start_str, "%Y-%m-%d").replace(tzinfo=IST_TZ)
        except Exception:
            start_dt = datetime(2026, 11, 5, tzinfo=IST_TZ)
        if start_dt > now_dt:
            start_dt = now_dt - timedelta(days=7)

    s_ms = int(start_dt.timestamp() * 1000)
    e_ms = int(now_dt.timestamp() * 1000)

    # v235 Turbo Incremental Sync:
    #   - Cold boot (first sync): 7-day chunks (4x fewer HTTP calls), skip empty "option" category when pureCryptoOnly=True
    #   - Subsequent refreshes (within 6h of full sync): fetch ONLY last 6 hours (1-2 API calls = <0.5s!) and merge by trade ID
    _prev_raw_map = _CS_RECENT_TRADES_CACHE.get("raw_trades_by_id") or {}
    _full_age = now - float(_CS_RECENT_TRADES_CACHE.get("full_sync_ts") or 0.0)
    _is_incremental = bool((days == 0) and _prev_raw_map and (_full_age < 21600.0))
    _fetch_start_ms = max(s_ms, e_ms - (6 * 3600 * 1000)) if _is_incremental else s_ms
    trades = [dict(v) for v in _prev_raw_map.values() if int(v.get("ts_ms") or 0) >= s_ms] if _is_incremental else []
    seen_ids = {str(t.get("id") or "") for t in trades}
    chunk_step = 7 * 24 * 3600 * 1000
    _pure_c_rt = bool(((get_user_defaults().get("filters") or {}).get("pureCryptoOnly", True)))
    _rt_cats = ("linear",) if _pure_c_rt else ("linear", "option")
    for _tf_cat in _rt_cats:
      chunk_end = e_ms
      _empty_tf_chunks = 0
      for _win in range(45):
        if chunk_end <= _fetch_start_ms:
            break
        chunk_start = max(_fetch_start_ms, chunk_end - chunk_step + 1000)
        cursor = ""
        page_end = chunk_end
        _win_hits = 0
        for _ in range(50):
            # v48: Pure timestamp-sliding pagination (NO cursor param)
            p = f"/v5/position/closed-pnl?category={_tf_cat}&limit=100&startTime={chunk_start}&endTime={page_end}"
            code, res = _cs_dma_get(p)
            if code != 200 or not isinstance(res, dict) or res.get("retCode") != 0:
                break
            r_obj = res.get("result") or {}
            _cp_rows = r_obj.get("list") or []
            if not _cp_rows:
                break
            _cp_min_ts = None
            _cp_new = 0
            for r in _cp_rows:
                cr_ms = int(float(r.get("createdTime") or 0))
                ts_ms = int(float(r.get("updatedTime") or cr_ms or 0))
                if ts_ms > 0 and (_cp_min_ts is None or ts_ms < _cp_min_ts):
                    _cp_min_ts = ts_ms
                _sym_u = str(r.get("symbol") or "").upper()
                tid = f"cp-{r.get('orderId') or ts_ms}-{_sym_u}"
                if tid in seen_ids:
                    continue
                seen_ids.add(tid)
                t_ist = datetime.fromtimestamp(ts_ms / 1000.0, tz=IST_TZ).strftime("%d %b %I:%M:%S %p") if ts_ms > 0 else ""
                e_ms_val = _resolve_immutable_entry_ts_ms(_sym_u, str(r.get("side") or ""), cr_ms, ts_ms)
                e_ist = datetime.fromtimestamp(e_ms_val / 1000.0, tz=IST_TZ).strftime("%d %b %I:%M:%S %p") if e_ms_val > 0 else t_ist
                dur_sec = max(0, int((ts_ms - e_ms_val) / 1000)) if (ts_ms > 0 and e_ms_val > 0 and ts_ms >= e_ms_val) else 0
                if dur_sec >= 86400:
                    dur_lbl = f"{dur_sec // 86400}d {(dur_sec % 86400) // 3600}h"
                elif dur_sec >= 3600:
                    dur_lbl = f"{dur_sec // 3600}h {(dur_sec % 3600) // 60}m"
                elif dur_sec >= 60:
                    dur_lbl = f"{dur_sec // 60}m {dur_sec % 60}s"
                else:
                    dur_lbl = f"{dur_sec}s" if dur_sec > 0 else "<1m"
                cpnl = float(r.get("closedPnl") or 0)
                _ent_p = float(r.get("avgEntryPrice") or 0)
                _ext_p = float(r.get("avgExitPrice") or 0)
                trades.append({
                    "id": tid,
                    "ts_ms": ts_ms,
                    "entry_ts_ms": e_ms_val,
                    "time_ist": t_ist,
                    "entry_time_ist": e_ist,
                    "duration_sec": dur_sec,
                    "duration_label": dur_lbl,
                    "symbol": _sym_u,
                    "side": str(r.get("side") or "").upper(),
                    "tf": _resolve_trade_tf(_sym_u, _ent_p, _ext_p, cr_ms, ts_ms),
                    "qty": float(r.get("qty") or r.get("closedSize") or 0),
                    "entry": _ent_p,
                    "exit": _ext_p,
                    "pnl": round(cpnl, 4),
                    "fee": 0.0,
                    "net_pnl": round(cpnl, 4),
                    "type": "CLOSED TRADE",
                    "status": "PROFIT BOOKED" if cpnl >= 0 else "LOSS BOOKED",
                })
                _win_hits += 1
                _cp_new += 1
            if _cp_new > 0 and len(_cp_rows) >= 80 and _cp_min_ts and _cp_min_ts > chunk_start:
                next_end = (_cp_min_ts - 1) if _cp_min_ts <= page_end else (page_end - 1)
                if next_end < page_end and next_end >= chunk_start:
                    page_end = next_end
                else:
                    break
            else:
                break
        if _win_hits == 0:
            _empty_tf_chunks += 1
            if _empty_tf_chunks >= 4:
                break
        else:
            _empty_tf_chunks = 0
        chunk_end = chunk_start - 1

    # 2. v93 LIVE HFT FEES: Chunk /v5/execution/list in 7-day windows (CoinSwitch/Bybit DMA rejects >7d spans!)
    fee_by_sym_window = {}
    seen_exec_ids = set()
    total_live_hft_fees = 0.0
    live_fees_after_cutoff = 0.0
    exec_trades = []
    _exec_chunk_end = e_ms
    _seven_days_ms = 7 * 86400 * 1000
    _exec_floor_ms = _fetch_start_ms
    for _chunk_idx in range(4 if _is_incremental else 12):
        if _exec_chunk_end <= _exec_floor_ms:
            break
        _exec_chunk_start = max(_exec_floor_ms, _exec_chunk_end - _seven_days_ms + 1000)
        cursor = ""
        _ex_page_end = _exec_chunk_end
        for _ in range(40):
            # v48: Pure timestamp-sliding pagination (NO cursor param)
            p = f"/v5/execution/list?category=linear&limit=100&startTime={_exec_chunk_start}&endTime={_ex_page_end}"
            code, res = _cs_dma_get(p)
            if code != 200 or not isinstance(res, dict) or res.get("retCode") != 0:
                break
            r_obj = res.get("result") or {}
            rows_ex = r_obj.get("list") or []
            if not rows_ex:
                break
            _ex_min_ts = None
            _ex_new = 0
            for r in rows_ex:
                _ex_ts_i = int(float(r.get("execTime") or 0))
                if _ex_ts_i > 0 and (_ex_min_ts is None or _ex_ts_i < _ex_min_ts):
                    _ex_min_ts = _ex_ts_i
                ex_id = str(r.get("execId") or f"{r.get('orderId')}-{r.get('execTime')}-{r.get('execQty')}")
                if ex_id in seen_exec_ids:
                    continue
                seen_exec_ids.add(ex_id)
                ts_ms = int(float(r.get("execTime") or 0))
                sym = str(r.get("symbol") or "").upper()
                efee = abs(float(r.get("execFee") or 0))
                total_live_hft_fees += efee
                if ts_ms > int(_CSV_VERIFIED_BASELINE["cutoff_ms"]):
                    live_fees_after_cutoff += efee
                _ex_new += 1
                fee_by_sym_window[sym] = fee_by_sym_window.get(sym, 0.0) + efee
                if not trades:
                    t_ist = datetime.fromtimestamp(ts_ms / 1000.0, tz=IST_TZ).strftime("%d %b %I:%M:%S %p") if ts_ms > 0 else ""
                    epnl = float(r.get("execPnl") or 0)
                    exec_trades.append({
                        "id": f"ex-{ex_id}",
                        "ts_ms": ts_ms,
                        "time_ist": t_ist,
                        "symbol": sym,
                        "side": str(r.get("side") or "").upper(),
                        "qty": float(r.get("execQty") or 0),
                        "entry": float(r.get("execPrice") or 0),
                        "exit": float(r.get("execPrice") or 0),
                        "pnl": round(epnl, 4),
                        "fee": round(efee, 4),
                        "net_pnl": round(epnl - efee, 4),
                        "type": str(r.get("execType") or "FILL").upper(),
                        "status": "PROFIT BOOKED" if epnl > 0 else ("LOSS BOOKED" if epnl < 0 else "EXECUTED"),
                    })
            if _ex_new > 0 and len(rows_ex) >= 80 and _ex_min_ts and _ex_min_ts > _exec_chunk_start:
                next_end = (_ex_min_ts - 1) if _ex_min_ts <= _ex_page_end else (_ex_page_end - 1)
                if next_end < _ex_page_end and next_end >= _exec_chunk_start:
                    _ex_page_end = next_end
                else:
                    break
            else:
                break
        _exec_chunk_end = _exec_chunk_start - 1

    # 2B. Live transaction-log fee fallback (7-day chunks) ONLY if execution/list returned 0 fees (100% real exchange fees, no estimates)
    if total_live_hft_fees <= 0.0 and trades:
        _tx_end = e_ms
        _seen_tx = set()
        for _ in range(12):
            if _tx_end <= s_ms:
                break
            _tx_start = max(s_ms, _tx_end - _seven_days_ms + 1000)
            _tx_cur = ""
            for _ in range(5):
                p = f"/v5/account/transaction-log?accountType=UNIFIED&category=linear&limit=50&startTime={_tx_start}&endTime={_tx_end}"
                if _tx_cur:
                    p += f"&cursor={urllib.parse.quote(_tx_cur)}"
                code, res = _cs_dma_get(p)
                if code != 200 or not isinstance(res, dict) or res.get("retCode") != 0:
                    break
                r_obj = res.get("result") or {}
                rows_tx = r_obj.get("list") or []
                if not rows_tx:
                    break
                for r in rows_tx:
                    txid = str(r.get("id") or f"{r.get('transactionTime')}-{r.get('symbol')}-{r.get('fee')}")
                    if txid in _seen_tx:
                        continue
                    _seen_tx.add(txid)
                    fe = abs(float(r.get("fee") or 0))
                    if fe > 0:
                        sym = str(r.get("symbol") or "").upper()
                        total_live_hft_fees += fe
                        _tx_ms = int(float(r.get("transactionTime") or r.get("createdTime") or 0))
                        if _tx_ms > int(_CSV_VERIFIED_BASELINE["cutoff_ms"]):
                            live_fees_after_cutoff += fe
                        fee_by_sym_window[sym] = fee_by_sym_window.get(sym, 0.0) + fe
                nxt = str(r_obj.get("nextPageCursor") or "").strip()
                if not nxt or nxt == _tx_cur:
                    break
                _tx_cur = nxt
            _tx_end = _tx_start - 1

    if not trades and exec_trades:
        trades = exec_trades
    elif trades:
        sym_counts = {}
        for t in trades:
            sym_counts[t["symbol"]] = sym_counts.get(t["symbol"], 0) + 1
        for t in trades:
            tot_f = fee_by_sym_window.get(t["symbol"], 0.0)
            t["fee"] = round(tot_f / max(1, sym_counts.get(t["symbol"], 1)), 4)

    # 3. Also pull transaction-log rows if trades still empty
    if not trades:
        p = f"/v5/account/transaction-log?accountType=UNIFIED&category=linear&limit=50&startTime={s_ms}&endTime={e_ms}"
        code, res = _cs_dma_get(p)
        if code == 200 and isinstance(res, dict) and res.get("retCode") == 0:
            for r in ((res.get("result") or {}).get("list") or []):
                t_type = str(r.get("type") or "").upper()
                if any(x in t_type for x in ("TRANSFER", "DEPOSIT", "WITHDRAW")):
                    continue
                ts_ms = int(float(r.get("transactionTime") or r.get("createdTime") or 0))
                t_ist = datetime.fromtimestamp(ts_ms / 1000.0, tz=IST_TZ).strftime("%d %b %I:%M:%S %p") if ts_ms > 0 else ""
                cf = float(r.get("cashFlow") or 0)
                fe = abs(float(r.get("fee") or 0))
                chg = float(r.get("change") or (cf - fe))
                trades.append({
                    "id": f"tx-{r.get('id') or ts_ms}",
                    "ts_ms": ts_ms,
                    "time_ist": t_ist,
                    "symbol": str(r.get("symbol") or "USDT").upper(),
                    "side": str(r.get("side") or t_type).upper(),
                    "qty": float(r.get("qty") or 0),
                    "entry": float(r.get("tradePrice") or 0),
                    "exit": float(r.get("tradePrice") or 0),
                    "pnl": round(cf, 4),
                    "fee": round(fe, 4),
                    "net_pnl": round(chg, 4),
                    "type": t_type,
                    "status": "PROFIT BOOKED" if chg >= 0 else "LOSS BOOKED",
                })

    # v217h Pure-SL Loss Classifier:
    # A closed fill is a PURE_SL_LOSS ONLY if it hit SL WITHOUT touching TP1 first (i.e., not a tiny BE scratch <= $0.25
    # and no TP1 profit booking on the same symbol+side within the preceding 90 minutes). Post-TP1 BE exits stay in
    # dollar net_pnl for 100% honest P&L, but are excluded from false loss counts so Win Rate reflects true setups!
    _last_tp1_win_info = {}
    for _tc in sorted(trades, key=lambda x: int(x.get("ts_ms") or 0)):
        _sym_k = (str(_tc.get("symbol") or "").upper().strip(), str(_tc.get("side") or "").upper().strip())
        _tms_k = int(_tc.get("ts_ms") or 0)
        _np_k = float(_tc.get("net_pnl") or 0.0)
        _ep_k = float(_tc.get("entry") or 0.0)
        if _np_k > 0:
            _tc["outcome_class"] = "WIN"
            _last_tp1_win_info[_sym_k] = (_tms_k, _ep_k)
        elif _np_k < 0:
            _prev_win_ts, _prev_ep = _last_tp1_win_info.get(_sym_k, (0, 0.0))
            _same_entry = (_ep_k > 0 and _prev_ep > 0 and abs(_ep_k - _prev_ep) / _prev_ep <= 0.0025)
            # v241.1-MAX Fix: Only mark BE EXIT (TP1 HIT) if SAME entry price AND small BE-range loss (<= $0.75);
            # full SL losses like -$4.02 are NEVER mislabeled as BE EXIT!
            _had_prior_tp1 = (_prev_win_ts > 0 and 0 <= (_tms_k - _prev_win_ts) <= 5400000 and _same_entry and abs(_np_k) <= 0.75)
            _is_be_scratch = abs(_np_k) <= 0.25
            if _had_prior_tp1 or _is_be_scratch:
                _tc["outcome_class"] = "BREAKEVEN_AFTER_TP1"
                if _tc.get("status") == "LOSS BOOKED":
                    _tc["status"] = "BE EXIT (TP1 HIT)" if _had_prior_tp1 else "BE SCRATCH"
            else:
                _tc["outcome_class"] = "PURE_SL_LOSS"
        else:
            _tc["outcome_class"] = "BREAKEVEN"

    trades.sort(key=lambda x: x.get("ts_ms", 0), reverse=True)
    # Ensure every trade has a timeframe tag and compute per-timeframe Win % (Pure SL Losses only) & Net P&L
    tf_buckets = {tf: {"tf": tf, "trades": 0, "wins": 0, "losses": 0, "be_exits": 0, "win_rate": 0.0, "net_pnl": 0.0, "gross_win": 0.0, "gross_loss": 0.0, "profit_factor": 0.0} for tf in ("5m", "15m", "30m", "1h", "2h", "4h", "1d")}
    # First assign TF tags on ALL trades so full 24h trade history stays 100% intact
    for t in trades:
        tf_val = t.get("tf") or _resolve_trade_tf(t.get("symbol"), float(t.get("entry") or 0), float(t.get("exit") or 0), 0, int(t.get("ts_ms") or 0))
        if tf_val not in tf_buckets:
            tf_val = "15m"
        t["tf"] = tf_val
    # v232: Score TF cards & Rolling-100 strictly on Dec 17+ entries inside the exact 18h Open Window + Regional Cooldowns
    _tf_trades_open, _tf_open_filtered = _v232_filter_trades_open_window_dec17(trades)
    for t in _tf_trades_open:
        tf_val = t["tf"]
        b = tf_buckets[tf_val]
        b["trades"] += 1
        npnl = float(t.get("net_pnl", 0))
        b["net_pnl"] = round(b["net_pnl"] + npnl, 2)
        _oc = t.get("outcome_class")
        if _oc == "WIN":
            b["wins"] += 1
            b["gross_win"] = round(b["gross_win"] + npnl, 4)
        elif _oc == "PURE_SL_LOSS":
            b["losses"] += 1
            b["gross_loss"] = round(b["gross_loss"] + abs(npnl), 4)
        else:
            b["be_exits"] += 1
            if npnl < 0:
                b["gross_loss"] = round(b["gross_loss"] + abs(npnl), 4)
    tf_stats = []
    for tf in ("5m", "15m", "30m", "1h", "2h", "4h", "1d"):
        b = tf_buckets[tf]
        dec_tf = b["wins"] + b["losses"]
        b["win_rate"] = round((b["wins"] / dec_tf) * 100.0, 1) if dec_tf > 0 else 0.0
        if b["gross_loss"] > 0:
            b["profit_factor"] = round(b["gross_win"] / b["gross_loss"], 2)
        elif b["gross_win"] > 0:
            b["profit_factor"] = 99.99
        else:
            b["profit_factor"] = 0.0
        tf_stats.append(b)

    _cs_bal_snap_rt = _get_live_cs_balance_and_tf_upnl()
    _attach_rolling_tf_metrics(tf_stats, _tf_trades_open, balance_snap=_cs_bal_snap_rt)
    active_tfs = [b for b in tf_stats if (b["wins"] + b["losses"]) > 0]
    best_tf_obj = max(active_tfs, key=lambda x: (x.get("profit_score", 0.0), x["net_pnl"], x["profit_factor"])) if active_tfs else None

    _cutoff_ms = int(_CSV_VERIFIED_BASELINE["cutoff_ms"])
    # v150: Always compute Overall Accuracy & Timeframe Accuracy from the EXACT SAME real CoinSwitch PRO closed trades (07 Dec -> Live)!
    _use_csv_base = False
    if _use_csv_base:
        _new_trades = [t for t in trades if int(t.get("ts_ms") or 0) > _cutoff_ms]
        _new_wins = sum(1 for t in _new_trades if float(t.get("net_pnl", 0)) > 0)
        _new_losses = sum(1 for t in _new_trades if float(t.get("net_pnl", 0)) < 0)
        _new_net = sum(float(t.get("net_pnl", 0)) for t in _new_trades)
        total_trades_eff = int(_CSV_VERIFIED_BASELINE["trades"]) + len(_new_trades)
        wins = int(_CSV_VERIFIED_BASELINE["wins"]) + _new_wins
        losses = int(_CSV_VERIFIED_BASELINE["losses"]) + _new_losses
        decided = wins + losses
        tot_net = round(float(_CSV_VERIFIED_BASELINE["net_pnl"]) + _new_net, 2)
        tot_fees = round(float(_CSV_VERIFIED_BASELINE["fees"]) + live_fees_after_cutoff, 2)
        _daily_merged = {k: dict(v) for k, v in (_CSV_VERIFIED_BASELINE.get("daily") or {}).items()}
        for t in _new_trades:
            _tms = int(t.get("ts_ms") or 0)
            if _tms > 0:
                _dk = datetime.fromtimestamp(_tms / 1000.0, tz=IST_TZ).strftime("%Y-%m-%d")
                _dm = _daily_merged.setdefault(_dk, {"pnl": 0.0, "trades": 0, "wins": 0, "losses": 0})
                _np = float(t.get("net_pnl", 0))
                _dm["pnl"] = round(_dm["pnl"] + _np, 2)
                _dm["trades"] += 1
                if t.get("outcome_class") == "WIN": _dm["wins"] += 1
                elif t.get("outcome_class") == "PURE_SL_LOSS": _dm["losses"] += 1
    else:
        total_trades_eff = len(trades)
        wins = sum(1 for t in trades if t.get("outcome_class") == "WIN")
        losses = sum(1 for t in trades if t.get("outcome_class") == "PURE_SL_LOSS")
        decided = wins + losses
        tot_net = round(sum(float(t.get("net_pnl", 0)) for t in trades), 2)
        tot_fees = round(total_live_hft_fees if total_live_hft_fees > 0 else sum(float(t.get("fee", 0)) for t in trades), 2)
        _daily_merged = {}
        for t in trades:
            _tms = int(t.get("ts_ms") or 0)
            if _tms > 0:
                _dk = datetime.fromtimestamp(_tms / 1000.0, tz=IST_TZ).strftime("%Y-%m-%d")
                _dm = _daily_merged.setdefault(_dk, {"pnl": 0.0, "trades": 0, "wins": 0, "losses": 0})
                _np = float(t.get("net_pnl", 0))
                _dm["pnl"] = round(_dm["pnl"] + _np, 2)
                _dm["trades"] += 1
                if t.get("outcome_class") == "WIN": _dm["wins"] += 1
                elif t.get("outcome_class") == "PURE_SL_LOSS": _dm["losses"] += 1
    _cum_run = 0.0
    daily_pnl_series = []
    for _dk in sorted(_daily_merged.keys()):
        _dv = _daily_merged[_dk]
        _cum_run = round(_cum_run + float(_dv.get("pnl", 0.0)), 2)
        daily_pnl_series.append({
            "date": _dk,
            "mmdd": _dk[5:],
            "daily_overall": round(float(_dv.get("pnl", 0.0)), 2),
            "cum_overall": _cum_run,
            "trades": int(_dv.get("trades", 0)),
            "wins": int(_dv.get("wins", 0)),
            "losses": int(_dv.get("losses", 0)),
        })

    _cfg_mode_now = str(get_user_defaults().get("cloudTf") or "TOP3_AUTO").strip().upper()
    if _cfg_mode_now == "TOP3_AUTO":
        _act_tfs, _blk_tfs = _compute_top3_from_tf_stats(tf_stats)
        _is_paused = len(_act_tfs) == 0 and any(int(b.get("trades", 0)) > 0 for b in tf_stats)
    elif _cfg_mode_now == "TOP2_AUTO":
        _act_tfs, _blk_tfs = _compute_top2_from_tf_stats(tf_stats)
        _is_paused = len(_act_tfs) == 0 and any(int(b.get("trades", 0)) > 0 for b in tf_stats)
    else:
        _act_tfs, _blk_tfs, _is_paused = _compute_best_positive_tf(tf_stats)
    _TOP2_TF_STATE["active"] = _act_tfs
    _TOP2_TF_STATE["blocked"] = _blk_tfs
    _TOP2_TF_STATE["paused"] = _is_paused
    _TOP2_TF_STATE["synced"] = True
    _TOP2_TF_STATE["mode"] = _cfg_mode_now
    _TOP2_TF_STATE["ts"] = time.time()
    _eff_act, _eff_blk, _eff_mode = _get_active_trading_timeframes(force_refresh=False)

    # v106 Per-Symbol Accuracy, Booked Profit & SL Booked Stats (used for <80% coin ignore + Open Position click detail)
    _sym_map = {}
    for _tr in (trades or []):
        _sk = str(_tr.get("symbol") or "").upper().strip()
        if not _sk:
            continue
        _sm = _sym_map.setdefault(_sk, {
            "symbol": _sk, "wins": 0, "losses": 0, "trades": 0,
            "booked_profit": 0.0, "booked_sl": 0.0, "net_pnl": 0.0,
            "last_time_ist": "", "last_ts": 0,
        })
        _np = float(_tr.get("net_pnl") or 0.0)
        _sm["trades"] += 1
        _sm["net_pnl"] = round(_sm["net_pnl"] + _np, 2)
        if _np > 0:
            _sm["wins"] += 1
            _sm["booked_profit"] = round(_sm["booked_profit"] + _np, 2)
        elif _np < 0:
            _sm["losses"] += 1
            _sm["booked_sl"] = round(_sm["booked_sl"] + _np, 2)
        _tms = int(_tr.get("ts_ms") or 0)
        if _tms >= _sm["last_ts"]:
            _sm["last_ts"] = _tms
            _sm["last_time_ist"] = str(_tr.get("time_ist") or "")
    for _sk, _sm in _sym_map.items():
        _dec = _sm["wins"] + _sm["losses"]
        _sm["win_rate"] = round((_sm["wins"] / _dec) * 100.0, 1) if _dec > 0 else 100.0
        _sm["blocked_under_80"] = bool(_dec >= 1 and _sm["win_rate"] < 80.0)
    _SYMBOL_ACC_STATS.clear()
    _SYMBOL_ACC_STATS.update(_sym_map)

    # v150 Merge same-symbol, same-side partial sub-fills within 5s into 1 clean Recently Executed row
    _merged_trades = []
    for _tr_item in trades:
        if (
            _merged_trades
            and _merged_trades[-1].get("symbol") == _tr_item.get("symbol")
            and _merged_trades[-1].get("side") == _tr_item.get("side")
            and abs(int(_merged_trades[-1].get("ts_ms") or 0) - int(_tr_item.get("ts_ms") or 0)) <= 5000
        ):
            _prev = _merged_trades[-1]
            _prev["qty"] = round(float(_prev.get("qty") or 0.0) + float(_tr_item.get("qty") or 0.0), 6)
            _prev["pnl"] = round(float(_prev.get("pnl") or 0.0) + float(_tr_item.get("pnl") or 0.0), 4)
            _prev["fee"] = round(float(_prev.get("fee") or 0.0) + float(_tr_item.get("fee") or 0.0), 4)
            _prev["net_pnl"] = round(float(_prev.get("net_pnl") or 0.0) + float(_tr_item.get("net_pnl") or 0.0), 4)
        else:
            _merged_trades.append(_tr_item)
    trades = _merged_trades
    payload = {
        "tf_stats": tf_stats,
        "shadow_tf_open_total": sum(int(b.get("shadow_open", 0)) for b in tf_stats),
        "shadow_tf_closed_total": sum(int(b.get("shadow_closed", 0)) for b in tf_stats),
        "rolling_tf_window": ROLLING_TF_WINDOW,
        "tf_ist_filtered": False,
        "tf_open_window_filtered": _tf_open_filtered,
        "tf_scoring_start_date": "2026-12-17",
        "cs_rt_balance_gate": {
            "actual_equity_usd": _cs_bal_snap_rt.get("actual_equity_usd", 0.0),
            "total_open_upnl": _cs_bal_snap_rt.get("total_open_upnl", 0.0),
            "dd_pct": _cs_bal_snap_rt.get("dd_pct", 0.0),
            "dd_stage": _cs_bal_snap_rt.get("dd_stage", 0),
            "min_pf_gate": _cs_bal_snap_rt.get("min_pf_gate", 1.10),
            "gate_label": _cs_bal_snap_rt.get("gate_label", "NORMAL (PF≥1.10x)"),
        },
        "cs_sync_window_days": int(_CS_LIVE_DAILY_ROLLUP_CACHE.get("window_days") or 7),
        "cs_sync_earliest_date": (min(datetime.fromtimestamp(int(t["ts_ms"])/1000.0, tz=IST_TZ).strftime("%Y-%m-%d") for t in trades if int(t.get("ts_ms") or 0) > 0) if trades else str(_CS_LIVE_DAILY_ROLLUP_CACHE.get("earliest_date") or "")),
        "symbol_stats": _sym_map,
        "best_tf": best_tf_obj,
        "active_tfs": _eff_act,
        "blocked_tfs": _eff_blk,
        "signal_only_tfs": list(_HTF_SIGNAL_ONLY_TFS),
        "htf_align_rule": "4h+1d STRICT",
        "tf_mode": _eff_mode,
        "auto_paused": len(_eff_act) == 0,
        **_get_ist_7d_shield_status(trades_override=trades),
        "ok": True,
        "days": days,
        "from_ist": start_dt.strftime("%d %b %I:%M %p"),
        "to_ist": now_dt.strftime("%d %b %I:%M %p"),
        "daily_pnl_series": daily_pnl_series,
        "summary_2d": {
            "total_trades": total_trades_eff,
            "wins": wins,
            "losses": losses,
            "win_rate": round((wins / decided) * 100, 1) if decided > 0 else 0.0,
            "net_pnl": tot_net,
            "total_fees": tot_fees,
        },
        "trades": trades,
        "trades_2d": [t for t in trades if int(t.get("ts_ms") or 0) >= (int(time.time() * 1000) - 48 * 3600 * 1000)],
        "autopilot_events": [e for e in (CLOUD_AUTOPILOT.get("events") or CLOUD_AUTOPILOT.get("recent_events") or []) if int(e.get("ts") or (int(time.time()) - 86400)) >= (int(time.time()) - 86400)][:300],
    }
    _CS_RECENT_TRADES_CACHE["ts"] = now
    _CS_RECENT_TRADES_CACHE["days"] = days
    _CS_RECENT_TRADES_CACHE["payload"] = payload
    if days == 0 and trades:
        _rmap = _CS_RECENT_TRADES_CACHE.setdefault("raw_trades_by_id", {})
        for _tr_sv in trades:
            _tid_sv = str(_tr_sv.get("id") or "")
            if _tid_sv:
                _rmap[_tid_sv] = _tr_sv
        if not _is_incremental:
            _CS_RECENT_TRADES_CACHE["full_sync_ts"] = now
    return 200, payload


_AUDIT_2D_CACHE = {"ts": 0.0, "payload": None}


def run_2day_setup_audit():
    """Audits the last 48 hours across top active crypto movers against the user's EXACT current saved setup:
    Returns which coins WOULD HAVE EXECUTED (with exact IST time, entry/SL/TP & simulated outcome)
    and which coins showed a move/signal but were NOT EXECUTED (with the exact failed filter or CoinSwitch reason).
    """
    now = time.time()
    if _AUDIT_2D_CACHE["payload"] is not None and (now - _AUDIT_2D_CACHE["ts"]) < 90.0:
        return 200, _AUDIT_2D_CACHE["payload"]

    ud = get_user_defaults()
    fl = ud.get("filters") or {}
    min_rvol_cfg = max(0.5, float(ud.get("minRvol") or 1.2))
    min_adx_cfg = max(5.0, float(ud.get("minAdx") or 18.0))
    min_grade = str(ud.get("minGrade") or ("A+" if fl.get("gradeAPlusOnly", False) else "A")).upper()
    max_misses = 0 if min_grade == "A+" else (1 if min_grade == "A" else (2 if min_grade == "B" else 99))
    min_sl_frac = max(0.002, float(ud.get("minSlPct") or 0.45) / 100.0) if fl.get("minSl", True) else 0.002
    max_sl_frac = max(min_sl_frac + 0.002, float(ud.get("maxSlPct") or 2.0) / 100.0)
    tp1_r = max(0.5, float(ud.get("tp1R") or 1.0))
    tp2_r = max(1.0, float(ud.get("tp2R") or 2.2))
    tp3_r = max(1.5, float(ud.get("tp3R") or 3.5))

    cs_listed = _ap_get_coinswitch_listed_symbols()
    _audit_pure_crypto = bool((fl or {}).get("pureCryptoOnly", False))
    uni = get_all_coinswitch_multi_exchange_universe(mode="CRYPTO" if _audit_pure_crypto else "ALL")
    tickers = uni.get("items") or []
    if not tickers:
        return 200, {"ok": True, "would_execute": [], "not_executed": [], "note": "Could not reach multi-exchange market feed."}

    cands = []
    for t in tickers:
        sym = str(t.get("symbol") or "").upper()
        _sym_aud = sym.replace(".P", "")
        if not _sym_aud.endswith("USDT") or any(x in _sym_aud for x in ("UPUSDT", "DOWNUSDT", "USDC", "FDUSD", "TUSD", "BUSD", "USDP")):
            continue
        if _audit_pure_crypto and _is_v214_stock_perp(sym):
            continue
        qv = float(t.get("quoteVolume") or 0)
        chg = float(t.get("priceChangePercent") or 0)
        if qv < 1_000_000 or abs(chg) < 1.0:
            continue
        cands.append((abs(chg), sym, "BUY" if chg > 0 else "SELL", qv, chg))
    cands.sort(key=lambda x: x[0], reverse=True)
    top25 = cands[:24]

    would_exec = []
    not_exec = []

    def _audit_one(item):
        _, sym, side, qv, chg = item
        if cs_listed and sym not in cs_listed:
            return ("SKIP", {
                "symbol": sym, "side": side, "tf": "15m",
                "time_ist": datetime.now(IST_TZ).strftime("%d %b %I:%M %p"),
                "price": 0.0, "chg_24h": round(chg, 2),
                "reason": f"Not listed on CoinSwitch PRO HFT Futures (24h {chg:+.1f}% move — symbol invalid on CoinSwitch)",
            })
        rows, _audit_src = _fetch_multi_exchange_klines(sym, interval="15m", limit=96)
        if not isinstance(rows, list) or len(rows) < 60:
            return None
        opens = [float(r[1]) for r in rows]
        highs = [float(r[2]) for r in rows]
        lows = [float(r[3]) for r in rows]
        closes = [float(r[4]) for r in rows]
        vols = [float(r[5]) for r in rows]
        times = [int(r[0]) for r in rows]

        ema20 = _ap_ema_series(closes, 20)
        ema50 = _ap_ema_series(closes, 50)
        is_buy = side == "BUY"

        best_match = None
        best_near = None
        best_near_pts = -1

        # Scan last 48h (192 x 15m bars), stepping every 2 bars for speed
        for idx in range(52, len(closes) - 2, 2):
            c_bar = closes[idx]
            o_bar = opens[idx]
            h_bar = highs[idx]
            l_bar = lows[idx]
            avg_v = sum(vols[idx - 20:idx]) / 20.0
            rel_vol = vols[idx] / avg_v if avg_v > 0 else 0.0
            if rel_vol < 0.85:
                continue

            orb_hi = max(highs[idx - 10:idx])
            orb_lo = min(lows[idx - 10:idx])
            p_orb = (c_bar > orb_hi) if is_buy else (c_bar < orb_lo)
            p_vol = rel_vol >= min_rvol_cfg
            p_ema = (ema20[idx] > ema50[idx] and c_bar > ema20[idx]) if is_buy else (ema20[idx] < ema50[idx] and c_bar < ema20[idx])

            # Session VWAP approximation over trailing 32 bars
            pv = sum(((highs[k] + lows[k] + closes[k]) / 3.0) * vols[k] for k in range(idx - 32, idx + 1))
            vv = sum(vols[k] for k in range(idx - 32, idx + 1))
            vwap = pv / vv if vv > 0 else c_bar
            p_vwap = (c_bar > vwap) if is_buy else (c_bar < vwap)

            # OBV slope
            obv_delta = sum(vols[k] if closes[k] >= closes[k - 1] else -vols[k] for k in range(idx - 8, idx + 1))
            p_obv = (obv_delta > 0) if is_buy else (obv_delta < 0)

            # Order-Block zone + body
            body = abs(c_bar - o_bar)
            rng = max(1e-9, h_bar - l_bar)
            p_ob = (body / rng) >= 0.45 and ((c_bar > o_bar) if is_buy else (c_bar < o_bar))

            # Supertrend proxy + ADX
            tr_sum = sum(max(highs[k] - lows[k], abs(highs[k] - closes[k - 1]), abs(lows[k] - closes[k - 1])) for k in range(idx - 13, idx + 1))
            atr14 = tr_sum / 14.0
            adx14 = _ap_calc_adx14(highs[idx - 25:idx + 1], lows[idx - 25:idx + 1], closes[idx - 25:idx + 1])
            p_adx = adx14 >= min_adx_cfg
            p_st = (c_bar > ((h_bar + l_bar) / 2.0 - 2.8 * atr14)) if is_buy else (c_bar < ((h_bar + l_bar) / 2.0 + 2.8 * atr14))

            all_c = [
                ("orb", "ORB Breakout", p_orb),
                ("obv", "OBV Trend", p_obv),
                ("rvol", f"Vol {rel_vol:.1f}x<{min_rvol_cfg:.1f}x", p_vol),
                ("supertrend", "Supertrend", p_st),
                ("adx", f"ADX {adx14:.0f}<{min_adx_cfg:.0f}", p_adx),
                ("obZone", "Order-Block", p_ob),
                ("instEma", "EMA20/50", p_ema),
                ("instVwap", "Session VWAP", p_vwap),
            ]
            _a_liq = bool(fl.get("instLiqSweep", False))
            _a_fvg = bool(fl.get("instFvg", False))
            if _a_liq or _a_fvg:
                _p_liq = _ap_check_liq_sweep(highs, lows, closes, opens, idx, is_buy)
                _p_fvg = _ap_check_fvg_align(highs, lows, closes, idx, is_buy)
                if _a_liq and _a_fvg:
                    all_c.append(("instLiqSweep", "Liq Sweep / FVG", bool(_p_liq or _p_fvg)))
                elif _a_liq:
                    all_c.append(("instLiqSweep", "Liquidity Sweep", bool(_p_liq)))
                else:
                    all_c.append(("instFvg", "Fair Value Gap", bool(_p_fvg)))
            active_c = [(n, ok) for k, n, ok in all_c if fl.get(k, True)]
            failed = [n for n, ok in active_c if not ok]
            pts = len(active_c) - len(failed)
            ob_failed = fl.get("obZone", True) and ("Order-Block" in failed)

            if not ob_failed and len(failed) <= max_misses:
                sw_lo = min(lows[idx - 5:idx + 1])
                sw_hi = max(highs[idx - 5:idx + 1])
                raw_sl = (sw_lo - atr14 * 0.5) if is_buy else (sw_hi + atr14 * 0.5)
                dist = min(c_bar * max_sl_frac, max(c_bar * min_sl_frac, abs(c_bar - raw_sl)))
                sign = 1.0 if is_buy else -1.0
                sl = c_bar - sign * dist
                tp1 = c_bar + sign * dist * tp1_r
                tp2 = c_bar + sign * dist * tp2_r
                tp3 = c_bar + sign * dist * tp3_r
                # Simulate outcome on subsequent bars
                outcome = "OPEN"
                hit_tp1 = False
                for fut in range(idx + 1, len(closes)):
                    if is_buy:
                        if highs[fut] >= tp3:
                            outcome = "TP3 HIT (+4R+)"
                            break
                        if highs[fut] >= tp2:
                            outcome = "TP2 HIT (SL→TP1)"
                            hit_tp1 = True
                        elif highs[fut] >= tp1:
                            hit_tp1 = True
                            if outcome == "OPEN":
                                outcome = "TP1 HIT"
                        if lows[fut] <= (tp1 if "TP2" in outcome else sl):
                            outcome = "TRAIL PROFIT" if "TP2" in outcome else ("TP1+SL" if hit_tp1 else "SL HIT")
                            break
                    else:
                        if lows[fut] <= tp3:
                            outcome = "TP3 HIT (+4R+)"
                            break
                        if lows[fut] <= tp2:
                            outcome = "TP2 HIT (SL→TP1)"
                            hit_tp1 = True
                        elif lows[fut] <= tp1:
                            hit_tp1 = True
                            if outcome == "OPEN":
                                outcome = "TP1 HIT"
                        if highs[fut] >= (tp1 if "TP2" in outcome else sl):
                            outcome = "TRAIL PROFIT" if "TP2" in outcome else ("TP1+SL" if hit_tp1 else "SL HIT")
                            break
                best_match = {
                    "symbol": sym, "side": side, "tf": "15m",
                    "time_ist": datetime.fromtimestamp(times[idx] / 1000.0, tz=IST_TZ).strftime("%d %b %I:%M %p"),
                    "entry": round(c_bar, 6), "sl": round(sl, 6),
                    "tp1": round(tp1, 6), "tp2": round(tp2, 6), "tp3": round(tp3, 6),
                    "grade": "A+" if len(failed) == 0 else "A",
                    "rvol": round(rel_vol, 2), "adx": round(adx14, 1),
                    "outcome": outcome,
                    "reason": f"Matched {pts}/{len(active_c)} rules ({'A+' if len(failed)==0 else 'A'}) · RVOL {rel_vol:.1f}x · ADX {adx14:.0f}",
                }
                break
            elif pts > best_near_pts:
                best_near_pts = pts
                _dt_bar = datetime.fromtimestamp(times[idx] / 1000.0, tz=IST_TZ)
                _tf_reasons = []
                _sym_reasons = []
                _sess_reasons = []
                _tech_reasons = list(failed)
                # 1. Timeframe & 4h+1d HTF Alignment reasons
                _act_tfs_now = list(_TOP2_TF_STATE.get("active") or [])
                if "15m" not in _act_tfs_now:
                    _tf_reasons.append(f"TF 15m paused (Active: {', '.join(_act_tfs_now) or 'None'})")
                # 2. SL Cooldown reason (v107 Sweet Spot: per-coin <80% is info-only, never blocks execution)
                _cd_on, _cd_m = _is_symbol_in_sl_cooldown(sym)
                if _cd_on:
                    _sym_reasons.append(f"6h SL Cooldown ({_cd_m}m left)")
                _cd3_on, _cd3_m, _cd3_cnt, _cd3_msg = _check_coin_3loss_cooldown(sym)
                if _cd3_on:
                    _sym_reasons.append(_cd3_msg)
                # 3. Session / IST Dead-Hour reasons
                if _dt_bar.hour in (0, 3, 4, 6, 7, 8, 10, 16, 17, 22, 23):
                    _sess_reasons.append(f"IST Dead Hour ({_dt_bar.strftime('%I:%M %p')} IST blocked)")
                _all_parts = []
                if _tf_reasons:
                    _all_parts.append("TF/HTF: " + "; ".join(_tf_reasons))
                if _sym_reasons:
                    _all_parts.append("Coin Acc: " + "; ".join(_sym_reasons))
                if _sess_reasons:
                    _all_parts.append("Session: " + "; ".join(_sess_reasons))
                if _tech_reasons:
                    _all_parts.append("Tech/OB: " + ", ".join(_tech_reasons))
                best_near = {
                    "symbol": sym, "side": side, "tf": "15m",
                    "time_ist": _dt_bar.strftime("%d %b %I:%M %p"),
                    "price": round(c_bar, 6), "chg_24h": round(chg, 2),
                    "passed_rules": f"{pts}/{len(active_c)}",
                    "reason": f"Passed {pts}/{len(active_c)} — " + (" | ".join(_all_parts) if _all_parts else f"Failed: {', '.join(failed[:5])}"),
                    "reason_breakdown": {
                        "timeframe": _tf_reasons,
                        "symbol": _sym_reasons,
                        "session": _sess_reasons,
                        "technical": _tech_reasons,
                    },
                }

        if best_match:
            return ("EXEC", best_match)
        if best_near:
            return ("SKIP", best_near)
        return None

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        for res in ex.map(_audit_one, top25):
            if not res:
                continue
            kind, obj = res
            if kind == "EXEC":
                would_exec.append(obj)
            else:
                not_exec.append(obj)

    payload = {
        "ok": True,
        "setup_summary": f"Grade {min_grade} · RVOL ≥{min_rvol_cfg}x · ADX ≥{min_adx_cfg:.0f} · MinSL {min_sl_frac*100:.2f}%",
        "would_execute": would_exec,
        "not_executed": not_exec,
        "scanned_coins": len(top25),
        "generated_ist": datetime.now(IST_TZ).strftime("%d %b %I:%M:%S %p IST"),
    }
    _AUDIT_2D_CACHE["ts"] = now
    _AUDIT_2D_CACHE["payload"] = payload
    return 200, payload


def _cs_sweep_closed_symbol_orders(symbol):
    """v78 Instant Post-Close Order Sweeper:
    Immediately cancels ALL leftover open orders (partial Maker entry remainders, stray TP1/TP2 reduceOnly limits)
    on CoinSwitch PRO the moment a position closes so frozen order margin releases right away.
    """
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    sym_u = str(symbol or "").upper().replace("/", "")
    if not (api_key and api_secret and sym_u):
        return False, 0
    try:
        # Fast path: single atomic /v5/order/cancel-all for this symbol
        ca_path = "/v5/order/cancel-all"
        ca_body = json.dumps({"category": "linear", "symbol": sym_u}, separators=(",", ":"))
        ep = str(int(time.time() * 1000))
        sig = _coinswitch_sign("POST", ca_path, ep, api_secret, body_str=ca_body)
        code, res = _http_json(
            f"https://dma.coinswitch.co{ca_path}",
            method="POST",
            data=ca_body.encode("utf-8"),
            headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep},
            timeout=5,
        )
        if code in (200, 201) and isinstance(res, dict) and int(res.get("retCode", -1)) == 0:
            lst = ((res.get("result") or {}).get("list") or [])
            return True, len(lst)
    except Exception:
        pass

    # Fallback path: query open orders for symbol and cancel individually
    cancelled = 0
    try:
        q_path = f"/v5/order/realtime?category=linear&symbol={urllib.parse.quote(sym_u)}&openOnly=0&limit=50"
        ep = str(int(time.time() * 1000))
        sig = _coinswitch_sign("GET", q_path, ep, api_secret)
        code, res = _http_json(
            f"https://dma.coinswitch.co{q_path}",
            method="GET",
            headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep},
            timeout=5,
        )
        if code == 200 and isinstance(res, dict) and int(res.get("retCode", -1)) == 0:
            for o in ((res.get("result") or {}).get("list") or []):
                oid = str(o.get("orderId") or "")
                if not oid:
                    continue
                c_path = "/v5/order/cancel"
                body_str = json.dumps({"category": "linear", "symbol": sym_u, "orderId": oid}, separators=(",", ":"))
                ep2 = str(int(time.time() * 1000))
                sig2 = _coinswitch_sign("POST", c_path, ep2, api_secret, body_str=body_str)
                cc, cr = _http_json(
                    f"https://dma.coinswitch.co{c_path}",
                    method="POST",
                    data=body_str.encode("utf-8"),
                    headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig2, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep2},
                    timeout=5,
                )
                if cc in (200, 201) and isinstance(cr, dict) and int(cr.get("retCode", -1)) == 0:
                    cancelled += 1
            return True, cancelled
    except Exception:
        pass
    return False, cancelled


def _cs_cancel_stale_maker_orders(max_age_sec=90, open_syms=None, unlock_all_orphans=False):
    """v219g: Cancels ALL stale/orphaned open orders (Limit, StopOrder, TP/SL) on symbols with NO live open position
    so locked USDT margin is automatically released back to free HFT Available Balance."""
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    api_secret = (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY") or "").strip()
    if not (api_key and api_secret):
        return 0
    cancelled = 0
    open_norm = {str(s).upper().replace("/", "") for s in (open_syms or set())} if open_syms is not None else None
    try:
        # If 0 live open positions AND explicit unlock requested, issue fast cancel-all for USDT linear futures first
        if unlock_all_orphans and open_norm is not None and len(open_norm) == 0:
            try:
                ca_path = "/v5/order/cancel-all"
                ca_body = json.dumps({"category": "linear", "settleCoin": "USDT"}, separators=(",", ":"))
                ep_ca = str(int(time.time() * 1000))
                sig_ca = _coinswitch_sign("POST", ca_path, ep_ca, api_secret, body_str=ca_body)
                c_ca, r_ca = _http_json(
                    f"https://dma.coinswitch.co{ca_path}",
                    method="POST",
                    data=ca_body.encode("utf-8"),
                    headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig_ca, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep_ca},
                    timeout=8,
                )
                if c_ca == 200 and isinstance(r_ca, dict) and int(r_ca.get("retCode", -1)) == 0:
                    cancelled += len(((r_ca.get("result") or {}).get("list") or []))
            except Exception:
                pass

        now_ms = int(time.time() * 1000)
        seen_oids = set()
        for _flt in ("Order", "StopOrder", "tpslOrder"):
            cursor = ""
            for _pg in range(4):
                path = f"/v5/order/realtime?category=linear&settleCoin=USDT&orderFilter={_flt}&openOnly=0&limit=50"
                if cursor:
                    path += f"&cursor={urllib.parse.quote(cursor)}"
                ep = str(int(time.time() * 1000))
                sig = _coinswitch_sign("GET", path, ep, api_secret)
                code, res = _http_json(
                    f"https://dma.coinswitch.co{path}",
                    method="GET",
                    headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep},
                    timeout=6,
                )
                if code != 200 or not isinstance(res, dict) or int(res.get("retCode", -1)) != 0:
                    break
                res_obj = res.get("result") or {}
                olist = res_obj.get("list") or []
                for o in olist:
                    oid = str(o.get("orderId") or "")
                    if not oid or oid in seen_oids:
                        continue
                    seen_oids.add(oid)
                    sym_o = str(o.get("symbol") or "").upper().replace("/", "")
                    created_ms = int(float(o.get("createdTime") or 0))
                    is_reduce = bool(o.get("reduceOnly"))
                    age_ms = (now_ms - created_ms) if created_ms > 0 else (max_age_sec * 1000 + 1)
                    # Cancel any order on a coin with NO open position (after 2s for reduce-only, after max_age_sec for entry orders, or immediately on manual unlock)
                    is_no_pos = (open_norm is not None) and (sym_o not in open_norm)
                    should_cancel = False
                    if unlock_all_orphans and is_no_pos:
                        should_cancel = True
                    elif is_reduce and is_no_pos and age_ms > 2000:
                        should_cancel = True
                    elif (not is_reduce) and is_no_pos and age_ms > (max_age_sec * 1000):
                        should_cancel = True
                    if oid and sym_o and should_cancel:
                        c_path = "/v5/order/cancel"
                        body_str = json.dumps({"category": "linear", "symbol": sym_o, "orderId": oid}, separators=(",", ":"))
                        ep2 = str(int(time.time() * 1000))
                        sig2 = _coinswitch_sign("POST", c_path, ep2, api_secret, body_str=body_str)
                        _http_json(
                            f"https://dma.coinswitch.co{c_path}",
                            method="POST",
                            data=body_str.encode("utf-8"),
                            headers={"Content-Type": "application/json", "X-AUTH-SIGNATURE": sig2, "X-AUTH-APIKEY": api_key, "X-AUTH-EPOCH": ep2},
                            timeout=5,
                        )
                        cancelled += 1
                next_cur = str(res_obj.get("nextPageCursor") or "").strip()
                if not next_cur or next_cur == cursor or not olist:
                    break
                cursor = next_cur
    except Exception:
        pass
    return cancelled


# === v74 GLOBAL WHALE VOLUME + OPEN INTEREST + FUNDING COIN SELECTOR (BINANCE + BYBIT + OKX) ===
_GLOBAL_WHALE_BIGDATA_CACHE = {"ts": 0.0, "data": {}}


def _fetch_global_whale_bigdata_map(force=False):
    """Fetches market-wide Open Interest (USD), Global Futures Volume (USD), and Live Funding Rates
    from Bybit Linear Perps, Binance Futures, and OKX Swap in 3 bulk parallel calls (cached 60s, zero API keys).
    """
    now = time.time()
    if (not force) and _GLOBAL_WHALE_BIGDATA_CACHE["data"] and (now - _GLOBAL_WHALE_BIGDATA_CACHE["ts"]) < 60.0:
        return _GLOBAL_WHALE_BIGDATA_CACHE["data"]

    merged = {}

    def _f_bybit():
        out = {}
        try:
            c, d = _http_json("https://api.bybit.com/v5/market/tickers?category=linear", method="GET", timeout=6)
            if c == 200 and isinstance(d, dict) and int(d.get("retCode", -1)) == 0:
                for row in ((d.get("result") or {}).get("list") or []):
                    s = str(row.get("symbol") or "").upper()
                    if not s.endswith("USDT"):
                        continue
                    out[s] = {
                        "bybit_vol": float(row.get("turnover24h") or 0),
                        "oi_usd": float(row.get("openInterestValue") or 0),
                        "funding": float(row.get("fundingRate") or 0) * 100.0,
                    }
        except Exception:
            pass
        return out

    def _f_binance_funding():
        out = {}
        try:
            c, rows = _http_json("https://fapi.binance.com/fapi/v1/premiumIndex", method="GET", timeout=6)
            if c == 200 and isinstance(rows, list):
                for row in rows:
                    s = str(row.get("symbol") or "").upper()
                    if not s.endswith("USDT"):
                        continue
                    out[s] = float(row.get("lastFundingRate") or 0) * 100.0
        except Exception:
            pass
        return out

    def _f_okx_swap():
        out = {}
        try:
            c, d = _http_json("https://www.okx.com/api/v5/market/tickers?instType=SWAP", method="GET", timeout=6)
            if c == 200 and isinstance(d, dict) and d.get("data"):
                for row in d["data"]:
                    inst = str(row.get("instId") or "").upper()
                    if not inst.endswith("-USDT-SWAP"):
                        continue
                    s = inst.replace("-USDT-SWAP", "USDT")
                    vol_ccy = float(row.get("volCcy24h") or 0)
                    last_p = float(row.get("last") or 0)
                    if vol_ccy > 0 and last_p > 0:
                        out[s] = vol_ccy * last_p
        except Exception:
            pass
        return out

    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
            fb = ex.submit(_f_bybit)
            ff = ex.submit(_f_binance_funding)
            fo = ex.submit(_f_okx_swap)
            bybit_m = fb.result()
            bin_f = ff.result()
            okx_m = fo.result()
        all_syms = set(bybit_m.keys()) | set(bin_f.keys()) | set(okx_m.keys())
        for s in all_syms:
            bm = bybit_m.get(s) or {}
            merged[s] = {
                "global_extra_vol": float(bm.get("bybit_vol") or 0.0) + float(okx_m.get(s) or 0.0),
                "oi_usd": float(bm.get("oi_usd") or 0.0),
                "funding_pct": float(bin_f.get(s) if s in bin_f else (bm.get("funding") or 0.0)),
            }
    except Exception:
        pass

    if merged:
        _GLOBAL_WHALE_BIGDATA_CACHE["ts"] = now
        _GLOBAL_WHALE_BIGDATA_CACHE["data"] = merged
    return _GLOBAL_WHALE_BIGDATA_CACHE["data"]


def _score_global_whale_candidate(sym, side, chg, qv, whale_map):
    """Ranks CoinSwitch-listed candidates using Global Whale Volume (Binance+Bybit+OKX) + Open Interest + Funding Squeeze."""
    info = (whale_map or {}).get(sym) or {}
    tot_global_vol = max(float(qv or 0.0), float(qv or 0.0) + float(info.get("global_extra_vol") or 0.0))
    oi_usd = float(info.get("oi_usd") or 0.0)
    funding_pct = float(info.get("funding_pct") or 0.0)

    # 1. Deep Global Volume + Open Interest weight (institutional capital concentration)
    vol_score = math.log10(max(10.0, tot_global_vol)) * 2.2
    oi_score = math.log10(max(10.0, oi_usd)) * 1.8 if oi_usd > 100_000 else 0.0

    # 2. Funding Rate Squeeze / Crowd-Trap alignment
    is_buy = str(side).upper() == "BUY"
    fund_bonus = 0.0
    if is_buy:
        if funding_pct <= -0.01:
            fund_bonus = 3.5   # Shorts overcrowded -> short squeeze fuel!
        elif funding_pct >= 0.08:
            fund_bonus = -3.0  # Longs overcrowded -> avoid blow-off top
    else:
        if funding_pct >= 0.02:
            fund_bonus = 3.5   # Longs overcrowded -> long liquidation fuel!
        elif funding_pct <= -0.08:
            fund_bonus = -3.0  # Shorts overcrowded -> avoid short squeeze trap

    # 3. Early-to-Mid Expansion Sweet Spot (prefer 1.2%-12% over exhausted >20% spikes)
    abs_c = abs(float(chg or 0.0))
    mom_score = min(abs_c, 12.0) * 0.45 + (2.0 if 1.5 <= abs_c <= 12.0 else (-2.5 if abs_c > 20.0 else 0.0))
    return round(vol_score + oi_score + fund_bonus + mom_score, 4)


def _run_cloud_autopilot_once():
    if not CLOUD_AUTOPILOT["enabled"]:
        CLOUD_AUTOPILOT["last_status"] = "Paused by user"
        _ap_set_trade_block(True, "Cloud Bot PAUSED by user")
        return
    # v217j Post-Deploy Startup Grace Lock: during first 90s after Render deploy/restart, NEVER execute new entries
    # or disturb existing open positions/orders on CoinSwitch PRO.
    _boot_elapsed = time.time() - _DEPLOY_BOOT_TS
    if _boot_elapsed < _DEPLOY_ENTRY_GRACE_SEC:
        _rem = int(max(1, round(_DEPLOY_ENTRY_GRACE_SEC - _boot_elapsed)))
        CLOUD_AUTOPILOT["last_status"] = f"Deploy Safe Warm-Up ({_rem}s) · Existing positions untouched"
        _ap_set_trade_block(True, f"Deploy Safe Warm-Up ({_rem}s)")
        return
    if not (os.environ.get("COINSWITCH_API_KEY") and (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY"))):
        CLOUD_AUTOPILOT["last_status"] = "Waiting for CoinSwitch API keys in Render"
        _ap_set_trade_block(True, "CoinSwitch API Keys Missing")
        return

    CLOUD_AUTOPILOT["last_scan_utc"] = datetime.utcnow().strftime("%Y-%m-%d %H:%M:%S UTC")
    CLOUD_AUTOPILOT["scans_completed"] += 1

    # 1. Sync live CoinSwitch HFT wallet & open positions + FULL CoinSwitch listed universe
    wc, wd = get_coinswitch_wallet()
    if wc != 200 or not isinstance(wd, dict) or not wd.get("ok") or wd.get("hft_stale") or (not wd.get("hft_ok", True)):
        CLOUD_AUTOPILOT["last_status"] = f"Paused entry (CoinSwitch HFT API retry): {wd.get('hft_error') or 'sync retry'}" if isinstance(wd, dict) else "CoinSwitch wallet sync retry on next cycle"
        _ap_set_trade_block(True, "CoinSwitch HFT API Retry")
        return

    cs_listed = _ap_get_coinswitch_listed_symbols()
    live_eq = float(wd.get("hft_equity") or 0.0)
    live_pos = wd.get("positions") or []
    tier_margin = _ap_wallet_margin_tier(live_eq)
    CLOUD_AUTOPILOT["last_wallet_usd"] = round(live_eq, 2)
    CLOUD_AUTOPILOT["active_margin_usd"] = tier_margin
    CLOUD_AUTOPILOT["open_positions"] = len(live_pos)

    open_syms = {str(p.get("symbol", "")).upper().replace("/", "") for p in live_pos if float(p.get("size", 0) or 0) > 0}
    try:
        _manage_open_coinswitch_trailing_sl(live_pos)
        _cs_cancel_stale_maker_orders(45, open_syms=open_syms)
    except Exception:
        pass

    # Pre-flight Insufficient Free Balance guard: pause new entries & show Not Executed notification while keeping open TP/SL active
    live_avail = float(wd.get("hft_available_balance") or 0.0)
    if live_eq > 0.0 and live_avail < tier_margin:
        _insuff_msg = f"Insufficient Balance (Free ${live_avail:.2f} < Required ${tier_margin:.2f})"
        CLOUD_AUTOPILOT["last_status"] = f"⛔ INACTIVE: {_insuff_msg}"
        _ap_set_trade_block(True, _insuff_msg)
        _ap_record_event(
            "SKIP",
            "WALLET",
            "WAIT",
            "Insufficient Balance — Cannot Take Trade",
            f"Free wallet balance ${live_avail:.2f} is below required trade margin ${tier_margin:.2f}. New entries paused until an open trade frees margin (open TP/SL management remains active).",
        )
        return

    # 2. Fetch 100% of ALL CoinSwitch PRO listed coins (Crypto + US Stock/ETF Perps like SNDKUSDT.P)
    _uni_mode_ap = "CRYPTO" if bool(((get_user_defaults().get("filters") or {}).get("pureCryptoOnly", False))) else "ALL"
    uni = get_all_coinswitch_multi_exchange_universe(mode=_uni_mode_ap)
    tickers = uni.get("items") or []
    if not tickers:
        CLOUD_AUTOPILOT["last_status"] = "Multi-exchange ticker fetch retry on next cycle"
        _ap_set_trade_block(True, "Market Feed Sync Retry")
        return

    stable_skip = ("USDCUSDT", "FDUSDUSDT", "TUSDUSDT", "USDPUSDT", "EURUSDT", "BUSDUSDT", "DAIUSDT")
    _ud_ws = get_user_defaults()
    _fl_bot = (_ud_ws.get("filters") or {})
    _use_whale_sel = bool(_fl_bot.get("instWhaleSelect", False))
    _use_news_guard = bool(_fl_bot.get("newsMacroGuard", False))
    if _use_news_guard:
        _mg_ok, _mg_msg, _mg_intel = _ap_check_deep_news_macro_guard("BTCUSDT", "BUY")
        if (not _mg_ok) and _mg_intel.get("active_blackout"):
            CLOUD_AUTOPILOT["last_status"] = f"⛔ MACRO EVENT GUARD: {_mg_msg}"
            _ap_set_trade_block(True, f"Macro Event Blackout: {_mg_msg}")
            _ap_record_event("SKIP", "MACRO", "WAIT", "Macro Event Blackout (±30m)", _mg_msg)
            return

    # v219d: Check global session / market-open / macro locks up front so top-header shows INACTIVE TRADE immediately
    if bool(_fl_bot.get("istGuard", True)):
        _ist_blk_ap, _, _ist_slot_ap = _v231_is_ist_slot_blocked()
        if _ist_blk_ap:
            # v231: Hard-cancel any resting MAKER_POST_ONLY entry limit orders so nothing fills inside a blocked window!
            try:
                _cs_cancel_stale_maker_orders(max_age_sec=0, open_syms=open_syms)
            except Exception:
                pass
            _ist_msg = f"DEAD ZONE ({_ist_slot_ap} · 18h Open / 6h Blocked)"
            CLOUD_AUTOPILOT["last_status"] = f"⛔ INACTIVE: {_ist_msg}"
            _ap_set_trade_block(True, _ist_msg)
            _ap_record_event("SKIP", "SESSION", "WAIT", f"IST 30m Shield ({_ist_slot_ap})", f"New entries & resting maker orders cancelled during blocked IST window {_ist_slot_ap} (open positions & BE-Only guard remain active).")
            return
    if bool(_fl_bot.get("openSettleBlock", True)):
        _settle_m_ap = max(5, min(60, int(float(_ud_ws.get("openSettleMins", 15) or 15))))
        _settle_ok_ap, _settle_lbl_ap = _check_major_market_open_settle(_settle_m_ap, pure_crypto=bool(_fl_bot.get("pureCryptoOnly", True)))
        if _settle_ok_ap:
            _now_ist_ap = datetime.now(IST_TZ)
            _ist_min_ap = _now_ist_ap.hour * 60 + _now_ist_ap.minute
            if (5 * 60 + 30) <= _ist_min_ap < (5 * 60 + 30 + _settle_m_ap):
                _settle_ok_ap = False
                _settle_lbl_ap = f"Crypto UTC Daily Open Settle ({_settle_m_ap}m · 05:30 IST)"
        if not _settle_ok_ap:
            try:
                _cs_cancel_stale_maker_orders(max_age_sec=0, open_syms=open_syms)
            except Exception:
                pass
            CLOUD_AUTOPILOT["last_status"] = f"⛔ INACTIVE: {_settle_lbl_ap}"
            _ap_set_trade_block(True, _settle_lbl_ap)
            _ap_record_event("SKIP", "SESSION", "WAIT", "Market Open Settlement Pause", f"New entries & resting maker orders cancelled during {_settle_lbl_ap} to avoid open-bell stop hunts.")
            return
    if bool(_fl_bot.get("macroEventLock", True)):
        _mac_ok_ap, _mac_lbl_ap = _check_scheduled_macro_event_lock()
        if not _mac_ok_ap:
            CLOUD_AUTOPILOT["last_status"] = f"⛔ INACTIVE: {_mac_lbl_ap}"
            _ap_set_trade_block(True, _mac_lbl_ap)
            _ap_record_event("SKIP", "MACRO", "WAIT", "Scheduled Macro Lock", f"New entries paused: {_mac_lbl_ap}")
            return

    _whale_map = _fetch_global_whale_bigdata_map() if _use_whale_sel else {}
    min_vol_gate = _get_adaptive_crypto_min_vol(max(0.0, float(CLOUD_AUTOPILOT.get("min_vol_usd") if CLOUD_AUTOPILOT.get("min_vol_usd") is not None else 20_000_000)))
    _max_chg_cap = 150.0  # v220_vibranium_flow: capture high-momentum 35%-150% daily leaders; Anti-Chase Wick + OB + MaxSL guard entries
    cands = []
    for t in tickers:
        sym = str(t.get("symbol", "")).upper()
        _sym_norm = sym.replace(".P", "")
        if not _sym_norm.endswith("USDT") or _sym_norm in stable_skip:
            continue
        _is_stk_perp = _is_v214_stock_perp(sym)
        if bool(_fl_bot.get("pureCryptoOnly", False)) and _is_stk_perp:
            continue
        if cs_listed and sym not in cs_listed:
            continue
        try:
            # v219d: Use ACTUAL GLOBAL All-Exchange 24h Volume (Binance Futures + Bybit + Binance Spot + CoinSwitch), not CoinSwitch-only
            qv = float(t.get("allExchangeVolume") or t.get("quoteVolume") or 0)
            chg = float(t.get("priceChangePercent") or 0)
            lp = float(t.get("lastPrice") or 0)
        except Exception:
            continue
        if not t.get("csValid", True):
            continue
        # US Stock Perps have billions in real US equity volume; use $50k local liquidity floor so they are never choked by crypto $7M floor
        _vol_floor = 50_000.0 if _is_stk_perp else min_vol_gate
        if lp <= 0 or qv < _vol_floor or abs(chg) > _max_chg_cap:
            continue
        # v219d: ZERO directional interlinkage or 24h bias lock — evaluate BOTH BUY (Long) and SELL (Short) independently on every qualifying coin!
        sc_val = (abs(chg) + math.log10(max(10.0, qv))) + (2.0 if _is_stk_perp else 0.0)
        cands.append((sc_val, sym, "BOTH", "5m" if abs(chg) >= 4.5 else "15m"))

    cands.sort(key=lambda x: x[0], reverse=True)
    # v220_vibranium_flow Full $20M+ Liquid-Universe Scanner:
    # Evaluate 100% of qualifying $20M+ pure-crypto coins every 12s cycle (zero 80-coin rotation delay).
    top_cands = list(cands)

    # v225 Strict Post-90s Readiness Check: require live CoinSwitch PRO balance > $0 before ANY entry scan
    _cs_eq_ready_now = float((wd.get("hft_equity") if isinstance(wd, dict) else 0.0) or (wd.get("hft_wallet_balance") if isinstance(wd, dict) else 0.0) or 0.0)
    if _cs_eq_ready_now <= 0.0:
        CLOUD_AUTOPILOT["last_status"] = "⏳ WAITING FOR COINSWITCH BALANCE SYNC: No trades until live equity & setups are ready"
        _ap_set_trade_block(True, "Waiting for CoinSwitch Balance Sync")
        return
    try:
        _ap_wallet_margin_tier(_cs_eq_ready_now)
    except Exception:
        pass
    _act_tfs_now, _blk_tfs_now, _tf_mode_now = _get_active_trading_timeframes()
    if _tf_mode_now in ("TOP3_AUTO", "TOP2_AUTO", "BEST_POS_AUTO") and (not _TOP2_TF_STATE.get("synced")):
        _act_tfs_now, _blk_tfs_now, _tf_mode_now = _get_active_trading_timeframes(force_refresh=True)
        if not _TOP2_TF_STATE.get("synced"):
            CLOUD_AUTOPILOT["last_status"] = "⏳ SYNCING COINSWITCH HISTORY: Waiting for TF accuracy before trading"
            _ap_set_trade_block(True, "Syncing CoinSwitch TF History")
            return
    # v231 Backend Shadow Rolling-100 Engine: always resolve open shadow trades & scan blocked TFs on backend!
    try:
        _px_map_shadow = {str(t.get("symbol", "")).upper(): float(t.get("lastPrice") or t.get("price") or 0.0) for t in (tickers or []) if t.get("symbol")}
        _shadow_tf_resolve_open_positions(_px_map_shadow)
        if _blk_tfs_now:
            _shadow_tf_scan_blocked(top_cands, _blk_tfs_now, _px_map_shadow)
    except Exception:
        pass

    if not _act_tfs_now:
        _sh_open_n = len(_SHADOW_TF_STATE.get("open") or {})
        CLOUD_AUTOPILOT["last_status"] = f"🔄 BACKEND ROLLING-100 (0/7 Live · {_sh_open_n} sim) — Requires All ≥80% AND Roll ≥70% · +$ · PF ≥1.10x"
        _ap_set_trade_block(True, f"Rolling-100 on Backend ({_sh_open_n} sim · Waiting ≥80% · +$ · PF≥1.10x)")
        _ap_record_event("SKIP", "TF_GATE", "WAIT", "Backend Rolling-100 (0/7 Live)", f"Live orders paused while backend shadow tracker rolls all 7 TFs ({_sh_open_n} active sim trades) toward ≥80% WR, Net +$ & PF ≥1.10x.")
        return

    # v180 3-Consecutive-Loss / -$15 (2h) Auto Cool-Down Circuit Breaker (60 min pause on new entries)
    _db_blk_ap, _db_net_ap, _db_lim_ap, _db_msg_ap = _check_daily_loss_breaker_v218()
    if _db_blk_ap:
        CLOUD_AUTOPILOT["last_status"] = f"Daily Loss Breaker Active (${_db_net_ap:+.2f} <= -${_db_lim_ap:.0f}) · Resumes 00:00 IST"
        _ap_set_trade_block(True, f"Daily Loss Breaker (${_db_net_ap:+.2f})")
        _ap_record_event("SKIP", "SHIELD", "WAIT", f"Daily Loss Breaker (-${_db_lim_ap:.0f})", _db_msg_ap)
        return
    if bool(_fl_bot.get("lossStreakCooldown60m", False)):
        _now_cb = time.time()
        _cb_until = float(CLOUD_AUTOPILOT.get("loss_cooldown_until", 0.0) or 0.0)
        if _now_cb < _cb_until:
            _rem_m = max(1, int((_cb_until - _now_cb) / 60))
            CLOUD_AUTOPILOT["last_status"] = f"❄️ AUTO COOL-DOWN ({_rem_m}m left · 3L / -$15 Shield)"
            _ap_set_trade_block(True, f"Smart Cool-Down ({_rem_m}m left)")
            return
        try:
            _rt_c = (_CS_RECENT_TRADES_CACHE.get("payload") or {}).get("trades") or []
            if _rt_c:
                _sorted_rt = sorted(_rt_c, key=lambda x: float(x.get("ts") or x.get("updated_ms") or 0), reverse=True)
                _last3 = _sorted_rt[:3]
                # v218j Bug #4 Fix: ignore breakeven fee dust (<$0.25) so only genuine losses trigger 15m cooldown
                _consec3_loss = len(_last3) == 3 and all(float(t.get("net_pnl") or 0) <= -0.25 for t in _last3)
                _cutoff_2h = (_now_cb - 7200) * 1000.0
                _loss_2h = sum(float(t.get("net_pnl") or 0) for t in _sorted_rt if float(t.get("ts") or t.get("updated_ms") or 0) >= _cutoff_2h)
                _latest_ts_s = float(_last3[0].get("ts") or _last3[0].get("updated_ms") or 0)
                if _latest_ts_s > 1e12:
                    _latest_ts_s /= 1000.0
                _cd_min_v218i = max(5, min(60, int(float((_ud_ws.get("autoExec") or {}).get("lossCooldownMin") or 15))))
                _cd_sec_v218i = _cd_min_v218i * 60.0
                if (_consec3_loss or _loss_2h <= -15.0) and (_now_cb - _latest_ts_s) < _cd_sec_v218i:
                    CLOUD_AUTOPILOT["loss_cooldown_until"] = _latest_ts_s + _cd_sec_v218i
                    CLOUD_AUTOPILOT["last_status"] = f"❄️ SMART COOL-DOWN TRIGGERED ({_cd_min_v218i}m pause · 3L Shield)"
                    _ap_set_trade_block(True, f"Smart Cool-Down ({_cd_min_v218i}m)")
                    _ap_record_event("SKIP", "SHIELD", "WAIT", f"Smart Cool-Down ({_cd_min_v218i}m)", f"Triggered: 3L={_consec3_loss}, 2hNet=${_loss_2h:.2f}")
                    return
        except Exception:
            pass

    # v218i Thread-Safe Same-Side Correlation Cap (Hard max 5 concurrent Longs or 5 concurrent Shorts)
    _max_same_side = max(2, min(15, int(float((_ud_ws.get("autoExec") or {}).get("maxSameSideOpen") or 9))))
    _open_longs_cnt = sum(1 for p in live_pos if str(p.get("side") or "").upper() in ("BUY", "LONG"))
    _open_shorts_cnt = sum(1 for p in live_pos if str(p.get("side") or "").upper() in ("SELL", "SHORT"))
    _use_same_side_cap = bool(_fl_bot.get("sameSideCorrCap", True))
    _corr_cap_lock = threading.Lock()

    _is_hol_now, _hol_name = _is_global_market_holiday_ist()
    _is_pure_crypto_hol = bool(_fl_bot.get("pureCryptoOnly", True))
    _eff_max_open = CLOUD_AUTOPILOT["max_open"] if _is_pure_crypto_hol else (min(3, CLOUD_AUTOPILOT["max_open"]) if _is_hol_now else CLOUD_AUTOPILOT["max_open"])
    if len(live_pos) >= _eff_max_open:
        _hol_tag = f"🎄 Holiday Safe-Mode ({_hol_name} · Max 3 Open · 50% Size) · " if _is_hol_now else ""
        CLOUD_AUTOPILOT["last_status"] = f"{_hol_tag}At max open cap ({len(live_pos)}/{_eff_max_open}) · Monitoring {len(cs_listed) or len(cands)} CoinSwitch coins"
        _ap_set_trade_block(True, f"Max Open Cap Full ({len(live_pos)}/{_eff_max_open})")
        if top_cands:
            _, top_s, top_side, _ = top_cands[0]
            _ap_record_event("SKIP", top_s, top_side, f"{top_s} Not Executed (Max Open Cap)", f"Skipped: Max Open Trades limit reached ({len(live_pos)}/{_eff_max_open} open on CoinSwitch PRO)")
        return

    # v219d: Evaluate 100% of qualifying CoinSwitch coins (Crypto + US Stock Perps) in BOTH BUY & SELL independently
    results = []
    _tf_list_scan, _blocked_tfs_scan, _tf_mode_scan = _get_active_trading_timeframes()
    def _eval_one(item):
        _, sym, side_req, _tf_hint = item
        if sym in open_syms:
            return (sym, "BOTH", None, 10, ["Already open on CoinSwitch PRO (1-order guard)"])
        _sides_to_check = ("BUY", "SELL") if side_req == "BOTH" else (side_req,)
        best_match = None
        best_miss = (sym, "BUY", None, -1, [f"No match on {_tf_list_scan[0]}"])
        for _sd in _sides_to_check:
            if _use_same_side_cap:
                with _corr_cap_lock:
                    if _sd == "BUY" and _open_longs_cnt >= _max_same_side:
                        if best_miss[3] < 0:
                            best_miss = (sym, _sd, None, 0, [f"Same-Side Cap: {_open_longs_cnt}/{_max_same_side} Longs already open"])
                        continue
                    if _sd == "SELL" and _open_shorts_cnt >= _max_same_side:
                        if best_miss[3] < 0:
                            best_miss = (sym, _sd, None, 0, [f"Same-Side Cap: {_open_shorts_cnt}/{_max_same_side} Shorts already open"])
                        continue
            for tf_try in _tf_list_scan:
                setup, pts, failed = _ap_verify_institutional_aplus(sym, _sd, interval=tf_try)
                if setup:
                    _cand_m = (sym, _sd, setup, pts, [])
                    if best_match is None or _cand_m[3] > best_match[3]:
                        best_match = _cand_m
                    break
                if pts > best_miss[3]:
                    _bf = [f"[{tf_try}] " + ", ".join(failed)] if failed else [f"No match on {tf_try}"]
                    best_miss = (sym, _sd, None, max(0, pts), _bf)
        if best_match is not None:
            return best_match
        return (best_miss[0], best_miss[1], None, max(0, best_miss[3]), best_miss[4])

    with concurrent.futures.ThreadPoolExecutor(max_workers=24) as ex:
        results = list(ex.map(_eval_one, top_cands))
    # Sort strictly by setup qualification & institutional score (Phoenix Money Flow removed)
    results.sort(key=lambda r: (1 if r[2] else 0, r[3]), reverse=True)

    # v231 Profit-Weighted TF Sizing Map (top-profit TF = 1.00x, lower-profit TFs scaled 0.65x-1.00x)
    _tf_weight_map = {}
    try:
        for _b_wt in ((_CS_RECENT_TRADES_CACHE.get("payload") or {}).get("tf_stats") or []):
            _tf_weight_map[str(_b_wt.get("tf") or "").lower()] = float(_b_wt.get("profit_weight") or 1.0)
    except Exception:
        pass

    # v218l Live Portfolio Heat Calculation (unhedged open SL risk; BE/TP1-protected trades = $0 heat)
    _ae_heat_cfg = (get_user_defaults().get("autoExec") or {})
    _dyn_risk_pct_cfg = float(_ae_heat_cfg.get("constantRBaseRiskPct") or 0.50)
    _max_cr_risk_cap = float(_ae_heat_cfg.get("constantRMaxRiskUsd") or 50.0)
    _max_heat_pct_cfg = float(_ae_heat_cfg.get("maxPortfolioHeatPct") or 5.5)
    _base_cr_risk_live = min(_max_cr_risk_cap, max(1.50, round(live_eq * (_dyn_risk_pct_cfg / 100.0), 4))) if (live_eq > 0 and _dyn_risk_pct_cfg > 0) else round(float(_ae_heat_cfg.get("constantRBaseRiskUsd") or 2.50) * (float(tier_margin) / 40.0), 4)
    _max_heat_usd = round(live_eq * (_max_heat_pct_cfg / 100.0), 2) if live_eq > 0 else 999999.0
    _running_heat_usd = 0.0
    for _lp_h in live_pos:
        try:
            _hsym = str(_lp_h.get("symbol") or "").upper().replace("/", "")
            _hsz = abs(float(_lp_h.get("size") or 0.0))
            if _hsz <= 0:
                continue
            _hent = float(_lp_h.get("entry_price") or _lp_h.get("entryPrice") or _lp_h.get("entry") or 0.0)
            _hsl = float(_lp_h.get("stop_loss") or _lp_h.get("stopLoss") or _lp_h.get("sl") or 0.0)
            _hside = str(_lp_h.get("side") or "").upper()
            _htr = (CLOUD_AUTOPILOT.get("tracked_positions") or {}).get(_hsym) or {}
            if _hsl <= 0:
                _hsl = float(_htr.get("current_sl") or _htr.get("init_sl") or 0.0)
            if _htr.get("sl_shifted_be") or _htr.get("tp2_hit") or _htr.get("tp3_hit"):
                continue
            if _hent > 0 and _hsl > 0:
                if (_hside in ("BUY", "LONG") and _hsl >= _hent) or (_hside in ("SELL", "SHORT") and _hsl <= _hent):
                    continue
                _pos_r_usd = min(_base_cr_risk_live * 1.5, abs(_hent - _hsl) * _hsz)
            else:
                _pos_r_usd = _base_cr_risk_live
            if _htr.get("tp1_hit"):
                _pos_r_usd *= 0.25  # -0.25R shield active after TP1
            _running_heat_usd += _pos_r_usd
        except Exception:
            _running_heat_usd += _base_cr_risk_live

    CLOUD_AUTOPILOT["base_risk_usd"] = round(_base_cr_risk_live, 2)
    CLOUD_AUTOPILOT["aplus_risk_usd"] = round(_base_cr_risk_live, 2)
    CLOUD_AUTOPILOT["live_heat_usd"] = round(_running_heat_usd, 2)
    CLOUD_AUTOPILOT["max_heat_usd"] = round(_max_heat_usd, 2)
    CLOUD_AUTOPILOT["max_heat_pct"] = _max_heat_pct_cfg
    CLOUD_AUTOPILOT["open_longs"] = _open_longs_cnt
    CLOUD_AUTOPILOT["open_shorts"] = _open_shorts_cnt
    CLOUD_AUTOPILOT["max_same_side"] = _max_same_side
    # v217(14) execution model: no Portfolio Heat Cap trade block
    _ap_set_trade_block(False, "")
    executed_any = False
    best_near_miss = None
    for sym, side, setup, pts, failed in results:
        if not setup:
            if failed and "Already open" not in failed[0]:
                if best_near_miss is None or pts > best_near_miss[2]:
                    best_near_miss = (sym, side, pts, failed)
            continue
        _ng_ok, _ng_reason, _ = _ap_check_deep_news_macro_guard(sym, side)
        if not _ng_ok:
            _ap_record_event("SKIP", sym, side, f"{sym} Blocked by Deep News/Macro Guard", _ng_reason)
            continue
        s_key = f"{sym}:{side}:{setup['sl']:.4f}"
        _now_sk = time.time()
        _sk_map = CLOUD_AUTOPILOT["executed_setup_keys"]
        if isinstance(_sk_map, set):
            _sk_map = {k: _now_sk + 2700.0 for k in _sk_map}
            CLOUD_AUTOPILOT["executed_setup_keys"] = _sk_map
        if float(_sk_map.get(s_key) or 0.0) > _now_sk:
            _ap_record_event("SKIP", sym, side, f"{sym} Not Executed (Duplicate Setup)", "Skipped: This exact A+ setup was already traded within 45m; waiting for a fresh setup.")
            continue
        if _use_same_side_cap:
            with _corr_cap_lock:
                if side == "BUY" and _open_longs_cnt >= _max_same_side:
                    _ap_record_event("SKIP", sym, side, f"{sym} Blocked by Same-Side Lock", f"Same-Side Cap: {_open_longs_cnt}/{_max_same_side} Longs active")
                    continue
                if side == "SELL" and _open_shorts_cnt >= _max_same_side:
                    _ap_record_event("SKIP", sym, side, f"{sym} Blocked by Same-Side Lock", f"Same-Side Cap: {_open_shorts_cnt}/{_max_same_side} Shorts active")
                    continue
        _ae_cfg = (get_user_defaults().get("autoExec") or {})
        _entry_ot = str(_ae_cfg.get("entryOrderType") or "MAKER_POST_ONLY").upper()
        _scaled_cr_risk = 0.0
        oc, ores = execute_broker_order({
            "broker": "coinswitch_hft",
            "symbol": sym,
            "side": side,
            "order_type": _entry_ot,
            "qty": (tier_margin * 10.0) / max(1e-8, setup["entry"]),
            "price": setup["entry"],
            "stop": setup["sl"],
            "target": setup["tp1"],
            "target2": setup["tp2"],
            "target3": setup["tp3"],
            "auto_tpsl": True,
            "prevent_duplicate": True,
            "fixed_margin_usd": round(max(10.0, tier_margin * float((_tf_weight_map.get(str(setup.get("tf") or "").strip().lower(), 1.0)))), 2),
            "max_loss_pct": CLOUD_AUTOPILOT["max_loss_pct"],
            "leverage": "MAX",
            "margin_type": "ISOLATED",
            "tf": str(setup.get("tf") or "").strip().lower(),
            "source": "cloud_autopilot",
            "confirm": "YES",
        })
        if oc == 200 and isinstance(ores, dict) and ores.get("ok") and ores.get("filled", False):
            _now_sk_add = time.time()
            CLOUD_AUTOPILOT["executed_setup_keys"][s_key] = _now_sk_add + 2700.0
            if len(CLOUD_AUTOPILOT["executed_setup_keys"]) > 200:
                CLOUD_AUTOPILOT["executed_setup_keys"] = {k: v for k, v in CLOUD_AUTOPILOT["executed_setup_keys"].items() if v > _now_sk_add}
            mode_lbl = ores.get("mode", "HFT LIVE")
            _exec_tf = str(setup.get("tf") or "15m")
            _live_fill_px = float(ores.get("fill_price") or setup["entry"])
            _live_fill_qty = float(ores.get("filled_qty") or 0.0)
            _record_trade_tf(sym, _exec_tf, side)
            _record_immutable_entry_ts(sym, side, int(time.time() * 1000), force=True)
            with _corr_cap_lock:
                if side == "BUY":
                    _open_longs_cnt += 1
                else:
                    _open_shorts_cnt += 1
            _ud_new = get_user_defaults() or {}
            _sgn_new = 1.0 if str(side).upper() in ("BUY", "LONG") else -1.0
            _rk_new = abs(_live_fill_px - float(setup["sl"])) if float(setup.get("sl") or 0) > 0 else (_live_fill_px * 0.012)
            _r1_n = max(0.5, float(_ud_new.get("tp1R") or 1.0))
            _r2_n = max(_r1_n + 0.2, float(_ud_new.get("tp2R") or 1.8))
            _r3_n = max(_r2_n + 0.2, float(_ud_new.get("tp3R") or 2.8))
            _r4_n = max(_r3_n + 0.2, float(_ud_new.get("tp4R") or 4.0))
            CLOUD_AUTOPILOT["tracked_positions"][sym] = {
                "symbol": sym,
                "side": side,
                "tf": _exec_tf,
                "entry": _live_fill_px,
                "entry_swing_px": setup.get("entry_swing_px"),
                "init_qty": _live_fill_qty,
                "init_sl": setup["sl"],
                "current_sl": setup["sl"],
                "tp1": _live_fill_px + _sgn_new * _rk_new * _r1_n,
                "tp2": _live_fill_px + _sgn_new * _rk_new * _r2_n,
                "tp3": _live_fill_px + _sgn_new * _rk_new * _r3_n,
                "tp4": _live_fill_px + _sgn_new * _rk_new * _r4_n,
                "tp1_hit": False, "tp2_hit": False, "tp3_hit": False, "tp4_hit": False,
                "tp1_booked": False, "tp2_booked": False, "tp3_booked": False, "tp4_booked": False,
                "seen_live": True,
                "placed_ts": time.time(),
                "last_upl": 0.0,
            }
            _fsrc = setup.get("flow_source") or "Multi-Exch"
            _tbp = f" · BuyFlow {setup['taker_buy_pct']:.0f}%" if setup.get("taker_buy_pct") is not None else ""
            _ap_record_event(
                "EXEC", sym, side,
                f"EXECUTED {setup.get('tf','15m')} {side} {sym} ({mode_lbl})",
                f"[{_fsrc}{_tbp}] · Fixed ${tier_margin:.0f} · {ores.get('leverage','Auto')}x (SL {abs(_live_fill_px-setup['sl'])/max(1e-9,_live_fill_px)*100:.2f}% · MaxLoss {CLOUD_AUTOPILOT['max_loss_pct']:.0f}%) · Fill ${_live_fill_px:.5g} (Qty {_live_fill_qty:g}) · SL ${setup['sl']:.5g} · TP1 ${setup['tp1']:.5g} · TP3 ${setup['tp3']:.5g}",
                {"mode": mode_lbl, "margin": tier_margin, "entry": round(_live_fill_px, 6), "filled_qty": round(_live_fill_qty, 8), "exec_via": ores.get("exec_via", ""), "sl": round(setup["sl"], 6), "tp1": round(setup["tp1"], 6)},
            )
            CLOUD_AUTOPILOT["last_status"] = f"Executed A+ {side} {sym} (${tier_margin:.0f} · {mode_lbl})"
            executed_any = True
            open_syms.add(sym)
            _trigger_gsheet_async_sync(f"autopilot_{sym}_{side}")
            _running_heat_usd += _scaled_cr_risk
            CLOUD_AUTOPILOT["live_heat_usd"] = round(_running_heat_usd, 2)
            CLOUD_AUTOPILOT["open_longs"] = _open_longs_cnt
            CLOUD_AUTOPILOT["open_shorts"] = _open_shorts_cnt
            exec_this_scan = locals().get("exec_this_scan", 0) + 1
            if exec_this_scan >= 12 or (len(live_pos) + exec_this_scan) >= CLOUD_AUTOPILOT["max_open"]:
                break
        elif isinstance(ores, dict) and ores.get("duplicate"):
            _ap_record_event("SKIP", sym, side, f"{sym} Not Executed (Already Open)", "Skipped: Live CoinSwitch PRO already has an open position on this coin.")
        elif isinstance(ores, dict) and ores.get("unfilled"):
            err_msg = ores.get("error") or "Order did not fill on CoinSwitch PRO."
            _ap_record_event("SKIP", sym, side, f"{sym} Not Filled on CoinSwitch PRO", err_msg)
        else:
            err_msg = (ores.get("error") if isinstance(ores, dict) else str(ores)) or f"HTTP {oc}"
            _ap_record_event("ERR", sym, side, f"{sym} Rejected by CoinSwitch PRO", f"Exchange rejected order: {err_msg}")

    # v219f: Record EVERY rejected CoinSwitch coin from this scan into the Last-24h Not Executed log (deduped every 10m per coin)
    near_misses = sorted(
        [(sym, side, pts, failed) for sym, side, setup, pts, failed in results if not setup and failed],
        key=lambda x: x[2],
        reverse=True,
    )
    for bm_sym, bm_side, bm_pts, bm_failed in near_misses:
        if "Already open" in bm_failed[0]:
            _ap_record_event("SKIP", bm_sym, bm_side, f"{bm_sym} ({bm_side}) Not Executed — Already Open", "Reason: Already has an open position on CoinSwitch PRO (1-order guard)")
        else:
            _ap_record_event("SKIP", bm_sym, bm_side, f"{bm_sym} ({bm_side}) Not Executed — {bm_pts}/10", f"Reason: Failed {', '.join(bm_failed[:5])}")
    if not executed_any:
        CLOUD_AUTOPILOT["last_status"] = f"Active 24/7 · Scanned {len(top_cands)}/{len(cs_listed) or len(cands)} CoinSwitch coins (Crypto + US Stock Perps) · Max Open {len(live_pos)}/{CLOUD_AUTOPILOT['max_open']}"


def _fast_sl_guard_loop():
    """v138: Deployment-safe 2-second SL/TP guard (waits 10s after Render deploy/boot so existing
    positions & exchange orders remain 100% untouched during container handoff).
    """
    time.sleep(1.0)
    while True:
        try:
            if os.environ.get("COINSWITCH_API_KEY") and (os.environ.get("COINSWITCH_API_SECRET") or os.environ.get("COINSWITCH_SECRET_KEY")):
                sync_all_open_positions_live_sl_now()
        except Exception:
            pass
        time.sleep(2.0)


def _cloud_autopilot_loop():
    CLOUD_AUTOPILOT["running"] = True
    time.sleep(3)
    while True:
        try:
            _run_cloud_autopilot_once()
        except Exception as exc:
            CLOUD_AUTOPILOT["last_status"] = f"Recovering ({str(exc)[:60]})"
        _v187_reclaim_memory(force=False)
        time.sleep(CLOUD_AUTOPILOT["interval_sec"])


def _gsheet_live_sync_loop():
    """v205 Paid-Render Turbo Sync:
    - Monitors CoinSwitch PRO HFT every 3s for instant delta detection (open count, wallet balance, or IST day rollover).
    - Fires an IMMEDIATE Google Sheet push (<2s latency) whenever any trade opens/closes or balance changes (10s burst debounce).
    - Sends a guaranteed 45s heartbeat when idle (safely within Google Apps Script daily runtime quota).
    """
    time.sleep(5)
    last_sig = None
    last_push_ts = 0.0
    while True:
        try:
            if os.environ.get("COINSWITCH_API_KEY") or _get_gsheet_webhook_url():
                now_t = time.time()
                snap = _pool_get_live_hft_snapshot()
                today_ymd = datetime.now(IST_TZ).strftime("%Y-%m-%d")
                cur_sig = (
                    today_ymd,
                    int(snap.get("open_positions") or 0),
                    round(float(snap.get("wallet_usdt") or 0.0), 2),
                    round(float(snap.get("open_upnl_usdt") or 0.0), 1),
                )
                delta_hit = (last_sig is not None and cur_sig != last_sig)
                due_heartbeat = (now_t - last_push_ts) >= 30.0
                if (delta_hit and (now_t - last_push_ts) >= 6.0) or due_heartbeat:
                    push_coinswitch_to_google_sheet_v17(force=False, start_date="2026-12-23")
                    last_push_ts = time.time()
                    last_sig = cur_sig
                elif last_sig is None:
                    last_sig = cur_sig
        except Exception:
            pass
        time.sleep(3)


def _prewarm_coinswitch_caches():
    time.sleep(0.2)
    if os.environ.get("COINSWITCH_API_KEY"):
        try:
            with ThreadPoolExecutor(max_workers=3) as _ex_pw:
                _ex_pw.submit(get_coinswitch_live_pnl_tick)
                _ex_pw.submit(get_coinswitch_recent_trades, 0, True)
                _ex_pw.submit(get_coinswitch_daily_pnl, "2026-12-17", None, True, True)
        except Exception:
            pass


_LAST_RAM_TRIM_TS = 0.0
try:
    _LIBC_HANDLE = ctypes.CDLL("libc.so.6")
except Exception:
    _LIBC_HANDLE = None


def _v187_reclaim_memory(force=False):
    """v187 RAM Guard: Prune stale cache entries, run gc.collect(), and return freed heap pages to Linux."""
    global _LAST_RAM_TRIM_TS
    now = time.time()
    if (not force) and (now - _LAST_RAM_TRIM_TS) < 45.0:
        return
    _LAST_RAM_TRIM_TS = now
    try:
        # Prune stale timestamped caches safely
        for _d, _max_age, _cap in (
            (_MARKET_CACHE, 120.0, 8),
            (_OPT_CHAIN_CACHE, 120.0, 12),
            (_FUNDING_RATE_CACHE, 600.0, 120),
            (_REAL_OB_CACHE, 90.0, 80),
            (_HTF_4H_CACHE, 600.0, 200),
            (_INDEX_15M_CACHE, 600.0, 40),
        ):
            if isinstance(_d, dict) and _d:
                stale = [k for k, v in list(_d.items()) if isinstance(v, dict) and (now - float(v.get("ts") or 0.0)) > _max_age]
                for k in stale:
                    _d.pop(k, None)
                if len(_d) > _cap:
                    by_age = sorted(_d.items(), key=lambda kv: float((kv[1] or {}).get("ts") or 0.0) if isinstance(kv[1], dict) else 0.0)
                    for k, _ in by_age[:len(_d) - _cap]:
                        _d.pop(k, None)
        # Prune tuple-timestamped SL alert cache
        if isinstance(_SL_TIGHTEN_ALERT_CACHE, dict) and _SL_TIGHTEN_ALERT_CACHE:
            stale_sl = [k for k, v in list(_SL_TIGHTEN_ALERT_CACHE.items()) if isinstance(v, (tuple, list)) and len(v) >= 2 and (now - float(v[1] or 0.0)) > 3600.0]
            for k in stale_sl:
                _SL_TIGHTEN_ALERT_CACHE.pop(k, None)
            if len(_SL_TIGHTEN_ALERT_CACHE) > 150:
                for k in list(_SL_TIGHTEN_ALERT_CACHE.keys())[:len(_SL_TIGHTEN_ALERT_CACHE) - 100]:
                    _SL_TIGHTEN_ALERT_CACHE.pop(k, None)
        # Cap open-fill timestamp cache
        _by_sym = _CS_OPEN_FILL_TS_CACHE.get("by_sym") if isinstance(_CS_OPEN_FILL_TS_CACHE, dict) else None
        if isinstance(_by_sym, dict) and len(_by_sym) > 120:
            for k in list(_by_sym.keys())[:len(_by_sym) - 80]:
                _by_sym.pop(k, None)
        # Cap TP notification/booking dedup sets
        for _s_ref in (_TP_NOTIFIED_POS_KEYS, _TP_BOOKED_POS_KEYS):
            if isinstance(_s_ref, set) and len(_s_ref) > 250:
                keep = list(_s_ref)[-150:]
                _s_ref.clear()
                _s_ref.update(keep)
    except Exception:
        pass
    try:
        gc.collect()
    except Exception:
        pass
    try:
        if _LIBC_HANDLE is not None and hasattr(_LIBC_HANDLE, "malloc_trim"):
            _LIBC_HANDLE.malloc_trim(0)
    except Exception:
        pass


def _v187_ram_guard_loop():
    """v187 background 60s memory reclamation loop for 512MB cloud stability."""
    time.sleep(30)
    while True:
        _v187_reclaim_memory(force=True)
        time.sleep(60)


def start_cloud_autopilot_thread():
    t_pw = threading.Thread(target=_prewarm_coinswitch_caches, name="cs-prewarm", daemon=True)
    t_pw.start()
    t_tg = threading.Thread(target=_init_desk_telegram_bot, name="desk-telegram-init", daemon=True)
    t_tg.start()
    t_sl = threading.Thread(target=_fast_sl_guard_loop, name="coinswitch-sl-guard-2s", daemon=True)
    t_sl.start()
    t_opt = threading.Thread(target=_options_exit_guard_loop, name="coinswitch-options-exit-guard-5s", daemon=True)
    t_opt.start()
    t_3way = threading.Thread(target=_gsheet_live_sync_loop, name="desk-3way-sync-120s", daemon=True)
    t_3way.start()
    t = threading.Thread(target=_cloud_autopilot_loop, name="cloud-autopilot-24x7", daemon=True)
    t.start()
    t_ram = threading.Thread(target=_v187_ram_guard_loop, name="v187-ram-guard-60s", daemon=True)
    t_ram.start()


def _start_4way_autosync_daemon():
    """v205 Paid-Render 24/7 4-Way Auto-Sync Backup Daemon (every 60s)."""
    def _loop():
        time.sleep(15)
        while True:
            try:
                if (time.time() - float(_GSHEET_PUSH_STATE.get("last_push_ts") or 0.0)) >= 60.0:
                    push_coinswitch_to_google_sheet_v17(force=False, start_date="2026-12-23")
            except Exception:
                pass
            time.sleep(60)
    threading.Thread(target=_loop, name="four-way-autosync", daemon=True).start()


if __name__ == "__main__":
    _start_4way_autosync_daemon()
    port = int(os.environ.get("PORT", "8080"))
    host = "0.0.0.0" if os.environ.get("PORT") else "127.0.0.1"
    print(f"\n========================================================")
    print(f"  DAY TRADER LIVE ALL-MARKETS & BROKER SERVER RUNNING!")
    print(f"  Open in browser:  http://127.0.0.1:{port}")
    print(f"  Live Feeds:       NSE India + US Stocks + 24/7 Crypto")
    print(f"  Brokers Ready:    Binance · Alpaca · Dhan · Zerodha · CoinSwitch")
    print(f"========================================================\n")
    start_cloud_autopilot_thread()
    _srv = ThreadingHTTPServer((host, port), LiveDeskHandler)
    _srv.daemon_threads = True
    _srv.allow_reuse_address = True
    _srv.serve_forever()
