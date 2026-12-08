#!/usr/bin/env python3
"""Live All-Markets Web Server (NSE India + US Stocks + 24/7 Crypto) — Zero pip install needed.
Run locally:  py live_server.py
Then open:    http://127.0.0.1:8080
Deploy cloud: Render / Railway / Ubuntu VPS (reads PORT env var automatically).
"""
import concurrent.futures
import json
import os
import urllib.parse
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer

from trader_core import load_config, get_chart_data, compute_atr

ROOT_DIR = os.path.dirname(os.path.abspath(__file__))
PARENT_DIR = os.path.dirname(ROOT_DIR)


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


class LiveDeskHandler(SimpleHTTPRequestHandler):
    def _send_json(self, payload, status=200):
        body = json.dumps(payload).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path in ("/", "/index.html"):
            idx = os.path.join(PARENT_DIR, "index.html")
            if not os.path.exists(idx):
                idx = os.path.join(ROOT_DIR, "index.html")
            if os.path.exists(idx):
                data = open(idx, "rb").read()
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)
                return
        if parsed.path == "/manifest.json":
            manifest = {
                "name": "Day Trader Pro — 11-Skill Live Desk",
                "short_name": "DayTrader Pro",
                "start_url": "/",
                "display": "standalone",
                "background_color": "#FBF7F0",
                "theme_color": "#C84B28",
                "icons": [{"src": "/icon.svg", "sizes": "any", "type": "image/svg+xml", "purpose": "any maskable"}]
            }
            self._send_json(manifest)
            return
        if parsed.path == "/icon.svg":
            svg = b'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 128 128"><rect width="128" height="128" rx="28" fill="#C84B28"/><text x="64" y="80" font-family="Arial,sans-serif" font-size="54" font-weight="bold" fill="#FFFFFF" text-anchor="middle">DT</text></svg>'
            self.send_response(200)
            self.send_header("Content-Type", "image/svg+xml")
            self.send_header("Content-Length", str(len(svg)))
            self.end_headers()
            self.wfile.write(svg)
            return
        if parsed.path == "/sw.js":
            sw = b"self.addEventListener('install',()=>self.skipWaiting());self.addEventListener('activate',e=>e.waitUntil(self.clients.claim()));self.addEventListener('fetch',()=>{});"
            self.send_response(200)
            self.send_header("Content-Type", "application/javascript")
            self.send_header("Content-Length", str(len(sw)))
            self.end_headers()
            self.wfile.write(sw)
            return
        if parsed.path == "/api/market":
            qs = urllib.parse.parse_qs(parsed.query)
            mkt = (qs.get("market", ["NSE"])[0]).upper()
            interval = qs.get("interval", ["15m"])[0]
            if interval not in ("5m", "15m", "1h"):
                interval = "15m"
            cfg = load_config()
            syms = cfg["nse_watchlist"] if mkt == "NSE" else cfg["us_watchlist"]
            cards = []
            with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
                for res in ex.map(lambda s: fetch_stock_card(s, interval), syms):
                    if res:
                        cards.append(res)
            cards.sort(key=lambda x: x["score"], reverse=True)
            live_count = sum(1 for c in cards if c.get("source") == "yahoo_live")
            self._send_json({"market": mkt, "live": live_count > 0, "count": len(cards), "items": cards})
            return
        if parsed.path == "/api/klines":
            qs = urllib.parse.parse_qs(parsed.query)
            sym = qs.get("symbol", ["RELIANCE.NS"])[0]
            interval = qs.get("interval", ["15m"])[0]
            if interval not in ("5m", "15m", "1h"):
                interval = "15m"
            rng = "30d" if interval == "1h" else "5d"
            data = get_chart_data(sym, range_str=rng, interval=interval, demo=False)
            bars = data.get("bars", [])[-24:]
            self._send_json({
                "symbol": sym,
                "source": data.get("source", "yahoo_live"),
                "bars": [{"o": b["open"], "h": b["high"], "l": b["low"], "c": b["close"]} for b in bars]
            })
            return
        self.send_error(404, "Not Found")


if __name__ == "__main__":
    port = int(os.environ.get("PORT", "8080"))
    host = "0.0.0.0" if os.environ.get("PORT") else "127.0.0.1"
    print(f"\n========================================================")
    print(f"  DAY TRADER LIVE ALL-MARKETS SERVER RUNNING!")
    print(f"  Open in browser:  http://127.0.0.1:{port}")
    print(f"  Live Feeds:       NSE India + US Stocks + 24/7 Crypto")
    print(f"========================================================\n")
    ThreadingHTTPServer((host, port), LiveDeskHandler).serve_forever()
