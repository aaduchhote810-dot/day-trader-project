#!/usr/bin/env python3
"""Skill 2: /trader-news — Tracks live headlines via public Google News RSS for Stocks & Crypto."""
import argparse
import os
import sys
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import save_state, is_crypto_symbol

BULL_WORDS = ("surge", "beat", "upgrade", "profit", "record", "wins", "rally", "growth", "etf", "inflow", "adoption")
BEAR_WORDS = ("drop", "miss", "downgrade", "loss", "probe", "lawsuit", "cut", "fall", "hack", "outflow", "slump")


def classify_headline(title):
    t = title.lower()
    b_hits = sum(1 for w in BULL_WORDS if w in t)
    s_hits = sum(1 for w in BEAR_WORDS if w in t)
    if b_hits > s_hits:
        return "BULLISH"
    if s_hits > b_hits:
        return "BEARISH"
    return "NEUTRAL"


def fetch_news(symbol, demo=False, limit=5):
    clean = symbol.replace(".NS", "").replace("USDT", "").replace("-USD", "")
    suffix = "crypto" if is_crypto_symbol(symbol) else "stock"
    items = []
    if not demo:
        try:
            q = urllib.parse.quote(f"{clean} {suffix}")
            url = f"https://news.google.com/rss/search?q={q}&hl=en-IN&gl=IN&ceid=IN:en"
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=10) as resp:
                root = ET.fromstring(resp.read())
            for item in root.findall("./channel/item")[:limit]:
                title = item.findtext("title") or ""
                pub = item.findtext("pubDate") or ""
                link = item.findtext("link") or ""
                items.append({"title": title, "published": pub, "sentiment": classify_headline(title), "url": link})
        except Exception:
            items = []
    if not items:
        items = [
            {"title": f"{clean} sees elevated intraday volume and breakout momentum", "published": "Demo Feed", "sentiment": "BULLISH", "url": ""},
            {"title": f"Traders monitor {clean} key liquidity zones and funding/sector flows", "published": "Demo Feed", "sentiment": "NEUTRAL", "url": ""},
        ]
    save_state("news_feed", {"symbol": symbol, "articles": items})
    return items
