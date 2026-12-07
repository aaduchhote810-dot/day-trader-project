#!/usr/bin/env python3
"""Skill 10: /trader-earnings — Earnings gap-risk checklist (Stocks) or Token/Funding checklist (Crypto)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import save_state, is_crypto_symbol


def get_earnings_brief(symbol, demo=False):
    if is_crypto_symbol(symbol):
        brief = {
            "symbol": symbol, "asset_class": "CRYPTO",
            "checklist": [
                "Check perpetual funding rate & open interest spikes",
                "Watch major macro events (US CPI / FOMC) that move BTC/ETH",
                "Check upcoming token unlock schedule if trading altcoins",
            ],
        }
    else:
        brief = {
            "symbol": symbol, "asset_class": "EQUITY",
            "checklist": [
                "Verify quarterly revenue & EPS surprise trend",
                "Check operating margin expansion vs prior quarter",
                "Confirm no earnings call or board meeting scheduled today",
            ],
        }
    save_state("earnings_brief", brief)
    return brief
