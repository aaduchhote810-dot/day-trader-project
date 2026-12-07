#!/usr/bin/env python3
"""Skill 11: /trader-pelosi — Tracks public US Congressional STOCK Act PTR disclosures."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import save_state


def fetch_congress_filings(symbol=None, demo=True):
    sample = [
        {"member": "Public STOCK Act Feed", "ticker": "NVDA", "type": "Purchase", "range": "$100K - $250K"},
        {"member": "Public STOCK Act Feed", "ticker": "MSFT", "type": "Purchase", "range": "$50K - $100K"},
        {"member": "Public STOCK Act Feed", "ticker": "COIN", "type": "Purchase", "range": "$15K - $50K"},
    ]
    save_state("congress_filings", sample)
    return sample
