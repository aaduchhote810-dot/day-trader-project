#!/usr/bin/env python3
"""Skill 5: /trader-timemachine — 10,000-replay bootstrap Monte Carlo session simulator."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from trader_core import get_chart_data, load_state, save_state


def run_timemachine(symbol, side="BUY", entry=None, stop=None, target=None, replays=10000, bars_left=48, seed=42, demo=False):
    plan = load_state("trade_plan") or {}
    entry = float(entry if entry is not None else plan.get("entry", 0))
    stop = float(stop if stop is not None else plan.get("stop_loss", 0))
    target = float(target if target is not None else plan.get("take_profit", 0))
    side = (side or plan.get("side", "BUY")).upper()

    data = get_chart_data(symbol, range_str="60d", interval="5m", demo=demo)
    bars = data["bars"]
    if entry <= 0:
        entry = bars[-1]["close"]
        stop = round(entry * (0.99 if side == "BUY" else 1.01), 4)
        target = round(entry * (1.02 if side == "BUY" else 0.98), 4)

    pool = []
    for i in range(1, len(bars)):
        prev_c = bars[i - 1]["close"]
        if prev_c <= 0:
            continue
        b = bars[i]
        pool.append((b["high"] / prev_c, b["low"] / prev_c, b["close"] / prev_c))

    rng = random.Random(seed)
    target_hits = stop_hits = open_close = 0
    r_outcomes = []
    risk = max(1e-6, abs(entry - stop))
    rr = abs(target - entry) / risk
    is_buy = (side == "BUY")

    for _ in range(replays):
        px = entry
        outcome = None
        for _step in range(bars_left):
            hr, lr, cr = pool[rng.randrange(len(pool))]
            hi, lo, px = px * hr, px * lr, px * cr
            if is_buy:
                if lo <= stop:
                    stop_hits += 1; r_outcomes.append(-1.0); outcome = "stop"; break
                if hi >= target:
                    target_hits += 1; r_outcomes.append(rr); outcome = "target"; break
            else:
                if hi >= stop:
                    stop_hits += 1; r_outcomes.append(-1.0); outcome = "stop"; break
                if lo <= target:
                    target_hits += 1; r_outcomes.append(rr); outcome = "target"; break
        if outcome is None:
            open_close += 1
            r_outcomes.append(((px - entry) if is_buy else (entry - px)) / risk)

    r_outcomes.sort()
    result = {
        "symbol": symbol, "side": side, "replays": replays, "bars_simulated": bars_left,
        "entry": entry, "stop_loss": stop, "take_profit": target,
        "target_first_pct": round((target_hits / replays) * 100, 1),
        "stop_first_pct": round((stop_hits / replays) * 100, 1),
        "open_at_close_pct": round((open_close / replays) * 100, 1),
        "expected_value_r": round(sum(r_outcomes) / len(r_outcomes), 3),
        "median_r": round(r_outcomes[len(r_outcomes) // 2], 3),
        "p05_r": round(r_outcomes[int(0.05 * len(r_outcomes))], 3),
        "p95_r": round(r_outcomes[int(0.95 * len(r_outcomes))], 3),
        "source": data["source"],
    }
    save_state("timemachine_result", result)
    return result
