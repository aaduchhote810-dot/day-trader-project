# Day Trader 11-Skill System (Live NSE India + US Stocks + 24/7 Crypto)

Pure Python 3.8+ (**zero `pip install`**, **no API key needed**) live market trading desk covering:
- **NSE India** (`.NS` stocks via live Yahoo Finance v8)
- **US Stocks** (NYSE/Nasdaq via live Yahoo Finance v8)
- **24/7 Crypto** (`BTCUSDT`, `ETHUSDT`, `SOLUSDT`, etc. via live **Binance public REST API** with Yahoo Finance fallback, fractional coin sizing, and 24/7 funding/macro alerts)

## Run Live Right Now
```bash
unzip day_trader_system.zip -d day_trader_system
cd day_trader_system

# Live 24/7 Crypto scan + 10,000 Monte Carlo replays (continuous 30s live loop):
python3 run_pipeline.py --market CRYPTO --symbol BTCUSDT --live --interval 30

# Live NSE India scan:
python3 run_pipeline.py --market NSE --symbol RELIANCE.NS --live --interval 30

# Live US Stocks scan:
python3 run_pipeline.py --market US --symbol TSLA --live --interval 30
```
*Paper trading is enabled by default (`"paper": true`). Not financial advice.*
