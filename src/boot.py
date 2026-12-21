"""boot.py — starts the Jerry desk with two live fixes, no edits to the other files.
(2026-12-17 fix-v2.0.1-v2.0.3: ESPN shield, NBA results fallback, /api/stuck diagnosis, result gap filler, one-game-per-write ingest — see the FIX v2.0.1 blocks.)
(2026-12-20 fix-v2.0.4-lock-fix: ESPN calls go to the working host first; no database write is held open across an ESPN call. Outage fix, freeze unchanged.)
(2026-12-21 fix-v2.1: owner-ordered batch ahead of the freeze — NHL props back on, consensus hit %, mismatch-type grading, NFL QB gate, sim gap = news check, lock tracer. See the FIX v2.1 block.)
1) NHL: MoneyPuck spells ice time 'icetime' in some CSVs and 'iceTime' in others -> both names always exist.
2) MLB: adds an MLB model to the hourly run (negative binomial on runs scored/allowed + starter FIP + home edge),
   priced against Pinnacle. Unvalidated, so calls are capped at Lean.
"""
import json, sqlite3, sys, runpy, traceback
from datetime import datetime, timezone, timedelta
import numpy as np
import pandas as pd
import requests
from scipy.stats import nbinom

# ---------- fix v2.0.1 (2026-12-17): ESPN shield
# Outage fix, not tuning (the v2.0 freeze stands). Since ~2026-12-13 ESPN answers the desk with HTTP 403 on
# NBA/NFL/NHL/soccer, which stopped NBA prop grading, roster/injury pulls and the soccer backfill.
# Every ESPN (and cdn.nba.com) request from any module now goes out with full browser headers, is paced
# (one ESPN call per ESPN_MIN_GAP_SEC), and on 403/429/5xx is retried with back-off, then on ESPN's
# second host (site.web.api.espn.com). Other hosts are untouched. ESPN_SHIELD=0 in Railway turns it off.
import os as _sh_os
import threading as _sh_thr
import time as _sh_time
import urllib.error as _sh_ue
import urllib.request as _sh_ur
from urllib.parse import urlsplit as _sh_split
import requests.sessions as _sh_rs

SHIELD_VER = "fix-v2.0.1-espn-shield-2026-12-17"
SHIELD_ON = _sh_os.environ.get("ESPN_SHIELD", "1") != "0"
_SH_GAP = float(_sh_os.environ.get("ESPN_MIN_GAP_SEC", "0.6"))
_SH_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) "
          "Chrome/131.0.0.0 Safari/537.36")
_SH_ALT = {"site.api.espn.com": "site.web.api.espn.com"}
_SH_RETRY = (403, 429, 500, 502, 503, 504)
# fix-v2.0.4: site.api.espn.com refused every call since 12-17 while site.web.api.espn.com answered, and the
# 2 s retry on the dead host made every ESPN call 2-3 s slower. ESPN_ALT_FIRST=0 in Railway restores the old order.
SHIELD_ALT_FIRST = _sh_os.environ.get("ESPN_ALT_FIRST", "1") != "0"
LOCKFIX_VER = "fix-v2.0.4-lock-fix-2026-12-20"
_SH = {"calls": 0, "ok": 0, "retried_ok": 0, "alt_host_ok": 0, "fail": 0, "codes": {}, "last_error": "", "last_ok": ""}
_SH_LOCK = _sh_thr.Lock()
_SH_LAST = [0.0]


def _sh_kind(url):
    try:
        h = (_sh_split(str(url)).hostname or "").lower()
    except Exception:                                                  # noqa: BLE001
        return None
    if h == "espn.com" or h.endswith(".espn.com"):
        return "espn"
    if h == "nba.com" or h.endswith(".nba.com"):
        return "nba"
    return None


def _sh_headers(kind):
    site = "https://www.espn.com" if kind == "espn" else "https://www.nba.com"
    return {"User-Agent": _SH_UA, "Accept": "application/json, text/plain, */*",
            "Accept-Language": "en-US,en;q=0.9", "Referer": site + "/", "Origin": site}


def _sh_merge(old, kind):
    new = _sh_headers(kind)
    low = {k.lower() for k in new}
    out = {k: v for k, v in (old or {}).items() if str(k).lower() not in low}
    out.update(new)
    return out


def _sh_pace(kind):
    if kind != "espn":
        return
    with _SH_LOCK:
        d = _SH_LAST[0] + _SH_GAP - _sh_time.monotonic()
        if d > 0:
            _sh_time.sleep(d)
        _SH_LAST[0] = _sh_time.monotonic()


_SH_STREAK = {"n": 0, "ts": 0.0}                                       # back-to-back full failures


def _sh_plan(url):
    """[(url, pause_before)]: same host now, same host after 2 s, then the alternate host (or a last try).
    After 3 full failures in a row (within 10 min) each host gets one quick try, so the loops don't stall."""
    h = _sh_split(str(url)).hostname or ""
    alt = _SH_ALT.get(h)
    if alt and SHIELD_ALT_FIRST:
        au = str(url).replace(f"//{h}", f"//{alt}", 1)
        if _SH_STREAK["n"] >= 3 and _sh_time.monotonic() - _SH_STREAK["ts"] < 600:
            return [(au, 0.0), (url, 0.0)]
        return [(au, 0.0), (au, 2.0), (url, 0.0)]
    if _SH_STREAK["n"] >= 3 and _sh_time.monotonic() - _SH_STREAK["ts"] < 600:
        return [(url, 0.0)] + ([(str(url).replace(f"//{h}", f"//{alt}", 1), 0.0)] if alt else [])
    plan = [(url, 0.0), (url, 2.0)]
    if alt:
        au = str(url).replace(f"//{h}", f"//{alt}", 1)
        plan += [(au, 0.0), (au, 4.0)]
    else:
        plan += [(url, 6.0)]
    return plan


def _sh_now():
    return datetime.now(UTC).isoformat(timespec="seconds")


def _sh_ok(i, alt):
    _SH_STREAK["n"] = 0
    _SH["ok"] += 1
    _SH["last_ok"] = _sh_now()
    if alt:
        _SH["alt_host_ok"] += 1
    elif i:
        _SH["retried_ok"] += 1


def _sh_failed():
    _SH["fail"] += 1
    _SH_STREAK["n"] += 1
    _SH_STREAK["ts"] = _sh_time.monotonic()


def _sh_bad(code, url):
    k = str(code)
    _SH["codes"][k] = _SH["codes"].get(k, 0) + 1
    _SH["last_error"] = f"{_sh_now()} {k} {str(url)[:90]}"


_sh_req0 = _sh_rs.Session.request


def _sh_request(self, method, url, *a, **k):
    kind = _sh_kind(url) if SHIELD_ON else None
    if not kind:
        return _sh_req0(self, method, url, *a, **k)
    k["headers"] = _sh_merge(k.get("headers"), kind)
    _SH["calls"] += 1
    plan = _sh_plan(url)
    r = None
    for i, (u, pause) in enumerate(plan):
        if pause:
            _sh_time.sleep(pause)
        _sh_pace(kind)
        try:
            r = _sh_req0(self, method, u, *a, **k)
        except Exception as e:                                         # noqa: BLE001
            _sh_bad(type(e).__name__, u)
            if i == len(plan) - 1:
                _sh_failed()
                raise
            continue
        if r.status_code not in _SH_RETRY:
            _sh_ok(i, u != url)
            return r
        _sh_bad(r.status_code, u)
    _sh_failed()
    return r


_sh_open0 = _sh_ur.urlopen


def _sh_urlopen(url, *a, **k):
    full = url.full_url if isinstance(url, _sh_ur.Request) else str(url)
    kind = _sh_kind(full) if SHIELD_ON else None
    if not kind:
        return _sh_open0(url, *a, **k)
    if isinstance(url, _sh_ur.Request):
        data, method, old = url.data, url.get_method(), dict(url.header_items())
    else:
        data, method, old = None, None, {}
    hdr = _sh_merge(old, kind)
    _SH["calls"] += 1
    plan = _sh_plan(full)
    for i, (u, pause) in enumerate(plan):
        if pause:
            _sh_time.sleep(pause)
        _sh_pace(kind)
        try:
            resp = _sh_open0(_sh_ur.Request(u, data=data, headers=hdr, method=method), *a, **k)
            _sh_ok(i, u != full)
            return resp
        except _sh_ue.HTTPError as e:
            _sh_bad(e.code, u)
            if e.code not in _SH_RETRY or i == len(plan) - 1:
                _sh_failed()
                raise
        except Exception as e:                                         # noqa: BLE001
            _sh_bad(type(e).__name__, u)
            if i == len(plan) - 1:
                _sh_failed()
                raise


if SHIELD_ON:
    _sh_rs.Session.request = _sh_request
    _sh_ur.urlopen = _sh_urlopen
print(f"[shield] {SHIELD_VER} {'on' if SHIELD_ON else 'OFF (ESPN_SHIELD=0)'}", flush=True)

UTC = timezone.utc

# ---------- fix 1: ice time column name
_read_csv = pd.read_csv
def _patched_read_csv(*a, **k):
    df = _read_csv(*a, **k)
    if isinstance(df, pd.DataFrame):
        c = set(df.columns)
        if "icetime" in c and "iceTime" not in c: df["iceTime"] = df["icetime"]
        elif "iceTime" in c and "icetime" not in c: df["icetime"] = df["iceTime"]
    return df
pd.read_csv = _patched_read_csv

# ---------- fix 2: MLB model
API = "https://statsapi.mlb.com/api/v1"
SHARP = ("pinnacle", "lowvig", "betonlineag")
R_DISP = 4.0          # negative binomial dispersion for MLB runs
STARTER_SHARE = 0.55  # share of innings a starter covers
HOME_EDGE = 1.02

def _get(path, **params):
    r = requests.get(f"{API}{path}", params=params, timeout=20); r.raise_for_status(); return r.json()

def _team_rates(season):
    js = _get("/standings", leagueId="103,104", season=season, standingsTypes="regularSeason")
    rows = {}
    for rec in js["records"]:
        for t in rec["teamRecords"]:
            gp = t.get("gamesPlayed") or (t["wins"] + t["losses"])
            rows[t["team"]["name"]] = (t["runsScored"] / gp, t["runsAllowed"] / gp)
    lg = float(np.mean([v[0] for v in rows.values()]))
    return {k: (v[0] / lg, v[1] / lg) for k, v in rows.items()}, lg

def _ip(s):
    s = str(s); w, _, f = s.partition("."); return int(w) + (int(f) if f else 0) / 3

def _fip(pid, season):
    js = _get(f"/people/{pid}/stats", stats="season", group="pitching", season=season)
    st = js["stats"][0]["splits"][0]["stat"]
    ip = _ip(st["inningsPitched"])
    raw = (13 * st["homeRuns"] + 3 * (st["baseOnBalls"] + st.get("hitByPitch", 0)) - 2 * st["strikeOuts"]) / max(ip, 1) + 3.10
    return raw, ip

def _schedule(day):
    js = _get("/schedule", sportId=1, date=day, hydrate="probablePitcher")
    return [g for d in js.get("dates", []) for g in d["games"]]

def _quotes(con, eid):
    """Find the desk's odds table by its columns and return latest sharp prices {(market,outcome): (line, decimal)}."""
    cands = []
    for (t,) in con.execute("select name from sqlite_master where type='table'"):
        cols = [c[1] for c in con.execute(f"pragma table_info('{t}')")]
        s = set(cols)
        if not ({"event_id", "market", "outcome", "book"} <= s): continue
        price = next((c for c in ("price", "odds", "decimal", "dec", "price_dec") if c in s), None)
        ts = next((c for c in ("ts", "t", "time", "fetched", "fetched_at", "pulled", "snap_ts", "created") if c in s), None)
        if not price: continue
        line = next((c for c in ("point", "line", "handicap") if c in s), None)
        rank = 0 if any(x in t.lower() for x in ("quote", "snap", "tape", "odds", "price")) else 1
        cands.append((rank, t, price, ts, line, "player" in s))
    if not cands:
        raise RuntimeError("no odds table found")
    cands.sort()
    _, t, price, ts, line, has_player = cands[0]
    for book in SHARP:
        q = f"select market, outcome, {line or 'null'} as line, {price} as price from {t} where event_id=? and book=?"
        if has_player: q += " and coalesce(player,'')=''"
        if ts: q += f" order by {ts} desc"
        out = {}
        for m, o, l, p in con.execute(q, (eid, book)):
            if (m, o) in out or p is None: continue
            p = float(p)
            if p > 20 or p < 0:  # american odds
                p = 1 + (p / 100 if p > 0 else 100 / -p)
            out[(m, o)] = (l, p)
        if out:
            return out, book
    return {}, None

def _pmf(mu):
    k = np.arange(0, 31); p = R_DISP / (R_DISP + mu)
    v = nbinom.pmf(k, R_DISP, p); return v / v.sum()

def _model(mu_h, mu_a):
    ph, pa = _pmf(mu_h), _pmf(mu_a)
    J = np.outer(ph, pa)  # J[h, a]
    diff = np.subtract.outer(np.arange(31), np.arange(31))
    tot = np.add.outer(np.arange(31), np.arange(31))
    return J, diff, tot

def _prob(J, mask_win, mask_push):
    w, push = J[mask_win].sum(), J[mask_push].sum()
    return w / max(1 - push, 1e-9)

POSTSEASON_RUN_FACTOR = 0.88   # postseason scoring runs roughly 10-12% below the regular season


def refresh_mlb(db_path):
    now = datetime.now(UTC)
    con = sqlite3.connect(db_path, timeout=60); con.row_factory = None
    con.execute("""create table if not exists model_probs(event_id text, market text, outcome text, player text, line real,
                   model_prob real, fair_prob real, edge real, call text, note text, ts text,
                   primary key(event_id, market, outcome, player))""")
    evs = []
    for eid, home, away, start in con.execute("select event_id, home, away, commence from events where sport='MLB'"):
        st = datetime.fromisoformat(start.replace("Z", "+00:00"))
        if now - timedelta(minutes=5) < st < now + timedelta(hours=36):
            evs.append((eid, home, away, st))
    if not evs:
        con.close(); return 0
    season = now.year
    rates, lg = _team_rates(season)
    games = []
    for d in {(e[3] - timedelta(hours=6)).strftime("%Y-%m-%d") for e in evs} | {e[3].strftime("%Y-%m-%d") for e in evs}:
        games += _schedule(d)
    n = 0
    for eid, home, away, st in evs:
        g = next((g for g in games if g["teams"]["home"]["team"]["name"] == home and g["teams"]["away"]["team"]["name"] == away
                  and abs(datetime.fromisoformat(g["gameDate"].replace("Z", "+00:00")) - st) < timedelta(hours=6)), None)
        sp = {}
        for side in ("home", "away"):
            pp = (g or {}).get("teams", {}).get(side, {}).get("probablePitcher")
            if pp:
                fip, ip = _fip(pp["id"], season)
                rel = fip / (lg * 0.92)
                w = ip / (ip + 60)  # shrink small samples toward average
                sp[side] = (pp.get("fullName", "?"), fip, w * rel + (1 - w) * 1.0)
            else:
                sp[side] = ("TBD", None, 1.0)
        oh, dh = rates.get(home, (1, 1)); oa, da = rates.get(away, (1, 1))
        def_h = STARTER_SHARE * sp["home"][2] + (1 - STARTER_SHARE) * dh
        def_a = STARTER_SHARE * sp["away"][2] + (1 - STARTER_SHARE) * da
        mu_h = lg * oh * def_a * HOME_EDGE
        mu_a = lg * oa * def_h / HOME_EDGE
        # October: aces start, bullpens are shortened and deployed aggressively, and run
        # scoring drops. A transparent prior, not a fitted coefficient — logged in detail.
        post = st.month >= 10
        if post:
            mu_h *= POSTSEASON_RUN_FACTOR; mu_a *= POSTSEASON_RUN_FACTOR
        J, diff, tot = _model(mu_h, mu_a)
        tie = J[diff == 0].sum()
        p_home = J[diff > 0].sum() + tie * 0.52
        q, book = _quotes(con, eid)
        if not q:
            continue
        _jr = sys.modules.get("jerry_reason")
        try:
            if _jr:
                _tl = next((v[0] for (m, o), v in q.items() if m == "totals"), None)
                _sl = q.get(("spreads", home), (None, None))[0]
                _jr.record_numbers(con, event_id=eid, sport="MLB", home=home, away=away, commence=st.isoformat(),
                                   margin=mu_h - mu_a, total=mu_h + mu_a, p_home=p_home,
                                   mkt_margin=None, mkt_total=None if _tl is None else float(_tl),
                                   checks={"starters_known": sp["home"][0] != "TBD" and sp["away"][0] != "TBD"},
                                   detail=f"runs {away} {mu_a:.2f} / {home} {mu_h:.2f}; {'postseason x%.2f; ' % POSTSEASON_RUN_FACTOR if post else ''}"
                                          f"SP {sp['away'][0]} @ {sp['home'][0]}")
        except Exception:
            pass
        def _sp(side):
            name, fip, _ = sp[side]
            return f"{name} ({'n/a' if fip is None else f'{fip:.2f}'} FIP)"
        sp_txt = f"SP {_sp('away')} @ {_sp('home')}"
        base = f"model runs {away} {mu_a:.2f} / {home} {mu_h:.2f}; {sp_txt}; vs {book}; MLB model unvalidated, capped at Lean"
        rows = []
        _jr = sys.modules.get("jerry_reason")
        for market in ("h2h", "spreads", "totals"):
            outs = [(o, v) for (m, o), v in q.items() if m == market]
            if len(outs) != 2: continue
            # power de-vig (falls back to proportional if the module is missing)
            _pf = _jr.power_devig([v[1] for _, v in outs]) if _jr else None
            inv = sum(1 / v[1] for _, v in outs)
            calc = []
            for idx, (o, (line, price)) in enumerate(outs):
                fair = _pf[idx] if _pf else (1 / price) / inv
                if market == "h2h":
                    mp = p_home if o == home else 1 - p_home
                elif market == "spreads":
                    L = float(line)
                    d = diff if o == home else -diff
                    mp = _prob(J, d + L > 0, d + L == 0)
                else:
                    L = float(line)
                    mp = _prob(J, tot > L, tot == L) if o == "Over" else _prob(J, tot < L, tot == L)
                calc.append((o, line, mp, fair, mp - fair))
            best = max(calc, key=lambda r: r[4])
            for o, line, mp, fair, edge in calc:
                reasoning = None
                if o == best[0]:
                    # totals get a real error band (Poisson sd of the run total); sides stay at the old edge rule
                    if market == "totals" and _jr and line is not None:
                        _band = math.sqrt(max(mu_h + mu_a, 1.0))
                        _ratio = _jr.edge_ratio((mu_h + mu_a) - float(line), _band)
                        _tag, _stk, _ = _jr.size_from_ratio(_ratio, edge, cap_lean=True)
                        call = f"{_tag} {o}" if _tag != "Sit" else "Sit"
                        _comp = {"mu": round(mu_h + mu_a, 3), "sd": round(_band, 3), "model_number": round(mu_h + mu_a, 3),
                                 "market_number": float(line), "runs_home": round(mu_h, 3), "runs_away": round(mu_a, 3)}
                        reasoning = _jr.render_reasoning(market="totals", player="", selection=o, line=float(line),
                                                         model_prob=float(mp), fair_prob=float(fair), components=_comp,
                                                         opponent="", status="", n_games=None, sport="MLB")
                        reasoning += f" Starters: {sp_txt}. The MLB model is unvalidated with no graded history."
                    else:
                        call = f"Lean {o}" if edge >= 0.02 else "Sit"
                        if _jr:
                            reasoning = (f"Negative-binomial runs model: {away} {mu_a:.2f}, {home} {mu_h:.2f} from season run rates, "
                                         f"starter FIP ({sp_txt}) and home edge. Makes {o} {mp:.0%} versus {fair:.0%} at fair. "
                                         f"No backtest and no graded history — colour at most. "
                                         f"Falsifier: the other side scores first and leads after five innings.")
                else:
                    call = "see other row"
                note = base + (f"; total {mu_h+mu_a:.1f} vs {line}" if market == "totals" else "")
                flag = plain = None
                if _jr and call.startswith(("Lean", "Play")):
                    try:
                        call, reasoning, _sg = _jr.sharp_gate(con, eid, market, call, "", reasoning or "")
                        flag = _sg.get("label") if _sg else None
                        call, plain = _jr.finalize_call(con, eid, market, call, "", float(mp), float(fair),
                                                        None if line is None else float(line), o)
                    except Exception:
                        pass
                rows.append((eid, market, o, "", None if line is None else float(line), float(mp), float(fair), float(edge), call, note, now.isoformat(), reasoning, flag, plain))
        # name the columns: the desk now carries a 12th column (reasoning) and a positional insert would fail
        try:
            cols = {r[1] for r in con.execute("pragma table_info(model_probs)")}
            if "reasoning" not in cols:
                con.execute("alter table model_probs add column reasoning text")
            if "flag" not in cols:
                con.execute("alter table model_probs add column flag text")
            if "plain" not in cols:
                con.execute("alter table model_probs add column plain text")
        except sqlite3.Error:
            pass
        con.executemany("""insert or replace into model_probs(event_id,market,outcome,player,line,model_prob,fair_prob,edge,call,note,ts,reasoning,flag,plain)
                           values(?,?,?,?,?,?,?,?,?,?,?,?,?,?)""", rows)
        con.commit(); n += len(rows)
    con.close()
    return n

import os
import math

# ---------- modules the desk and the live models now import.
# Embedded here rather than shipped as separate files so the Dockerfile's COPY
# line never has to change: they are registered in sys.modules before jerry_live
# or jerry_desk are loaded, so "import jerry_reason" resolves to this code.
import types as _types

_REASON_SRC = r'''"""
jerry_reason.py — the decision and reasoning layer.

Everything here is about turning a raw model number into a sized, auditable pick.
Nothing in this file predicts anything; it decides what a prediction is worth and
records why, in fields rather than prose, so the reasoning can be graded later.

Four jobs:
  1. De-vig properly (power method) instead of proportionally.
  2. Size an edge against the model's own error band, not against zero.
  3. Measure CLV in probability space so line moves stop being discarded.
  4. Attach evidence class, correlation group, falsifier and steelman to every pick.
"""
from __future__ import annotations

import json
import math
import sqlite3
from datetime import datetime, timezone
from collections import defaultdict

SQRT_2PI = math.sqrt(2 * math.pi)

# ---------------------------------------------------------------- de-vigging

def power_devig(prices, tol=1e-9, max_iter=80):
    """De-vig a set of decimal prices by the power method.

    Proportional de-vig (p_i / sum p) assumes the bookmaker's margin is spread
    evenly across outcomes. It is not: margin is concentrated on longshots. That
    bias makes every long price look like value, which is exactly how a 4.60
    anytime-TD quote gets scored +7.9% EV when it is roughly fair.

    The power method solves for k in sum(p_i ** k) == 1, which takes more margin
    out of the longshots than the favourites. Reduces to proportional when the
    book is balanced, so it is safe to use everywhere.
    """
    raw = [1.0 / p for p in prices if p and p > 1.0]
    if len(raw) < 2:
        return None
    if abs(sum(raw) - 1.0) < tol:
        return list(raw)
    lo, hi = 0.2, 3.0
    for _ in range(max_iter):
        k = (lo + hi) / 2
        s = sum(r ** k for r in raw)
        if abs(s - 1.0) < tol:
            break
        if s > 1.0:
            lo = k
        else:
            hi = k
    k = (lo + hi) / 2
    out = [r ** k for r in raw]
    tot = sum(out)
    return [o / tot for o in out]


def fair_two_way_power(price_a, price_b):
    """Fair probability of the first outcome, power-de-vigged. Drop-in for fair_two_way."""
    f = power_devig([price_a, price_b])
    if not f:
        return None
    return f[0]


def strip_single_side_vig(price, half_vig=0.022):
    """Approximate fair probability when only one side of a market is visible."""
    if not price or price <= 1.0:
        return None
    return (1.0 / price) / (1.0 + half_vig)


# ------------------------------------------------------- CLV in probability space

# Probability change per one unit of line movement, used when the model's own sd
# is unavailable. Derived from typical NFL distributions.
LINE_SLOPE = {"totals": 0.016, "spreads": 0.028, "h2h": 0.0}

# Which way a unit of line movement pushes the probability of each side winning.
#   +1 : a HIGHER line makes this selection MORE likely (spread handicaps, Under)
#   -1 : a HIGHER line makes this selection LESS likely (Over, Yes)
def _line_sign(market, selection):
    sel = (selection or "").strip().lower()
    if market == "spreads":
        return +1
    if sel in ("under", "no"):
        return +1
    if sel in ("over", "yes"):
        return -1
    return 0


def slope_for(market, sd=None, mu=None, line=None):
    """d(probability)/d(line). Uses the model's own sd when we stored one."""
    if sd and sd > 0:
        # density of the projection at the line: the local exchange rate between
        # points of line and points of probability
        if mu is not None and line is not None:
            z = (float(line) - float(mu)) / sd
            return math.exp(-0.5 * z * z) / (sd * SQRT_2PI)
        return 1.0 / (sd * SQRT_2PI)
    if market.startswith("player_"):
        return 0.045
    return LINE_SLOPE.get(market, 0.02)


# 2026-11-12: count markets move by whole events, so a moved line is translated with a Poisson
# model fitted to the sharp close itself (one parameter, solved from the closing fair price).
POISSON_PROPS = {"player_rebounds", "player_assists", "player_threes", "player_blocks", "player_steals",
                 "player_shots_on_goal", "player_goals", "player_receptions", "player_pass_tds",
                 "player_shots_on_target", "player_shots", "player_power_play_points", "player_blocked_shots"}


def _pois_side(lam, line, over):
    """P(side wins | no push) for a Poisson count against a half or whole line."""
    k_max = int(math.floor(line))
    p, cdf = math.exp(-lam), 0.0
    for k in range(0, k_max + 1):
        if k > 0:
            p *= lam / k
        cdf += p
    p_eq = p if abs(line - k_max) < 1e-9 else 0.0
    p_under = cdf - p_eq
    p_over = max(1.0 - cdf, 0.0)
    den = p_over + p_under
    if den <= 0:
        return None
    return (p_over if over else p_under) / den


def poisson_translate(p_close, close_line, bet_line, over):
    """Fair probability of the bet's side at bet_line, given the sharp fair p_close at close_line."""
    try:
        lo, hi = 1e-3, 80.0
        for _ in range(80):
            mid = (lo + hi) / 2
            po = _pois_side(mid, float(close_line), True)
            if po is None:
                return None
            target = p_close if over else 1.0 - p_close
            if po < target:
                lo = mid
            else:
                hi = mid
        return _pois_side((lo + hi) / 2, float(bet_line), over)
    except Exception:
        return None


def _poisson_market(market, close_line):
    m = str(market)
    if m in POISSON_PROPS:
        return True
    if m.startswith("player_") and close_line is not None and float(close_line) <= 3.5:
        return True        # low-count props (NHL points, anytime-style lines)
    return m == "totals" and close_line is not None and float(close_line) < 15   # hockey and soccer totals


def clv_pp(bet_line, bet_price, close_line, close_price, market, selection,
           sd=None, mu=None, close_fair=None):
    """Closing line value in probability points, valid across line movement.

    The old rule only recorded CLV when close_line == bet_line, which threw away
    every bet whose number moved — i.e. precisely the bets carrying information.
    Here the closing price is translated back to the line actually bet, so a bet
    taken at -3.5 and closing at -4.5 scores the move it earned.

    Positive = the market moved toward you.
    """
    if not bet_price or bet_price <= 1.0:
        return None
    # The price you actually got is the price you pay: no vig to strip from your own ticket.
    # (Stripping 2.2% here inflated every CLV by ~1.0-1.2pp; fixed 2026-10-26.)
    p_bet = 1.0 / float(bet_price)
    p_close = close_fair if close_fair is not None else strip_single_side_vig(close_price)
    if p_bet is None or p_close is None:
        return None
    if bet_line is not None and close_line is not None:
        # 2026-11-12: translate FROM the close line TO the bet line. The sign was inverted before
        # (d = close - bet), so a bet at -3.5 closing -4.5 scored as a LOSS of value instead of a gain.
        d = float(bet_line) - float(close_line)
        if abs(d) > 1e-9:
            sel = (selection or "").strip().lower()
            if sel in ("over", "under") and not (sd and sd > 0) and _poisson_market(market, close_line):
                pt = poisson_translate(p_close, close_line, bet_line, sel == "over")
                if pt is None:
                    return None
                return round((min(max(pt, 0.001), 0.999) - p_bet) * 100, 2)
            if str(market).startswith("player_") and not (sd and sd > 0):
                # rules v2: one flat slope is wrong for every prop market (rebounds ~0.13/unit, yards
                # ~0.016/unit). Until per-market slopes are fitted from the tape, a moved prop line
                # has no CLV rather than a wrong one.
                return None
            sign = _line_sign(market, selection)
            if sign == 0:
                return None          # cannot translate: unknown market geometry
            p_close = p_close + sign * slope_for(market, sd, mu, bet_line) * d
            p_close = min(max(p_close, 0.001), 0.999)
    return round((p_close - p_bet) * 100, 2)


# ------------------------------------------------- sizing against the error band

# Fallback dispersion of the model's own prediction, in the units of the market,
# used until the ledger has enough graded rows to measure it directly.
DEFAULT_MODEL_MAE = {"totals": 9.1, "spreads": 9.5, "h2h": 0.0}


def measure_model_error(con, sport, market, min_n=25):
    """Mean absolute error of the model's own number vs the realised result.

    Returns None until there is enough history, so callers fall back to the
    defaults rather than trusting a two-row estimate.
    """
    try:
        rows = con.execute(
            """select b.line, b.home_score, b.away_score, b.comp_json
                 from bets b
                where b.paper=1 and b.sport=? and b.market=?
                  and b.result in ('W','L','P')
                  and b.home_score is not null and b.away_score is not null""",
            (sport, market)).fetchall()
    except sqlite3.Error:
        return None
    errs = []
    for r in rows:
        try:
            comp = json.loads(r["comp_json"] or "{}")
        except Exception:
            comp = {}
        proj = comp.get("model_number")
        if proj is None:
            continue
        if market == "totals":
            actual = float(r["home_score"]) + float(r["away_score"])
        elif market == "spreads":
            actual = float(r["home_score"]) - float(r["away_score"])
        else:
            continue
        errs.append(abs(float(proj) - actual))
    if len(errs) < min_n:
        return None
    return sum(errs) / len(errs)


def edge_ratio(disagreement, model_mae):
    """How large the model's disagreement is relative to how wrong the model usually is.

    A 2.9 point total disagreement against a 9.1 point MAE is 0.32 — noise. This
    single number is what should drive sizing; raw edge in probability points
    hides the model's own dispersion and makes noise look like signal.
    """
    if not model_mae or model_mae <= 0:
        return None
    return abs(float(disagreement)) / float(model_mae)


# Ratio thresholds. Deliberately strict: below 0.75 the model and the market are
# not meaningfully apart, whatever the probability edge says.
RATIO_SIT, RATIO_LEAN, RATIO_PLAY = 0.75, 1.00, 1.50


def size_from_ratio(ratio, prob_edge, cap_lean=False):
    """Returns (tag, stake_units, why). Stake is the honest output, tag is the label."""
    if ratio is None:
        # no error band available: fall back to probability edge, capped at Lean
        tag = "Lean" if abs(prob_edge) >= 0.03 else "Sit"
        return (tag, 0.5 if tag == "Lean" else 0.0,
                "no measured error band for this market — capped at Lean")
    if ratio < RATIO_SIT:
        return ("Sit", 0.0,
                f"disagreement is {ratio:.2f} of the model's own average error — "
                f"model and market are effectively tied")
    if ratio < RATIO_LEAN:
        return ("Lean", 0.25,
                f"disagreement is {ratio:.2f} error bands — real but small")
    if ratio < RATIO_PLAY or cap_lean:
        return ("Lean", 0.5,
                f"disagreement is {ratio:.2f} error bands")
    return ("Play", 1.0,
            f"disagreement is {ratio:.2f} error bands — past the point where the "
            f"model's typical error explains it")


# ---------------------------------------------------------- evidence classes

EVIDENCE = {
    "price":  "soft-book price vs sharp fair — no prediction required",
    "model":  "model disagreement with the market — requires the model to be right",
    "hybrid": "model and price edge agree independently",
}


def evidence_record(con, sport, market_family, kind):
    """Live track record for this evidence class, so a pick carries its own warning."""
    try:
        rows = con.execute(
            "select clv_pp, result, pnl, stake from bets where paper=1 and sport=?",
            (sport,)).fetchall()
    except sqlite3.Error:
        return None
    clv = [r["clv_pp"] for r in rows if r["clv_pp"] is not None]
    done = [r for r in rows if r["result"] in ("W", "L", "P")]
    if not clv and not done:
        return None
    beat = sum(1 for c in clv if c > 0) / len(clv) if clv else None
    units = sum((r["pnl"] or 0) for r in done)
    return {
        "n": len(rows),
        "beat_close_pct": round(beat, 3) if beat is not None else None,
        "clv_pp_avg": round(sum(clv) / len(clv), 2) if clv else None,
        "graded": len(done),
        "units": round(units, 2),
        "kind": kind,
        "what_it_means": EVIDENCE.get(kind, ""),
    }


# ---------------------------------------------------- correlation and exposure

def correlation_group(sport, event_id, market, selection, player=""):
    """Legs that win and lose together share a group key.

    A receiver's yardage Over and his game's Over are one bet wearing two hats.
    Flat per-leg staking treats them as independent and silently doubles exposure.
    """
    sel = (selection or "").strip().lower()
    direction = "up" if sel in ("over", "yes") else "down" if sel in ("under", "no") else sel
    if market.startswith("player_") or market == "totals":
        return f"{sport}:{event_id}:scoring:{direction}"
    return f"{sport}:{event_id}:{market}"


MAX_UNITS_PER_GAME = 0.5   # per-game exposure cap (2026-10-26; was 1.5)
CORRELATION_HAIRCUT = 0.6     # applied to every leg after the first in a group


def apply_correlation_caps(picks):
    """Scale stakes down so correlated legs cannot quietly become one oversized bet.

    Mutates and returns the picks, each gaining `stake_final` and `corr_note`.
    """
    by_group = defaultdict(list)
    for p in picks:
        by_group[p["corr_group"]].append(p)
    for group, legs in by_group.items():
        legs.sort(key=lambda x: -(x.get("ratio") or 0))
        for i, leg in enumerate(legs):
            if i == 0:
                leg["stake_final"] = leg["stake"]
                leg["corr_note"] = ""
            else:
                leg["stake_final"] = round(leg["stake"] * CORRELATION_HAIRCUT, 3)
                leg["corr_note"] = (f"correlated with {legs[0]['label']} — "
                                    f"stake cut {int((1-CORRELATION_HAIRCUT)*100)}%")
    by_game = defaultdict(list)
    for p in picks:
        by_game[(p["sport"], p["event_id"])].append(p)
    for (sport, eid), legs in by_game.items():
        total = sum(l.get("stake_final", l["stake"]) for l in legs)
        if total > MAX_UNITS_PER_GAME and total > 0:
            scale = MAX_UNITS_PER_GAME / total
            for l in legs:
                l["stake_final"] = round(l.get("stake_final", l["stake"]) * scale, 3)
                l["corr_note"] = (l.get("corr_note") or "") + \
                    f" | game exposure capped at {MAX_UNITS_PER_GAME}u"
    return picks


# ----------------------------------------------- what the model cannot see

BLIND_SPOTS = {
    "totals": ["starting-QB change", "weather and wind", "pace and pass-rate shifts",
               "red-zone personnel", "coaching tendency with a lead"],
    "spreads": ["starting-QB change", "offensive-line injuries", "motivation and rest",
                "weather"],
    "player_receptions": ["target redistribution after an injury", "snap share",
                          "route participation", "shadow coverage"],
    "player_reception_yds": ["target redistribution after an injury", "air-yards role",
                             "shadow coverage", "game script"],
    "player_rush_yds": ["game script and lead protection", "goal-line committee",
                        "offensive-line injuries"],
    "player_pass_yds": ["game script", "pass rate over expectation", "pressure rate"],
    "player_anytime_td": ["red-zone role", "goal-line committee", "depth-chart position"],
}


SPORT_BLIND_SPOTS = {
    ("NHL", "totals"): ["confirmed starting goalies", "back-to-back fatigue", "line changes and scratches"],
    ("NHL", "h2h"): ["confirmed starting goalies", "back-to-back fatigue", "line changes and scratches"],
    ("NHL", "spreads"): ["confirmed starting goalies", "empty-net tendencies", "back-to-back fatigue"],
    ("MLB", "totals"): ["bullpen availability", "lineups and platoon splits", "weather and park", "postseason run environment"],
    ("MLB", "spreads"): ["bullpen availability", "lineups", "postseason run environment"],
    ("MLB", "h2h"): ["bullpen availability", "lineups", "postseason run environment"],
    ("NBA", "totals"): ["rest and back-to-backs", "late scratches", "pace changes"],
    ("NBA", "spreads"): ["rest and back-to-backs", "late scratches", "minutes restrictions"],
    ("NBA", "h2h"): ["rest and back-to-backs", "late scratches", "minutes restrictions"],
}
EXTREME_TOTAL = {"NFL": (40, 52), "NBA": (212, 245), "NHL": (5.5, 6.5), "MLB": (6.5, 10.0)}


def steelman(market, model_number, market_number, selection, extra=None):
    """Why the market may be right. Written before the pick is taken, not after.

    The market number is set by people who can see everything in BLIND_SPOTS and
    the model cannot. Stating that explicitly is the only reliable guard against
    writing a confident story around a number the model produced by itself.
    """
    blind = BLIND_SPOTS.get(market, ["information the model does not ingest"])
    bits = [f"The market is at {market_number}; the model is at {model_number}."]
    bits.append("A sharp book setting that number can see " + ", ".join(blind[:3]) +
                " — none of which is an input to this model.")
    if market == "totals" and market_number is not None:
        try:
            mn = float(market_number)
            if mn >= 52:
                bits.append("This total is already near the top of the league's range, "
                            "so the model is claiming the market under-reacted on a "
                            "number it has already pushed to an extreme.")
            if mn <= 40:
                bits.append("This total is already near the bottom of the range, so the "
                            "model is claiming further room in a direction the market "
                            "has already taken a long way.")
        except (TypeError, ValueError):
            pass
    if extra:
        bits.append(extra)
    return " ".join(bits)


# --------------------------------------------------------------- falsifiers

def falsifier(market, selection, line, model_number=None, player=""):
    """One observable that, if seen, means this pick was wrong for the reason given.

    Recorded at pick time and graded afterwards. This is what separates 'right for
    the right reason' from 'right by luck', and it makes the reasoning layer itself
    measurable rather than decorative.
    """
    sel = (selection or "").strip().lower()
    if market == "totals":
        if sel == "over":
            return ("Either team leads by 14+ at halftime, or combined first-half "
                    "points are under 40% of the line.")
        return ("Combined first-half points exceed 55% of the line, or both teams "
                "score on their opening two drives.")
    if market == "spreads":
        return (f"The {selection} side trails by more than {abs(float(line or 0)) + 7:.0f} "
                f"at any point, or loses the turnover margin by 2+.")
    if market == "player_anytime_td":
        who = player or "the player"
        if sel == "yes":
            return f"{who} has fewer than two touches inside the 20 by halftime."
        return f"{who} scores."
    if market.startswith("player_"):
        who = player or "the player"
        if sel in ("over", "yes"):
            return (f"{who} is under 50% of his usual snap share, or has fewer than "
                    f"3 touches/targets by halftime.")
        return (f"{who} exceeds his usual snap share and clears the line before the "
                f"fourth quarter.")
    return "The stated mechanism does not appear in the box score."


def grade_falsifier(fired, result):
    """Classify the pick after the fact: was it right for the stated reason?"""
    if result not in ("W", "L", "P"):
        return None
    if result == "P":
        return "push"
    if result == "W":
        return "right_for_the_reason" if not fired else "right_by_luck"
    return "wrong_as_predicted" if fired else "wrong_for_another_reason"


# ----------------------------------------------------------- language control

# Fixed vocabulary per probability band. Intensifiers are banned outright: a 56%
# call and a 70% call must not be describable with the same words, and no pick
# should ever be called the best, biggest or cleanest anything.
BANNED_WORDS = ("best", "biggest", "cleanest", "huge", "massive", "lock", "smash",
                "hammer", "free money", "can't lose", "slam", "max")

def language_band(prob):
    if prob is None:
        return "unquantified"
    p = abs(float(prob))
    if p < 0.52:
        return "a coin flip"
    if p < 0.55:
        return "a slight lean"
    if p < 0.58:
        return "a modest edge"
    if p < 0.62:
        return "a clear edge"
    return "a large edge (verify before trusting)"


def check_language(text):
    """Returns the banned words found. Used to gate written output."""
    low = (text or "").lower()
    return [w for w in BANNED_WORDS if w in low]


# ------------------------------------------------------------ pick assembly

def build_pick(con, *, sport, event_id, market, selection, player="", line=None,
               price=None, book="", model_prob=None, fair_prob=None,
               model_number=None, market_number=None, components=None,
               kind="model", cap_lean=False, label=""):
    """Assemble one pick as structured fields. Prose is generated from this, never
    the other way round, so what is written can always be checked against what was
    computed."""
    components = dict(components or {})
    disagreement = None
    if model_number is not None and market_number is not None:
        disagreement = float(model_number) - float(market_number)

    mae = measure_model_error(con, sport, market) or DEFAULT_MODEL_MAE.get(market)
    ratio = edge_ratio(disagreement, mae) if disagreement is not None else None
    prob_edge = (model_prob - fair_prob) if (model_prob is not None and fair_prob is not None) else 0.0

    if kind == "price":
        # a price edge needs no model to be right, so it is not sized off the error band
        tag, stake, why = ("Play", 1.0, "soft-book price beats sharp fair — no prediction required")
    else:
        tag, stake, why = size_from_ratio(ratio, prob_edge, cap_lean=cap_lean)

    rec = {
        "sport": sport, "event_id": event_id, "market": market, "selection": selection,
        "player": player, "line": line, "price": price, "book": book,
        "label": label or f"{player or selection} {line if line is not None else ''}".strip(),
        "model_prob": model_prob, "fair_prob": fair_prob, "prob_edge": round(prob_edge, 4),
        "model_number": model_number, "market_number": market_number,
        "disagreement": None if disagreement is None else round(disagreement, 2),
        "model_mae": mae, "ratio": None if ratio is None else round(ratio, 2),
        "tag": tag, "stake": stake, "sizing_reason": why,
        "evidence_kind": kind,
        "evidence_record": evidence_record(con, sport, market, kind),
        "corr_group": correlation_group(sport, event_id, market, selection, player),
        "steelman": steelman(market, model_number, market_number, selection),
        "falsifier": falsifier(market, selection, line, model_number, player),
        "blind_spots": BLIND_SPOTS.get(market, []),
        "confidence_language": language_band(model_prob),
        "components": components,
    }
    return rec


def picks_to_json(picks):
    return json.dumps(picks, default=str, indent=2)

# ----------------------------------------------------------- reasoning text

_STAT_WORD = {
    "player_pass_yds": "passing yards", "player_rush_yds": "rushing yards",
    "player_reception_yds": "receiving yards", "player_receptions": "receptions",
    "player_anytime_td": "an anytime touchdown", "player_pass_tds": "passing touchdowns",
}


def render_reasoning(*, market, player, selection, line, model_prob, fair_prob,
                     components, opponent="", status="", n_games=None, sport="NFL"):
    """One paragraph, generated from the fields, explaining why the pick exists.

    This is the prose layer of the reasoning rules: it says what the model
    computed, how large the disagreement is against the model's own dispersion,
    what the market can see that the model cannot, and what would falsify it.
    It contains no causal story about why the model is right, and it never uses
    a superlative, because neither is evidence.
    """
    c = dict(components or {})
    sel = (selection or "").strip()
    mu, sd = c.get("mu", c.get("model_number")), c.get("sd")
    mkt = c.get("market_number", line)
    try:
        disagreement = float(mu) - float(mkt)
    except (TypeError, ValueError):
        disagreement = None
    band = sd if (sd and sd > 0) else DEFAULT_MODEL_MAE.get(market)
    ratio = edge_ratio(disagreement, band) if (disagreement is not None and band) else None
    pe = (model_prob - fair_prob) if (model_prob is not None and fair_prob is not None) else None
    who = player or sel
    games = n_games or c.get("games")
    opp_f = c.get("opp_factor")
    out = []

    # 1. what was computed
    if market.startswith("player_anytime_td"):
        touches = c.get("touches"); prior = c.get("td_prior")
        out.append(f"{who} projects {float(mu):.2f} touchdowns per game over his last {games} "
                   f"games on about {touches:.0f} touches a week" + (f", shrunk toward a role prior of {prior:.2f}" if prior is not None else "")
                   + f". That is {float(model_prob):.0%} to score versus a de-vigged market of {float(fair_prob):.0%}.")
    elif market.startswith("player_"):
        word = _STAT_WORD.get(market, market.replace("player_", "").replace("_", " "))
        out.append(f"{who} projects {float(mu):.1f} {word} against a line of {mkt} — a recency-weighted average of his "
                   f"last {games} games" + (f" scaled by a {opp_f:.2f} opponent factor" if opp_f and abs(opp_f - 1) > 0.015 else "")
                   + f". The model makes the {sel} {float(model_prob):.0%} after anchoring, versus {float(fair_prob):.0%} at fair.")
        vol, eff, dp, wp = c.get("volume") or {}, c.get("efficiency") or {}, c.get("decomp_proj"), c.get("whole_stat_proj")
        stat = c.get("stat", "")
        if dp is not None and wp is not None:
            if stat in ("receiving_yards", "receptions"):
                vtxt = f"{vol.get('targets', 0):.1f} targets"; etxt = (f"{eff.get('ypt', 0):.1f} yards per target" if stat == "receiving_yards"
                                                                        else f"a {eff.get('catch', 0):.0%} catch rate")
            elif stat == "rushing_yards":
                vtxt = f"{vol.get('carries', 0):.1f} carries"; etxt = f"{eff.get('ypc', 0):.1f} yards per carry"
            elif stat == "passing_yards":
                vtxt = f"{vol.get('attempts', 0):.1f} attempts"; etxt = f"{eff.get('ypa', 0):.1f} yards per attempt"
            else:
                vtxt = etxt = ""
            if vtxt:
                out.append(f"Decomposed: {vtxt} at {etxt} (shrunk toward the position average) gives {float(dp):.1f}; "
                           f"the whole-stat average gives {float(wp):.1f}; the projection is the blend.")
                if abs(float(dp) - float(wp)) > 0.25 * max(abs(float(wp)), 1.0):
                    out.append("The two halves disagree by a wide margin, which usually means recent volume and recent "
                               "efficiency are telling different stories — a reason to trust this projection less, not more.")
    elif market == "totals":
        src = ("expected goals" if "xg_home" in c else "run rates and starter FIP" if "runs_home" in c
               else "team ratings and pace" if "games_h" in c else "both teams' season EPA per play shrunk toward average, with rest")
        out.append(f"The model's total is {float(mu):.1f} against a market of {mkt}, from {src}. "
                   f"It makes the {sel} {float(model_prob):.0%} versus {float(fair_prob):.0%} at fair.")
        it, idet = c.get("injury_total_adj"), c.get("injury_detail")
        if it:
            out.append(f"Includes an injury adjustment of {float(it):+.1f} to the total ({idet}).")
    elif market == "spreads":
        out.append(f"The model's margin is {float(mu):+.1f} against a line of {float(mkt):+.1f}, from EPA per play and rest. "
                   f"It makes {who} covering {float(model_prob):.0%} versus {float(fair_prob):.0%} at fair.")
        ia, idet = c.get("injury_margin_adj"), c.get("injury_detail")
        if ia:
            out.append(f"That margin already includes an injury adjustment of {float(ia):+.1f} points ({idet}) — a transparent "
                       f"prior, not a fitted coefficient, applied because the regression itself has no injury input.")
    else:
        out.append(f"Model {float(model_prob):.0%} versus fair {float(fair_prob):.0%}.")

    # 2. how big that actually is
    if ratio is not None:
        if ratio < RATIO_SIT:
            out.append(f"The disagreement is {ratio:.2f} of the projection's own error band, which is inside normal noise — "
                       f"the model and the market are effectively tied, and this is a Sit regardless of the {pe*100:+.1f}-point probability edge."
                       if pe is not None else
                       f"The disagreement is {ratio:.2f} of the projection's own error band — inside normal noise, so a Sit.")
        elif ratio < RATIO_LEAN:
            out.append(f"The disagreement is {ratio:.2f} error bands: real but small, which caps this at a quarter-unit Lean.")
        elif ratio < RATIO_PLAY:
            out.append(f"The disagreement is {ratio:.2f} error bands — larger than the model's typical miss, a half-unit Lean.")
        else:
            out.append(f"The disagreement is {ratio:.2f} error bands, past the point where the model's usual error explains it.")

    # 3. what the market can see that the model cannot
    blind = SPORT_BLIND_SPOTS.get((sport, market)) or BLIND_SPOTS.get(market, [])
    if blind:
        out.append("The number on the other side was set by a book that can see " + ", ".join(blind[:3]) +
                   " — none of which this model ingests" + (f", and {who} is listed Questionable" if status == "Q" else "") + ".")
    if market == "totals" and mkt is not None and sport in EXTREME_TOTAL:
        lo, hi = EXTREME_TOTAL[sport]
        try:
            m = float(mkt)
            if m >= hi and sel == "Over":
                out.append("This total already sits near the top of the league's range, so the model is claiming the market under-reacted on a number it has already pushed to an extreme.")
            elif m <= lo and sel == "Under":
                out.append("This total already sits near the bottom of the range, so the model is claiming further room in a direction the market has already taken a long way.")
        except (TypeError, ValueError):
            pass

    # 4. what would prove it wrong
    out.append("Falsifier: " + falsifier(market, sel, line, mu, player))
    text = " ".join(out)
    bad = check_language(text)
    if bad:   # should never happen from a template, but the rule is enforced on output
        for w in bad:
            text = text.replace(w, "notable")
    return text


# ===================================================================== sharp side
#
# Jerry has no ticket or handle percentages — The Odds API doesn't sell them — so
# "public" and "sharp" are inferred from prices, which is where they show up anyway:
#
#   sharp side   the side Pinnacle / LowVig / BetOnline have moved TOWARD since open,
#                plus Steam/Sharp alerts (sharp book leading, several books following)
#   public side  the side retail books SHADE — charge more for than Pinnacle does.
#                Books shade the side the public loads up on; that shade is the tax.
#
# The house edge is real: vig plus shading. The only systematic way around it is to
# be where sharp books are moving and retail books are discounting — which is the
# same thing as beating the closing line. A pick on the public side with sharp money
# moving the other way is demoted to Sit, whatever the model says.

SHARP_BOOKS = ("pinnacle", "lowvig", "betonlineag", "betfair_ex_eu", "matchbook", "smarkets")
RETAIL_BOOKS = ("draftkings", "fanduel", "betmgm", "williamhill_us", "espnbet", "fanatics", "betrivers", "hardrockbet", "ballybet")


def _imp(price):
    try:
        return 1.0 / float(price) if price and float(price) > 1.0 else None
    except (TypeError, ValueError):
        return None


def _support(market, outcome, line_from, line_to, p_from, p_to):
    """+1 if this outcome gained support (shorter price / tougher line), -1 if it lost it, 0 if flat."""
    if line_from is not None and line_to is not None and abs(float(line_from) - float(line_to)) > 1e-9:
        lf, lt = float(line_from), float(line_to)
        if outcome in ("Over", "Under") or market == "totals" or market.startswith("player_"):
            d = 1 if lt > lf else -1          # Over gained support when the number rose
            return d if outcome in ("Over", "Yes") else -d
        return 1 if lt < lf else -1           # spread: -3 -> -3.5 means more support
    a, b = _imp(p_from), _imp(p_to)
    if a is None or b is None or abs(b - a) < 0.004:
        return 0
    return 1 if b > a else -1


def sharp_signal(con, event_id, market, outcome, player=""):
    """Where the sharp money and the public money are on this outcome.

    Returns {verdict, score, pin_dir, steam_for, steam_against, shade_pp, text}.
    verdict: 'sharp' (with the sharp side), 'against' (sharp moved the other way),
             'public' (public side, sharp not with it), or 'neutral'.
    """
    player = player or ""
    out = {"verdict": "neutral", "score": 0, "pin_dir": 0, "steam_for": 0, "steam_against": 0,
           "shade_pp": None, "text": "", "is_prop": bool(player)}
    try:
        # 1. sharp-book move since open on this outcome
        for bk in SHARP_BOOKS:
            o = con.execute("select line, price from opens where event_id=? and book=? and market=? and outcome=? and player=?",
                            (event_id, bk, market, outcome, player)).fetchone()
            n = con.execute("select line, price from last_quote where event_id=? and book=? and market=? and outcome=? and player=?",
                            (event_id, bk, market, outcome, player)).fetchone()
            if o and n:
                out["pin_dir"] = _support(market, outcome, o[0], n[0], o[1], n[1])
                # props: Pinnacle's prop limits are low, so only a move of 1.5pp+ (or a line
                # change) counts. 2026-10-26: Jaren Jackson Jr. was SHARP on a sub-1pp move and
                # scored 6 in limited minutes.
                if player and out["pin_dir"] and (o[0] == n[0] or o[0] is None):
                    a_, b_ = _imp(o[1]), _imp(n[1])
                    if a_ is not None and b_ is not None and abs(b_ - a_) < 0.015:
                        out["pin_dir"] = 0
                out["pin_book"] = bk
                break
        # 2. steam / sharp alerts: for this outcome (+dir) and against it (other outcomes' +dir)
        # Time-decayed (half-life 6h) and de-duplicated: one market move logs an alert on BOTH
        # sides, and DAL@PHI had 255 raw "Steam" rows. Count each (book, 15-min bucket) once,
        # weight by recency, so an opener move days ago no longer outvotes the last 90 minutes.
        _now = datetime.now(timezone.utc)
        _seen = set()
        _for = _against = 0.0
        for o_name, d, kind, ts, book in con.execute(
                """select outcome, dir, kind, ts, book from alerts where event_id=? and market=? and player=?
                   and kind in ('Steam','Sharp') order by ts desc limit 400""", (event_id, market, player)):
            same = (o_name == outcome)
            supports = (d > 0) == same
            try:
                _t = datetime.fromisoformat(str(ts).replace("Z", "+00:00"))
                if _t.tzinfo is None:
                    _t = _t.replace(tzinfo=timezone.utc)
                age_h = max(0.0, (_now - _t).total_seconds() / 3600)
            except Exception:
                age_h = 24.0
            key = (book, supports, str(ts)[:15])          # book + direction + 10-min-ish bucket
            if key in _seen:
                continue
            _seen.add(key)
            w = (2 if kind == "Steam" else 1) * 0.5 ** (age_h / 6.0)
            if supports:
                _for += w
            else:
                _against += w
        out["steam_for"], out["steam_against"] = round(_for, 1), round(_against, 1)
        # 3. public shade: retail implied minus sharp implied, this side vs the other side
        rows = con.execute("""select book, outcome, line, price from last_quote where event_id=? and market=? and player=?""",
                           (event_id, market, player)).fetchall()
        pin = {r[1]: (r[2], r[3]) for r in rows if r[0] == out.get("pin_book", "pinnacle")}
        if outcome in pin and len(pin) == 2:
            other = [k for k in pin if k != outcome][0]
            def shade(side):
                L = pin[side][0]
                ret = [_imp(r[3]) for r in rows if r[0] in RETAIL_BOOKS and r[1] == side
                       and ((L is None and r[2] is None) or (L is not None and r[2] is not None and abs(float(r[2]) - float(L)) < 1e-9))]
                ret = [x for x in ret if x]
                return (sum(ret) / len(ret) - _imp(pin[side][1])) if ret and _imp(pin[side][1]) else None
            s1, s2 = shade(outcome), shade(other)
            if s1 is not None and s2 is not None:
                out["shade_pp"] = round((s1 - s2) * 100, 2)
    except Exception as e:                       # noqa: BLE001 - a signal failure must never block a refresh
        out["text"] = f"sharp signal unavailable ({str(e)[:60]})"
        return out

    # 4. DraftKings splits: handle running ahead of tickets = bigger bettors on this side;
    #    tickets running ahead of handle = lots of small bets, the public
    out["dk_handle"] = out["dk_bets"] = None
    try:
        import jerry_splits as _js
        spl = _js.splits_for(con, event_id, market, outcome) if not player else None
        if spl:
            out["dk_handle"], out["dk_bets"] = spl[0], spl[1]
    except Exception:
        pass
    gap = (out["dk_handle"] - out["dk_bets"]) if out["dk_handle"] is not None else None
    out["dk_gap"] = gap
    dk_sharp = gap is not None and gap >= 10
    dk_public = gap is not None and (gap <= -10 or (out["dk_bets"] >= 65 and gap <= 0))
    # reverse line movement: the public is on this side and the sharp book moved away from it anyway
    out["rlm"] = bool(out["dk_bets"] is not None and out["dk_bets"] >= 60 and out["pin_dir"] < 0)

    _net = out["steam_for"] - out["steam_against"]
    net_steam = 0 if abs(_net) < 1.0 else max(-2, min(2, _net))   # under one fresh alert of net weight = noise
    public = (out["shade_pp"] is not None and out["shade_pp"] >= 1.5) or dk_public
    out["score"] = out["pin_dir"] + (1 if net_steam > 0 else -1 if net_steam < 0 else 0) - (1 if public else 0)
    sharp_with = out["pin_dir"] > 0 or net_steam > 0 or dk_sharp
    sharp_against = out["pin_dir"] < 0 or net_steam < 0
    if sharp_against and not sharp_with:
        out["verdict"] = "against"
    elif public and not sharp_with:
        out["verdict"] = "public"
    elif sharp_with and not sharp_against:
        out["verdict"] = "sharp"
    bits = []
    if out["pin_dir"]:
        bits.append(f"{out.get('pin_book', 'pinnacle')} has moved {'toward' if out['pin_dir'] > 0 else 'away from'} it since open")
    if out["steam_for"] or out["steam_against"]:
        bits.append(f"sharp/steam alerts {out['steam_for']} for, {out['steam_against']} against")
    if out["shade_pp"] is not None:
        if out["shade_pp"] >= 1.5:
            bits.append(f"retail books shade it {out['shade_pp']:.1f}pp — this is the public side")
        elif out["shade_pp"] <= -1.5:
            bits.append(f"retail books discount it {abs(out['shade_pp']):.1f}pp — the public is on the other side")
    if out["dk_handle"] is not None:
        bits.append(f"DraftKings {out['dk_bets']:.0f}% of bets / {out['dk_handle']:.0f}% of money")
    if out["rlm"]:
        bits.append("reverse line movement — the public is on it and the sharp book moved away")
    out["text"] = "; ".join(bits) if bits else "no sharp or public signal yet"
    out["label"] = flag_label(out)
    return out


def flag_label(sig):
    """Short label for display. Always shown; never used to remove a pick."""
    if not sig:
        return "NO READ"
    tags = []
    if sig.get("rlm"):
        tags.append("RLM FADE")
    v = sig.get("verdict")
    if v == "sharp":
        tags.append("SHARP")
    elif v == "against":
        tags.append("AGAINST SHARP")
    elif v == "public":
        tags.append("PUBLIC")
    if v != "public" and ((sig.get("shade_pp") or 0) >= 1.5 or (sig.get("dk_gap") is not None and sig["dk_gap"] <= -10)):
        tags.append("PUBLIC")
    if (sig.get("dk_gap") or 0) >= 10 and "SHARP" not in tags:
        tags.append("BIG MONEY")
    # retail discounting this side = retail needs action here = the public is on the other side.
    # That IS the fade-the-public side; it used to fall through to NEUTRAL (2026-10-26).
    if (sig.get("shade_pp") is not None and sig["shade_pp"] <= -1.5) and v != "against":
        tags.append("FADE PUBLIC")
    if sig.get("is_prop") and any(t in tags for t in ("SHARP", "AGAINST SHARP", "RLM FADE")):
        tags.append("THIN MARKET")      # a prop money read is worth less than a game-line one
    return " · ".join(dict.fromkeys(tags)) or "NEUTRAL"


BET_BOOKS = ("draftkings", "fanduel", "fanatics")   # the books KRONOS picks must be placeable at
_MKT_WORD = {"player_pass_yds": "passing yards", "player_rush_yds": "rushing yards", "player_reception_yds": "receiving yards",
             "player_receptions": "receptions", "player_pass_tds": "passing TDs", "player_points": "points",
             "player_rebounds": "rebounds", "player_assists": "assists", "player_threes": "threes",
             "player_shots_on_goal": "shots on goal", "player_goals": "goals", "player_anytime_td": "anytime TD"}


def plain_pick(market, selection, player, line, tag, model_prob=None, fair_prob=None):
    """The pick in words a bettor can place: 'Lean: George Pickens Over 64.5 receiving yards'."""
    word = _MKT_WORD.get(market, market.replace("player_", "").replace("_", " "))
    pct = (f" — KRONOS {model_prob:.0%} vs market {fair_prob:.0%}"
           if model_prob is not None and fair_prob is not None else "")
    ln = "" if line is None else f" {float(line):+g}" if market == "spreads" else f" {float(line):g}"
    if market == "player_anytime_td":
        return f"{tag}: {player} to score a TD{pct}"
    if player:
        return f"{tag}: {player} {selection}{ln} {word}{pct}"
    if market == "totals":
        return f"{tag}: {selection}{ln} total points{pct}"
    if market == "spreads":
        return f"{tag}: {selection}{ln}{pct}"
    if market == "h2h":
        return f"{tag}: {selection} to win{pct}"
    return f"{tag}: {selection}{ln}{pct}"


def bettable(con, event_id, market, selection, player=""):
    """True if that exact side has a price at one of BET_BOOKS right now."""
    try:
        q = f"""select 1 from last_quote where event_id=? and market=? and outcome=? and player=?
                and book in ({','.join('?' * len(BET_BOOKS))}) limit 1"""
        return con.execute(q, (event_id, market, selection, player or "", *BET_BOOKS)).fetchone() is not None
    except Exception:
        return True          # never let a lookup failure hide a pick


def finalize_call(con, event_id, market, call, player="", model_prob=None, fair_prob=None, line=None, outcome=None):
    """Turn a model call into something you can actually bet, plus a plain-English line.

    - Anytime TD 'No' is never a pick: books like DraftKings and FanDuel don't offer it.
      It becomes 'AVOID Yes' — information (don't parlay him), not a bet.
    - Any other pick whose exact side has no price at DraftKings, FanDuel or Fanatics is
      demoted to 'Sit (not offered at your books)'.
    model_prob / fair_prob are for the row's `outcome`; they're flipped when the pick is the other side.
    Returns (call, plain).
    """
    if not call or not str(call).startswith(("Lean", "Play")):
        return call, None
    sel = _selection_from_call(call)
    tag = str(call).split()[0]
    mp, fp = model_prob, fair_prob
    if outcome is not None and sel is not None and sel != outcome and mp is not None and fp is not None:
        mp, fp = 1 - mp, 1 - fp
    if market == "player_anytime_td" and sel == "No":
        yes_m = None if model_prob is None else (model_prob if outcome == "Yes" else 1 - model_prob)
        yes_f = None if fair_prob is None else (fair_prob if outcome == "Yes" else 1 - fair_prob)
        pct = f" — market {yes_f:.0%}, KRONOS {yes_m:.0%}" if yes_m is not None and yes_f is not None else ""
        return "AVOID Yes", f"Avoid: {player} to score a TD{pct}. Overpriced to score — not a bet; keep him out of parlays."
    # a spread row is stored under one team's line; picking the other team flips its sign
    # (2026-10-27: a Montreal pick printed as -1.5 when the Canadiens side was +1.5)
    if market == "spreads" and line is not None and outcome is not None and sel is not None and sel != outcome:
        line = -float(line)
    if sel and not bettable(con, event_id, market, sel, player):
        return "Sit (not offered at your books)", plain_pick(market, sel, player, line, "Not offered", mp, fp)
    return call, plain_pick(market, sel, player, line, tag, mp, fp)


def _selection_from_call(call):
    """'Lean Dallas Cowboys' -> 'Dallas Cowboys'; 'Lean Over 3.5' -> 'Over'; 'Sit' -> None."""
    if not call or call.startswith("Sit") or call.startswith("see "):
        return None
    words = call.split()
    if words and words[0] in ("Lean", "Play"):
        words = words[1:]
    if not words:
        return None
    if words[0] in ("Over", "Under", "Yes", "No"):
        return words[0]
    try:
        float(words[-1]); words = words[:-1]
    except ValueError:
        pass
    return " ".join(words) or None


def sharp_gate(con, event_id, market, call, player="", reasoning=""):
    """Label every pick with where the sharp and public money is. Returns (call, reasoning, signal).

    This used to demote picks to Sit when they were on the public side or against
    sharp movement. It no longer removes anything: the call stands, and the flag
    (SHARP / PUBLIC / AGAINST SHARP / RLM FADE / BIG MONEY / NEUTRAL) travels with
    it, so every pick shows which side of the money it is on. The flags are logged
    on paper bets so their value is measured, not assumed.
    """
    sel = _selection_from_call(call)
    if not sel:
        return call, reasoning, None
    sig = sharp_signal(con, event_id, market, sel, player)
    lab = sig.get("label", "NEUTRAL")
    tags = set(lab.split(" · "))                 # exact tags: 'SHARP' must not match 'AGAINST SHARP'
    note = {"AGAINST SHARP": " Caution: sharp money has moved the other way.",
            "PUBLIC": " Caution: this is the public side.",
            "SHARP": " Sharp money agrees.",
            "BIG MONEY": " Bigger bettors are on this side at DraftKings."}
    extra = "".join(v for k, v in note.items() if k in tags)
    if "RLM FADE" in tags:
        extra += " Reverse line movement against this side — the classic fade signal."
    return call, (reasoning or "") + f" Market read [{lab}]: {sig['text']}.{extra}", sig


# ================================================================ Jerry's numbers

# Each model's own error band for margin and total, in that sport's units. Priors
# until measured by grade_spins().
SPORT_MAE = {("NFL", "margin"): 9.5, ("NFL", "total"): 9.1, ("NBA", "margin"): 10.0, ("NBA", "total"): 14.0,
             ("NHL", "margin"): 1.8, ("NHL", "total"): 1.9, ("MLB", "margin"): 3.2, ("MLB", "total"): 3.3}
EXPLOIT_RATIO = 0.75


def _ensure_numbers(con):
    con.execute("""create table if not exists jerry_numbers(event_id text primary key, sport text, home text, away text,
                   commence text, home_pts real, away_pts real, margin real, total real, p_home real,
                   mkt_margin real, mkt_total real, mkt_p_home real, checks text, detail text, ts text)""")
    con.execute("""create table if not exists final_scores(event_id text primary key, sport text, home_score real,
                   away_score real, ts text)""")


def record_numbers(con, *, event_id, sport, home, away, commence, margin, total, p_home=None,
                   mkt_margin=None, mkt_total=None, mkt_p_home=None, checks=None, detail=""):
    """Store Jerry's own projection for a game — every game, not only the ones with an edge."""
    _ensure_numbers(con)
    if margin is None or total is None:
        return
    hp, ap = (float(total) + float(margin)) / 2.0, (float(total) - float(margin)) / 2.0
    from datetime import datetime, timezone
    con.execute("""insert or replace into jerry_numbers values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (event_id, sport, home, away, str(commence), round(hp, 2), round(ap, 2), round(float(margin), 3),
                 round(float(total), 3), None if p_home is None else round(float(p_home), 4),
                 None if mkt_margin is None else float(mkt_margin), None if mkt_total is None else float(mkt_total),
                 None if mkt_p_home is None else round(float(mkt_p_home), 4),
                 json.dumps(checks or {}), detail[:400], datetime.now(timezone.utc).isoformat(timespec="seconds")))


def spin(con, row):
    """Jerry's spin for one game: his own score next to the market's, the gap, and
    whether the gap is an exploit candidate (large, blind spots clear, sharp side not against)."""
    sp = row["sport"]
    mm, mt = row["mkt_margin"], row["mkt_total"]
    out = {"sport": sp, "home": row["home"], "away": row["away"], "commence": row["commence"],
           "jerry": (row["home_pts"], row["away_pts"]), "market": None, "gap_margin": None, "gap_total": None,
           "r_margin": None, "r_total": None, "exploit": None, "why": ""}
    if mm is not None and mt is not None:
        out["market"] = ((mt + mm) / 2.0, (mt - mm) / 2.0)
    if mm is not None:
        out["gap_margin"] = row["margin"] - mm
        out["r_margin"] = abs(out["gap_margin"]) / SPORT_MAE[(sp, "margin")]
    if mt is not None:
        out["gap_total"] = row["total"] - mt
        out["r_total"] = abs(out["gap_total"]) / SPORT_MAE[(sp, "total")]
    checks = json.loads(row["checks"] or "{}")
    blocked = [k for k, ok in checks.items() if ok is False]
    cand = []
    if (out["r_margin"] or 0) >= EXPLOIT_RATIO:
        side = row["home"] if out["gap_margin"] > 0 else row["away"]
        cand.append(("spreads", side, out["r_margin"]))
    if (out["r_total"] or 0) >= EXPLOIT_RATIO:
        cand.append(("totals", "Over" if out["gap_total"] > 0 else "Under", out["r_total"]))
    if not cand:
        out["why"] = "no gap large enough to be a mispricing"
        return out
    mkt, side, r = max(cand, key=lambda c: c[2])
    if blocked:
        # A failed blind-spot check means the gap is most likely missing information,
        # not a mispricing: report it as a gap, never as an EXPLOIT (2026-10-26).
        out["why"] = (f"gap {side} {mkt} {r:.2f} error bands — NOT an exploit: blind-spot checks failed "
                      f"({', '.join(blocked)}), the gap is probably missing information")
        return out
    sig = sharp_signal(con, row["event_id"], mkt, side)
    lab = sig.get("label", "NEUTRAL")
    warn = ""
    out["exploit"] = {"market": mkt, "side": side, "ratio": round(r, 2), "flag": lab, "checks_clear": not blocked}
    out["why"] = f"EXPLOIT CANDIDATE [{lab}]: {side} {mkt}, {r:.2f} error bands; {sig['text']}{warn}"
    return out


def grade_spins(con):
    """Jerry's spin error vs the market's, per sport, on completed games."""
    _ensure_numbers(con)
    rows = con.execute("""select n.sport, n.margin, n.total, n.mkt_margin, n.mkt_total, f.home_score, f.away_score
                          from jerry_numbers n join final_scores f using(event_id)""").fetchall()
    agg = {}
    for sp, m, t, mm, mt, hs, as_ in rows:
        a = agg.setdefault(sp, {"n": 0, "jm": 0.0, "mm": 0.0, "jt": 0.0, "mt": 0.0, "nm": 0, "nt": 0})
        a["n"] += 1
        am, at = hs - as_, hs + as_
        if mm is not None:
            a["jm"] += abs(m - am); a["mm"] += abs(mm - am); a["nm"] += 1
        if mt is not None:
            a["jt"] += abs(t - at); a["mt"] += abs(mt - at); a["nt"] += 1
    out = {}
    for sp, a in agg.items():
        out[sp] = {"games": a["n"],
                   "margin_mae_jerry": round(a["jm"] / a["nm"], 2) if a["nm"] else None,
                   "margin_mae_market": round(a["mm"] / a["nm"], 2) if a["nm"] else None,
                   "total_mae_jerry": round(a["jt"] / a["nt"], 2) if a["nt"] else None,
                   "total_mae_market": round(a["mt"] / a["nt"], 2) if a["nt"] else None}
    return out
'''

_GRADE_SRC = r'''"""
jerry_grade.py — grading for everything the team score cannot settle.

The desk's settle() takes team scores, so every player prop fell through to None
and stayed pending forever: 216 of 290 paper rows ungraded. This module supplies
the missing half — a player result feed, a name resolver, and settlement rules.

Design rules:
  - A player who did not play is a VOID, never a loss.
  - A stat landing exactly on a whole-number line is a PUSH.
  - A name that cannot be resolved is QUARANTINED and reported, never silently
    skipped. Silent skipping is how the ledger got into this state.
"""
from __future__ import annotations

import math
import os
import re
import sqlite3

DATA_DIR = os.environ.get("JERRY_DATA_DIR", "/data")
CACHE = os.path.join(DATA_DIR, "cache")

# nflverse moved/retired some release assets; try each in turn rather than
# letting a single 404 silently stop the model (which is what happened on
# 2026-10-26 with schedules/games.csv).
# CSV first so pandas alone can read these — no pyarrow, no requirements change.
NFL_PLAYER_STATS_URLS = [
    "https://github.com/nflverse/nflverse-data/releases/download/player_stats/player_stats_{season}.csv.gz",
    "https://github.com/nflverse/nflverse-data/releases/download/stats_player/stats_player_week_{season}.csv.gz",
    "https://github.com/nflverse/nflverse-data/releases/download/player_stats/player_stats.csv.gz",
    "https://github.com/nflverse/nflverse-data/releases/download/player_stats/player_stats_{season}.parquet",
]
NFL_SCHEDULE_URLS = [
    "https://github.com/nflverse/nflverse-data/releases/download/schedules/games.csv",
    "https://raw.githubusercontent.com/nflverse/nfldata/master/data/games.csv",
]

# market -> (column in the player-stats frame, settlement style)
NFL_PROP_COLUMN = {
    "player_pass_yds":        ("passing_yards",   "line"),
    "player_rush_yds":        ("rushing_yards",   "line"),
    "player_reception_yds":   ("receiving_yards", "line"),
    "player_receptions":      ("receptions",      "line"),
    "player_pass_tds":        ("passing_tds",     "line"),
    "player_anytime_td":      ("_anytime_td",     "yesno"),
}



_SUFFIXES = {"jr", "sr", "ii", "iii", "iv", "v"}


def _strip_suffix(n):
    """'paul reed jr' -> 'paul reed'. The odds feed and ESPN disagree on suffixes (2026-10-28:
    'Paul Reed Jr' vs 'Paul Reed' meant the role-change rule never found his history)."""
    parts = n.split()
    while len(parts) > 2 and parts[-1] in _SUFFIXES:
        parts = parts[:-1]
    return " ".join(parts)


def _norm(s):
    """Match the desk's own normaliser so the two agree on what a name is (suffixes dropped)."""
    return _strip_suffix(re.sub(r"[^a-z ]", "", str(s).lower().replace(".", "").replace("-", " ")).strip())


def _initial_last(s):
    """'KC Concepcion' -> 'k concepcion'. Books abbreviate; feeds usually do not."""
    parts = _norm(s).split()
    if len(parts) < 2:
        return _norm(s)
    return f"{parts[0][0]} {parts[-1]}"


def _read_any(url):
    """Read a nflverse asset whatever format it is published in today."""
    import pandas as pd
    if url.endswith(".parquet"):
        return pd.read_parquet(url)
    return pd.read_csv(url, low_memory=False)


def _fetch_first(urls, season, reader=None):
    last = None
    for u in urls:
        try:
            return (reader or _read_any)(u.format(season=season)), u
        except Exception as e:               # noqa: BLE001 - any failure means try the next
            last = e
            continue
    raise RuntimeError(f"no nflverse source reachable: {last}")


def load_nfl_player_week(season, week):
    """Weekly player box scores. Returns a DataFrame or raises."""
    import pandas as pd
    os.makedirs(CACHE, exist_ok=True)
    cache = os.path.join(CACHE, f"player_week_{season}.csv.gz")
    df = None
    if os.path.exists(cache):
        try:
            df = pd.read_csv(cache, low_memory=False)
        except Exception:
            df = None
    if df is None or week not in set(df["week"].tolist() if "week" in df.columns else []):
        df, _src = _fetch_first(NFL_PLAYER_STATS_URLS, season)
        try:
            df.to_csv(cache, index=False, compression="gzip")
        except Exception:
            pass
    df = df[df["season"] == season] if "season" in df.columns else df
    return df[df["week"] == week] if "week" in df.columns else df


class NameResolver:
    """Resolves a sportsbook player string to a row in the results frame.

    Keeps an alias table in the desk database so a name only has to be resolved
    once, and quarantines anything it cannot match instead of dropping it.
    """

    def __init__(self, con):
        self.con = con
        con.execute("""create table if not exists player_alias(
            sport text, book_name text, feed_name text, resolved_ts text,
            primary key(sport, book_name))""")
        con.execute("""create table if not exists grade_quarantine(
            bet_id integer primary key, sport text, player text, market text,
            reason text, seen_ts text)""")

    def _alias(self, sport, book_name):
        r = self.con.execute("select feed_name from player_alias where sport=? and book_name=?",
                             (sport, _norm(book_name))).fetchone()
        return r[0] if r else None

    def remember(self, sport, book_name, feed_name, now_iso):
        self.con.execute("insert or replace into player_alias values(?,?,?,?)",
                         (sport, _norm(book_name), feed_name, now_iso))

    def resolve(self, sport, book_name, candidates, now_iso):
        """candidates: iterable of feed-side display names. Returns a name or None."""
        known = self._alias(sport, book_name)
        if known:
            return known
        want, want_il = _norm(book_name), _initial_last(book_name)
        by_norm, by_il = {}, {}
        for c in candidates:
            by_norm.setdefault(_norm(c), c)
            by_il.setdefault(_initial_last(c), c)
        hit = by_norm.get(want) or by_il.get(want_il) or by_il.get(want)
        if hit:
            self.remember(sport, book_name, hit, now_iso)
            return hit
        # last resort: unique surname match
        surname = want.split()[-1] if want.split() else ""
        matches = [c for c in candidates if _norm(c).split()[-1:] == [surname]]
        if len(matches) == 1:
            self.remember(sport, book_name, matches[0], now_iso)
            return matches[0]
        # fuzzy last resort (2026-11-05): clear the 254-name quarantine. High bar so we do not
        # invent matches. Token-sort ratio via simple character overlap; only unique strong hits.
        if surname and len(want) > 4:
            fuzzy = []
            for c in candidates:
                cn = _norm(c)
                if not cn or surname not in cn:
                    continue
                # simple overlap score
                common = sum(1 for a, b in zip(want, cn) if a == b)
                score = common / max(len(want), len(cn))
                if score >= 0.75:
                    fuzzy.append((score, c))
            fuzzy.sort(reverse=True)
            if fuzzy and (len(fuzzy) == 1 or fuzzy[0][0] - fuzzy[1][0] > 0.1):
                best = fuzzy[0][1]
                self.remember(sport, book_name, best, now_iso)
                return best
        return None

    def quarantine(self, bet_id, sport, player, market, reason, now_iso):
        self.con.execute("insert or replace into grade_quarantine values(?,?,?,?,?,?)",
                         (bet_id, sport, player, market, reason, now_iso))

    def quarantined(self, limit=500, offset=0):
        """Return quarantine rows with pagination (was hard-capped at 200).

        limit/offset mirror /api/quarantine query params. Pass limit=None for all rows.
        """
        if limit is None:
            return [dict(r) for r in self.con.execute(
                "select * from grade_quarantine order by seen_ts desc")]
        limit = max(1, min(int(limit), 5000))
        offset = max(0, int(offset or 0))
        return [dict(r) for r in self.con.execute(
            "select * from grade_quarantine order by seen_ts desc limit ? offset ?",
            (limit, offset))]


def settle_prop(market, selection, line, value, played=True):
    """W / L / P / V for one player prop.

    played=False returns 'V' (void). A scratch is not a losing bet, and grading it
    as one poisons every downstream hit rate.
    """
    if not played:
        return "V"
    if value is None:
        return None
    sel = (selection or "").strip().lower()
    style = NFL_PROP_COLUMN.get(market, (None, "line"))[1]
    if style == "yesno":
        hit = float(value) > 0
        if sel in ("yes", "over"):
            return "W" if hit else "L"
        if sel in ("no", "under"):
            return "L" if hit else "W"
        return None
    if line is None:
        return None
    v, L = float(value), float(line)
    if abs(v - L) < 1e-9:
        return "P"                       # exact landing on a whole number
    if sel in ("over", "yes"):
        return "W" if v > L else "L"
    if sel in ("under", "no"):
        return "W" if v < L else "L"
    return None


def _anytime_td(row):
    """Books settle anytime-TD on offensive scores only: rushing + receiving.

    A passing TD does not count for the quarterback, a two-point conversion does
    not count, and return/defensive scores are excluded by most books.
    """
    tot = 0.0
    for c in ("rushing_tds", "receiving_tds"):
        v = row.get(c)
        if v is not None and not (isinstance(v, float) and math.isnan(v)):
            tot += float(v)
    return tot


def _played(row):
    """Did the player actually take part? Used to void rather than lose."""
    for c in ("offense_snaps", "attempts", "carries", "targets", "receptions"):
        v = row.get(c)
        if v is not None and not (isinstance(v, float) and math.isnan(v)) and float(v) > 0:
            return True
    for c in ("passing_yards", "rushing_yards", "receiving_yards"):
        v = row.get(c)
        if v is not None and not (isinstance(v, float) and math.isnan(v)) and float(v) != 0:
            return True
    return False



def nfl_week_of(commence):
    """(season, week) for a kickoff timestamp. Season opens the Thursday after Labor Day."""
    from datetime import datetime, timedelta, timezone
    if isinstance(commence, str):
        try:
            dt = datetime.fromisoformat(commence.replace("Z", "+00:00"))
        except ValueError:
            return (None, None)
    else:
        dt = commence
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    y = dt.year if dt.month >= 3 else dt.year - 1
    sept = datetime(y, 9, 1, tzinfo=timezone.utc)
    labor = sept + timedelta(days=(7 - sept.weekday()) % 7)
    kickoff = labor + timedelta(days=3)
    return y, max(1, min(22, ((dt - kickoff).days // 7) + 1))


def repair_misgraded_props(con, now_iso):
    """One-time repair of the first grading pass, which had no week filter.

    Only touches rows this grader itself settled (it stamps ' | settled X vs Y'
    into the note), so nothing graded from team scores is disturbed.
    """
    cur = con.execute("""update bets set result='pending', pnl=null, graded_ts=null
                           where sport='NFL' and market like 'player_%'
                             and result in ('W','L','P','V')
                             and note like '%| settled %'""")
    n = cur.rowcount
    con.execute("""update bets set note=replace(note, ' | settled', ' | voidstamp')
                    where note like '%| settled %'""")
    con.commit()
    return n

def grade_nfl_props(con, season, week, now_iso, limit=500):
    """Grade every pending NFL prop for one week. Returns a report dict."""
    res = NameResolver(con)
    pend = [dict(r) for r in con.execute(
        """select * from bets where result='pending' and sport='NFL'
             and market like 'player_%' order by id limit ?""", (limit,))]
    # Only grade bets that belong to THIS week. Without this filter every pending
    # prop is settled against whichever week's box scores happen to be loaded,
    # which silently produces a full ledger of meaningless results.
    pend = [b for b in pend if nfl_week_of(b["commence"]) == (season, week)]
    # Only grade props whose game is over (kickoff + 4h). The week's stat file fills in game by game:
    # on Sunday morning it holds Thursday's game only, and every Sunday player looked like a scratch
    # and was voided (2026-11-01: 169 false voids). Unplayed games stay pending.
    from datetime import datetime as _dt, timedelta as _td, timezone as _tz
    _UTC = _tz.utc
    _cut = _dt.now(_UTC) - _td(hours=4)
    def _done(c):
        try:
            t = _dt.fromisoformat(str(c).replace("Z", "+00:00"))
            return (t if t.tzinfo else t.replace(tzinfo=_UTC)) <= _cut
        except Exception:                                   # noqa: BLE001
            return False
    pend = [b for b in pend if _done(b["commence"])]
    if not pend:
        return {"graded": 0, "voided": 0, "quarantined": 0, "note": "nothing pending for this week"}

    try:
        df = load_nfl_player_week(season, week)
    except Exception as e:                     # noqa: BLE001
        return {"graded": 0, "error": f"player stats unavailable: {e}"}

    name_col = "player_display_name" if "player_display_name" in df.columns else "player_name"
    try:
        import jerry_feeds as _jf
        _jf.nfl_player_team_from_frame(con, df, now_iso)
    except Exception:
        pass
    rows = {r[name_col]: r for r in df.to_dict("records")}
    candidates = list(rows.keys())

    graded = voided = quar = 0
    for b in pend:
      try:
        col, _style = NFL_PROP_COLUMN.get(b["market"], (None, None))
        if not col:
            res.quarantine(b["id"], "NFL", b["player"], b["market"],
                           "market not in NFL_PROP_COLUMN", now_iso); quar += 1
            continue
        feed = res.resolve("NFL", b["player"], candidates, now_iso)
        if not feed:
            res.quarantine(b["id"], "NFL", b["player"], b["market"],
                           "player name did not resolve", now_iso); quar += 1
            continue
        row = rows.get(feed)
        if row is None:
            # the alias cache resolves names across weeks, but a player with no
            # stat line this week simply did not play: void, never a loss.
            r, value = "V", None
        else:
            value = _anytime_td(row) if col == "_anytime_td" else row.get(col)
            r = settle_prop(b["market"], b["selection"], b["line"], value, played=_played(row))
        if r is None:
            res.quarantine(b["id"], "NFL", b["player"], b["market"],
                           "stat missing from feed", now_iso); quar += 1
            continue
        pnl = {"W": b["stake"] * (b["price"] - 1), "L": -b["stake"], "P": 0.0, "V": 0.0}[r]
        con.execute("""update bets set result=?, pnl=?, graded_ts=?,
                       note=coalesce(note,'')||? where id=?""",
                    (r, round(pnl, 4), now_iso,
                     f" | settled {value} vs {b['line']}", b["id"]))
        graded += 1
        voided += (r == "V")
      except Exception as _e:   # noqa: BLE001 - never let one row stop the pass
        res.quarantine(b["id"], "NFL", b["player"], b["market"],
                       f"grading error: {str(_e)[:120]}", now_iso); quar += 1
    con.commit()
    return {"graded": graded, "voided": voided, "quarantined": quar,
            "week": week, "season": season}
'''

def _register(name, src):
    m = _types.ModuleType(name)
    m.__file__ = f"<{name} embedded in boot.py>"
    sys.modules[name] = m
    try:
        exec(compile(src, m.__file__, "exec"), m.__dict__)
    except Exception:
        del sys.modules[name]
        raise
    return m

_FEEDS_SRC = r'''"""
jerry_feeds.py — result feeds for NBA and NHL.

Three jobs from the same box scores:
  1. Grade NBA/NHL player props (points, rebounds, assists, threes; points, SOG, goals).
  2. Keep a player -> team roster cache, used to reject props The Odds API has
     attached to the wrong game (the "game label" problem).
  3. Store completed games (score, possessions) for the NBA model.

Sources are public, keyless endpoints:
  NBA  ESPN   site.api.espn.com  (scoreboard + summary)
  NHL  NHL    api-web.nhle.com   (score by date + gamecenter boxscore)

These were written against the documented response shapes but could not be
exercised live from the build environment. Every parse is defensive; anything
unexpected quarantines the bet rather than guessing.
"""
from __future__ import annotations

import json
import math
import re
import sqlite3
import urllib.request
from datetime import datetime, timedelta, timezone

UTC = timezone.utc
UA = {"User-Agent": "Mozilla/5.0 (Jerry desk; prop grading)"}

ESPN_NBA = "https://site.api.espn.com/apis/site/v2/sports/basketball/nba"
NHL_API = "https://api-web.nhle.com/v1"

# market -> stat key in the normalised box line
NBA_PROP_STAT = {"player_points": "pts", "player_rebounds": "reb", "player_assists": "ast", "player_threes": "fg3m",
                 "player_blocks": "blk"}
NHL_PROP_STAT = {"player_points": "points", "player_shots_on_goal": "sog", "player_goals": "goals"}

# NHL API uses abbreviations; The Odds API uses full names.
NHL_ABBR = {
    "ANA": "Anaheim Ducks", "BOS": "Boston Bruins", "BUF": "Buffalo Sabres", "CGY": "Calgary Flames",
    "CAR": "Carolina Hurricanes", "CHI": "Chicago Blackhawks", "COL": "Colorado Avalanche",
    "CBJ": "Columbus Blue Jackets", "DAL": "Dallas Stars", "DET": "Detroit Red Wings", "EDM": "Edmonton Oilers",
    "FLA": "Florida Panthers", "LAK": "Los Angeles Kings", "MIN": "Minnesota Wild", "MTL": "Montreal Canadiens",
    "NSH": "Nashville Predators", "NJD": "New Jersey Devils", "NYI": "New York Islanders", "NYR": "New York Rangers",
    "OTT": "Ottawa Senators", "PHI": "Philadelphia Flyers", "PIT": "Pittsburgh Penguins", "SJS": "San Jose Sharks",
    "SEA": "Seattle Kraken", "STL": "St Louis Blues", "TBL": "Tampa Bay Lightning", "TOR": "Toronto Maple Leafs",
    "UTA": "Utah Mammoth", "VAN": "Vancouver Canucks", "VGK": "Vegas Golden Knights", "WSH": "Washington Capitals",
    "WPG": "Winnipeg Jets",
}


def _get_json(url, timeout=25):
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8"))



_SUFFIXES = {"jr", "sr", "ii", "iii", "iv", "v"}


def _strip_suffix(n):
    """'paul reed jr' -> 'paul reed'. The odds feed and ESPN disagree on suffixes (2026-10-28:
    'Paul Reed Jr' vs 'Paul Reed' meant the role-change rule never found his history)."""
    parts = n.split()
    while len(parts) > 2 and parts[-1] in _SUFFIXES:
        parts = parts[:-1]
    return " ".join(parts)


def _norm(s):
    return _strip_suffix(re.sub(r"[^a-z ]", "", " ".join(str(s).lower().replace(".", " ").replace("-", " ").split())).strip())


def _team_key(name):
    """Last word of a team name, lower — 'Los Angeles Lakers' -> 'lakers'. Enough to match feeds."""
    n = _norm(name).replace("st louis", "st. louis")
    return n.split()[-1] if n.split() else n


def _ensure(con):
    con.execute("""create table if not exists player_team(sport text, player_norm text, team text, seen_ts text,
                   primary key(sport, player_norm))""")
    con.execute("""create table if not exists game_results(sport text, game_date text, home text, away text,
                   home_score int, away_score int, poss real, source_id text, seen_ts text,
                   primary key(sport, source_id))""")
    con.execute("""create table if not exists box_lines(sport text, game_date text, source_id text, team text,
                   player text, player_norm text, stats text, primary key(sport, source_id, player_norm))""")


# ----------------------------------------------------------------- NBA (ESPN)

def espn_nba_games(day):
    """Completed NBA games for a date (YYYY-MM-DD). Returns [{id, home, away, hs, as}]."""
    d = day.replace("-", "")
    data = _get_json(f"{ESPN_NBA}/scoreboard?dates={d}")
    out = []
    for ev in data.get("events", []):
        comp = (ev.get("competitions") or [{}])[0]
        if not comp.get("status", {}).get("type", {}).get("completed"):
            continue
        teams = {c.get("homeAway"): c for c in comp.get("competitors", [])}
        h, a = teams.get("home"), teams.get("away")
        if not h or not a:
            continue
        try:
            out.append({"id": str(ev["id"]), "home": h["team"]["displayName"], "away": a["team"]["displayName"],
                        "hs": int(float(h["score"])), "as": int(float(a["score"]))})
        except (KeyError, ValueError, TypeError):
            continue
    return out


def espn_nba_box(game_id):
    """Player lines for one game. Returns {team_name: [{player, pts, reb, ast, fg3m, min, played}]} and a possessions estimate."""
    data = _get_json(f"{ESPN_NBA}/summary?event={game_id}")
    box = data.get("boxscore", {})
    out = {}
    team_tot = {}
    for t in box.get("players", []):
        team = t.get("team", {}).get("displayName", "")
        lines = []
        for grp in t.get("statistics", []):
            labels = [str(x).upper() for x in grp.get("labels", [])]
            idx = {lab: i for i, lab in enumerate(labels)}
            for ath in grp.get("athletes", []):
                name = ath.get("athlete", {}).get("displayName", "")
                st = ath.get("stats", [])
                def g(lab):
                    i = idx.get(lab)
                    if i is None or i >= len(st):
                        return None
                    v = str(st[i])
                    if "-" in v and lab in ("FG", "3PT", "FT"):
                        return v
                    try:
                        return float(v)
                    except ValueError:
                        return None
                fg3 = g("3PT"); fg3m = None
                if isinstance(fg3, str) and "-" in fg3:
                    try:
                        fg3m = float(fg3.split("-")[0])
                    except ValueError:
                        fg3m = None
                mins = g("MIN")
                dnp = bool(ath.get("didNotPlay")) or (mins is None and not st)
                try:
                    pos = str(((ath.get("athlete") or {}).get("position") or {}).get("abbreviation") or "")
                except Exception:
                    pos = ""
                lines.append({"player": name, "pts": g("PTS"), "reb": g("REB"), "ast": g("AST"), "fg3m": fg3m, "blk": g("BLK"),
                              "min": mins, "played": (not dnp) and (mins or 0) > 0, "pos": pos})
        out[team] = lines
    # possessions ~ FGA - OREB + TOV + 0.44*FTA, from team totals when ESPN provides them
    try:
        for t in box.get("teams", []):
            team = t.get("team", {}).get("displayName", "")
            stats = {s.get("name") or s.get("label"): s.get("displayValue") for s in t.get("statistics", [])}
            def num(k):
                v = stats.get(k)
                if v is None:
                    return None
                v = str(v)
                if "-" in v:
                    return float(v.split("-")[1])   # attempts from "made-attempted"
                return float(v)
            fga = num("fieldGoalsMade-fieldGoalsAttempted") or num("FG")
            fta = num("freeThrowsMade-freeThrowsAttempted") or num("FT")
            oreb = num("offensiveRebounds") or num("OREB")
            tov = num("turnovers") or num("TO")
            if None not in (fga, fta, oreb, tov):
                team_tot[team] = fga - oreb + tov + 0.44 * fta
    except Exception:
        team_tot = {}
    poss = (sum(team_tot.values()) / 2.0) if len(team_tot) == 2 else None
    return out, poss


# ----------------------------------------------------------------- NHL (NHL API)

def nhl_games(day):
    """Completed NHL games for a date. Returns [{id, home, away, hs, as}]."""
    data = _get_json(f"{NHL_API}/score/{day}")
    out = []
    for g in data.get("games", []):
        if str(g.get("gameState", "")).upper() not in ("OFF", "FINAL"):
            continue
        ht, at = g.get("homeTeam", {}), g.get("awayTeam", {})
        try:
            out.append({"id": str(g["id"]), "home": NHL_ABBR.get(ht.get("abbrev"), ht.get("abbrev", "")),
                        "away": NHL_ABBR.get(at.get("abbrev"), at.get("abbrev", "")),
                        "hs": int(ht.get("score", 0)), "as": int(at.get("score", 0))})
        except (KeyError, ValueError, TypeError):
            continue
    return out


def nhl_box(game_id):
    """Skater lines for one game. Returns {team_name: [{player, goals, assists, points, sog, played}]}."""
    data = _get_json(f"{NHL_API}/gamecenter/{game_id}/boxscore")
    out = {}
    pbs = data.get("playerByGameStats", {})
    for side in ("homeTeam", "awayTeam"):
        abbr = data.get(side, {}).get("abbrev", "")
        team = NHL_ABBR.get(abbr, abbr)
        lines = []
        for grp in ("forwards", "defense"):
            for p in pbs.get(side, {}).get(grp, []):
                nm = p.get("name", {})
                name = nm.get("default", "") if isinstance(nm, dict) else str(nm)
                toi = str(p.get("toi", "0:00"))
                try:
                    mins = int(toi.split(":")[0]) + int(toi.split(":")[1]) / 60.0
                except (ValueError, IndexError):
                    mins = 0.0
                lines.append({"player": name, "goals": p.get("goals"), "assists": p.get("assists"),
                              "points": p.get("points"), "sog": p.get("sog", p.get("shots")), "played": mins > 0,
                              "min": round(mins, 1), "pos": "D" if grp == "defense" else "F"})
        out[team] = lines
    return out


# ------------------------------------------------------------ ingest + grade


def box_complete(sport, box, g):
    """(ok, reason). Players' points (NBA) or goals (NHL) must reconcile with the final score.

    NHL allows the winner one goal short: a shootout winner is credited to the team, not a player.
    """
    if not box or len(box) < 2:
        return False, "fewer than two teams in box"
    key = "pts" if sport == "NBA" else "goals"
    finals = {_team_key(g["home"]): g["hs"], _team_key(g["away"]): g["as"]}
    for team, lines in box.items():
        tk = _team_key(team)
        if tk not in finals:
            return False, f"unexpected team {team}"
        tot = sum(float(l.get(key) or 0) for l in lines)
        diff = finals[tk] - tot
        allow = 1 if (sport == "NHL" and finals[tk] > min(finals.values())) else 0
        if diff < 0 or diff > allow:
            return False, f"{team}: players sum to {tot:.0f}, team scored {finals[tk]}"
    return True, ""

def ingest_day(con, sport, day, now_iso):
    """Pull every completed game for a date, store results, box lines and roster entries."""
    _ensure(con)
    games = espn_nba_games(day) if sport == "NBA" else nhl_games(day)
    n = 0
    for g in games:
        if con.execute("select 1 from game_results where sport=? and source_id=?", (sport, g["id"])).fetchone():
            continue
        try:
            if sport == "NBA":
                box, poss = espn_nba_box(g["id"])
            else:
                box, poss = nhl_box(g["id"]), None
        except Exception as e:                       # noqa: BLE001
            con.execute("insert or replace into meta(k,v) values(?,?)", (f"feed_error_{sport}", f"{now_iso} {g['id']} {str(e)[:120]}"))
            continue
        # Completeness check (2026-10-28): a box score whose players don't add up to the team's
        # score is missing players. Grading from it turns real results into fake voids, as the
        # manual grade did for Paul Reed (22 pts) and Tage Thompson. Hold the game; retry next cycle.
        ok_box, why_box = box_complete(sport, box, g)
        if not ok_box:
            con.execute("insert or replace into meta(k,v) values(?,?)",
                        (f"feed_incomplete_{sport}_{g['id']}", f"{now_iso} {g['away']} @ {g['home']}: {why_box}"))
            continue
        con.execute("insert or replace into game_results values(?,?,?,?,?,?,?,?,?)",
                    (sport, day, g["home"], g["away"], g["hs"], g["as"], poss, g["id"], now_iso))
        for team, lines in box.items():
            for ln in lines:
                pn = _norm(ln["player"])
                if not pn:
                    continue
                con.execute("insert or replace into box_lines values(?,?,?,?,?,?,?)",
                            (sport, day, g["id"], team, ln["player"], pn, json.dumps(ln)))
                con.execute("insert or replace into player_team values(?,?,?,?)", (sport, pn, team, now_iso))
        n += 1
    con.commit()
    return n


def _initial_last(s):
    parts = _norm(s).split()
    return f"{parts[0][0]} {parts[-1]}" if len(parts) >= 2 else _norm(s)


def grade_props(con, sport, now_iso, lookback_days=3, limit=400):
    """Settle pending NBA/NHL props from stored box lines. Void on DNP, push on exact line."""
    _ensure(con)
    import jerry_grade as jg
    res = jg.NameResolver(con)
    statmap = NBA_PROP_STAT if sport == "NBA" else NHL_PROP_STAT
    pend = [dict(r) for r in con.execute(
        """select * from bets where result='pending' and sport=? and market like 'player_%'
             and commence < ? order by id limit ?""", (sport, now_iso, limit))]
    graded = voided = quar = 0
    for b in pend:
        try:
            stat = statmap.get(b["market"])
            if not stat:
                res.quarantine(b["id"], sport, b["player"], b["market"], "market not gradeable", now_iso); quar += 1
                continue
            day = (b["commence"] or "")[:10]
            # the game's box lines: match on the two teams in the bet's game string, same date (+/-1 for UTC rollover)
            try:
                away, home = [x.strip() for x in (b["game"] or "").split("@")]
            except ValueError:
                res.quarantine(b["id"], sport, b["player"], b["market"], "bad game string", now_iso); quar += 1
                continue
            # Bets carry a UTC kickoff; the feeds date games by US local date. An 8pm ET start
            # is the next UTC day, so look one day either side and pin the exact matchup
            # (2026-10-27: every game from 8pm ET on was silently left ungraded).
            d0 = datetime.fromisoformat(day)
            lo, hi = (d0 - timedelta(days=1)).strftime("%Y-%m-%d"), (d0 + timedelta(days=1)).strftime("%Y-%m-%d")
            hk, ak = _team_key(home), _team_key(away)
            games = [g for g in con.execute("""select source_id, game_date, home, away from game_results
                                               where sport=? and game_date between ? and ?""", (sport, lo, hi))
                     if {_team_key(g["home"]), _team_key(g["away"])} == {hk, ak}]
            if not games:
                continue                                   # game not ingested yet; stays pending
            games.sort(key=lambda g: abs((datetime.fromisoformat(g["game_date"]) - d0).days))
            rows = con.execute("select * from box_lines where sport=? and source_id=?", (sport, games[0]["source_id"])).fetchall()
            if not rows:
                continue                                   # game not ingested yet; stays pending
            cands = {r["player"]: r for r in rows}
            feed = res.resolve(sport, b["player"], list(cands.keys()), now_iso)
            if feed and feed not in cands:
                # 2026-11-19: the alias cache returned a name from an earlier game that is not in this
                # box (KeyError 'Andrew Nembhard' left 11 props stuck). Match fresh against this box only.
                res.con.execute("delete from player_alias where sport=? and book_name=?", (sport, jg._norm(b["player"])))
                feed = res.resolve(sport, b["player"], list(cands.keys()), now_iso)
            if not feed:
                sn = (_norm(b["player"]).split() or [""])[-1]
                if sn and not any((_norm(c).split() or [""])[-1] == sn for c in cands) and len(cands) >= 16:
                    # complete box (16+ players), nobody with his surname: he did not dress. Books void it.
                    con.execute("""update bets set result='V', pnl=0, graded_ts=?, note=coalesce(note,'')||? where id=?""",
                                (now_iso, " | void: not in the box score (inactive)", b["id"]))
                    graded += 1; voided += 1
                    continue
                res.quarantine(b["id"], sport, b["player"], b["market"], "player not in either team's box", now_iso); quar += 1
                continue
            ln = json.loads(cands[feed]["stats"])
            val = ln.get(stat)
            r = jg.settle_prop(b["market"] if sport == "NFL" else "player_line", b["selection"], b["line"], val,
                               played=bool(ln.get("played")))
            if r is None:
                res.quarantine(b["id"], sport, b["player"], b["market"], "stat missing in box", now_iso); quar += 1
                continue
            pnl = {"W": b["stake"] * (b["price"] - 1), "L": -b["stake"], "P": 0.0, "V": 0.0}[r]
            con.execute("""update bets set result=?, pnl=?, graded_ts=?, note=coalesce(note,'')||? where id=?""",
                        (r, round(pnl, 4), now_iso, f" | settled {val} vs {b['line']}", b["id"]))
            graded += 1; voided += (r == "V")
        except Exception as e:                           # noqa: BLE001
            res.quarantine(b["id"], sport, b["player"], b["market"], f"grading error: {str(e)[:100]}", now_iso); quar += 1
    con.commit()
    return {"graded": graded, "voided": voided, "quarantined": quar}


# ---------------------------------------------------- roster cross-check (#5)

def player_team(con, sport, player):
    _ensure(con)
    pn = _norm(player)
    r = con.execute("select team from player_team where sport=? and player_norm=?", (sport, pn)).fetchone()
    if r:
        return r[0]
    il = _initial_last(player)
    best = None
    for row in con.execute("select player_norm, team, seen_ts from player_team where sport=? order by seen_ts desc", (sport,)):
        if _norm(row[0]) == pn:          # keys stored before suffixes were dropped
            return row[1]
        if best is None and _initial_last(row[0]) == il:
            best = row[1]
    return best


NBA_MIN_MINUTES = 12.0     # below this a rotation player's counting-stat line is mostly noise


def active_status(con, sport, player):
    """Did this player play real minutes in his team's most recent game?

    Returns (status, minutes): 'active', 'low' (NBA under NBA_MIN_MINUTES), 'dnp'
    (on the team but absent from, or did-not-play in, the last box score), or
    'unknown' (no team on file — never blocks, only tags).

    Built after 2026-10-26, when three of ten card bets (Gui Santos, Ryan Rollins,
    Ben Jones) were on players who did not play. A soft-book edge on a bench player
    often exists because sharper books already know he is out.
    """
    _ensure(con)
    team = player_team(con, sport, player)
    if not team:
        return "unknown", None
    tk = _team_key(team)
    last = None
    for sid, gd, h, a in con.execute("""select source_id, game_date, home, away from game_results where sport=?
                                        order by game_date desc limit 80""", (sport,)):
        if tk in (_team_key(h), _team_key(a)):
            last = sid
            break
    if not last:
        return "unknown", None
    pn, il = _norm(player), _initial_last(player)
    row = None
    for r in con.execute("select player_norm, stats from box_lines where sport=? and source_id=?", (sport, last)):
        if r[0] == pn or _norm(r[0]) == pn or _initial_last(r[0]) == il:
            row = r
            break
    if not row:
        return "dnp", None
    try:
        st = json.loads(row[1])
    except Exception:
        return "unknown", None
    if not st.get("played"):
        return "dnp", 0.0
    mins = st.get("min")
    if sport == "NBA" and mins is not None and float(mins) < NBA_MIN_MINUTES:
        return "low", float(mins)
    return "active", (float(mins) if mins is not None else None)


def label_ok(con, sport, player, home, away):
    """True if the player's last known team is one of the two in the event, or unknown.

    Unknown returns True — never block a bet on missing data — but the caller
    should mark it as unverified. A known mismatch returns False.
    """
    t = player_team(con, sport, player)
    if not t:
        return None
    return _team_key(t) in (_team_key(home), _team_key(away))


def nfl_player_team_from_frame(con, df, now_iso):
    """Populate the roster cache for NFL from the nflverse weekly frame already loaded for grading."""
    _ensure(con)
    name_col = "player_display_name" if "player_display_name" in df.columns else "player_name"
    if "recent_team" in df.columns:
        tcol = "recent_team"
    elif "team" in df.columns:
        tcol = "team"
    else:
        return 0
    latest = df.sort_values("week").groupby(name_col).tail(1)
    n = 0
    for _, r in latest.iterrows():
        con.execute("insert or replace into player_team values(?,?,?,?)", ("NFL", _norm(r[name_col]), str(r[tcol]), now_iso))
        n += 1
    con.commit()
    return n



ESPN_NHL = "https://site.api.espn.com/apis/site/v2/sports/hockey/nhl"
OUT_STATUSES = ("out", "suspension", "suspended", "injured reserve", "ir")
DOUBT_STATUSES = ("doubtful", "questionable", "day-to-day", "game time decision", "gtd")


def ingest_injuries(con, sport, now_iso):
    """Today's injury report into table `injuries`. Shapes are parsed defensively; anything
    unexpected is recorded in meta 'injuries_error_<sport>' rather than guessed."""
    _ensure(con)
    con.execute("""create table if not exists injuries(sport text, player_norm text, player text, team text,
                   status text, detail text, ts text, primary key(sport, player_norm))""")
    base = ESPN_NBA if sport == "NBA" else ESPN_NHL
    data = _get_json(f"{base}/injuries")
    teams = data.get("injuries") or data.get("teams") or []
    n = 0
    con.execute("delete from injuries where sport=?", (sport,))
    for t in teams:
        tname = (t.get("team") or {}).get("displayName") or t.get("displayName") or ""
        for inj in t.get("injuries", []) or []:
            ath = inj.get("athlete") or {}
            name = ath.get("displayName") or ath.get("fullName") or ""
            status = str(inj.get("status") or (inj.get("type") or {}).get("description") or "").strip()
            if not name or not status:
                continue
            detail = str(inj.get("shortComment") or inj.get("longComment") or "")[:160]
            team = tname or ((ath.get("team") or {}).get("displayName") or "")
            con.execute("insert or replace into injuries values(?,?,?,?,?,?,?)",
                        (sport, _norm(name), name, team, status, detail, now_iso))
            n += 1
    con.commit()
    return n


def injury_status(con, sport, player):
    """'out', 'doubtful' (incl. questionable / day-to-day) or None."""
    try:
        r = con.execute("select status from injuries where sport=? and player_norm=?", (sport, _norm(player))).fetchone()
    except Exception:
        return None
    if not r:
        return None
    s = str(r[0]).lower()
    if any(x in s for x in OUT_STATUSES):
        return "out"
    if any(x in s for x in DOUBT_STATUSES):
        return "doubtful"
    return None


# ---------- C. minutes-and-role projection (NBA) / per-game rate (NHL) ----------
PROJ_STAT = {"player_points": "pts", "player_rebounds": "reb", "player_assists": "ast", "player_threes": "fg3m", "player_blocks": "blk",
             "player_shots_on_goal": "sog", "player_goals": "goals"}


def _recent_lines(con, sport, player, n=6):
    pn, il = _norm(player), _initial_last(player)
    out = []
    for gd, st, pnorm in con.execute("""select gr.game_date, bl.stats, bl.player_norm from box_lines bl join game_results gr
                                         using(sport, source_id) where bl.sport=? order by gr.game_date desc""", (sport,)):
        if pnorm == pn or _norm(pnorm) == pn or _initial_last(pnorm) == il:
            try:
                out.append(json.loads(st))
            except Exception:
                continue
            if len(out) >= n:
                break
    return out


def prop_check(con, sport, player, market, selection, line):
    """Does the player's recent role support this side? Returns dict:
       proj, p_side, verdict ('agrees' | 'neutral' | 'disagrees' | None), games, minutes, role_change(bool), note.

    NBA: recency-weighted minutes x per-minute rate. NHL: recency-weighted per-game rate.
    role_change = the line sits far above what this player's recent role produces — the market is
    pricing news (a new starter, a teammate out) that recent box scores can't see. Built after
    Paul Reed: 12.5-point line on a ~4-point role, the Under looked like value, he started and scored 22.
    """
    stat = PROJ_STAT.get(market)
    res = {"proj": None, "p_side": None, "verdict": None, "games": 0, "minutes": None, "role_change": False, "note": ""}
    if not stat or line is None:
        return res
    lines = [l for l in _recent_lines(con, sport, player) if l.get("played")]
    res["games"] = len(lines)
    if len(lines) < 3:
        res["note"] = f"only {len(lines)} recent games on file"
        return res
    w = [0.8 ** i for i in range(len(lines))]
    vals = [float(l.get(stat) or 0) for l in lines]
    per_game = sum(v * wi for v, wi in zip(vals, w)) / sum(w)
    if sport == "NBA":
        mins = [float(l.get("min") or 0) for l in lines]
        m = sum(x * wi for x, wi in zip(mins, w)) / sum(w)
        tot_min = sum(mins)
        rate = sum(vals) / tot_min if tot_min > 0 else 0.0
        proj = m * rate
        res["minutes"] = round(m, 1)
    else:
        proj = per_game
    res["proj"] = round(proj, 2)
    L = float(line)
    if per_game > 0 and L >= max(1.6 * per_game, per_game + 4.0) and stat == "pts":
        res["role_change"] = True
    elif per_game > 0 and L >= max(1.6 * per_game, per_game + 2.0) and stat in ("reb", "ast", "sog", "blk"):
        res["role_change"] = True
    # count stats ~ Poisson-ish; points ~ normal with sd ~ 0.35 * mean
    import math as _m
    if stat == "pts":
        sd = max(0.35 * proj, 2.5)
        z = (L + 0.5 - proj) / sd if abs(L - round(L)) < 1e-9 else (L - proj) / sd
        p_over = 1 - 0.5 * (1 + _m.erf(z / _m.sqrt(2)))
    else:
        lam = max(proj, 0.05); k = int(_m.floor(L))
        cdf = sum(_m.exp(-lam) * lam ** i / _m.factorial(i) for i in range(k + 1))
        p_over = 1 - cdf
    sel = (selection or "").lower()
    p_side = p_over if sel in ("over", "yes") else 1 - p_over
    res["p_side"] = round(p_side, 3)
    res["verdict"] = "agrees" if p_side >= 0.53 else "disagrees" if p_side < 0.47 else "neutral"
    res["note"] = (f"recent role: {res['minutes']} min, " if res["minutes"] is not None else "recent role: ") + \
                  f"{per_game:.1f} {stat}/game -> proj {proj:.1f} vs line {L:g}"
    return res

SEASON_START = {"NBA": (10, 15), "NHL": (10, 1)}   # (month, day): safely before opening night


def run(con, now, sports=("NBA", "NHL"), days_back=2):
    """Ingest the last few days and grade. Returns a report dict.

    The first run of a season backfills every day since opening night (once, marked in
    meta), so the NBA model fits on the whole season instead of the last two days."""
    rep = {}
    for sp in sports:
        try:
            got = 0
            span = days_back
            yr = now.year if now.month >= 8 else now.year - 1
            key = f"feeds_backfill_{sp}_{yr}"
            done = con.execute("select v from meta where k=?", (key,)).fetchone()
            if not done:
                m, d = SEASON_START.get(sp, (10, 1))
                span = max(days_back, (now - datetime(yr, m, d, tzinfo=UTC)).days)
            for k in range(span, -1, -1):
                day = (now - timedelta(days=k)).strftime("%Y-%m-%d")
                got += ingest_day(con, sp, day, now.isoformat(timespec="seconds"))
            try:
                inj_n = ingest_injuries(con, sp, now.isoformat(timespec="seconds"))
            except Exception as _e:                      # noqa: BLE001
                inj_n = f"error {str(_e)[:60]}"
                con.execute("insert or replace into meta(k,v) values(?,?)", (f"injuries_error_{sp}", f"{now.isoformat(timespec='seconds')} {str(_e)[:140]}"))
            g = grade_props(con, sp, now.isoformat(timespec="seconds"))
            if not done:
                con.execute("insert or replace into meta(k,v) values(?,?)", (key, f"{now.isoformat(timespec='seconds')} {got} games over {span} days"))
                con.commit()
            rep[sp] = {"games_ingested": got, "backfill_days": span if not done else 0, "injuries": inj_n, **g}
        except Exception as e:                           # noqa: BLE001
            rep[sp] = {"error": str(e)[:160]}
            try:
                con.execute("insert or replace into meta(k,v) values(?,?)", (f"feed_error_{sp}", f"{now.isoformat(timespec='seconds')} {str(e)[:150]}"))
                con.commit()
            except sqlite3.Error:
                pass
    return rep
'''

_SIGNALS_SRC = r'''"""
jerry_signals.py — the learning layer for KRONOS (2026-10-29).

KRONOS's reasoning used to be rules Claude wrote. This module makes it measure itself:

  capture()        every signal's value on every edge and paper bet (stored as JSON on the bet)
  fit_weights()    per-signal weights learned from graded results, starting at ZERO; a signal
                   only moves a price once it has 20+ graded spots and shows an effect
  adjust()         market fair price -> shifted by measured signal weights (capped)
  reports          signal scorecard, calibration, loss autopsy, timing, contradictions
  sim_prop()       NBA game-script simulation (blowout / overtime / pace) for props
  data feeds       dropping odds (own tape), DK public-betting-trends articles, nflverse snap
                   counts + injuries, NFL positional matchups, Open-Meteo weather, ESPN soccer grading

Nothing here changes a pick on day one: unproven signals have weight 0 by construction.
"""
from __future__ import annotations

import csv
import html as _html
import io
import json
import math
import random
import re
import urllib.request
from datetime import datetime, timedelta, timezone

UTC = timezone.utc
UA = {"User-Agent": "Mozilla/5.0 (KRONOS desk)"}
GRADUATE_N = 20          # owner's rule: 20 spots before a feature can make a play
MAX_SHIFT_LOGIT = 0.25   # total adjustment cap (~6pp at a 50% price)
L2 = 20.0                # strong shrinkage: weights must be earned


def _get(url, timeout=25, text=False):
    with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=timeout) as r:
        b = r.read().decode("utf-8", "replace")
    return b if text else json.loads(b)


def _norm(s):
    s = re.sub(r"[^a-z ]", "", " ".join(str(s).lower().replace(".", " ").replace("-", " ").split())).strip()
    p = s.split()
    while len(p) > 2 and p[-1] in ("jr", "sr", "ii", "iii", "iv", "v"):
        p = p[:-1]
    return " ".join(p)


def _imp(dec):
    try:
        d = float(dec)
        return 1.0 / d if d > 1 else None
    except (TypeError, ValueError):
        return None


def _american(dec):
    d = float(dec)
    return (d - 1) * 100 if d >= 2 else -100 / (d - 1)


def _cents(dec_a, dec_b):
    """Line-movement 'cents' the way bettors count them: +100 and -100 are the same price, so
    +110 -> -105 is 15 cents, not 215."""
    x, y = _american(dec_a), _american(dec_b)
    if (x >= 100) == (y >= 100):
        return abs(x - y)
    return abs(abs(x) - 100) + abs(abs(y) - 100)


def _ensure(con):
    con.executescript("""
    create table if not exists nfl_snaps(season int, week int, team text, player_norm text, player text,
        position text, off_pct real, primary key(season, week, team, player_norm));
    create table if not exists nfl_inj(season int, week int, team text, player_norm text, player text,
        status text, primary key(season, week, team, player_norm));
    create table if not exists nfl_pos_def(season int, team text, position text, stat text, allowed_pg real,
        league_pg real, n int, primary key(season, team, position, stat));
    create table if not exists weather(event_id text primary key, ts text, wind_mph real, precip_mm real,
        temp_c real, dome int);
    create table if not exists soccer_box(source_id text, game_date text, team text, player_norm text,
        player text, goals real, assists real, primary key(source_id, team, player_norm));
    create table if not exists soccer_results(source_id text primary key, league text, game_date text,
        home text, away text, hs int, as_ int, ts text);
    """)
    cols = {r[1] for r in con.execute("pragma table_info(bets)")}
    if "signals" not in cols:
        con.execute("alter table bets add column signals text")


def _meta(con, k, v):
    con.execute("insert or replace into meta(k,v) values(?,?)", (k, v if isinstance(v, str) else json.dumps(v)))


def _meta_get(con, k):
    r = con.execute("select v from meta where k=?", (k,)).fetchone()
    return r[0] if r else None


# ======================================================================= data: dropping odds
def dropping(con, event_id, market, outcome, player, line):
    """Average across books of the change in implied probability since open, for this side.
    Positive = the price has shortened (money came in on this side). Returns (pct_drop, cents, n_books)."""
    rows = con.execute("""select o.book, o.price op, l.price np from opens o join last_quote l
                          on l.event_id=o.event_id and l.book=o.book and l.market=o.market and l.outcome=o.outcome
                          and l.player=o.player and coalesce(l.line,-999)=coalesce(o.line,-999)
                          where o.event_id=? and o.market=? and o.outcome=? and o.player=?
                          and coalesce(o.line,-999)=coalesce(?, -999)""",
                       (event_id, market, outcome, player or "", line)).fetchall()
    drops, cents = [], None
    for bk, op, np_ in rows:
        a, b = _imp(op), _imp(np_)
        if a and b:
            drops.append((b - a) / a)
            if bk == "pinnacle":
                try:
                    cents = _cents(op, np_) * (1 if b > a else -1)
                except ZeroDivisionError:
                    pass
    if not drops:
        return None, cents, 0
    return sum(drops) / len(drops), cents, len(drops)


# ======================================================================= data: DK public betting trends
_PCT = re.compile(r"(\d{1,3})%\s*/\s*(\d{1,3})%")


def parse_trends(page):
    """DK Network 'Public Betting Trends' article -> [(team_a, team_b, market, bets_a, bets_b, handle_a, handle_b)].
    Table header: Market | Team A (ABR) | Team B (ABR) | Bets % | Handle %; cells like '44% / 56%'."""
    out = []
    for tbl in re.findall(r"<table.*?</table>", page, flags=re.S | re.I):
        rows = [[_html.unescape(re.sub(r"<[^>]+>", "", c)).strip()
                 for c in re.findall(r"<t[hd][^>]*>(.*?)</t[hd]>", tr, flags=re.S | re.I)]
                for tr in re.findall(r"<tr[^>]*>(.*?)</tr>", tbl, flags=re.S | re.I)]
        if not rows or len(rows[0]) < 5 or "bets" not in rows[0][3].lower():
            continue
        ta, tb = re.sub(r"\s*\(.*?\)", "", rows[0][1]).strip(), re.sub(r"\s*\(.*?\)", "", rows[0][2]).strip()
        for r in rows[1:]:
            if len(r) < 5:
                continue
            m1, m2 = _PCT.search(r[3]), _PCT.search(r[4])
            if not (m1 and m2):
                continue
            mk = {"moneyline": "h2h", "spread": "spreads", "total": "totals", "puck line": "spreads",
                  "run line": "spreads"}.get(r[0].strip().lower())
            if mk:
                out.append((ta, tb, mk, float(m1.group(1)), float(m1.group(2)), float(m2.group(1)), float(m2.group(2))))
    return out


def ingest_trends(con, now):
    """Pull recent 'public betting trends' posts from DK Network (WordPress REST) into the splits table."""
    after = (now - timedelta(hours=30)).strftime("%Y-%m-%dT%H:%M:%S")
    try:
        posts = _get(f"https://dknetwork.draftkings.com/wp-json/wp/v2/posts?search=public%20betting%20trends"
                     f"&per_page=20&after={after}&_fields=title,link,content,modified")
    except Exception as e:                                        # noqa: BLE001
        _meta(con, "trends_status", f"{now.isoformat(timespec='seconds')} fetch failed: {str(e)[:120]}")
        return 0
    if not isinstance(posts, list):
        _meta(con, "trends_status", f"{now.isoformat(timespec='seconds')} unexpected reply from DK Network")
        return 0
    con.execute("""create table if not exists splits(event_id text, market text, outcome text, line real,
                   source text, handle_pct real, bets_pct real, ts text, url text,
                   primary key(event_id, market, outcome, source))""")
    lo, hi = (now - timedelta(hours=4)).isoformat(timespec="seconds"), (now + timedelta(hours=40)).isoformat(timespec="seconds")
    evs = list(con.execute("select event_id, home, away from events where commence>? and commence<?", (lo, hi)))
    nick = lambda t: _norm(t).split()[-1] if _norm(t) else ""
    n = 0
    for p in posts:
        for ta, tb, mk, ba, bb, ha, hb in parse_trends(p.get("content", {}).get("rendered", "")):
            na, nb = nick(ta), nick(tb)
            for eid, home, away in evs:
                if {nick(home), nick(away)} == {na, nb}:
                    side_a = home if nick(home) == na else away
                    side_b = away if side_a == home else home
                    if mk == "totals":
                        side_a, side_b = "Over", "Under"
                    for o, bets, handle in ((side_a, ba, ha), (side_b, bb, hb)):
                        con.execute("insert or replace into splits values(?,?,?,?,?,?,?,?,?)",
                                    (eid, mk, o, None, "dk_trends", handle, bets, now.isoformat(timespec="seconds"), p.get("link")))
                        n += 1
    _meta(con, "trends_status", f"{now.isoformat(timespec='seconds')} {len(posts)} posts, {n} split rows matched")
    return n


# ======================================================================= data: NFL usage + injuries + matchups
NFLV = "https://github.com/nflverse/nflverse-data/releases/download"


def _csv(url):
    with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=60) as r:
        return list(csv.DictReader(io.StringIO(r.read().decode("utf-8", "replace"))))


def ingest_nfl(con, season, now):
    """Snap counts, injury reports and positional defense from nflverse (free). Every 6 hours."""
    last = _meta_get(con, "nfl_usage_ts")
    if last and (now - datetime.fromisoformat(last)).total_seconds() < 6 * 3600:
        return _meta_get(con, "nfl_usage_status")
    _meta(con, "nfl_usage_ts", now.isoformat(timespec="seconds"))
    rep = []
    try:
        rows = _csv(f"{NFLV}/snap_counts/snap_counts_{season}.csv")
        for r in rows:
            try:
                con.execute("insert or replace into nfl_snaps values(?,?,?,?,?,?,?)",
                            (int(r["season"]), int(r["week"]), r["team"], _norm(r["player"]), r["player"],
                             r.get("position"), float(r.get("offense_pct") or 0)))
            except (KeyError, ValueError):
                continue
        rep.append(f"snaps {len(rows)}")
    except Exception as e:                                        # noqa: BLE001
        rep.append(f"snaps failed: {str(e)[:60]}")
    try:
        rows = _csv(f"{NFLV}/injuries/injuries_{season}.csv")
        for r in rows:
            try:
                con.execute("insert or replace into nfl_inj values(?,?,?,?,?,?)",
                            (int(r["season"]), int(r["week"]), r["team"], _norm(r["full_name"]), r["full_name"],
                             r.get("report_status") or ""))
            except (KeyError, ValueError):
                continue
        rep.append(f"injuries {len(rows)}")
    except Exception as e:                                        # noqa: BLE001
        rep.append(f"injuries failed: {str(e)[:60]}")
    try:
        rows = _csv(f"{NFLV}/stats_player/stats_player_week_{season}.csv")
        agg = {}
        for r in rows:
            pos, opp = r.get("position"), r.get("opponent_team")
            if pos not in ("QB", "RB", "WR", "TE") or not opp:
                continue
            for stat in ("passing_yards", "rushing_yards", "receiving_yards", "receptions"):
                try:
                    v = float(r.get(stat) or 0)
                except ValueError:
                    continue
                k = (opp, pos, stat)
                a = agg.setdefault(k, [0.0, set()])
                a[0] += v; a[1].add(r.get("week"))
        league = {}
        for (opp, pos, stat), (tot, wks) in agg.items():
            league.setdefault((pos, stat), []).append(tot / max(len(wks), 1))
        for (opp, pos, stat), (tot, wks) in agg.items():
            lg = league[(pos, stat)]
            con.execute("insert or replace into nfl_pos_def values(?,?,?,?,?,?,?)",
                        (season, opp, pos, stat, tot / max(len(wks), 1), sum(lg) / len(lg), len(wks)))
        rep.append(f"positional defense {len(agg)} rows")
    except Exception as e:                                        # noqa: BLE001
        rep.append(f"matchups failed: {str(e)[:60]}")
    st = f"{now.isoformat(timespec='seconds')} " + " | ".join(rep)
    _meta(con, "nfl_usage_status", st)
    con.commit()
    return st


def nfl_role(con, player):
    """(avg offense snap % over the last two weeks on file, latest injury status) for a player."""
    pn = _norm(player)
    snaps = [r[0] for r in con.execute("""select off_pct from nfl_snaps where player_norm=?
                                          order by season desc, week desc limit 2""", (pn,))]
    inj = con.execute("select status from nfl_inj where player_norm=? order by season desc, week desc limit 1", (pn,)).fetchone()
    return (sum(snaps) / len(snaps) if snaps else None), (inj[0] if inj else None)


NFL_STAT = {"player_pass_yds": "passing_yards", "player_rush_yds": "rushing_yards",
            "player_reception_yds": "receiving_yards", "player_receptions": "receptions"}



NFL_ABBR = {"Arizona Cardinals": "ARI", "Atlanta Falcons": "ATL", "Baltimore Ravens": "BAL", "Buffalo Bills": "BUF",
            "Carolina Panthers": "CAR", "Chicago Bears": "CHI", "Cincinnati Bengals": "CIN", "Cleveland Browns": "CLE",
            "Dallas Cowboys": "DAL", "Denver Broncos": "DEN", "Detroit Lions": "DET", "Green Bay Packers": "GB",
            "Houston Texans": "HOU", "Indianapolis Colts": "IND", "Jacksonville Jaguars": "JAX", "Kansas City Chiefs": "KC",
            "Las Vegas Raiders": "LV", "Los Angeles Chargers": "LAC", "Los Angeles Rams": "LA", "Miami Dolphins": "MIA",
            "Minnesota Vikings": "MIN", "New England Patriots": "NE", "New Orleans Saints": "NO", "New York Giants": "NYG",
            "New York Jets": "NYJ", "Philadelphia Eagles": "PHI", "Pittsburgh Steelers": "PIT", "San Francisco 49ers": "SF",
            "Seattle Seahawks": "SEA", "Tampa Bay Buccaneers": "TB", "Tennessee Titans": "TEN", "Washington Commanders": "WAS"}


def nfl_player_context(con, player, home, away):
    """(position, opponent abbreviation) for an NFL player from the latest snap-count row."""
    r = con.execute("select team, position from nfl_snaps where player_norm=? order by season desc, week desc limit 1",
                    (_norm(player),)).fetchone()
    if not r:
        return None, None
    ha, aa = NFL_ABBR.get(home), NFL_ABBR.get(away)
    opp = aa if r[0] == ha else ha if r[0] == aa else None
    return r[1], opp

def nfl_matchup(con, season, opp_team_abbr, position, market):
    stat = NFL_STAT.get(market)
    if not stat or not opp_team_abbr or not position:
        return None
    r = con.execute("select allowed_pg, league_pg, n from nfl_pos_def where season=? and team=? and position=? and stat=?",
                    (season, opp_team_abbr, position, stat)).fetchone()
    if not r or not r[1] or r[2] < 3:
        return None
    return r[0] / r[1]


# ======================================================================= data: NFL weather
STADIUM = {   # team: (lat, lon, dome/closed roof usually)
    "Arizona Cardinals": (33.528, -112.263, 1), "Atlanta Falcons": (33.755, -84.401, 1), "Baltimore Ravens": (39.278, -76.623, 0),
    "Buffalo Bills": (42.774, -78.787, 0), "Carolina Panthers": (35.226, -80.853, 0), "Chicago Bears": (41.862, -87.617, 0),
    "Cincinnati Bengals": (39.095, -84.516, 0), "Cleveland Browns": (41.506, -81.700, 0), "Dallas Cowboys": (32.748, -97.093, 1),
    "Denver Broncos": (39.744, -105.020, 0), "Detroit Lions": (42.340, -83.046, 1), "Green Bay Packers": (44.501, -88.062, 0),
    "Houston Texans": (29.685, -95.411, 1), "Indianapolis Colts": (39.760, -86.164, 1), "Jacksonville Jaguars": (30.324, -81.637, 0),
    "Kansas City Chiefs": (39.049, -94.484, 0), "Las Vegas Raiders": (36.091, -115.184, 1), "Los Angeles Chargers": (33.953, -118.339, 1),
    "Los Angeles Rams": (33.953, -118.339, 1), "Miami Dolphins": (25.958, -80.239, 0), "Minnesota Vikings": (44.974, -93.258, 1),
    "New England Patriots": (42.091, -71.264, 0), "New Orleans Saints": (29.951, -90.081, 1), "New York Giants": (40.813, -74.074, 0),
    "New York Jets": (40.813, -74.074, 0), "Philadelphia Eagles": (39.901, -75.168, 0), "Pittsburgh Steelers": (40.447, -80.016, 0),
    "San Francisco 49ers": (37.403, -121.970, 0), "Seattle Seahawks": (47.595, -122.332, 0), "Tampa Bay Buccaneers": (27.976, -82.503, 0),
    "Tennessee Titans": (36.166, -86.771, 0), "Washington Commanders": (38.908, -76.864, 0)}


def weather_for(con, event_id, home, commence, now):
    """Wind (mph), precipitation (mm) and temperature at kickoff from Open-Meteo (free), cached 3 hours."""
    st = STADIUM.get(home)
    if not st:
        return None
    lat, lon, dome = st
    r = con.execute("select ts, wind_mph, precip_mm, temp_c, dome from weather where event_id=?", (event_id,)).fetchone()
    if r and (now - datetime.fromisoformat(r[0])).total_seconds() < 3 * 3600:
        return {"wind_mph": r[1], "precip_mm": r[2], "temp_c": r[3], "dome": r[4]}
    if dome:
        con.execute("insert or replace into weather values(?,?,?,?,?,?)", (event_id, now.isoformat(timespec="seconds"), 0, 0, None, 1))
        return {"wind_mph": 0.0, "precip_mm": 0.0, "temp_c": None, "dome": 1}
    try:
        kick = datetime.fromisoformat(str(commence).replace("Z", "+00:00"))
        if (kick - now).days > 14:
            return None
        d = _get(f"https://api.open-meteo.com/v1/forecast?latitude={lat}&longitude={lon}"
                 f"&hourly=wind_speed_10m,precipitation,temperature_2m&wind_speed_unit=mph&timezone=UTC"
                 f"&start_date={kick.date().isoformat()}&end_date={kick.date().isoformat()}")
        hrs = d["hourly"]["time"]
        i = min(range(len(hrs)), key=lambda j: abs(datetime.fromisoformat(hrs[j]).replace(tzinfo=UTC) - kick))
        w = {"wind_mph": float(d["hourly"]["wind_speed_10m"][i]), "precip_mm": float(d["hourly"]["precipitation"][i]),
             "temp_c": float(d["hourly"]["temperature_2m"][i]), "dome": 0}
        con.execute("insert or replace into weather values(?,?,?,?,?,?)",
                    (event_id, now.isoformat(timespec="seconds"), w["wind_mph"], w["precip_mm"], w["temp_c"], 0))
        return w
    except Exception:                                             # noqa: BLE001
        return None


# ======================================================================= data: soccer results + prop grading
ESPN_SOCCER = {"EPL": "eng.1", "UCL": "uefa.champions"}


def _soccer_stat(stats, names):
    for s in stats or []:
        if str(s.get("name", "")).lower() in names or str(s.get("abbreviation", "")).lower() in names:
            try:
                return float(s.get("value") if s.get("value") is not None else s.get("displayValue"))
            except (TypeError, ValueError):
                return None
    return None


def ingest_soccer_day(con, league, day):
    """One date of finished matches. A match whose players' goals don't reconcile with the score is
    held (own goals and missing players both cause that), so a prop is never graded from a bad box."""
    code = ESPN_SOCCER[league]
    con.commit()                                   # fix-v2.0.4: no write held open across an ESPN call
    sb = _get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{code}/scoreboard?dates={day.replace('-', '')}")
    got = 0
    for ev in sb.get("events", []):
        comp = (ev.get("competitions") or [{}])[0]
        if not (comp.get("status", {}).get("type", {}).get("completed")):
            continue
        teams = {c.get("homeAway"): c for c in comp.get("competitors", [])}
        if "home" not in teams or "away" not in teams:
            continue
        home, away = teams["home"]["team"]["displayName"], teams["away"]["team"]["displayName"]
        hs, as_ = int(teams["home"].get("score") or 0), int(teams["away"].get("score") or 0)
        con.commit()                               # fix-v2.0.4: no write held open across an ESPN call
        sm = _get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{code}/summary?event={ev['id']}")
        lines, sums = [], {}
        for ros in sm.get("rosters", []):
            tname = (ros.get("team") or {}).get("displayName", "")
            for p in ros.get("roster", []):
                nm = (p.get("athlete") or {}).get("displayName")
                if not nm:
                    continue
                g = _soccer_stat(p.get("stats"), ("totalgoals", "goals", "g"))
                a = _soccer_stat(p.get("stats"), ("goalassists", "assists", "a"))
                lines.append((tname, nm, g or 0.0, a or 0.0))
                sums[tname] = sums.get(tname, 0.0) + (g or 0.0)
        if sums.get(home, -1) != hs or sums.get(away, -1) != as_:
            _meta(con, f"soccer_incomplete_{ev['id']}", f"{day} {away} @ {home}: player goals {sums} vs score {hs}-{as_}")
            continue
        con.execute("insert or replace into soccer_results values(?,?,?,?,?,?,?,?)",
                    (ev["id"], league, day, home, away, hs, as_, datetime.now(UTC).isoformat(timespec="seconds")))
        for tname, nm, g, a in lines:
            con.execute("insert or replace into soccer_box values(?,?,?,?,?,?,?)", (ev["id"], day, tname, _norm(nm), nm, g, a))
        got += 1
    return got


def grade_soccer(con, now):
    """Settle pending EPL/UCL anytime-goalscorer and assists props from reconciled ESPN boxes."""
    _ensure(con)
    graded = 0
    for lg in ESPN_SOCCER:
        for k in range(3, -1, -1):
            day = (now - timedelta(days=k)).date().isoformat()
            try:
                ingest_soccer_day(con, lg, day)
            except Exception as e:                                # noqa: BLE001
                _meta(con, f"soccer_feed_error_{lg}", f"{now.isoformat(timespec='seconds')} {str(e)[:120]}")
    for b in con.execute("""select * from bets where sport in ('EPL','UCL') and result='pending'
                            and market in ('player_goal_scorer_anytime','player_assists') and commence<?""",
                         ((now - timedelta(hours=3)).isoformat(timespec="seconds"),)).fetchall():
        day = str(b["commence"])[:10]
        d0 = datetime.fromisoformat(day)
        lo, hi = (d0 - timedelta(days=1)).date().isoformat(), (d0 + timedelta(days=1)).date().isoformat()
        try:
            away, home = [x.strip() for x in str(b["game"]).split("@")]
        except ValueError:
            continue
        nick = lambda t: _norm(t).split()[-1] if _norm(t) else ""
        m = [r for r in con.execute("select * from soccer_results where game_date between ? and ?", (lo, hi))
             if {nick(r["home"]), nick(r["away"])} == {nick(home), nick(away)}]
        if not m:
            continue
        row = con.execute("select * from soccer_box where source_id=? and player_norm=?", (m[0]["source_id"], _norm(b["player"]))).fetchone()
        if not row:
            continue                                             # not in a reconciled box: unknown, stays pending
        if b["market"] == "player_goal_scorer_anytime":
            res = "W" if (row["goals"] >= 1) == (b["selection"] == "Yes") else "L"
            val = row["goals"]
        else:
            v, L = row["assists"], float(b["line"] or 0.5)
            res = "P" if v == L else ("W" if (v > L) == (b["selection"] == "Over") else "L")
            val = v
        pnl = b["stake"] * (b["price"] - 1) if res == "W" else (-b["stake"] if res == "L" else 0.0)
        con.execute("update bets set result=?, pnl=?, graded_ts=?, note=coalesce(note,'')||? where id=?",
                    (res, pnl, now.isoformat(timespec="seconds"), f" | settled {val:g} (ESPN soccer)", b["id"]))
        graded += 1
    con.commit()
    return graded


# ======================================================================= NBA game-script simulation
def sim_prop(proj, line, side, spread=None, total=None, stat="pts", n=4000, seed=7):
    """Probability the side wins once game script is simulated: margin ~ N(spread, 12), total ~ N(total, 16).
    Blowouts (|margin| > 18) cut a starter's minutes ~15%; overtime (|margin| < 1, ~6% of games) adds ~10%;
    a higher-scoring game lifts counting stats in proportion. Points ~ Normal, counts ~ Poisson."""
    if proj is None or line is None:
        return None
    rnd = random.Random(seed)
    base_total = total or 225.0
    wins = 0
    for _ in range(n):
        m = rnd.gauss(spread or 0.0, 12.0)
        t = rnd.gauss(base_total, 16.0)
        f = 1.0
        if abs(m) > 18:
            f *= 0.85
        elif abs(m) < 1 and rnd.random() < 0.5:
            f *= 1.10
        f *= max(0.7, min(1.3, t / base_total))
        lam = max(proj * f, 0.05)
        if stat == "pts":
            x = rnd.gauss(lam, max(0.35 * lam, 2.5))
        else:
            # Poisson draw
            L_, k, p = math.exp(-lam), 0, 1.0
            while True:
                p *= rnd.random()
                if p <= L_:
                    break
                k += 1
            x = k
        over = x > line
        wins += 1 if (over if side in ("Over", "Yes") else not over) else 0
    return wins / n


# ======================================================================= signal capture
SIGNALS = ["drop_pct", "tape_cents", "steam", "rlm", "dk_gap", "shade_pp", "proj_p", "sim_p", "role_change",
           "injury_q", "snap_pct", "matchup", "wind_mph", "precip_mm", "hours", "edge", "n_books", "is_fav", "is_home"]


def capture(con, ev, market, outcome, player, line, price, fair, extra=None):
    """Every signal's value for one edge. Stored on the paper bet so its value can be measured later."""
    extra = extra or {}
    s = {k: None for k in SIGNALS}
    try:
        dp, cents, nb = dropping(con, ev["event_id"], market, outcome, player, line)
        s["drop_pct"], s["tape_cents"] = (None if dp is None else round(dp, 4)), (None if cents is None else round(cents, 1))
    except Exception:                                             # noqa: BLE001
        pass
    sig = extra.get("sig") or {}
    s["steam"] = (sig.get("steam_for") or 0) - (sig.get("steam_against") or 0) if sig else None
    s["rlm"] = 1 if sig.get("rlm") else (0 if sig else None)
    s["dk_gap"] = sig.get("dk_gap")
    s["shade_pp"] = sig.get("shade_pp")
    pc = extra.get("pc") or {}
    s["proj_p"] = pc.get("p_side")
    s["role_change"] = 1 if pc.get("role_change") else (0 if pc else None)
    s["injury_q"] = 1 if extra.get("injury") == "doubtful" else 0
    s["snap_pct"] = extra.get("snap_pct")
    s["matchup"] = extra.get("matchup")
    w = extra.get("weather") or {}
    s["wind_mph"], s["precip_mm"] = w.get("wind_mph"), w.get("precip_mm")
    s["sim_p"] = extra.get("sim_p")
    try:
        st = datetime.fromisoformat(str(ev["commence"]).replace("Z", "+00:00"))
        s["hours"] = round((st - datetime.now(UTC)).total_seconds() / 3600, 2)
    except Exception:                                             # noqa: BLE001
        pass
    s["edge"] = round(float(price) * float(fair) - 1, 4) if fair else None
    s["n_books"] = extra.get("n_books")
    if not player and market in ("h2h", "spreads"):
        s["is_home"] = 1 if outcome == ev.get("home") else 0
        s["is_fav"] = 1 if (fair or 0) > 0.5 else 0
    return s


# ======================================================================= learning
def _logit(p):
    p = min(max(p, 1e-4), 1 - 1e-4)
    return math.log(p / (1 - p))


def _graded_rows(con):
    rows = []
    for b in con.execute("""select result, fair_prob, model_prob, price, clv_pp, signals, sport, market, evidence_kind, hours_to_start
                            from bets where paper=1 and result in ('W','L') and signals is not null"""):
        try:
            sg = json.loads(b["signals"])
        except Exception:                                         # noqa: BLE001
            continue
        f = b["fair_prob"] or b["model_prob"]
        if not f:
            continue
        rows.append((1 if b["result"] == "W" else 0, float(f), sg, b))
    return rows


def _fit(rows, keys, stats, l2, iters=600, lr=1.0):
    """Logistic regression with the market fair price as offset, ridge-penalised. Returns (weights, se)."""
    w = {k: 0.0 for k in keys}
    n = max(len(rows), 1)
    def x(sg, k):
        v = sg.get(k)
        return 0.0 if v is None else (v - stats[k]["mu"]) / stats[k]["sd"]
    for _ in range(iters):
        grad = {k: 0.0 for k in keys}
        for y, f, sg, _b in rows:
            z = _logit(f) + sum(w[k] * x(sg, k) for k in keys)
            p = 1 / (1 + math.exp(-max(min(z, 30), -30)))
            for k in keys:
                grad[k] += (p - y) * x(sg, k)
        for k in keys:
            w[k] -= lr * (grad[k] + l2 * w[k]) / n
    info = {k: 0.0 for k in keys}
    for y, f, sg, _b in rows:
        z = _logit(f) + sum(w[k] * x(sg, k) for k in keys)
        p = 1 / (1 + math.exp(-max(min(z, 30), -30)))
        for k in keys:
            info[k] += p * (1 - p) * x(sg, k) ** 2
    se = {k: (1 / math.sqrt(info[k])) if info[k] > 0 else float("inf") for k in keys}
    return w, se


def fit_weights(con, now):
    """A signal graduates only when it has GRADUATE_N graded spots, actually varies, AND its effect on
    results is statistically clear (|z| >= 2 on its own, with the market price as the baseline).
    Graduated signals are then fitted together, ridge-shrunk; everything else stays at weight 0."""
    rows = _graded_rows(con)
    stats = {}
    for k in SIGNALS:
        vals = [r[2].get(k) for r in rows if r[2].get(k) is not None]
        mu = sum(vals) / len(vals) if vals else 0.0
        sd = (sum((v - mu) ** 2 for v in vals) / len(vals)) ** 0.5 if len(vals) > 1 else 0.0
        stats[k] = {"n": len(vals), "mu": mu, "sd": sd if sd > 1e-9 else 1.0, "varies": sd > 1e-9}
    status, zs = {}, {}
    for k in SIGNALS:
        if stats[k]["n"] < GRADUATE_N:
            status[k] = f"probation {stats[k]['n']}/{GRADUATE_N}"; continue
        if not stats[k]["varies"]:
            status[k] = "constant (no information)"; continue
        sub = [r for r in rows if r[2].get(k) is not None]
        w1, se1 = _fit(sub, [k], stats, l2=1.0)
        zs[k] = w1[k] / se1[k] if se1[k] not in (0, float("inf")) else 0.0
        status[k] = "graduated" if abs(zs[k]) >= 2.0 else f"no clear effect yet (z {zs[k]:+.1f})"
    live = [k for k in SIGNALS if status[k] == "graduated"]
    w = {k: 0.0 for k in SIGNALS}
    if live:
        wl, _se = _fit(rows, live, stats, l2=L2)
        w.update(wl)
    out = {"ts": now.isoformat(timespec="seconds"), "n_rows": len(rows),
           "weights": {k: round(w[k], 4) for k in SIGNALS}, "z": {k: round(v, 2) for k, v in zs.items()},
           "stats": stats, "status": status}
    _meta(con, "signal_weights", out)
    return out


def adjust(fair, signals, model=None):
    """Market fair -> fair shifted by measured signal weights. Zero weights = no change. Capped."""
    if not fair or not signals or not model:
        return fair
    w, st = model.get("weights", {}), model.get("stats", {})
    shift = 0.0
    for k, wk in w.items():
        v = signals.get(k)
        if wk and v is not None and k in st:
            shift += wk * ((v - st[k]["mu"]) / (st[k]["sd"] or 1.0))
    shift = max(-MAX_SHIFT_LOGIT, min(MAX_SHIFT_LOGIT, shift))
    z = _logit(fair) + shift
    return 1 / (1 + math.exp(-z))


def load_model(con):
    try:
        return json.loads(_meta_get(con, "signal_weights") or "null")
    except Exception:                                             # noqa: BLE001
        return None


# ======================================================================= reports
def signal_scorecard(con):
    """Per signal: graded spots where it was 'on' vs 'off', win rate, ROI and CLV for each."""
    rows = _graded_rows(con)
    out = {}
    for k in SIGNALS:
        vals = [r[2].get(k) for r in rows if r[2].get(k) is not None]
        if not vals:
            out[k] = {"n": 0}
            continue
        med = sorted(vals)[len(vals) // 2]
        on = [r for r in rows if r[2].get(k) is not None and r[2][k] > med]
        off = [r for r in rows if r[2].get(k) is not None and r[2][k] <= med]
        def summ(rs):
            if not rs:
                return None
            wins = sum(r[0] for r in rs)
            pnl = sum((r[3]["price"] - 1) if r[0] else -1 for r in rs)
            clv = [r[3]["clv_pp"] for r in rs if r[3]["clv_pp"] is not None]
            return {"n": len(rs), "win": round(wins / len(rs), 3), "roi": round(pnl / len(rs), 3),
                    "clv": round(sum(clv) / len(clv), 2) if clv else None}
        out[k] = {"n": len(vals), "split_at": med, "high": summ(on), "low": summ(off)}
    return out


def calibration(con):
    """Bets grouped by the fair probability at bet time: does a 60% price win 60% of the time?"""
    rows = _graded_rows(con)
    buckets = {}
    for y, f, _sg, _b in rows:
        k = min(int(f * 10), 9)
        a = buckets.setdefault(k, [0, 0, 0.0])
        a[0] += 1; a[1] += y; a[2] += (f - y) ** 2
    out = []
    for k in sorted(buckets):
        n, w, se = buckets[k]
        out.append({"bucket": f"{k * 10}-{k * 10 + 10}%", "n": n, "hit": round(w / n, 3)})
    brier = round(sum(b[2] for b in buckets.values()) / max(sum(b[0] for b in buckets.values()), 1), 4)
    return {"buckets": out, "brier": brier}


def autopsy(con, days=14):
    """Every graded paper bet in the window, sorted into a cause."""
    since = (datetime.now(UTC) - timedelta(days=days)).isoformat(timespec="seconds")
    causes = {}
    for b in con.execute("""select * from bets where paper=1 and result in ('W','L') and graded_ts>?""", (since,)):
        sg = {}
        try:
            sg = json.loads(b["signals"] or "{}")
        except Exception:                                         # noqa: BLE001
            pass
        note = str(b["note"] or "")
        if b["result"] == "W":
            c = "win: value held" if (b["clv_pp"] or 0) >= 0 else "win: despite losing value"
        elif b["clv_pp"] is not None and b["clv_pp"] < -1.0:
            c = "loss: bad price (lost value to the close)"
        elif sg.get("role_change") == 1 or (sg.get("snap_pct") is not None and sg["snap_pct"] < 40):
            c = "loss: role / minutes"
        elif "settled" in note and b["line"] is not None and re.search(r"settled ([\d.]+) vs", note):
            v = float(re.search(r"settled ([\d.]+) vs", note).group(1))
            c = "loss: narrow (variance)" if abs(v - float(b["line"])) <= max(1.0, 0.1 * abs(float(b["line"]))) else "loss: clear miss"
        else:
            c = "loss: other / game script"
        causes[c] = causes.get(c, 0) + 1
    return causes


def timing(con):
    """CLV and ROI by how early the edge was taken."""
    out = {}
    for b in con.execute("""select hours_to_start h, clv_pp, result, price, market from bets
                            where paper=1 and result in ('W','L') and hours_to_start is not null"""):
        bucket = "6h+" if b["h"] >= 6 else "2-6h" if b["h"] >= 2 else "under 2h"
        kind = "props" if str(b["market"]).startswith("player_") else "game lines"
        a = out.setdefault(f"{kind} {bucket}", {"n": 0, "pnl": 0.0, "clv": []})
        a["n"] += 1
        a["pnl"] += (b["price"] - 1) if b["result"] == "W" else -1
        if b["clv_pp"] is not None:
            a["clv"].append(b["clv_pp"])
    return {k: {"n": v["n"], "roi": round(v["pnl"] / v["n"], 3),
                "clv": round(sum(v["clv"]) / len(v["clv"]), 2) if v["clv"] else None} for k, v in out.items()}


def contradictions(con, now):
    """Picks that contradict KRONOS's own numbers (2026-10-29 rule, owner's checklist):
      - spread: KRONOS's projected margin must cover the line on the picked side;
      - moneyline: judged on value, not on who is projected to win — a plus-money underdog KRONOS
        rates above its price is consistent; a pick KRONOS itself rates at or below the price is not.
    One entry per game and market."""
    out, seen = [], set()
    hi = (now + timedelta(hours=36)).isoformat(timespec="seconds")
    for m in con.execute("""select m.*, e.home, e.away from model_probs m join events e using(event_id)
                            where e.commence>? and e.commence<? and (m.call like 'Lean%' or m.call like 'Play%')
                            and m.market in ('spreads','h2h')""", (now.isoformat(timespec="seconds"), hi)):
        key = (m["event_id"], m["market"])
        if key in seen:
            continue
        side = str(m["call"]).split(" ", 1)[1].split(" [")[0].strip()
        if side not in (m["home"], m["away"]):
            continue
        game = f"{m['away']} @ {m['home']}"
        if m["market"] == "spreads":
            n = con.execute("select margin from jerry_numbers where event_id=?", (m["event_id"],)).fetchone()
            if not n or n[0] is None or m["line"] is None:
                continue
            line = float(m["line"]) if side == m["outcome"] else -float(m["line"])
            proj = float(n[0]) if side == m["home"] else -float(n[0])   # picked side's projected margin
            if proj + line <= 0:
                out.append(f"{game}: spread pick {side} {line:+g} but KRONOS projects {side} by {proj:+.1f}, which doesn't cover")
                seen.add(key)
        else:
            if m["model_prob"] is None or m["fair_prob"] is None:
                continue
            p = m["model_prob"] if side == m["outcome"] else 1 - m["model_prob"]
            f = m["fair_prob"] if side == m["outcome"] else 1 - m["fair_prob"]
            if p <= f:
                out.append(f"{game}: moneyline pick {side} but KRONOS rates it {p:.0%}, at or below the market's {f:.0%}")
                seen.add(key)
    return out


def run(con, now):
    """Refresh the learning layer and its reports (every 6 hours) and grade soccer props."""
    _ensure(con)
    rep = {}
    last = _meta_get(con, "learn_ts")
    if not last or (now - datetime.fromisoformat(last)).total_seconds() >= 6 * 3600:
        _meta(con, "learn_ts", now.isoformat(timespec="seconds"))
        model = fit_weights(con, now)
        rep["weights"] = {k: v for k, v in model["weights"].items() if v}
        _meta(con, "learn_report", {"scorecard": signal_scorecard(con), "calibration": calibration(con),
                                    "autopsy": autopsy(con), "timing": timing(con),
                                    "graduated": [k for k, v in model["status"].items() if v == "graduated"]})
    _meta(con, "contradictions", contradictions(con, now))
    try:
        rep["soccer_graded"] = grade_soccer(con, now)
    except Exception as e:                                        # noqa: BLE001
        rep["soccer_graded"] = f"error {str(e)[:80]}"
    try:
        rep["trends"] = ingest_trends(con, now)
    except Exception as e:                                        # noqa: BLE001
        rep["trends"] = f"error {str(e)[:80]}"
    season = now.year if now.month >= 8 else now.year - 1
    try:
        rep["nfl"] = ingest_nfl(con, season, now)
    except Exception as e:                                        # noqa: BLE001
        rep["nfl"] = f"error {str(e)[:80]}"
    con.commit()
    return rep
'''

_SPLITS_SRC = r'''"""
jerry_splits.py — free DraftKings betting splits (bets % and handle %) for KRONOS.

DraftKings Network publishes splits for free in two places:
  1. the live splits table — the page HTML is a shell; the numbers load from a
     data feed the browser calls. The feed URL isn't documented, so this module
     DISCOVERS it: it scans the page and its scripts for candidate endpoints, tries
     them, and records what it found in meta 'splits_discovery' so the parser can
     be pinned down from the feed summary.
  2. per-game "betting splits" articles — plain HTML tables (Market | Side |
     Handle % | Bets %). Fully parsed here. They are snapshots, not live.

DraftKings is the most recreational book in the US, which is the point: these
numbers are the cleanest available read on where the public is.
"""
from __future__ import annotations

import html as _html
import json
import re
import urllib.request
from datetime import datetime, timedelta, timezone

UTC = timezone.utc
DKN = "https://dknetwork.draftkings.com"
UA = {"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 14_0) AppleWebKit/537.36 (KHTML, like Gecko) "
                    "Chrome/124.0 Safari/537.36", "Accept": "text/html,application/json;q=0.9,*/*;q=0.8"}

MARKET_MAP = {"moneyline": "h2h", "money line": "h2h", "run line": "spreads", "puck line": "spreads",
              "spread": "spreads", "point spread": "spreads", "total": "totals", "game total": "totals"}

MULTIWORD = ("red sox", "white sox", "blue jays", "maple leafs", "red wings", "golden knights",
             "trail blazers", "blue jackets", "st louis")


def _get(url, timeout=25):
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode("utf-8", "replace")


def _ensure(con):
    con.execute("""create table if not exists splits(event_id text, market text, outcome text, line real,
                   source text, handle_pct real, bets_pct real, ts text, url text,
                   primary key(event_id, market, outcome, source))""")


def _meta(con, k, v):
    try:
        con.execute("insert or replace into meta(k,v) values(?,?)", (k, str(v)[:600]))
    except Exception:
        pass


def _nick(team):
    t = re.sub(r"[^a-z ]", "", str(team).lower()).strip()
    for m in MULTIWORD:
        if t.endswith(m):
            return m
    return t.split()[-1] if t.split() else t


# --------------------------------------------------------------- article tables

def parse_article(content_html):
    """Return [(market, side_text, handle_pct, bets_pct)] from a DK Network splits article."""
    h = content_html
    i = h.lower().find("betting splits</h2>")
    if i < 0:
        i = h.lower().find("draftkings betting splits")
    if i < 0:
        return []
    seg = h[i:i + 6000]
    end = seg.lower().find("</table>")
    seg = seg[:end] if end > 0 else seg
    out = []
    for tr in re.findall(r"<tr[^>]*>(.*?)</tr>", seg, flags=re.S | re.I):
        cells = [_html.unescape(re.sub(r"<[^>]+>", "", c)).strip()
                 for c in re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>", tr, flags=re.S | re.I)]
        if len(cells) < 4 or not cells[2].endswith("%"):
            continue
        try:
            out.append((cells[0], cells[1], float(cells[2].rstrip("%")), float(cells[3].rstrip("%"))))
        except ValueError:
            continue
    return out


def _title_teams(title):
    t = _html.unescape(re.sub(r"<[^>]+>", "", title))
    t = re.sub(r"^\s*(?:first|final|early|late)?\s*look\s+at\s+", "", t, flags=re.I)   # "First Look at X vs. Y"
    t = re.split(r"\s+Betting Splits", t, flags=re.I)[0]
    for sep in (r"\s+vs\.?\s+", r"\s+@\s+", r"\s+at\s+"):          # 'vs.' first: 'at' also appears in prose
        parts = re.split(sep, t, maxsplit=1, flags=re.I)
        if len(parts) == 2:
            return parts[0].strip(), parts[1].strip()
    return None, None


def _match_event(con, a, b, now):
    if not a or not b:
        return None
    na, nb = _nick(a), _nick(b)
    lo, hi = (now - timedelta(hours=4)).isoformat(timespec="seconds"), (now + timedelta(hours=40)).isoformat(timespec="seconds")
    for eid, home, away in con.execute("select event_id, home, away from events where commence>? and commence<?", (lo, hi)):
        hn, an = _nick(home), _nick(away)
        if {na, nb} == {hn, an}:
            return eid, home, away
    return None


def _side_to_outcome(side, home, away):
    """'MIL Brewers -1.5' -> ('Milwaukee Brewers', -1.5); 'Over 8' -> ('Over', 8.0)."""
    s = side.strip()
    m = re.match(r"^(Over|Under)\s+([\d.]+)", s, flags=re.I)
    if m:
        return m.group(1).title(), float(m.group(2))
    line = None
    mm = re.search(r"([+-]\d+(?:\.\d+)?)\s*$", s)
    if mm:
        line = float(mm.group(1)); s = s[:mm.start()].strip()
    sn = _nick(s)
    for team in (home, away):
        if _nick(team) == sn or sn in team.lower():
            return team, line
    return None, line


def from_articles(con, now, limit=60):
    """Pull recent DK Network splits articles via the WordPress REST API, falling back
    to the category listing if REST is closed. Returns number of rows stored."""
    after = (now - timedelta(hours=30)).strftime("%Y-%m-%dT%H:%M:%S")
    posts = []
    try:
        raw = _get(f"{DKN}/wp-json/wp/v2/posts?search=betting%20splits&per_page={min(limit, 100)}"
                   f"&after={after}&_fields=title,link,content,modified")
        posts = [(p["title"]["rendered"], p["link"], p["content"]["rendered"], p.get("modified", "")) for p in json.loads(raw)]
        _meta(con, "splits_articles_source", f"{now.isoformat(timespec='seconds')} wp-json {len(posts)} posts")
    except Exception as e:                       # noqa: BLE001
        _meta(con, "splits_articles_source", f"{now.isoformat(timespec='seconds')} wp-json failed: {str(e)[:120]}")
        try:
            listing = _get(f"{DKN}/category/draftkings-sportsbook-insights/")
            links = sorted(set(re.findall(r'href="(https://dknetwork\.draftkings\.com/\d{4}/\d{2}/\d{2}/[^"]*betting-splits[^"]*)"', listing)))[:limit]
            for u in links:
                try:
                    page = _get(u)
                    t = re.search(r"<title>(.*?)</title>", page, flags=re.S)
                    posts.append((t.group(1) if t else "", u, page, ""))
                except Exception:
                    continue
            _meta(con, "splits_articles_source", f"{now.isoformat(timespec='seconds')} category fallback {len(posts)} pages")
        except Exception as e2:                  # noqa: BLE001
            _meta(con, "splits_articles_source", f"{now.isoformat(timespec='seconds')} category failed too: {str(e2)[:120]}")
            return 0
    n = 0
    for title, link, content, modified in posts:
        a, b = _title_teams(title)
        ev = _match_event(con, a, b, now)
        if not ev:
            continue
        eid, home, away = ev
        for mkt_txt, side, handle, bets in parse_article(content):
            market = MARKET_MAP.get(mkt_txt.strip().lower())
            if not market:
                continue
            outcome, line = _side_to_outcome(side, home, away)
            if not outcome:
                continue
            con.execute("insert or replace into splits values(?,?,?,?,?,?,?,?,?)",
                        (eid, market, outcome, line, "dk_article", handle, bets, modified or now.isoformat(timespec="seconds"), link))
            n += 1
    return n


# ------------------------------------------------------------- live-table feed

def discover_live_feed(con, now):
    """Find the data feed behind the live splits table. Records candidates and a
    sample of whatever JSON comes back, so the exact parser can be written from the
    feed summary. Returns the working URL or None. Parsing is generic until then."""
    found = []
    try:
        page = _get(f"{DKN}/draftkings-sportsbook-betting-splits/")
    except Exception as e:                       # noqa: BLE001
        _meta(con, "splits_discovery", f"{now.isoformat(timespec='seconds')} page fetch failed: {str(e)[:150]}")
        return None
    cands = set(re.findall(r'["\'](https?://[^"\']*(?:split|betting-splits|bettingsplits)[^"\']*)["\']', page, flags=re.I))
    cands |= {DKN + u for u in re.findall(r'["\'](/wp-json/[^"\']+)["\']', page)}
    for s in re.findall(r'<script[^>]+src="([^"]+)"', page)[:25]:
        if "split" in s.lower() or "dkn" in s.lower():
            try:
                js = _get(s if s.startswith("http") else DKN + s)
                cands |= set(re.findall(r'["\'](https?://[^"\']+)["\']', js)) if "split" in js.lower() else set()
                cands |= {DKN + u for u in re.findall(r'["\'](/wp-json/[^"\']*split[^"\']*)["\']', js, flags=re.I)}
            except Exception:
                continue
    cands = [c for c in cands if not c.endswith((".css", ".png", ".jpg", ".svg", ".webp", ".woff2"))][:20]
    working = None
    for c in cands:
        try:
            body = _get(c)
            data = json.loads(body)
            keys = _sample_keys(data)
            found.append(f"{c} -> json keys {keys[:12]}")
            if any("handle" in k.lower() for k in keys) and any("bet" in k.lower() for k in keys):
                working = c
                break
        except Exception as e:                   # noqa: BLE001
            found.append(f"{c} -> {type(e).__name__}")
    _meta(con, "splits_discovery", f"{now.isoformat(timespec='seconds')} candidates={len(cands)} working={working} | " + " || ".join(found[:6]))
    if working:
        _meta(con, "splits_feed_url", working)
    return working


def _sample_keys(obj, depth=0, out=None):
    out = [] if out is None else out
    if depth > 5 or len(out) > 60:
        return out
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k not in out:
                out.append(k)
            _sample_keys(v, depth + 1, out)
    elif isinstance(obj, list):
        for v in obj[:3]:
            _sample_keys(v, depth + 1, out)
    return out



# ------------------------------------------------------------ the table itself
#
# The splits page serves its table in the HTML (a search engine's cached copy shows
# it as plain text). Layout per game, read top to bottom:
#   Moneyline | Odds | % Handle | % Bets | <side> [odds] <handle>% <bets>% | <side> ...
#   Run Line / Puck Line / Spread ... | Total ...
# The page also shows "Betting splits are temporarily unavailable" during outages.

_MKT_HDR = {"moneyline": "h2h", "run line": "spreads", "puck line": "spreads", "spread": "spreads",
            "point spread": "spreads", "total": "totals"}


def _text_lines(page):
    page = re.sub(r"<(script|style)[^>]*>.*?</\1>", " ", page, flags=re.S | re.I)
    page = re.sub(r"<br\s*/?>|</(div|p|li|tr|td|th|span|h\d|a|strong|b)>", "\n", page, flags=re.I)
    txt = _html.unescape(re.sub(r"<[^>]+>", " ", page))
    return [l.strip() for l in txt.split("\n") if l.strip()]


def parse_table(page):
    """Return [{market, rows:[(side, handle, bets)]}] blocks in page order."""
    lines = _text_lines(page)
    blocks, cur, pend_side = [], None, None
    pct = re.compile(r"^(\d{1,3})%$")
    i = 0
    while i < len(lines):
        l = lines[i]; low = l.lower()
        if low in _MKT_HDR:
            cur = {"market": _MKT_HDR[low], "rows": []}; blocks.append(cur); pend_side = None
            i += 1; continue
        if cur is None or low in ("odds", "% handle", "% bets", "handle %", "bets %"):
            i += 1; continue
        m = pct.match(l)
        if m and pend_side is not None:
            # next percentage after the side is handle, the one after is bets
            nxt = lines[i + 1] if i + 1 < len(lines) else ""
            m2 = pct.match(nxt)
            if m2:
                cur["rows"].append((pend_side, float(m.group(1)), float(m2.group(1))))
                pend_side = None; i += 2; continue
        if not m and not re.match(r"^[+-−]?\d+(\.\d+)?$", l.replace("−", "-")):
            pend_side = l           # a side label ("PHI Phillies", "TB Rays -1.5", "Over 9")
        i += 1
    return [b for b in blocks if len(b["rows"]) >= 2]


def from_table(con, now, url=None):
    """Read the live splits table and store rows matched to KRONOS events."""
    url = url or f"{DKN}/draftkings-sportsbook-betting-splits/"
    page = _get(url)
    if "temporarily unavailable" in page.lower() and "% handle" not in page.lower():
        _meta(con, "splits_table", f"{now.isoformat(timespec='seconds')} DraftKings reports the table temporarily unavailable")
        return 0
    blocks = parse_table(page)
    lo, hi = (now - timedelta(hours=4)).isoformat(timespec="seconds"), (now + timedelta(hours=40)).isoformat(timespec="seconds")
    evs = list(con.execute("select event_id, home, away from events where commence>? and commence<?", (lo, hi)))
    n = games = 0
    ev = None
    for b in blocks:
        if b["market"] == "h2h":                    # a moneyline block starts a new game
            names = {_nick(r[0]) for r in b["rows"][:2]}
            ev = next(((e, h, a) for e, h, a in evs if {_nick(h), _nick(a)} == names), None)
            games += 1
        if not ev:
            continue
        eid, home, away = ev
        for side, handle, bets in b["rows"][:2]:
            outcome, line = _side_to_outcome(side, home, away)
            if not outcome:
                continue
            con.execute("insert or replace into splits values(?,?,?,?,?,?,?,?,?)",
                        (eid, b["market"], outcome, line, "dk_table", handle, bets, now.isoformat(timespec="seconds"), url))
            n += 1
    _meta(con, "splits_table", f"{now.isoformat(timespec='seconds')} {games} games on page, {n} rows matched to tracked events")
    return n

def run(con, now=None):
    """One refresh: try the live feed (discovery only for now), then the articles."""
    now = now or datetime.now(UTC)
    _ensure(con)
    rep = {}
    try:
        rep["table_rows"] = from_table(con, now)
    except Exception as e:                       # noqa: BLE001
        rep["table_rows"] = f"error {str(e)[:80]}"
        _meta(con, "splits_table", f"{now.isoformat(timespec='seconds')} error {str(e)[:150]}")
    try:
        rep["article_rows"] = from_articles(con, now)
    except Exception as e:                       # noqa: BLE001
        rep["article_rows"] = f"error {str(e)[:80]}"
    con.commit()
    return rep


def splits_for(con, event_id, market, outcome):
    """(handle_pct, bets_pct, source) for an outcome, or None."""
    try:
        _ensure(con)
        r = con.execute("""select handle_pct, bets_pct, source from splits where event_id=? and market=? and outcome=?
                           order by ts desc limit 1""", (event_id, market, outcome)).fetchone()
        return (r[0], r[1], r[2]) if r else None
    except Exception:
        return None
'''

_NBA_SRC = r'''"""
jerry_nba.py — a first NBA model.

Ratings are fitted from completed games in `game_results` (filled by jerry_feeds):
a ridge regression of margin on home/away team indicators plus a home-court
term, and a separate pace rating from points totals. Both are shrunk hard toward
league average, because in October there are eight games of data per team.

This model is deliberately conservative. It writes rows with reasoning for every
tracked game, but emits a non-Sit call only once both teams have MIN_GAMES
played and the disagreement clears the error band. There is no backtest and no
graded history; it begins life as colour.
"""
from __future__ import annotations

import json
import math
import sqlite3
from datetime import datetime, timedelta, timezone

import numpy as np

UTC = timezone.utc

MIN_GAMES = 8          # per team before any non-Sit call
HOME_PRIOR = 2.5       # points of home court, prior
RIDGE = 6.0            # shrinkage on team ratings (games-worth of league average)
MARGIN_SD = 12.5       # NBA margin dispersion
TOTAL_SD = 18.0
MAE_SPREAD = 10.0      # model error band priors until measured
MAE_TOTAL = 14.0
LEAGUE_PPG_PRIOR = 114.0


def _norm_team(s):
    import re
    n = re.sub(r"[^a-z ]", "", str(s).lower()).strip()
    return n.split()[-1] if n.split() else n


def fit(con, season_start=None):
    """Return ratings dict {team_key: {off, def, net, games}} plus league/home numbers."""
    rows = con.execute("select home, away, home_score, away_score, game_date from game_results where sport='NBA'").fetchall()
    if season_start:
        rows = [r for r in rows if r["game_date"] >= season_start]
    if not rows:
        return None
    teams = sorted({_norm_team(r["home"]) for r in rows} | {_norm_team(r["away"]) for r in rows})
    ix = {t: i for i, t in enumerate(teams)}
    n, k = len(rows), len(teams)
    X = np.zeros((n, k + 1)); y = np.zeros(n); tot = np.zeros(n)
    for i, r in enumerate(rows):
        X[i, ix[_norm_team(r["home"])]] = 1.0
        X[i, ix[_norm_team(r["away"])]] = -1.0
        X[i, k] = 1.0
        y[i] = r["home_score"] - r["away_score"]
        tot[i] = r["home_score"] + r["away_score"]
    # ridge with a prior on home court; team ratings shrink to zero
    lam = np.full(k + 1, RIDGE); lam[k] = 0.5
    prior = np.zeros(k + 1); prior[k] = HOME_PRIOR
    A = X.T @ X + np.diag(lam)
    b = X.T @ y + lam * prior
    beta = np.linalg.solve(A, b)
    # pace / scoring rating: team's average total vs league, shrunk
    lg_total = float(tot.mean())
    games = {t: 0 for t in teams}; ptot = {t: 0.0 for t in teams}
    for i, r in enumerate(rows):
        for t in (_norm_team(r["home"]), _norm_team(r["away"])):
            games[t] += 1; ptot[t] += tot[i]
    out = {}
    for t in teams:
        g = games[t]
        avg_tot = (ptot[t] + lg_total * RIDGE) / (g + RIDGE)
        out[t] = {"net": float(beta[ix[t]]), "total_tilt": float(avg_tot - lg_total), "games": g}
    return {"teams": out, "home": float(beta[k]), "lg_total": lg_total, "n_games": n}


def predict(fit_, home, away):
    th, ta = fit_["teams"].get(_norm_team(home)), fit_["teams"].get(_norm_team(away))
    if not th or not ta:
        return None
    margin = th["net"] - ta["net"] + fit_["home"]
    total = fit_["lg_total"] + 0.5 * (th["total_tilt"] + ta["total_tilt"])
    return {"margin": margin, "total": total, "games_h": th["games"], "games_a": ta["games"]}


def _ncdf(x):
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def refresh(db_path, now=None):
    """Write NBA model rows (spreads, totals, h2h) with reasoning for games in the next 36h."""
    import jerry_reason as jr
    now = now or datetime.now(UTC)
    con = sqlite3.connect(db_path, timeout=60); con.row_factory = sqlite3.Row
    try:
        cols = {r[1] for r in con.execute("pragma table_info(model_probs)")}
        if "reasoning" not in cols:
            con.execute("alter table model_probs add column reasoning text")
        season_start = f"{now.year if now.month >= 9 else now.year - 1}-10-01"
        f = fit(con, season_start)
        if not f:
            return 0
        evs = con.execute("""select event_id, home, away, commence from events where sport='NBA'
                             and commence>? and commence<?""",
                          (now.isoformat(timespec="seconds"), (now + timedelta(hours=36)).isoformat(timespec="seconds"))).fetchall()
        n = 0
        for ev in evs:
            p = predict(f, ev["home"], ev["away"])
            if not p:
                continue
            q = {}
            for r in con.execute("""select market, outcome, line, price from last_quote
                                    where event_id=? and player='' and book='pinnacle'""", (ev["event_id"],)):
                q.setdefault(r["market"], {})[r["outcome"]] = (r["line"], r["price"])
            if not q:
                continue
            gated = min(p["games_h"], p["games_a"]) < MIN_GAMES
            rows = []
            try:
                _sl = q.get("spreads", {}).get(ev["home"], (None, None))[0]
                _tl = q.get("totals", {}).get("Over", (None, None))[0]
                jr.record_numbers(con, event_id=ev["event_id"], sport="NBA", home=ev["home"], away=ev["away"], commence=ev["commence"],
                                  margin=p["margin"], total=p["total"], p_home=_ncdf(p["margin"] / MARGIN_SD),
                                  mkt_margin=None if _sl is None else -float(_sl), mkt_total=None if _tl is None else float(_tl),
                                  checks={"enough_games": not gated},
                                  detail=f"ridge ratings; games {p['games_h']}/{p['games_a']}")
            except Exception:
                pass
            # ---- spread
            sp = q.get("spreads", {})
            if ev["home"] in sp and ev["away"] in sp:
                hl, hp = sp[ev["home"]]; al, ap = sp[ev["away"]]
                fair = jr.power_devig([hp, ap]) or [1 / hp, 1 / ap]
                p_home = _ncdf((p["margin"] + float(hl)) / MARGIN_SD)
                e = p_home - fair[0]
                ratio = jr.edge_ratio(p["margin"] - (-float(hl)), MAE_SPREAD)
                tag, _s, _w = jr.size_from_ratio(ratio, e, cap_lean=True)
                side = ev["home"] if e > 0 else ev["away"]
                call = "Sit" if (gated or tag == "Sit") else f"{tag} {side}"
                comp = {"model_number": round(p["margin"], 2), "market_number": round(-float(hl), 2),
                        "games_h": p["games_h"], "games_a": p["games_a"], "raw_prob": round(p_home, 4)}
                why = jr.render_reasoning(market="spreads", player="", selection=side, line=hl if e > 0 else al,
                                          model_prob=p_home if e > 0 else 1 - p_home, fair_prob=fair[0] if e > 0 else fair[1],
                                          components=comp, opponent="", status="", n_games=None, sport="NBA")
                if gated:
                    why += (f" Gated: only {min(p['games_h'], p['games_a'])} games on record for the thinner team; "
                            f"the model does not make calls below {MIN_GAMES}.")
                why += " NBA model has no backtest and no graded history."
                rows.append((ev["event_id"], "spreads", ev["home"], "", hl, p_home, fair[0], e, call,
                             f"NBA ratings margin {p['margin']:+.1f} vs line {-float(hl):+.1f}; ratio {ratio:.2f}; games {p['games_h']}/{p['games_a']}",
                             now.isoformat(timespec="seconds"), why))
                rows.append((ev["event_id"], "spreads", ev["away"], "", al, 1 - p_home, fair[1], -e, "see home row", "", now.isoformat(timespec="seconds"), None))
            # ---- total
            to = q.get("totals", {})
            if "Over" in to and "Under" in to:
                ol, op = to["Over"]; ul, up = to["Under"]
                fair = jr.power_devig([up, op]) or [1 / up, 1 / op]
                p_under = _ncdf((float(ol) - p["total"]) / TOTAL_SD)
                e = p_under - fair[0]
                ratio = jr.edge_ratio(p["total"] - float(ol), MAE_TOTAL)
                tag, _s, _w = jr.size_from_ratio(ratio, e, cap_lean=True)
                side = "Under" if e > 0 else "Over"
                call = "Sit" if (gated or tag == "Sit") else f"{tag} {side}"
                comp = {"model_number": round(p["total"], 2), "market_number": float(ol), "raw_prob": round(p_under, 4),
                        "games_h": p["games_h"], "games_a": p["games_a"]}
                why = jr.render_reasoning(market="totals", player="", selection=side, line=ol,
                                          model_prob=p_under if e > 0 else 1 - p_under, fair_prob=fair[0] if e > 0 else fair[1],
                                          components=comp, opponent="", status="", n_games=None, sport="NBA")
                if gated:
                    why += f" Gated below {MIN_GAMES} games per team."
                why += " NBA model has no backtest and no graded history."
                rows.append((ev["event_id"], "totals", "Under", "", ul, p_under, fair[0], e, call,
                             f"NBA model total {p['total']:.1f} vs {ol}; ratio {ratio:.2f}", now.isoformat(timespec="seconds"), why))
                rows.append((ev["event_id"], "totals", "Over", "", ol, 1 - p_under, fair[1], -e, "see Under row", "", now.isoformat(timespec="seconds"), None))
            # ---- moneyline (colour only)
            ml = q.get("h2h", {})
            if ev["home"] in ml and ev["away"] in ml:
                _, hp = ml[ev["home"]]; _, ap = ml[ev["away"]]
                fair = jr.power_devig([hp, ap]) or [1 / hp, 1 / ap]
                p_home = _ncdf(p["margin"] / MARGIN_SD)
                e = p_home - fair[0]
                side = ev["home"] if e > 0 else ev["away"]
                # v1.5.2: the text quotes the side actually called (was max(), which printed the
                # favourite's number on an underdog call), and an edge above 8% is a model error, not a bet
                p_side, f_side = (p_home, fair[0]) if e > 0 else (1 - p_home, fair[1])
                too_big = abs(e) > 0.08
                call = "Sit" if (gated or abs(e) < 0.04 or too_big) else f"Lean {side}"
                why = (f"Ratings margin {p['margin']:+.1f} implies {side} {p_side:.0%} to win versus "
                       f"{f_side:.0%} at fair. Moneyline is colour only — no backtest, no graded history, and "
                       f"{min(p['games_h'], p['games_a'])} games of data on the thinner side.")
                if too_big:
                    why += f" Sit: edge {abs(e):.1%} is above the 8% sanity cap, treated as a model error."
                rows.append((ev["event_id"], "h2h", ev["home"], "", None, p_home, fair[0], e, call,
                             f"NBA ratings margin {p['margin']:+.1f}", now.isoformat(timespec="seconds"), why))
                rows.append((ev["event_id"], "h2h", ev["away"], "", None, 1 - p_home, fair[1], -e, "see home row", "", now.isoformat(timespec="seconds"), None))
            gated_rows = []
            for r_ in rows:
                r_ = list(r_) + [None, None]
                if r_[8].startswith(("Lean", "Play")):
                    try:
                        r_[8], r_[11], _sg = jr.sharp_gate(con, r_[0], r_[1], r_[8], "", r_[11] or "")
                        r_[12] = _sg.get("label") if _sg else None
                        r_[8], r_[13] = jr.finalize_call(con, r_[0], r_[1], r_[8], "", r_[5], r_[6], r_[4], r_[2])
                    except Exception:
                        pass
                gated_rows.append(tuple(r_))
            try:
                _cols = {c[1] for c in con.execute("pragma table_info(model_probs)")}
                for _c in ("flag", "plain"):
                    if _c not in _cols:
                        con.execute(f"alter table model_probs add column {_c} text")
            except Exception:
                pass
            con.executemany("""insert or replace into model_probs(event_id,market,outcome,player,line,model_prob,fair_prob,edge,call,note,ts,reasoning,flag,plain)
                               values(?,?,?,?,?,?,?,?,?,?,?,?,?,?)""", gated_rows)
            n += len(rows)
        con.commit()
        return n
    finally:
        con.close()
'''

_SOCCER_SRC = r'''"""
kronos_soccer — KRONOS soccer model for EPL and UCL (soccer-v1, 2026-11-01). Paper only, capped at Lean.

Data (free): football-data.co.uk season files for the Premier League, Championship and nine other
European leagues (results, shots on target, corners), plus ESPN day-by-day results for the three UEFA
competitions and the latest English results. Europe and promotion link the leagues together.

Model:
  * Poisson team ratings: log(goals) = base + home + league prior + team attack − (league prior + team defence)
    fitted with time decay (half-life 150 days) and ridge shrinkage (teams toward their league,
    leagues toward zero). The target blends goals with shots on target x the conversion rate, because
    goals alone are too noisy over a few months.
  * Dixon-Coles low-score correction (draws are under-predicted by plain Poisson).
  * Matchup priors, logged in the reasoning, not fitted yet: short rest (<=3 days since last match in any
    competition), set-piece edge (corners won vs corners conceded), both capped small.
  * Anchored to Pinnacle: 35% model / 65% market for EPL, 30/70 for UCL, until the ledger shows the model
    beats the market. Calls are capped at Lean while unvalidated.
Outputs: model_probs rows (h2h home/draw/away, totals at Pinnacle's line, Asian handicap at Pinnacle's
line), Jerry's spin numbers (expected goals each side), paper rows via the normal path.
"""
import json, math, os, re, unicodedata
from datetime import datetime, timezone, timedelta, date

UTC = timezone.utc
BASE = "https://site.api.espn.com/apis/site/v2/sports/soccer"
DOMESTIC = ["eng.1", "eng.2", "esp.1", "ger.1", "ita.1", "fra.1", "por.1", "ned.1", "bel.1", "tur.1", "sco.1"]
EUROPE = ["uefa.champions", "uefa.europa", "uefa.europa.conf"]
CUPS = ["eng.fa", "eng.league_cup"]
LEAGUES = DOMESTIC + EUROPE + CUPS
SPORT_LEAGUE = {"EPL": "eng.1", "UCL": "uefa.champions"}
BACKFILL_FROM = date(2025, 7, 1)
HALF_LIFE_D = 150.0
MODEL_WEIGHT = {"EPL": 0.35, "UCL": 0.30}
RHO = -0.08                      # Dixon-Coles
SOT_BLEND = 0.4                  # weight on shots-on-target x conversion in the fitting target
REST_DAYS = 3
REST_ATT, REST_DEF = 0.96, 1.04  # short-rest prior: score 4% less, concede 4% more
CORNER_CAP = 0.06                # set-piece prior: at most +/-6% on expected goals
LEAN_EDGE = 0.02
VERSION = "soccer-v1-2026-11-01"
ALIASES = {"inter milan": "internazionale", "inter": "internazionale", "sporting lisbon": "sporting cp",
           "sporting": "sporting cp", "atletico madrid": "atletico madrid", "psg": "paris saint germain",
           "bayern munchen": "bayern munich", "man city": "manchester city", "man utd": "manchester united",
           "man united": "manchester united", "spurs": "tottenham hotspur", "wolves": "wolverhampton wanderers",
           "nottm forest": "nottingham forest", "brighton": "brighton and hove albion",
           "ac milan": "ac milan", "milan": "ac milan", "fc copenhagen": "fc copenhagen", "kobenhavn": "fc copenhagen",
           "red star belgrade": "crvena zvezda", "slavia praha": "slavia prague", "qarabag fk": "qarabag"}
STOP = {"fc", "afc", "cf", "sc", "the", "and", "de", "club", "calcio", "ac", "as", "ssc", "sv", "fk", "sk", "1", "04", "cp"}


# --------------------------------------------------------------------------- names
def norm(s):
    s = unicodedata.normalize("NFKD", str(s or "")).encode("ascii", "ignore").decode().lower()
    s = s.replace("&", " and ").replace("-", " ").replace(".", " ").replace("'", "")
    s = re.sub(r"[^a-z0-9 ]", " ", s)
    s = re.sub(r"\s+", " ", s).strip()
    return ALIASES.get(s, s)


def _tokens(s):
    t = set(norm(s).split())
    core = t - STOP
    return core or t


def name_score(a, b):
    na, nb = norm(a), norm(b)
    if na == nb:
        return 1.0
    ta, tb = _tokens(a), _tokens(b)
    if not ta or not tb:
        return 0.0
    j = len(ta & tb) / len(ta | tb)
    if ta <= tb or tb <= ta:
        j = max(j, 0.75)
    return j


def best_name(name, candidates, min_score=0.5):
    best, sc = None, 0.0
    for c in candidates:
        s = name_score(name, c)
        if s > sc:
            best, sc = c, s
    return (best, sc) if sc >= min_score else (None, sc)


# --------------------------------------------------------------------------- data
def _get(url, timeout=25):
    import requests
    r = requests.get(url, timeout=timeout, headers={"User-Agent": "Mozilla/5.0 (KRONOS desk)"})
    r.raise_for_status()
    return r.json()


def ensure(con):
    con.executescript("""
    create table if not exists soccer_matches(source_id text primary key, league text, game_date text, home text,
        away text, hg real, ag real, hsot real, asot real, hsh real, ash real, hc real, ac real, neutral int,
        detail text, ts text);
    create index if not exists soccer_matches_d on soccer_matches(game_date);
    create table if not exists soccer_fetch(league text, month text, ts text, n int, primary key(league, month));
    """)


def _stat(stats, *names):
    for s in stats or []:
        if str(s.get("name", "")).lower() in names or str(s.get("abbreviation", "")).lower() in names:
            try:
                v = s.get("value") if s.get("value") is not None else s.get("displayValue")
                return float(str(v).replace("%", ""))
            except (TypeError, ValueError):
                return None
    return None


def parse_scoreboard(js, league):
    out = []
    for ev in js.get("events", []):
        comp = (ev.get("competitions") or [{}])[0]
        st = (comp.get("status") or ev.get("status") or {}).get("type", {})
        if not st.get("completed"):
            continue
        teams = {c.get("homeAway"): c for c in comp.get("competitors", [])}
        if "home" not in teams or "away" not in teams:
            continue
        h, a = teams["home"], teams["away"]
        try:
            hg, ag = float(h.get("score")), float(a.get("score"))
        except (TypeError, ValueError):
            continue
        hs, as_ = h.get("statistics") or [], a.get("statistics") or []
        out.append(dict(source_id=str(ev.get("id")), league=league, game_date=str(ev.get("date", ""))[:10],
                        home=(h.get("team") or {}).get("displayName", ""), away=(a.get("team") or {}).get("displayName", ""),
                        hg=hg, ag=ag, hsot=_stat(hs, "shotsontarget", "sot"), asot=_stat(as_, "shotsontarget", "sot"),
                        hsh=_stat(hs, "totalshots", "shots"), ash=_stat(as_, "totalshots", "shots"),
                        hc=_stat(hs, "woncorners", "corners", "cornerkicks"), ac=_stat(as_, "woncorners", "corners", "cornerkicks"),
                        neutral=1 if comp.get("neutralSite") else 0, detail=str(st.get("detail") or st.get("shortDetail") or "")))
    return out


# Data sources (2026-11-01 v2): ESPN's soccer scoreboard rejects date ranges (400 Bad Request) and only
# answers single days, so league history now comes from football-data.co.uk season files (one request per
# league-season, with shots on target and corners), and ESPN is used day by day only where it is needed:
# UEFA match days (Tue/Wed/Thu) and the last few days of the English leagues and Europe.
FD_CODES = {"E0": "eng.1", "E1": "eng.2", "SP1": "esp.1", "D1": "ger.1", "I1": "ita.1", "F1": "fra.1",
            "P1": "por.1", "N1": "ned.1", "B1": "bel.1", "T1": "tur.1", "SC0": "sco.1"}
FD_SEASONS = ("2526", "2627")
CURRENT_FD = "2627"
FD_ALIAS = {   # football-data short names -> the full names ESPN and the Odds API use
    "man city": "Manchester City", "man united": "Manchester United", "nottm forest": "Nottingham Forest",
    "newcastle": "Newcastle United", "wolves": "Wolverhampton Wanderers", "tottenham": "Tottenham Hotspur",
    "west ham": "West Ham United", "brighton": "Brighton & Hove Albion", "leeds": "Leeds United",
    "leicester": "Leicester City", "coventry": "Coventry City", "hull": "Hull City", "ipswich": "Ipswich Town",
    "luton": "Luton Town", "norwich": "Norwich City", "stoke": "Stoke City", "swansea": "Swansea City",
    "cardiff": "Cardiff City", "sheffield weds": "Sheffield Wednesday", "west brom": "West Bromwich Albion",
    "qpr": "Queens Park Rangers", "derby": "Derby County", "oxford": "Oxford United", "plymouth": "Plymouth Argyle",
    "preston": "Preston North End", "blackburn": "Blackburn Rovers", "birmingham": "Birmingham City",
    "charlton": "Charlton Athletic", "wrexham": "Wrexham", "bournemouth": "AFC Bournemouth",
    "ath madrid": "Atletico Madrid", "ath bilbao": "Athletic Club", "betis": "Real Betis", "sociedad": "Real Sociedad",
    "celta": "Celta Vigo", "espanol": "Espanyol", "vallecano": "Rayo Vallecano", "sevilla": "Sevilla",
    "bayern munich": "Bayern Munich", "dortmund": "Borussia Dortmund", "leverkusen": "Bayer Leverkusen",
    "m gladbach": "Borussia Monchengladbach", "mgladbach": "Borussia Monchengladbach", "ein frankfurt": "Eintracht Frankfurt",
    "rb leipzig": "RB Leipzig", "stuttgart": "VfB Stuttgart", "hoffenheim": "TSG Hoffenheim", "wolfsburg": "VfL Wolfsburg",
    "freiburg": "SC Freiburg", "inter": "Internazionale", "milan": "AC Milan", "roma": "AS Roma", "napoli": "Napoli",
    "juventus": "Juventus", "atalanta": "Atalanta", "lazio": "Lazio", "paris sg": "Paris Saint-Germain",
    "marseille": "Marseille", "lyon": "Lyon", "monaco": "AS Monaco", "lille": "Lille", "nice": "Nice", "lens": "Lens",
    "sp lisbon": "Sporting CP", "benfica": "Benfica", "porto": "FC Porto", "sp braga": "SC Braga",
    "psv eindhoven": "PSV Eindhoven", "ajax": "Ajax Amsterdam", "feyenoord": "Feyenoord", "az alkmaar": "AZ Alkmaar",
    "club brugge": "Club Brugge", "st gilloise": "Union St.-Gilloise", "galatasaray": "Galatasaray",
    "fenerbahce": "Fenerbahce", "besiktas": "Besiktas", "celtic": "Celtic", "rangers": "Rangers",
}


def canon(name):
    """One identity per club across football-data, ESPN and the Odds API."""
    n = norm(name)
    if n in FD_ALIAS:
        return FD_ALIAS[n]
    return str(name).strip()


def _get_text(url, timeout=30):
    import requests
    r = requests.get(url, timeout=timeout, headers={"User-Agent": "Mozilla/5.0 (KRONOS desk)"})
    r.raise_for_status()
    return r.text


def fd_ingest(con, season, code, get_text=_get_text):
    import csv as _csv, io as _io
    txt = get_text(f"https://www.football-data.co.uk/mmz4281/{season}/{code}.csv")
    league, n = FD_CODES[code], 0
    now = datetime.now(UTC).isoformat(timespec="seconds")
    for r in _csv.DictReader(_io.StringIO(txt.lstrip("\ufeff"))):
        try:
            d = datetime.strptime(r["Date"], "%d/%m/%Y" if len(r["Date"]) > 8 else "%d/%m/%y").date()
            hg, ag = float(r["FTHG"]), float(r["FTAG"])
        except (KeyError, ValueError, TypeError):
            continue
        f = lambda k: float(r[k]) if r.get(k) not in (None, "") else None
        h, a = canon(r["HomeTeam"]), canon(r["AwayTeam"])
        con.execute("""insert or replace into soccer_matches values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                    (f"fd:{code}:{d.isoformat()}:{norm(h)}:{norm(a)}", league, d.isoformat(), h, a, hg, ag, f("HST"), f("AST"),
                     f("HS"), f("AS"), f("HC"), f("AC"), 0, "FT", now))
        n += 1
    return n


def ingest_day(con, league, day, get=_get):
    js = get(f"{BASE}/{league}/scoreboard?dates={day.strftime('%Y%m%d')}")
    rows = parse_scoreboard(js, league)
    now = datetime.now(UTC).isoformat(timespec="seconds")
    for r in rows:
        h, a = canon(r["home"]), canon(r["away"])
        # the same domestic match can arrive from football-data: keep one row per date + teams
        con.execute("delete from soccer_matches where game_date=? and home=? and away=? and source_id like 'fd:%'",
                    (r["game_date"], h, a))
        con.execute("""insert or replace into soccer_matches values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                    (f"espn:{r['source_id']}", r["league"], r["game_date"], h, a, r["hg"], r["ag"], r["hsot"],
                     r["asot"], r["hsh"], r["ash"], r["hc"], r["ac"], r["neutral"], r["detail"], now))
    return len(rows)


def backfill(con, now=None, budget=40, get=_get, get_text=_get_text):
    """football-data seasons (last season once, current season every 12h) + ESPN single days for Europe
    (Tue/Wed/Thu since Sept 2025) and the last 4 days of the English leagues and Europe."""
    ensure(con)
    now = now or datetime.now(UTC)
    calls, rows, errs = 0, 0, []
    for season in FD_SEASONS:
        for code in FD_CODES:
            key = f"fd:{season}"
            last = con.execute("select ts from soccer_fetch where league=? and month=?", (code, key)).fetchone()
            fresh = last and (season != CURRENT_FD or datetime.fromisoformat(last[0]) > now - timedelta(hours=12))
            if fresh:
                continue
            try:
                n = fd_ingest(con, season, code, get_text)
                rows += n
                con.execute("insert or replace into soccer_fetch values(?,?,?,?)", (code, key, now.isoformat(timespec="seconds"), n))
                con.commit()
            except Exception as e:                             # noqa: BLE001
                errs.append(f"football-data {code} {season}: {str(e)[:60]}")
    con.commit()
    days = []
    d = date(2025, 9, 1)
    while d <= now.date():
        if d.weekday() in (1, 2, 3):
            for lg in EUROPE:
                days.append((lg, d))
        d += timedelta(days=1)
    recent = [(lg, now.date() - timedelta(days=k)) for k in range(0, 4) for lg in ["eng.1", "eng.2"] + EUROPE]
    todo = []
    for lg, d in recent + list(reversed(days)):
        key = d.isoformat()
        done = con.execute("select ts from soccer_fetch where league=? and month=?", (lg, key)).fetchone()
        if done and d < now.date() - timedelta(days=3):
            continue
        if done and datetime.fromisoformat(done[0]) > now - timedelta(hours=3):
            continue
        todo.append((lg, d))
    seen = set()
    for lg, d in todo:
        if (lg, d) in seen:
            continue
        seen.add((lg, d))
        if calls >= budget:
            break
        calls += 1
        try:
            rows += ingest_day(con, lg, d, get)
            con.execute("insert or replace into soccer_fetch values(?,?,?,?)", (lg, d.isoformat(), now.isoformat(timespec="seconds"), 0))
            con.commit()
        except Exception as e:                                 # noqa: BLE001
            errs.append(f"{lg} {d}: {str(e)[:60]}")
    con.commit()
    left = sum(1 for lg, d in days if not con.execute("select 1 from soccer_fetch where league=? and month=?",
                                                       (lg, d.isoformat())).fetchone())
    total = con.execute("select count(*) from soccer_matches").fetchone()[0]
    return {"espn_calls": calls, "rows": rows, "europe_days_left": left, "matches_on_file": total, "errors": errs[:3]}


# --------------------------------------------------------------------------- fit
def fit(con, now=None):
    import numpy as np
    from scipy.optimize import minimize
    now = now or datetime.now(UTC)
    lo = (now - timedelta(days=540)).date().isoformat()
    raw = [dict(r) for r in con.execute("select * from soccer_matches where game_date>=? order by game_date", (lo,))]
    rows, seen = [], set()
    for r in raw:                      # one identity per club (norm of the canonical name), one row per match
        r["home"], r["away"] = norm(canon(r["home"])), norm(canon(r["away"]))
        k = (r["game_date"], r["home"], r["away"])
        if k in seen:
            continue
        seen.add(k); rows.append(r)
    if len(rows) < 200:
        return None
    teams = sorted({r["home"] for r in rows} | {r["away"] for r in rows})
    ti = {t: i for i, t in enumerate(teams)}
    # each team's league = its most recent domestic league; teams seen only in Europe/cups get 'other'
    tl = {}
    for r in rows:
        if r["league"] in DOMESTIC:
            tl[r["home"]] = r["league"]; tl[r["away"]] = r["league"]
    leagues = sorted(set(tl.values()) | {"other"})
    li = {l: i for i, l in enumerate(leagues)}
    team_lg = np.array([li[tl.get(t, "other")] for t in teams])
    # conversion rate for the shots-on-target half of the target
    g = sum(r["hg"] + r["ag"] for r in rows if r["hsot"] is not None and r["asot"] is not None)
    s = sum(r["hsot"] + r["asot"] for r in rows if r["hsot"] is not None and r["asot"] is not None)
    conv = (g / s) if s else 0.3
    H = np.array([ti[r["home"]] for r in rows]); A = np.array([ti[r["away"]] for r in rows])
    def target(goals, sot):
        return goals if sot is None else (1 - SOT_BLEND) * goals + SOT_BLEND * sot * conv
    yh = np.array([target(r["hg"], r["hsot"]) for r in rows]); ya = np.array([target(r["ag"], r["asot"]) for r in rows])
    age = np.array([(now.date() - date.fromisoformat(r["game_date"])).days for r in rows], dtype=float)
    w = 0.5 ** (age / HALF_LIFE_D)
    home_on = np.array([0.0 if r["neutral"] else 1.0 for r in rows])
    nT, nL = len(teams), len(leagues)
    RT, RL = 3.0, 1.0

    def unpack(x):
        return x[0], x[1], x[2:2 + nT], x[2 + nT:2 + 2 * nT], x[2 + 2 * nT:2 + 2 * nT + nL], x[2 + 2 * nT + nL:]

    def f(x):
        mu, hm, at, de, la, ld = unpack(x)
        ath, ata = at[H] + la[team_lg[H]], at[A] + la[team_lg[A]]
        deh, dea = de[H] + ld[team_lg[H]], de[A] + ld[team_lg[A]]
        eh = mu + hm * home_on + ath - dea
        ea = mu + ata - deh
        lh, lam = np.exp(eh), np.exp(ea)
        nll = np.sum(w * (lh - yh * eh)) + np.sum(w * (lam - ya * ea))
        nll += RT * (np.sum(at ** 2) + np.sum(de ** 2)) + RL * (np.sum(la ** 2) + np.sum(ld ** 2))
        rh, ra = w * (lh - yh), w * (lam - ya)
        gmu = rh.sum() + ra.sum(); ghm = (rh * home_on).sum()
        gat = np.zeros(nT); gde = np.zeros(nT); gla = np.zeros(nL); gld = np.zeros(nL)
        np.add.at(gat, H, rh); np.add.at(gat, A, ra)
        np.add.at(gde, A, -rh); np.add.at(gde, H, -ra)
        np.add.at(gla, team_lg[H], rh); np.add.at(gla, team_lg[A], ra)
        np.add.at(gld, team_lg[A], -rh); np.add.at(gld, team_lg[H], -ra)
        gat += 2 * RT * at; gde += 2 * RT * de; gla += 2 * RL * la; gld += 2 * RL * ld
        return nll, np.concatenate([[gmu, ghm], gat, gde, gla, gld])

    x0 = np.zeros(2 + 2 * nT + 2 * nL); x0[0] = math.log(1.35); x0[1] = 0.2
    res = minimize(f, x0, jac=True, method="L-BFGS-B", options={"maxiter": 500})
    mu, hm, at, de, la, ld = unpack(res.x)
    # corners for / against per team (decayed), and last match date per team
    cf, ca, cw, last = {}, {}, {}, {}
    for r, wi in zip(rows, w):
        last[r["home"]] = max(last.get(r["home"], ""), r["game_date"]); last[r["away"]] = max(last.get(r["away"], ""), r["game_date"])
        if r["hc"] is None or r["ac"] is None:
            continue
        for t, f_, a_ in ((r["home"], r["hc"], r["ac"]), (r["away"], r["ac"], r["hc"])):
            cf[t] = cf.get(t, 0) + wi * f_; ca[t] = ca.get(t, 0) + wi * a_; cw[t] = cw.get(t, 0) + wi
    games = {}
    for r in rows:
        games[r["home"]] = games.get(r["home"], 0) + 1; games[r["away"]] = games.get(r["away"], 0) + 1
    model = {"ts": now.isoformat(timespec="seconds"), "mu": float(mu), "home": float(hm), "conv": conv,
             "att": {t: float(at[i] + la[team_lg[i]]) for t, i in ti.items()},
             "def": {t: float(de[i] + ld[team_lg[i]]) for t, i in ti.items()},
             "league_of": {t: leagues[team_lg[i]] for t, i in ti.items()},
             "corners_for": {t: cf[t] / cw[t] for t in cw if cw[t] > 0.5},
             "corners_against": {t: ca[t] / cw[t] for t in cw if cw[t] > 0.5},
             "last": last, "games": games, "n_matches": len(rows), "converged": bool(res.success)}
    vals = list(model["corners_for"].values())
    model["corners_avg"] = sum(vals) / len(vals) if vals else None
    con.execute("insert or replace into meta(k,v) values(?,?)", ("soccer_model", json.dumps(model)))
    con.commit()
    return model


def load(con):
    r = con.execute("select v from meta where k='soccer_model'").fetchone()
    return json.loads(r[0]) if r else None


# --------------------------------------------------------------------------- probabilities
def score_matrix(lh, la, rho=RHO, n=11):
    def pois(l, k):
        return math.exp(-l) * l ** k / math.factorial(k)
    M = [[pois(lh, i) * pois(la, j) for j in range(n)] for i in range(n)]
    M[0][0] *= max(0.0, 1 - lh * la * rho); M[0][1] *= max(0.0, 1 + lh * rho)
    M[1][0] *= max(0.0, 1 + la * rho); M[1][1] *= max(0.0, 1 - rho)
    s = sum(map(sum, M))
    return [[v / s for v in row] for row in M]


def _split(line):
    """A quarter line is half on each neighbouring half-goal line."""
    q = round(float(line) * 4) % 2
    return [line - 0.25, line + 0.25] if q == 1 else [line]


def p_1x2(M):
    n = len(M)
    h = sum(M[i][j] for i in range(n) for j in range(n) if i > j)
    d = sum(M[i][i] for i in range(n))
    return h, d, 1 - h - d


def p_cover(M, f):
    """Effective win probability of a bet whose result per score is f(i,j) -> margin (>0 win, 0 push, <0 lose)."""
    n = len(M)
    win = sum(M[i][j] for i in range(n) for j in range(n) if f(i, j) > 1e-9)
    lose = sum(M[i][j] for i in range(n) for j in range(n) if f(i, j) < -1e-9)
    return win / (win + lose) if win + lose > 0 else 0.5


def p_over(M, line):
    return sum(p_cover(M, lambda i, j, L=L: (i + j) - L) for L in _split(line)) / len(_split(line))


def p_home_ah(M, line):
    return sum(p_cover(M, lambda i, j, L=L: (i - j) + L) for L in _split(line)) / len(_split(line))


def market_lambdas(fh, fa, f_over, line):
    """Expected goals implied by the market's 1X2 and total (used for the market side of Jerry's spin)."""
    from scipy.optimize import minimize
    def loss(x):
        lh, la = math.exp(x[0]), math.exp(x[1])
        M = score_matrix(lh, la)
        h, d, a = p_1x2(M)
        e = (h - fh) ** 2 + (a - fa) ** 2
        if f_over is not None and line is not None:
            e += (p_over(M, line) - f_over) ** 2
        return e
    r = minimize(loss, [math.log(1.4), math.log(1.1)], method="Nelder-Mead", options={"xatol": 1e-4, "fatol": 1e-9})
    return math.exp(r.x[0]), math.exp(r.x[1])


def _devig(prices):
    inv = [1 / p for p in prices]
    s = sum(inv)
    return [x / s for x in inv]


def _pin(con, eid):
    """Sharp quotes {market: {outcome: (line, price)}} from the first sharp book that has them."""
    out = {}
    for bk in ("pinnacle", "lowvig", "betonlineag"):
        for r in con.execute("""select market, outcome, line, price from last_quote where event_id=? and book=?
                                and coalesce(player,'')=''""", (eid, bk)):
            out.setdefault(r[0], {}).setdefault(r[1], (r[2], r[3]))
    return out


def _days_since(last, commence):
    try:
        return (date.fromisoformat(str(commence)[:10]) - date.fromisoformat(last)).days
    except Exception:                                          # noqa: BLE001
        return None


def predict(model, home_e, away_e, commence, neutral=False):
    """Expected goals for an ESPN-named fixture, with the matchup priors and a note of each."""
    mu, hm = model["mu"], model["home"]
    att, de = model["att"], model["def"]
    lh = math.exp(mu + (0 if neutral else hm) + att[home_e] - de[away_e])
    la = math.exp(mu + att[away_e] - de[home_e])
    notes = []
    for side, team in (("h", home_e), ("a", away_e)):
        ds = _days_since(model["last"].get(team, ""), commence)
        if ds is not None and 0 < ds <= REST_DAYS:
            if side == "h":
                lh *= REST_ATT; la *= REST_DEF
            else:
                la *= REST_ATT; lh *= REST_DEF
            notes.append(f"{team} on {ds} days' rest")
    cavg = model.get("corners_avg")
    cfor, cag = model.get("corners_for", {}), model.get("corners_against", {})
    if cavg:
        for side, t, o in (("h", home_e, away_e), ("a", away_e, home_e)):
            if t in cfor and o in cag:
                idx = (cfor[t] / cavg) * (cag[o] / cavg)
                adj = max(-CORNER_CAP, min(CORNER_CAP, 0.10 * (idx - 1)))
                if abs(adj) >= 0.02:
                    if side == "h":
                        lh *= 1 + adj
                    else:
                        la *= 1 + adj
                    notes.append(f"set pieces: {t} {cfor[t]:.1f} corners/game vs {o} conceding {cag[o]:.1f} ({adj * 100:+.0f}% xG)")
    return lh, la, notes


def likely_scorers(con, team_key, lam, n=2):
    """Top recent scorers for a team from ESPN boxes the grader stored, with anytime chances."""
    try:
        names = [r[0] for r in con.execute("select distinct team from soccer_box")]
        team_espn, _sc = best_name(team_key, names, 0.6)
        if not team_espn:
            return []
        rows = con.execute("""select player, sum(goals) g from soccer_box where team=? group by player_norm
                              order by g desc limit 6""", (team_espn,)).fetchall()
        tot = con.execute("select sum(goals) from soccer_box where team=?", (team_espn,)).fetchone()[0] or 0
    except Exception:                                          # noqa: BLE001
        return []
    if not tot or tot < 3:
        return []
    out = []
    for r in rows[:n]:
        share = r[1] / tot
        out.append(f"{r[0]} {1 - math.exp(-lam * share):.0%}")
    return out


def refresh(con, now=None, L=None, jr=None, fit_every_h=6):
    """Hourly: top up data, refit every few hours, write model rows for EPL/UCL matches in the next 48h."""
    ensure(con)
    now = now or datetime.now(UTC)
    status = {"data": None, "fit": None, "rows": 0, "matched": 0, "unmatched": []}
    try:
        status["data"] = backfill(con, now)
    except Exception as e:                                     # noqa: BLE001
        status["data"] = f"error: {str(e)[:100]}"
    model = load(con)
    stale = (not model) or (datetime.fromisoformat(model["ts"]) < now - timedelta(hours=fit_every_h))
    if stale:
        try:
            model = fit(con, now) or model
            status["fit"] = "refit" if model else "not enough data yet"
        except Exception as e:                                 # noqa: BLE001
            status["fit"] = f"error: {str(e)[:100]}"
    else:
        status["fit"] = f"cached {model['ts']}"
    if not model:
        return status
    teams = list(model["att"].keys())
    evs = [dict(r) for r in con.execute("""select * from events where sport in ('EPL','UCL') and commence>? and commence<?
                                           order by commence""", (now.isoformat(timespec="seconds"),
                                                                  (now + timedelta(hours=48)).isoformat(timespec="seconds")))]
    rows = []
    for ev in evs:
        he, _s1 = best_name(norm(canon(ev["home"])), teams, 0.6); ae, _s2 = best_name(norm(canon(ev["away"])), teams, 0.6)
        if not he or not ae or he == ae:
            status["unmatched"].append(f"{ev['away']} @ {ev['home']}")
            continue
        status["matched"] += 1
        q = _pin(con, ev["event_id"])
        h2h = q.get("h2h", {})
        lh, la, notes = predict(model, he, ae, ev["commence"])
        M = score_matrix(lh, la)
        ph, pd, pa = p_1x2(M)
        wgt = MODEL_WEIGHT.get(ev["sport"], 0.3)
        if L is not None and hasattr(L, "fitted_anchor"):
            try:
                wgt = L.fitted_anchor(con, ev["sport"], "h2h", default=wgt)
            except Exception:                                  # noqa: BLE001
                pass
        ts = now.isoformat(timespec="seconds")
        detail = (f"xG {lh:.2f}-{la:.2f}; ratings att/def {ev['home']} {model['att'][he]:+.2f}/{model['def'][he]:+.2f}, "
                  f"{ev['away']} {model['att'][ae]:+.2f}/{model['def'][ae]:+.2f}; games {model['games'].get(he, 0)}/{model['games'].get(ae, 0)}"
                  + (f"; {'; '.join(notes)}" if notes else ""))
        sc_h, sc_a = likely_scorers(con, he, lh), likely_scorers(con, ae, la)
        if sc_h or sc_a:
            detail += f"; likely scorers {', '.join(sc_h + sc_a)}"
        mkt = {}
        if ev["home"] in h2h and ev["away"] in h2h and "Draw" in h2h:
            fh, fd, fa = _devig([h2h[ev["home"]][1], h2h["Draw"][1], h2h[ev["away"]][1]])
            mkt["h2h"] = (fh, fd, fa)
            for oc, pm, pf in ((ev["home"], ph, fh), ("Draw", pd, fd), (ev["away"], pa, fa)):
                pb = wgt * pm + (1 - wgt) * pf
                e = pb - pf
                call = f"Lean {oc}" if e >= LEAN_EDGE else "Sit"
                rows.append(dict(event_id=ev["event_id"], market="h2h", outcome=oc, player="", line=None,
                                 model_prob=round(pb, 4), fair_prob=round(pf, 4), edge=round(e, 4), call=call,
                                 note=f"{VERSION} raw {pm:.3f}", reasoning=f"KRONOS soccer: {detail}; model weight {wgt:.2f}",
                                 model_number=round(lh - la, 3), market_number=None, components={"lh": lh, "la": la}))
        tot = q.get("totals", {})
        if "Over" in tot and "Under" in tot and tot["Over"][0] is not None and abs(tot["Over"][0] - (tot["Under"][0] or 0)) < 1e-9:
            L_ = float(tot["Over"][0])
            fo, fu = _devig([tot["Over"][1], tot["Under"][1]])
            mkt["tot"] = (fo, L_)
            pm = p_over(M, L_)
            pb = wgt * pm + (1 - wgt) * fo
            e = pb - fo
            call = "Lean Over" if e >= LEAN_EDGE else "Lean Under" if e <= -LEAN_EDGE else "Sit"
            rows.append(dict(event_id=ev["event_id"], market="totals", outcome="Over", player="", line=L_,
                             model_prob=round(pb, 4), fair_prob=round(fo, 4), edge=round(e, 4), call=call,
                             note=f"{VERSION} raw {pm:.3f}", reasoning=f"KRONOS soccer: {detail}",
                             model_number=round(lh + la, 3), market_number=L_, components={"lh": lh, "la": la}))
        sp = q.get("spreads", {})
        if ev["home"] in sp and ev["away"] in sp and sp[ev["home"]][0] is not None:
            hl = float(sp[ev["home"]][0])
            fh_, fa_ = _devig([sp[ev["home"]][1], sp[ev["away"]][1]])
            pm = p_home_ah(M, hl)
            pb = wgt * pm + (1 - wgt) * fh_
            e = pb - fh_
            call = f"Lean {ev['home']}" if e >= LEAN_EDGE else f"Lean {ev['away']}" if e <= -LEAN_EDGE else "Sit"
            rows.append(dict(event_id=ev["event_id"], market="spreads", outcome=ev["home"], player="", line=hl,
                             model_prob=round(pb, 4), fair_prob=round(fh_, 4), edge=round(e, 4), call=call,
                             note=f"{VERSION} raw {pm:.3f}", reasoning=f"KRONOS soccer: {detail}",
                             model_number=round(lh - la, 3), market_number=-hl, components={"lh": lh, "la": la}))
        if jr is not None:
            try:
                mlh = mla = None
                if "h2h" in mkt:
                    fo_, L2 = mkt.get("tot", (None, None))
                    mlh, mla = market_lambdas(mkt["h2h"][0], mkt["h2h"][2], fo_, L2)
                jr.record_numbers(con, event_id=ev["event_id"], sport=ev["sport"], home=ev["home"], away=ev["away"],
                                  commence=ev["commence"], margin=lh - la, total=lh + la, p_home=ph,
                                  mkt_margin=None if mlh is None else mlh - mla, mkt_total=None if mlh is None else mlh + mla,
                                  mkt_p_home=mkt["h2h"][0] if "h2h" in mkt else None,
                                  checks={"team_data": min(model["games"].get(he, 0), model["games"].get(ae, 0)) >= 8},
                                  detail=detail)
            except Exception:                                  # noqa: BLE001
                pass
    if rows and L is not None:
        try:
            L.write_probs(con, rows, now); con.commit()
        except Exception as e:                                 # noqa: BLE001
            status["write_error"] = str(e)[:100]
        try:
            L.paper_log(con, rows, now); con.commit()
        except Exception as e:                                 # noqa: BLE001
            status["paper_error"] = str(e)[:100]
    status["rows"] = len(rows)
    con.execute("insert or replace into meta(k,v) values(?,?)", ("soccer_status", json.dumps(status)[:2000]))
    con.commit()
    return status
'''

_LEDGER_SRC = r'''"""
kronos_ledger — one KRONOS prediction for every tracked match, logged before kickoff, graded for free.
(ledger-v1, 2026-11-01)

Every event in the desk (NFL, NBA, NHL, EPL, UCL, UFC) gets a paper pick in each game-line market it
has (moneyline/1X2, total, spread/handicap), logged LEDGER_LEAD minutes before kickoff so it uses the
latest lineup-driven prices. Never "no bet": every market gets a side.

Side choice (v2, 2026-11-01): every side is priced at its best CT price (Pinnacle if none) and the pick is the
side with the best EV at that price by the sport model; with no model row, a CT price that beats Pinnacle's
fair, else the sharp-money side, else "no view" (the side priced closest to fair, no favourite bias).
Two tiers only: BET (positive EV at a CT book by the kronos_edge rule, projection agrees with the side)
staked 0.25u / 0.5u / 1u by EV, and LEAN at 0u, logged for learning and judged on CLV, not units.
Every row carries the 22 KRONOS signals, so the learning layer can measure them.

Grading: ESPN public scoreboards (free, no Odds API credits) for every sport; closing line value from
the desk's own Pinnacle tape. Extra-time / penalty finishes in soccer are left for the desk's grader
(1X2 settles on 90 minutes).
"""
import json, math, os, re, unicodedata
from datetime import datetime, timezone, timedelta

UTC = timezone.utc
VERSION = "ledger-v2-2026-11-01"
LEDGER_LEAD = int(os.environ.get("LEDGER_LEAD_MIN", "90"))
CT_BOOKS = ("draftkings", "fanduel", "fanatics")
SHARP = ("pinnacle", "lowvig", "betonlineag")
MARKETS = {"NFL": ("h2h", "spreads", "totals"), "NBA": ("h2h", "spreads", "totals"), "NHL": ("h2h", "spreads", "totals"),
           "EPL": ("h2h", "spreads", "totals"), "UCL": ("h2h", "spreads", "totals"), "UFC": ("h2h",),
           "MLB": ("h2h", "spreads", "totals")}
GRADES = ((0.05, "A", 1.0), (0.03, "B", 0.5), (0.015, "C", 0.25))
D_STAKE = 0.1
BIG_GAP = float(os.environ.get("LEDGER_BIG_GAP", "0.08"))
NEW_BETS = []          # BET picks logged since the caller last drained this list (for Telegram)
CAP_GRADE = os.environ.get("LEDGER_CAP_GRADE", "B")
ESPN = {"NFL": "football/nfl", "NBA": "basketball/nba", "NHL": "hockey/nhl", "MLB": "baseball/mlb",
        "EPL": "soccer/eng.1", "UCL": "soccer/uefa.champions", "UFC": "mma/ufc"}
GRADE_AFTER_MIN = {"NFL": 170, "NBA": 120, "NHL": 120, "MLB": 150, "EPL": 105, "UCL": 105, "UFC": 30}


def _iso(t):
    return t.isoformat(timespec="seconds")


def _ts(s):
    t = datetime.fromisoformat(str(s).replace("Z", "+00:00"))
    return t if t.tzinfo else t.replace(tzinfo=UTC)


def _same(a, b):
    if a is None and b is None:
        return True
    if a is None or b is None:
        return False
    return abs(float(a) - float(b)) < 1e-9


def _devig(prices):
    inv = [1 / float(p) for p in prices]
    s = sum(inv)
    return [x / s for x in inv]


# --------------------------------------------------------------------------- market state
def sides(con, eid, market):
    """Current sharp sides for a market: [(outcome, line, price, book)], same-line pairs only."""
    for bk in SHARP:
        rows = [tuple(r) for r in con.execute("""select outcome, line, price from last_quote where event_id=? and book=?
                                                 and market=? and coalesce(player,'')=''""", (eid, bk, market))]
        if not rows:
            continue
        if market == "totals":
            o = [r for r in rows if r[0] == "Over"]; u = [r for r in rows if r[0] == "Under"]
            if o and u and _same(o[0][1], u[0][1]):
                return [(o[0][0], o[0][1], o[0][2], bk), (u[0][0], u[0][1], u[0][2], bk)]
            continue
        if market == "spreads":
            if len(rows) == 2 and rows[0][1] is not None and rows[1][1] is not None and _same(rows[0][1], -rows[1][1]):
                return [(r[0], r[1], r[2], bk) for r in rows]
            continue
        return [(r[0], r[1], r[2], bk) for r in rows]
    # no sharp book: any book that has the full market
    rows = [tuple(r) for r in con.execute("""select outcome, line, price, book from last_quote where event_id=? and market=?
                                             and coalesce(player,'')='' order by book""", (eid, market))]
    by = {}
    for r in rows:
        by.setdefault(r[3], []).append(r)
    for bk, rs in by.items():
        if market == "h2h" or len(rs) == 2:
            return [(r[0], r[1], r[2], bk) for r in rs]
    return []


def best_ct(con, eid, market, outcome, line):
    rows = con.execute(f"""select book, line, price from last_quote where event_id=? and market=? and outcome=?
                           and coalesce(player,'')='' and book in ({','.join('?' * len(CT_BOOKS))})""",
                       (eid, market, outcome, *CT_BOOKS)).fetchall()
    rows = [r for r in rows if market == "h2h" or _same(r[1], line)]
    if not rows:
        return None
    r = max(rows, key=lambda r: r[2])
    return {"book": r[0], "line": r[1], "price": float(r[2])}


def model_probs_for(con, eid, market, outs):
    """{outcome: model prob} from model_probs, completing two-way markets from one stored row."""
    rows = {r[0]: (r[1], r[2]) for r in con.execute("""select outcome, model_prob, line from model_probs where event_id=?
                                                       and market=? and coalesce(player,'')='' and model_prob is not null""",
                                                    (eid, market))}
    if not rows:
        return {}
    out = {}
    for o, line, *_ in outs:
        if o in rows:
            out[o] = float(rows[o][0])
    if len(outs) == 2 and len(out) == 1:
        o1 = next(iter(out)); o2 = [o for o, *_ in outs if o != o1][0]
        out[o2] = 1 - out[o1]
    if market == "spreads":
        # a stored spread row at a different line than the current one is stale: drop it
        for o, line, *_ in outs:
            if o in rows and rows[o][1] is not None and line is not None and not _same(rows[o][1], line):
                return {}
    return out


def bet_stake(is_bet, ev_mod, ev_mkt, validated=False):
    """Two tiers (2026-11-01): BET staked by EV at the CT price; everything else LEAN at 0u."""
    if not is_bet:
        return "LEAN", 0.0
    ev = max(x for x in (ev_mod, ev_mkt) if x is not None)
    if ev >= 0.05 and (validated or (ev_mkt is not None and ev_mkt >= 0.05)):
        return "BET", 1.0
    if ev >= 0.03:
        return "BET", 0.5
    return "BET", 0.25


def projection_agrees(con, ev, market, sel, line):
    """(True/False/None, text): does KRONOS's projected score back this side?"""
    try:
        r = con.execute("select margin, total from jerry_numbers where event_id=?", (ev["event_id"],)).fetchone()
    except Exception:                                          # noqa: BLE001
        return None, ""
    if not r or r[0] is None:
        return None, ""
    margin, total = float(r[0]), (float(r[1]) if r[1] is not None else None)
    home = sel == ev["home"]
    if market == "totals" and total is not None and line is not None:
        ok = (total > float(line)) if sel == "Over" else (total < float(line))
        return ok, f"projection: total {total:.1f} vs {float(line):g} ({'agrees' if ok else 'disagrees'})"
    if market == "spreads" and line is not None and sel in (ev["home"], ev["away"]):
        mine = margin if home else -margin
        ok = mine + float(line) > 0
        return ok, f"projection: {sel} by {mine:+.1f} vs line {float(line):+g} ({'agrees' if ok else 'disagrees'})"
    if market == "h2h" and sel in (ev["home"], ev["away"]):
        mine = margin if home else -margin
        ok = mine > 0
        return ok, f"projection: {sel} by {mine:+.1f} ({'agrees' if ok else 'disagrees'})"
    return None, ""


def grade_for(edge, has_model):
    if not has_model:
        return "D", D_STAKE
    for th, g, st in GRADES:
        if edge >= th:
            order = "ABCD"
            if order.index(g) < order.index(CAP_GRADE):
                g = CAP_GRADE; st = dict((x[1], x[2]) for x in GRADES)[g]
            return g, st
    return "D", D_STAKE


def model_name(L, sport, market):
    try:
        return L.model_version(sport, market) if L is not None else f"{sport.lower()}-model"
    except Exception:                                          # noqa: BLE001
        return f"{sport.lower()}-model"


# --------------------------------------------------------------------------- logging
def ensure(con):
    cols = {r[1] for r in con.execute("pragma table_info(bets)")}
    for c, t in (("paper", "int"), ("signals", "text"), ("model_version", "text"), ("hours_to_start", "real"),
                 ("edge", "real"), ("fair_prob", "real"), ("evidence_kind", "text"), ("logged_call", "text"),
                 ("sharp_flag", "text"), ("card_tags", "text"), ("comp_json", "text")):
        if c not in cols:
            con.execute(f"alter table bets add column {c} {t}")
    con.execute("create index if not exists bets_ledger on bets(evidence_kind, event_id, market)")


def log_event(con, ev, now, L=None, jr=None, js=None):
    """Log one ledger pick per game-line market for this event. Returns the number logged."""
    n = 0
    for market in MARKETS.get(ev["sport"], ("h2h",)):
        if con.execute("select 1 from bets where evidence_kind='ledger' and event_id=? and market=?",
                       (ev["event_id"], market)).fetchone():
            continue
        outs = sides(con, ev["event_id"], market)
        if len(outs) < 2:
            continue
        fair = _devig([o[2] for o in outs])
        fp = {o[0]: f for o, f in zip(outs, fair)}
        mp = model_probs_for(con, ev["event_id"], market, outs)
        has_model = len(mp) == len(outs)
        why = []
        # price every side at its best CT price (Pinnacle if no CT price) and pick on EV at that price (2026-11-01)
        quotes = {}
        for o in outs:
            q = best_ct(con, ev["event_id"], market, o[0], o[1])
            quotes[o[0]] = (q["price"], q["book"], True) if q else (float(o[2]), o[3], False)
        def _ev(o, use_model):
            pr = quotes[o[0]][0]
            return ((mp[o[0]] if use_model else fp[o[0]]) * pr) - 1
        price_edges = [o for o in outs if quotes[o[0]][2] and _ev(o, False) >= 0.015]
        if has_model:
            pick = max(outs, key=lambda o: _ev(o, True))
            edge = mp[pick[0]] - fp[pick[0]]
            why.append(f"model {mp[pick[0]]:.1%} vs fair {fp[pick[0]]:.1%}")
            kind = "model"
        elif price_edges:
            pick = max(price_edges, key=lambda o: _ev(o, False))
            edge = 0.0
            why.append("no model row: CT price beats Pinnacle fair")
            kind = "market"
        else:
            scores = {}
            for o in outs:
                try:
                    s_ = jr.sharp_signal(con, ev["event_id"], market, o[0]) if jr else {}
                except Exception:                              # noqa: BLE001
                    s_ = {}
                scores[o[0]] = (s_.get("score") or 0, fp[o[0]])
            sharp = [o for o in outs if scores[o[0]][0] > 0]
            if sharp:
                pick = max(sharp, key=lambda o: scores[o[0]])
                why.append("no model row: sharp-money side")
            else:   # no view: the side whose best price is closest to fair (no favourite bias, 2026-11-01)
                pick = max(outs, key=lambda o: _ev(o, False))
                why.append("no model row, no sharp side: no view, best price logged")
            edge = 0.0
            kind = "market"
        sel, line = pick[0], pick[1]
        price, book, from_ct = quotes[sel]
        tags = [] if from_ct else ["no CT price"]
        try:
            sig = jr.sharp_signal(con, ev["event_id"], market, sel) if jr else {}
        except Exception:                                      # noqa: BLE001
            sig = {}
        try:
            import kronos_edge as _ke
            is_bet, bet_why, ev_mod, ev_mkt = _ke.bet_check(price, from_ct, fp[sel], mp.get(sel) if has_model else None,
                                                            flag_label=(sig or {}).get("label", ""), gap=edge if has_model else None)
        except Exception:                                      # noqa: BLE001
            is_bet, bet_why, ev_mod, ev_mkt = False, "", None, price * fp[sel] - 1
        # rule 13: the projected score must agree with the side, or it can't be a BET
        proj_ok, proj_txt = projection_agrees(con, ev, market, sel, line)
        if proj_txt:
            why.append(proj_txt)
        if is_bet and proj_ok is False:
            is_bet = False
            why.append("BET withheld: projection disagrees with the side")
        grade, stake = bet_stake(is_bet, ev_mod, ev_mkt)
        if has_model and edge > BIG_GAP:
            tags.append(f"big gap {edge:.0%}: check team news")
        ev_pct = price * fp[sel] - 1
        if ev_mod is not None and has_model:
            why.append(f"model EV {ev_mod:+.1%} at this price")
        if is_bet:
            why.append("BET: " + bet_why)
        signals = None
        if js is not None:
            try:
                extra = {"sig": sig}
                if has_model:
                    extra["pc"] = {"p_side": mp[sel]}
                signals = json.dumps(js.capture(con, ev, market, sel, "", line, price, fp[sel], extra))
            except Exception:                                  # noqa: BLE001
                signals = None
        mver = model_name(L, ev["sport"], market) if has_model else "market"
        try:
            hrs = round((_ts(ev["commence"]) - now).total_seconds() / 3600, 2)
        except Exception:                                      # noqa: BLE001
            hrs = None
        note = (f"KRONOS ledger | {'BET ' + format(stake, 'g') + 'u' if is_bet else 'LEAN 0u'} | {kind} ({mver}) | " + "; ".join(why) +
                f" | EV {ev_pct * 100:+.1f}% at {book}" + (f" | {', '.join(tags)}" if tags else ""))
        try:
            import kronos_master as _km
            ctx = _km.event_context(con, ev)
            note += f" | roster/schedule: {ctx['text']}" if ctx.get("text") else " | roster/schedule: nothing flagged"
        except Exception:                                      # noqa: BLE001
            pass
        con.execute("""insert into bets(placed_ts, sport, event_id, game, commence, market, selection, player, line, price,
                       book, stake, model_prob, note, paper, signals, model_version, hours_to_start, edge, fair_prob,
                       evidence_kind, logged_call, sharp_flag, card_tags)
                       values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,2,?,?,?,?,?,?,?,?,?)""",
                    (_iso(now), ev["sport"], ev["event_id"], f"{ev['away']} @ {ev['home']}", ev["commence"], market, sel, "",
                     line, price, book, stake, round(mp[sel], 4) if has_model else round(fp[sel], 4), note[:600],
                     signals, f"{VERSION}+{mver}", hrs, round(edge, 4), round(fp[sel], 4), "ledger",
                     (f"BET {stake:g}u" if is_bet else "LEAN 0u"), (sig or {}).get("label"),
                     json.dumps({"grade": grade, "kind": kind, "tags": tags, "bet": is_bet,
                                 "ev_model": None if ev_mod is None else round(ev_mod, 4), "ev_market": round(ev_pct, 4)})))
        if is_bet:
            ln = "" if line is None else (f" {line:+g}" if market == "spreads" else f" {line:g}")
            NEW_BETS.append(f"KRONOS BET: {ev['away']} @ {ev['home']} ({ev['sport']})\n{market}: {sel}{ln} at "
                            f"{book} {price:.2f}, stake {stake:g}u\n{bet_why}")
        n += 1
    return n


def log_due(con, now=None, L=None, jr=None, js=None, lead_min=None):
    """Every event starting within the lead window (and not yet started) gets its ledger picks."""
    ensure(con)
    now = now or datetime.now(UTC)
    lead = LEDGER_LEAD if lead_min is None else lead_min
    evs = [dict(r) for r in con.execute("select * from events where commence>? and commence<=? order by commence",
                                        (_iso(now), _iso(now + timedelta(minutes=lead))))]
    n = 0
    for ev in evs:
        try:
            n += log_event(con, ev, now, L, jr, js)
        except Exception as e:                                 # noqa: BLE001
            con.execute("insert or replace into meta(k,v) values(?,?)",
                        ("ledger_error", f"{_iso(now)} {ev.get('event_id')} {str(e)[:150]}"))
    con.commit()
    return n


# --------------------------------------------------------------------------- free grading (ESPN)
def _norm(s):
    s = unicodedata.normalize("NFKD", str(s or "")).encode("ascii", "ignore").decode().lower()
    s = s.replace("&", " and ").replace("-", " ").replace(".", " ").replace("'", "")
    return re.sub(r"\s+", " ", re.sub(r"[^a-z0-9 ]", " ", s)).strip()


_STOP = {"fc", "afc", "cf", "sc", "the", "and", "de", "club", "calcio", "ac", "as", "fk", "sk", "cp"}
_ALIAS = {"inter milan": "internazionale", "la clippers": "los angeles clippers", "la lakers": "los angeles lakers",
          "sporting lisbon": "sporting cp", "paris saint germain": "paris saint germain"}


def _tok(s):
    n = _ALIAS.get(_norm(s), _norm(s))
    t = set(n.split())
    return (t - _STOP) or t


def _match(a, b):
    ta, tb = _tok(a), _tok(b)
    if not ta or not tb:
        return 0.0
    j = len(ta & tb) / len(ta | tb)
    return max(j, 0.75) if (ta <= tb or tb <= ta) else j


def _get(url, timeout=20):
    import requests
    r = requests.get(url, timeout=timeout, headers={"User-Agent": "Mozilla/5.0 (KRONOS desk)"})
    r.raise_for_status()
    return r.json()


def espn_finals(sport, day, get=_get):
    """[(home, away, hs, as, detail)] for team sports, [(fighter_a, fighter_b, winner, detail)] for UFC."""
    path = ESPN[sport]
    js = get(f"https://site.api.espn.com/apis/site/v2/sports/{path}/scoreboard?dates={day.replace('-', '')}&limit=300")
    out = []
    for ev in js.get("events", []):
        for comp in ev.get("competitions", []) or []:
            st = (comp.get("status") or ev.get("status") or {}).get("type", {})
            if not st.get("completed"):
                continue
            detail = str(st.get("detail") or st.get("shortDetail") or st.get("description") or "")
            cs = comp.get("competitors", [])
            if sport == "UFC":
                names = [((c.get("athlete") or {}).get("displayName") or (c.get("team") or {}).get("displayName", "")) for c in cs]
                win = [n for n, c in zip(names, cs) if c.get("winner")]
                if len(names) == 2:
                    out.append(("ufc", names[0], names[1], win[0] if win else None, detail))
                continue
            t = {c.get("homeAway"): c for c in cs}
            if "home" in t and "away" in t:
                try:
                    out.append(("team", t["home"]["team"]["displayName"], t["away"]["team"]["displayName"],
                                float(t["home"]["score"]), float(t["away"]["score"]), detail))
                except (KeyError, TypeError, ValueError):
                    pass
    return out


def settle(market, selection, line, home, away, hs, as_):
    if hs is None or as_ is None:
        return None
    if market == "h2h" and selection == "Draw":
        return "W" if hs == as_ else "L"
    mine = hs if selection == home else as_ if selection == away else None
    theirs = as_ if selection == home else hs if selection == away else None
    if market == "h2h" and mine is not None:
        return "W" if mine > theirs else "L" if mine < theirs else "P"
    if market == "spreads" and mine is not None and line is not None:
        parts = [float(line) - 0.25, float(line) + 0.25] if round(float(line) * 4) % 2 == 1 else [float(line)]
        res = [("W" if mine + p - theirs > 0 else "L" if mine + p - theirs < 0 else "P") for p in parts]
        return _combine(res)
    if market == "totals" and line is not None and selection in ("Over", "Under"):
        t = hs + as_
        parts = [float(line) - 0.25, float(line) + 0.25] if round(float(line) * 4) % 2 == 1 else [float(line)]
        res = [("P" if t == p else ("W" if (t > p) == (selection == "Over") else "L")) for p in parts]
        return _combine(res)
    return None


def _combine(res):
    if len(res) == 1:
        return res[0]
    s = set(res)
    if s == {"W"}: return "W"
    if s == {"L"}: return "L"
    if s == {"W", "P"}: return "HW"      # half win (quarter line)
    if s == {"L", "P"}: return "HL"      # half loss
    return "P"


def pnl_for(res, stake, price):
    stake = float(stake or 0); price = float(price or 1)
    return {"W": stake * (price - 1), "L": -stake, "P": 0.0, "HW": stake * (price - 1) / 2, "HL": -stake / 2}[res]


def closing(con, b):
    """Pinnacle's last pre-kickoff price on this side (same line if possible), plus a de-vigged close."""
    for extra, args in (("and line is ?", (b["line"],)), ("", ())):
        r = con.execute(f"""select book, line, price, ts from ticks where event_id=? and market=? and outcome=? and player=''
                            and ts<=? and book in ('pinnacle','lowvig','betonlineag') {extra}
                            order by (book='pinnacle') desc, ts desc limit 1""",
                        (b["event_id"], b["market"], b["selection"], b["commence"], *args)).fetchone()
        if r:
            break
    else:
        return None
    others = []
    for o in con.execute("""select distinct outcome from ticks where event_id=? and market=? and player='' and outcome<>?""",
                         (b["event_id"], b["market"], b["selection"])):
        ol = r[1]
        if b["market"] == "spreads" and ol is not None:
            ol = -float(ol)
        q = con.execute("""select price from ticks where event_id=? and market=? and outcome=? and player='' and book=?
                           and line is ? and ts<=? order by ts desc limit 1""",
                        (b["event_id"], b["market"], o[0], r[0], None if b["market"] == "h2h" else ol, b["commence"])).fetchone()
        if q:
            others.append(float(q[0]))
    fair = None
    if others:
        fair = _devig([float(r[2])] + others)[0]
    return {"book": r[0], "line": r[1], "price": float(r[2]), "fair": fair}


def grade_pending(con, now=None, jr=None, get=_get):
    """Grade every pending game-line bet (ledger, model, price-edge, real) from ESPN finals."""
    now = now or datetime.now(UTC)
    pend = [dict(r) for r in con.execute("""select * from bets where result='pending' and coalesce(player,'')=''
                                            and market in ('h2h','spreads','totals') and commence<=?""", (_iso(now),))]
    due = [b for b in pend if _ts(b["commence"]) + timedelta(minutes=GRADE_AFTER_MIN.get(b["sport"], 150)) <= now]
    cache, graded, held = {}, 0, 0
    for b in due:
        if b["sport"] not in ESPN:
            continue
        ev = con.execute("select home, away from events where event_id=?", (b["event_id"],)).fetchone()
        if not ev:
            continue
        home, away = ev[0], ev[1]
        d0 = _ts(b["commence"])
        hit = None
        for day in sorted({(d0 - timedelta(hours=8)).date().isoformat(), d0.date().isoformat()}):
            k = (b["sport"], day)
            if k not in cache:
                con.commit()                           # fix-v2.0.4: no write held open across an ESPN call
                try:
                    cache[k] = espn_finals(b["sport"], day, get=get)
                except Exception:                              # noqa: BLE001
                    cache[k] = []
            for g in cache[k]:
                if g[0] == "ufc":
                    s = min(_match(home, g[1]), _match(away, g[2])) if True else 0
                    s2 = min(_match(home, g[2]), _match(away, g[1]))
                    if max(s, s2) >= 0.5:
                        hit = g; break
                else:
                    if min(_match(home, g[1]), _match(away, g[2])) >= 0.5:
                        hit = g; break
            if hit:
                break
        if not hit:
            continue
        if hit[0] == "ufc":
            winner = hit[3]
            if winner is None:
                res = "P"
            else:
                res = "W" if _match(b["selection"], winner) >= 0.5 else "L"
            hs = as_ = None
        else:
            _, eh, ea, hs, as_, detail = hit
            if b["sport"] in ("EPL", "UCL") and re.search(r"aet|pen|extra", detail, re.I):
                held += 1
                continue                                       # 1X2 settles on 90 minutes: leave for the desk / manual
            res = settle(b["market"], b["selection"], b["line"], home, away, hs, as_)
        if not res:
            continue
        c = closing(con, b)
        clv = None
        if c and jr is not None:
            try:
                clv = jr.clv_pp(b["line"], b["price"], c["line"], c["price"], b["market"], b["selection"], close_fair=c["fair"])
            except Exception:                                  # noqa: BLE001
                clv = None
        stored = {"HW": "W", "HL": "L"}.get(res, res)
        con.execute("""update bets set result=?, pnl=?, home_score=?, away_score=?, close_book=?, close_line=?, close_price=?,
                       clv_pp=coalesce(clv_pp, ?), graded_ts=?, note=coalesce(note,'')||? where id=? and result='pending'""",
                    (stored, round(pnl_for(res, b["stake"], b["price"]), 4), hs, as_, c["book"] if c else None,
                     c["line"] if c else None, c["price"] if c else None, clv, _iso(now),
                     (" | half " + ("win" if res == "HW" else "loss") if res in ("HW", "HL") else "") + " | graded (ESPN)",
                     b["id"]))
        if hs is not None:
            try:
                con.execute("insert or replace into final_scores values(?,?,?,?,?)", (b["event_id"], b["sport"], hs, as_, _iso(now)))
            except Exception:                                  # noqa: BLE001
                pass
        graded += 1
    con.commit()
    return {"due": len(due), "graded": graded, "held_extra_time": held}


# --------------------------------------------------------------------------- learning dedupe
def install(js):
    """The learning layer counts each (event, market, side) once, preferring the ledger row, so a game
    that has both a model paper row and a ledger row is not double-counted."""
    if js is None or getattr(js, "_ledger_installed", False):
        return False

    def _graded_rows(con):
        rows, seen = [], {}
        for b in con.execute("""select result, fair_prob, model_prob, price, clv_pp, signals, sport, market, evidence_kind,
                                       hours_to_start, event_id, selection, coalesce(player,'') player, graded_ts
                                from bets where paper in (1, 2) and result in ('W','L') and signals is not null
                                order by (evidence_kind='ledger') desc, id"""):
            key = (b["event_id"], b["market"], b["selection"], b["player"])
            if key in seen:
                continue
            seen[key] = 1
            try:
                sg = json.loads(b["signals"])
            except Exception:                                  # noqa: BLE001
                continue
            f = b["fair_prob"] or b["model_prob"]
            if not f:
                continue
            rows.append((1 if b["result"] == "W" else 0, float(f), sg, b))
        return rows

    js._graded_rows = _graded_rows
    js._ledger_installed = True
    return True


# --------------------------------------------------------------------------- reporting
def coverage(con, now=None, L=None):
    """For every tracked sport: events in the next 48h, how many have model rows, and ledger status."""
    now = now or datetime.now(UTC)
    out = {}
    for sp in ("NFL", "NBA", "NHL", "EPL", "UCL", "UFC"):
        evs = [r[0] for r in con.execute("select event_id from events where sport=? and commence>? and commence<?",
                                         (sp, _iso(now), _iso(now + timedelta(hours=48))))]
        with_model = 0
        for e in evs:
            if con.execute("select 1 from model_probs where event_id=? and coalesce(player,'')='' limit 1", (e,)).fetchone():
                with_model += 1
        out[sp] = {"events_48h": len(evs), "with_model_rows": with_model,
                   "model": model_name(L, sp, "h2h") if L is not None else "?"}
    return out


def feed_block(con, now=None, L=None):
    now = now or datetime.now(UTC)
    lines = ["", "", f"KRONOS LEDGER ({VERSION}: one pick per market for every tracked match, logged {LEDGER_LEAD} min "
             "before kickoff, graded free from ESPN; BET = +EV at a CT book (0.25/0.5/1u by EV), LEAN = 0u for learning):"]
    try:
        cov = coverage(con, now, L)
        lines.append("  model coverage next 48h: " + "; ".join(
            f"{sp} {c['with_model_rows']}/{c['events_48h']} games ({c['model']})" for sp, c in cov.items()))
    except Exception as e:                                     # noqa: BLE001
        lines.append(f"  coverage unavailable ({str(e)[:80]})")
    try:
        rows = con.execute("""select sport, coalesce(json_extract(card_tags,'$.kind'),'?') kind, count(*) n,
                                     sum(result='pending') p, sum(result='W') w, sum(result='L') l, sum(result='P') pu,
                                     round(sum(case when result in ('W','L','P') then pnl else 0 end),2) u,
                                     round(sum(case when result in ('W','L','P') then stake else 0 end),2) st,
                                     round(avg(clv_pp),2) clv, sum(clv_pp>0) bc, sum(clv_pp is not null) nc
                              from bets where evidence_kind='ledger' group by sport, kind order by sport, kind""").fetchall()
        if not rows:
            lines.append("  no ledger picks yet (the first ones log 90 min before the next kickoff)")
        for r in rows:
            roi = f"{(r['u'] / r['st']) * 100:+.1f}%" if r["st"] else "n/a"
            bc = f"{r['bc'] / r['nc']:.0%}" if r["nc"] else "n/a"
            lines.append(f"  {r['sport']} {r['kind']}: {r['n']} picks, {r['p']} pending | {r['w']}-{r['l']}-{r['pu']} | "
                         f"{r['u']:+.2f}u on {r['st']:.2f}u ({roi}) | CLV avg {r['clv'] if r['clv'] is not None else 'n/a'}pp, beat close {bc}")
        g = con.execute("""select coalesce(json_extract(card_tags,'$.grade'),'?') g, count(*) n, sum(result='W') w,
                                  sum(result='L') l, round(sum(case when result in ('W','L','P') then pnl else 0 end),2) u
                           from bets where evidence_kind='ledger' and result in ('W','L','P') group by g order by g""").fetchall()
        if g:
            lines.append("  by grade: " + "; ".join(f"{r['g']} {r['w']}-{r['l']} {r['u']:+.2f}u" for r in g))
        up = con.execute("""select sport, game, market, selection, line, price, book, stake, logged_call, commence
                            from bets where evidence_kind='ledger' and result='pending' order by commence limit 40""").fetchall()
        for r in up:
            ln = "" if r["line"] is None else (f" {r['line']:+g}" if r["market"] == "spreads" else f" {r['line']:g}")
            lines.append(f"  pick {r['sport']} {str(r['commence'])[:16]}Z {r['game']} | {r['market']} {r['selection']}{ln} "
                         f"{r['price']:.2f} {r['book']} | {r['logged_call']} {r['stake']:g}u")
        st = con.execute("select v from meta where k='ledger_grade'").fetchone()
        if st:
            lines.append(f"  last grading pass: {st[0]}")
        er = con.execute("select v from meta where k='ledger_error'").fetchone()
        if er:
            lines.append(f"  last ledger error: {er[0]}")
        ss = con.execute("select v from meta where k='soccer_status'").fetchone()
        if ss:
            lines.append(f"  soccer model: {ss[0][:400]}")
    except Exception as e:                                     # noqa: BLE001
        lines.append(f"  ledger report unavailable ({str(e)[:100]})")
    return "\n".join(lines) + "\n"
'''

_CHECK_SRC = r'''"""
kronos_checklist — the owner's 15-point game-analysis checklist, as data (checklist-v1, 2026-11-01).

Every NFL game gets the historical items computed from nflverse's games file (free; closing spreads,
totals, coaches, referees, rest, back to 1999):
   5  coaching: each head coach ATS as favourite / underdog (matching today's role) and the coaches' H2H
   6  officials: the crew chief's home-ATS, over % and primetime-vs-day over % (only once the crew is
      published; nflverse fills referees in late, so the analysis also checks the weekly assignment)
   7  spot: bounce-back (after a 14+ point loss) and let-down (after a 14+ point win or an upset win),
      league-wide and for this team
   8  role: the team's ATS in today's role (home dog, road fav, ...)
   9  series H2H: last 10 meetings straight up and ATS
  12  every trend printed as hits / n, rate, and the break-even at -110 (52.4%), with a small-sample flag
  10  a date "rhyme" line: shown, weight zero, never moves a pick
Other sports: these trend items are marked "no free closing-line history" (the analysis covers them from
sources at analysis time).
Signals (weight 0 until proven, one per checklist item, no duplicates): coach_ats, role_ats, h2h_ats,
spot_ats (side picks), ref_over (totals).
"""
import csv, io, json, math, os, time
from datetime import datetime, timezone, timedelta, date

UTC = timezone.utc
VERSION = "checklist-v1-2026-11-01"
GAMES_URLS = ["https://github.com/nflverse/nflverse-data/releases/download/schedules/games.csv",
              "https://raw.githubusercontent.com/nflverse/nfldata/master/data/games.csv"]
BREAKEVEN = 0.524
SEASONS_BACK = 3
SMALL_N = 20
NFL_ABBR = {"Arizona Cardinals": "ARI", "Atlanta Falcons": "ATL", "Baltimore Ravens": "BAL", "Buffalo Bills": "BUF",
            "Carolina Panthers": "CAR", "Chicago Bears": "CHI", "Cincinnati Bengals": "CIN", "Cleveland Browns": "CLE",
            "Dallas Cowboys": "DAL", "Denver Broncos": "DEN", "Detroit Lions": "DET", "Green Bay Packers": "GB",
            "Houston Texans": "HOU", "Indianapolis Colts": "IND", "Jacksonville Jaguars": "JAX", "Kansas City Chiefs": "KC",
            "Los Angeles Rams": "LA", "Los Angeles Chargers": "LAC", "Las Vegas Raiders": "LV", "Miami Dolphins": "MIA",
            "Minnesota Vikings": "MIN", "New England Patriots": "NE", "New Orleans Saints": "NO", "New York Giants": "NYG",
            "New York Jets": "NYJ", "Philadelphia Eagles": "PHI", "Pittsburgh Steelers": "PIT", "Seattle Seahawks": "SEA",
            "San Francisco 49ers": "SF", "Tampa Bay Buccaneers": "TB", "Tennessee Titans": "TEN", "Washington Commanders": "WAS"}
_CACHE = {"ts": 0, "rows": None}
_INFO = {}


def _get_text(url, timeout=60):
    import requests
    r = requests.get(url, timeout=timeout, headers={"User-Agent": "Mozilla/5.0 (KRONOS desk)"})
    r.raise_for_status()
    return r.text


def games(get_text=_get_text, max_age=6 * 3600):
    if _CACHE["rows"] is not None and time.time() - _CACHE["ts"] < max_age:
        return _CACHE["rows"]
    last = None
    for u in GAMES_URLS:
        try:
            rows = list(csv.DictReader(io.StringIO(get_text(u))))
            if rows:
                _CACHE.update(ts=time.time(), rows=rows)
                return rows
        except Exception as e:                                 # noqa: BLE001
            last = e
    if _CACHE["rows"] is not None:
        return _CACHE["rows"]
    raise last or RuntimeError("games file unavailable")


def _f(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def _played(rows, seasons):
    out = []
    for r in rows:
        if r.get("season") not in seasons:
            continue
        res, sl, tot, tl = _f(r.get("result")), _f(r.get("spread_line")), _f(r.get("total")), _f(r.get("total_line"))
        if res is None or sl is None:
            continue
        out.append(dict(r, _res=res, _sl=sl, _tot=tot, _tl=tl))
    out.sort(key=lambda r: r["gameday"])
    return out


def _ats(r, team):
    """+1 cover, 0 push, -1 no cover, for `team` in played row r."""
    m = r["_res"] - r["_sl"]                     # home margin against the spread
    if team == r["away_team"]:
        m = -m
    return 1 if m > 0 else 0 if m == 0 else -1


def _role(r, team):
    home = team == r["home_team"]
    fav = (r["_sl"] > 0) if home else (r["_sl"] < 0)
    if r["_sl"] == 0:
        return ("home" if home else "road") + " pick'em"
    return f"{'home' if home else 'road'} {'fav' if fav else 'dog'}"


def _rate(results):
    w = sum(1 for x in results if x > 0); l = sum(1 for x in results if x < 0)
    n = w + l
    return w, l, n, (w / n if n else None)


def _line(label, w, l, n, rate, favors=None, be=BREAKEVEN):
    if not n:
        return {"label": label, "n": 0, "text": f"{label}: no games"}
    z = (rate - 0.5) / math.sqrt(0.25 / n)
    tag = "small sample" if n < SMALL_N else ("clears break-even" if rate > be else "below break-even")
    return {"label": label, "n": n, "w": w, "l": l, "rate": round(rate, 3), "z": round(z, 2), "favors": favors,
            "text": f"{label}: {w}-{l} ({rate:.0%}, n {n}; break-even {be:.1%}; {tag})"}


def _spot_of(prev_row, team):
    mg = prev_row["_res"] if prev_row["home_team"] == team else -prev_row["_res"]
    was_dog = _role(prev_row, team).endswith("dog")
    if mg <= -14:
        return "bounce-back (lost by 14+)"
    if mg >= 14:
        return "let-down (won by 14+)"
    if mg > 0 and was_dog:
        return "let-down (upset win as an underdog)"
    return None


_SPOTS = {}


def _spot_table(rows, season):
    key = (id(rows), season)
    if key in _SPOTS:
        return _SPOTS[key]
    hist = _played(rows, {str(x) for x in range(season - 10, season + 1)})
    last = {}
    acc = {}
    for r in hist:
        for t in (r["home_team"], r["away_team"]):
            q = last.get((t, r["season"]))
            if q is not None:
                sp = _spot_of(q, t)
                if sp:
                    acc.setdefault(sp, []).append(_ats(r, t))
        for t in (r["home_team"], r["away_team"]):
            last[(t, r["season"])] = r
    out = {k: _rate(v) for k, v in acc.items()}
    _SPOTS.clear(); _SPOTS[key] = out
    return out


def nfl_game(home_name, away_name, commence, rows=None, line_home=None, total_line=None, referee=None):
    """The checklist trend items for one NFL game. line_home: today's home spread in nflverse sign
    (positive = home favoured); if None, taken from the games file."""
    rows = rows if rows is not None else games()
    H, A = NFL_ABBR.get(home_name), NFL_ABBR.get(away_name)
    if not H or not A:
        return {"ok": False, "why": "team not mapped"}
    day = str(commence)[:10]
    cur = next((r for r in rows if r.get("home_team") == H and r.get("away_team") == A and r.get("gameday", "")[:10] in
                {day, (date.fromisoformat(day) - timedelta(days=1)).isoformat()}), None)
    season = int(cur["season"]) if cur else date.fromisoformat(day).year
    seasons = {str(s) for s in range(season - SEASONS_BACK, season + 1)}
    past = [r for r in _played(rows, seasons) if r["gameday"] < day]
    allpast = [r for r in _played(rows, {str(s) for s in range(season - 10, season + 1)}) if r["gameday"] < day]
    sl = line_home if line_home is not None else (_f(cur.get("spread_line")) if cur else None)
    tl = total_line if total_line is not None else (_f(cur.get("total_line")) if cur else None)
    hc, ac = (cur.get("home_coach"), cur.get("away_coach")) if cur else (None, None)
    ref = referee or (cur.get("referee") if cur and cur.get("referee") else None)
    items = []
    sig = {}
    if sl is not None:
        home_role = "home pick'em" if sl == 0 else ("home fav" if sl > 0 else "home dog")
        away_role = "road pick'em" if sl == 0 else ("road dog" if sl > 0 else "road fav")
    else:
        home_role = away_role = None
    # 5: coaches ATS as fav / dog, and coach H2H
    for coach, team, role in ((hc, H, home_role), (ac, A, away_role)):
        if not coach or not role:
            continue
        want_fav = "fav" in role
        res = []
        for r in past:
            if r["home_coach"] == coach or r["away_coach"] == coach:
                t = r["home_team"] if r["home_coach"] == coach else r["away_team"]
                rl = _role(r, t)
                if ("fav" in rl) == want_fav and "pick" not in rl:
                    res.append(_ats(r, t))
        w, l, n, rt = _rate(res)
        if n:
            items.append(_line(f"#5 {coach} ATS as {'favourite' if want_fav else 'underdog'} (last {SEASONS_BACK}+ seasons)", w, l, n, rt,
                               favors=team if rt > BREAKEVEN else (A if team == H else H)))
    if hc and ac:
        res = []
        for r in allpast:
            if {r["home_coach"], r["away_coach"]} == {hc, ac}:
                t = r["home_team"] if r["home_coach"] == hc else r["away_team"]
                res.append(_ats(r, t))
        w, l, n, rt = _rate(res)
        items.append(_line(f"#5 coach H2H: {hc} vs {ac} ATS (10 seasons)", w, l, n, rt, favors=H if (rt or 0) > 0.5 else A) if n
                     else {"label": "#5 coach H2H", "n": 0, "text": f"#5 coach H2H: {hc} and {ac} have not met in 10 seasons"})
    # 6: officials
    if ref:
        rr = [r for r in past if r.get("referee") == ref]
        hw = [_ats(r, r["home_team"]) for r in rr]
        w, l, n, rt = _rate(hw)
        if n:
            items.append(_line(f"#6 {ref}'s crew: home team ATS", w, l, n, rt, favors=H if rt > 0.5 else A))
        ov = [1 if r["_tot"] > r["_tl"] else -1 if r["_tot"] < r["_tl"] else 0 for r in rr if r["_tot"] is not None and r["_tl"] is not None]
        w, l, n, rt = _rate(ov)
        if n:
            items.append(_line(f"#6 {ref}'s crew: overs", w, l, n, rt, favors="Over" if rt > 0.5 else "Under"))
            sig["ref_over"] = round(rt - 0.5, 3) if n >= 8 else None
        prime = [x for x, r in zip(ov, [r for r in rr if r["_tot"] is not None and r["_tl"] is not None]) if (r.get("gametime") or "00:00") >= "19:00"]
        w, l, n, rt = _rate(prime)
        if n:
            items.append(_line(f"#6 {ref}'s crew: overs in primetime", w, l, n, rt, favors="Over" if rt > 0.5 else "Under"))
    else:
        items.append({"label": "#6 officials", "n": 0, "text": "#6 officials: crew not in the free data yet (nflverse fills referees in late); check the weekly assignment"})
    # 7: bounce-back / let-down (league-wide rates precomputed once per games file)
    spots = _spot_table(rows, season)
    for team in (H, A):
        prev = [r for r in past if team in (r["home_team"], r["away_team"])]
        if not prev:
            continue
        spot = _spot_of(prev[-1], team)
        if not spot or spot not in spots:
            continue
        w, l, n, rt = spots[spot]
        items.append(_line(f"#7 {team} in a {spot} spot: league-wide ATS (10 seasons)", w, l, n, rt,
                           favors=team if rt > BREAKEVEN else (A if team == H else H)))
        sig.setdefault("spot", []).append((team, rt, n))
    # 8: role ATS for each team in today's role
    for team, role in ((H, home_role), (A, away_role)):
        if not role or "pick" in role:
            continue
        res = [_ats(r, team) for r in past if team in (r["home_team"], r["away_team"]) and _role(r, team) == role]
        w, l, n, rt = _rate(res)
        if n:
            items.append(_line(f"#8 {team} ATS as {role} (last {SEASONS_BACK}+ seasons)", w, l, n, rt,
                               favors=team if rt > BREAKEVEN else (A if team == H else H)))
            sig.setdefault("role", []).append((team, rt, n))
    # 9: series H2H, last 10 meetings
    mt = [r for r in allpast if {r["home_team"], r["away_team"]} == {H, A}][-10:]
    if mt:
        su = [1 if ((r["_res"] > 0) == (r["home_team"] == H)) and r["_res"] != 0 else (-1 if r["_res"] != 0 else 0) for r in mt]
        w, l, n, rt = _rate(su)
        items.append(_line(f"#9 series: {H} straight up in the last {len(mt)} meetings", w, l, n, rt, favors=H if (rt or 0) > 0.5 else A))
        w, l, n, rt = _rate([_ats(r, H) for r in mt])
        if n:
            items.append(_line(f"#9 series: {H} ATS in the last {len(mt)} meetings", w, l, n, rt, favors=H if rt > 0.5 else A))
            sig["h2h"] = (H, rt, n)
    # 10: rhyme (weight zero)
    try:
        d = date.fromisoformat(day)
        digits = sum(int(c) for c in d.strftime("%m%d"))
        rhyme = f"#10 rhyme (weight 0, never moves a pick): {d.strftime('%m/%d')} digits sum to {digits}"
        if sl is not None and abs(abs(sl) - digits) < 1e-9:
            rhyme += f", the same as the spread ({abs(sl):g})"
        items.append({"label": "#10 rhyme", "n": 0, "text": rhyme})
    except Exception:                                          # noqa: BLE001
        pass
    return {"ok": True, "home": H, "away": A, "coaches": (hc, ac), "referee": ref, "spread_home": sl, "total": tl,
            "items": items, "sig": sig}


def side_signals(info, market, outcome, home_name):
    """Checklist signals for a picked side: rate minus break-even for that side, n >= 8 only."""
    out = {"coach_ats": None, "role_ats": None, "h2h_ats": None, "spot_ats": None, "ref_over": None}
    if not info or not info.get("ok"):
        return out
    if market == "totals":
        ro = info["sig"].get("ref_over")
        if ro is not None:
            out["ref_over"] = ro if outcome == "Over" else -ro
        return out
    team = info["home"] if outcome == home_name else info["away"]
    for it in info["items"]:
        if it.get("n", 0) >= 8 and it["label"].startswith("#5 ") and "H2H" not in it["label"] and it.get("rate") is not None:
            mine = it["label"].find(info["coaches"][0] if team == info["home"] else info["coaches"][1] or "~") >= 0
            if mine:
                out["coach_ats"] = round(it["rate"] - BREAKEVEN, 3)
    for key, name in (("role", "role_ats"), ("spot", "spot_ats")):
        vals = [((rt - BREAKEVEN) if t == team else -(rt - BREAKEVEN)) for t, rt, n in info["sig"].get(key, []) if n >= 8]
        if vals:
            out[name] = round(sum(vals), 3)
    h = info["sig"].get("h2h")
    if h and h[2] >= 6:
        v = h[1] - 0.5
        out["h2h_ats"] = round(v if team == h[0] else -v, 3)
    return out


def feed_block(con, now=None, limit=16):
    now = now or datetime.now(UTC)
    L = ["", "", f"GAME CHECKLIST ({VERSION}: the owner's 15-point analysis items with data behind them; trends shown as "
         f"hits-losses, rate, n, against the 52.4% break-even; every trend is weight 0 until the learning layer proves it):"]
    try:
        rows = games()
    except Exception as e:                                     # noqa: BLE001
        return "\n".join(L + [f"  games file unavailable: {str(e)[:100]}"]) + "\n"
    evs = [dict(r) for r in con.execute("select * from events where sport='NFL' and commence>? and commence<? order by commence",
                                        (now.isoformat(timespec="seconds"), (now + timedelta(hours=40)).isoformat(timespec="seconds")))]
    for ev in evs[:limit]:
        try:
            info = nfl_game(ev["home"], ev["away"], ev["commence"], rows)
        except Exception as e:                                 # noqa: BLE001
            L.append(f"NFL {ev['away']} @ {ev['home']}: checklist error {str(e)[:80]}")
            continue
        if not info.get("ok"):
            continue
        L.append(f"NFL {ev['commence'][:16]}Z {ev['away']} @ {ev['home']} | coaches {info['coaches'][1]} @ {info['coaches'][0]} | "
                 f"referee {info['referee'] or 'not published'} | nflverse line home {info['spread_home']}, total {info['total']}")
        for it in info["items"]:
            L.append("   " + it["text"])
    if not evs:
        L.append("  no NFL games in the next 40 hours")
    L.append("  NBA / NHL / soccer: no free closing-line history for these trend items; game analyses cover them from sources at analysis time")
    return "\n".join(L) + "\n"


def install(js):
    """Add the five checklist signals to capture (NFL game lines only)."""
    if js is None or getattr(js, "_checklist_installed", False):
        return False
    for k in ("coach_ats", "role_ats", "spot_ats", "h2h_ats", "ref_over"):
        if k not in js.SIGNALS:
            js.SIGNALS.append(k)
    _cap = js.capture

    def capture(con, ev, market, outcome, player, line, price, fair, extra=None):
        s = _cap(con, ev, market, outcome, player, line, price, fair, extra)
        try:
            if ev.get("sport") == "NFL" and not player and market in ("h2h", "spreads", "totals"):
                ck = (ev["event_id"], int(time.time() // 3600))
                info = _INFO.get(ck)
                if info is None:
                    info = nfl_game(ev["home"], ev["away"], ev["commence"])
                    if len(_INFO) > 400:
                        _INFO.clear()
                    _INFO[ck] = info
                s.update(side_signals(info, market, outcome, ev["home"]))
        except Exception:                                      # noqa: BLE001
            pass
        return s

    js.capture = capture
    js._checklist_installed = True
    return True
'''

_EDGE_SRC = r'''"""
kronos_edge — where a Connecticut bettor's edge actually is (edge-v1, 2026-11-01).

1. BET tier (rule in one place, used by the ledger, alt lines and the early scan):
   a pick is a BET only when the price is at DraftKings / FanDuel / Fanatics and either
     * the price beats Pinnacle's de-vigged fair by >= +1.5%  (a pure price edge), or
     * the model's probability gives >= +2% EV at that price (props/alt lines >= +4%) and the price
       is no worse than -1.5% against Pinnacle's fair (the model may not overrule the market by more),
   and the picked side is not the public side and the model gap is under 8%. Grades are now set on EV
   at the bettable price, not on the model's edge against fair.
2. News trigger: ESPN injury lists for NFL / NBA / NHL every 10 minutes for teams playing in the next
   4 hours. A player newly listed Out / Doubtful re-pulls that game's lines and props through the desk's
   own pull code (credits accounted the normal way) and alerts any CT price left stale.
3. Boost checker: send the Telegram bot "boost <bet> <odds>" (legs joined with +) and it replies with
   Pinnacle's fair odds and the boost's EV. "bets" lists today's BET picks. "help" lists commands.
4. Alternate lines (NFL, NBA): CT books' alternate spreads and totals priced off Pinnacle's main line
   with a normal margin/total model; edges >= +4% are logged as paper picks and alerted.
5. Early-week NFL scan: next week's games once lines are posted, logged as 'early' paper picks so their
   closing line value shows whether early numbers are softer.
6. Preflight: on boot, every external call and database write is tested once and reported.
"""
import json, math, os, re, time
from datetime import datetime, timezone, timedelta

UTC = timezone.utc
VERSION = "edge-v1-2026-11-01"
CT = ("draftkings", "fanduel", "fanatics")
SHARP = ("pinnacle", "lowvig", "betonlineag")
BOOKN = {"draftkings": "DraftKings", "fanduel": "FanDuel", "fanatics": "Fanatics", "pinnacle": "Pinnacle"}
PRICE_EDGE = float(os.environ.get("BET_PRICE_EDGE", "0.015"))
MODEL_EV_MAIN = float(os.environ.get("BET_MODEL_EV", "0.02"))
MODEL_EV_PROP = float(os.environ.get("BET_MODEL_EV_PROP", "0.04"))
MKT_FLOOR = float(os.environ.get("BET_MKT_FLOOR", "-0.015"))
BIG_GAP = 0.08
SD = {("NFL", "spreads"): 12.7, ("NFL", "totals"): 13.2, ("NBA", "spreads"): 12.0, ("NBA", "totals"): 17.5}   # NFL from nflverse 2016+ residuals; fallback only
ALT_MAX_DIST = {"NFL": 7.0, "NBA": 10.0}   # far-off alt lines are where the normal model is least reliable
ALT_MIN_EV = float(os.environ.get("ALT_MIN_EV", "0.04"))
ALT_MIN_EV_NFL = float(os.environ.get("ALT_MIN_EV_NFL", "0.06"))   # NFL key numbers (3, 7) make the normal model rougher
ALT_MAX_CALLS_DAY = int(os.environ.get("ALT_MAX_CALLS_DAY", "60"))
NEWS_MAX_PULLS_DAY = int(os.environ.get("NEWS_MAX_PULLS_DAY", "30"))
ESPN = {"NFL": "football/nfl", "NBA": "basketball/nba", "NHL": "hockey/nhl"}
OUT_WORDS = ("out", "doubtful", "injured reserve", "suspension", "suspended")


def _iso(t):
    return t.isoformat(timespec="seconds")


def _ts(s):
    t = datetime.fromisoformat(str(s).replace("Z", "+00:00"))
    return t if t.tzinfo else t.replace(tzinfo=UTC)


def _meta(con, k, v=None):
    if v is None:
        r = con.execute("select v from meta where k=?", (k,)).fetchone()
        return r[0] if r else None
    con.execute("insert or replace into meta(k,v) values(?,?)", (k, v))


def _match(a, b):
    try:
        import kronos_ledger as kl
        return kl._match(a, b)
    except Exception:                                          # noqa: BLE001
        return 1.0 if str(a).lower() == str(b).lower() else 0.0


def ensure(con):
    con.executescript("""
    create table if not exists news_snap(sport text, team text, player text, status text, ts text,
        primary key(sport, team, player));
    create table if not exists edge_log(ts text, kind text, sport text, event_id text, text text);
    create index if not exists edge_log_ts on edge_log(ts);
    """)


def log(con, kind, sport, eid, text):
    con.execute("insert into edge_log values(?,?,?,?,?)", (_iso(datetime.now(UTC)), kind, sport, eid, str(text)[:600]))


# --------------------------------------------------------------------------- the BET rule
def bet_check(price, from_ct, fair_p, model_p=None, prop=False, flag_label="", gap=None):
    """Returns (is_bet, reason, ev_model, ev_market)."""
    ev_mkt = fair_p * price - 1 if fair_p else None
    ev_mod = (model_p * price - 1) if model_p is not None else ev_mkt
    if not from_ct:
        return False, "no CT price", ev_mod, ev_mkt
    if "PUBLIC" in str(flag_label).upper():
        return False, "public side", ev_mod, ev_mkt
    if gap is not None and gap > BIG_GAP:
        return False, "model gap over 8%: check news", ev_mod, ev_mkt
    if ev_mkt is not None and ev_mkt >= PRICE_EDGE:
        return True, f"price beats Pinnacle fair by {ev_mkt:+.1%}", ev_mod, ev_mkt
    need = MODEL_EV_PROP if prop else MODEL_EV_MAIN
    if model_p is not None and ev_mod >= need and (ev_mkt is None or ev_mkt >= MKT_FLOOR):
        return True, f"model EV {ev_mod:+.1%} at this price, market {ev_mkt:+.1%}", ev_mod, ev_mkt
    return False, "no edge at a CT price", ev_mod, ev_mkt


# --------------------------------------------------------------------------- desk handle (reuse the desk's own pull code)
def desk():
    import sys
    d = getattr(sys.modules.get("__main__"), "DESK", None)
    if d is not None and hasattr(d, "pull_props"):
        return d
    import gc
    for o in gc.get_objects():
        try:
            if type(o).__name__ == "Desk" and hasattr(o, "pull_props"):
                return o
        except Exception:                                      # noqa: BLE001
            continue
    return None


def _sport_key(sport):
    import sys
    m = sys.modules.get("__main__")
    try:
        return m.SPORTS[sport]["key"]
    except Exception:                                          # noqa: BLE001
        return {"NFL": "americanfootball_nfl", "NBA": "basketball_nba", "NHL": "icehockey_nhl",
                "EPL": "soccer_epl", "UCL": "soccer_uefa_champs_league", "UFC": "mma_mixed_martial_arts"}[sport]


def pull_event(con, sport, eid, markets, books=None, label="news", now=None):
    """One event-odds request through the desk (credit accounting, storage, tape) — same pattern as pull_props."""
    d = desk()
    if d is None:
        raise RuntimeError("desk not found")
    import sys
    m = sys.modules.get("__main__")
    now = now or datetime.now(UTC)
    nbooks = len((books or getattr(m, "BOOKS", "")).split(",")) or 20
    cost = len(markets.split(",")) * max(1, -(-nbooks // 10))
    if not d.can_spend(con, cost, now, floor=0.0, priority="tape"):
        raise RuntimeError(f"credits: can't spend {cost} now")
    params = {"bookmakers": books or getattr(m, "BOOKS"), "markets": markets, "oddsFormat": "decimal"}
    if not d.lock.acquire(timeout=90):
        raise RuntimeError("desk busy")
    try:
        data, hdr = d.get(f"/sports/{_sport_key(sport)}/events/{eid}/odds", params)
        d._record(con, sport, label, hdr, now)
        rows = []
        for b in data.get("bookmakers", []):
            for mk in b.get("markets", []):
                for o in mk.get("outcomes", []):
                    rows.append((data, b["key"], mk["key"], o["name"], o.get("description", ""), o.get("point"), o["price"]))
        if label != "alt":
            d.store(con, sport, rows, now, False)
        con.commit()
        return data, rows
    finally:
        d.lock.release()


# --------------------------------------------------------------------------- news trigger
def _espn_injuries(sport):
    import requests
    r = requests.get(f"https://site.api.espn.com/apis/site/v2/sports/{ESPN[sport]}/injuries", timeout=20,
                     headers={"User-Agent": "Mozilla/5.0 (KRONOS desk)"})
    r.raise_for_status()
    out = []
    for team in r.json().get("injuries", []) or []:
        tname = (team.get("team") or {}).get("displayName") or team.get("displayName", "")
        for inj in team.get("injuries", []) or []:
            ath = inj.get("athlete") or {}
            name = ath.get("displayName") or ath.get("fullName") or ""
            st = str(inj.get("status") or "").strip()
            if name and st:
                out.append((tname, name, st))
    return out


def stale_sides(con, eid, min_ev=0.02):
    """Sides where a CT book now beats the fresh Pinnacle fair price."""
    import kronos_ledger as kl
    out = []
    for mk in ("h2h", "spreads", "totals"):
        sides = kl.sides(con, eid, mk)
        if len(sides) < 2:
            continue
        fair = kl._devig([s[2] for s in sides])
        for (o, ln, pr, bk), f in zip(sides, fair):
            q = kl.best_ct(con, eid, mk, o, ln)
            if q and q["price"] * f - 1 >= min_ev:
                out.append((mk, o, ln, q["book"], q["price"], q["price"] * f - 1, f))
    return out


def news_scan(con, tg=None, now=None):
    ensure(con)
    now = now or datetime.now(UTC)
    hi = _iso(now + timedelta(hours=4))
    report = {}
    for sp in ESPN:
        evs = [dict(r) for r in con.execute("select * from events where sport=? and commence>? and commence<?",
                                            (sp, _iso(now), hi))]
        if not evs:
            continue
        try:
            rows = _espn_injuries(sp)
        except Exception as e:                                 # noqa: BLE001
            report[sp] = f"error {str(e)[:60]}"
            continue
        first = not con.execute("select 1 from news_snap where sport=? limit 1", (sp,)).fetchone()
        prev = {(r[0], r[1]): r[2] for r in con.execute("select team, player, status from news_snap where sport=?", (sp,))}
        changed = []
        for team, player, st in rows:
            was = prev.get((team, player))
            is_out = any(w in st.lower() for w in OUT_WORDS)
            was_out = was is not None and any(w in was.lower() for w in OUT_WORDS)
            if is_out and not was_out and not first:
                changed.append((team, player, st))
        con.execute("delete from news_snap where sport=?", (sp,))
        con.executemany("insert or replace into news_snap values(?,?,?,?,?)", [(sp, t, p, s, _iso(now)) for t, p, s in rows])
        con.commit()
        report[sp] = {"listed": len(rows), "new_outs": len(changed)}
        for team, player, st in changed:
            _nick = lambda s: (re.sub(r"[^a-z ]", "", str(s).lower()).split() or [""])[-1]
            ev = next((e for e in evs if _nick(team) in (_nick(e["home"]), _nick(e["away"]))), None)
            if not ev:
                continue
            day = now.strftime("%Y%m%d")
            used = int(_meta(con, f"news_pulls:{day}") or 0)
            k = f"news:{ev['event_id']}:{player}"
            if _meta(con, k):
                continue
            _meta(con, k, _iso(now))
            msg = [f"KRONOS NEWS: {player} ({team}) now listed {st}", f"{ev['away']} @ {ev['home']}, {_et(ev['commence'])}"]
            if used < NEWS_MAX_PULLS_DAY:
                try:
                    import sys
                    m = sys.modules.get("__main__")
                    pull_event(con, sp, ev["event_id"], "h2h,spreads,totals", label="news", now=now)
                    props = ",".join(m.SPORTS[sp].get("props", [])) if getattr(m, "SPORTS", None) else ""
                    if props:
                        pull_event(con, sp, ev["event_id"], props, label="news-props", now=now)
                    _meta(con, f"news_pulls:{day}", str(used + 1))
                    st_sides = stale_sides(con, ev["event_id"])
                    if st_sides:
                        msg.append("Stale CT prices after the re-pull:")
                        for mk, o, ln, bk, pr, ev_, f in st_sides[:5]:
                            lns = "" if ln is None else (f" {ln:+g}" if mk == "spreads" else f" {ln:g}")
                            msg.append(f"• {o}{lns} ({mk}) {BOOKN.get(bk, bk)} {pr:.2f}, fair {1 / f:.2f}, EV {ev_:+.1%}")
                    else:
                        msg.append("Prices re-pulled: no CT book is stale on game lines right now.")
                except Exception as e:                         # noqa: BLE001
                    msg.append(f"Couldn't re-pull prices: {str(e)[:80]}")
            else:
                msg.append(f"Daily re-pull limit ({NEWS_MAX_PULLS_DAY}) reached; check prices by hand.")
            try:
                import sys as _sys
                _hk = getattr(_sys.modules.get("kronos_learn2"), "news_hook", None)
                if _hk:
                    msg += _hk(con, sp, ev, team, player, st, now) or []
            except Exception as e:                             # noqa: BLE001
                msg.append(f"(teammate check failed: {str(e)[:60]})")
            log(con, "news", sp, ev["event_id"], " | ".join(msg))
            con.commit()
            if tg:
                tg("\n".join(msg))
    _meta(con, "news_status", json.dumps({"ts": _iso(now), **report})[:500])
    con.commit()
    return report


def _et(c):
    try:
        t = _ts(c).astimezone(timezone(timedelta(hours=-5)))
        return t.strftime("%a %-I:%M %p ET")
    except Exception:                                          # noqa: BLE001
        return str(c)


# --------------------------------------------------------------------------- alternate lines
def _phi(x):
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


def _phinv(p):
    # Acklam-free: bisection is plenty here
    lo, hi = -8.0, 8.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if _phi(mid) < p:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def alt_prob(sport, market, main_line, main_fair, alt_line, side_is_main_side=True):
    """P(win) at alt_line given the main line and its fair probability (same side), normal model."""
    sd = SD[(sport, market)]
    if market == "spreads":
        # side covers if margin_side + line > 0; P = Phi((mu + line)/sd) where mu = side's expected margin
        mu = sd * _phinv(main_fair) - main_line
        return _phi((mu + alt_line) / sd)
    # totals, Over side: P(T > L) = 1 - Phi((L - mu)/sd)
    mu = main_line + sd * _phinv(main_fair)
    return 1 - _phi((alt_line - mu) / sd)


_RESID = {}


def _residuals(sport, market):
    """NFL: empirical errors of the closing line (result - spread, total - total line) from nflverse, 2016+.
    These carry the key numbers (3, 7, 10) that a normal model misses (2026-11-01: the normal model with
    sd 10 on NFL totals flagged whole alt ladders as false edges)."""
    k = (sport, market)
    if k in _RESID:
        return _RESID[k]
    out = None
    if sport == "NFL":
        try:
            import kronos_checklist as kc
            rows = kc.games()
            vals = []
            for r in rows:
                try:
                    if int(r["season"]) < 2016 or not r.get("result"):
                        continue
                    if market == "spreads" and r.get("spread_line"):
                        v = float(r["result"]) - float(r["spread_line"])
                        vals += [v, -v]                       # symmetric for home and away sides
                    elif market == "totals" and r.get("total_line") and r.get("total"):
                        vals.append(float(r["total"]) - float(r["total_line"]))
                except (TypeError, ValueError):
                    continue
            if len(vals) > 1000:
                out = sorted(vals)
        except Exception:                                      # noqa: BLE001
            out = None
    _RESID[k] = out
    return out


def _p_above(vals, x):
    """P(v > x) / (P(v > x) + P(v < x)): pushes excluded."""
    import bisect
    lo = bisect.bisect_left(vals, x - 1e-9); hi = bisect.bisect_right(vals, x + 1e-9)
    above, below = len(vals) - hi, lo
    return above / (above + below) if above + below else 0.5


def alt_prob_emp(sport, market, main_line, main_fair, alt_line, over=True):
    """Empirical version of alt_prob. Spreads: side lines (e.g. -10.5). Totals: Over at main_line."""
    vals = _residuals(sport, market)
    if not vals:
        return None
    if market == "spreads":
        gap = float(main_line) - float(alt_line)         # extra points the alt line needs vs the main
    else:
        gap = float(alt_line) - float(main_line)
    best, bd = 0.0, 9
    for i in range(-800, 801):                           # shift so the main line matches its fair price
        d = i / 100
        p = _p_above(vals, -d)
        if abs(p - main_fair) < bd:
            bd, best = abs(p - main_fair), d
    p_over = _p_above(vals, gap - best)
    return p_over


def alt_scan(con, tg=None, now=None):
    """NFL + NBA games starting within 6h: CT alternate lines vs Pinnacle's main line, once per game per 2h."""
    import kronos_ledger as kl
    now = now or datetime.now(UTC)
    day = now.strftime("%Y%m%d")
    used = int(_meta(con, f"alt_calls:{day}") or 0)
    found = 0
    for sp in ("NFL", "NBA"):
        evs = [dict(r) for r in con.execute("select * from events where sport=? and commence>? and commence<?",
                                            (sp, _iso(now + timedelta(minutes=20)), _iso(now + timedelta(hours=6))))]
        for ev in evs:
            if used >= ALT_MAX_CALLS_DAY:
                break
            k = f"alt_pull:{ev['event_id']}"
            last = _meta(con, k)
            if last and _ts(last) > now - timedelta(hours=2):
                continue
            try:
                _d, rows = pull_event(con, sp, ev["event_id"], "alternate_spreads,alternate_totals",
                                      books=",".join(CT), label="alt", now=now)
            except Exception as e:                             # noqa: BLE001
                log(con, "alt_error", sp, ev["event_id"], str(e)[:120]); con.commit()
                continue
            used += 1
            _meta(con, f"alt_calls:{day}", str(used)); _meta(con, k, _iso(now)); con.commit()
            best_alt = {}
            for mk_main, mk_alt in (("spreads", "alternate_spreads"), ("totals", "alternate_totals")):
                main = kl.sides(con, ev["event_id"], mk_main)
                if len(main) != 2 or not str(main[0][3]) in SHARP:
                    continue
                fair = kl._devig([s[2] for s in main])
                ref = {s[0]: (s[1], f) for s, f in zip(main, fair)}
                for _g, bk, mk, oc, _pl, ln, pr in rows:
                    if mk != mk_alt or ln is None or oc not in ref:
                        continue
                    mline, mfair = ref[oc]
                    if mk_main == "totals":
                        over_line, over_fair = ref["Over"] if "Over" in ref else (None, None)
                        if over_line is None:
                            continue
                        p_over = alt_prob_emp(sp, "totals", float(over_line), over_fair, float(ln))
                        if p_over is None:
                            p_over = alt_prob(sp, "totals", float(over_line), over_fair, float(ln))
                        p = p_over if oc == "Over" else 1 - p_over
                        dist = abs(float(ln) - float(over_line))
                    else:
                        p = alt_prob_emp(sp, "spreads", float(mline), mfair, float(ln))
                        if p is None:
                            p = alt_prob(sp, "spreads", float(mline), mfair, float(ln))
                        dist = abs(float(ln) - float(mline))
                    if dist < 0.5 or dist > ALT_MAX_DIST[sp]:
                        continue
                    evv = p * float(pr) - 1
                    if evv < (ALT_MIN_EV_NFL if sp == "NFL" else ALT_MIN_EV):
                        continue
                    cand = best_alt.get((mk_main, oc))
                    if cand is None or evv > cand[0]:
                        best_alt[(mk_main, oc)] = (evv, bk, ln, pr, p, mline, mfair, mk_alt)
            for (mk_main, oc), (evv, bk, ln, pr, p, mline, mfair, mk_alt) in best_alt.items():
                    # one alt pick per game, market and side: the best rung of the ladder only (no duplicates)
                    if con.execute("""select 1 from bets where evidence_kind='alt' and event_id=? and market=? and selection=?""",
                                   (ev["event_id"], mk_main, oc)).fetchone():
                        continue
                    model_txt = ("empirical NFL closing-line errors since 2016 (key numbers included)" if _residuals(sp, mk_main)
                                 else f"normal model (sd {SD[(sp, mk_main)]})")
                    note = (f"KRONOS alt line | {BOOKN.get(bk, bk)} {mk_alt} {oc} {ln:+g} at {pr:.2f} | fair {p:.1%} from Pinnacle's "
                            f"main {mline:+g} ({mfair:.1%}) using {model_txt} | EV {evv:+.1%} | best rung of the ladder; "
                            "check the price before betting")
                    con.execute("""insert into bets(placed_ts, sport, event_id, game, commence, market, selection, player, line, price,
                                   book, stake, model_prob, note, paper, model_version, edge, fair_prob, evidence_kind, logged_call, card_tags)
                                   values(?,?,?,?,?,?,?,'',?,?,?,?,?,?,2,?,?,?,'alt',?,?)""",
                                (_iso(now), sp, ev["event_id"], f"{ev['away']} @ {ev['home']}", ev["commence"], mk_main, oc,
                                 float(ln), float(pr), bk, 0.25, round(p, 4), note, VERSION, round(evv, 4), round(p, 4),
                                 "ALT EDGE", json.dumps({"grade": "C", "kind": "alt", "bet": True})))
                    log(con, "alt", sp, ev["event_id"], note)
                    con.commit()
                    found += 1
                    if tg:
                        lns = f"{ln:+g}" if mk_main == "spreads" else f"{ln:g}"
                        tg(f"KRONOS ALT LINE: {ev['away']} @ {ev['home']} ({_et(ev['commence'])})\n{oc} {lns} at "
                           f"{BOOKN.get(bk, bk)} {pr:.2f}\nFair {1 / p:.2f} (from Pinnacle's main line), EV {evv:+.1%}\n"
                           "Rough model: check the number before betting.")
    return {"alt_calls_today": used, "edges": found}


# --------------------------------------------------------------------------- early-week NFL scan
def early_scan(con, L=None, jr=None, js=None, tg=None, now=None):
    import kronos_ledger as kl
    now = now or datetime.now(UTC)
    evs = [dict(r) for r in con.execute("select * from events where sport='NFL' and commence>? and commence<?",
                                        (_iso(now + timedelta(hours=30)), _iso(now + timedelta(days=8))))]
    n = bets = 0
    for ev in evs:
        for mk in ("h2h", "spreads", "totals"):
            if con.execute("select 1 from bets where evidence_kind='early' and event_id=? and market=?",
                           (ev["event_id"], mk)).fetchone():
                continue
            outs = kl.sides(con, ev["event_id"], mk)
            if len(outs) < 2:
                continue
            fair = kl._devig([o[2] for o in outs]); fp = {o[0]: f for o, f in zip(outs, fair)}
            mp = kl.model_probs_for(con, ev["event_id"], mk, outs)
            best = None
            for o in outs:
                q = kl.best_ct(con, ev["event_id"], mk, o[0], o[1])
                if not q:
                    continue
                ok, why, evm, evk = bet_check(q["price"], True, fp[o[0]], mp.get(o[0]))
                score = evm if evm is not None else -9
                if best is None or score > best[0]:
                    best = (score, o, q, ok, why, evk)
            if not best:
                continue
            score, o, q, ok, why, evk = best
            note = (f"KRONOS early | {why} | model EV {score:+.1%}, market EV {evk:+.1%} | logged {(_ts(ev['commence']) - now).days}d out "
                    "to measure whether early numbers beat the close")
            con.execute("""insert into bets(placed_ts, sport, event_id, game, commence, market, selection, player, line, price,
                           book, stake, model_prob, note, paper, model_version, edge, fair_prob, evidence_kind, logged_call, card_tags)
                           values(?,?,?,?,?,?,?,'',?,?,?,?,?,?,2,?,?,?,'early',?,?)""",
                        (_iso(now), "NFL", ev["event_id"], f"{ev['away']} @ {ev['home']}", ev["commence"], mk, o[0], o[1],
                         q["price"], q["book"], (0.5 if (ok and score >= 0.03) else 0.25) if ok else 0.0, round(mp.get(o[0], fp[o[0]]), 4), note[:600], VERSION,
                         round(score, 4), round(fp[o[0]], 4), "BET" if ok else "LEAN 0u",
                         json.dumps({"kind": "early", "bet": ok})))
            n += 1
            if ok:
                bets += 1
                if tg:
                    ln = "" if o[1] is None else (f" {o[1]:+g}" if mk == "spreads" else f" {o[1]:g}")
                    tg(f"KRONOS EARLY BET: {ev['away']} @ {ev['home']} ({_et(ev['commence'])})\n{mk}: {o[0]}{ln} at "
                       f"{BOOKN.get(q['book'], q['book'])} {q['price']:.2f}\n{why}")
    con.commit()
    return {"logged": n, "bets": bets}


# --------------------------------------------------------------------------- boost checker (Telegram)
MK_WORDS = [
    (r"pass(ing)? ?(yds|yards)", "player_pass_yds"), (r"pass(ing)? ?(td|tds|touchdowns)", "player_pass_tds"),
    (r"rush(ing)? ?(yds|yards)?", "player_rush_yds"), (r"rec(eiving)? ?(yds|yards)", "player_reception_yds"),
    (r"receptions|catches", "player_receptions"), (r"anytime|td scorer|to score a td|touchdown", "player_anytime_td"),
    (r"\bpoints\b|\bpts\b", "player_points"), (r"rebounds|\breb\b", "player_rebounds"), (r"assists|\bast\b", "player_assists"),
    (r"blocks|\bblk\b", "player_blocks"), (r"shots on goal|\bsog\b", "player_shots_on_goal"),
    (r"to score|goal ?scorer|anytime goal", "player_goal_scorer_anytime"),
]


def _parse_odds(tok):
    tok = tok.strip()
    if re.fullmatch(r"[+-]\d{3,4}", tok):
        a = int(tok)
        return 1 + (a / 100 if a > 0 else 100 / -a)
    try:
        v = float(tok)
        return v if v > 1.0 else None
    except ValueError:
        return None


def _devig_pair(a, b):
    ia, ib = 1 / a, 1 / b
    return ia / (ia + ib)


def price_leg(con, text, now=None):
    """Find the bet described in `text` on the board and return its fair probability."""
    now = now or datetime.now(UTC)
    t = text.lower().strip()
    lo, hi = _iso(now - timedelta(hours=4)), _iso(now + timedelta(hours=72))
    evs = [dict(r) for r in con.execute("select * from events where commence>? and commence<?", (lo, hi))]
    num = re.findall(r"[+-]?\d+(?:\.\d+)?", t)
    line = float(num[-1]) if num else None
    side_ou = "Over" if re.search(r"\bover\b|\bo\d|\+$", t) else "Under" if re.search(r"\bunder\b|\bu\d", t) else None
    market = next((m for pat, m in MK_WORDS if re.search(pat, t)), None)
    stop = {"ml", "moneyline", "to", "win", "wins", "over", "under", "o", "u", "pass", "passing", "rush", "rushing", "rec",
            "receiving", "yds", "yards", "yard", "receptions", "catches", "anytime", "td", "tds", "touchdown", "touchdowns",
            "scorer", "score", "a", "points", "pts", "rebounds", "reb", "assists", "ast", "blocks", "blk", "shots", "on", "goal",
            "sog", "goals", "spread", "total", "alt", "the", "and", "plus", "+"}
    words = " ".join(w for w in re.sub(r"[^a-z' .-]", " ", t).split() if w not in stop and not re.fullmatch(r"[\d.]+", w))

    def score(name):
        q = set(words.split()); c = set(re.sub(r"[^a-z' .-]", " ", str(name).lower()).split())
        if not q or not c:
            return 0.0
        return len(q & c) / len(q) + 0.01 * len(q & c) / len(q | c)
    # player props
    if market:
        best = None
        for ev in evs:
            for r in con.execute("""select distinct player from last_quote where event_id=? and market=? and player<>''""",
                                 (ev["event_id"], market)):
                s_ = score(r[0])
                if best is None or s_ > best[0]:
                    best = (s_, ev, r[0])
        if not best or best[0] < 0.5:
            return {"ok": False, "why": "couldn't find that player prop on the board"}
        _s, ev, player = best
        q = {}
        for r in con.execute("""select book, outcome, line, price from last_quote where event_id=? and market=? and player=?""",
                             (ev["event_id"], market, player)):
            q.setdefault(r[0], []).append((r[1], r[2], r[3]))
        want = "Yes" if (market.endswith("anytime_td") or market.endswith("scorer_anytime")) else (side_ou or "Over")
        for bk in SHARP:
            rows = q.get(bk, [])
            mine = [r for r in rows if r[0] == want and (line is None or want == "Yes" or r[1] is None or abs(float(r[1]) - line) < 1e-9)]
            other = [r for r in rows if r[0] != want and (mine and r[1] == mine[0][1])]
            if mine and other:
                f = _devig_pair(mine[0][2], other[0][2])
                return {"ok": True, "desc": f"{player} {want} {'' if mine[0][1] is None else mine[0][1]} {market.replace('player_', '').replace('_', ' ')}",
                        "fair": f, "src": BOOKN.get(bk, bk), "event": ev}
        # one-sided (anytime TD etc.): average implied across books, minus a typical 6% prop margin
        imps = [1 / r[2] for rows in q.values() for r in rows if r[0] == want and
                (line is None or want == "Yes" or r[1] is None or abs(float(r[1]) - line) < 1e-9)]
        if imps:
            f = sum(imps) / len(imps) / 1.06
            return {"ok": True, "desc": f"{player} {want} {market.replace('player_', '').replace('_', ' ')}", "fair": f,
                    "src": f"{len(imps)}-book average, margin removed (approximate)", "event": ev}
        return {"ok": False, "why": f"found {player} but no price at that line"}
    # game lines: team ML / spread / total
    best = None
    for ev in evs:
        for team in (ev["home"], ev["away"]):
            s_ = score(team)
            if best is None or s_ > best[0]:
                best = (s_, ev, team)
    if not best or best[0] < 0.5:
        return {"ok": False, "why": "couldn't find that game on the board"}
    _s, ev, team = best
    import kronos_ledger as kl
    if side_ou:
        sides = kl.sides(con, ev["event_id"], "totals")
        if len(sides) == 2:
            fair = kl._devig([s[2] for s in sides]); d = {s[0]: (s[1], f) for s, f in zip(sides, fair)}
            ml, f = d[side_ou]
            if line is not None and ml is not None and abs(line - float(ml)) > 1e-9 and (ev["sport"], "totals") in SD:
                fo = d["Over"][1]
                p_over = alt_prob(ev["sport"], "totals", float(d["Over"][0]), fo, line)
                f = p_over if side_ou == "Over" else 1 - p_over
                return {"ok": True, "desc": f"{ev['away']} @ {ev['home']} {side_ou} {line:g}", "fair": f,
                        "src": f"Pinnacle total {ml:g}, converted to {line:g} (approximate)", "event": ev}
            return {"ok": True, "desc": f"{ev['away']} @ {ev['home']} {side_ou} {ml:g}", "fair": f, "src": "Pinnacle", "event": ev}
    if line is not None and re.search(r"[+-]\d", t) and not re.search(r"\bml\b|moneyline|to win", t):
        sides = kl.sides(con, ev["event_id"], "spreads")
        if len(sides) != 2:
            return {"ok": False, "why": "no spread on the board for that game yet"}
        if len(sides) == 2:
            fair = kl._devig([s[2] for s in sides]); d = {s[0]: (s[1], f) for s, f in zip(sides, fair)}
            if team in d:
                ml, f = d[team]
                if abs(line - float(ml)) > 1e-9 and (ev["sport"], "spreads") in SD:
                    f = alt_prob(ev["sport"], "spreads", float(ml), f, line)
                    return {"ok": True, "desc": f"{team} {line:+g}", "fair": f,
                            "src": f"Pinnacle spread {ml:+g}, converted (approximate)", "event": ev}
                return {"ok": True, "desc": f"{team} {ml:+g}", "fair": f, "src": "Pinnacle", "event": ev}
    sides = kl.sides(con, ev["event_id"], "h2h")
    if sides:
        fair = kl._devig([s[2] for s in sides]); d = {s[0]: f for s, f in zip(sides, fair)}
        if team in d:
            return {"ok": True, "desc": f"{team} to win", "fair": d[team], "src": "Pinnacle", "event": ev}
    return {"ok": False, "why": "found the game but not that market"}


def boost_reply(con, text, now=None):
    body = re.sub(r"^/?boost\s*", "", text.strip(), flags=re.I)
    toks = body.split()
    if not toks:
        return "Send: boost <bet> <odds>. Example: boost Patriots ML + Bills ML 3.5"
    odds = _parse_odds(toks[-1])
    if odds is None:
        return "I need the boosted odds at the end, e.g. 'boost Josh Allen over 249.5 pass yds 2.10'."
    legs = [l.strip() for l in re.split(r"\s\+\s|\s&\s|\n", " ".join(toks[:-1])) if l.strip()]
    priced, p = [], 1.0
    for l in legs:
        r = price_leg(con, l, now)
        if not r["ok"]:
            return f"Leg '{l}': {r['why']}. Try the player or team name as it appears on the books."
        priced.append(r); p *= r["fair"]
    evv = p * odds - 1
    lines = ["KRONOS BOOST CHECK"]
    for r in priced:
        lines.append(f"• {r['desc']}: fair {r['fair']:.1%} ({1 / r['fair']:.2f}) from {r['src']}")
    if len(priced) > 1:
        lines.append(f"Combined fair {p:.1%} ({1 / p:.2f}), treating legs as independent: same-game legs that move together make this optimistic or pessimistic.")
    verdict = "TAKE IT" if evv >= 0.05 else "small edge" if evv > 0 else "PASS"
    lines.append(f"Boost {odds:.2f} vs fair {1 / p:.2f}: EV {evv:+.1%}. {verdict}.")
    log(con, "boost", priced[0]["event"]["sport"], priced[0]["event"]["event_id"], " | ".join(lines)); con.commit()
    return "\n".join(lines)


def bets_reply(con, now=None):
    now = now or datetime.now(UTC)
    rows = con.execute("""select sport, game, market, selection, line, price, book, stake, logged_call, commence, note from bets
                          where paper=2 and commence>? and commence<? and (logged_call like 'BET%' or logged_call='ALT EDGE')
                          and coalesce(result, 'pending') <> 'V'
                          order by commence""", (_iso(now - timedelta(hours=3)), _iso(now + timedelta(hours=30)))).fetchall()
    if not rows:
        return "No BET picks right now. Everything on today's board is priced at or below fair at your books."
    out = ["KRONOS BETS"]
    for r in rows[:15]:
        ln = "" if r["line"] is None else (f" {r['line']:+g}" if r["market"] == "spreads" else f" {r['line']:g}")
        out.append(f"• {_et(r['commence'])} {r['game']}: {r['selection']}{ln} at {BOOKN.get(r['book'], r['book'])} {r['price']:.2f} "
                   f"({r['logged_call']}, {r['stake']:g}u)")
    if len(rows) > 15:
        out.append(f"… and {len(rows) - 15} more")
    return "\n".join(out)


HELP = ("KRONOS commands:\n• boost <bet> <odds> — prices a boost, e.g. 'boost Patriots ML + Bills ML 3.5' or "
        "'boost Josh Allen over 249.5 pass yds 2.10'\n• bets — today's BET picks\n• card — today's play/sit card\n• help — this list")


def telegram_poll(get_con, tg_send):
    """Long-poll the bot for commands from your own chat only."""
    import requests
    tok, chat = os.environ.get("TELEGRAM_BOT_TOKEN"), os.environ.get("TELEGRAM_CHAT_ID")
    if not tok or not chat:
        return
    c = get_con()
    try:
        off = int(_meta(c, "tg_offset") or 0)
    finally:
        c.close()
    while True:
        try:
            r = requests.get(f"https://api.telegram.org/bot{tok}/getUpdates", params={"timeout": 25, "offset": off + 1}, timeout=35)
            for u in r.json().get("result", []):
                off = max(off, u["update_id"])
                m = u.get("message") or {}
                if str((m.get("chat") or {}).get("id")) != str(chat):
                    continue
                txt = str(m.get("text") or "").strip()
                low = txt.lower()
                c = get_con()
                try:
                    if low.startswith(("boost", "/boost")):
                        reply = boost_reply(c, txt)
                    elif low in ("bets", "/bets"):
                        reply = bets_reply(c)
                    elif low in ("card", "/card"):
                        reply = "GAME CARD (play/sit)\n" + "\n".join(card(c) or ["No games locked yet today."])
                    elif low in ("help", "/help", "/start"):
                        reply = HELP
                    else:
                        reply = None
                    _meta(c, "tg_offset", str(off)); c.commit()
                finally:
                    c.close()
                if reply:
                    tg_send(reply)
        except Exception as e:                                 # noqa: BLE001
            print(f"[telegram poll] {e}", flush=True)
            time.sleep(15)


# --------------------------------------------------------------------------- preflight
def preflight(con):
    import requests
    checks = []
    def chk(name, fn):
        try:
            fn(); checks.append((name, True, ""))
        except Exception as e:                                 # noqa: BLE001
            checks.append((name, False, str(e)[:120]))
    chk("database write/read", lambda: (con.execute("create table if not exists preflight_t(x int)"),
                                         con.execute("insert into preflight_t values(1)"),
                                         con.execute("select count(*) from preflight_t").fetchone(),
                                         con.execute("drop table preflight_t"), con.commit()))
    chk("ESPN injuries (NFL)", lambda: _espn_injuries("NFL"))
    chk("ESPN scoreboard (NHL)", lambda: requests.get("https://site.api.espn.com/apis/site/v2/sports/hockey/nhl/scoreboard",
                                                      timeout=20).raise_for_status())
    chk("nflverse games file", lambda: __import__("kronos_checklist").games())
    chk("football-data.co.uk", lambda: requests.get("https://www.football-data.co.uk/mmz4281/2627/E0.csv", timeout=30,
                                                    headers={"User-Agent": "Mozilla/5.0"}).raise_for_status())
    tok = os.environ.get("TELEGRAM_BOT_TOKEN")
    if tok:
        chk("Telegram bot", lambda: (lambda r: r.raise_for_status() or (r.json().get("ok") or (_ for _ in ()).throw(Exception(r.text[:80]))))(
            requests.get(f"https://api.telegram.org/bot{tok}/getMe", timeout=15)))
    def _desk():
        d = desk()
        if d is None:
            raise RuntimeError("desk object not found: news re-pulls and alt lines are off")
        if d.remaining is None:
            raise RuntimeError("desk has not read the credit balance yet")
    chk("desk handle + credits", _desk)
    ok = all(c[1] for c in checks)
    _meta(con, "preflight", json.dumps({"ts": _iso(datetime.now(UTC)), "ok": ok,
                                        "checks": [{"name": n, "ok": o, "error": e} for n, o, e in checks]}))
    con.commit()
    return ok, checks


def card(con, now=None):
    """#15: one screen, one line per game today: PLAY (a BET) or SIT (a LEAN), with confidence 1-10."""
    now = now or datetime.now(UTC)
    et = timezone(timedelta(hours=-5))
    d0 = datetime(now.astimezone(et).year, now.astimezone(et).month, now.astimezone(et).day, tzinfo=et)
    rows = [dict(r) for r in con.execute("""select * from bets where evidence_kind='ledger' and commence>=? and commence<?
                                            order by commence""", (_iso(d0.astimezone(UTC)), _iso((d0 + timedelta(days=1)).astimezone(UTC))))]
    games = {}
    for r in rows:
        try:
            t = json.loads(r.get("card_tags") or "{}")
        except Exception:                                      # noqa: BLE001
            t = {}
        evm = t.get("ev_model") if t.get("ev_model") is not None else t.get("ev_market")
        conf = 5.0
        if evm is not None:
            conf += max(-3.0, min(3.0, evm * 100 / 2))
        lab = str(r.get("sharp_flag") or "")
        conf += 1 if "SHARP" in lab and "AGAINST" not in lab else 0
        conf -= 1 if "PUBLIC" in lab and "FADE" not in lab else 0
        note = str(r.get("note") or "")
        conf += 1 if "(agrees)" in note else -1 if "(disagrees)" in note else 0
        r["_bet"] = bool(t.get("bet"))
        if not r["_bet"]:
            conf = min(conf, 5.0)            # a SIT is never shown as a confident pick
        if any("big gap" in str(x) for x in (t.get("tags") or [])):
            conf = min(conf, 4.0)            # big model-vs-market gaps are usually missing news
        r["_conf"] = int(round(max(1, min(10, conf))))
        g = games.setdefault(r["event_id"], [])
        g.append(r)
    out = []
    for eid, rs in games.items():
        best = max(rs, key=lambda r: (r["_bet"], r["_conf"]))
        ln = "" if best["line"] is None else (f" {best['line']:+g}" if best["market"] == "spreads" else f" {best['line']:g}")
        act = f"PLAY {best['stake']:g}u" if best["_bet"] else "SIT"
        out.append(f"{_et(best['commence'])} {best['game']}: {act} · {best['selection']}{ln} ({best['market']}) "
                   f"{best['price']:.2f} {BOOKN.get(best['book'], best['book'])} · confidence {best['_conf']}/10")
    return out


# --------------------------------------------------------------------------- feed
def feed_block(con, now=None):
    now = now or datetime.now(UTC)
    L = ["", "", f"KRONOS EDGE ({VERSION}: BET tier on EV at CT prices, news re-pulls, boost checker, alternate lines, early NFL scan):"]
    try:
        pf = _meta(con, "preflight")
        if pf:
            p = json.loads(pf)
            bad = [c for c in p["checks"] if not c["ok"]]
            L.append(f"  preflight {p['ts']}: " + ("all checks passed" if not bad else "FAILED: " + "; ".join(f"{c['name']}: {c['error']}" for c in bad)))
        c = card(con, now)
        L.append("  GAME CARD (checklist #15: play/sit/confidence, one line per game today; game lines only, logged 90 min before start; the prop shadow card is separate):")
        L.extend("   " + x for x in (c or ["no games locked yet today"]))
        L.append("  " + bets_reply(con, now).replace("\n", "\n  "))
        ns = _meta(con, "news_status")
        if ns:
            L.append(f"  news scan: {ns}")
        for r in con.execute("select ts, kind, sport, text from edge_log order by ts desc limit 12"):
            L.append(f"  {r[0]} {r[1]} {r[2]}: {r[3][:300]}")
        g = con.execute("""select evidence_kind, count(*) n, sum(result='W') w, sum(result='L') l,
                                  round(sum(case when result in ('W','L','P') then pnl else 0 end),2) u, round(avg(clv_pp),2) clv
                           from bets where evidence_kind in ('alt','early') group by evidence_kind""").fetchall()
        for r in g:
            L.append(f"  {r[0]}: {r[1]} picks, {r[2] or 0}-{r[3] or 0}, {r[4] or 0:+.2f}u, CLV {r[5]}")
    except Exception as e:                                     # noqa: BLE001
        L.append(f"  edge report unavailable ({str(e)[:100]})")
    return "\n".join(L) + "\n"
'''

_MASTER_SRC = r'''"""
kronos_master — the shared KRONOS engine, batch 1 (master-v1, 2026-11-01).

One rulebook and one learning loop for every sport. This batch adds:
  * Roster layer: ESPN injury reports for NFL, NBA, NHL (MLB when tracked), refreshed hourly, matched to
    each event. Signals out_diff (opponent outs minus our outs), out_total. Names go into the pick note.
  * Schedule layer: each team's recent games from ESPN scoreboards -> rest days, back-to-backs.
    Signals rest_diff, rest_min, b2b_flag.
  * Learning upgrades: autopsy covers the ledger (paper=2) and is split by sport; a decay check demotes a
    graduated signal whose last-60-day effect has faded; a layer scorecard shows, for every signal, the
    win rate and CLV when it is high vs low; a mistake memory turns repeating losing patterns
    (sport x market x flag, n>=20, ROI < -10%, CLV < -1pp) into candidate rules on probation, never
    applied automatically.
  * Backtest harness (soccer first): football-data.co.uk seasons with Pinnacle closing odds, walk-forward
    weekly refits, model vs market log loss and CLV of model picks. Runs nightly; /api/backtest?sport=EPL.
  * Rulebook: the universal decision rules, printed in the feed so every report quotes the same ones.
The matchup layer (player vs defender / scheme) is batch 2 and is NOT in this file.
"""
import csv, io, json, math, os, re
from datetime import datetime, timezone, timedelta, date

UTC = timezone.utc
VERSION = "master-v1-2026-11-01"
ESPN = {"NFL": "football/nfl", "NBA": "basketball/nba", "NHL": "hockey/nhl", "MLB": "baseball/mlb"}
NEW_SIGNALS = ["out_diff", "out_total", "rest_diff", "rest_min", "b2b_flag"]
OUT_STATUSES = ("out", "doubtful", "injured reserve", "ir", "suspension", "suspended")
RULEBOOK = [
    "R1 Market first: Pinnacle's de-vigged price is the baseline; the model moves off it only where the ledger shows it has earned to.",
    "R2 Every tracked match gets a pick in every game-line market, logged 90 min before start. Never 'no bet': a game with no edge is a LEAN at 0u; no line = a pick marked 'no posted line'.",
    "R3 Two tiers: BET = +EV at DraftKings/FanDuel/Fanatics (price beats Pinnacle fair by 1.5%+, or model EV +2% / props and alt lines +4% with the price no worse than -1.5% vs fair), staked 0.25u (+1.5-3%), 0.5u (+3-5%), 1u (+5%, price edges or validated models only). Everything else is LEAN 0u.",
    "R4 No BET with a model gap over 8% (check team news) and no BET when KRONOS's projected score disagrees with the side.",
    "R5 Every signal starts at weight 0 and graduates only on graded results against the market baseline; graduated signals are demoted when their last 60 days fade. One signal per idea: no duplicates.",
    "R6 Closing line value judges a pick before the result does; a model earns weight after 150 graded picks that beat the close.",
    "R7 Price moves are labels, not rules: sharp-led vs retail-only vs priced in. A stale CT price is just a price edge under R3.",
    "R8 Game analysis = the 15-point checklist: line tape, splits (RLM and steam separate), injuries + EPA/ranking mismatches, weather, coaching H2H and ATS as fav/dog, officials, bounce-back/let-down, role stats, series H2H, date rhyme (weight 0), handicapper board, historical rates as hits-n against the break-even, weighted model whose projected score matches the side, props from positional matchup (posted numbers only), and a one-screen play/sit/confidence card.",
    "R9 Trends (coaching, officials, spots, roles, series) are shown with hits-losses, rate and n, flagged under 20 games, and carry weight 0 until proven. The date rhyme never moves a pick.",
    "R10 Repeating losing patterns become candidate rules on probation (mistake memory); nothing is applied until it is proven.",
    "R11 Soccer reports use Sports Mole previews; soccer 1X2 settles on 90 minutes; props need confirmed lineups first.",
]


def _iso(t):
    return t.isoformat(timespec="seconds")


def _get(url, timeout=20):
    import requests
    r = requests.get(url, timeout=timeout, headers={"User-Agent": "Mozilla/5.0 (KRONOS desk)"})
    r.raise_for_status()
    return r.json()


def _match(a, b):
    try:
        import kronos_ledger as kl
        return kl._match(a, b)
    except Exception:                                          # noqa: BLE001
        return 1.0 if str(a).lower() == str(b).lower() else 0.0


def ensure(con):
    # injuries uses the desk's existing table (jerry_feeds already fills NBA + NHL hourly); this module
    # only adds NFL (and MLB when tracked) in the same shape. Fixed 2026-11-01 after a schema clash.
    con.executescript("""
    create table if not exists injuries(sport text, player_norm text, player text, team text,
        status text, detail text, ts text, primary key(sport, player_norm));
    create table if not exists team_games(sport text, team text, game_date text, opponent text, home int,
        primary key(sport, team, game_date));
    create table if not exists master_fetch(k text primary key, ts text);
    """)


# --------------------------------------------------------------------------- roster layer
OWN_INJURY_SPORTS = ("NFL", "MLB")     # NBA + NHL injuries are already ingested by jerry_feeds


def _pnorm(s):
    import unicodedata
    s = unicodedata.normalize("NFKD", str(s or "")).encode("ascii", "ignore").decode().lower()
    return re.sub(r"[^a-z]", "", s)


def pull_injuries(con, sport, get=_get):
    if sport not in OWN_INJURY_SPORTS:
        r = con.execute("select count(*) from injuries where sport=?", (sport,)).fetchone()
        return r[0] if r else 0
    js = get(f"https://site.api.espn.com/apis/site/v2/sports/{ESPN[sport]}/injuries")
    rows = []
    for team in js.get("injuries", []) or js.get("teams", []) or []:
        tname = (team.get("team") or {}).get("displayName") or team.get("displayName", "")
        for inj in team.get("injuries", []) or []:
            ath = inj.get("athlete") or {}
            name = ath.get("displayName") or ath.get("fullName") or ""
            status = str(inj.get("status") or (inj.get("type") or {}).get("description") or "").strip()
            if not name or not status:
                continue
            det = inj.get("details") or {}
            rows.append((sport, _pnorm(name), name, tname, status,
                         str(det.get("type") or inj.get("shortComment") or "")[:160]))
    now = _iso(datetime.now(UTC))
    con.execute("delete from injuries where sport=?", (sport,))
    con.executemany("insert or replace into injuries values(?,?,?,?,?,?,?)", [r + (now,) for r in rows])
    con.execute("insert or replace into master_fetch values(?,?)", (f"inj:{sport}", now))
    con.commit()
    return len(rows)


def team_outs(con, sport, team_name):
    """Players listed Out / Doubtful / IR for the team that best matches this name."""
    teams = [r[0] for r in con.execute("select distinct team from injuries where sport=?", (sport,))]
    if not teams:
        return None
    best, sc = None, 0.0
    for t in teams:
        s = _match(team_name, t)
        if s > sc:
            best, sc = t, s
    if sc < 0.5:
        return None
    outs, q = [], []
    for r in con.execute("select player, status, detail from injuries where sport=? and team=?", (sport, best)):
        st = str(r[1]).lower()
        if any(k in st for k in OUT_STATUSES):
            outs.append(r[0])
        elif "quest" in st or "day" in st or "gtd" in st:
            q.append(r[0])
    return {"team": best, "out": outs, "questionable": q}


# --------------------------------------------------------------------------- schedule layer
def pull_schedule(con, sport, days_back=10, get=_get):
    """Recent completed games per team (for rest days / back-to-backs), one ESPN call per day."""
    now = datetime.now(UTC)
    last = con.execute("select ts from master_fetch where k=?", (f"sched:{sport}",)).fetchone()
    start = (now - timedelta(days=days_back)).date()
    if last:
        start = max(start, (datetime.fromisoformat(last[0]) - timedelta(days=2)).date())
    d, calls = start, 0
    while d <= now.date():
        try:
            js = get(f"https://site.api.espn.com/apis/site/v2/sports/{ESPN[sport]}/scoreboard?dates={d.strftime('%Y%m%d')}")
            calls += 1
            for ev in js.get("events", []):
                comp = (ev.get("competitions") or [{}])[0]
                st = (comp.get("status") or {}).get("type", {})
                if not st.get("completed"):
                    continue
                t = {c.get("homeAway"): (c.get("team") or {}).get("displayName", "") for c in comp.get("competitors", [])}
                gd = str(ev.get("date", ""))[:10]
                if "home" in t and "away" in t:
                    con.execute("insert or replace into team_games values(?,?,?,?,?)", (sport, t["home"], gd, t["away"], 1))
                    con.execute("insert or replace into team_games values(?,?,?,?,?)", (sport, t["away"], gd, t["home"], 0))
            con.commit()
        except Exception:                                      # noqa: BLE001
            pass
        d += timedelta(days=1)
    con.execute("insert or replace into master_fetch values(?,?)", (f"sched:{sport}", _iso(now)))
    con.commit()
    return calls


def rest_days(con, sport, team_name, commence):
    teams = [r[0] for r in con.execute("select distinct team from team_games where sport=?", (sport,))]
    best, sc = None, 0.0
    for t in teams:
        s = _match(team_name, t)
        if s > sc:
            best, sc = t, s
    if sc < 0.5:
        return None
    try:
        day = datetime.fromisoformat(str(commence).replace("Z", "+00:00")).astimezone(timezone(timedelta(hours=-5))).date()
    except Exception:                                          # noqa: BLE001
        return None
    r = con.execute("select max(game_date) from team_games where sport=? and team=? and game_date<?",
                    (sport, best, day.isoformat())).fetchone()
    if not r or not r[0]:
        return None
    return (day - date.fromisoformat(r[0])).days


def event_context(con, ev):
    """Roster + schedule read for an event: {'text':..., 'home':{...}, 'away':{...}}."""
    sp = ev["sport"]
    out = {"home": {}, "away": {}, "text": ""}
    if sp not in ESPN:
        return out
    bits = []
    for side in ("home", "away"):
        o = team_outs(con, sp, ev[side])
        rd = rest_days(con, sp, ev[side], ev["commence"])
        out[side] = {"out": (o or {}).get("out", []), "q": (o or {}).get("questionable", []), "rest": rd}
        if o and (o["out"] or o["questionable"]):
            s = f"{ev[side]}: out {', '.join(o['out'][:4])}" if o["out"] else f"{ev[side]}:"
            if len(o["out"]) > 4:
                s += f" +{len(o['out']) - 4}"
            if o["questionable"]:
                s += f"; questionable {', '.join(o['questionable'][:3])}"
            bits.append(s)
        if rd is not None and rd <= 1:
            bits.append(f"{ev[side]} on a back-to-back" if rd == 1 else f"{ev[side]} played today")
    out["text"] = "; ".join(bits)
    return out


def side_signals(con, ev, market, outcome):
    """The five roster/schedule signals, relative to the picked side (totals: team-neutral versions)."""
    ctx = event_context(con, ev)
    h, a = ctx["home"], ctx["away"]
    oh, oa = len(h.get("out") or []), len(a.get("out") or [])
    rh, ra = h.get("rest"), a.get("rest")
    have_out = bool(h or a) and ev["sport"] in ESPN and con.execute("select 1 from injuries where sport=? limit 1", (ev["sport"],)).fetchone()
    sig = {"out_total": (oh + oa) if have_out else None,
           "rest_min": min(x for x in (rh, ra) if x is not None) if (rh is not None or ra is not None) else None,
           "out_diff": None, "rest_diff": None, "b2b_flag": None}
    if market in ("h2h", "spreads") and outcome in (ev["home"], ev["away"]):
        mine_h = outcome == ev["home"]
        if have_out:
            sig["out_diff"] = (oa - oh) if mine_h else (oh - oa)
        mine, theirs = (rh, ra) if mine_h else (ra, rh)
        if rh is not None and ra is not None:
            sig["rest_diff"] = mine - theirs
        if mine is not None and mine <= 1:
            sig["b2b_flag"] = 1
        elif theirs is not None and theirs <= 1:
            sig["b2b_flag"] = -1
        elif mine is not None and theirs is not None:
            sig["b2b_flag"] = 0
    return sig, ctx


def refresh(con, now=None, get=_get):
    """Hourly: injuries for every ESPN sport, recent schedules."""
    ensure(con)
    now = now or datetime.now(UTC)
    st = {}
    for sp in ESPN:
        if not con.execute("select 1 from events where sport=? and commence>? limit 1", (sp, _iso(now - timedelta(days=1)))).fetchone():
            continue
        con.commit()                                   # fix-v2.0.4: no write held open across an ESPN call
        try:
            st[sp] = {"injuries": pull_injuries(con, sp, get), "sched_calls": pull_schedule(con, sp, get=get)}
        except Exception as e:                                 # noqa: BLE001
            st[sp] = f"error: {str(e)[:80]}"
    con.execute("insert or replace into meta(k,v) values(?,?)", ("master_status", json.dumps({"ts": _iso(now), **st})[:1500]))
    con.commit()
    return st


# --------------------------------------------------------------------------- learning upgrades
def autopsy(con, days=14):
    """Every graded paper bet (model rows and ledger rows) sorted into a cause, overall and by sport."""
    since = _iso(datetime.now(UTC) - timedelta(days=days))
    causes, by_sport = {}, {}
    for b in con.execute("""select * from bets where paper in (1,2) and result in ('W','L') and graded_ts>?""", (since,)):
        try:
            sg = json.loads(b["signals"] or "{}")
        except Exception:                                      # noqa: BLE001
            sg = {}
        note = str(b["note"] or "")
        if b["result"] == "W":
            c = "win: value held" if (b["clv_pp"] or 0) >= 0 else "win: despite losing value"
        elif b["clv_pp"] is not None and b["clv_pp"] < -1.0:
            c = "loss: bad price (lost value to the close)"
        elif sg.get("role_change") == 1 or (sg.get("snap_pct") is not None and sg["snap_pct"] < 40):
            c = "loss: role / minutes"
        elif sg.get("b2b_flag") == 1:
            c = "loss: schedule spot (back-to-back)"
        elif (sg.get("out_diff") or 0) < 0:
            c = "loss: roster (more outs than the opponent)"
        elif "settled" in note and b["line"] is not None and re.search(r"settled ([\d.]+) vs", note):
            v = float(re.search(r"settled ([\d.]+) vs", note).group(1))
            c = "loss: narrow (variance)" if abs(v - float(b["line"])) <= max(1.0, 0.1 * abs(float(b["line"]))) else "loss: clear miss"
        else:
            c = "loss: other / game script"
        causes[c] = causes.get(c, 0) + 1
        d = by_sport.setdefault(b["sport"], {})
        d[c] = d.get(c, 0) + 1
    con.execute("insert or replace into meta(k,v) values(?,?)", ("autopsy_by_sport", json.dumps(by_sport)))
    con.commit()
    return causes


def layer_scorecard(con, js):
    """For each signal: picks, win rate and CLV when the signal is above its median vs below."""
    rows = js._graded_rows(con)
    out = {}
    for k in js.SIGNALS:
        vals = [(r[2].get(k), r[0], r[3]["clv_pp"]) for r in rows if r[2].get(k) is not None]
        if len(vals) < 10:
            out[k] = {"n": len(vals)}
            continue
        xs = sorted(v[0] for v in vals)
        med = xs[len(xs) // 2]
        hi = [v for v in vals if v[0] > med]; lo = [v for v in vals if v[0] <= med]
        if not hi or not lo:
            out[k] = {"n": len(vals), "note": "no spread"}
            continue
        def summ(g):
            clv = [v[2] for v in g if v[2] is not None]
            return {"n": len(g), "win": round(sum(v[1] for v in g) / len(g), 3),
                    "clv": round(sum(clv) / len(clv), 2) if clv else None}
        out[k] = {"n": len(vals), "median": round(med, 3) if isinstance(med, float) else med, "high": summ(hi), "low": summ(lo)}
    con.execute("insert or replace into meta(k,v) values(?,?)", ("layer_scorecard", json.dumps(out)))
    con.commit()
    return out


def decay_check(con, js, weights, days=60):
    """Demote a graduated signal whose effect over the last `days` has faded (|z| < 1)."""
    since = _iso(datetime.now(UTC) - timedelta(days=days))
    rows = [r for r in js._graded_rows(con) if (r[3]["graded_ts"] or "") > since] if js._graded_rows(con) else []
    status = weights.get("status", {})
    changed = []
    for k, st in list(status.items()):
        if st != "graduated":
            continue
        sub = [r for r in rows if r[2].get(k) is not None]
        if len(sub) < js.GRADUATE_N:
            continue
        try:
            w1, se1 = js._fit(sub, [k], weights["stats"], l2=1.0)
            z = w1[k] / se1[k] if se1[k] not in (0, float("inf")) else 0.0
        except Exception:                                      # noqa: BLE001
            continue
        if abs(z) < 1.0:
            status[k] = f"demoted: faded over last {days}d (z {z:+.1f})"
            weights["weights"][k] = 0.0
            changed.append(k)
    if changed:
        js._meta(con, "signal_weights", weights)
    return changed


def mistake_memory(con):
    """Repeating losing patterns -> candidate rules on probation (reported, never applied)."""
    pats = {}
    for b in con.execute("""select sport, market, result, price, clv_pp, signals, card_tags, logged_call from bets
                            where paper in (1,2) and result in ('W','L')"""):
        try:
            sg = json.loads(b["signals"] or "{}")
        except Exception:                                      # noqa: BLE001
            sg = {}
        flags = []
        if sg.get("is_fav") is not None:
            flags.append("favorite" if sg["is_fav"] else "underdog")
        if sg.get("is_home") is not None:
            flags.append("home" if sg["is_home"] else "away")
        if sg.get("b2b_flag") == 1:
            flags.append("on back-to-back")
        if (sg.get("hours") or 0) >= 6:
            flags.append("taken 6h+ early")
        if sg.get("pin_led") == -1:
            flags.append("retail-only drop")
        kind = "props" if str(b["market"]).startswith("player_") else b["market"]
        for f in flags:
            k = (b["sport"], kind, f)
            p = pats.setdefault(k, {"n": 0, "w": 0, "pnl": 0.0, "clv": [], "imp": []})
            p["n"] += 1; p["w"] += b["result"] == "W"
            p["pnl"] += (float(b["price"]) - 1) if b["result"] == "W" else -1.0
            if b["clv_pp"] is not None:
                p["clv"].append(b["clv_pp"])
            if b["price"]:
                p["imp"].append(1 / float(b["price"]))
    rules = []
    for (sp, mk, f), p in pats.items():
        if p["n"] < 20:
            continue
        roi = p["pnl"] / p["n"]
        clv = sum(p["clv"]) / len(p["clv"]) if p["clv"] else None
        if roi < -0.10 and (clv is None or clv < -1.0):
            rules.append({"rule": f"{sp} {mk} picks that are {f}", "n": p["n"], "record": f"{p['w']}-{p['n'] - p['w']}",
                          "roi": round(roi, 3), "clv": None if clv is None else round(clv, 2),
                          "status": "candidate: review before any action"})
    rules.sort(key=lambda r: r["roi"])
    con.execute("insert or replace into meta(k,v) values(?,?)", ("candidate_rules", json.dumps(rules[:12])))
    con.commit()
    return rules


DUPLICATE_SIGNALS = ("tape_cents", "dk_gap", "proj_p", "sim_p", "matchup", "precip_mm", "n_books",
                     "drop_6h", "out_total", "rest_min")


def finalize_signals(js):
    """One signal per idea (2026-11-01): drop the duplicates and the dead ones from what is fitted and reported.
    tape_cents = drop_pct in cents; dk_gap = the EV-at-price rule; proj_p/sim_p = the model (kept as 'edge');
    matchup = replaced by the matchup layer; precip_mm = weaker than wind; n_books = barely varies;
    drop_6h = between drop_pct and drop_1h; out_total / rest_min = covered by out_diff / rest_diff."""
    if js is None:
        return []
    removed = [k for k in DUPLICATE_SIGNALS if k in js.SIGNALS]
    for k in removed:
        js.SIGNALS.remove(k)
    return removed


def install(js):
    """Wrap jerry_signals: new signals in capture, ledger-aware autopsy, decay check after every weight fit."""
    if js is None or getattr(js, "_master_installed", False):
        return False
    for k in NEW_SIGNALS:
        if k not in js.SIGNALS:
            js.SIGNALS.append(k)
    _cap = js.capture

    def capture(con, ev, market, outcome, player, line, price, fair, extra=None):
        s = _cap(con, ev, market, outcome, player, line, price, fair, extra)
        try:
            if not player:
                sig, _ctx = side_signals(con, ev, market, outcome)
                s.update(sig)
        except Exception:                                      # noqa: BLE001
            pass
        return s

    js.capture = capture
    js.autopsy = autopsy
    _fit_w = js.fit_weights

    def fit_weights(con, now):
        out = _fit_w(con, now)
        try:
            ch = decay_check(con, js, out)
            if ch:
                out["demoted"] = ch
            layer_scorecard(con, js)
            mistake_memory(con)
        except Exception:                                      # noqa: BLE001
            pass
        return out

    js.fit_weights = fit_weights
    js._master_installed = True
    return True


# --------------------------------------------------------------------------- backtest harness (soccer)
FD = {"EPL": ("E0", "eng.1")}


def _fd_csv(season, code, get_text):
    return get_text(f"https://www.football-data.co.uk/mmz4281/{season}/{code}.csv")


def _get_text(url, timeout=30):
    import requests
    r = requests.get(url, timeout=timeout, headers={"User-Agent": "Mozilla/5.0 (KRONOS desk)"})
    r.raise_for_status()
    return r.text


def backtest_soccer(sport="EPL", seasons=("2425", "2526", "2627"), get_text=_get_text, model_weight=0.35):
    """Walk-forward: refit weekly on everything before the week, predict the week, score vs Pinnacle closing.
    Returns log loss (model, market, blend), model picks' CLV vs the close and flat-stake ROI at close."""
    import sqlite3
    import kronos_soccer as ks
    code, league = FD[sport]
    rows = []
    for s in seasons:
        try:
            txt = _fd_csv(s, code, get_text)
        except Exception:                                      # noqa: BLE001
            continue
        for r in csv.DictReader(io.StringIO(txt)):
            try:
                d = datetime.strptime(r["Date"], "%d/%m/%Y").date()
                rows.append(dict(date=d, home=r["HomeTeam"], away=r["AwayTeam"], hg=float(r["FTHG"]), ag=float(r["FTAG"]),
                                 hst=float(r["HST"]) if r.get("HST") else None, ast=float(r["AST"]) if r.get("AST") else None,
                                 hc=float(r["HC"]) if r.get("HC") else None, ac=float(r["AC"]) if r.get("AC") else None,
                                 oh=float(r["PSH"]), od=float(r["PSD"]), oa=float(r["PSA"]),
                                 ch=float(r["PSCH"]), cd=float(r["PSCD"]), ca=float(r["PSCA"])))
            except (KeyError, ValueError):
                continue
    rows.sort(key=lambda r: r["date"])
    if len(rows) < 300:
        return {"error": f"only {len(rows)} usable rows"}
    con = sqlite3.connect(":memory:"); con.row_factory = sqlite3.Row
    ks.ensure(con); con.execute("create table if not exists meta(k text primary key, v text)")
    def put(r, i):
        con.execute("insert or replace into soccer_matches values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    (f"bt{i}", league, r["date"].isoformat(), r["home"], r["away"], r["hg"], r["ag"], r["hst"], r["ast"],
                     None, None, r["hc"], r["ac"], 0, "FT", "bt"))
    n_pred = 0; ll_m = ll_k = ll_b = 0.0; picks = []
    i = 0
    weeks = sorted({r["date"] - timedelta(days=r["date"].weekday()) for r in rows})
    fed = 0
    for wk in weeks:
        # feed everything before this week
        while fed < len(rows) and rows[fed]["date"] < wk:
            put(rows[fed], fed); fed += 1
        con.commit()
        if fed < 200:
            continue
        model = ks.fit(con, datetime.combine(wk, datetime.min.time(), UTC))
        if not model:
            continue
        week_rows = [r for r in rows if wk <= r["date"] < wk + timedelta(days=7)]
        for r in week_rows:
            hk, ak = ks.norm(ks.canon(r["home"])), ks.norm(ks.canon(r["away"]))
            if hk not in model["att"] or ak not in model["att"]:
                continue
            lh, la, _n = ks.predict(model, hk, ak, r["date"].isoformat())
            ph, pd, pa = ks.p_1x2(ks.score_matrix(lh, la))
            fo = ks._devig([r["oh"], r["od"], r["oa"]]); fc = ks._devig([r["ch"], r["cd"], r["ca"]])
            res = 0 if r["hg"] > r["ag"] else 1 if r["hg"] == r["ag"] else 2
            pm = [ph, pd, pa]; pb = [model_weight * m + (1 - model_weight) * k for m, k in zip(pm, fc)]
            eps = 1e-6
            ll_m -= math.log(max(pm[res], eps)); ll_k -= math.log(max(fc[res], eps)); ll_b -= math.log(max(pb[res], eps))
            n_pred += 1
            # model pick vs the opening price: which side has edge >= 2% at open, measured against the close
            edges = [m - o for m, o in zip(pm, fo)]
            j = max(range(3), key=lambda x: edges[x])
            if edges[j] >= 0.02:
                open_price = [r["oh"], r["od"], r["oa"]][j]; close_fair = fc[j]
                clv = (close_fair - 1 / open_price) * 100
                pnl = (open_price - 1) if res == j else -1.0
                picks.append((clv, pnl))
    con.close()
    if not n_pred:
        return {"error": "nothing predicted"}
    out = {"sport": sport, "seasons": list(seasons), "matches": n_pred,
           "log_loss": {"model": round(ll_m / n_pred, 4), "market_close": round(ll_k / n_pred, 4), "blend": round(ll_b / n_pred, 4)},
           "picks_vs_open": {"n": len(picks), "clv_avg_pp": round(sum(p[0] for p in picks) / len(picks), 2) if picks else None,
                             "beat_close": round(sum(p[0] > 0 for p in picks) / len(picks), 3) if picks else None,
                             "roi_flat": round(sum(p[1] for p in picks) / len(picks), 3) if picks else None},
           "read": None, "ts": _iso(datetime.now(UTC))}
    m, k, b = out["log_loss"]["model"], out["log_loss"]["market_close"], out["log_loss"]["blend"]
    out["read"] = ("blend beats the closing market" if b < k else "market alone is still better than the blend") + \
                  f"; raw model {'worse' if m > k else 'better'} than market by {abs(m - k):.4f} log loss"
    return out


def run_backtests(con, now=None):
    now = now or datetime.now(UTC)
    res = {}
    for sp in FD:
        try:
            res[sp] = backtest_soccer(sp)
        except Exception as e:                                 # noqa: BLE001
            res[sp] = {"error": str(e)[:120]}
        con.execute("insert or replace into meta(k,v) values(?,?)", (f"backtest_{sp}", json.dumps(res[sp])))
        # Report metadata only: release its writer before the next download/fit.
        con.commit()
    con.commit()
    return res


# --------------------------------------------------------------------------- feed
def feed_block(con, js=None):
    L = ["", "", f"KRONOS MASTER ({VERSION}: shared rulebook, roster + schedule layers, learning upgrades, backtests):"]
    L.append("  rulebook: " + " | ".join(RULEBOOK))
    try:
        st = con.execute("select v from meta where k='master_status'").fetchone()
        L.append(f"  roster/schedule data: {st[0] if st else 'not pulled yet'}")
        n = con.execute("select sport, count(*) from injuries group by sport").fetchall()
        if n:
            L.append("  injury lists: " + ", ".join(f"{r[0]} {r[1]} players" for r in n))
        bs = con.execute("select v from meta where k='autopsy_by_sport'").fetchone()
        if bs:
            L.append(f"  autopsy by sport (14d): {bs[0][:600]}")
        cr = con.execute("select v from meta where k='candidate_rules'").fetchone()
        if cr:
            rules = json.loads(cr[0])
            L.append("  mistake memory: " + ("; ".join(f"{r['rule']} {r['record']} ROI {r['roi']:+.2f} CLV {r['clv']}" for r in rules[:6]) if rules else "no repeating losing pattern with n>=20 yet"))
        sc = con.execute("select v from meta where k='layer_scorecard'").fetchone()
        if sc:
            s = json.loads(sc[0])
            parts = []
            for k, v in s.items():
                if v.get("high") and v.get("low"):
                    parts.append(f"{k}: high {v['high']['win']:.0%}/{v['high']['clv']}pp vs low {v['low']['win']:.0%}/{v['low']['clv']}pp (n{v['n']})")
            L.append("  layer scorecard (win rate / CLV when signal high vs low): " + ("; ".join(parts) if parts else "needs 10+ graded picks per signal"))
        for sp in FD:
            bt = con.execute("select v from meta where k=?", (f"backtest_{sp}",)).fetchone()
            if bt:
                L.append(f"  backtest {sp}: {bt[0][:500]}")
    except Exception as e:                                     # noqa: BLE001
        L.append(f"  master report unavailable ({str(e)[:100]})")
    return "\n".join(L) + "\n"
'''

_DROPS_SRC = r'''"""
kronos_drops — dropping odds for KRONOS (2026-10-31).

KRONOS's own version of a dropping-odds board, built from the desk's 20-book tape (ticks table),
so no third-party site is scraped. For every tracked game-line side it measures:
  * odds drop % since open, and over the last 1h / 6h / 24h (decimal-odds change, (old-new)/old),
    for Pinnacle alone and averaged across all books at the same line
  * who led: SHARP-LED (Pinnacle/sharp book moved first), RETAIL-ONLY (retail moved, Pinnacle did not),
    MIXED, or NONE
  * line moves on spreads/totals (e.g. -1.0 -> -0.75)
  * whether the drop is already priced in at CT books (best CT price vs Pinnacle de-vigged fair)
  * STALE CT PRICE: Pinnacle dropped but a CT book still offers a +EV price -> Telegram alert

Reasoning rules (shown in the feed and applied to sharp_signal text/tags; they do NOT change verdicts
or stakes until the learning layer graduates the new signals):
  R1 A drop is sharp evidence only if it is SHARP-LED (Pinnacle/sharp book first or alone).
  R2 A RETAIL-ONLY drop (retail >=5%, Pinnacle <1%) is public money.
  R3 If the price is already below fair after the drop (best CT EV < 0), it is PRICED IN: do not chase.
  R4 The only actionable drop is a STALE CT PRICE: Pinnacle dropped >= DROP_ALERT_PCT in the last hour
     and a CT book still pays >= DROP_ALERT_EV over the new fair price.
  R5 A drop that follows confirmed team news is information, not an edge, unless a CT price is stale.
"""
import json, os
from datetime import datetime, timezone, timedelta

UTC = timezone.utc
SHARP = ("pinnacle", "lowvig", "betonlineag")
CT_BOOKS = ("draftkings", "fanduel", "fanatics")
GAME_MARKETS = ("h2h", "spreads", "totals")
WINDOWS_H = (1, 6, 24)
DROP_FLAG = float(os.environ.get("DROP_FLAG_PCT", "5"))        # "Dropping"
DROP_HEAVY = float(os.environ.get("DROP_HEAVY_PCT", "10"))     # "Heavy drop"
ALERT_PCT = float(os.environ.get("DROP_ALERT_PCT", "5"))       # Pinnacle drop in last 60 min
ALERT_EV = float(os.environ.get("DROP_ALERT_EV", "1"))         # CT EV % still left
HORIZON_H = float(os.environ.get("DROP_HORIZON_H", "48"))
BOOK_NAMES = {"draftkings": "DraftKings", "fanduel": "FanDuel", "fanatics": "Fanatics", "pinnacle": "Pinnacle"}


def _ts(s):
    try:
        t = datetime.fromisoformat(str(s).replace("Z", "+00:00"))
        return t if t.tzinfo else t.replace(tzinfo=UTC)
    except Exception:                                              # noqa: BLE001
        return None


def _same(a, b):
    if a is None and b is None:
        return True
    if a is None or b is None:
        return False
    return abs(float(a) - float(b)) < 1e-9


def _drop(old, new):
    """Decimal-odds drop in %, positive = price shortened (money came in). OddsPortal convention."""
    try:
        old, new = float(old), float(new)
        return (old - new) / old * 100 if old > 1 else None
    except Exception:                                              # noqa: BLE001
        return None


def _devig(prices):
    """Proportional de-vig, list of decimal prices -> list of fair probs."""
    inv = [1 / p for p in prices if p and p > 1]
    if len(inv) != len(prices):
        return None
    s = sum(inv)
    return [x / s for x in inv]


def _fair(con, event_id, market, outcome, line):
    """Pinnacle (or the first sharp book with a full market) de-vigged fair prob for this side at this line."""
    for bk in SHARP:
        rows = con.execute("""select outcome, line, price from last_quote where event_id=? and book=? and market=?
                              and coalesce(player,'')=''""", (event_id, bk, market)).fetchall()
        if not rows:
            continue
        if market == "h2h":
            side = [r for r in rows]
        elif market == "totals":
            side = [r for r in rows if _same(r[1], line)]
        else:   # spreads: this side at line, the other side at -line
            side = [r for r in rows if (r[0] == outcome and _same(r[1], line)) or
                    (r[0] != outcome and line is not None and r[1] is not None and _same(r[1], -float(line)))]
        names = [r[0] for r in side]
        if outcome not in names or len(side) < 2 or len(set(names)) != len(names):
            continue
        f = _devig([r[2] for r in side])
        if f:
            return f[names.index(outcome)], bk
    return None, None


def side_drops(con, event_id, market, outcome, player="", line=None, now=None):
    """Full dropping-odds read for one side. line = the side's current sharp line (None for h2h)."""
    now = now or datetime.now(UTC)
    player = player or ""
    ticks = con.execute("""select book, ts, line, price from ticks where event_id=? and market=? and outcome=?
                           and player=? order by ts""", (event_id, market, outcome, player)).fetchall()
    by_book = {}
    for bk, ts, ln, pr in ticks:
        t = _ts(ts)
        if t is None or pr is None:
            continue
        by_book.setdefault(bk, []).append((t, ln, float(pr)))
    out = {"event_id": event_id, "market": market, "outcome": outcome, "player": player, "line": line,
           "books": 0, "pin": {}, "avg": {}, "led": "NONE", "line_move": None, "fair": None,
           "best_ct": None, "best_ct_book": None, "ct_ev": None, "level": None, "tags": [], "stale_ct": False}
    if not by_book:
        return out
    win = {"open": None, **{f"{h}h": now - timedelta(hours=h) for h in WINDOWS_H}}
    per_book = {}
    first_move = {}
    for bk, seq in by_book.items():
        at_line = [x for x in seq if _same(x[1], line)] if market != "h2h" else seq
        if not at_line:
            continue
        cur = at_line[-1][2]
        d = {}
        for k, t0 in win.items():
            if t0 is None:
                ref = at_line[0][2]
            else:
                before = [x for x in at_line if x[0] <= t0]
                ref = before[-1][2] if before else at_line[0][2]
            d[k] = _drop(ref, cur)
        per_book[bk] = d
        # when did this book first shorten in the last 6h (for who-led)
        t6 = win["6h"]
        before = [x for x in at_line if x[0] <= t6]
        ref = before[-1][2] if before else at_line[0][2]
        mv = next((x[0] for x in at_line if x[0] > t6 and x[2] < ref - 1e-9), None)
        if mv:
            first_move[bk] = mv
    if not per_book:
        return out
    out["books"] = len(per_book)
    pin_bk = next((b for b in SHARP if b in per_book), None)
    if pin_bk:
        out["pin"] = {k: (round(v, 1) if v is not None else None) for k, v in per_book[pin_bk].items()}
        out["pin_book"] = pin_bk
    for k in win:
        vals = [d[k] for d in per_book.values() if d.get(k) is not None]
        out["avg"][k] = round(sum(vals) / len(vals), 1) if vals else None
    # line move (spreads/totals) from Pinnacle's opening line
    if market in ("spreads", "totals") and pin_bk:
        o = con.execute("""select line from opens where event_id=? and book=? and market=? and outcome=? and player=?""",
                        (event_id, pin_bk, market, outcome, player)).fetchone()
        if o and o[0] is not None and line is not None and not _same(o[0], line):
            lf, lt = float(o[0]), float(line)
            out["line_move"] = (lf, lt)
            if market == "totals":
                toward = (lt > lf) if outcome == "Over" else (lt < lf)
            else:
                toward = lt < lf          # spread: +0.5 -> +0.25 or -3 -> -3.5 = more support for this side
            out["line_toward"] = bool(toward)
    # who led
    pin6 = (out["pin"].get("6h") or 0) if pin_bk else 0
    retail = [d.get("6h") for b, d in per_book.items() if b not in SHARP and d.get("6h") is not None]
    ret6 = sum(retail) / len(retail) if retail else 0
    sharp_first = [first_move[b] for b in SHARP if b in first_move]
    retail_first = [first_move[b] for b in first_move if b not in SHARP]
    if pin6 >= 1.0 and (not retail_first or (sharp_first and min(sharp_first) <= min(retail_first))):
        out["led"] = "SHARP-LED"
    elif ret6 >= DROP_FLAG and pin6 < 1.0:
        out["led"] = "RETAIL-ONLY"
    elif pin6 >= 1.0 or ret6 >= 1.0:
        out["led"] = "MIXED"
    # level, from the bigger of Pinnacle's and the average move since open
    big = max([v for v in (out["pin"].get("open"), out["avg"].get("open")) if v is not None] or [0])
    out["level"] = "HEAVY DROP" if big >= DROP_HEAVY else "DROPPING" if big >= DROP_FLAG else None
    # priced in / stale CT price
    fair, _fb = _fair(con, event_id, market, outcome, line)
    out["fair"] = round(fair, 4) if fair else None
    cts = con.execute(f"""select book, line, price from last_quote where event_id=? and market=? and outcome=?
                          and player=? and book in ({','.join('?' * len(CT_BOOKS))})""",
                      (event_id, market, outcome, player, *CT_BOOKS)).fetchall()
    cts = [r for r in cts if market == "h2h" or _same(r[1], line)]
    if cts:
        best = max(cts, key=lambda r: r[2])
        out["best_ct"], out["best_ct_book"] = float(best[2]), best[0]
        if fair:
            out["ct_ev"] = round((float(best[2]) * fair - 1) * 100, 1)
    if out["level"] or (out["pin"].get("1h") or 0) >= ALERT_PCT:
        if out["ct_ev"] is not None and out["ct_ev"] < 0:
            out["tags"].append("PRICED IN")
        if (out["pin"].get("1h") or 0) >= ALERT_PCT and out["ct_ev"] is not None and out["ct_ev"] >= ALERT_EV:
            out["stale_ct"] = True
            out["tags"].append("STALE CT PRICE")
    if out.get("line_toward"):
        out["tags"].append("LINE MOVE")
    if out["level"]:
        out["tags"].insert(0, out["level"])
    if out["led"] in ("SHARP-LED", "RETAIL-ONLY") and (out["level"] or out["led"] == "RETAIL-ONLY"):
        out["tags"].insert(1 if out["level"] else 0, out["led"] + " DROP")
    return out


def _sides(con, now):
    lo, hi = now.isoformat(timespec="seconds"), (now + timedelta(hours=HORIZON_H)).isoformat(timespec="seconds")
    evs = [dict(r) for r in con.execute("select * from events where commence>? and commence<? order by commence",
                                        (lo, hi))]
    for ev in evs:
        for m in GAME_MARKETS:
            rows = None
            for bk in SHARP:
                rows = con.execute("""select outcome, line from last_quote where event_id=? and book=? and market=?
                                      and coalesce(player,'')=''""", (ev["event_id"], bk, m)).fetchall()
                if rows:
                    break
            if not rows:   # no sharp book: fall back to any book's lines
                rows = con.execute("""select outcome, line from last_quote where event_id=? and market=? and
                                      coalesce(player,'')='' group by outcome""", (ev["event_id"], m)).fetchall()
            for o, ln in rows:
                yield ev, m, o, (None if m == "h2h" else ln)


def board(con, now=None, min_pct=None, limit=60):
    """All dropping sides in the next HORIZON_H hours, ranked by the biggest drop."""
    now = now or datetime.now(UTC)
    min_pct = DROP_FLAG if min_pct is None else min_pct
    rows = []
    for ev, m, o, ln in _sides(con, now):
        try:
            d = side_drops(con, ev["event_id"], m, o, "", ln, now)
        except Exception as e:                                     # noqa: BLE001
            continue
        score = max([v for v in (d["pin"].get("open"), d["avg"].get("open")) if v is not None] or [0])
        hot1 = max([v for v in (d["pin"].get("1h"), d["avg"].get("1h")) if v is not None] or [0])
        if score >= min_pct or hot1 >= 3 or d["stale_ct"] or d["led"] == "RETAIL-ONLY" or d.get("line_toward"):
            d.update({"sport": ev["sport"], "home": ev["home"], "away": ev["away"], "commence": ev["commence"],
                      "score": round(score, 1)})
            rows.append(d)
    rows.sort(key=lambda r: (not r["stale_ct"], -r["score"]))
    return rows[:limit]


def _side_label(d):
    if d["market"] == "h2h":
        return f"{d['outcome']} to win" if d["outcome"] != "Draw" else "Draw"
    ln = d["line"]
    if d["market"] == "totals":
        return f"{d['outcome']} {ln:g}" if ln is not None else d["outcome"]
    return f"{d['outcome']} {ln:+g}" if ln is not None else d["outcome"]


def _pct(v):
    return "n/a" if v is None else f"{v:+.1f}%"


def _kick(commence):
    t = _ts(commence)
    if not t:
        return str(commence)
    try:
        from zoneinfo import ZoneInfo
        t = t.astimezone(ZoneInfo("America/New_York"))
        return t.strftime("%a %-I:%M%p ET")
    except Exception:                                              # noqa: BLE001
        return t.strftime("%a %H:%MZ")


def feed_block(con, now=None):
    now = now or datetime.now(UTC)
    rows = board(con, now)
    out = ["", "", f"DROPPING ODDS (KRONOS's own 20-book tape, next {HORIZON_H:g}h; odds drop % = (old-new)/old, "
           f"positive = shortened; flag >={DROP_FLAG:g}%, heavy >={DROP_HEAVY:g}%; computed {now.isoformat(timespec='seconds')}; "
           f"{len(rows)} sides):",
           "  rules: R1 only SHARP-LED drops count as sharp evidence; R2 RETAIL-ONLY drops are public money; "
           "R3 PRICED IN (best CT EV < 0) = do not chase; R4 act only on STALE CT PRICE (Pinnacle "
           f">={ALERT_PCT:g}% in 1h, CT EV >= +{ALERT_EV:g}%); R5 a drop on confirmed team news is information, not an edge"]
    if not rows:
        out.append("  no side has dropped past the flag yet")
    for d in rows:
        lm = f" | line {d['line_move'][0]:g}->{d['line_move'][1]:g}" if d.get("line_move") else ""
        ct = (f"best CT {BOOK_NAMES.get(d['best_ct_book'], d['best_ct_book'])} {d['best_ct']:.2f} EV {d['ct_ev']:+.1f}%"
              if d.get("best_ct") and d.get("ct_ev") is not None else "no CT price")
        out.append(f"{d['sport']} {_kick(d['commence'])} {d['away']} @ {d['home']} | {d['market']} {_side_label(d)} | "
                   f"Pinnacle open {_pct(d['pin'].get('open'))} 1h {_pct(d['pin'].get('1h'))} 6h {_pct(d['pin'].get('6h'))} "
                   f"24h {_pct(d['pin'].get('24h'))} | all books open {_pct(d['avg'].get('open'))} 1h {_pct(d['avg'].get('1h'))} "
                   f"({d['books']} book{'s' if d['books'] != 1 else ''}) | {d['led']}{lm} | {ct} | [{' · '.join(d['tags']) or 'WATCH'}]")
    try:
        st = con.execute("select v from meta where k='telegram_status'").fetchone()
        out.append(f"  telegram: {st[0] if st else 'no message sent yet'}")
    except Exception:                                              # noqa: BLE001
        pass
    return "\n".join(out) + "\n"


# --------------------------------------------------------------------------- Telegram
def tg_send(text, con=None):
    """Send to Telegram and record whether it worked (the old sender never checked the reply)."""
    import requests
    tok, chat = os.environ.get("TELEGRAM_BOT_TOKEN"), os.environ.get("TELEGRAM_CHAT_ID")
    if not tok or not chat:
        status = "not configured (set TELEGRAM_BOT_TOKEN and TELEGRAM_CHAT_ID)"
        ok = False
    else:
        try:
            r = requests.post(f"https://api.telegram.org/bot{tok}/sendMessage",
                              json={"chat_id": chat, "text": text[:3900], "disable_web_page_preview": True}, timeout=15)
            js = r.json() if r.headers.get("content-type", "").startswith("application/json") else {}
            ok = bool(js.get("ok"))
            status = "ok" if ok else f"error {r.status_code}: {js.get('description', r.text[:120])}"
        except Exception as e:                                     # noqa: BLE001
            ok, status = False, f"error: {str(e)[:120]}"
    if con is not None:
        try:
            con.execute("insert or replace into meta(k,v) values(?,?)",
                        ("telegram_status", f"{datetime.now(UTC).isoformat(timespec='seconds')} {status}"))
            con.commit()
        except Exception:                                          # noqa: BLE001
            pass
    print(f"[telegram] {status}", flush=True)
    return ok


def alert_text(d, base_url=""):
    pin_book = BOOK_NAMES.get(d.get("pin_book"), d.get("pin_book"))
    fair_price = (1 / d["fair"]) if d.get("fair") else None
    lines = [f"KRONOS DROPPING ODDS: {d['sport']} {d['away']} @ {d['home']} ({_kick(d['commence'])})",
             f"{d['market']}: {_side_label(d)}",
             f"{pin_book} dropped {d['pin'].get('1h'):.1f}% in the last hour ({d['pin'].get('open'):.1f}% since open), {d['led'].lower()}",
             f"{BOOK_NAMES.get(d['best_ct_book'], d['best_ct_book'])} still {d['best_ct']:.2f}"
             + (f" vs fair {fair_price:.2f}" if fair_price else "") + f", EV {d['ct_ev']:+.1f}%"]
    if d.get("line_move"):
        lines.append(f"line moved {d['line_move'][0]:g} -> {d['line_move'][1]:g}")
    lines.append("Stale CT price, R4. Check the lineup and team news before betting; the price can move any minute.")
    if base_url:
        lines.append(f"{base_url}/dropping")
    return "\n".join(lines)


def alert_scan(con, now=None, base_url=""):
    """Send one Telegram per side per 6h when a CT price is stale after a Pinnacle drop."""
    now = now or datetime.now(UTC)
    sent = 0
    for d in board(con, now, min_pct=0):
        if not d["stale_ct"]:
            continue
        k = f"dropalert:{d['event_id']}:{d['market']}:{d['outcome']}:{d['line']}:{now.strftime('%Y%m%d')}{now.hour // 6}"
        if con.execute("select 1 from meta where k=?", (k,)).fetchone():
            continue
        if tg_send(alert_text(d, base_url), con):
            con.execute("insert or replace into meta(k,v) values(?,?)", (k, now.isoformat(timespec="seconds")))
            con.commit()
            sent += 1
    return sent


# --------------------------------------------------------------------------- reasoning + learning hooks
def signal_values(con, event_id, market, outcome, player, line):
    """The three new learning-layer signals for one side."""
    try:
        d = side_drops(con, event_id, market, outcome, player or "", None if market == "h2h" else line)
    except Exception:                                              # noqa: BLE001
        return {"drop_1h": None, "drop_6h": None, "pin_led": None}
    p = d["pin"] or d["avg"]
    led = {"SHARP-LED": 1, "RETAIL-ONLY": -1, "MIXED": 0, "NONE": 0}.get(d["led"], 0)
    return {"drop_1h": None if p.get("1h") is None else round(p["1h"] / 100, 4),
            "drop_6h": None if p.get("6h") is None else round(p["6h"] / 100, 4),
            "pin_led": led if d["books"] else None}


def install(jr=None, js=None):
    """Wrap jerry_reason.sharp_signal / flag_label and jerry_signals.capture. Verdicts are untouched."""
    done = []
    if jr is not None and not getattr(jr, "_drops_installed", False):
        _orig_sig, _orig_flag = jr.sharp_signal, jr.flag_label

        def sharp_signal(con, event_id, market, outcome, player=""):
            out = _orig_sig(con, event_id, market, outcome, player)
            try:
                ln = None
                if market != "h2h":
                    r = con.execute("""select line from last_quote where event_id=? and market=? and outcome=? and player=?
                                       and book in ('pinnacle','lowvig','betonlineag') limit 1""",
                                    (event_id, market, outcome, player or "")).fetchone()
                    ln = r[0] if r else None
                d = side_drops(con, event_id, market, outcome, player or "", ln)
                out["drops"] = {k: d[k] for k in ("pin", "avg", "led", "level", "tags", "ct_ev", "best_ct",
                                                  "best_ct_book", "line_move", "stale_ct")}
                p = d["pin"] or d["avg"]
                if d["level"] or d["led"] == "RETAIL-ONLY" or (p.get("1h") or 0) >= 3:
                    bit = (f"odds dropping: Pinnacle {_pct(d['pin'].get('open'))} since open, "
                           f"{_pct(d['pin'].get('1h'))} in 1h, {d['led'].lower()}")
                    if "PRICED IN" in d["tags"]:
                        bit += "; already priced in at CT books, do not chase"
                    if d["stale_ct"]:
                        bit += f"; {BOOK_NAMES.get(d['best_ct_book'], d['best_ct_book'])} still stale at {d['best_ct']:.2f}"
                    if d["led"] == "RETAIL-ONLY":
                        bit += "; retail-only drop = public money"
                    t = out.get("text") or ""
                    out["text"] = (t + "; " + bit) if t and t != "no sharp or public signal yet" else bit
                out["label"] = flag_label(out)
            except Exception:                                      # noqa: BLE001 - never block a refresh
                pass
            return out

        def flag_label(sig):
            base = _orig_flag(sig)
            d = (sig or {}).get("drops") or {}
            extra = [t for t in (d.get("tags") or []) if t]
            if not extra:
                return base
            tags = ([] if base in ("NEUTRAL", "NO READ") else base.split(" · ")) + extra
            return " · ".join(dict.fromkeys(tags))

        jr.sharp_signal, jr.flag_label = sharp_signal, flag_label
        jr._drops_installed = True
        done.append("reasoning")
    if js is not None and not getattr(js, "_drops_installed", False):
        for k in ("drop_1h", "drop_6h", "pin_led"):
            if k not in js.SIGNALS:
                js.SIGNALS.append(k)
        _orig_cap = js.capture

        def capture(con, ev, market, outcome, player, line, price, fair, extra=None):
            s = _orig_cap(con, ev, market, outcome, player, line, price, fair, extra)
            try:
                s.update(signal_values(con, ev["event_id"], market, outcome, player, line))
            except Exception:                                      # noqa: BLE001
                pass
            return s

        js.capture = capture
        js._drops_installed = True
        done.append("signals")
    return done


# --------------------------------------------------------------------------- desk page
PAGE_CSS = """
:root{--bg:#F3F5F2;--card:#fff;--ink:#14213A;--muted:#5A6476;--line:#D9DED8;--up:#22714A;--warn:#B7791F;--bad:#B83A32;color-scheme:light}
@media (prefers-color-scheme:dark){:root{--bg:#0F1A16;--card:#16231E;--ink:#E7EDE9;--muted:#9AA8A1;--line:#2A3A33;--up:#5BC48A;--warn:#E5B05A;--bad:#EC7D74;color-scheme:dark}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.45 -apple-system,Segoe UI,Roboto,Arial,sans-serif;
padding:env(safe-area-inset-top,0) 0 env(safe-area-inset-bottom,0)}.wrap{max-width:1100px;margin:0 auto;padding:16px}
h1{font-size:26px;margin:0 0 4px}p.sub{color:var(--muted);margin:0 0 12px}.rules{background:var(--card);border:1px solid var(--line);
border-radius:10px;padding:10px 14px;margin-bottom:14px;font-size:14px}.rules li{margin:2px 0}
.tw{overflow-x:auto;background:var(--card);border:1px solid var(--line);border-radius:10px}table{border-collapse:collapse;width:100%;min-width:900px}
th,td{padding:8px 10px;border-bottom:1px solid var(--line);text-align:left;vertical-align:top}th{font-size:12px;color:var(--muted);font-weight:600}
td.n{text-align:right;font-variant-numeric:tabular-nums}.up{color:var(--up);font-weight:600}.tag{display:inline-block;border-radius:4px;padding:1px 6px;
margin:1px 2px 1px 0;font-size:12px;font-weight:600;background:var(--line)}.t-STALE{background:var(--up);color:#fff}.t-HEAVY{background:var(--bad);color:#fff}
.t-PRICED{background:var(--warn);color:#fff}tr.stale td{background:rgba(34,113,74,.08)}a{color:inherit}
"""


def page_html(con, now=None):
    import html as _h
    now = now or datetime.now(UTC)
    rows = board(con, now)
    trs = []
    for d in rows:
        tags = "".join(f'<span class="tag t-{_h.escape(t.split()[0])}">{_h.escape(t)}</span>' for t in d["tags"]) or '<span class="tag">WATCH</span>'
        lm = f"<br><small>line {d['line_move'][0]:g} → {d['line_move'][1]:g}</small>" if d.get("line_move") else ""
        ct = (f"{BOOK_NAMES.get(d['best_ct_book'], d['best_ct_book'])} {d['best_ct']:.2f}<br><small>EV {d['ct_ev']:+.1f}%</small>"
              if d.get("best_ct") and d.get("ct_ev") is not None else "—")
        trs.append(f"""<tr class="{'stale' if d['stale_ct'] else ''}"><td>{_h.escape(d['sport'])}<br><small>{_h.escape(_kick(d['commence']))}</small></td>
<td>{_h.escape(d['away'])} @ {_h.escape(d['home'])}</td><td>{_h.escape(d['market'])}<br><b>{_h.escape(_side_label(d))}</b>{lm}</td>
<td class="n up">{_pct(d['pin'].get('open'))}</td><td class="n">{_pct(d['pin'].get('1h'))}</td><td class="n">{_pct(d['pin'].get('6h'))}</td>
<td class="n">{_pct(d['avg'].get('open'))}<br><small>{d['books']} book{'s' if d['books'] != 1 else ''}</small></td><td>{_h.escape(d['led'])}</td><td class="n">{ct}</td><td>{tags}</td></tr>""")
    body = "".join(trs) or '<tr><td colspan="10">No side has dropped past the flag yet.</td></tr>'
    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta http-equiv="refresh" content="300"><title>KRONOS dropping odds</title><style>{PAGE_CSS}</style></head><body><div class="wrap">
<p><a href="/">← Desk</a></p><h1>Dropping odds</h1>
<p class="sub">Next {HORIZON_H:g} hours · decimal odds · odds drop % = (old − new) ÷ old · refreshes every 5 minutes · {now.strftime('%Y-%m-%d %H:%M')} UTC</p>
<ol class="rules"><li>Only a sharp-led drop (Pinnacle or another sharp book first) counts as sharp evidence.</li>
<li>A retail-only drop is public money.</li><li>Priced in (best CT price below fair) means don’t chase it.</li>
<li>Act only on a stale CT price: Pinnacle down {ALERT_PCT:g}%+ in the last hour and a CT book still +{ALERT_EV:g}% EV. These go to Telegram.</li>
<li>A drop on confirmed team news is information, not an edge.</li></ol>
<div class="tw"><table><thead><tr><th>Sport</th><th>Game</th><th>Side</th><th class="n">Pinnacle since open</th><th class="n">1h</th><th class="n">6h</th>
<th class="n">All books since open</th><th>Who led</th><th class="n">Best CT</th><th>Tags</th></tr></thead><tbody>{body}</tbody></table></div>
</div></body></html>"""
'''

_FIX_SRC = r'''"""
kronos_fix — the audit batch (fix-v1-2026-11-03).

The 2026-11-03 audit of the paper ledger found:
  * KRONOS's projections miss by more than the market's own line (NBA margin 12.1 vs 10.9 over 60 games),
    so model "edges" are mostly model error: every model market loses value to the close.
  * Price edges are the one thing that works, and they scale with size (0-2% -31%, 2-4% +1%, 4-6% +11%, 6%+ +38%).
  * The alternate-line method went 3-13 and its CLV was measured against the main line (a fake +18.4pp).
  * Credits ran out in the last hour, when edges are best (news re-pulls failed 'can't spend').
  * The NFL props model is 60% of the ledger with 5% beat-close and floods the learning layer.
  * No checklist signal has graduated, yet analysis cited them as reasons.

What this module changes (one batch, nothing new to install):
  1. Books: picks only at DraftKings and FanDuel (all books still set the fair price).
  2. PLAYS: one source of truth. A play is a DK/FD price that beats the sharp fair price by 2%+, inside 2 hours
     of start, in a market the ledger has made LIVE (50+ graded, CLV > 0, ROI > 0) or PILOT (30+ graded, CLV > 0).
     Stakes: LIVE 0.25u (+2-4%), 0.5u (+4-6%), 1u (+6%); over +10% is a likely stale/mislabeled price, 0.25u max;
     PILOT 0.1u. Every play shows book, exact line and a floor price. Correlation caps apply.
  3. Ledger BETs pass the same gate; models never create a BET.
  4. Projection gate: a projection may veto a BET only after beating the market's line over 100+ games.
  5. Alternate lines and the early NFL scan are paper-only; alt CLV is not measured.
  6. News re-pulls spend at close priority; backfill share cut; last-90-minute game lines every 30 minutes.
  7. NFL props model rows are excluded from the learning layer.
  8. Telegram sends only plays, news, health and drop alerts (raw PRICE/STEAM/model/ALT alerts muted).
  9. A recurring audit block in the feed: the live-money gate, the projection gate, a fair-adjusted signal audit,
     and the plays scorecard.
"""
import json, math, os, re, sys, time
from datetime import datetime, timezone, timedelta

UTC = timezone.utc
VERSION = "rules-v2-2026-11-10"
BOOKS = ("draftkings", "fanduel")
BOOKN = {"draftkings": "DraftKings", "fanduel": "FanDuel", "fanatics": "Fanatics", "pinnacle": "Pinnacle"}
PLAY_EV = float(os.environ.get("PLAY_MIN_EV", "0.02"))          # 0-2% price edges lost 31% (n 30)
PLAY_WINDOW_H = float(os.environ.get("PLAY_WINDOW_H", "2.0"))   # game lines 6h+ out ran -23%; <1h +7%
CHECK_EV = 0.10                                                 # bigger than this is usually a bad price feed
# rules v2 section 4: ONE gate. Two states. No pilot tier.
LIVE_N = int(os.environ.get("LIVE_N", "150"))        # closed bets with a valid CLV, current version only
LIVE_Z = 1.645                                       # one-sided 95% lower bound of mean CLV must be above 0
TRAIL_N, SUB_N, SUB_CLV, DRAWDOWN_U = 100, 40, -0.5, 15.0
K_DEFAULT, UNIT_ROUND, MIN_STAKE, MAX_STAKE = 0.5, 0.25, 0.5, 2.0
MAX_GAME_U, MAX_OPEN_U = 3.0, 8.0
PROJ_GATE_N = 100
MAX_PER_GAME, MAX_SAME_TOTALS, MAX_DIR_SHARE = 2, 3, 0.60
BACKFILL_SHARE_FIX, SHARP_EVERY_FIX = 0.05, 30   # upper limits only: the desk (rules v2) now runs 0% backfill and 10-minute lines
ALT_CALLS_FIX = int(os.environ.get("ALT_MAX_CALLS_DAY_FIX", "12"))
TG = None                     # the unfiltered Telegram sender, set by boot.py
STATUS = {}
_GATE = {"ts": 0.0, "groups": {}}
_PROJ = {"ts": 0.0, "spins": {}}
MK = {"h2h": "moneyline", "spreads": "spread", "totals": "total", "player_points": "points",
      "player_rebounds": "rebounds", "player_assists": "assists", "player_blocks": "blocks",
      "player_threes": "threes", "player_goals": "goals", "player_shots_on_goal": "shots on goal",
      "player_pass_yds": "passing yards", "player_rush_yds": "rushing yards",
      "player_reception_yds": "receiving yards", "player_receptions": "receptions",
      "player_anytime_td": "anytime TD", "player_points_rebounds_assists": "pts+reb+ast"}
try:
    from zoneinfo import ZoneInfo
    ET = ZoneInfo("America/New_York")
except Exception:                                              # noqa: BLE001
    ET = timezone(timedelta(hours=-5))


def _iso(t):
    return t.isoformat(timespec="seconds")


def _ts(s):
    t = datetime.fromisoformat(str(s).replace("Z", "+00:00"))
    return t if t.tzinfo else t.replace(tzinfo=UTC)


def _et(s):
    try:
        return _ts(s).astimezone(ET).strftime("%a %-I:%M %p ET")
    except Exception:                                          # noqa: BLE001
        return str(s)[:16]


def _fam(market):
    m = str(market or "")
    return "props" if m.startswith("player_") else {"h2h": "moneyline", "spreads": "spread", "totals": "total"}.get(m, m)


def _kind(note):
    n = note or ""
    return "price edge, line-adj" if n.startswith("price edge (line-adj") else "price edge" if n.startswith("price edge") else "model"


def _ensure(con):
    con.execute("""create table if not exists fix_plays(k text primary key, ts text, sport text, event_id text, game text,
                   commence text, market text, player text, outcome text, line real, book text, price real, floor real,
                   fair real, ev real, stake real, tier text, grp text, result text, pnl real)""")
    con.execute("create table if not exists meta(k text primary key, v text)")


def _meta_set(con, k, v):
    try:
        con.execute("insert or replace into meta(k,v) values(?,?)", (k, str(v)[:900]))
    except Exception:                                          # noqa: BLE001
        pass


# ------------------------------------------------------------------ 1. live-money gate
def _price_version():
    L = sys.modules.get("jerry_live")
    try:
        return L.MODEL_VERSIONS[("ANY", "price")]
    except Exception:                                          # noqa: BLE001
        return None


def _kind_of(r):
    ek = (r["evidence_kind"] if "evidence_kind" in r.keys() else None) or ""
    if ek == "price_adj":
        return "price edge, line-adj"
    if ek == "price":
        return "price edge"
    return _kind(r["note"])


def gate_groups(con, force=False):
    """Rules v2 section 4. LIVE = 150+ closed bets with a VALID closing line value on the CURRENT price
    version, and the one-sided 95% lower bound of mean CLV above 0. Everything else is PAPER.
    Model rows are never LIVE (they live in the sandbox). Demotion: trailing-100 mean CLV <= 0, or a
    15u drawdown from the category's peak."""
    if not force and _GATE["groups"] and time.time() - _GATE["ts"] < 1800:
        return _GATE["groups"]
    cols = {r[1] for r in con.execute("pragma table_info(bets)")}
    has_valid = "clv_valid" in cols
    ver = _price_version()
    sel = "sport, market, note, result, pnl, stake, clv_pp, price, edge, model_version, evidence_kind"
    sel += ", clv_valid" if has_valid else ", 0 as clv_valid"
    g, mk = {}, {}
    for r in con.execute(f"select {sel} from bets where paper=1 order by id"):
        kind = _kind_of(r)
        k = f"{r['sport']} {_fam(r['market'])} ({kind})"
        a = g.setdefault(k, {"n": 0, "w": 0, "l": 0, "pnl": 0.0, "st": 0.0, "clv": [], "run": [], "kept": [], "all_n": 0,
                             "price": kind.startswith("price edge")})
        if r["result"] in ("W", "L", "P"):
            a["all_n"] += 1
        current = a["price"] and ver is not None and r["model_version"] == ver
        if not current:
            continue
        if r["result"] in ("W", "L", "P"):
            a["w"] += r["result"] == "W"
            a["l"] += r["result"] == "L"
            a["pnl"] += float(r["pnl"] or 0)
            a["st"] += float(r["stake"] or 0)
            a["run"].append(float(r["pnl"] or 0))
        if r["clv_valid"] and r["clv_pp"] is not None and r["result"] != "V":   # a void (did not play) never counts
            c = float(r["clv_pp"])
            a["clv"].append(c)
            m = mk.setdefault(f"{r['sport']}|{r['market']}|{kind}", [])
            m.append(c)
            if r["edge"] and r["price"] and float(r["edge"]) > 0:
                a["kept"].append((c / 100.0 * float(r["price"]), float(r["edge"])))
    out = {}
    for k, a in g.items():
        n = len(a["clv"])
        roi = a["pnl"] / a["st"] if a["st"] else None
        clv = sum(a["clv"]) / n if n else None
        lo = None
        if n >= 2:
            sd = (sum((x - clv) ** 2 for x in a["clv"]) / (n - 1)) ** 0.5
            lo = clv - LIVE_Z * sd / n ** 0.5
        tier, why = "PAPER", ""
        if not a["price"]:
            why = "sandbox: models do not create bets"
        elif n < LIVE_N:
            why = f"{n}/{LIVE_N} valid-CLV bets on {ver}"
        elif lo is None or lo <= 0:
            why = f"CLV lower bound {lo:+.2f} not above 0"
        else:
            tier = "LIVE"
            tr = a["clv"][-TRAIL_N:]
            peak = cur = dd = 0.0
            for x in a["run"]:
                cur += x
                peak = max(peak, cur)
                dd = max(dd, peak - cur)
            if len(tr) >= TRAIL_N and sum(tr) / len(tr) <= 0:
                tier, why = "PAPER", f"demoted: trailing {TRAIL_N} mean CLV {sum(tr) / len(tr):+.2f}"
            elif peak - cur >= DRAWDOWN_U:
                tier, why = "PAPER", f"demoted: {peak - cur:.1f}u below its peak"
        k_ret = K_DEFAULT
        if n >= LIVE_N and a["kept"]:
            num = sum(x for x, _ in a["kept"]) / len(a["kept"])
            den = sum(e for _, e in a["kept"]) / len(a["kept"])
            if den > 0:
                k_ret = max(0.0, min(1.0, num / den))
        out[k] = {"tier": tier, "n": n, "record": f"{a['w']}-{a['l']}", "units": round(a["pnl"], 2), "roi": roi,
                  "clv": clv, "clv_lo": lo, "k": round(k_ret, 3), "why": why, "all_n": a["all_n"]}
    _GATE.update(ts=time.time(), groups=out,
                 markets={k: {"n": len(v), "clv": sum(v) / len(v)} for k, v in mk.items() if v})
    return out


def market_killed(sport, market, kind="price edge"):
    """Sub-market kill switch: 40+ valid closed bets in one market with mean CLV under -0.5pp."""
    m = (_GATE.get("markets") or {}).get(f"{sport}|{market}|{kind}")
    return bool(m and m["n"] >= SUB_N and m["clv"] < SUB_CLV)


def stake_for(tier, ev, price=None, k=K_DEFAULT):
    """Quarter Kelly on a shrunk edge, in units of 1% of bankroll: 25 x (k x EV) / (price - 1).
    Rounded to 0.25u, capped at 2u; under 0.5u is no play. PAPER is always 0."""
    if tier != "LIVE" or not price or float(price) <= 1.0 or ev is None or ev <= 0:
        return 0.0
    raw = 25.0 * (float(k) * float(ev)) / (float(price) - 1.0)
    st = round(raw / UNIT_ROUND) * UNIT_ROUND
    if st < MIN_STAKE:
        return 0.0
    return min(st, MAX_STAKE)


def _group_line(k, gi):
    roi = f"{gi['roi']:+.1%}" if gi.get("roi") is not None else "n/a"
    clv = f"{gi['clv']:+.2f}" if gi.get("clv") is not None else "n/a"
    lo = f"{gi['clv_lo']:+.2f}" if gi.get("clv_lo") is not None else "n/a"
    return (f"{k}: {gi['tier']} | valid-CLV bets {gi['n']}/{LIVE_N} | CLV {clv} (95% floor {lo}) | {gi['record']} | "
            f"{gi['units']:+.2f}u | ROI {roi} | k {gi.get('k', K_DEFAULT):g}"
            + (f" | {gi['why']}" if gi.get("why") else "") + f" | all versions graded {gi.get('all_n', 0)}")


# ------------------------------------------------------------------ 2. projection gate
def projection_gate(con, sport, market):
    if time.time() - _PROJ["ts"] > 3600:
        try:
            jr = sys.modules.get("jerry_reason")
            _PROJ["spins"] = jr.grade_spins(con) if jr else {}
        except Exception:                                      # noqa: BLE001
            _PROJ["spins"] = {}
        _PROJ["ts"] = time.time()
    v = _PROJ["spins"].get(sport) or {}
    n = v.get("games") or 0
    if market == "totals":
        km, mm = v.get("total_mae_jerry"), v.get("total_mae_market")
    else:
        km, mm = v.get("margin_mae_jerry"), v.get("margin_mae_market")
    if km is None or mm is None:
        return False, f"projection not used for staking: no graded {sport} projections yet"
    if n >= PROJ_GATE_N and km < mm:
        return True, f"projection earned: KRONOS miss {km} vs market {mm} over {n} games"
    return False, (f"projection not used for staking: KRONOS miss {km} vs market {mm} over {n} games "
                   f"(needs {PROJ_GATE_N}+ games and a smaller miss than the market)")


# ------------------------------------------------------------------ 3. plays
def _line_txt(market, line):
    if line is None:
        return ""
    return f" {float(line):+g}" if market == "spreads" else f" {float(line):g}"


def describe(p):
    m = p["market"]
    if m == "player_anytime_td":
        return f"{p['player']} anytime TD"
    if m.startswith("player_"):
        return f"{p['player']} {p['outcome']}{_line_txt(m, p['line'])} {MK.get(m, m[7:].replace('_', ' '))}"
    if m == "h2h":
        return f"{p['outcome']} moneyline"
    if m == "totals":
        return f"{p['outcome']}{_line_txt(m, p['line'])} (game total)"
    return f"{p['outcome']}{_line_txt(m, p['line'])}"


def _key(v):
    return f"{v['event_id']}|{v['market']}|{v['player'] or ''}|{v['outcome']}|{v['line']}|{v['book']}"


def build_plays(con, now=None):
    """(plays, n_paper): gated DK/FD price edges inside the window, with correlation caps applied."""
    now = now or datetime.now(UTC)
    groups = gate_groups(con)
    rows = con.execute(f"""select v.*, e.sport, e.home, e.away, e.commence from value_edges v join events e using(event_id)
                           where e.commence>? and e.commence<=? and v.book in ({','.join('?' * len(BOOKS))}) and v.ev>=?
                           order by v.ev desc""",
                       (_iso(now), _iso(now + timedelta(hours=PLAY_WINDOW_H)), *BOOKS, PLAY_EV)).fetchall()
    acc, per_game, tot_dir, ou, paper_n, capped = [], {}, {}, {}, 0, 0
    game_u, open_u = {}, 0.0
    for v in rows:
        if str(v["outcome"]) in ("No",):                       # can't bet a player NOT to score at his books
            continue
        if v["fair"] is None or float(v["fair"]) <= 0:
            continue
        kind = "price edge, line-adj" if ("line_adj" in v.keys() and v["line_adj"]) else "price edge"
        grp = f"{v['sport']} {_fam(v['market'])} ({kind})"
        gi = groups.get(grp) or {"tier": "PAPER", "n": 0, "record": "0-0", "units": 0.0, "roi": None, "clv": None}
        ev = float(v["ev"])
        st = stake_for(gi["tier"], ev, v["price"], gi.get("k", K_DEFAULT))
        if st > 0 and market_killed(v["sport"], v["market"], kind):
            st = 0.0
        if st <= 0:
            paper_n += 1
            continue
        if game_u.get(v["event_id"], 0.0) + st > MAX_GAME_U or open_u + st > MAX_OPEN_U:
            capped += 1
            continue
        if any(p["event_id"] == v["event_id"] and p["market"] == v["market"] and p["player"] == (v["player"] or "")
               and p["outcome"] == v["outcome"] for p in acc):
            continue                                           # one book per side: the best price only
        if per_game.get(v["event_id"], 0) >= MAX_PER_GAME:
            capped += 1
            continue
        d = v["outcome"] if v["outcome"] in ("Over", "Under") else None
        if d and v["market"] == "totals" and tot_dir.get((v["sport"], d), 0) >= MAX_SAME_TOTALS:
            capped += 1
            continue
        so = ou.setdefault(v["sport"], {"Over": 0, "Under": 0})   # per sport: one sport's scoring environment
        if d and so["Over"] + so["Under"] >= 4 and (so[d] + 1) / (so["Over"] + so["Under"] + 1) > MAX_DIR_SHARE:
            capped += 1
            continue
        fair = float(v["fair"])
        floor = math.ceil((1 + PLAY_EV) / fair * 100) / 100
        p = {"k": _key(v), "sport": v["sport"], "event_id": v["event_id"], "game": f"{v['away']} @ {v['home']}",
             "commence": v["commence"], "market": v["market"], "player": v["player"] or "", "outcome": v["outcome"],
             "line": v["line"], "book": v["book"], "price": float(v["price"]), "floor": floor, "fair": fair, "ev": ev,
             "stake": st, "tier": gi["tier"], "grp": grp, "gi": gi, "check": ev > CHECK_EV, "flag": v["flag"] if "flag" in v.keys() else None}
        acc.append(p)
        game_u[v["event_id"]] = game_u.get(v["event_id"], 0.0) + st
        open_u += st
        per_game[v["event_id"]] = per_game.get(v["event_id"], 0) + 1
        if d:
            so[d] += 1
            if v["market"] == "totals":
                tot_dir[(v["sport"], d)] = tot_dir.get((v["sport"], d), 0) + 1
    acc.sort(key=lambda p: (p["check"], -p["stake"], -p["ev"]))   # likely-bad prices last
    STATUS["last_build"] = {"ts": _iso(now), "plays": len(acc), "paper_only": paper_n, "capped": capped}
    return acc, paper_n


def play_message(p):
    gi = p["gi"]
    roi = f", {gi['roi']:+.0%} ROI" if gi.get("roi") is not None else ""
    lines = [f"KRONOS PLAY · {p['stake']:g}u ({p['tier']})",
             f"{BOOKN.get(p['book'], p['book'])} · {describe(p)}",
             f"Price {p['price']:.2f} · take {p['floor']:.2f} or better",
             f"{p['game']} · {_et(p['commence'])}",
             f"Edge {p['ev']:+.1%} vs sharp fair {p['fair']:.1%}. {p['grp']}: {gi['record']}, {gi['units']:+.1f}u{roi}."]
    if p["check"]:
        lines.append("CHECK THE PRICE on the app before betting: an edge this big is often a stale or mislabeled line.")
    lines.append(f"Different line or a price below {p['floor']:.2f} at {BOOKN.get(p['book'], p['book'])} = skip.")
    return "\n".join(lines)


def send_new_plays(con, now=None):
    """Alert each play once and record it so the plays themselves get a scorecard."""
    _ensure_learn(con)
    now = now or datetime.now(UTC)
    plays, _ = build_plays(con, now)
    sent = 0
    for p in plays:
        if con.execute("select 1 from fix_plays where k=?", (p["k"],)).fetchone():
            continue
        mins, why = reason_for(p, now)
        con.execute("""insert into fix_plays(k, ts, sport, event_id, game, commence, market, player, outcome, line, book,
                       price, floor, fair, ev, stake, tier, grp, result, pnl, reason, mins_to_start)
                       values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,'pending',null,?,?)""",
                    (p["k"], _iso(now), p["sport"], p["event_id"], p["game"], p["commence"], p["market"], p["player"],
                     p["outcome"], p["line"], p["book"], p["price"], p["floor"], p["fair"], p["ev"], p["stake"],
                     p["tier"], p["grp"], json.dumps(why), round(mins, 1)))
        con.commit()
        if TG is not None:
            try:
                TG(play_message(p))
            except Exception:                                  # noqa: BLE001
                pass
        sent += 1
    return sent


def grade_plays(con):
    """Settle plays from the graded paper rows for the same side and line (any book: same line, same result)."""
    _ensure(con)
    n = 0
    for p in con.execute("select * from fix_plays where result='pending'").fetchall():
        r = con.execute("""select result from bets where event_id=? and market=? and coalesce(player,'')=? and selection=?
                           and ((line is null and ? is null) or abs(line-?)<1e-9) and result in ('W','L','P','V')
                           order by id limit 1""",
                        (p["event_id"], p["market"], p["player"] or "", p["outcome"], p["line"], p["line"] or 0)).fetchone()
        if not r:
            continue
        res = r["result"]
        pnl = p["stake"] * (p["price"] - 1) if res == "W" else -p["stake"] if res == "L" else 0.0
        con.execute("update fix_plays set result=?, pnl=? where k=?", (res, round(pnl, 4), p["k"]))
        n += 1
    con.commit()
    return n


def plays_text(con, now=None):
    now = now or datetime.now(UTC)
    try:
        plays, paper_n = build_plays(con, now)
    except Exception as e:                                     # noqa: BLE001
        return f"Plays unavailable ({str(e)[:120]})"
    if not plays:
        return ("No plays right now. A play needs a DraftKings or FanDuel price 2%+ better than the sharp fair price, "
                f"inside {PLAY_WINDOW_H:g} hours of start, in a market the ledger has proven"
                + (f" ({paper_n} smaller or unproven edges logged on paper)." if paper_n else "."))
    out = ["KRONOS PLAYS"]
    for p in plays:
        out.append(f"• {p['stake']:g}u {p['tier']} · {BOOKN.get(p['book'], p['book'])} · {describe(p)} · {p['price']:.2f} "
                   f"(take {p['floor']:.2f}+) · {p['game']} {_et(p['commence'])}" + (" · CHECK PRICE" if p["check"] else ""))
    if paper_n:
        out.append(f"({paper_n} more edges logged on paper: market not proven yet)")
    return "\n".join(out)


# ------------------------------------------------------------------ 4. ledger gate
def gate_ledger_rows(con, ev, now):
    groups = gate_groups(con)
    rows = con.execute("""select id, sport, market, note, stake, logged_call, card_tags from bets
                          where evidence_kind='ledger' and event_id=? and placed_ts=?""",
                       (ev["event_id"], _iso(now))).fetchall()
    for r in rows:
        call = str(r["logged_call"] or "")
        if not call.startswith("BET"):
            continue
        note = str(r["note"] or "")
        try:
            tags = json.loads(r["card_tags"] or "{}")
        except Exception:                                      # noqa: BLE001
            tags = {}
        evm = tags.get("ev_market")
        if "BET: price beats" in note and evm is not None:
            grp = f"{r['sport']} {_fam(r['market'])} (price edge)"
            gi = groups.get(grp) or {"tier": "PAPER", "n": 0}
            st = 0.0
            why = "rules v2: plays come only from the price scanner (fresh prices, 2h window); ledger rows are never staked"
        else:
            st, why = 0.0, "models don't create bets until they beat the close"
        new_call = f"BET {st:g}u" if st > 0 else "LEAN 0u"
        tags["bet"] = st > 0
        tags["gate"] = why
        note2 = note.replace(call, new_call, 1) + f" | gate ({VERSION}): {why}"
        con.execute("update bets set stake=?, logged_call=?, card_tags=?, note=? where id=?",
                    (st, new_call, json.dumps(tags), note2[:600], r["id"]))
    con.commit()


def _wrap_ledger():
    kl = sys.modules["kronos_ledger"]
    if getattr(kl, "_fix_wrapped", False):
        return "already"
    orig_log, orig_proj = kl.log_event, kl.projection_agrees

    def log_event(con, ev, now, L=None, jr=None, js=None):
        before = len(kl.NEW_BETS)
        n = orig_log(con, ev, now, L, jr, js)
        try:
            gate_ledger_rows(con, ev, now)
        except Exception as e:                                 # noqa: BLE001
            _meta_set(con, "fix_ledger_error", f"{_iso(now)} {e}")
        del kl.NEW_BETS[before:]       # plays are the only bet alerts now (same gate, book + floor shown)
        return n

    def projection_agrees(con, ev, market, sel, line):
        ok, why = projection_gate(con, ev["sport"], market)
        if not ok:
            return None, why
        return orig_proj(con, ev, market, sel, line)

    kl.log_event, kl.projection_agrees, kl._fix_wrapped = log_event, projection_agrees, True
    return "ok"


# ------------------------------------------------------------------ 5. learning layer
def _wrap_learning():
    js = sys.modules["jerry_signals"]
    if getattr(js, "_fix_wrapped", False):
        return "already"
    orig = js._graded_rows

    def _graded_rows(con):
        out = []
        for row in orig(con):
            b = row[3]
            try:
                if (b["sport"] == "NFL" and str(b["market"]).startswith("player_")
                        and (b["evidence_kind"] or "") not in ("price", "price_adj")):
                    continue                   # NFL props model: 5% beat-close, 60% of rows; it drowns every signal
            except Exception:                                  # noqa: BLE001
                pass
            out.append(row)
        return out

    js._graded_rows, js._fix_wrapped = _graded_rows, True
    return "ok"


def signal_audit(con):
    """Fair-adjusted signal audit: (win rate minus the price's own probability), high half vs low half."""
    js = sys.modules.get("jerry_signals")
    if js is None:
        return ["  signal audit unavailable (no learning module)"]
    rows = js._graded_rows(con)
    res = []
    for k in js.SIGNALS:
        vals = [(r[2].get(k), r) for r in rows if isinstance(r[2].get(k), (int, float))]
        if len(vals) < 20:
            continue
        xs = sorted(v for v, _ in vals)
        med = xs[len(xs) // 2]
        hi = [r for v, r in vals if v > med]
        lo = [r for v, r in vals if v <= med]
        if len(hi) < 8 or len(lo) < 8:
            hi = [r for v, r in vals if v > 0]
            lo = [r for v, r in vals if v <= 0]
            if len(hi) < 8 or len(lo) < 8:
                continue

        def stats(rs):
            e = sum(y - f for y, f, _s, _b in rs) / len(rs)
            var = sum(f * (1 - f) for _y, f, _s, _b in rs) / len(rs) ** 2
            c = [float(b["clv_pp"]) for _y, _f, _s, b in rs if b["clv_pp"] is not None]
            return e, var, (sum(c) / len(c) if c else None)

        eh, vh, ch = stats(hi)
        el, vl, cl = stats(lo)
        z = (eh - el) / math.sqrt(vh + vl) if vh + vl > 0 else 0.0
        cl_txt = f"{ch:+.2f} vs {cl:+.2f}" if ch is not None and cl is not None else "n/a"
        res.append((abs(z), f"   {k}: n {len(vals)} | beat the price by {eh * 100:+.1f}pp (high) vs {el * 100:+.1f}pp (low) "
                            f"| z {z:+.1f}{' REAL' if abs(z) >= 2 else ''} | CLV high vs low {cl_txt}"))
    res.sort(key=lambda x: -x[0])
    return [t for _z, t in res] or ["   no signal has 20+ graded spots yet"]


# ------------------------------------------------------------------ 6. edge layer: alt/early paper, news priority, card
def _paper_out(con):
    con.execute("""update bets set stake=0, logged_call='ALT PAPER' where evidence_kind='alt' and paper=2
                   and (coalesce(stake,0)>0 or logged_call='ALT EDGE') and coalesce(result,'pending')='pending'""")
    con.execute("""update bets set stake=0, logged_call='EARLY PAPER' where evidence_kind='early' and paper=2
                   and coalesce(stake,0)>0 and coalesce(result,'pending')='pending'""")
    con.execute("update bets set clv_pp=null where evidence_kind='alt' and clv_pp is not null")   # no same-rung close
    con.commit()


def pull_event(con, sport, eid, markets, books=None, label="news", now=None):
    """kronos_edge.pull_event with news re-pulls at close priority (they failed 'can't spend' in the last hour)."""
    ke = sys.modules["kronos_edge"]
    d = ke.desk()
    if d is None:
        raise RuntimeError("desk not found")
    m = sys.modules.get("__main__")
    now = now or datetime.now(UTC)
    nbooks = len((books or getattr(m, "BOOKS", "")).split(",")) or 20
    cost = len(markets.split(",")) * max(1, -(-nbooks // 10))
    if not d.can_spend(con, cost, now, floor=0.0, priority="close" if str(label).startswith("news") else "tape"):
        raise RuntimeError(f"credits: can't spend {cost} now")
    params = {"bookmakers": books or getattr(m, "BOOKS"), "markets": markets, "oddsFormat": "decimal"}
    if not d.lock.acquire(timeout=90):
        raise RuntimeError("desk busy")
    try:
        data, hdr = d.get(f"/sports/{ke._sport_key(sport)}/events/{eid}/odds", params)
        d._record(con, sport, label, hdr, now)
        rows = []
        for b in data.get("bookmakers", []):
            for mk in b.get("markets", []):
                for o in mk.get("outcomes", []):
                    rows.append((data, b["key"], mk["key"], o["name"], o.get("description", ""), o.get("point"), o["price"]))
        if label != "alt":
            d.store(con, sport, rows, now, False)
        con.commit()
    finally:
        d.lock.release()
    if str(label).startswith("news"):
        try:
            d._scan_price(con, now)            # re-price straight away so a stale DK/FD number becomes a play
            con.commit()
        except Exception:                                      # noqa: BLE001
            pass
    return data, rows


def card(con, now=None):
    """#15 card, one line per game today. PLAY only when the gated stake is above 0; confidence from EV alone
    (sharp/public/projection tweaks removed: none of those signals has graduated)."""
    ke = sys.modules["kronos_edge"]
    now = now or datetime.now(UTC)
    et = ET
    d0 = now.astimezone(et).replace(hour=0, minute=0, second=0, microsecond=0)
    rows = [dict(r) for r in con.execute("""select * from bets where evidence_kind='ledger' and commence>=? and commence<?
                                            order by commence""", (_iso(d0.astimezone(UTC)), _iso((d0 + timedelta(days=1)).astimezone(UTC))))]
    games = {}
    for r in rows:
        try:
            t = json.loads(r.get("card_tags") or "{}")
        except Exception:                                      # noqa: BLE001
            t = {}
        evm = t.get("ev_market")
        conf = 5.0 + (max(-3.0, min(3.0, evm * 100 / 2)) if evm is not None else 0.0)
        r["_bet"] = (r.get("stake") or 0) > 0
        if not r["_bet"]:
            conf = min(conf, 5.0)
        r["_conf"] = int(round(max(1, min(10, conf))))
        games.setdefault(r["event_id"], []).append(r)
    out = []
    for _eid, rs in games.items():
        best = max(rs, key=lambda r: (r["_bet"], r["_conf"]))
        ln = "" if best["line"] is None else (f" {best['line']:+g}" if best["market"] == "spreads" else f" {best['line']:g}")
        act = f"PLAY {best['stake']:g}u" if best["_bet"] else "SIT"
        out.append(f"{ke._et(best['commence'])} {best['game']}: {act} · {best['selection']}{ln} ({best['market']}) "
                   f"{best['price']:.2f} {BOOKN.get(best['book'], best['book'])} · confidence {best['_conf']}/10")
    return out


def _wrap_edge():
    ke = sys.modules["kronos_edge"]
    if getattr(ke, "_fix_wrapped", False):
        return "already"
    ke.PRICE_EDGE = PLAY_EV
    ke.ALT_MAX_CALLS_DAY = min(int(getattr(ke, "ALT_MAX_CALLS_DAY", 60)), ALT_CALLS_FIX)
    oa, oe, ob = ke.alt_scan, ke.early_scan, ke.bet_check

    def bet_check(price, from_ct, fair_p, model_p=None, prop=False, flag_label="", gap=None):
        """'FADE PUBLIC' contains 'PUBLIC', so the old check rejected the side AGAINST the public too. Retail books
        discounting a side is what a price edge is, so nearly every game-line price edge was blocked from BET."""
        toks = [t.strip() for t in str(flag_label or "").split("·")]
        lab = " · ".join(t for t in toks if t and t != "FADE PUBLIC")
        return ob(price, from_ct, fair_p, model_p, prop, lab, gap)

    ke.bet_check = bet_check

    def alt_scan(con, tg=None, now=None):
        r = oa(con, tg=None, now=now)
        _paper_out(con)
        return r

    def early_scan(con, L=None, jr=None, js=None, tg=None, now=None):
        r = oe(con, L=L, jr=jr, js=js, tg=None, now=now)
        _paper_out(con)
        return r

    ke.alt_scan, ke.early_scan, ke.pull_event = alt_scan, early_scan, pull_event
    ke.bets_reply = lambda con, now=None: plays_text(con, now)
    ke.card = card
    ke.HELP = ("KRONOS commands:\n• bets — plays right now (DraftKings/FanDuel, gated, with floor prices)\n"
               "• boost <bet> <odds> — prices a boost against the sharp fair price\n• card — today's play/sit card\n"
               "• slip — probability board: highest-chance legs with a matchup edge\n• help — this list")
    ke._fix_wrapped = True
    return "ok"


# ------------------------------------------------------------------ 7. rulebook
RULES = {
    "R3": ("R3 Two tiers (fix-v1): a BET is a DraftKings/FanDuel price that beats the sharp fair price by 2%+, inside 2 hours "
           "of start, in a market the ledger has made LIVE (50+ graded, positive CLV and ROI: 0.25u at +2-4%, 0.5u at +4-6%, "
           "1u at +6%; over +10% is treated as a likely stale or mislabeled price, 0.25u max) or PILOT (30+ graded, positive "
           "CLV: 0.1u). Models never create a BET. Everything else is LEAN 0u."),
    "R4": ("R4 A projection may veto a BET only after it has beaten the market's own line over 100+ graded games for that "
           "sport (spin scorecard). Until then it is shown and graded, never used for staking."),
}
ADDED = [
    "R12 Every play shows the book, the exact line and a floor price; a different line or a lower price at that book means skip.",
    "R13 Correlation caps: at most 2 plays per game, 3 same-direction totals per sport per day, and no more than 60% of a slate's Over/Under plays on one side.",
    "R14 No parlays from the card. Alternate lines and the early NFL scan are paper-only until 50 graded picks; alternate-line CLV is not measured (no same-rung close).",
    "R15 Analysis may not cite a trend or signal as a reason for a pick until it has graduated under R5; ungraduated items are context only.",
    "R16 Credits: news re-pulls run at close priority, backfill gets 5% of the daily budget, and game lines are re-pulled every 30 minutes in the last 90.",
]


RULES_V2 = [
    "R1 The market is the baseline: fair = power de-vig of Pinnacle, blended with other sharp books when 3+ quote both sides at the same line. No model, signal or learned adjustment moves it.",
    "R2 A play is a price, not an opinion: a DraftKings or FanDuel price that beats fair by 2%+, inside 2 hours of start.",
    "R3 No play is the default. No pick for every game, no LEAN, no 0u pick, no quota.",
    "R4 Missing data = unavailable. Never estimate a price, line, status, timestamp or close. Posted lines only. Decimal odds only. Bettable sides only.",
    "R5 Prices must be fresh: sharp quote updated within 10 minutes and not more than 5 minutes older than the soft quote.",
    "R6 Closing line value is the scorecard, and it counts only against a sharp close pulled 10+ minutes after the bet.",
    "R7 Live money: a category (sport x family x kind) is LIVE at 150+ closed bets with valid CLV on the current version and the 95% floor of mean CLV above 0. Otherwise PAPER. No pilot tier, no overrides.",
    "R8 Stake = 25 x (k x EV) / (price - 1) units, rounded to 0.25u; under 0.5u is no play; caps 2u per play, 3u per game, 8u open, 2 plays per game.",
    "R9 Price-edge rows and model rows are never mixed. Models, signals, trends and filters live in the sandbox at zero influence until they pass 150 rows plus a 100-row holdout.",
    "R10 No rule from a named loss: a rule change needs a measured effect over 100+ rows.",
    "R11 A 'full analysis' adds the owner's 15-point checklist as context only; it never creates, sizes or vetoes a play.",
]


def _patch_rulebook():
    km = sys.modules["kronos_master"]
    km.RULEBOOK[:] = RULES_V2
    return f"{len(km.RULEBOOK)} rules (v2)"


# ------------------------------------------------------------------ 8. books
def patch_books():
    os.environ["PRICE_BOOKS"] = ",".join(BOOKS)
    done = []
    for mod, attr in (("jerry_reason", "BET_BOOKS"), ("kronos_ledger", "CT_BOOKS"), ("kronos_edge", "CT"),
                      ("kronos_drops", "CT_BOOKS"), ("jerry_live", "PRICE_BOOKS")):
        m = sys.modules.get(mod)
        if m is not None and hasattr(m, attr):
            setattr(m, attr, BOOKS)
            done.append(f"{mod}.{attr}")
    kd = sys.modules.get("kronos_drops")
    if kd is not None and hasattr(kd, "ALERT_EV"):
        kd.ALERT_EV = max(float(kd.ALERT_EV), PLAY_EV * 100)
    return done


def patch_desk_globals(g):
    """jerry_desk.py runs as __main__ via runpy; its functions read these globals at call time."""
    done = []
    if "BETTABLE" in g:
        g["BETTABLE"] = BOOKS; done.append("BETTABLE")
    if "BACKFILL_SHARE" in g:
        g["BACKFILL_SHARE"] = min(float(g["BACKFILL_SHARE"]), BACKFILL_SHARE_FIX); done.append("BACKFILL_SHARE")
    if "SHARP_EVERY" in g:
        g["SHARP_EVERY"] = min(int(g["SHARP_EVERY"]), SHARP_EVERY_FIX); done.append("SHARP_EVERY")
    STATUS["desk"] = done
    return done


def install():
    for name, fn in (("books", patch_books), ("ledger", _wrap_ledger), ("learning", _wrap_learning),
                     ("edge", _wrap_edge), ("rulebook", _patch_rulebook), ("learning loop", _wrap_learn)):
        try:
            STATUS[name] = fn()
        except Exception as e:                                 # noqa: BLE001
            STATUS[name] = f"FAILED: {str(e)[:120]}"
    return STATUS


# ------------------------------------------------------------------ 10. learning loop (fix-v1.2)
HOLDOUT_N = int(os.environ.get("HOLDOUT_N", "100"))
HOLDOUT_Z = 1.65            # one-sided 95% on bets the discovery never saw
HOLDOUT_RETRY_DAYS = 90
SHARP_BATCH = 300
_WORDS_MK = (("rebound", "player_rebounds"), ("assist", "player_assists"), ("block", "player_blocks"),
             ("three", "player_threes"), ("3pt", "player_threes"), ("shot", "player_shots_on_goal"),
             ("sog", "player_shots_on_goal"), ("goal", "player_goals"), ("rec yd", "player_reception_yds"),
             ("receiving", "player_reception_yds"), ("reception", "player_receptions"), ("catch", "player_receptions"),
             ("pass yd", "player_pass_yds"), ("passing", "player_pass_yds"), ("rush yd", "player_rush_yds"),
             ("rushing", "player_rush_yds"), ("touchdown", "player_anytime_td"), (" td", "player_anytime_td"),
             ("pra", "player_points_rebounds_assists"), ("point", "player_points"), ("pts", "player_points"))


def _ensure_learn(con):
    _ensure(con)
    have = {r[1] for r in con.execute("pragma table_info(fix_plays)")}
    for col, typ in (("reason", "text"), ("mins_to_start", "real"), ("fair_close", "real"), ("sharp_move", "real"),
                     ("line_move", "real")):
        if col not in have:
            con.execute(f"alter table fix_plays add column {col} {typ}")
    con.execute("""create table if not exists fix_sharp(bet_id integer primary key, fair_send real, fair_close real,
                   sharp_move real, line_move real, ts text)""")
    con.execute("""create table if not exists fix_holdout(signal text primary key, frozen_ts text, z_disc real, n_disc int,
                   status text, z_hold real, n_hold int, decided_ts text)""")
    con.execute("""create table if not exists fix_calls(id integer primary key, ts text, raw text, sport text, event_id text,
                   game text, commence text, market text, selection text, player text, line real, price real, conf real,
                   fair_call real, fair_close real, sharp_move real, line_move real, result text default 'pending', pnl real)""")


# ---- sharp move: did Pinnacle's fair price move toward our side after we flagged it?
def _pin_at(con, eid, market, outcome, player, line, t_iso):
    """Pinnacle no-vig probability for one side at time t, at that exact line. Returns (fair, our_line_at_t)."""
    def last(out):
        return con.execute("""select line, price from ticks where book='pinnacle' and event_id=? and market=?
                              and outcome=? and coalesce(player,'')=? and ts<=? order by ts desc limit 1""",
                           (eid, market, out, player or "", t_iso)).fetchone()
    me = last(outcome)
    if me is None or not me["price"]:
        return None, None
    if line is not None and (me["line"] is None or abs(float(me["line"]) - float(line)) > 1e-9):
        return None, me["line"]
    if market in ("totals",) or market.startswith("player_"):
        others = [{"Over": "Under", "Under": "Over", "Yes": "No", "No": "Yes"}.get(outcome)]
    else:
        others = [r[0] for r in con.execute("""select distinct outcome from ticks where book='pinnacle' and event_id=?
                                               and market=? and coalesce(player,'')=? and outcome<>?""",
                                            (eid, market, player or "", outcome))]
    inv, mine = 0.0, 1.0 / float(me["price"])
    for o in others:
        if not o:
            return None, me["line"]
        r = last(o)
        if r is None or not r["price"]:
            return None, me["line"]
        if line is not None and market == "spreads" and (r["line"] is None or abs(float(r["line"]) + float(line)) > 1e-9):
            return None, me["line"]
        if line is not None and market != "spreads" and market != "h2h" and (r["line"] is None or abs(float(r["line"]) - float(line)) > 1e-9):
            return None, me["line"]
        inv += 1.0 / float(r["price"])
    return mine / (mine + inv), me["line"]


def _line_toward(market, outcome, line, close_line):
    """Points the sharp line moved in our favour (Over wants the total up, Under down, a spread side wants its number up)."""
    if line is None or close_line is None:
        return None
    d = float(close_line) - float(line)
    if outcome == "Under":
        d = -d
    if market == "spreads":
        d = -d                      # our +3.5 closing +2.5 = the market moved toward us
    return round(d, 2)


def _close_for(con, eid, market, outcome, player, line, commence):
    fair, cl = _pin_at(con, eid, market, outcome, player, line, commence)
    lm = None if fair is not None else _line_toward(market, outcome, line, cl)
    return fair, lm


def track_sharp(con, now=None):
    """Fill sharp-move for finished plays, calls and paper price-edge rows (the fast teacher)."""
    _ensure_learn(con)
    now = now or datetime.now(UTC)
    cut = _iso(now - timedelta(minutes=10))
    n = 0
    for p in con.execute("""select k, event_id, market, outcome, player, line, fair, commence from fix_plays
                            where fair_close is null and line_move is null and commence<? limit ?""", (cut, SHARP_BATCH)).fetchall():
        fc, lm = _close_for(con, p["event_id"], p["market"], p["outcome"], p["player"], p["line"], p["commence"])
        sm = round((fc - float(p["fair"])) * 100, 2) if fc is not None and p["fair"] else None
        con.execute("update fix_plays set fair_close=?, sharp_move=?, line_move=? where k=?",
                    (fc, sm, lm if lm is not None else (0.0 if fc is None else None), p["k"]))
        n += 1
    for p in con.execute("""select id, event_id, market, selection, player, line, fair_call, commence from fix_calls
                            where fair_close is null and line_move is null and commence<? limit ?""", (cut, SHARP_BATCH)).fetchall():
        fc, lm = _close_for(con, p["event_id"], p["market"], p["selection"], p["player"], p["line"], p["commence"])
        sm = round((fc - float(p["fair_call"])) * 100, 2) if fc is not None and p["fair_call"] else None
        con.execute("update fix_calls set fair_close=?, sharp_move=?, line_move=? where id=?",
                    (fc, sm, lm if lm is not None else (0.0 if fc is None else None), p["id"]))
        n += 1
    for b in con.execute("""select b.id, b.event_id, b.market, b.selection, b.player, b.line, b.fair_prob, b.commence
                            from bets b left join fix_sharp s on s.bet_id=b.id
                            where s.bet_id is null and b.paper=1 and b.evidence_kind in ('price','price_adj')
                            and b.note not like 'price edge (line-adj%' and b.commence<? and b.commence>? limit ?""",
                         (cut, _iso(now - timedelta(days=45)), SHARP_BATCH)).fetchall():
        fc, lm = _close_for(con, b["event_id"], b["market"], b["selection"], b["player"], b["line"], b["commence"])
        sm = round((fc - float(b["fair_prob"])) * 100, 2) if fc is not None and b["fair_prob"] else None
        con.execute("insert or replace into fix_sharp values(?,?,?,?,?,?)", (b["id"], b["fair_prob"], fc, sm, lm, _iso(now)))
        n += 1
    con.commit()
    return n


def sharp_by_group(con):
    out = {}
    for r in con.execute("""select b.sport, b.market, b.note, s.sharp_move, s.line_move from fix_sharp s join bets b on b.id=s.bet_id"""):
        k = f"{r['sport']} {_fam(r['market'])} ({_kind(r['note'])})"
        a = out.setdefault(k, {"sm": [], "lm": []})
        if r["sharp_move"] is not None:
            a["sm"].append(float(r["sharp_move"]))
        elif r["line_move"] is not None:
            a["lm"].append(float(r["line_move"]))
    return out


def _sm_txt(vals):
    if not vals:
        return "n/a"
    m = sum(vals) / len(vals)
    sd = (sum((v - m) ** 2 for v in vals) / max(1, len(vals) - 1)) ** 0.5
    z = m / (sd / len(vals) ** 0.5) if sd > 0 and len(vals) > 1 else 0.0
    toward = sum(v > 0 for v in vals) / len(vals)
    return f"{m:+.2f}pp (n {len(vals)}, {toward:.0%} toward us, z {z:+.1f})"


# ---- holdout promotion: a signal found on old bets must hold on the next 100 new ones
def _holdout_rows(con, since):
    rows = []
    for b in con.execute("""select result, fair_prob, model_prob, price, clv_pp, signals, sport, market, evidence_kind, hours_to_start
                            from bets where paper=1 and result in ('W','L') and signals is not null and placed_ts>?""", (since,)):
        if b["sport"] == "NFL" and str(b["market"]).startswith("player_") and (b["evidence_kind"] or "") not in ("price", "price_adj"):
            continue
        try:
            sg = json.loads(b["signals"])
        except Exception:                                      # noqa: BLE001
            continue
        f = b["fair_prob"] or b["model_prob"]
        if f:
            rows.append((1 if b["result"] == "W" else 0, float(f), sg, b))
    return rows


def apply_holdout(con, js, out, now):
    _ensure_learn(con)
    status, stats, zs = out.get("status", {}), out.get("stats", {}), out.get("z", {})
    passed = []
    for k in list(status):
        row = con.execute("select * from fix_holdout where signal=?", (k,)).fetchone()
        if row is not None and row["status"] == "failed" and row["decided_ts"] and \
                _ts(row["decided_ts"]) < now - timedelta(days=HOLDOUT_RETRY_DAYS):
            con.execute("delete from fix_holdout where signal=?", (k,))
            row = None
        if status[k] != "graduated":
            continue
        if row is None:
            con.execute("insert into fix_holdout values(?,?,?,?, 'holdout', null, 0, null)",
                        (k, _iso(now), zs.get(k), (stats.get(k) or {}).get("n")))
            status[k] = f"holdout 0/{HOLDOUT_N} (found z {zs.get(k, 0):+.1f} on old bets; must repeat on new ones)"
            continue
        if row["status"] == "passed":
            passed.append(k)
            continue
        if row["status"] == "failed":
            status[k] = f"failed holdout (z {row['z_hold']:+.1f} on {row['n_hold']} new bets)"
            continue
        hr = [r for r in _holdout_rows(con, row["frozen_ts"]) if r[2].get(k) is not None]
        if len(hr) < HOLDOUT_N:
            con.execute("update fix_holdout set n_hold=? where signal=?", (len(hr), k))
            status[k] = f"holdout {len(hr)}/{HOLDOUT_N} (found z {row['z_disc'] or 0:+.1f})"
            continue
        w1, se1 = js._fit(hr, [k], stats, l2=1.0)
        zh = w1[k] / se1[k] if se1[k] not in (0, float("inf")) else 0.0
        ok = (zh >= HOLDOUT_Z and (row["z_disc"] or 0) > 0) or (zh <= -HOLDOUT_Z and (row["z_disc"] or 0) < 0)
        con.execute("update fix_holdout set status=?, z_hold=?, n_hold=?, decided_ts=? where signal=?",
                    ("passed" if ok else "failed", round(zh, 2), len(hr), _iso(now), k))
        if ok:
            passed.append(k)
        else:
            status[k] = f"failed holdout (z {zh:+.1f} on {len(hr)} new bets)"
    w = {k: 0.0 for k in out.get("weights", {})}
    if passed:
        wl, _se = js._fit(js._graded_rows(con), passed, stats, l2=js.L2)
        w.update({k: round(v, 4) for k, v in wl.items()})
    out["weights"], out["status"], out["holdout_passed"] = w, status, passed
    js._meta(con, "signal_weights", out)
    con.commit()
    return out


def _wrap_holdout():
    js = sys.modules["jerry_signals"]
    if getattr(js, "_fix_holdout", False):
        return "already"
    orig = js.fit_weights

    def fit_weights(con, now):
        out = orig(con, now)
        try:
            out = apply_holdout(con, js, out, now)
        except Exception as e:                                 # noqa: BLE001
            _meta_set(con, "fix_holdout_error", f"{_iso(now)} {e}")
        return out

    js.fit_weights, js._fix_holdout = fit_weights, True
    return "ok"


# ---- reason codes
def _ev_bucket(ev):
    return "10%+ check" if ev > CHECK_EV else "6-10%" if ev >= 0.06 else "4-6%" if ev >= 0.04 else "2-4%"


def _min_bucket(m):
    return "0-30 min" if m < 30 else "30-60 min" if m < 60 else "60-120 min"


def reason_for(p, now):
    mins = (_ts(p["commence"]) - now).total_seconds() / 60
    return mins, {"ev": _ev_bucket(p["ev"]), "book": BOOKN.get(p["book"], p["book"]), "start": _min_bucket(mins),
                  "market": f"{p['sport']} {_fam(p['market'])}", "tier": p["tier"],
                  "side": p["outcome"] if p["outcome"] in ("Over", "Under") else "side",
                  "flag": (p.get("flag") or "none")}


# ---- my analysis calls, graded like everything else
ALIAS = {"cavs": "cavaliers", "sixers": "76ers", "mavs": "mavericks", "wolves": "timberwolves", "pels": "pelicans",
         "nugs": "nuggets", "dubs": "warriors", "grizz": "grizzlies", "blazers": "blazers", "habs": "canadiens",
         "leafs": "leafs", "pens": "penguins", "bolts": "lightning", "caps": "capitals", "canes": "hurricanes",
         "avs": "avalanche", "jackets": "jackets", "preds": "predators", "sens": "senators", "isles": "islanders",
         "hawks": "hawks", "niners": "49ers", "pats": "patriots", "bucs": "buccaneers", "jags": "jaguars",
         "spurs": "spurs", "knicks": "knicks", "celts": "celtics", "wings": "wings", "yotes": "coyotes"}


def _toks(s):
    return [ALIAS.get(t, t) for t in re.findall(r"[a-z0-9']+", str(s).lower()) if len(t) >= 3]


def parse_call(con, txt, now=None):
    now = now or datetime.now(UTC)
    raw = txt.split(None, 1)[1] if len(txt.split(None, 1)) > 1 else ""
    low = " " + raw.lower() + " "
    conf = re.search(r"conf(?:idence)?\s*(\d+(?:\.\d+)?)", low)
    conf = float(conf.group(1)) if conf else None
    low2 = re.sub(r"conf(?:idence)?\s*\d+(?:\.\d+)?", " ", low)
    prices = re.findall(r"(?<![\d.+-])(\d{1,2}\.\d{2})(?![\d])", low2)
    if not prices:
        return None, "Add the decimal price, e.g. call Bears +3.5 1.84 conf 5"
    price = float(prices[-1])
    low3 = low2.replace(prices[-1], " ")
    evs = con.execute("""select event_id, sport, home, away, commence from events where commence>? and commence<?""",
                      (_iso(now - timedelta(hours=1)), _iso(now + timedelta(days=7)))).fetchall()
    words = set(_toks(low3))
    best, score = [], 0
    for e in evs:
        s = len(words & set(_toks(e["home"]))) + len(words & set(_toks(e["away"])))
        if s > score:
            best, score = [e], s
        elif s == score and s > 0:
            best.append(e)
    player, pev = None, None
    if not best or len(best) > 1:
        # props: find a player name among upcoming events
        cand = con.execute("""select distinct q.event_id, q.player from last_quote q join events e using(event_id)
                              where q.player<>'' and e.commence>? and e.commence<?""",
                           (_iso(now - timedelta(hours=1)), _iso(now + timedelta(days=3)))).fetchall()
        hits = [(r["event_id"], r["player"]) for r in cand
                if r["player"] and set(_toks(r["player"])) and set(_toks(r["player"])[-1:]) <= words
                and (not best or r["event_id"] in {b["event_id"] for b in best})]
        hits = sorted(set(hits), key=lambda h: -len(set(_toks(h[1])) & words))
        if hits and (len(hits) == 1 or len(set(_toks(hits[0][1])) & words) > len(set(_toks(hits[1][1])) & words)):
            pev, player = hits[0]
            best = [e for e in evs if e["event_id"] == pev]
    if len(best) != 1:
        return None, ("Couldn't tell which game. Include a team name, e.g. call Bears +3.5 1.84"
                      if not best else "That matches more than one game. Add the other team's name.")
    e = best[0]
    nums = re.findall(r"(?<![\d.])([+-]?\d{1,3}(?:\.\d)?)(?![\d.])", low3)
    line = float(nums[0]) if nums else None
    if player:
        mk = next((m for w, m in _WORDS_MK if w in low3), "player_points")
        if mk == "player_anytime_td":
            sel, line = "Yes", None
        else:
            sel = "Under" if " under" in low3 or " u " in low3 else "Over"
        return {"sport": e["sport"], "event_id": e["event_id"], "game": f"{e['away']} @ {e['home']}", "commence": e["commence"],
                "market": mk, "selection": sel, "player": player, "line": line, "price": price, "conf": conf}, None
    if " over" in low3 or " under" in low3 or " o " in low3 or " u " in low3:
        sel = "Under" if (" under" in low3 or " u " in low3) else "Over"
        return {"sport": e["sport"], "event_id": e["event_id"], "game": f"{e['away']} @ {e['home']}", "commence": e["commence"],
                "market": "totals", "selection": sel, "player": "", "line": abs(line) if line is not None else None,
                "price": price, "conf": conf}, None
    hw, aw = set(_toks(e["home"])) & words, set(_toks(e["away"])) & words
    if bool(hw) == bool(aw):
        return None, "Name one team for a side, e.g. call Bears +3.5 1.84"
    team = e["home"] if hw else e["away"]
    if " ml" in low3 or "moneyline" in low3 or line is None:
        return {"sport": e["sport"], "event_id": e["event_id"], "game": f"{e['away']} @ {e['home']}", "commence": e["commence"],
                "market": "h2h", "selection": team, "player": "", "line": None, "price": price, "conf": conf}, None
    return {"sport": e["sport"], "event_id": e["event_id"], "game": f"{e['away']} @ {e['home']}", "commence": e["commence"],
            "market": "spreads", "selection": team, "player": "", "line": line, "price": price, "conf": conf}, None


def call_reply(con, txt, now=None):
    _ensure_learn(con)
    now = now or datetime.now(UTC)
    c, err = parse_call(con, txt, now)
    if err:
        return err
    fair, _l = _pin_at(con, c["event_id"], c["market"], c["selection"], c["player"], c["line"], _iso(now))
    con.execute("""insert into fix_calls(ts, raw, sport, event_id, game, commence, market, selection, player, line, price, conf, fair_call)
                   values(?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (_iso(now), txt[:300], c["sport"], c["event_id"], c["game"], c["commence"], c["market"], c["selection"],
                 c["player"], c["line"], c["price"], c["conf"], fair))
    con.commit()
    p = dict(c, outcome=c["selection"])
    f_txt = f" · Pinnacle fair now {fair:.1%}" if fair else " · no Pinnacle price at this line yet"
    return f"Logged call: {describe(p)} at {c['price']:.2f}" + (f", confidence {c['conf']:g}" if c["conf"] else "") + \
           f"\n{c['game']} · {_et(c['commence'])}{f_txt}"


def _grade_side(market, sel, line, home, away, hs, as_):
    if market == "h2h":
        if hs == as_:
            return "L"
        return "W" if (sel == home) == (hs > as_) else "L"
    if market == "totals":
        t = hs + as_
        d = (t - line) if sel == "Over" else (line - t)
    else:
        mg = (hs - as_) if sel == home else (as_ - hs)
        d = mg + line
    return "W" if d > 0 else "P" if d == 0 else "L"


def grade_calls(con):
    _ensure_learn(con)
    n = 0
    for c in con.execute("select * from fix_calls where result='pending'").fetchall():
        res = None
        if c["market"] in ("h2h", "spreads", "totals"):
            f = None
            try:
                f = con.execute("select home_score, away_score from final_scores where event_id=?", (c["event_id"],)).fetchone()
            except Exception:                                  # noqa: BLE001
                f = None
            if f is None:
                f = con.execute("""select home_score, away_score from bets where event_id=? and home_score is not null
                                   and away_score is not null limit 1""", (c["event_id"],)).fetchone()
            e = con.execute("select home, away from events where event_id=?", (c["event_id"],)).fetchone()
            if f is not None and e is not None and (c["line"] is not None or c["market"] == "h2h"):
                res = _grade_side(c["market"], c["selection"], c["line"], e["home"], e["away"],
                                  float(f["home_score"]), float(f["away_score"]))
        else:
            r = con.execute("""select result from bets where event_id=? and market=? and coalesce(player,'')=? and selection=?
                               and ((line is null and ? is null) or abs(line-?)<1e-9) and result in ('W','L','P','V')
                               order by id limit 1""",
                            (c["event_id"], c["market"], c["player"] or "", c["selection"], c["line"], c["line"] or 0)).fetchone()
            res = r["result"] if r else None
        if res:
            pnl = (c["price"] - 1) if res == "W" else -1.0 if res == "L" else 0.0
            con.execute("update fix_calls set result=?, pnl=? where id=?", (res, round(pnl, 4), c["id"]))
            n += 1
    con.commit()
    return n


def _record(rows, stake_key=None):
    w = sum(r["result"] == "W" for r in rows)
    l = sum(r["result"] == "L" for r in rows)
    u = sum(float(r["pnl"] or 0) for r in rows if r["result"] in ("W", "L", "P"))
    st = sum((float(r[stake_key]) if stake_key else 1.0) for r in rows if r["result"] in ("W", "L", "P"))
    roi = f"{u / st:+.1%}" if st else "n/a"
    sm = [float(r["sharp_move"]) for r in rows if r["sharp_move"] is not None]
    return f"{w}-{l} | {u:+.2f}u | ROI {roi} | sharp move {_sm_txt(sm)}"


def calls_text(con, days=None):
    _ensure_learn(con)
    q = "select * from fix_calls" + (" where ts>=?" if days else "")
    rows = [dict(r) for r in con.execute(q, ((_iso(datetime.now(UTC) - timedelta(days=days)),) if days else ()))]
    if not rows:
        return "No calls logged yet. Log one: call Bears +3.5 1.84 conf 5"
    done = [r for r in rows if r["result"] != "pending"]
    out = [f"CLAUDE CALLS ({'last ' + str(days) + ' days' if days else 'all time'}, flat 1u): {len(rows)} logged | {_record(done)}"]
    for lo, hi in ((1, 4), (5, 6), (7, 10)):
        g = [r for r in done if r["conf"] is not None and lo <= r["conf"] <= hi]
        if g:
            out.append(f"  confidence {lo}-{hi}: {_record(g)}")
    return "\n".join(out)


# ---- weekly learning report
def _snapshot_tiers(con):
    return {k: v["tier"] for k, v in gate_groups(con, force=True).items()}


def weekly_text(con, now=None):
    _ensure_learn(con)
    now = now or datetime.now(UTC)
    since = _iso(now - timedelta(days=7))
    L = [f"KRONOS WEEKLY LEARNING REPORT · week to {now.astimezone(ET).strftime('%a %b %-d')}"]
    try:
        prev = json.loads((con.execute("select v from meta where k='fix_weekly_tiers'").fetchone() or ["{}"])[0])
    except Exception:                                          # noqa: BLE001
        prev = {}
    cur = _snapshot_tiers(con)
    moves = [f"{k}: {prev.get(k, 'new')} -> {v}" for k, v in sorted(cur.items()) if prev and prev.get(k) != v
             and (v != "PAPER" or prev.get(k) not in (None, "PAPER"))]
    L.append("Market tiers: " + ("; ".join(moves) if moves else "no promotions or demotions this week"))
    plays = [dict(r) for r in con.execute("select * from fix_plays where ts>=? and result<>'pending'", (since,))]
    L.append(f"Plays this week: {len(plays)} graded | " + (_record(plays, 'stake') if plays else "none"))
    for dim in ("ev", "start", "market", "book", "side"):
        groups = {}
        for p in plays:
            try:
                rk = json.loads(p.get("reason") or "{}").get(dim, "n/a")
            except Exception:                                  # noqa: BLE001
                rk = "n/a"
            groups.setdefault(rk, []).append(p)
        if len(groups) > 1 or (groups and "n/a" not in groups):
            L.append(f" by {dim}: " + " · ".join(f"{k} {_record(v, 'stake').split(' | ')[0]} "
                                                 f"{sum(float(x['pnl'] or 0) for x in v):+.2f}u" for k, v in sorted(groups.items())))
    L.append("Sharp move by market (paper price edges; did Pinnacle move toward us before start?):")
    for k, a in sorted(sharp_by_group(con).items(), key=lambda kv: -len(kv[1]["sm"])):
        if len(a["sm"]) >= 10:
            L.append(f" {k}: {_sm_txt(a['sm'])}")
    hold = con.execute("select * from fix_holdout order by frozen_ts").fetchall()
    L.append("Signals in holdout: " + ("; ".join(f"{h['signal']} {h['status']} {h['n_hold'] or 0}/{HOLDOUT_N}"
                                                  + (f" (z {h['z_hold']:+.1f})" if h["z_hold"] is not None else "") for h in hold)
                                        if hold else "none yet"))
    L.append(calls_text(con, days=7).replace("\n", "\n "))
    return "\n".join(L)


def weekly_due(con, now=None):
    """Mondays from 9 AM ET, once."""
    now = now or datetime.now(UTC)
    t = now.astimezone(ET)
    if t.weekday() != 0 or t.hour < 9:
        return False
    k = t.strftime("%Y-%m-%d")
    r = con.execute("select v from meta where k='fix_weekly_last'").fetchone()
    if r and r[0] == k:
        return False
    _meta_set(con, "fix_weekly_last", k)
    return True


def send_weekly(con, now=None):
    txt = weekly_text(con, now)
    _meta_set(con, "fix_weekly_tiers", json.dumps(_snapshot_tiers(con)))
    con.commit()
    if TG is not None:
        try:
            TG(txt)
        except Exception:                                      # noqa: BLE001
            pass
    return txt


# ---- Telegram: adds `call`, `calls` and `learn` to the existing commands
def telegram_poll(get_con, tg_send):
    import requests
    ke = sys.modules["kronos_edge"]
    tok, chat = os.environ.get("TELEGRAM_BOT_TOKEN"), os.environ.get("TELEGRAM_CHAT_ID")
    if not tok or not chat:
        return
    c = get_con()
    try:
        off = int(ke._meta(c, "tg_offset") or 0)
    finally:
        c.close()
    while True:
        try:
            r = requests.get(f"https://api.telegram.org/bot{tok}/getUpdates", params={"timeout": 25, "offset": off + 1}, timeout=35)
            for u in r.json().get("result", []):
                off = max(off, u["update_id"])
                m = u.get("message") or {}
                if str((m.get("chat") or {}).get("id")) != str(chat):
                    continue
                txt = str(m.get("text") or "").strip()
                low = txt.lower()
                c = get_con()
                try:
                    if low.startswith(("boost", "/boost")):
                        reply = ke.boost_reply(c, txt)
                    elif low.startswith(("call ", "/call ")):
                        reply = call_reply(c, txt)
                    elif low in ("calls", "/calls"):
                        reply = calls_text(c)
                    elif low in ("learn", "/learn", "report", "/report"):
                        reply = weekly_text(c)
                    elif low in ("bets", "/bets", "plays", "/plays"):
                        reply = ke.bets_reply(c)
                    elif low in ("card", "/card"):
                        reply = "GAME CARD (play/sit)\n" + "\n".join(ke.card(c) or ["No games locked yet today."])
                    elif low in ("slip", "/slip", "probs", "/probs"):
                        kp = sys.modules.get("kronos_prob")
                        reply = kp.slip_text(c) if kp else "Probability track is off (PROB_TRACK=0)."
                    elif low in ("help", "/help", "/start"):
                        reply = ke.HELP
                    else:
                        reply = None
                    ke._meta(c, "tg_offset", str(off))
                    c.commit()
                finally:
                    c.close()
                if reply:
                    tg_send(reply)
        except Exception as e:                                 # noqa: BLE001
            print(f"[telegram poll] {e}", flush=True)
            time.sleep(15)


def _wrap_learn():
    ke = sys.modules["kronos_edge"]
    ke.telegram_poll = telegram_poll
    ke.HELP = ("KRONOS commands:\n• bets — plays right now (DraftKings/FanDuel, gated, with floor prices)\n"
               "• call <pick> <price> [conf N] — log a Claude call to be graded, e.g. call Bears +3.5 1.84 conf 5\n"
               "• calls — the Claude-call scorecard\n• learn — this week's learning report\n"
               "• boost <bet> <odds> — prices a boost against the sharp fair price\n• card — today's play/sit card\n"
               "• slip — probability board: highest-chance legs with a matchup edge\n• help — this list")
    return _wrap_holdout()


# ------------------------------------------------------------------ 9. feed block
def feed_block(con, now=None):
    now = now or datetime.now(UTC)
    _ensure_learn(con)
    L = ["", "", f"KRONOS FIX ({VERSION}: plays at DraftKings/FanDuel only, live-money gate, projection gate, alt/early paper, "
                 "news credit priority, learning-layer cleanup, signal audit):"]
    L.append("  patches: " + "; ".join(f"{k} {v}" for k, v in STATUS.items() if k != "last_build"))
    try:
        L.append("  " + plays_text(con, now).replace("\n", "\n  "))
        lb = STATUS.get("last_build")
        if lb:
            L.append(f"  last build {lb['ts']}: {lb['plays']} plays, {lb['paper_only']} paper-only edges, {lb['capped']} held by correlation caps")
        pr = con.execute("""select count(*) n, sum(result='W') w, sum(result='L') l, sum(result='P') p,
                                   round(sum(coalesce(pnl,0)),2) u, round(sum(case when result in ('W','L','P') then stake else 0 end),2) st,
                                   sum(result='pending') pend from fix_plays""").fetchone()
        if pr and pr["n"]:
            roi = f"{pr['u'] / pr['st']:+.1%}" if pr["st"] else "n/a"
            L.append(f"  PLAYS SCORECARD (every play sent): {pr['n']} plays | {pr['w'] or 0}-{pr['l'] or 0}-{pr['p'] or 0} | "
                     f"{pr['u'] or 0:+.2f}u | ROI {roi} | pending {pr['pend'] or 0}")
            L.append("  PLAYS SENT (last 3 days, newest first):")
            for q in con.execute("""select * from fix_plays where ts>=? order by ts desc limit 60""",
                                 (_iso(now - timedelta(days=3)),)).fetchall():
                q = dict(q)
                res = q["result"] or "pending"
                pnl = "" if q["pnl"] is None else f" {q['pnl']:+.2f}u"
                if q.get("sharp_move") is not None:
                    pnl += f" | sharp move {q['sharp_move']:+.1f}pp"
                elif q.get("line_move"):
                    pnl += f" | line moved {q['line_move']:+g} toward us"
                L.append(f"   {_et(q['commence'])} {q['game']} | {BOOKN.get(q['book'], q['book'])} · {describe(q)} | "
                         f"{q['price']:.2f} (floor {q['floor']:.2f}) | {q['stake']:g}u {q['tier']} | edge {q['ev']:+.1%} | {res}{pnl}")
        L.append(f"  LIVE-MONEY GATE (rules v2: LIVE = {LIVE_N}+ closed bets with a valid CLV on the current price version "
                 "and the 95% floor of mean CLV above 0; no pilot tier; everything else PAPER):")
        groups = gate_groups(con, force=True)
        order = {"LIVE": 0, "PAPER": 2}
        sbg = sharp_by_group(con)
        for k, gi in sorted(groups.items(), key=lambda kv: (order[kv[1]["tier"]], -kv[1]["n"])):
            if gi["n"] >= 5 or gi["tier"] != "PAPER":
                sm = (sbg.get(k) or {}).get("sm") or []
                L.append("   " + _group_line(k, gi) + (f" | sharp move {_sm_txt(sm)}" if sm else ""))
        L.append("  PROJECTION GATE (a projection may veto a BET only after beating the market's line over 100+ games):")
        for sp in ("NFL", "NBA", "NHL", "EPL", "UCL"):
            for mk in ("spreads", "totals"):
                ok, why = projection_gate(con, sp, mk)
                L.append(f"   {sp} {'margin' if mk == 'spreads' else 'total'}: {'ON' if ok else 'off'} · {why}")
        L.append("  SIGNAL AUDIT (each signal's high half vs low half, measured as wins beyond what the price expected; "
                 "|z| >= 2 is a real effect; NFL props model rows excluded):")
        L.extend(signal_audit(con)[:30])
        L.append("  LEARNING LOOP (fix-v1.2): sharp move = Pinnacle's no-vig price at start minus at flag time, on our side; "
                 "it confirms an edge in ~100-200 bets where results need ~1,600.")
        hold = con.execute("select * from fix_holdout order by frozen_ts").fetchall()
        L.append("   signal holdout (found on old bets, must repeat on the next " + str(HOLDOUT_N) + " new ones): "
                 + ("; ".join(f"{h['signal']} {h['status']} {h['n_hold'] or 0}/{HOLDOUT_N}"
                              + (f" z {h['z_hold']:+.1f}" if h["z_hold"] is not None else f" (found z {h['z_disc'] or 0:+.1f})")
                              for h in hold) if hold else "none frozen yet"))
        L.append("   " + calls_text(con).replace("\n", "\n   "))
        L.append("   " + weekly_text(con, now).replace("\n", "\n   "))
        for kind in ("alt", "early"):
            r = con.execute(f"""select count(*) n, sum(result='W') w, sum(result='L') l,
                                       sum(case when result='W' then price-1 when result='L' then -1 else 0 end) u
                                from bets where evidence_kind=?""", (kind,)).fetchone()
            if r and r["n"]:
                L.append(f"  {kind} (paper only, flat 1u): {r['n']} picks | {r['w'] or 0}-{r['l'] or 0} | {r['u'] or 0:+.2f}u"
                         + (" | CLV not measured (no same-rung close)" if kind == "alt" else ""))
        e = con.execute("select v from meta where k='fix_ledger_error'").fetchone()
        if e:
            L.append(f"  last ledger-gate error: {e[0]}")
    except Exception as ex:                                    # noqa: BLE001
        L.append(f"  fix report unavailable ({str(ex)[:160]})")
    return "\n".join(L) + "\n"
'''


try:
    jerry_reason = _register("jerry_reason", _REASON_SRC)
    jerry_grade = _register("jerry_grade", _GRADE_SRC)
    jerry_feeds = _register("jerry_feeds", _FEEDS_SRC)
    jerry_nba = _register("jerry_nba", _NBA_SRC)
    jerry_splits = _register("jerry_splits", _SPLITS_SRC)
    jerry_signals = _register("jerry_signals", _SIGNALS_SRC)
    kronos_drops = _register("kronos_drops", _DROPS_SRC)
    print(f"[boot] KRONOS dropping odds installed: {kronos_drops.install(jerry_reason, jerry_signals)}", flush=True)
    kronos_soccer = _register("kronos_soccer", _SOCCER_SRC)
    kronos_ledger = _register("kronos_ledger", _LEDGER_SRC)
    kronos_ledger.install(jerry_signals)
    kronos_master = _register("kronos_master", _MASTER_SRC)
    kronos_edge = _register("kronos_edge", _EDGE_SRC)
    kronos_checklist = _register("kronos_checklist", _CHECK_SRC)
    kronos_checklist.install(jerry_signals)
    kronos_master.install(jerry_signals)
    # finalize last, after every module has added its signals (2026-11-01: running it before kronos_master.install
    # let out_total and rest_min back in)
    print(f"[boot] duplicate signals removed: {kronos_master.finalize_signals(jerry_signals)} -> {len(jerry_signals.SIGNALS)} signals", flush=True)
    # audit batch (2026-11-03): installed last, after every module it patches is registered
    kronos_fix = _register("kronos_fix", _FIX_SRC)
    print(f"[boot] {kronos_fix.VERSION}: {kronos_fix.install()}", flush=True)
    try:
        _vc = sqlite3.connect(os.path.join(os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db"), timeout=60)
        _n = _vc.execute("""update bets set result='V', pnl=0, graded_ts=?, note=coalesce(note,'') ||
                            ' | withdrawn: normal-model artifact, replaced by empirical NFL pricing 2026-11-01'
                            where evidence_kind='alt' and result='pending' and note like '%normal model%'""",
                         (datetime.now(UTC).isoformat(timespec="seconds"),)).rowcount
        _vc.commit(); _vc.close()
        print(f"[boot] withdrew {_n} alt-line picks priced with the old normal model", flush=True)
    except Exception as _e:                                     # noqa: BLE001
        print(f"[boot] alt withdrawal skipped: {_e}", flush=True)
    # soccer error bands for Jerry's spin (goals): typical miss on margin / total per match
    jerry_reason.SPORT_MAE.update({("EPL", "margin"): 1.3, ("EPL", "total"): 1.4,
                                   ("UCL", "margin"): 1.4, ("UCL", "total"): 1.5})
    try:
        _rc = sqlite3.connect(os.path.join(os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db"), timeout=60)
        _fix = []
        for _id, _c, _g in _rc.execute("""select id, commence, graded_ts from bets where sport='NFL' and market like 'player_%'
                                          and result='V' and graded_ts is not null""").fetchall():
            try:
                _ct = datetime.fromisoformat(str(_c).replace("Z", "+00:00")); _ct = _ct if _ct.tzinfo else _ct.replace(tzinfo=UTC)
                _gt = datetime.fromisoformat(str(_g).replace("Z", "+00:00")); _gt = _gt if _gt.tzinfo else _gt.replace(tzinfo=UTC)
                if _gt < _ct + timedelta(hours=3):
                    _fix.append(_id)
            except Exception:                                   # noqa: BLE001
                pass
        for _id in _fix:
            _rc.execute("""update bets set result='pending', pnl=null, graded_ts=null,
                           note=replace(note, ' | settled', ' | unvoided') where id=?""", (_id,))
        _rc.execute("create table if not exists meta(k text primary key, v text)")
        # props from earlier weeks that went back to pending need their week re-run by the backfill
        if _fix or not _rc.execute("select 1 from meta where k='nfl_false_void_rerun'").fetchone():
            _rc.execute("delete from meta where k like 'backfill_props_%'")
            _rc.execute("insert or replace into meta(k,v) values('nfl_false_void_rerun', ?)", (datetime.now(UTC).isoformat(timespec='seconds'),))
        _rc.execute("insert or replace into meta(k,v) values(?,?)", ("nfl_false_void_repair",
                    f"{datetime.now(UTC).isoformat(timespec='seconds')} reset {len(_fix)} props voided before their game ended"))
        _rc.commit(); _rc.close()
        print(f"[boot] NFL false-void repair: {len(_fix)} props back to pending", flush=True)
    except Exception as _e:                                     # noqa: BLE001
        print(f"[boot] NFL false-void repair skipped: {_e}", flush=True)
    print(f"[boot] KRONOS soccer model + prediction ledger + master engine registered ({len(jerry_signals.SIGNALS)} signals)", flush=True)
    print("[boot] KRONOS: reasoning + grading + feeds + nba + splits + signals modules registered", flush=True)
except Exception:
    traceback.print_exc()
    print("[boot] WARNING reasoning/grading modules failed to load", flush=True)


def backfill_props(db_path, weeks=8):
    """Grade the player props the old grader could never settle.

    Runs once per week-number on start-up, so no manual backfill step is needed.
    Anything whose name will not resolve is quarantined and counted, never
    silently dropped.
    """
    import jerry_grade as _jg
    con = sqlite3.connect(db_path, timeout=60); con.row_factory = sqlite3.Row
    out = []
    try:
        now = datetime.now(UTC)
        season, week = _desk_season_week(now)
        if not con.execute("select v from meta where k='props_week_repair'").fetchone():
            fixed = _jg.repair_misgraded_props(con, now.isoformat(timespec="seconds"))
            con.execute("insert or replace into meta(k,v) values(?,?)",
                        ("props_week_repair", f"{now.isoformat(timespec='seconds')} reset {fixed}"))
            con.execute("delete from meta where k like 'backfill_props_%'")
            con.commit()
            print(f"[boot] reset {fixed} props mis-graded without a week filter", flush=True)
        for w in range(max(1, week - weeks + 1), week + 1):
            key = f"backfill_props_{season}_{w}"
            seen = con.execute("select v from meta where k=?", (key,)).fetchone()
            if seen and w != week:          # always re-run the current week
                continue
            try:
                rep = _jg.grade_nfl_props(con, season, w, now.isoformat(timespec="seconds"))
            except Exception as e:          # noqa: BLE001
                rep = {"error": str(e)[:160]}
            out.append({"week": w, **rep})
            con.execute("insert or replace into meta(k,v) values(?,?)", (key, json.dumps(rep)[:400]))
        con.commit()
    finally:
        con.close()
    return out


def _desk_season_week(now):
    y = now.year if now.month >= 3 else now.year - 1
    sept = datetime(y, 9, 1, tzinfo=UTC)
    labor = sept + timedelta(days=(7 - sept.weekday()) % 7)
    kickoff = labor + timedelta(days=3)
    return y, max(1, min(22, ((now - kickoff).days // 7) + 1))



# ---------- jerry.py's schedule URL 404s (nflverse retired that release asset).
# _cached_csv has no fallback, so a failed refresh raises and the NFL model runs
# on whatever stale copy is already cached. Wrap it with alternates.
_JM_FALLBACKS = {
    "schedules/games.csv": [
        "https://raw.githubusercontent.com/nflverse/nfldata/master/data/games.csv",
        "https://github.com/nflverse/nflverse-data/releases/download/schedules/games.csv",
    ],
}

def _install_nflverse_fallbacks():
    import jerry as _JM
    if getattr(_JM, "_fallbacks_installed", False):
        return
    _orig = _JM._cached_csv

    def _cached_csv(url, name, refresh=False):
        try:
            return _orig(url, name, refresh)
        except Exception as first:
            alts = []
            for key, urls in _JM_FALLBACKS.items():
                if url.endswith(key):
                    alts = [u for u in urls if u != url]
            for alt in alts:
                try:
                    df = _orig(alt, name, refresh)
                    print(f"[boot] nflverse fallback used for {name}: {alt}", flush=True)
                    return df
                except Exception:
                    continue
            try:                      # last resort: whatever is already on disk
                p = _JM.CACHE / name
                if p.exists():
                    print(f"[boot] nflverse unreachable for {name}, using cached copy", flush=True)
                    return _JM.pd.read_csv(p, low_memory=False)
            except Exception:
                pass
            raise first

    _JM._cached_csv = _cached_csv
    _JM._fallbacks_installed = True
    print("[boot] nflverse URL fallbacks installed", flush=True)

try:
    _install_nflverse_fallbacks()
except Exception:
    traceback.print_exc()

# ---------- hook into the desk and start it
def _import_live():
    """jerry.py creates its cache folder at import time; make any missing data folders first."""
    for _ in range(5):
        try:
            import jerry_live
            return jerry_live
        except FileNotFoundError as e:
            if not e.filename:
                raise
            os.makedirs(e.filename, exist_ok=True)
    import jerry_live
    return jerry_live

try:
    L = _import_live()
except Exception:
    traceback.print_exc()
    L = None

def recompute_clv_once(db_path):
    """One-time repair (2026-10-26): every stored clv_pp was inflated ~1pp because the bet
    price was de-vigged. Recompute all rows with the fixed formula and a two-sided close."""
    import jerry_reason as _jr
    c = sqlite3.connect(db_path, timeout=60); c.row_factory = sqlite3.Row
    try:
        if c.execute("select 1 from meta where k='clv_fix_2026_10_26'").fetchone():
            return "already done"
        rows = c.execute("""select id, event_id, market, selection, player, line, price, commence, close_book,
                            close_line, close_price, comp_json from bets where close_price is not null""").fetchall()
        n = 0
        for b in rows:
            fair = None
            try:
                ol = (-b["close_line"] if (b["market"] == "spreads" and b["close_line"] is not None) else b["close_line"])
                r = c.execute("""select price from ticks where event_id=? and market=? and player=? and book=? and outcome<>?
                                 and line is ? and ts<=? order by ts desc limit 1""",
                              (b["event_id"], b["market"], b["player"] or "", b["close_book"], b["selection"], ol,
                               b["commence"])).fetchone()
                if r and r["price"]:
                    fair = _jr.fair_two_way_power(float(b["close_price"]), float(r["price"]))
            except Exception:
                fair = None
            try:
                comp = json.loads(b["comp_json"] or "{}")
            except Exception:
                comp = {}
            v = _jr.clv_pp(b["line"], b["price"], b["close_line"], b["close_price"], b["market"], b["selection"],
                           sd=comp.get("sd"), mu=comp.get("mu"), close_fair=fair)
            c.execute("update bets set clv_pp=? where id=?", (v, b["id"])); n += 1
        c.execute("insert or replace into meta(k,v) values('clv_fix_2026_10_26', ?)", (f"{datetime.now(UTC).isoformat()} {n} rows",))
        c.commit()
        return f"{n} rows recomputed"
    finally:
        c.close()


def recompute_clv_v2(db_path):
    """One-time repair (rules v2, 2026-11-10). Re-derive every stored CLV under the valid-close rule:
    the close must be a sharp book's price from a close pull taken 10+ minutes after the bet, and a
    prop whose line moved has no CLV until per-market slopes exist. Invalid rows keep their close
    fields but get clv_pp = NULL and clv_valid = 0, so they stop counting toward the gate."""
    import jerry_reason as _jr
    SHARPS = ("pinnacle", "lowvig", "betonlineag", "betfair_ex_eu", "matchbook", "smarkets")
    c = sqlite3.connect(db_path, timeout=60); c.row_factory = sqlite3.Row
    try:
        c.execute("pragma busy_timeout=60000")
        if c.execute("select 1 from meta where k='clv_fix_2026_11_10'").fetchone():
            return "already done"
        if "clv_valid" not in {r[1] for r in c.execute("pragma table_info(bets)")}:
            c.execute("alter table bets add column clv_valid int")
        rows = c.execute("""select id, event_id, market, selection, player, line, price, commence, placed_ts, close_book,
                            close_line, close_price, comp_json from bets where close_price is not null""").fetchall()
        n = ok = 0
        for b in rows:
            n += 1
            v = None
            try:
                t = c.execute("""select max(ts) from ticks where event_id=? and market=? and outcome=? and player=? and book=?
                                 and is_close=1 and price=? and line is ? and ts<=?""",
                              (b["event_id"], b["market"], b["selection"], b["player"] or "", b["close_book"],
                               b["close_price"], b["close_line"], b["commence"])).fetchone()[0]
                valid = bool(t) and b["close_book"] in SHARPS and b["placed_ts"] and \
                    datetime.fromisoformat(str(t).replace("Z", "+00:00")) >= \
                    datetime.fromisoformat(str(b["placed_ts"]).replace("Z", "+00:00")) + timedelta(minutes=10)
                if valid:
                    fair = None
                    ol = (-b["close_line"] if (b["market"] == "spreads" and b["close_line"] is not None) else b["close_line"])
                    r = c.execute("""select price from ticks where event_id=? and market=? and player=? and book=? and outcome<>?
                                     and line is ? and ts<=? order by ts desc limit 1""",
                                  (b["event_id"], b["market"], b["player"] or "", b["close_book"], b["selection"], ol,
                                   b["commence"])).fetchone()
                    if r and r["price"]:
                        fair = _jr.fair_two_way_power(float(b["close_price"]), float(r["price"]))
                    try:
                        comp = json.loads(b["comp_json"] or "{}")
                    except Exception:                         # noqa: BLE001
                        comp = {}
                    v = _jr.clv_pp(b["line"], b["price"], b["close_line"], b["close_price"], b["market"], b["selection"],
                                   sd=comp.get("sd"), mu=comp.get("mu"), close_fair=fair)
            except Exception:                                 # noqa: BLE001
                v = None
            ok += v is not None
            c.execute("update bets set clv_pp=?, clv_valid=? where id=?", (v, int(v is not None), b["id"]))
        c.execute("insert or replace into meta(k,v) values('clv_fix_2026_11_10', ?)",
                  (f"{datetime.now(UTC).isoformat()} {n} rows checked, {ok} valid, {n - ok} blanked",))
        c.commit()
        return f"{n} rows checked, {ok} keep a valid CLV, {n - ok} blanked"
    finally:
        c.close()


_orig_refresh_all = L.refresh_all if L else None
def refresh_all(db_path, sports=None):
    try:
        print(f"[boot] CLV repair: {recompute_clv_once(db_path)}", flush=True)
    except Exception as e:   # noqa: BLE001
        print(f"[boot] CLV repair failed: {e}", flush=True)
    try:
        print(f"[boot] CLV v2 repair: {recompute_clv_v2(db_path)}", flush=True)
    except Exception as e:   # noqa: BLE001
        print(f"[boot] CLV v2 repair failed: {e}", flush=True)
    _spl = None
    try:
        import jerry_splits as _js
        _c = sqlite3.connect(db_path, timeout=60); _c.row_factory = sqlite3.Row; _c.execute('pragma busy_timeout=60000')
        try:
            _spl = _js.run(_c)
        finally:
            _c.close()
    except Exception as e:   # noqa: BLE001 - splits must never block a refresh
        _spl = f"error: {e}"
    res = _orig_refresh_all(db_path) if sports is None else _orig_refresh_all(db_path, sports=tuple(s for s in sports if s != "MLB"))
    res["SPLITS"] = _spl
    # learning layer: measured signal weights, calibration, autopsy, timing, contradictions,
    # plus soccer grading, DK public-betting-trends splits and nflverse snaps/injuries/matchups
    try:
        import jerry_signals as _jsig
        _c = sqlite3.connect(db_path, timeout=60); _c.row_factory = sqlite3.Row; _c.execute('pragma busy_timeout=60000')
        try:
            res["LEARN"] = _jsig.run(_c, datetime.now(UTC))
        finally:
            _c.close()
    except Exception as e:   # noqa: BLE001 - never block a refresh
        res["LEARN"] = f"error: {e}"
    if sports is None or "MLB" in sports:
        try:
            res["MLB"] = refresh_mlb(db_path)
            try:
                c = sqlite3.connect(db_path, timeout=60); c.execute("delete from meta where k='error_model_MLB'"); c.commit(); c.close()
            except Exception:
                pass
        except Exception as e:
            res["MLB"] = f"error: {e}"
            traceback.print_exc()
            try:
                c = sqlite3.connect(db_path, timeout=60)
                c.execute("insert or replace into meta(k,v) values(?,?)", ("error_model_MLB", f"{datetime.now(UTC).isoformat()} {e}"[:200]))
                c.commit(); c.close()
            except Exception:
                pass
    try:
        if hasattr(L, "health_check"):
            L.health_check(db_path, res)
    except Exception:
        traceback.print_exc()
    try:
        res["GRADE"] = backfill_props(db_path)
    except Exception as e:   # noqa: BLE001 - grading must never stop a refresh
        res["GRADE"] = f"error: {e}"
        traceback.print_exc()
    # NBA/NHL box scores: grade their props, fill the roster cache, store results
    try:
        import jerry_feeds as _jf
        _c = sqlite3.connect(db_path, timeout=60); _c.row_factory = sqlite3.Row; _c.execute('pragma busy_timeout=60000')
        try:
            res["FEEDS"] = _jf.run(_c, datetime.now(UTC))
        finally:
            _c.close()
    except Exception as e:   # noqa: BLE001
        res["FEEDS"] = f"error: {e}"
    # master engine: ESPN injury reports + recent schedules (rest / back-to-backs)
    try:
        import kronos_master as _km
        _c = sqlite3.connect(db_path, timeout=60); _c.row_factory = sqlite3.Row; _c.execute('pragma busy_timeout=60000')
        try:
            res["ROSTER"] = _km.refresh(_c, datetime.now(UTC))
        finally:
            _c.close()
    except Exception as e:   # noqa: BLE001
        res["ROSTER"] = f"error: {e}"
    # soccer model (EPL + UCL): ESPN data top-up, refit every 6h, model rows + spins + paper rows
    try:
        import kronos_soccer as _ks
        _c = sqlite3.connect(db_path, timeout=60); _c.row_factory = sqlite3.Row; _c.execute('pragma busy_timeout=60000')
        try:
            res["SOCCER"] = _ks.refresh(_c, datetime.now(UTC), L=L, jr=sys.modules.get("jerry_reason"))
        finally:
            _c.close()
    except Exception as e:   # noqa: BLE001 - never block a refresh
        res["SOCCER"] = f"error: {e}"
        traceback.print_exc()
    # NBA model, from the results the feed just stored
    try:
        import jerry_nba as _jn
        res["NBA"] = _jn.refresh(db_path)
    except Exception as e:   # noqa: BLE001
        res["NBA"] = f"error: {e}"
        traceback.print_exc()
    return res
if L:
    L.refresh_all = refresh_all
    try:
        L.MODEL_VERSIONS[("EPL", "model")] = "epl-soccer-v1-2026-11-01"
        L.MODEL_VERSIONS[("UCL", "model")] = "ucl-soccer-v1-2026-11-01"
    except Exception:
        pass
    print("[boot] fixes active: NHL icetime alias, MLB model, reasoning layer, prop grading", flush=True)
else:
    print("[boot] fixes NOT active, starting desk unchanged", flush=True)


# ---------- feed: push the desk summary to a public GitHub repo every 10 minutes, so Claude can read it fresh
import base64, html as _html, re, threading, time
FEED_REPO = os.environ.get("FEED_REPO", "choomah-gif/jerry-feed")
FEED_FILE = "summary.txt"
FEED_EVERY = 600

def _summary_text():
    port = os.environ.get("PORT", "8000")
    page = requests.get(f"http://127.0.0.1:{port}/", timeout=30).text
    for block in re.findall(r"<pre[^>]*>(.*?)</pre>", page, flags=re.S):
        txt = _html.unescape(re.sub(r"<[^>]+>", "", block))
        if "KRONOS DESK SUMMARY" in txt or "JERRY DESK SUMMARY" in txt:
            return txt
    raise RuntimeError("summary block not found on desk page")

def _put(path, txt, token, msg):
    api = f"https://api.github.com/repos/{FEED_REPO}/contents/{path}"
    h = {"Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json"}
    cur = requests.get(api, headers=h, timeout=20)
    sha = cur.json().get("sha") if cur.status_code == 200 else None
    body = {"message": msg, "content": base64.b64encode(txt.encode()).decode()}
    if sha:
        body["sha"] = sha
    requests.put(api, headers=h, json=body, timeout=30).raise_for_status()

def push_source():
    token = os.environ.get("FEED_TOKEN")
    if not token:
        return "no FEED_TOKEN set"
    here = os.path.dirname(os.path.abspath(__file__))
    done = []
    for f in ("jerry.py", "jerry_live.py", "jerry_desk.py", "boot.py", "JERRY_PROMPT.md", "JERRY PROMPT.md"):
        fp = os.path.join(here, f)
        if os.path.exists(fp):
            _put(f"src/{f}", open(fp, encoding="utf-8").read(), token, f"source {f}")
            done.append(f)
    return f"source published: {done}"


def _quarantine_block():
    """Append the unresolved player names to the pushed summary.

    Quarantined rows are unsettled, not wrong — but they are invisible unless the
    names are published, and invisible is how the ledger got stuck the first time.
    """
    try:
        db = os.path.join(os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db")
        con = sqlite3.connect(db, timeout=30); con.row_factory = sqlite3.Row
        rows = [dict(r) for r in con.execute(
            """select player, market, reason, count(*) n from grade_quarantine
                group by player, market, reason order by n desc limit 60""")]
        con.close()
    except Exception as e:   # noqa: BLE001
        return f"\n\nQUARANTINE: unavailable ({e})\n"
    if not rows:
        return "\n\nQUARANTINE: none\n"
    out = ["", "", f"QUARANTINE ({len(rows)} unresolved player/market pairs; these bets are unsettled, not lost):"]
    for r in rows:
        out.append(f"  {r['player']} | {r['market']} | {r['reason']}" + (f" x{r['n']}" if r["n"] > 1 else ""))
    return "\n".join(out) + "\n"



# ================================================================= every-game signal check (2026-10-29)
# Owner's rule: the 19 KRONOS signals run on EVERY tracked game, not only on price edges.
# Before this, jerry_signals.capture() ran only inside the price-edge scan, so game sides and model
# calls carried no signals, the learning layer had nothing to learn from ("graded rows with signals: 0"),
# and the feed showed no per-game metrics. This block:
#   1. computes all 19 signals for both sides of every game line (moneyline, spread, total) on every
#      tracked game starting in the next 36 hours, at every feed push (10 min);
#   2. stores the latest values in game_signals, and freezes a pick-time copy 90 minutes before start;
#   3. back-fills signals onto every pending paper bet that has none, so the learning layer can grade them;
#   4. publishes the whole check in the feed as GAME SIGNALS, with KRONOS's projection, the de-vigged
#      fair price, the best Connecticut price, the sharp/public read and the contradiction check.
# Reporting and data capture only: no pick, price, stake or model weight is changed here.
GS_HORIZON_H = 36
GS_FREEZE_MIN = 90
GS_FAIR_BOOKS = ("pinnacle", "lowvig", "betonlineag")
GS_SD = {("NFL", "margin"): 13.0, ("NFL", "total"): 13.5, ("NBA", "margin"): 12.0, ("NBA", "total"): 17.0}


def _gs_imp(p):
    try:
        p = float(p)
        return 1.0 / p if p > 1 else None
    except (TypeError, ValueError):
        return None


def _gs_power_fair(prices):
    """Power de-vig across all outcomes of one market. Returns list of fair probs or None."""
    imps = [_gs_imp(p) for p in prices]
    if not imps or any(i is None for i in imps):
        return None
    lo, hi = 0.5, 3.0
    for _ in range(80):
        k = (lo + hi) / 2
        s = sum(i ** k for i in imps)
        if s > 1:
            lo = k
        else:
            hi = k
    k = (lo + hi) / 2
    return [i ** k for i in imps]


def _gs_ncdf(x):
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))


def _gs_poisson_pmf(lam, k):
    return math.exp(-lam) * lam ** k / math.factorial(k)


def _gs_sim_p(sport, market, outcome, line, home, nums):
    """Probability of this outcome from KRONOS's own projected score.
    NHL: independent Poisson goals (ties go to OT/shootout as a coin flip for the moneyline).
    NFL/NBA: normal around KRONOS's margin and total (approximation; NFL's own cover % uses the
    empirical key-number distribution inside the model)."""
    if not nums or nums["home_pts"] is None or nums["away_pts"] is None:
        return None
    hp, ap = float(nums["home_pts"]), float(nums["away_pts"])
    is_home = outcome == home
    if sport == "NHL":
        ph = [_gs_poisson_pmf(hp, k) for k in range(16)]
        pa = [_gs_poisson_pmf(ap, k) for k in range(16)]
        def p_margin(cond):
            return sum(ph[i] * pa[j] for i in range(16) for j in range(16) if cond(i - j, i + j))
        if market == "h2h":
            ph_win = p_margin(lambda m, t: m > 0) + 0.5 * p_margin(lambda m, t: m == 0)
            return ph_win if is_home else 1 - ph_win
        if market == "totals" and line is not None:
            over = p_margin(lambda m, t: t > float(line))
            return over if outcome == "Over" else p_margin(lambda m, t: t < float(line))
        if market == "spreads" and line is not None:
            L = float(line)
            return p_margin((lambda m, t: m + L > 0) if is_home else (lambda m, t: -m + L > 0))
        return None
    sdm, sdt = GS_SD.get((sport, "margin")), GS_SD.get((sport, "total"))
    if not sdm:
        return None
    m = hp - ap
    if market == "h2h":
        p = 1 - _gs_ncdf((0 - m) / sdm)
        return p if is_home else 1 - p
    if market == "spreads" and line is not None:
        L = float(line)
        p = 1 - _gs_ncdf((-L - m) / sdm) if is_home else _gs_ncdf((L - m) / sdm)
        return p
    if market == "totals" and line is not None:
        p_over = 1 - _gs_ncdf((float(line) - (hp + ap)) / sdt)
        return p_over if outcome == "Over" else 1 - p_over
    return None


def _gs_ensure(con):
    con.execute("""create table if not exists game_signals(event_id text, market text, outcome text, line real,
                   price real, fair real, best_book text, best_price real, model_prob real, sim_p real,
                   sharp text, signals text, ts text, primary key(event_id, market, outcome))""")
    con.execute("""create table if not exists game_signals_pick(event_id text, market text, outcome text, line real,
                   price real, fair real, best_book text, best_price real, model_prob real, sim_p real,
                   sharp text, signals text, ts text, primary key(event_id, market, outcome))""")
    cols = {r[1] for r in con.execute("pragma table_info(bets)")}
    if "signals" not in cols:
        con.execute("alter table bets add column signals text")


def _gs_fmt(k, v):
    if v is None:
        return f"{k} n/a"
    if k in ("drop_pct", "edge"):
        return f"{k} {v * 100:+.1f}%"
    if k in ("proj_p", "sim_p"):
        return f"{k} {v * 100:.1f}%"
    if k in ("shade_pp", "dk_gap"):
        return f"{k} {v:+.1f}"
    if isinstance(v, float):
        return f"{k} {v:+.2f}" if k in ("steam", "tape_cents") else f"{k} {v:g}"
    return f"{k} {v}"


def game_signals(db_path=None, now=None):
    """Compute, store and render the 19-signal check for every tracked game. Returns feed text."""
    import jerry_signals as _js
    import jerry_reason as _jr
    now = now or datetime.now(UTC)
    db_path = db_path or os.path.join(os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db")
    con = sqlite3.connect(db_path, timeout=60); con.row_factory = sqlite3.Row
    out, n_sides, n_backfill, errors = [], 0, 0, []
    try:
        _gs_ensure(con)
        model = None
        try:
            model = _js.load_model(con)
        except Exception:                                             # noqa: BLE001
            model = None
        live_w = {k: v for k, v in ((model or {}).get("weights") or {}).items() if v}
        hi = (now + timedelta(hours=GS_HORIZON_H)).isoformat(timespec="seconds")
        lo = now.isoformat(timespec="seconds")
        evs = [dict(r) for r in con.execute("""select * from events where commence>? and commence<?
                                                order by commence, sport""", (lo, hi))]
        try:
            contra = json.loads(con.execute("select v from meta where k='contradictions'").fetchone()[0] or "[]")
        except Exception:                                             # noqa: BLE001
            contra = []
        for ev in evs:
            eid, sport = ev["event_id"], ev["sport"]
            nums = con.execute("select * from jerry_numbers where event_id=?", (eid,)).fetchone()
            game_lines = []
            hours = None
            try:
                hours = (datetime.fromisoformat(ev["commence"].replace("Z", "+00:00")) - now).total_seconds() / 3600
            except Exception:                                         # noqa: BLE001
                pass
            for market in ("h2h", "spreads", "totals"):
                ref = None
                for bk in GS_FAIR_BOOKS:
                    q = [dict(r) for r in con.execute("""select outcome, line, price from last_quote where event_id=? and book=?
                                                         and market=? and coalesce(player,'')='' order by outcome""",
                                                      (eid, bk, market))]
                    if len(q) >= 2:
                        ref = (bk, q)
                        break
                if not ref:
                    continue
                bk, q = ref
                fairs = _gs_power_fair([r["price"] for r in q])
                if not fairs:
                    continue
                n_books = con.execute("""select count(distinct book) from last_quote where event_id=? and market=?
                                         and coalesce(player,'')=''""", (eid, market)).fetchone()[0]
                for r, fair in zip(q, fairs):
                    outcome, line, price = r["outcome"], r["line"], r["price"]
                    best = con.execute(f"""select book, price from last_quote where event_id=? and market=? and outcome=?
                                           and coalesce(player,'')='' and coalesce(line,-999)=coalesce(?,-999)
                                           and book in ({",".join("?" * len(BET_BOOKS_GS))}) order by price desc limit 1""",
                                       (eid, market, outcome, line, *BET_BOOKS_GS)).fetchone()
                    mp = con.execute("""select model_prob, call from model_probs where event_id=? and market=? and outcome=?
                                        and coalesce(player,'')=''""", (eid, market, outcome)).fetchone()
                    model_prob = mp["model_prob"] if mp else None
                    if model_prob is None and market == "h2h" and nums is not None and nums["p_home"] is not None:
                        model_prob = nums["p_home"] if outcome == ev["home"] else (1 - nums["p_home"] if len(q) == 2 else None)
                    sim_p = None
                    try:
                        sim_p = _gs_sim_p(sport, market, outcome, line, ev["home"], nums)
                    except Exception:                                 # noqa: BLE001
                        sim_p = None
                    extra = {"n_books": n_books, "sim_p": round(sim_p, 4) if sim_p is not None else None}
                    try:
                        extra["sig"] = _jr.sharp_signal(con, eid, market, outcome, "")
                    except Exception as e:                            # noqa: BLE001
                        extra["sig"] = {}
                        errors.append(f"sharp {str(e)[:60]}")
                    if model_prob is not None:
                        extra["pc"] = {"p_side": round(float(model_prob), 4)}
                    if sport == "NFL":
                        try:
                            extra["weather"] = _js.weather_for(con, eid, ev["home"], ev["commence"], now)
                        except Exception:                             # noqa: BLE001
                            extra["weather"] = {}
                    try:
                        # edge is measured at the best price you can actually bet (CT books), else the sharp price
                        s = _js.capture(con, ev, market, outcome, "", line, (best["price"] if best else price), fair, extra)
                    except Exception as e:                            # noqa: BLE001
                        errors.append(f"capture {str(e)[:60]}")
                        continue
                    s["hours"] = round(hours, 2) if hours is not None else s.get("hours")
                    adj = None
                    if live_w:
                        try:
                            adj = _js.adjust(fair, s, model)
                        except Exception:                             # noqa: BLE001
                            adj = None
                    verdict = (extra.get("sig") or {}).get("verdict", "neutral")
                    row = (eid, market, outcome, line, price, round(fair, 4), best["book"] if best else None,
                           best["price"] if best else None, model_prob, sim_p, verdict, json.dumps(s),
                           now.isoformat(timespec="seconds"))
                    con.execute("insert or replace into game_signals values(?,?,?,?,?,?,?,?,?,?,?,?,?)", row)
                    if hours is not None and hours * 60 <= GS_FREEZE_MIN and not con.execute(
                            "select 1 from game_signals_pick where event_id=? and market=? and outcome=?",
                            (eid, market, outcome)).fetchone():
                        con.execute("insert into game_signals_pick values(?,?,?,?,?,?,?,?,?,?,?,?,?)", row)
                    n_sides += 1
                    game_lines.append((market, outcome, line, price, fair, best, model_prob, sim_p, verdict, s, adj,
                                       mp["call"] if mp else None))
            if not game_lines:
                continue
            head = f"{sport} {ev['commence'][:16]}Z {ev['away']} @ {ev['home']}"
            if nums is not None and nums["home_pts"] is not None:
                head += (f" | KRONOS {ev['away']} {float(nums['away_pts']):.1f} @ {ev['home']} {float(nums['home_pts']):.1f}"
                         + (f" | market margin {nums['mkt_margin']:+.1f} total {nums['mkt_total']:.1f}"
                            if nums["mkt_margin"] is not None and nums["mkt_total"] is not None else ""))
            else:
                head += " | KRONOS: no projection for this game"
            out.append(head)
            for (market, outcome, line, price, fair, best, model_prob, sim_p, verdict, s, adj, call) in game_lines:
                ln = f" {line:+g}" if (market == "spreads" and line is not None) else (f" {line:g}" if line is not None else "")
                bp = f"{best['book']} {best['price']:g} (EV {(best['price'] * fair - 1) * 100:+.1f}%)" if best else "no CT price"
                mtxt = f"KRONOS {model_prob * 100:.1f}%" if model_prob is not None else "KRONOS n/a"
                if call:
                    mtxt += f" [{call}]"
                parts = [f"  {market} {outcome}{ln} | sharp book {price:g} fair {fair * 100:.1f}% | {mtxt} | "
                         f"sim (raw projection) {sim_p * 100:.1f}%" if sim_p is not None else
                         f"  {market} {outcome}{ln} | sharp book {price:g} fair {fair * 100:.1f}% | {mtxt} | sim n/a"]
                parts.append(f"best CT {bp} | money [{verdict.upper()}]")
                if adj is not None and abs(adj - fair) > 1e-6:
                    parts.append(f"LEARNED {(adj - fair) * 100:+.1f}pp")
                out.append(" | ".join(parts))
                out.append("      signals: " + ", ".join(_gs_fmt(k, s.get(k)) for k in _js.SIGNALS))
            g = f"{ev['away']} @ {ev['home']}"
            hits = [c for c in contra if c.startswith(g) or g in c]
            out.append("      contradiction check: " + ("; ".join(hits) if hits else "clear"))
        # signals onto every pending paper bet that has none (the learning layer grades these)
        cols = {r[1] for r in con.execute("pragma table_info(bets)")}
        fair_col = "fair_prob" if "fair_prob" in cols else None
        for b in con.execute(f"""select b.id, b.event_id, b.market, b.selection, b.player, b.line, b.price, b.model_prob
                                 {', b.' + fair_col if fair_col else ''}
                                 from bets b join events e on e.event_id=b.event_id
                                 where b.paper=1 and b.result='pending' and b.signals is null and e.commence>?""",
                             (lo,)).fetchall():
            ev = dict(con.execute("select * from events where event_id=?", (b["event_id"],)).fetchone())
            f = (b[fair_col] if fair_col else None) or b["model_prob"]
            extra = {}
            try:
                extra["sig"] = _jr.sharp_signal(con, b["event_id"], b["market"], b["selection"], b["player"] or "")
            except Exception:                                         # noqa: BLE001
                extra["sig"] = {}
            if b["model_prob"] is not None:
                extra["pc"] = {"p_side": b["model_prob"]}
            try:
                s = _js.capture(con, ev, b["market"], b["selection"], b["player"] or "", b["line"], b["price"], f, extra)
                con.execute("update bets set signals=? where id=?", (json.dumps(s), b["id"]))
                n_backfill += 1
            except Exception as e:                                    # noqa: BLE001
                errors.append(f"backfill {str(e)[:60]}")
        con.commit()
    finally:
        con.close()
    hdr = ["", "", f"GAME SIGNALS (all {len(_js.SIGNALS)} KRONOS signals on both sides of every game line, every tracked game in the next "
           f"{GS_HORIZON_H}h; {n_sides} sides; computed {now.isoformat(timespec='seconds')}; signals still at weight 0 "
           f"until graduated, so they inform but do not move prices; pick-time copy frozen {GS_FREEZE_MIN} min before start; "
           f"{n_backfill} pending paper bets given signals this pass" + (f"; errors: {'; '.join(errors[:3])}" if errors else "") + "):"]
    return "\n".join(hdr + out) + "\n"


BET_BOOKS_GS = ("draftkings", "fanduel", "fanatics")


def _game_signals_block():
    try:
        return game_signals()
    except Exception as e:                                            # noqa: BLE001
        return f"\n\nGAME SIGNALS: unavailable ({str(e)[:200]})\n"


def push_feed():
    token = os.environ.get("FEED_TOKEN")
    if not token:
        return "no FEED_TOKEN set"
    txt = _summary_text() + _edge_block() + _checklist_block() + _ledger_block() + _master_block() + _dropping_block() + _game_signals_block() + _quarantine_block()
    api = f"https://api.github.com/repos/{FEED_REPO}/contents/{FEED_FILE}"
    h = {"Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json"}
    cur = requests.get(api, headers=h, timeout=20)
    sha = cur.json().get("sha") if cur.status_code == 200 else None
    body = {"message": f"summary {datetime.now(UTC).strftime('%Y-%m-%d %H:%M')}Z",
            "content": base64.b64encode(txt.encode()).decode()}
    if sha:
        body["sha"] = sha
    r = requests.put(api, headers=h, json=body, timeout=30)
    r.raise_for_status()
    return f"pushed {len(txt)} chars"

def _feed_loop():
    time.sleep(150)  # let the desk start and run its first model refresh
    try:
        print(f"[feed] {push_source()}", flush=True)
    except Exception as e:
        print(f"[feed] source publish failed: {e}", flush=True)
    while True:
        try:
            print(f"[feed] {push_feed()}", flush=True)
        except Exception as e:
            print(f"[feed] failed: {e}", flush=True)
        time.sleep(FEED_EVERY)

threading.Thread(target=_feed_loop, daemon=True).start()


# ---------- dropping odds (2026-10-31): feed block, desk page, Telegram alerts
DESK_URL = os.environ.get("DESK_URL", "https://jerrybot-production.up.railway.app").rstrip("/")
DROP_SCAN_SEC = int(os.environ.get("DROP_SCAN_SEC", "300"))


def _desk_db():
    return os.path.join(os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db")


def _drops_con():
    c = sqlite3.connect(_desk_db(), timeout=60); c.row_factory = sqlite3.Row
    try:
        c.execute("pragma busy_timeout=60000")
    except Exception:                                                 # noqa: BLE001
        pass
    return c


# WAL lets the desk keep reading while the new KRONOS jobs write (2026-11-01: 'database is locked').
try:
    _wc = sqlite3.connect(_desk_db(), timeout=60)
    print(f"[boot] desk.db journal mode: {_wc.execute('pragma journal_mode=WAL').fetchone()[0]}", flush=True)
    _wc.close()
except Exception as _e:                                               # noqa: BLE001
    print(f"[boot] WAL not set: {_e}", flush=True)


def _dropping_block():
    try:
        import kronos_drops as _kd
        c = _drops_con()
        try:
            return _kd.feed_block(c)
        finally:
            c.close()
    except Exception as e:                                            # noqa: BLE001
        return f"\n\nDROPPING ODDS: unavailable ({str(e)[:200]})\n"


# Every Telegram message now goes through one sender that checks Telegram's reply and records
# the result (the feed shows it). Steam alerts are off unless TELEGRAM_STEAM=1: one busy match
# logged 139 steam events today, which would bury the dropping-odds alerts.
if L is not None and hasattr(L, "telegram"):
    # Health checks (2026-11-01): only problems you need to act on reach Telegram, in plain English,
    # once per problem per 12h. Known, already-handled conditions stay in the feed only.
    _HEALTH_RULES = [
        # (pattern, alert?, plain-English text)
        ("not a mounted volume", True, "Storage problem: the desk's data folder isn't on a saved volume, so a redeploy would wipe it. Check the Railway volume is attached to /data."),
        ("model error", True, "A sport model crashed on its last run: {p}. KRONOS keeps logging market-model picks for that sport until it's fixed. Send me 'KRONOS check'."),
        ("goalie parser broken", True, "NHL goalie feed is broken, so every NHL total is a Sit until it's fixed. Send me 'KRONOS check'."),
        ("0 confirmed goalies", False, ""),
        ("goalie feed has not been read", False, ""),
        ("PAPER ONLY rows tagged Play", True, "A paper-only model produced a live Play call. Don't bet it. Send me 'KRONOS check'."),
        ("prices present but the model produced 0 rows", True, "{p}. The model ran but made no predictions. Send me 'KRONOS check'."),
        ("no prices on the board", False, ""),     # normal before lines are posted
        ("edge above", False, ""),                 # handled: the ledger caps big gaps at grade C
        ("DK splits: 0 rows", False, ""),
        ("database is locked", None, "The desk's database was busy {n} times in the last 24 hours. It recovers on its own; tell me if this keeps coming."),
    ]

    def _health_filter(text):
        lines = [l[2:].strip() for l in str(text).splitlines()[1:] if l.startswith("- ")]
        try:
            c = _drops_con()
        except Exception:                                             # noqa: BLE001
            return None
        out = []
        try:
            # health_check commits/closes before this callback. Keep this independent
            # metadata transaction short; it finishes before _tg sends any HTTP.
            c.execute("pragma busy_timeout=1000")
            now = datetime.now(UTC)
            for p in lines:
                rule = next((r for r in _HEALTH_RULES if r[0] in p), None)
                if rule is None:
                    alert, msg = True, f"{p}. Send me 'KRONOS check' if it repeats."
                else:
                    alert, msg = rule[1], rule[2]
                if alert is None:              # count it; alert only when it keeps happening
                    k = "tg_lock_seen"
                    seen = [t for t in json.loads((c.execute("select v from meta where k=?", (k,)).fetchone() or ["[]"])[0])
                            if datetime.fromisoformat(t) > now - timedelta(hours=24)]
                    seen.append(now.isoformat(timespec="seconds"))
                    c.execute("insert or replace into meta(k,v) values(?,?)", (k, json.dumps(seen[-50:])))
                    alert = len(seen) >= 4
                    msg = msg.format(n=len(seen))
                if not alert:
                    continue
                key = "tg_health:" + rule[0] if rule else "tg_health:" + p[:60]
                last = c.execute("select v from meta where k=?", (key,)).fetchone()
                if last and datetime.fromisoformat(last[0]) > now - timedelta(hours=12):
                    continue
                c.execute("insert or replace into meta(k,v) values(?,?)", (key, now.isoformat(timespec="seconds")))
                out.append("• " + msg.format(p=p))
            c.commit()
        finally:
            c.close()
        return ("KRONOS needs attention\n" + "\n".join(out)) if out else None

    def _tg(text):
        if str(text).startswith("STEAM") and os.environ.get("TELEGRAM_STEAM", "0") != "1":
            return False
        if str(text).startswith("KRONOS HEALTH CHECK"):
            if os.environ.get("TELEGRAM_HEALTH", "1") == "0":
                return False
            text = _health_filter(text)
            if not text:
                return False
        try:
            import kronos_drops as _kd
            c = _drops_con()
            try:
                return _kd.tg_send(text, c)
            finally:
                c.close()
        except Exception as e:                                        # noqa: BLE001
            print(f"[telegram] failed: {e}", flush=True)
            return False
    L.telegram = _tg


def _drops_loop():
    time.sleep(120)
    try:
        import kronos_drops as _kd
        if os.environ.get("TELEGRAM_BOT_TOKEN") and os.environ.get("TELEGRAM_CHAT_ID"):
            c = _drops_con()
            try:
                if c.execute("select v from meta where k='telegram_status' and v like '% ok'").fetchone():
                    raise StopIteration          # already connected once: no hello on every deploy
                _kd.tg_send("KRONOS is connected. You'll get a message here when Pinnacle drops a price and a "
                            "CT book is still stale.\n" + DESK_URL + "/dropping", c)
            finally:
                c.close()
    except StopIteration:
        pass
    except Exception as e:                                            # noqa: BLE001
        print(f"[drops] hello failed: {e}", flush=True)
    while True:
        try:
            import kronos_drops as _kd
            c = _drops_con()
            try:
                n = _kd.alert_scan(c, base_url=DESK_URL)
                c.execute("insert or replace into meta(k,v) values(?,?)",
                          ("drops_scan", f"{datetime.now(UTC).isoformat(timespec='seconds')} sent {n}"))
                c.commit()
            finally:
                c.close()
            if n:
                print(f"[drops] sent {n} alert(s)", flush=True)
        except Exception as e:                                        # noqa: BLE001
            print(f"[drops] scan failed: {e}", flush=True)
        time.sleep(DROP_SCAN_SEC)


threading.Thread(target=_drops_loop, daemon=True).start()


# ---------- prediction ledger (2026-11-01): a pick for every market of every match before kickoff, graded free
LEDGER_EVERY_SEC = int(os.environ.get("LEDGER_EVERY_SEC", "300"))


def _ledger_block():
    try:
        import kronos_ledger as _kl
        c = _drops_con()
        try:
            return _kl.feed_block(c, L=L)
        finally:
            c.close()
    except Exception as e:                                            # noqa: BLE001
        return f"\n\nKRONOS LEDGER: unavailable ({str(e)[:200]})\n"


def _ledger_loop():
    time.sleep(180)
    k = 0
    while True:
        try:
            import kronos_ledger as _kl
            c = _drops_con()
            try:
                # rules v2 R3: no pick for every game. Set KRONOS_QUOTA_LEDGER=1 in Railway to turn the old logging back on.
                n = (_kl.log_due(c, L=L, jr=sys.modules.get("jerry_reason"), js=sys.modules.get("jerry_signals"))
                     if os.environ.get("KRONOS_QUOTA_LEDGER", "0") == "1" else 0)
                if n:
                    print(f"[ledger] logged {n} picks", flush=True)
                while _kl.NEW_BETS:
                    _m = _kl.NEW_BETS.pop(0)
                    try:
                        L.telegram(_m) if L is not None else None
                    except Exception:                                   # noqa: BLE001
                        pass
                if k % 2 == 0:
                    g = _kl.grade_pending(c, jr=sys.modules.get("jerry_reason"))
                    c.execute("insert or replace into meta(k,v) values(?,?)",
                              ("ledger_grade", f"{datetime.now(UTC).isoformat(timespec='seconds')} {json.dumps(g)}"))
                    c.commit()
                    if g.get("graded"):
                        print(f"[ledger] graded {g['graded']}", flush=True)
            finally:
                c.close()
        except Exception as e:                                        # noqa: BLE001
            print(f"[ledger] pass failed: {e}", flush=True)
        k += 1
        time.sleep(LEDGER_EVERY_SEC)


threading.Thread(target=_ledger_loop, daemon=True).start()


# ---------- master engine (2026-11-01): feed block + nightly backtests
def _master_block():
    try:
        import kronos_master as _km
        c = _drops_con()
        try:
            return _km.feed_block(c, sys.modules.get("jerry_signals"))
        finally:
            c.close()
    except Exception as e:                                            # noqa: BLE001
        return f"\n\nKRONOS MASTER: unavailable ({str(e)[:200]})\n"


def _backtest_loop():
    time.sleep(900)
    last_day = None
    while True:
        try:
            today = datetime.now(UTC).date()
            if last_day != today and (last_day is None or datetime.now(UTC).hour >= 9):
                import kronos_master as _km
                c = _drops_con()
                try:
                    r = _km.run_backtests(c)
                    print(f"[backtest] {json.dumps(r)[:300]}", flush=True)
                finally:
                    c.close()
                last_day = today
        except Exception as e:                                        # noqa: BLE001
            print(f"[backtest] failed: {e}", flush=True)
        time.sleep(1800)


threading.Thread(target=_backtest_loop, daemon=True).start()


# ---------- edge layer (2026-11-01): BET tier, news re-pulls, boost checker, alternate lines, early NFL scan, preflight
EDGE_EVERY_SEC = int(os.environ.get("EDGE_EVERY_SEC", "600"))


def _edge_block():
    try:
        import kronos_edge as _ke
        c = _drops_con()
        try:
            _ke.ensure(c)
            return _ke.feed_block(c)
        finally:
            c.close()
    except Exception as e:                                            # noqa: BLE001
        return f"\n\nKRONOS EDGE: unavailable ({str(e)[:200]})\n"


def _checklist_block():
    try:
        import kronos_checklist as _kc
        c = _drops_con()
        try:
            return _kc.feed_block(c)
        finally:
            c.close()
    except Exception as e:                                            # noqa: BLE001
        return f"\n\nGAME CHECKLIST: unavailable ({str(e)[:200]})\n"


def _tg_out(msg):
    try:
        if L is not None:
            L.telegram(msg)
    except Exception:                                                 # noqa: BLE001
        pass


def _edge_loop():
    time.sleep(200)
    try:
        import kronos_edge as _ke
        c = _drops_con()
        try:
            _ke.ensure(c)
            ok, checks = _ke.preflight(c)
            print(f"[preflight] {'ok' if ok else 'FAILED'}: {checks}", flush=True)
            if not ok:
                _tg_out("KRONOS needs attention\nStartup check failed:\n" +
                        "\n".join(f"• {n}: {e}" for n, o, e in checks if not o) + "\nSend me 'KRONOS check'.")
        finally:
            c.close()
    except Exception as e:                                            # noqa: BLE001
        print(f"[preflight] crashed: {e}", flush=True)
    k = 0
    while True:
        try:
            import kronos_edge as _ke
            c = _drops_con()
            try:
                _ke.ensure(c)
                r1 = _ke.news_scan(c, tg=_tg_out)
                r2 = _ke.alt_scan(c, tg=_tg_out)
                if k % 6 == 0:
                    r3 = _ke.early_scan(c, L=L, jr=sys.modules.get("jerry_reason"), js=sys.modules.get("jerry_signals"), tg=_tg_out)
                else:
                    r3 = None
                c.execute("insert or replace into meta(k,v) values(?,?)",
                          ("edge_status", json.dumps({"ts": datetime.now(UTC).isoformat(timespec="seconds"),
                                                      "news": r1, "alt": r2, "early": r3})[:900]))
                c.commit()
            finally:
                c.close()
        except Exception as e:                                        # noqa: BLE001
            print(f"[edge] pass failed: {e}", flush=True)
        k += 1
        time.sleep(EDGE_EVERY_SEC)


def _tg_poll_loop():
    time.sleep(60)
    try:
        import kronos_edge as _ke
        import kronos_drops as _kd
        def _send(text):
            c = _drops_con()
            try:
                return _kd.tg_send(text, c)
            finally:
                c.close()
        _ke.telegram_poll(_drops_con, _send)
    except Exception as e:                                            # noqa: BLE001
        print(f"[telegram poll] stopped: {e}", flush=True)


threading.Thread(target=_edge_loop, daemon=True).start()
threading.Thread(target=_tg_poll_loop, daemon=True).start()

# Desk routes /dropping and /api/dropping, added without editing jerry_desk.py: the desk builds
# its server from http.server.ThreadingHTTPServer, so wrap that class to put a route layer in
# front of the desk's own handler (and add a Dropping odds link to the home page).
import http.server as _hs
import urllib.parse as _up
_OrigTHS = _hs.ThreadingHTTPServer


class _KronosServer(_OrigTHS):
    def __init__(self, addr, handler, *a, **k):
        class _H(handler):
            def do_GET(self):
                p = _up.urlparse(self.path).path
                if p == "/api/checklist":
                    try:
                        import kronos_checklist as _kc
                        c = _drops_con()
                        try:
                            qs = _up.parse_qs(_up.urlparse(self.path).query)
                            eid = (qs.get("event") or [""])[0]
                            ev = c.execute("select * from events where event_id=?", (eid,)).fetchone()
                            if not ev:
                                return self.send(json.dumps({"error": "event not found"}))
                            return self.send(json.dumps(_kc.nfl_game(ev["home"], ev["away"], ev["commence"]), default=str))
                        finally:
                            c.close()
                    except Exception as e:                            # noqa: BLE001
                        return self.send(f"checklist error: {e}", "text/plain")
                if p in ("/api/backtest", "/api/roster", "/api/rulebook"):
                    try:
                        import kronos_master as _km
                        c = _drops_con()
                        try:
                            if p == "/api/rulebook":
                                return self.send(json.dumps(_km.RULEBOOK))
                            if p == "/api/roster":
                                rows = [dict(r) for r in c.execute("select * from injuries order by sport, team, player")]
                                return self.send(json.dumps(rows))
                            qs = _up.parse_qs(_up.urlparse(self.path).query)
                            sp = (qs.get("sport") or ["EPL"])[0]
                            r = c.execute("select v from meta where k=?", (f"backtest_{sp}",)).fetchone()
                            return self.send(r[0] if r else json.dumps({"status": "no backtest stored yet for " + sp}))
                        finally:
                            c.close()
                    except Exception as e:                            # noqa: BLE001
                        return self.send(f"master error: {e}", "text/plain")
                if p == "/api/quarantine-diagnostic":
                    # Read-only join of each quarantined bet to its ORIGINAL bet event (2026-11-06).
                    # Opens desk.db with mode=ro: cannot write, settle, alias or regrade anything.
                    try:
                        import kronos_sidecars as _ksc
                        qs = _up.parse_qs(_up.urlparse(self.path).query)
                        lim = max(1, min(int((qs.get("limit") or ["500"])[0]), 2000))
                        off = max(0, int((qs.get("offset") or ["0"])[0]))
                        c = _ksc.open_readonly(_desk_db())
                        try:
                            return self.send(json.dumps(_ksc.quarantine_diagnostic(c, lim, off), default=str))
                        finally:
                            c.close()
                    except Exception as e:                            # noqa: BLE001
                        return self.send(f"quarantine diagnostic error: {e}", "text/plain")
                if p in ("/dropping", "/api/dropping"):
                    try:
                        import kronos_drops as _kd
                        c = _drops_con()
                        try:
                            if p == "/dropping":
                                return self.send(_kd.page_html(c), "text/html; charset=utf-8")
                            return self.send(json.dumps(_kd.board(c), default=str))
                        finally:
                            c.close()
                    except Exception as e:                            # noqa: BLE001
                        return self.send(f"dropping odds error: {e}", "text/plain")
                self._kronos_home = (p == "/")
                return super().do_GET()

            def send(self, body, ctype="application/json"):
                if getattr(self, "_kronos_home", False) and str(ctype).startswith("text/html"):
                    link = '<a href="/dropping" style="display:inline-block;margin:8px 0;font-weight:600">Dropping odds</a>'
                    if isinstance(body, bytes):
                        body = body.decode("utf-8", "replace")
                    i = body.find("<body")
                    j = body.find(">", i) if i >= 0 else -1
                    body = body[:j + 1] + link + body[j + 1:] if j >= 0 else link + body
                    self._kronos_home = False
                return super().send(body, ctype)
        super().__init__(addr, _H, *a, **k)


_hs.ThreadingHTTPServer = _KronosServer

# ================================================================= audit batch wiring (fix-v1-2026-11-03)
# Books, Telegram filter, feed block, desk globals and the plays loop. kronos_fix holds the logic.
FIX_EVERY_SEC = int(os.environ.get("FIX_EVERY_SEC", "300"))
try:
    import kronos_fix as _kfx
    print(f"[fix] books patched: {_kfx.patch_books()}", flush=True)
    BET_BOOKS_GS = _kfx.BOOKS
    if L is not None and not getattr(L, "_fix_tg", False):
        _orig_tg_fix = L.telegram
        _TG_MUTE = ("PRICE ", "KRONOS — new Play edges", "STEAM ", "KRONOS ALT LINE", "KRONOS BET:", "KRONOS EARLY")

        def _tg_filtered(text):
            """Only plays, news, health and drop alerts reach the phone (owner: actionable alerts only)."""
            if str(text).startswith(_TG_MUTE):
                return False
            return _orig_tg_fix(text)

        L.telegram = _tg_filtered
        L._fix_tg = True
        _kfx.TG = _orig_tg_fix

    _orig_edge_block_fix = _edge_block

    def _edge_block():
        try:
            _c = _drops_con()
            try:
                _fx = _kfx.feed_block(_c)
            finally:
                _c.close()
        except Exception as _e:                                       # noqa: BLE001
            _fx = f"\n\nKRONOS FIX: unavailable ({str(_e)[:200]})\n"
        return _fx + _orig_edge_block_fix()

    def _fix_desk_loop():
        for _ in range(240):
            _g = getattr(sys.modules.get("__main__"), "__dict__", {})
            if "BETTABLE" in _g and "BACKFILL_SHARE" in _g:
                print(f"[fix] desk globals patched: {_kfx.patch_desk_globals(_g)}", flush=True)
                return
            time.sleep(5)
        print("[fix] desk globals not found; BETTABLE/backfill/sharp-window cadence unchanged", flush=True)

    def _fix_loop():
        time.sleep(240)
        while True:
            try:
                _c = _drops_con()
                try:
                    _kfx._ensure(_c)
                    _kfx._paper_out(_c)
                    _n = _kfx.send_new_plays(_c)
                    _g = _kfx.grade_plays(_c)
                    _g += _kfx.grade_calls(_c)
                    _kfx.track_sharp(_c)
                    if _kfx.weekly_due(_c):
                        _kfx.send_weekly(_c)
                    _kfx._meta_set(_c, "fix_status", f"{datetime.now(UTC).isoformat(timespec='seconds')} sent {_n} graded {_g}")
                    _c.commit()
                    if _n:
                        print(f"[fix] sent {_n} play(s)", flush=True)
                finally:
                    _c.close()
            except Exception as _e:                                   # noqa: BLE001
                print(f"[fix] pass failed: {_e}", flush=True)
            time.sleep(FIX_EVERY_SEC)

    threading.Thread(target=_fix_desk_loop, daemon=True).start()
    threading.Thread(target=_fix_loop, daemon=True).start()
    print(f"[fix] {_kfx.VERSION} wiring active", flush=True)
except Exception:
    traceback.print_exc()
    print("[fix] WARNING audit batch wiring failed; desk starts with the previous behaviour", flush=True)

# ================================================================= watchdog (rules v2, 2026-11-11)
# Alerts only when something is wrong; silence means healthy. Every WATCHDOG_EVERY_SEC (15 min) it checks:
# deploy (files running = files in the Jerrybot repo), collector health, stale-price rejects, credit pace,
# gate tier changes, sub-market kill switches, new desk errors, ungraded bets and new unresolved names.
# A problem alerts once when it starts, again every 12 h while it lasts, and once when it clears.
# Railway variables: WATCHDOG=0 turns it off. JERRYBOT_REPO (owner/name) and JERRYBOT_BRANCH name the code
# repo if Railway's own RAILWAY_GIT_* variables are not present. JERRYBOT_TOKEN (or FEED_TOKEN) reads it.
import hashlib as _wd_hash
WATCHDOG_EVERY_SEC = int(os.environ.get("WATCHDOG_EVERY_SEC", "900"))
WD_FILES = ("boot.py", "jerry_desk.py", "jerry_live.py")
WD_REPEAT_H, WD_DEPLOY_GRACE_MIN = 12, 20
WD_HEARTBEAT_MAX_MIN, WD_STALE_SHARE, WD_STALE_MIN_N = 30, 0.5, 10
WD_PACE_OVER, WD_PENDING_H, WD_RESERVE = 1.10, 24, 400
_WD = {"status": "not run yet", "deploy": "not checked yet", "open": {}}


def _wd_meta(c, k, default=None):
    r = c.execute("select v from meta where k=?", (k,)).fetchone()
    if not r:
        return default
    try:
        return json.loads(r[0])
    except Exception:                                                  # noqa: BLE001
        return default


def _wd_meta_set(c, k, v):
    c.execute("insert or replace into meta(k, v) values(?, ?)", (k, json.dumps(v)))


def _wd_send(text):
    try:
        fn = getattr(sys.modules.get("kronos_fix"), "TG", None) or (L.telegram if L is not None else None)
        return bool(fn and fn(text))
    except Exception:                                                  # noqa: BLE001
        return False


def _wd_blob_sha(path):
    data = open(path, "rb").read()
    return _wd_hash.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def _wd_deploy(c, now):
    """Compare each running file with the same file on the deployed branch, by git blob hash."""
    repo = os.environ.get("JERRYBOT_REPO") or (
        f"{os.environ['RAILWAY_GIT_REPO_OWNER']}/{os.environ['RAILWAY_GIT_REPO_NAME']}"
        if os.environ.get("RAILWAY_GIT_REPO_OWNER") and os.environ.get("RAILWAY_GIT_REPO_NAME") else None)
    branch = os.environ.get("JERRYBOT_BRANCH") or os.environ.get("RAILWAY_GIT_BRANCH") or "main"
    if not repo:
        _WD["deploy"] = "not checked: set JERRYBOT_REPO (owner/name) in Railway"
        return [("deploy_unchecked", "Deploy check off: Railway gives no repo name. Set JERRYBOT_REPO (owner/name).")]
    tok = os.environ.get("JERRYBOT_TOKEN") or os.environ.get("FEED_TOKEN")
    h = {"Accept": "application/vnd.github+json"}
    if tok:
        h["Authorization"] = f"Bearer {tok}"
    here = os.path.dirname(os.path.abspath(__file__))
    behind, unread = [], []
    for f in WD_FILES:
        try:
            r = requests.get(f"https://api.github.com/repos/{repo}/contents/{f}", params={"ref": branch},
                             headers=h, timeout=20)
            if r.status_code != 200:
                unread.append(f"{f} HTTP {r.status_code}")
                continue
            if r.json().get("sha") != _wd_blob_sha(os.path.join(here, f)):
                behind.append(f)
        except Exception as e:                                         # noqa: BLE001
            unread.append(f"{f} {str(e)[:60]}")
    if unread and not behind:
        _WD["deploy"] = f"could not read {repo}@{branch}: {', '.join(unread)}"
        return [("deploy_unchecked", f"Deploy check cannot read {repo}@{branch} ({unread[0]}). A private repo needs "
                                     "JERRYBOT_TOKEN in Railway with read access to it.")]
    first = _wd_meta(c, "wd_deploy_first")
    if not behind:
        _wd_meta_set(c, "wd_deploy_first", None)
        _WD["deploy"] = f"in sync with {repo}@{branch} ({', '.join(WD_FILES)})"
        return []
    if not first:
        first = now.isoformat(timespec="seconds")
        _wd_meta_set(c, "wd_deploy_first", first)
    mins = (now - datetime.fromisoformat(first)).total_seconds() / 60
    _WD["deploy"] = f"{', '.join(behind)} differ from {repo}@{branch} for {mins:.0f} min"
    if mins < WD_DEPLOY_GRACE_MIN:                                     # a deploy may still be building
        return []
    return [("deploy", f"Deploy mismatch: {', '.join(behind)} running here differ from {repo}@{branch} "
                       f"for {mins:.0f} min. Railway has not deployed the latest commit, or the commit is incomplete.")]


def _wd_collector(now):
    txt, err = None, None
    for _ in range(2):                                                 # one retry: the page is slow while the desk is busy
        try:
            port = os.environ.get("PORT", "8000")
            page = requests.get(f"http://127.0.0.1:{port}/", timeout=90).text
            for block in re.findall(r"<pre[^>]*>(.*?)</pre>", page, flags=re.S):
                t = _html.unescape(re.sub(r"<[^>]+>", "", block))
                if "KRONOS DESK SUMMARY" in t or "JERRY DESK SUMMARY" in t:
                    txt = t
                    break
            if txt:
                break
            err = "summary block not found on desk page"
        except Exception as e:                                         # noqa: BLE001
            err = str(e)[:120]
        time.sleep(20)
    if txt is None:
        return [("desk_page", f"Desk page not answering after two tries: {err}")]
    m = re.search(r"COLLECTOR: (\{.*?\})\s*$", txt, flags=re.M)
    if not m:
        return [("collector", "Collector status missing from the desk summary.")]
    try:
        s = json.loads(m.group(1))
    except Exception:                                                  # noqa: BLE001
        return [("collector", "Collector status unreadable in the desk summary.")]
    hb = s.get("last_heartbeat")
    age = (now - datetime.fromisoformat(hb.replace("Z", "+00:00"))).total_seconds() / 60 if hb else None
    if not s.get("alive") or s.get("stalled") or age is None or age > WD_HEARTBEAT_MAX_MIN:
        return [("collector", f"Odds collector not healthy: alive {s.get('alive')}, stalled {s.get('stalled')}, "
                              f"last heartbeat {('%.0f min ago' % age) if age is not None else 'never'}, "
                              f"last error {s.get('last_error')}.")]
    return []


def _wd_stale(c, now):
    if not c.execute("select 1 from sqlite_master where name='candidates'").fetchone():
        return []
    since = (now - timedelta(hours=2)).isoformat(timespec="seconds")
    # 2026-11-12: only edges inside the 2-hour play window count. Games further out are pulled less
    # often, so their quotes are stale by design and can never become plays anyway.
    rows = [r for r in c.execute("""select stop, commence, last_ts from candidates where last_ts>=? and ev>=0.02
                                    and stop is not null and stop not like 'below%'""", (since,)).fetchall()
            if r["commence"] and r["last_ts"] and
            0 <= (datetime.fromisoformat(r["commence"].replace("Z", "+00:00")) -
                  datetime.fromisoformat(r["last_ts"].replace("Z", "+00:00"))).total_seconds() <= 7200]
    n = len(rows)
    st = sum(1 for r in rows if r["stop"].startswith("unavailable: ") and ("min" in r["stop"] or "timestamp" in r["stop"]))
    if n >= WD_STALE_MIN_N and st / n > WD_STALE_SHARE:
        return [("stale", f"Stale prices: {st} of {n} edges inside the 2-hour play window were stopped by the "
                          "freshness check in the last 2 h. If this holds, raise FRESH_SHARP_MAX_MIN to 20 in Railway.")]
    return []


def _wd_credits(c, now):
    from zoneinfo import ZoneInfo
    et = ZoneInfo("America/New_York")
    try:
        rem = float(_wd_meta(c, "remaining", None) or c.execute("select v from meta where k='remaining'").fetchone()[0])
    except Exception:                                                  # noqa: BLE001
        return []
    nxt = (now.replace(day=1, hour=0, minute=0, second=0, microsecond=0) + timedelta(days=32)).replace(day=1)
    days = max((nxt - now).total_seconds() / 86400, 0.05)
    allow = max(rem - WD_RESERVE, 0) / days
    day0 = now.astimezone(et).replace(hour=0, minute=0, second=0, microsecond=0)
    spent = []
    for d in (1, 2, 3):
        a, b = (day0 - timedelta(days=d)).astimezone(UTC), (day0 - timedelta(days=d - 1)).astimezone(UTC)
        spent.append(c.execute("select coalesce(sum(cost),0) from usage where ts>=? and ts<?",
                               (a.isoformat(timespec="seconds"), b.isoformat(timespec="seconds"))).fetchone()[0])
    out = []
    if allow and spent[0] > WD_PACE_OVER * allow and spent[1] > WD_PACE_OVER * allow:
        out.append(("credit_pace", f"Credit pace: spent {spent[1]} and {spent[0]} the last two days against "
                                   f"{allow:.0f}/day available ({rem:.0f} left, {days:.1f} days to reset)."))
    avg = sum(spent) / 3
    if avg * days > rem - WD_RESERVE and avg > 0:
        out.append(("credit_runout", f"Credits run out early: ~{avg:.0f}/day for {days:.1f} days needs "
                                     f"{avg * days:.0f}, only {rem - WD_RESERVE:.0f} above the reserve."))
    return out


def _wd_gate(c):
    kf = sys.modules.get("kronos_fix")
    if kf is None or not hasattr(kf, "gate_groups"):
        return [], []
    groups = kf.gate_groups(c, force=True)
    tiers = {k: g.get("tier") for k, g in groups.items()}
    killed = sorted(k for k, m in (getattr(kf, "_GATE", {}).get("markets") or {}).items()
                    if m["n"] >= getattr(kf, "SUB_N", 40) and m["clv"] < getattr(kf, "SUB_CLV", -0.5))
    old_t, old_k = _wd_meta(c, "wd_gate_tiers"), _wd_meta(c, "wd_killed")
    _wd_meta_set(c, "wd_gate_tiers", tiers)
    _wd_meta_set(c, "wd_killed", killed)
    events = []
    if old_t is not None:
        for k, t in sorted(tiers.items()):
            if old_t.get(k, "PAPER") != t:
                g = groups[k]
                events.append(f"GATE: {k} {old_t.get(k, 'PAPER')} -> {t} | valid-CLV bets {g.get('n')} | "
                              f"CLV {g.get('clv') or 0:+.2f} (95% floor {g.get('clv_lo') or 0:+.2f})"
                              + (f" | {g['why']}" if g.get("why") else ""))
    if old_k is not None:
        for k in killed:
            if k not in old_k:
                events.append(f"KILL SWITCH: {k.replace('|', ' ')} sent back to PAPER (40+ bets, CLV under -0.5pp).")
    return events, []


def _wd_errors(c):
    cur = {r["k"]: r["v"] for r in c.execute("select k, v from meta where k like 'error%'")}
    old = _wd_meta(c, "wd_errors")
    _wd_meta_set(c, "wd_errors", cur)
    if old is None:
        return []
    return [f"ERROR {k}: {str(v)[:200]}" for k, v in sorted(cur.items()) if old.get(k) != v]


def _wd_grading(c, now):
    out = []
    cut = (now - timedelta(hours=WD_PENDING_H)).isoformat(timespec="seconds")
    # quarantined bets have their own alert (and are voided after 72 h), so they are left out here
    rows = c.execute("""select sport, market, count(*) n from bets where result='pending' and commence<?
                        and id not in (select bet_id from grade_quarantine) group by sport, market order by n desc""",
                     (cut,)).fetchall() if c.execute("select 1 from sqlite_master where name='grade_quarantine'").fetchone() \
        else c.execute("""select sport, market, count(*) n from bets where result='pending' and commence<?
                          group by sport, market order by n desc""", (cut,)).fetchall()
    n = sum(r["n"] for r in rows)
    if n:
        top = ", ".join(f"{r['sport']} {r['market']} {r['n']}" for r in rows[:5])
        out.append(("ungraded", f"{n} bet(s) still ungraded {WD_PENDING_H}+ h after start ({top}). "
                                "Bets that cannot be settled are voided 7 days after start."))
    events = []
    try:
        q = c.execute("select count(*) from grade_quarantine").fetchone()[0]
        old = _wd_meta(c, "wd_quarantine")
        _wd_meta_set(c, "wd_quarantine", q)
        if old is not None and q > old:
            events.append(f"GRADING: {q - old} new unresolved player name(s), {q} quarantined in total (/api/quarantine).")
    except Exception:                                                  # noqa: BLE001
        pass
    return out, events


def watchdog_pass():
    now = datetime.now(UTC)
    conds, events, failed = [], [], []
    # 2026-11-12: read the desk page BEFORE opening a database connection. The first version held an open
    # write transaction while the page rendered, so the page waited on the watchdog's own lock and timed out.
    try:
        conds += _wd_collector(now)
    except Exception as e:                                             # noqa: BLE001
        failed.append(f"collector: {str(e)[:80]}")
    c = sqlite3.connect(_desk_db(), timeout=30, isolation_level=None)  # autocommit: no lock held between writes
    c.row_factory = sqlite3.Row
    try:
        c.execute("pragma busy_timeout=30000")
        for name, fn in (("deploy", lambda: _wd_deploy(c, now)),
                         ("stale", lambda: _wd_stale(c, now)), ("credits", lambda: _wd_credits(c, now))):
            try:
                conds += fn()
            except Exception as e:                                     # noqa: BLE001
                failed.append(f"{name}: {str(e)[:80]}")
        try:
            ev, _ = _wd_gate(c)
            events += ev
        except Exception as e:                                         # noqa: BLE001
            failed.append(f"gate: {str(e)[:80]}")
        try:
            events += _wd_errors(c)
        except Exception as e:                                         # noqa: BLE001
            failed.append(f"errors: {str(e)[:80]}")
        try:
            cd, ev = _wd_grading(c, now)
            conds += cd
            events += ev
        except Exception as e:                                         # noqa: BLE001
            failed.append(f"grading: {str(e)[:80]}")

        # condition lifecycle: alert on start, every WD_REPEAT_H while it lasts, once when it clears
        state = _wd_meta(c, "wd_state", {}) or {}
        nowi = now.isoformat(timespec="seconds")
        msgs, live = [], {k for k, _ in conds}
        for k, text in conds:
            s = state.get(k)
            if s is None:
                state[k] = {"since": nowi, "sent": nowi, "text": text}
                msgs.append("NEW  " + text)
            else:
                s["text"] = text
                if (now - datetime.fromisoformat(s["sent"])).total_seconds() >= WD_REPEAT_H * 3600:
                    s["sent"] = nowi
                    msgs.append(f"STILL (since {s['since'][:16]}Z)  " + text)
        for k in [k for k in state if k not in live]:
            msgs.append(f"CLEARED  {k} (open since {state[k]['since'][:16]}Z)")
            del state[k]
        _wd_meta_set(c, "wd_state", state)
        msgs += events
        if msgs:
            _wd_send("KRONOS WATCHDOG\n" + "\n".join(msgs))
        _wd_meta_set(c, "wd_last", {"ts": nowi, "open": len(state), "failed": failed})
        _WD.update(status=f"{nowi} {len(state)} open, {len(msgs)} message line(s) sent"
                          + (f", checks failed: {'; '.join(failed)}" if failed else ""), open=state)
    finally:
        c.close()


def _wd_block():
    lines = [f"\n\nWATCHDOG (every {WATCHDOG_EVERY_SEC // 60} min; Telegram only when something is wrong): {_WD['status']}",
             f"  deploy: {_WD['deploy']}"]
    for k, s in sorted((_WD.get("open") or {}).items()):
        lines.append(f"  OPEN since {s['since'][:16]}Z: {s['text']}")
    if not _WD.get("open"):
        lines.append("  no open problems")
    return "\n".join(lines) + "\n"


def _wd_loop():
    time.sleep(300)                                                    # let the desk and the first pulls start
    while True:
        try:
            watchdog_pass()
        except Exception as e:                                         # noqa: BLE001
            _WD["status"] = f"{datetime.now(UTC).isoformat(timespec='seconds')} pass failed: {str(e)[:150]}"
            print(f"[watchdog] pass failed: {e}", flush=True)
        time.sleep(WATCHDOG_EVERY_SEC)


if os.environ.get("WATCHDOG", "1") != "0":
    _orig_edge_block_wd = _edge_block

    def _edge_block():
        try:
            return _wd_block() + _orig_edge_block_wd()
        except Exception as _e:                                        # noqa: BLE001
            return f"\n\nWATCHDOG: block failed ({str(_e)[:120]})\n" + _orig_edge_block_wd()

    threading.Thread(target=_wd_loop, daemon=True).start()
    print("[watchdog] active", flush=True)


# ================================================================= probability track (2026-11-13)
# The owner's own method, kept apart from the price-edge desk: legs ranked by how likely they are to hit,
# backed by a matchup. Probability = the sharp no-vig line (Pinnacle first, then the other sharp books).
# Evidence shown beside it, never mixed into it: the player's hit rate on that exact line (last 10 games,
# season) and what the opponent allows of that stat against the league average (NFL: by position).
# Legs are logged once, inside 3 hours of start, as paper=3 at 0 units and graded by the desk like any bet,
# so the track builds its own record: did legs called 65% hit 65% of the time?
# Telegram: "slip" sends the current board. Railway: PROB_TRACK=0 turns it off.
PROB_EVERY_SEC = int(os.environ.get("PROB_EVERY_SEC", "1800"))
PROB_BOARD_H, PROB_LOG_H = 12, 3
PROB_SHARPS = ("pinnacle", "betonlineag", "lowvig", "betfair_ex_eu")
PROB_MISMATCH = 1.08          # opponent allows 8%+ more (overs) or 8%+ less (unders) than league average
PROB_FORM = 0.60              # and the player cleared this side in 6+ of his last 10
PROB_ANCHOR = 0.65
PROB_VERSION = "prob-v2-2026-11-13"
PROB_STAT = {
    "NBA": {"player_points": "pts", "player_rebounds": "reb", "player_assists": "ast", "player_threes": "fg3m",
            "player_blocks": "blk"},
    "NHL": {"player_points": "points", "player_shots_on_goal": "sog", "player_goals": "goals"},
    "NFL": {"player_receptions": "receptions", "player_reception_yds": "receiving_yards",
            "player_rush_yds": "rushing_yards", "player_pass_yds": "passing_yards", "player_pass_tds": "passing_tds"},
}
PROB_LABEL = {"pts": "points", "reb": "rebounds", "ast": "assists", "fg3m": "threes", "blk": "blocks",
              "points": "points", "sog": "shots", "goals": "goals", "receptions": "receptions",
              "receiving_yards": "rec yds", "rushing_yards": "rush yds", "passing_yards": "pass yds",
              "passing_tds": "pass TDs"}
_PROB = {"board": [], "ts": None, "status": "not run yet", "logged": 0}


def _pnorm(s):
    fn = getattr(sys.modules.get("jerry_feeds"), "_norm", None)      # the grader's own normaliser (drops Jr., III)
    if fn:
        try:
            return fn(s)
        except Exception:                                             # noqa: BLE001
            pass
    return re.sub(r"\s+", " ", re.sub(r"[^a-z ]", "", str(s).lower().replace(".", "").replace("-", " "))).strip()


def _ptwo_way(a, b):
    """Power de-vig of a two-way pair of decimal prices -> (p_a, p_b)."""
    p1, p2 = 1 / a, 1 / b
    lo, hi = 0.5, 3.0
    for _ in range(60):
        k = (lo + hi) / 2
        if p1 ** k + p2 ** k > 1:
            lo = k
        else:
            hi = k
    return p1 ** k, p2 ** k


def _team_id(sport, name):
    if not name:
        return ""
    if sport == "NFL":
        nt = getattr(L, "NFL_TEAMS", {}) if L is not None else {}
        return str(nt.get(name, name)).upper()
    n = _pnorm(name).replace("st louis", "st. louis")
    return n.split()[-1] if n.split() else n


def _pos_group(sport, pos):
    p = str(pos or "").upper()
    if sport == "NBA":
        return "G" if p in ("PG", "SG", "G") else "F" if p in ("SF", "PF", "F") else "C" if p == "C" else ""
    if sport == "NHL":
        return "D" if p == "D" else "F" if p in ("F", "C", "L", "R", "LW", "RW") else ""
    return ""


def _outs(c, sport):
    """{team nickname: [player_norm, ...]} currently listed out, from the desk's injury snapshot."""
    out = {}
    try:
        for team, player, st in c.execute("select team, player, status from news_snap where sport=?", (sport,)):
            if any(w in str(st).lower() for w in ("out", "injured reserve", "suspend")):
                n = re.sub(r"[^a-z ]", "", str(team).lower()).split()
                out.setdefault(n[-1] if n else "", []).append(_pnorm(player))
    except Exception:                                                 # noqa: BLE001
        pass
    return out


def _role_up(players, pdat, outs, stat, line, over, sport):
    """Market plus adjustment: with a regular teammate out, has this player produced more without him?
    -> (flag, note). Needs 3+ games without him this season."""
    if not pdat or not over:
        return False, ""
    min_reg = 24 if sport == "NBA" else 15
    my = {l.get("_sid"): float(l.get(stat) or 0) for l in pdat["lines"] if l.get(stat) is not None}
    best = None
    for mate in outs:
        md = players.get(mate)
        if not md or md is pdat:
            continue
        mins = [float(l.get("min") or 0) for l in md["lines"][:10]]
        if not mins or sum(mins) / len(mins) < min_reg:
            continue
        mate_games = {l.get("_sid") for l in md["lines"]}
        wo = [v for sid, v in my.items() if sid not in mate_games]
        wi = [v for sid, v in my.items() if sid in mate_games]
        if len(wo) >= 3 and wi:
            a_wo, a_wi = sum(wo) / len(wo), sum(wi) / len(wi)
            if a_wo >= float(line) and a_wo >= 1.10 * a_wi and (best is None or a_wo - a_wi > best[0]):
                best = (a_wo - a_wi, f"without {md['lines'][0].get('player', mate)}: {a_wo:.1f} in {len(wo)} games vs {a_wi:.1f} with")
    return (True, best[1]) if best else (False, "")


def _side_hit(v, line, over):
    return (v > line) if over else (v < line)


def _hit_rates(vals, line, over):
    """vals newest first. -> (hits10, n10, hits_season, n_season)."""
    l10 = vals[:10]
    return (sum(_side_hit(v, line, over) for v in l10), len(l10),
            sum(_side_hit(v, line, over) for v in vals), len(vals))


def _box_data(c, sport, since):
    """Per-player values newest first, and opponent-allowed ratios per stat, from the desk's box scores."""
    players, team_tot, raw = {}, {}, []
    q = """select bl.source_id, bl.team, bl.player_norm, bl.stats, gr.game_date from box_lines bl join game_results gr
           using(sport, source_id) where bl.sport=? and gr.game_date>=? order by gr.game_date desc"""
    for sid, team, pn, st, gd in c.execute(q, (sport, since)):
        try:
            s = json.loads(st)
        except Exception:                                             # noqa: BLE001
            continue
        if s.get("played") is False:
            continue
        s["_sid"] = sid
        pd_ = players.setdefault(pn, {"team": team, "lines": [], "pos": ""})
        pd_["lines"].append(s)
        if not pd_["pos"] and s.get("pos"):
            pd_["pos"] = _pos_group(sport, s.get("pos"))
        raw.append((sid, team, pn, s))
    for sid, team, pn, s in raw:                    # team totals, overall ("") and by position group
        for grp in {"", players[pn]["pos"]}:
            tt = team_tot.setdefault((sid, team, grp), {})
            for k, v in s.items():
                if k not in ("min", "_sid") and isinstance(v, (int, float)) and not isinstance(v, bool):
                    tt[k] = tt.get(k, 0.0) + float(v)
    games = {}
    for (sid, team, grp), tot in team_tot.items():
        games.setdefault(sid, set()).add(team)
    allowed, league = {}, {}
    for (sid, team, grp), tot in team_tot.items():
        opp = [t for t in games[sid] if t != team]
        if len(games[sid]) != 2 or not opp:
            continue
        for k, v in tot.items():
            allowed.setdefault((_team_id(sport, opp[0]), grp, k), []).append(v)
            league.setdefault((grp, k), []).append(v)
    ratio = {}
    for (tid, grp, k), vs in allowed.items():
        lg = league.get((grp, k)) or []
        if len(vs) >= 5 and lg and sum(lg) > 0:
            ratio[(tid, grp, k)] = (sum(vs) / len(vs)) / (sum(lg) / len(lg)), len(vs)
    return players, ratio


def _nfl_data(c, now):
    """Per-player weekly values (newest first) and position/team, plus positional defence ratios."""
    players, ratio = {}, {}
    try:
        season = L.nfl_season(now)
        pw = L.JM._cached_csv(f"{L.NFLVERSE}/stats_player/stats_player_week_{season}.csv",
                              f"nfl_player_week_{season}.csv", refresh=False)
    except Exception as e:                                            # noqa: BLE001
        return players, ratio, f"nfl weekly stats failed: {str(e)[:80]}"
    if "season_type" in pw.columns:
        pw = pw[pw["season_type"] == "REG"]
    name_col = "player_display_name" if "player_display_name" in pw.columns else "player_name"
    team_col = "recent_team" if "recent_team" in pw.columns else "team"
    pw = pw.sort_values("week", ascending=False)
    for _, r in pw.iterrows():
        pn = _pnorm(r[name_col])
        d = players.setdefault(pn, {"team": str(r.get(team_col, "")).upper(), "pos": r.get("position"), "lines": []})
        ln = {k: float(r.get(k) or 0) for k in
              ("receptions", "receiving_yards", "rushing_yards", "passing_yards", "passing_tds")}
        ln["opp"] = str(r.get("opponent_team", "")).upper()
        try:
            ln["week"] = int(r.get("week"))
        except Exception:                                             # noqa: BLE001
            ln["week"] = None
        d["lines"].append(ln)
    try:
        srow = c.execute("select max(season) from nfl_pos_def").fetchone()
        if srow and srow[0]:
            for team, pos, stat, al, lg, n in c.execute(
                    "select team, position, stat, allowed_pg, league_pg, n from nfl_pos_def where season=?", (srow[0],)):
                if lg and n and n >= 3:
                    ratio[(str(team).upper(), pos, stat)] = (al / lg, n)
    except Exception:                                                 # noqa: BLE001
        pass
    return players, ratio, None


def prob_board(c, now):
    """Every two-way prop with a sharp price for games in the next PROB_BOARD_H hours, scored."""
    lim = (now + timedelta(hours=PROB_BOARD_H)).isoformat(timespec="seconds")
    evs = c.execute("""select event_id, sport, commence, home, away from events where commence>? and commence<?
                       and sport in ('NBA','NHL','NFL')""", (now.isoformat(timespec="seconds"), lim)).fetchall()
    season_start = (now - timedelta(days=150)).date().isoformat()
    cache, out, why = {}, [], []
    outs_by = {sp: _outs(c, sp) for sp in ("NBA", "NHL")}
    for ev in evs:
        sport = ev["sport"]
        if sport not in cache:
            if sport == "NFL":
                p, r, err = _nfl_data(c, now)
                if err:
                    why.append(err)
            else:
                p, r = _box_data(c, sport, season_start)
            cache[sport] = (p, r)
        players, ratio = cache[sport]
        stats = PROB_STAT[sport]
        q = [dict(x) for x in c.execute("""select book, market, outcome, player, line, price from last_quote
                                            where event_id=? and player!='' and market in (%s)""" %
                                         ",".join("?" * len(stats)), (ev["event_id"], *stats))]
        by = {}
        for x in q:
            by.setdefault((x["market"], x["player"], x["line"]), []).append(x)
        home_id, away_id = _team_id(sport, ev["home"]), _team_id(sport, ev["away"])
        for (market, player, line), rows in by.items():
            if line is None:
                continue
            fair = None
            for bk in PROB_SHARPS:
                o = [x for x in rows if x["book"] == bk and x["outcome"] == "Over"]
                u = [x for x in rows if x["book"] == bk and x["outcome"] == "Under"]
                if o and u and o[0]["price"] > 1 and u[0]["price"] > 1:
                    fair = (_ptwo_way(o[0]["price"], u[0]["price"]), bk)
                    break
            if not fair:
                continue
            (po, pu), sbook = fair
            pdat = players.get(_pnorm(player))
            stat = stats[market]
            vals = [float(l.get(stat) or 0) for l in (pdat or {}).get("lines", []) if l.get(stat) is not None]
            pteam = (pdat or {}).get("team", "")
            if sport != "NFL":
                pteam = _team_id(sport, pteam)
            opp = away_id if pteam and pteam == home_id else home_id if pteam and pteam == away_id else None
            grp = ""
            if sport == "NFL":
                orat = ratio.get((opp, (pdat or {}).get("pos"), stat)) if opp else None
                grp = (pdat or {}).get("pos") or ""
            else:
                grp = (pdat or {}).get("pos") or ""
                orat = (ratio.get((opp, grp, stat)) if grp else None) if opp else None
                if orat is None and opp:
                    orat, grp = ratio.get((opp, "", stat)), ""
            opp_name = ev["away"] if opp and opp == away_id else ev["home"] if opp else None
            for side, p in (("Over", po), ("Under", pu)):
                over = side == "Over"
                h10, n10, hs, ns = _hit_rates(vals, float(line), over)
                soft = [x for x in rows if x["outcome"] == side and x["book"] in ("draftkings", "fanduel")]
                ru, ru_note = (False, "")
                if sport != "NFL" and pteam:
                    ru, ru_note = _role_up(players, pdat, outs_by.get(sport, {}).get(pteam, []), stat, line, over, sport)
                mism = bool(orat and n10 >= 5 and h10 / n10 >= PROB_FORM and
                            ((over and orat[0] >= PROB_MISMATCH) or (not over and orat[0] <= 1 / PROB_MISMATCH)))
                out.append({"sport": sport, "event_id": ev["event_id"], "commence": ev["commence"],
                            "game": f"{ev['away']} @ {ev['home']}", "player": player, "market": market,
                            "stat": stat, "side": side, "line": float(line), "p": round(p, 4), "sharp": sbook,
                            "h10": h10, "n10": n10, "hs": hs, "ns": ns, "opp": opp_name or opp,
                            "opp_ratio": round(orat[0], 3) if orat else None, "opp_n": orat[1] if orat else 0,
                            "dk": next((x["price"] for x in soft if x["book"] == "draftkings"), None),
                            "fd": next((x["price"] for x in soft if x["book"] == "fanduel"), None),
                            "mismatch": mism, "anchor": p >= PROB_ANCHOR,
                            "pos": grp, "role_up": ru, "role_note": ru_note})
    out.sort(key=lambda r: (not (r["mismatch"] or r["role_up"]), -r["p"]))
    return out, why


def prob_log(c, board, now):
    """Log mismatch legs once each, inside PROB_LOG_H hours of start, as 0-unit paper (paper=3)."""
    cols = {r[1] for r in c.execute("pragma table_info(bets)")}
    n = 0
    for r in board:
        if not (r["mismatch"] or r.get("role_up")):
            continue
        hrs = (datetime.fromisoformat(r["commence"].replace("Z", "+00:00")) - now).total_seconds() / 3600
        if not 0 < hrs <= PROB_LOG_H:
            continue
        if c.execute("""select 1 from bets where paper=3 and event_id=? and market=? and selection=? and player=?""",
                     (r["event_id"], r["market"], r["side"], r["player"])).fetchone():
            continue
        price = max([x for x in (r["dk"], r["fd"]) if x] or [round(1 / r["p"], 2)])
        book = "draftkings" if price == r["dk"] else "fanduel" if price == r["fd"] else "fair"
        note = (f"prob track: {r['p']:.0%} ({r['sharp']} no-vig) | last 10 {r['h10']}/{r['n10']}, season {r['hs']}/{r['ns']}"
                + (f" | opp {r['opp']} allows {r['opp_ratio']:.2f}x league {PROB_LABEL.get(r['stat'], r['stat'])}" if r["opp_ratio"] else "")
                + (f" | ROLE UP: {r['role_note']}" if r.get("role_note") else ""))
        row = {"placed_ts": now.isoformat(timespec="seconds"), "sport": r["sport"], "event_id": r["event_id"],
               "game": r["game"], "commence": r["commence"], "market": r["market"], "selection": r["side"],
               "player": r["player"], "line": r["line"], "price": price, "book": book, "stake": 0.0,
               "model_prob": r["p"], "note": note, "result": "pending", "paper": 3,
               "evidence_kind": "prob", "model_version": PROB_VERSION}
        row = {k: v for k, v in row.items() if k in cols}
        c.execute(f"insert into bets({','.join(row)}) values({','.join('?' * len(row))})", tuple(row.values()))
        n += 1
    return n


def prob_log_all(c, board, now):
    """Every scored leg, mismatch or not, once inside PROB_LOG_H hours of start: the control group that
    shows whether MISMATCH and ROLE UP legs really hit more often than their implied chance."""
    c.execute("""create table if not exists prob_legs(event_id text, market text, selection text, player text, line real,
                 sport text, commence text, game text, ts text, p real, sharp text, h10 int, n10 int, hs int, ns int,
                 opp_ratio real, mismatch int, anchor int, role_up int, dk real, fd real, note text,
                 result text, value real, graded_ts text, primary key(event_id, market, selection, player))""")
    n = 0
    for r in board:
        hrs = (datetime.fromisoformat(r["commence"].replace("Z", "+00:00")) - now).total_seconds() / 3600
        if not 0 < hrs <= PROB_LOG_H:
            continue
        cur = c.execute("""insert or ignore into prob_legs(event_id, market, selection, player, line, sport, commence, game, ts,
                           p, sharp, h10, n10, hs, ns, opp_ratio, mismatch, anchor, role_up, dk, fd, note)
                           values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                        (r["event_id"], r["market"], r["side"], r["player"], r["line"], r["sport"], r["commence"], r["game"],
                         now.isoformat(timespec="seconds"), r["p"], r["sharp"], r["h10"], r["n10"], r["hs"], r["ns"],
                         r["opp_ratio"], int(r["mismatch"]), int(r["anchor"]), int(bool(r.get("role_up"))), r["dk"], r["fd"],
                         r.get("role_note") or ""))
        n += cur.rowcount if cur.rowcount and cur.rowcount > 0 else 0
    return n


def prob_record(c):
    """Calibration: hits against the probabilities the track called."""
    rows = c.execute("""select model_prob, result from bets where paper=3 and result in ('W','L')""").fetchall()
    if not rows:
        return "no graded legs yet"
    hits = sum(1 for r in rows if r["result"] == "W")
    exp = sum(float(r["model_prob"] or 0) for r in rows)
    out = f"{hits} hit of {len(rows)} graded, expected {exp:.1f}"
    for lo, hi in ((0.5, 0.6), (0.6, 0.7), (0.7, 1.01)):
        b = [r for r in rows if lo <= float(r["model_prob"] or 0) < hi]
        if b:
            out += f" | called {lo:.0%}-{min(hi, 1):.0%}: {sum(r['result'] == 'W' for r in b)}/{len(b)}"
    return out


def _prob_line(r):
    from zoneinfo import ZoneInfo
    t = datetime.fromisoformat(r["commence"].replace("Z", "+00:00")).astimezone(ZoneInfo("America/New_York"))
    px = " / ".join(f"{b} {p:.2f}" for b, p in (("DK", r["dk"]), ("FD", r["fd"])) if p) or "not at DK/FD"
    who = {"G": " to guards", "F": " to forwards", "C": " to centers", "D": " to defensemen"}.get(r.get("pos") or "", "") \
        if r["sport"] != "NFL" else (f" to {r['pos']}s" if r.get("pos") else "")
    opp = (f"{r['opp']} allows {r['opp_ratio']:.2f}x league {PROB_LABEL.get(r['stat'], r['stat'])}{who} (n {r['opp_n']})"
           if r["opp_ratio"] else "no matchup data")
    tags = [t for t, on in (("MISMATCH", r["mismatch"]), ("ROLE UP", r.get("role_up")), ("ANCHOR", r["anchor"])) if on]
    tag = " + ".join(tags)
    if r.get("role_note"):
        opp += f" | {r['role_note']}"
    return (f"{r['sport']} {t.strftime('%-I:%M %p')} | {r['player']} {r['side']} {r['line']:g} "
            f"{PROB_LABEL.get(r['stat'], r['stat'])} | {r['p']:.0%} | last 10 {r['h10']}/{r['n10']}, season {r['hs']}/{r['ns']} "
            f"| {opp} | {px}" + (f" | {tag}" if tag else ""))


def slip_text(c=None, top=12):
    b = _PROB.get("board") or []
    picks = [r for r in b if r["mismatch"] or r.get("role_up")][:top]
    L_ = [f"KRONOS PROBABILITY BOARD ({_PROB.get('ts') or 'not run yet'})",
          "Probability = sharp no-vig line. MISMATCH = opponent allows 8%+ more of the stat (less, for unders) "
          "AND the player cleared this side in 6+ of his last 10. Not a price edge: 0 units, tracked for its own record."]
    if not picks:
        L_.append("No mismatch legs on the board right now.")
    for r in picks:
        L_.append("• " + _prob_line(r))
    if len(picks) >= 2:
        pr = 1.0
        for r in picks[:4]:
            pr *= r["p"]
        L_.append(f"Top {min(4, len(picks))} together: {pr:.0%} if independent (same-game legs move together, so treat as rough).")
    try:
        if c is not None:
            L_.append("Track record: " + prob_record(c))
    except Exception:                                                 # noqa: BLE001
        pass
    return "\n".join(L_)


def prob_pass():
    now = datetime.now(UTC)
    c = sqlite3.connect(_desk_db(), timeout=30, isolation_level=None)
    c.row_factory = sqlite3.Row
    try:
        c.execute("pragma busy_timeout=30000")
        board, why = prob_board(c, now)
        n = prob_log(c, board, now)
        try:
            n_all = prob_log_all(c, board, now)
        except Exception as e:                                        # noqa: BLE001
            n_all = 0
            why.append(f"control log failed: {str(e)[:60]}")
        _PROB.update(board=board, ts=now.isoformat(timespec="seconds"), logged=_PROB.get("logged", 0) + n,
                     status=f"{now.isoformat(timespec='seconds')} {len(board)} legs scored, "
                            f"{sum(r['mismatch'] for r in board)} mismatches, "
                            f"{sum(bool(r.get('role_up')) for r in board)} role-up, {n} logged, {n_all} to the control log" +
                            (f" | {'; '.join(why)}" if why else ""))
    finally:
        c.close()


def _prob_block():
    lines = [f"\n\nPROBABILITY TRACK ({PROB_VERSION}; every {PROB_EVERY_SEC // 60} min): {_PROB['status']}"]
    c = None
    try:
        c = sqlite3.connect(_desk_db(), timeout=10)
        c.row_factory = sqlite3.Row
        lines.append("  record: " + prob_record(c))
    except Exception as e:                                            # noqa: BLE001
        lines.append(f"  record: failed ({str(e)[:80]})")
    finally:
        if c:
            c.close()
    picks = [r for r in (_PROB.get("board") or []) if r["mismatch"] or r.get("role_up")][:15]
    for r in picks:
        lines.append("  " + _prob_line(r))
    if not picks:
        lines.append("  no mismatch legs on the board")
    return "\n".join(lines) + "\n"


def _prob_loop():
    time.sleep(420)
    while True:
        try:
            prob_pass()
        except Exception as e:                                        # noqa: BLE001
            _PROB["status"] = f"{datetime.now(UTC).isoformat(timespec='seconds')} pass failed: {str(e)[:150]}"
            print(f"[prob] pass failed: {e}", flush=True)
        time.sleep(PROB_EVERY_SEC)


if os.environ.get("PROB_TRACK", "1") != "0":
    import types as _ptypes
    sys.modules["kronos_prob"] = _ptypes.SimpleNamespace(slip_text=slip_text, prob_pass=prob_pass)
    _orig_edge_block_prob = _edge_block

    def _edge_block():
        try:
            return _prob_block() + _orig_edge_block_prob()
        except Exception as _e:                                       # noqa: BLE001
            return f"\n\nPROBABILITY TRACK: block failed ({str(_e)[:120]})\n" + _orig_edge_block_prob()

    threading.Thread(target=_prob_loop, daemon=True).start()
    print("[prob] probability track active", flush=True)



# ================================================================= fast learning (2026-11-13)
# 1. BOOK WEIGHTS: for every prop market, which books' early prices sit closest to where the market
#    closes. The fair price for props is then built from those books (jerry_live.learned_book_weights).
# 2. GRADE EVERYTHING: every flagged edge in the candidate log and every probability leg (mismatch or
#    not) is settled from the desk's own results, free. Reports show hit rate against the price-implied
#    chance, by filter, edge size and book, and whether MISMATCH legs beat their implied probability.
# 3. NEWS LAG: when a player is ruled out, teammates' props are checked for books that have not moved,
#    and the minutes each book takes to move are recorded.
LEARN2_EVERY_SEC = int(os.environ.get("LEARN2_EVERY_SEC", "3600"))
LEARN2_DAYS = 30
BW_MIN_N, BW_EARLY_MIN = 40, 90        # 40+ props per book and market; "early" = price 90+ min before start
_L2 = {"status": "not run yet", "weights": {}, "cand": [], "prob": [], "lag": []}


def _l2_two(a, b):
    try:
        return _ptwo_way(float(a), float(b))[0]
    except Exception:                                                 # noqa: BLE001
        return None


def book_weights(c, now):
    """MSE of each book's early no-vig price against the leave-one-out closing consensus, same line."""
    lo = (now - timedelta(days=LEARN2_DAYS)).isoformat(timespec="seconds")
    err = {}
    evs = c.execute("select event_id, sport, commence from events where commence>? and commence<?",
                    (lo, now.isoformat(timespec="seconds"))).fetchall()
    for ev in evs:
        try:
            ct = datetime.fromisoformat(ev["commence"].replace("Z", "+00:00"))
        except Exception:                                             # noqa: BLE001
            continue
        early_cut = (ct - timedelta(minutes=BW_EARLY_MIN)).isoformat(timespec="seconds")
        state = {}
        for t in c.execute("""select ts, book, market, outcome, player, line, price, is_close from ticks
                              where event_id=? and market like 'player_%' and ts<=? order by ts""",
                           (ev["event_id"], ev["commence"])):
            k = (t["market"], t["player"], t["book"])
            d = state.setdefault(k, {"early": {}, "close": {}})
            if t["ts"] <= early_cut:
                d["early"][t["outcome"]] = (t["line"], t["price"])
            if t["is_close"]:
                d["close"][t["outcome"]] = (t["line"], t["price"])
        props = {}
        for (market, player, book), d in state.items():
            props.setdefault((market, player), {})[book] = d
        for (market, player), books in props.items():
            closes = {}
            for bk, d in books.items():
                o, u = d["close"].get("Over"), d["close"].get("Under")
                if o and u and o[0] is not None and o[0] == u[0]:
                    p = _l2_two(o[1], u[1])
                    if p is not None:
                        closes[bk] = (o[0], p)
            if len(closes) < 3:
                continue
            lines = [v[0] for v in closes.values()]
            modal = max(set(lines), key=lines.count)
            at = {bk: p for bk, (ln, p) in closes.items() if ln == modal}
            if len(at) < 3:
                continue
            for bk, d in books.items():
                o, u = d["early"].get("Over"), d["early"].get("Under")
                if not (o and u) or o[0] != modal or u[0] != modal:
                    continue
                pe = _l2_two(o[1], u[1])
                others = [p for b2, p in at.items() if b2 != bk]
                if pe is None or len(others) < 2:
                    continue
                e = err.setdefault((ev["sport"], market, bk), [0.0, 0])
                e[0] += (pe - sum(others) / len(others)) ** 2
                e[1] += 1
    out, report = {}, []
    by_mkt = {}
    for (sport, market, bk), (sse, n) in err.items():
        if n >= BW_MIN_N:
            by_mkt.setdefault((sport, market), {})[bk] = (sse / n, n)
    for (sport, market), d in by_mkt.items():
        if len(d) < 3:
            continue
        mses = sorted(v[0] for v in d.values())
        med = mses[len(mses) // 2] or 1e-9
        w = {bk: round(min(max(med / max(m, 1e-9), 0.33), 3.0), 2) for bk, (m, n) in d.items()}
        out[f"{sport}|{market}"] = w
        rank = sorted(d.items(), key=lambda kv: kv[1][0])
        report.append(f"{sport} {market}: " + ", ".join(f"{bk} {w[bk]:g}x (rmse {m ** 0.5 * 100:.1f}pp, n {n})"
                                                         for bk, (m, n) in rank))
    c.execute("insert or replace into meta(k, v) values('book_weights', ?)", (json.dumps(out),))
    return out, sorted(report)


def _l2_nick(s):
    n = re.sub(r"[^a-z ]", "", str(s).lower()).split()
    return n[-1] if n else ""


def _l2_game(c, sport, ev):
    """The desk's result row for an event: (source_id, home_score, away_score) or None."""
    try:
        d0 = datetime.fromisoformat(ev["commence"].replace("Z", "+00:00"))
    except Exception:                                                 # noqa: BLE001
        return None
    days = [(d0 + timedelta(days=k)).date().isoformat() for k in (-1, 0, 1)]
    for r in c.execute("""select source_id, home, away, home_score, away_score from game_results
                          where sport=? and game_date in (?,?,?)""", (sport, *days)):
        if _l2_nick(r["home"]) == _l2_nick(ev["home"]) and _l2_nick(r["away"]) == _l2_nick(ev["away"]):
            return r["source_id"], r["home_score"], r["away_score"]
    return None


def _nfl_week(commence):
    """NFL week number from the kickoff date: week 1 starts the Tuesday after Labor Day."""
    d = datetime.fromisoformat(commence.replace("Z", "+00:00")) - timedelta(hours=6)   # late games stay on their US date
    yr = d.year if d.month >= 8 else d.year - 1
    sep1 = datetime(yr, 9, 1, tzinfo=d.tzinfo)
    labor = sep1 + timedelta(days=(0 - sep1.weekday()) % 7)
    return (d - (labor + timedelta(days=1))).days // 7 + 1


def _l2_wl(v, line, side):
    if v is None or line is None:
        return None
    if abs(v - line) < 1e-9:
        return "P"
    return "W" if ((v > line) == (side.lower() in ("over", "yes"))) else "L"


def settle(c, sport, ev, market, outcome, player, line, now, nfl=None):
    """-> (result, value) or None while the result is not on file. 'V' = player did not play."""
    if player:
        stat = (PROB_STAT.get(sport) or {}).get(market)
        if not stat:
            return None
        if sport in ("NBA", "NHL"):
            g = _l2_game(c, sport, ev)
            if not g:
                return None
            pn = _pnorm(player)
            for st, pnorm in c.execute("select stats, player_norm from box_lines where sport=? and source_id=?", (sport, g[0])):
                if pnorm == pn or _pnorm(pnorm) == pn:
                    s = json.loads(st)
                    if s.get("played") is False or s.get(stat) is None:
                        return "V", None
                    return _l2_wl(float(s[stat]), float(line), outcome), float(s[stat])
            return "V", None
        if sport == "NFL":
            if nfl is None or (now - datetime.fromisoformat(ev["commence"].replace("Z", "+00:00"))).total_seconds() < 30 * 3600:
                return None
            pd_ = nfl.get(_pnorm(player))
            if not pd_:
                return None
            teams = {_team_id("NFL", ev["home"]), _team_id("NFL", ev["away"])}
            wk = _nfl_week(ev["commence"])
            for ln in pd_["lines"]:
                if ln.get("week") == wk and ln.get("opp") in teams:
                    return _l2_wl(float(ln.get(stat) or 0), float(line), outcome), float(ln.get(stat) or 0)
            # the week's stats are on file for this matchup but he has no line: he did not play
            if any(l2.get("week") == wk and l2.get("opp") in teams for d2 in nfl.values() for l2 in d2["lines"][:1]):
                return "V", None
            return None
        return None
    hs = as_ = None
    if sport in ("NBA", "NHL"):
        g = _l2_game(c, sport, ev)
        if g:
            hs, as_ = g[1], g[2]
    if hs is None:
        r = c.execute("select home_score, away_score from bets where event_id=? and home_score is not null limit 1",
                      (ev["event_id"],)).fetchone() if "home_score" in {x[1] for x in c.execute("pragma table_info(bets)")} else None
        if r:
            hs, as_ = r[0], r[1]
    if hs is None or as_ is None:
        return None
    hs, as_ = float(hs), float(as_)
    if market == "totals":
        return _l2_wl(hs + as_, float(line), outcome), hs + as_
    mine, other = (hs, as_) if _l2_nick(outcome) == _l2_nick(ev["home"]) else (as_, hs)
    if market == "h2h":
        return ("W" if mine > other else "L" if mine < other else "P"), mine - other
    if market == "spreads" and line is not None:
        m = mine + float(line) - other
        return ("W" if m > 0 else "L" if m < 0 else "P"), mine - other
    return None


def _l2_schema(c):
    c.execute("""create table if not exists prob_legs(event_id text, market text, selection text, player text, line real,
                 sport text, commence text, game text, ts text, p real, sharp text, h10 int, n10 int, hs int, ns int,
                 opp_ratio real, mismatch int, anchor int, role_up int, dk real, fd real, note text,
                 result text, value real, graded_ts text, primary key(event_id, market, selection, player))""")
    c.execute("""create table if not exists news_lag(event_id text, team text, player_out text, news_ts text,
                 teammate text, market text, book text, moved_ts text, primary key(event_id, player_out, teammate, market, book))""")
    if c.execute("select 1 from sqlite_master where name='candidates'").fetchone():
        cols = {r[1] for r in c.execute("pragma table_info(candidates)")}
        for col, typ in (("result", "text"), ("value", "real"), ("graded_ts", "text")):
            if col not in cols:
                c.execute(f"alter table candidates add column {col} {typ}")


def grade_all(c, now):
    """Settle every ungraded candidate edge and probability leg whose game is over."""
    cut = (now - timedelta(hours=3)).isoformat(timespec="seconds")
    nfl = None
    n = 0
    jobs = []
    if c.execute("select 1 from sqlite_master where name='candidates'").fetchone():
        jobs.append(("candidates", "outcome", c.execute(
            """select rowid, event_id, sport, commence, market, outcome as side, player, line from candidates
               where result is null and commence<? and commence>?""",
            (cut, (now - timedelta(days=LEARN2_DAYS)).isoformat(timespec="seconds"))).fetchall()))
    jobs.append(("prob_legs", "selection", c.execute(
        """select rowid, event_id, sport, commence, market, selection as side, player, line from prob_legs
           where result is null and commence<?""", (cut,)).fetchall()))
    evc = {}
    for table, _, rows in jobs:
        for r in rows:
            ev = evc.get(r["event_id"])
            if ev is None:
                ev = c.execute("select event_id, commence, home, away from events where event_id=?", (r["event_id"],)).fetchone()
                evc[r["event_id"]] = ev or False
            if not ev:
                continue
            if r["sport"] == "NFL" and nfl is None and r["player"]:
                nfl = _nfl_data(c, now)[0]
            try:
                res = settle(c, r["sport"], ev, r["market"], r["side"], r["player"] or "", r["line"], now, nfl)
            except Exception:                                         # noqa: BLE001
                res = None
            if res and res[0]:
                c.execute(f"update {table} set result=?, value=?, graded_ts=? where rowid=?",
                          (res[0], res[1], now.isoformat(timespec="seconds"), r["rowid"]))
                n += 1
    return n


def _l2_bucket(rows, key):
    out = {}
    for r in rows:
        a = out.setdefault(key(r), [0, 0, 0.0, 0.0])
        a[0] += 1
        a[1] += r["result"] == "W"
        a[2] += float(r["fair"] or 0)
        a[3] += (float(r["price"]) - 1) if r["result"] == "W" else -1.0
    return out


def learn_reports(c):
    cand, prob = [], []
    if c.execute("select 1 from sqlite_master where name='candidates'").fetchone():
        rows = c.execute("""select stop, ev, book, sport, player, fair, coalesce(first_price, price) price, result
                            from candidates where result in ('W','L')""").fetchall()
        def fmt(title, d):
            L_ = [title]
            for k, (n, w, f, pnl) in sorted(d.items(), key=lambda kv: -kv[1][0]):
                if n >= 5:
                    L_.append(f"    {k}: {w}/{n} hit ({w / n:.0%}) vs fair {f / n:.0%} | flat ROI {pnl / n:+.1%}")
            return L_
        if rows:
            cand += fmt("  every flagged edge, by what happened to it:",
                        _l2_bucket(rows, lambda r: "soft book led (v1.3 stop)" if "soft book led" in (r["stop"] or "")
                                   else (r["stop"] or "").split(":")[0][:40]))
            cand += fmt("  by edge size:", _l2_bucket(rows, lambda r: "1-2%" if r["ev"] < 0.02 else "2-4%" if r["ev"] < 0.04
                                                      else "4-6%" if r["ev"] < 0.06 else "6%+"))
            cand += fmt("  by sport and type:", _l2_bucket(rows, lambda r: f"{r['sport']} {'props' if r['player'] else 'game lines'}"))
            cand += fmt("  by book:", _l2_bucket(rows, lambda r: r["book"]))
    rows = c.execute("select p, mismatch, anchor, role_up, sport, result from prob_legs where result in ('W','L')").fetchall()
    def pl(label, sel):
        b = [r for r in rows if sel(r)]
        if len(b) >= 5:
            w = sum(r["result"] == "W" for r in b)
            exp = sum(float(r["p"]) for r in b)
            prob.append(f"    {label}: {w}/{len(b)} hit ({w / len(b):.0%}) vs implied {exp / len(b):.0%} "
                        f"| {w - exp:+.1f} hits against the price")
    if rows:
        prob.append("  probability legs, hit rate against the implied chance (the test of the mismatch method):")
        pl("MISMATCH legs", lambda r: r["mismatch"])
        pl("all other legs (control)", lambda r: not r["mismatch"])
        pl("ROLE UP legs (teammate out, better without him)", lambda r: r["role_up"])
        pl("ANCHOR legs (65%+)", lambda r: r["anchor"])
        for sp in ("NBA", "NHL", "NFL"):
            pl(f"{sp} mismatch", lambda r, sp=sp: r["mismatch"] and r["sport"] == sp)
    return cand, prob


def news_hook(c, sport, ev, team, player, status, now):
    """Called by the news scan right after its re-pull. Flags teammates' props where other books moved in
    this pull and a CT book did not, and opens a lag record for every book."""
    _l2_schema(c)
    lines = []
    tn = _l2_nick(team)
    mates = set()
    for pn, tm in c.execute("select player_norm, team from player_team where sport=?", (sport,)):
        if (_l2_nick(tm) == tn or _team_id(sport, tm) == _team_id(sport, team)) and pn != _pnorm(player):
            mates.add(pn)
    if not mates:
        return lines
    news_ts = now.isoformat(timespec="seconds")
    recent = (now - timedelta(minutes=3)).isoformat(timespec="seconds")
    q = c.execute("select book, market, outcome, player, line, price, ts from last_quote where event_id=? and player!=''",
                  (ev["event_id"],)).fetchall()
    by = {}
    for x in q:
        if _pnorm(x["player"]) in mates:
            by.setdefault((x["player"], x["market"]), {}).setdefault(x["book"], []).append(x)
    stale = []
    for (mate, market), books in by.items():
        moved = {bk for bk, rs in books.items() if any(str(r["ts"]) >= recent for r in rs)}
        for bk in books:
            c.execute("insert or ignore into news_lag values(?,?,?,?,?,?,?,?)",
                      (ev["event_id"], team, player, news_ts, mate, market, bk, news_ts if bk in moved else None))
        others = moved - {"draftkings", "fanduel"}
        for bk in ("draftkings", "fanduel"):
            if bk in books and bk not in moved and len(others) >= 2:
                o = next((r for r in books[bk] if r["outcome"] == "Over"), None)
                if o:
                    stale.append(f"• {mate} {PROB_LABEL.get((PROB_STAT.get(sport) or {}).get(market, ''), market)} "
                                 f"{o['line']:g}: {len(others)} books moved, {'DK' if bk == 'draftkings' else 'FD'} still {o['price']:.2f} over")
    if stale:
        lines.append(f"Teammate props not yet moved at DK/FD ({len(stale)}):")
        lines += stale[:6]
    return lines


def news_lag_update(c, now):
    """Fill in when each book first moved after a news event; report median minutes by book."""
    open_ = c.execute("""select rowid, event_id, news_ts, teammate, market, book from news_lag
                         where moved_ts is null and news_ts>?""",
                      ((now - timedelta(hours=8)).isoformat(timespec="seconds"),)).fetchall()
    for r in open_:
        t = c.execute("""select min(ts) from ticks where event_id=? and market=? and player=? and book=? and ts>?""",
                      (r["event_id"], r["market"], r["teammate"], r["book"], r["news_ts"])).fetchone()[0]
        if t:
            c.execute("update news_lag set moved_ts=? where rowid=?", (t, r["rowid"]))
    lag = {}
    for r in c.execute("select book, news_ts, moved_ts from news_lag where moved_ts is not null"):
        try:
            m = (datetime.fromisoformat(r["moved_ts"]) - datetime.fromisoformat(r["news_ts"])).total_seconds() / 60
        except Exception:                                             # noqa: BLE001
            continue
        lag.setdefault(r["book"], []).append(max(m, 0.0))
    never = {r[0]: r[1] for r in c.execute("select book, count(*) from news_lag where moved_ts is null group by book")}
    out = []
    for bk, v in sorted(lag.items(), key=lambda kv: sorted(kv[1])[len(kv[1]) // 2]):
        v = sorted(v)
        out.append(f"    {bk}: median {v[len(v) // 2]:.0f} min to move (n {len(v)}; {never.get(bk, 0)} not moved yet)")
    return out


def learn2_pass():
    now = datetime.now(UTC)
    c = sqlite3.connect(_desk_db(), timeout=30, isolation_level=None)
    c.row_factory = sqlite3.Row
    try:
        c.execute("pragma busy_timeout=30000")
        _l2_schema(c)
        notes = []
        try:
            n = grade_all(c, now)
            notes.append(f"{n} settled")
        except Exception as e:                                        # noqa: BLE001
            notes.append(f"grading failed: {str(e)[:80]}")
        try:
            last = c.execute("select v from meta where k='book_weights_ts'").fetchone()
            if not last or (now - datetime.fromisoformat(last[0])).total_seconds() > 6 * 3600:
                w, rep = book_weights(c, now)
                c.execute("insert or replace into meta(k, v) values('book_weights_ts', ?)", (now.isoformat(timespec="seconds"),))
                c.execute("insert or replace into meta(k, v) values('book_weights_report', ?)", (json.dumps(rep),))
            rep = json.loads((c.execute("select v from meta where k='book_weights_report'").fetchone() or ["[]"])[0])
            _L2["weights"] = rep
            notes.append(f"book weights for {len(rep)} prop markets")
        except Exception as e:                                        # noqa: BLE001
            notes.append(f"book weights failed: {str(e)[:80]}")
        try:
            _L2["cand"], _L2["prob"] = learn_reports(c)
        except Exception as e:                                        # noqa: BLE001
            notes.append(f"reports failed: {str(e)[:80]}")
        try:
            _L2["lag"] = news_lag_update(c, now)
        except Exception as e:                                        # noqa: BLE001
            notes.append(f"news lag failed: {str(e)[:80]}")
        _L2["status"] = f"{now.isoformat(timespec='seconds')} " + ", ".join(notes)
    finally:
        c.close()


def _l2_block():
    L_ = [f"\n\nFAST LEARNING (every {LEARN2_EVERY_SEC // 60} min; grades every flagged edge and probability leg): {_L2['status']}"]
    L_ += _L2["cand"] or ["  no graded candidate edges yet"]
    L_ += _L2["prob"] or ["  no graded probability legs yet"]
    L_.append("  book weights for prop fair prices (1x = average; higher = early price closer to the close):")
    L_ += [f"    {x}" for x in (_L2["weights"] or ["not enough history yet (40+ props per book and market)"])]
    L_.append("  minutes to move teammates' props after a player is ruled out:")
    L_ += _L2["lag"] or ["    no news events recorded yet"]
    return "\n".join(L_) + "\n"


def _l2_loop():
    time.sleep(540)
    while True:
        try:
            learn2_pass()
        except Exception as e:                                        # noqa: BLE001
            _L2["status"] = f"{datetime.now(UTC).isoformat(timespec='seconds')} pass failed: {str(e)[:150]}"
            print(f"[learn2] pass failed: {e}", flush=True)
        time.sleep(LEARN2_EVERY_SEC)


if os.environ.get("LEARN2", "1") != "0":
    import types as _l2types
    sys.modules["kronos_learn2"] = _l2types.SimpleNamespace(news_hook=news_hook, learn2_pass=learn2_pass, settle=settle)
    _orig_edge_block_l2 = _edge_block

    def _edge_block():
        try:
            return _l2_block() + _orig_edge_block_l2()
        except Exception as _e:                                       # noqa: BLE001
            return f"\n\nFAST LEARNING: block failed ({str(_e)[:120]})\n" + _orig_edge_block_l2()

    threading.Thread(target=_l2_loop, daemon=True).start()
    print("[learn2] fast learning active", flush=True)



# ================================================================= fix-v1.3 (2026-11-19): soft-led filter, steam holdout, version lock, grading
# From the 2026-11-19 status review:
#  1) SOFT BOOK LED. Flagged prop edges lose ground before start: Pinnacle moved our way on only 44% of NBA and
#     35% of NHL prop flags (z -3.4 / -3.0), and graded candidates hit 50-51% against a "fair" of 53-54%.
#     A DK/FD price that just moved while the sharp book has not followed is usually the soft book being
#     ahead, not stale. New stop: an edge is skipped when its DK/FD quote moved 1.5pp+ toward our side (or
#     its line moved our way) in the last 2 hours and the sharp book moved less than half as far. Stopped
#     edges stay in the candidate log as "soft book led" and are graded, so the filter is measured both ways.
#  2) VERSION LOCK. The price version stays price-v9 (clock 19/150 NBA, 7/150 NHL). Filters and stops do not
#     bump it; rows carry the filter era in the candidate log instead. Only a change to the fair-price math
#     earns a new version and a fresh 150-bet clock.
#  3) STEAM. The only signal with a real effect in the audit (z +2.0, n 736). Rules v2 R9: a signal needs a
#     100-row holdout before it can steer anything, so steam's holdout starts now on new graded rows. If it
#     repeats (z >= 1.65, same direction), plays require steam from then on. Until then the feed shows the
#     steam vs no-steam split for each price-edge market.
#  4) GRADING. NBA/NHL props stuck on "grading error: '<name>'": the alias cache returned a name that was not in
#     that game's box (KeyError). Now re-matched fresh against the box; a player missing from a complete box
#     with no surname match is voided as inactive (book rules). Settled bets leave the quarantine list.
#  5) Old errors (3+ days) are cleared from the summary so it only shows live problems.
# Railway: SOFT_LED=0 turns the soft-led stop off; STEAM_GATE=0 keeps plays from ever requiring steam.
import json as _v13_json, math as _v13_math, os as _v13_os, sys as _v13_sys, threading as _v13_thr, time as _v13_time
import sqlite3 as _v13_sql
from datetime import datetime as _v13_dt, timedelta as _v13_td, timezone as _v13_tz

V13 = "fix-v1.3.1-2026-11-21"
_V13_UTC = _v13_tz.utc
SOFT_LED_ON = _v13_os.environ.get("SOFT_LED", "1") != "0"
SOFT_LED_PP = float(_v13_os.environ.get("SOFT_LED_PP", "0.015"))      # soft book's move toward our side
SOFT_LED_RATIO = 0.5                                                  # sharp book followed less than half
SOFT_LED_WINDOW_MIN = 120
STEAM_GATE_ON = _v13_os.environ.get("STEAM_GATE", "1") != "0"
_V13 = {"soft_led": 0, "checked": 0, "last": None, "steam": "not run yet", "steam_split": [], "bias": [],
        "cleanup": "not run yet"}


def _v13_db():
    c = _v13_sql.connect(_v13_os.path.join(_v13_os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db"), timeout=60)
    c.row_factory = _v13_sql.Row
    try:
        c.execute("pragma busy_timeout=60000")
    except Exception:                                                  # noqa: BLE001
        pass
    return c


def _v13_ts(x):
    try:
        t = _v13_dt.fromisoformat(str(x).replace("Z", "+00:00"))
        return t if t.tzinfo else t.replace(tzinfo=_V13_UTC)
    except Exception:                                                  # noqa: BLE001
        return None


def _v13_line_better(market, outcome, old, new):
    """+1 when the line moved in this side's favour, -1 against, 0 unchanged/unknown."""
    if old is None or new is None or float(old) == float(new):
        return 0
    up = float(new) > float(old)
    if outcome in ("Over", "Yes"):
        return -1 if up else 1
    if outcome in ("Under", "No"):
        return 1 if up else -1
    if market == "spreads":
        return 1 if up else -1                                        # more points for this side
    return 0


def soft_led(con, event_id, market, outcome, player, soft_book, sharp_book, now):
    """None, or a short reason when the soft book moved toward this side and the sharp book did not follow."""
    lo = (now - _v13_td(minutes=SOFT_LED_WINDOW_MIN)).isoformat(timespec="seconds")
    ticks = con.execute("""select ts, book, line, price from ticks where event_id=? and market=? and outcome=? and player=?
                           and book in (?, ?) and ts>=? order by ts""",
                        (event_id, market, outcome, player or "", soft_book, sharp_book, lo)).fetchall()
    soft = [t for t in ticks if t[1] == soft_book and t[3]]
    if len(soft) < 2:
        return None
    cur = soft[-1]
    prev = next((t for t in reversed(soft[:-1]) if (t[2], t[3]) != (cur[2], cur[3])), None)
    if prev is None:
        return None
    lb = _v13_line_better(market, outcome, prev[2], cur[2])
    if lb < 0:
        return None
    d_soft = (1 / float(prev[3]) - 1 / float(cur[3])) if lb == 0 else SOFT_LED_PP * 2   # + = cheaper for us
    if d_soft < SOFT_LED_PP:
        return None
    sharp = [t for t in ticks if t[1] == sharp_book and t[3]]
    before = [t for t in sharp if t[0] <= prev[0]] or sharp[:1]
    if not sharp or not before:
        d_sharp, sl = 0.0, 0
    else:
        a, b = before[-1], sharp[-1]
        sl = _v13_line_better(market, outcome, a[2], b[2])
        d_sharp = SOFT_LED_PP * 2 if sl > 0 else (1 / float(a[3]) - 1 / float(b[3])) if sl == 0 else -1.0
    if d_sharp >= SOFT_LED_RATIO * d_soft:
        return None
    t_prev = _v13_ts(cur[0])
    ago = f"{(now - t_prev).total_seconds() / 60:.0f}m" if t_prev else "?"
    what = "line" if lb > 0 else f"{d_soft * 100:.1f}pp"
    return f"soft book led: {soft_book} moved {what} our way ({ago} ago), {sharp_book} {max(d_sharp, 0) * 100:.1f}pp"


def _v13_wrap_fresh():
    jl = _v13_sys.modules.get("jerry_live")
    if jl is None or getattr(jl, "_v13_fresh", False) or not hasattr(jl, "fresh_check"):
        return False
    orig = jl.fresh_check

    def fresh_check(con, event_id, market, sharp_book, soft_book, now):
        why = orig(con, event_id, market, sharp_book, soft_book, now)
        if why or not SOFT_LED_ON:
            return why
        try:
            f = _v13_sys._getframe(1)                                 # price_edges(): the row being checked
            r = f.f_locals.get("r")
            if r is None:
                return None
            _V13["checked"] += 1
            led = soft_led(con, event_id, market, r["outcome"], f.f_locals.get("player") or "", soft_book, sharp_book, now)
            if led:
                _V13["soft_led"] += 1
                _V13["last"] = f"{now.isoformat(timespec='minutes')} {r['player'] or market} {r['outcome']}: {led}"
            return led
        except Exception as e:                                         # noqa: BLE001
            _V13["last"] = f"check failed: {str(e)[:100]}"
            return None

    jl.fresh_check, jl._v13_fresh = fresh_check, True
    return True


# ---------------------------------------------------------------- steam holdout + plays gate
def _v13_split(rows, k="steam"):
    vals = [(r[2].get(k), r) for r in rows if isinstance(r[2].get(k), (int, float))]
    hi = [r for v, r in vals if v > 0]
    lo = [r for v, r in vals if v <= 0]
    if len(hi) < 8 or len(lo) < 8:
        return None
    def st(rs):
        return (sum(y - f for y, f, _s, _b in rs) / len(rs), sum(f * (1 - f) for _y, f, _s, _b in rs) / len(rs) ** 2)
    eh, vh = st(hi)
    el, vl = st(lo)
    z = (eh - el) / _v13_math.sqrt(vh + vl) if vh + vl > 0 else 0.0
    return {"n": len(vals), "n_hi": len(hi), "eh": eh, "el": el, "z": z}


def steam_holdout(con, now):
    con.execute("""create table if not exists v13_steam(k text primary key, frozen_ts text, status text, z_hold real,
                   n_hold int, decided_ts text)""")
    row = con.execute("select * from v13_steam where k='steam'").fetchone()
    if row is None:
        con.execute("insert into v13_steam values('steam', ?, 'holdout', null, 0, null)", (now.isoformat(timespec="seconds"),))
        con.commit()
        row = con.execute("select * from v13_steam where k='steam'").fetchone()
    if row["status"] != "holdout":
        return row["status"], row
    hold = getattr(_v13_sys.modules.get("kronos_fix"), "_holdout_rows", None)
    if hold is None:
        return "holdout", row
    rows = [r for r in hold(con, row["frozen_ts"]) if isinstance(r[2].get("steam"), (int, float))]
    sp = _v13_split(rows)
    hn = (_v13_sys.modules.get("kronos_fix").HOLDOUT_N if hasattr(_v13_sys.modules.get("kronos_fix"), "HOLDOUT_N") else 100)
    hz = getattr(_v13_sys.modules.get("kronos_fix"), "HOLDOUT_Z", 1.65)
    if len(rows) < hn or sp is None:
        con.execute("update v13_steam set n_hold=? where k='steam'", (len(rows),))
        con.commit()
        return "holdout", con.execute("select * from v13_steam where k='steam'").fetchone()
    status = "passed" if sp["z"] >= hz else "failed"
    con.execute("update v13_steam set status=?, z_hold=?, n_hold=?, decided_ts=? where k='steam'",
                (status, round(sp["z"], 2), len(rows), now.isoformat(timespec="seconds")))
    con.commit()
    if status == "passed":
        _v13_tg(f"KRONOS: steam passed its holdout (z {sp['z']:+.1f} on {len(rows)} new bets). Plays now require steam.")
    return status, con.execute("select * from v13_steam where k='steam'").fetchone()


def _v13_tg(text):
    try:
        fn = getattr(_v13_sys.modules.get("kronos_fix"), "TG", None)
        return bool(fn and fn(text))
    except Exception:                                                  # noqa: BLE001
        return False


def _v13_steam_on(con, p):
    jr = _v13_sys.modules.get("jerry_reason")
    if jr is None:
        return False
    s = jr.sharp_signal(con, p["event_id"], p["market"], p["outcome"], p.get("player") or "")
    return ((s or {}).get("steam_for") or 0) - ((s or {}).get("steam_against") or 0) > 0


def _v13_wrap_plays():
    kf = _v13_sys.modules.get("kronos_fix")
    if kf is None or getattr(kf, "_v13_plays", False):
        return False
    orig = kf.build_plays

    def build_plays(con, now=None):
        plays, paper_n = orig(con, now)
        if not STEAM_GATE_ON:
            return plays, paper_n
        try:
            r = con.execute("select status from v13_steam where k='steam'").fetchone()
        except Exception:                                              # noqa: BLE001
            r = None
        if not r or r[0] != "passed":
            return plays, paper_n
        keep = [p for p in plays if _v13_steam_on(con, p)]
        kf.STATUS.setdefault("last_build", {})["no_steam"] = len(plays) - len(keep)
        return keep, paper_n + (len(plays) - len(keep))

    kf.build_plays, kf._v13_plays = build_plays, True
    return True


def steam_split_lines(con):
    """Steam vs no steam on graded paper price edges, per market group (what the holdout is testing)."""
    out = []
    groups = {}
    for b in con.execute("""select result, fair_prob, price, signals, sport, market from bets where paper=1 and result in ('W','L')
                            and signals is not null and evidence_kind in ('price','price_adj')"""):
        try:
            sg = _v13_json.loads(b["signals"])
        except Exception:                                              # noqa: BLE001
            continue
        if not isinstance(sg.get("steam"), (int, float)) or not b["fair_prob"]:
            continue
        g = f"{b['sport']} {'props' if str(b['market']).startswith('player_') else 'game lines'}"
        side = "steam" if sg["steam"] > 0 else "no steam"
        a = groups.setdefault((g, side), [0, 0, 0.0, 0.0])
        a[0] += 1
        a[1] += b["result"] == "W"
        a[2] += float(b["fair_prob"])
        a[3] += (float(b["price"]) - 1) if b["result"] == "W" else -1.0
    for (g, side), (n, w, f, u) in sorted(groups.items()):
        if n >= 5:
            out.append(f"    {g} · {side}: {w}-{n - w} | hit {w / n:.0%} vs fair {f / n:.0%} | {u:+.1f}u | ROI {u / n:+.1%} (n {n})")
    return out or ["    not enough graded price edges with a steam reading yet"]


def fair_bias_lines(con):
    """Does 'fair' over-rate our side? Graded candidate edges: hit rate minus fair, overall and by sport/type."""
    if not con.execute("select 1 from sqlite_master where name='candidates'").fetchone():
        return ["    no candidate log"]
    rows = con.execute("""select sport, player, fair, result from candidates where result in ('W','L') and fair>0""").fetchall()
    out, groups = [], {"all flagged edges": rows}
    for r in rows:
        groups.setdefault(f"{r['sport']} {'props' if r['player'] else 'game lines'}", []).append(r)
    for g, rs in groups.items():
        if len(rs) < 30:
            continue
        n = len(rs)
        bias = sum((r["result"] == "W") - float(r["fair"]) for r in rs) / n
        se = _v13_math.sqrt(sum(float(r["fair"]) * (1 - float(r["fair"])) for r in rs)) / n
        out.append(f"    {g}: hit minus fair {bias * 100:+.1f}pp ± {se * 100:.1f} (n {n})"
                   + (" — fair over-rates our side; an edge smaller than this is noise" if bias < -2 * se else ""))
    return out or ["    under 30 graded candidates"]


# ---------------------------------------------------------------- cleanup + loop + feed block
def _v13_cleanup(con, now):
    n_q = con.execute("""delete from grade_quarantine where bet_id in (select id from bets where coalesce(result,'pending')<>'pending')""").rowcount \
        if con.execute("select 1 from sqlite_master where name='grade_quarantine'").fetchone() else 0
    cut = (now - _v13_td(days=3)).isoformat(timespec="seconds")
    old = [r[0] for r in con.execute("select k, v from meta where k like 'error_%'").fetchall()
           if (_v13_ts(str(r[1])[:25].split(" ")[0]) or now) < _v13_ts(cut)]
    for k in old:
        con.execute("delete from meta where k=?", (k,))
    con.commit()
    return f"{now.isoformat(timespec='minutes')} cleared {n_q} settled quarantine rows, {len(old)} old errors"


def _v13_pass():
    now = _v13_dt.now(_V13_UTC)
    c = _v13_db()
    try:
        # v1.3.1: each step runs on its own, so one failure no longer blanks the others
        def _step(key, fn):
            try:
                _V13[key] = fn()
            except Exception as e:                                     # noqa: BLE001
                _V13[key] = f"{key} failed: {str(e)[:150]}" if key in ("cleanup", "steam") else [f"    failed: {str(e)[:150]}"]
                print(f"[v1.3] {key} failed: {e}", flush=True)

        def _steam_status():
            st, row = steam_holdout(c, now)
            if row is None:
                return st
            n_hold = row["n_hold"] or 0
            hn = getattr(_v13_sys.modules.get("kronos_fix"), "HOLDOUT_N", 100)
            z = row["z_hold"]
            zs = f"z {z:+.1f}" if isinstance(z, (int, float)) else "z n/a"
            # build only the message for the current status (z is null while the holdout is still filling)
            if st == "holdout":
                return f"holdout {n_hold}/{hn} new graded bets since {str(row['frozen_ts'])[:16]}Z; plays do not require steam yet"
            if st == "passed":
                return f"PASSED ({zs} on {n_hold} new bets): plays require steam"
            if st == "failed":
                return f"failed holdout ({zs} on {n_hold} new bets): steam stays a logged signal only"
            return st

        _step("cleanup", lambda: _v13_cleanup(c, now))
        _step("steam", _steam_status)
        _step("steam_split", lambda: steam_split_lines(c))
        _step("bias", lambda: fair_bias_lines(c))
    finally:
        c.close()


def _v13_loop():
    for _ in range(120):                                               # modules register at start-up
        if _v13_wrap_fresh() | _v13_wrap_plays():
            pass
        if getattr(_v13_sys.modules.get("jerry_live"), "_v13_fresh", False) and \
                getattr(_v13_sys.modules.get("kronos_fix"), "_v13_plays", False):
            break
        _v13_time.sleep(5)
    print(f"[v1.3] soft-led check {'on' if getattr(_v13_sys.modules.get('jerry_live'), '_v13_fresh', False) else 'NOT INSTALLED'}, "
          f"steam gate {'on' if getattr(_v13_sys.modules.get('kronos_fix'), '_v13_plays', False) else 'NOT INSTALLED'}", flush=True)
    _v13_time.sleep(120)
    while True:
        try:
            _v13_pass()
        except Exception as e:                                         # noqa: BLE001
            _V13["cleanup"] = f"pass failed: {str(e)[:150]}"
            print(f"[v1.3] pass failed: {e}", flush=True)
        _v13_time.sleep(1800)


def _v13_block():
    L_ = ["", "", f"FIX v1.3 ({V13}; price version locked at price-v9, filters no longer reset the 150-bet clock):",
          f"  soft-book-led stop: {'on' if SOFT_LED_ON else 'off (SOFT_LED=0)'} | stopped {_V13['soft_led']} of {_V13['checked']} "
          f"edges checked since start | last: {_V13['last'] or 'none yet'}",
          f"  steam holdout: {_V13['steam']}",
          "  steam vs no steam (graded paper price edges):"]
    L_ += _V13["steam_split"]
    L_.append("  is 'fair' honest? (graded candidate edges; negative = the soft book was right more often than fair said):")
    L_ += _V13["bias"]
    L_.append(f"  cleanup: {_V13['cleanup']}")
    return "\n".join(L_) + "\n"


_orig_edge_block_v13 = _edge_block


def _edge_block():
    try:
        return _v13_block() + _orig_edge_block_v13()
    except Exception as _e:                                            # noqa: BLE001
        return f"\n\nFIX v1.3: block failed ({str(_e)[:120]})\n" + _orig_edge_block_v13()


_v13_thr.Thread(target=_v13_loop, daemon=True).start()
print(f"[v1.3] {V13} loaded", flush=True)


# ================================================================= fix-v1.4 (2026-11-24): honest numbers batch
# Owner asked (2026-11-24) for one consolidated batch after the Jerry check:
#  1) SOCCER CLV. The desk de-vigged a 3-way 1X2 close using only ONE other outcome (a two-way power de-vig),
#     so a 17.0 longshot "closed" at ~35% and every soccer moneyline row showed +18..+22pp CLV. The close is
#     now de-vigged over all three outcomes, and every stored soccer h2h CLV is recomputed once.
#  2) HONEST CLV. "Beat close" on a price edge is mostly the edge we started with (soft price vs Pinnacle fair),
#     so it read 78-96% while results lost. The block below adds the real test: did Pinnacle's no-vig price
#     move toward us between the flag and the close (close fair - fair at flag). The old tables get a warning.
#  3) FAIR HAIRCUT. Graded candidates hit 3.4pp less often than "fair" said (n 1,423). Each edge must now
#     clear the 1.5% minimum AFTER fair is cut by the measured shortfall (lower 1-SE bound, per sport and
#     props/game lines, capped at 4pp). Stopped rows log as "unavailable: fair haircut" so the raw fair keeps
#     being measured — no feedback loop. Filters do not reset the 150-bet clock (price version stays price-v9).
#  4) MODEL LEANS. Models that have not beaten the market's line over 100+ games (all of them today) no longer
#     post Leans on the summary, the edges tab or the game board. They are still logged to paper and graded.
#  5) CREDITS. NBA, NHL and NFL props drop the 6h and 1h pulls (keep 2h/30m/15m/T-5); NBA game lines inside the
#     2-hour window pull every 20 min instead of 10. Saves roughly 160-180 credits a day (~816/day -> ~640/day).
#  6) SIGNAL GRADUATION is shown signal by signal (status + z) so "none yet" can be checked. Logic unchanged:
#     steam is borderline (audit z +2.1, fitted z below 2) and is already in the 100-bet holdout.
# Railway switches: HAIRCUT=0 turns 3 off; HIDE_MODEL_LEANS=0 turns 4 off; NBA_WINDOW_MULT=1 and
# PROP_SLOTS_NBA / PROP_SLOTS_NHL / PROP_SLOTS_NFL = 360,120,60,30,15,5 undo 5.
import math as _v14_math, os as _v14_os, sys as _v14_sys, threading as _v14_thr, time as _v14_time
from datetime import datetime as _v14_dt, timezone as _v14_tz

V14 = "fix-v1.4-2026-11-24"
_V14_UTC = _v14_tz.utc
HAIRCUT_ON = _v14_os.environ.get("HAIRCUT", "1") != "0"
HAIRCUT_CAP = float(_v14_os.environ.get("HAIRCUT_CAP", "0.04"))
HAIRCUT_MIN_N = 150                       # a group below this uses the all-edges haircut
HIDE_LEANS_ON = _v14_os.environ.get("HIDE_MODEL_LEANS", "1") != "0"
NBA_WINDOW_MULT = max(1, int(_v14_os.environ.get("NBA_WINDOW_MULT", "2")))
# 2026-11-24 usage fix: NBA, NHL and NFL props drop the 6h and 1h pulls (2h/30m/15m/T-5 stay; paper and plays
# only log inside 2h). Override per sport in Railway, e.g. PROP_SLOTS_NFL=360,120,60,30,15,5 restores the full set.
_V14_TRIM = "120,30,15,5"
PROP_SLOTS_V14 = {}
for _sp, _dflt in (("NBA", _V14_TRIM), ("NHL", _V14_TRIM), ("NFL", _V14_TRIM)):
    _raw = _v14_os.environ.get(f"PROP_SLOTS_{_sp}", _v14_os.environ.get("NBA_PROP_SLOTS", _dflt) if _sp == "NBA" else _dflt)
    try:
        PROP_SLOTS_V14[_sp] = tuple(int(x) for x in _raw.split(",") if x.strip()) or (120, 30, 15, 5)
    except ValueError:
        PROP_SLOTS_V14[_sp] = (120, 30, 15, 5)
NBA_PROP_SLOTS = PROP_SLOTS_V14["NBA"]
SOCCER_3WAY = ("EPL", "UCL")
_V14 = {"haircut": {}, "haircut_ts": 0.0, "hc_checked": 0, "hc_stopped": 0, "hc_last": None,
        "hidden": 0, "desk": "not patched yet", "repair": "not run yet", "fresh": False}


def _v14_db():
    c = _v14_sql.connect(_v14_os.path.join(_v14_os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db"), timeout=60)
    c.row_factory = _v14_sql.Row
    try:
        c.execute("pragma busy_timeout=60000")
    except Exception:                                                  # noqa: BLE001
        pass
    return c


import sqlite3 as _v14_sql  # noqa: E402


# ---------------------------------------------------------------- 1) 3-way soccer close
def _v14_devig(prices):
    jr = _v14_sys.modules.get("jerry_reason")
    if jr is not None and hasattr(jr, "power_devig"):
        return jr.power_devig(prices)
    raw = [1.0 / p for p in prices if p and p > 1.0]
    if len(raw) < 2:
        return None
    lo, hi = 0.2, 3.0
    for _ in range(80):
        k = (lo + hi) / 2
        s = sum(x ** k for x in raw)
        lo, hi = (k, hi) if s > 1.0 else (lo, k)
    out = [x ** ((lo + hi) / 2) for x in raw]
    return [o / sum(out) for o in out]


def three_way_fair(con, event_id, selection, book, commence, price):
    """No-vig close for one side of a 3-way 1X2 market: the closing book's latest price on EVERY other outcome."""
    others = con.execute("""select distinct outcome from ticks where event_id=? and market='h2h' and coalesce(player,'')=''
                            and book=? and outcome<>? and ts<=?""", (event_id, book, selection, commence)).fetchall()
    if len(others) != 2:
        return None
    ps = [float(price)]
    for (o,) in others:
        r = con.execute("""select price from ticks where event_id=? and market='h2h' and coalesce(player,'')='' and book=?
                           and outcome=? and ts<=? order by ts desc limit 1""", (event_id, book, o, commence)).fetchone()
        if not r or not r[0]:
            return None
        ps.append(float(r[0]))
    fw = _v14_devig(ps)
    return fw[0] if fw else None


def _v14_is_3way(con, b):
    try:
        if b["market"] != "h2h":
            return False
        sp = b["sport"] if "sport" in b.keys() else None
        if sp in SOCCER_3WAY:
            return True
        n = con.execute("""select count(distinct outcome) from ticks where event_id=? and market='h2h'
                           and coalesce(player,'')=''""", (b["event_id"],)).fetchone()[0]
        return n == 3
    except Exception:                                                  # noqa: BLE001
        return False


def _v14_wrap_close_fair(g):
    orig = g.get("_close_fair")
    if orig is None or getattr(orig, "_v14", False):
        return False

    def _close_fair(con, b, c):
        try:
            if con is not None and _v14_is_3way(con, b):
                return three_way_fair(con, b["event_id"], b["selection"], c["book"], b["commence"], c["price"])
        except Exception:                                              # noqa: BLE001
            return None
        return orig(con, b, c)

    _close_fair._v14 = True
    g["_close_fair"] = _close_fair
    return True


def repair_soccer_clv(con):
    """One-time: recompute every stored soccer 1X2 CLV with the 3-way close. clv_valid is left as it was;
    a row whose 3-way close cannot be rebuilt gets clv_pp NULL (no CLV beats a wrong one)."""
    key = "clv_fix_2026_11_24_3way"
    if con.execute("select 1 from meta where k=?", (key,)).fetchone():
        return con.execute("select v from meta where k=?", (key,)).fetchone()[0]
    jr = _v14_sys.modules.get("jerry_reason")
    if jr is None:
        return "waiting for jerry_reason"
    rows = con.execute(f"""select id, event_id, sport, market, selection, line, price, commence, close_book, close_line,
                           close_price, clv_pp from bets where market='h2h' and sport in ({",".join("?" * len(SOCCER_3WAY))})
                           and close_price is not null and clv_pp is not null""", SOCCER_3WAY).fetchall()
    n = fixed = blank = 0
    before, after = [], []
    for b in rows:
        n += 1
        fair = three_way_fair(con, b["event_id"], b["selection"], b["close_book"], b["commence"], b["close_price"])
        v = jr.clv_pp(b["line"], b["price"], b["close_line"], b["close_price"], "h2h", b["selection"],
                      close_fair=fair) if fair is not None else None
        before.append(float(b["clv_pp"]))
        if v is None:
            blank += 1
        else:
            fixed += 1
            after.append(v)
        con.execute("update bets set clv_pp=? where id=?", (v, b["id"]))
    msg = (f"{_v14_dt.now(_V14_UTC).isoformat(timespec='minutes')} {n} soccer 1X2 rows: {fixed} recomputed, {blank} blanked; "
           f"avg CLV {sum(before) / len(before) if before else 0:+.2f}pp -> {sum(after) / len(after) if after else 0:+.2f}pp")
    con.execute("insert or replace into meta(k,v) values(?,?)", (key, msg))
    con.commit()
    return msg


# ---------------------------------------------------------------- 3) fair haircut
def haircut_table(con):
    """{group: (haircut, bias, se, n)} from graded candidates. haircut = shortfall at its 1-SE lower bound."""
    if not con.execute("select 1 from sqlite_master where name='candidates'").fetchone():
        return {}
    cols = {r[1] for r in con.execute("pragma table_info(candidates)")}
    if "result" not in cols:
        return {}
    rows = con.execute("select sport, player, fair, result from candidates where result in ('W','L') and fair>0 and fair<1").fetchall()
    groups = {"all": rows}
    for r in rows:
        groups.setdefault(f"{r['sport']} {'props' if r['player'] else 'game lines'}", []).append(r)
    out = {}
    for g, rs in groups.items():
        n = len(rs)
        if n < 30:
            continue
        bias = sum((r["result"] == "W") - float(r["fair"]) for r in rs) / n
        se = _v14_math.sqrt(sum(float(r["fair"]) * (1 - float(r["fair"])) for r in rs)) / n
        out[g] = (min(max(-bias - se, 0.0), HAIRCUT_CAP), bias, se, n)
    return out


def haircut_for(con, sport, player):
    if _v14_time.time() - _V14["haircut_ts"] > 3600 or not _V14["haircut"]:
        try:
            _V14["haircut"] = haircut_table(con)
        except Exception as e:                                         # noqa: BLE001
            _V14["hc_last"] = f"table failed: {str(e)[:100]}"
        _V14["haircut_ts"] = _v14_time.time()
    t = _V14["haircut"]
    g = t.get(f"{sport} {'props' if player else 'game lines'}")
    if g and g[3] >= HAIRCUT_MIN_N:
        return g[0]
    return t["all"][0] if "all" in t else 0.0


def _v14_wrap_fresh():
    jl = _v14_sys.modules.get("jerry_live")
    if jl is None or getattr(jl, "_v14_fresh", False) or not hasattr(jl, "fresh_check"):
        return False
    if not getattr(jl, "_v13_fresh", False):
        return False                                                   # wrap on top of v1.3, never under it
    orig = jl.fresh_check

    def fresh_check(con, event_id, market, sharp_book, soft_book, now):
        pe = _v14_sys._getframe(1).f_locals                            # price_edges(): the row being checked
        # v1.3's wrapper reads 'r' and 'player' from ITS caller's frame, which is now this one
        r = pe.get("r")
        player = pe.get("player")
        why = orig(con, event_id, market, sharp_book, soft_book, now)
        if why or not HAIRCUT_ON or r is None:
            return why
        try:
            f_use, ev = pe.get("f_use"), pe.get("ev")
            if f_use is None or not r["price"]:
                return None
            _V14["fresh"] = True
            _V14["hc_checked"] += 1
            h = haircut_for(con, ev["sport"] if ev else "", player or "")
            if h <= 0:
                return None
            mins = jl.PRICE_EDGE_MIN_ADJ if pe.get("adj") else jl.PRICE_EDGE_MIN
            ev_cut = float(r["price"]) * (float(f_use) - h) - 1
            if ev_cut < mins:
                _V14["hc_stopped"] += 1
                _V14["hc_last"] = (f"{now.isoformat(timespec='minutes')} {player or market} {r['outcome']} {r['book']} "
                                   f"{r['price']}: EV {float(r['price']) * float(f_use) - 1:+.1%} -> {ev_cut:+.1%} after {h * 100:.1f}pp haircut")
                return f"fair haircut {h * 100:.1f}pp leaves EV {ev_cut:+.1%}"
            return None
        except Exception as e:                                         # noqa: BLE001
            _V14["hc_last"] = f"check failed: {str(e)[:100]}"
            return None

    jl.fresh_check, jl._v14_fresh = fresh_check, True
    return True


# ---------------------------------------------------------------- 4) + 5) desk patches
def _v14_unproven(con, sport, market, player):
    if player:
        return True                                                    # no prop model has a graded record vs the market
    kf = _v14_sys.modules.get("kronos_fix")
    if kf is None or not hasattr(kf, "projection_gate"):
        return True
    ok, _why = kf.projection_gate(con, sport, "totals" if market == "totals" else "spreads")
    return not ok


def _v14_patch_desk(g):
    done = []
    if _v14_wrap_close_fair(g):
        done.append("3-way close")
    slots = g.get("PROP_SLOTS_BY_SPORT")
    if isinstance(slots, dict):
        for _sp, _sl in PROP_SLOTS_V14.items():
            slots[_sp] = _sl
        done.append("prop slots " + ", ".join(f"{k} {'/'.join(str(x) for x in v)}" for k, v in PROP_SLOTS_V14.items()))
    D = g.get("Desk")
    if D is None:
        return done
    if not getattr(D, "_v14", False):
        _due0, _edges0, _board0, _sum0 = D._due, D.edges, D.board, D.summary_text

        def _due(self, con, k, every_min, now):
            if k == "tape_NBA" and every_min == g.get("SHARP_EVERY") and NBA_WINDOW_MULT > 1:
                every_min = every_min * NBA_WINDOW_MULT
            return _due0(self, con, k, every_min, now)

        def edges(self, *a, **kw):
            rows = _edges0(self, *a, **kw)
            if not HIDE_LEANS_ON:
                return rows
            con = g["db"]()
            try:
                keep = [r for r in rows if not _v14_unproven(con, r.get("sport"), r.get("market"), r.get("player"))]
            except Exception:                                          # noqa: BLE001
                keep = rows
            finally:
                con.close()
            _V14["hidden"] = len(rows) - len(keep)
            return keep

        def board(self, sport):
            out = _board0(self, sport)
            if not HIDE_LEANS_ON:
                return out
            con = g["db"]()
            try:
                for e in out:
                    for k, v in (e.get("model") or {}).items():
                        mk = k.split("|", 1)[0]
                        call = str(v.get("call") or "")
                        if (call.startswith("Lean") or call.startswith("Play")) and _v14_unproven(con, sport, mk, ""):
                            v["call"], v["plain"] = "Sit: model unproven (colour only)", None
            except Exception:                                          # noqa: BLE001
                pass
            finally:
                con.close()
            return out

        def summary_text(self):
            t = _sum0(self)
            note = ("  [v1.4: for PRICE EDGES 'beat close' and CLV are mostly the starting edge, not market movement. "
                    "The real test is HONEST CLV in the FIX v1.4 block.]")
            for head in ("PAPER LEDGER (every call auto-logged", "FLAG SCORECARD (paper bets by money flag"):
                i = t.find(head)
                if i >= 0:
                    j = t.find("\n", i)
                    t = t[:j + 1] + note + "\n" + t[j + 1:] if j >= 0 else t + "\n" + note
            if HIDE_LEANS_ON:
                t = t.replace("MODEL EDGES (KRONOS models vs Pinnacle fair price;",
                              f"MODEL EDGES (v1.4: unproven models hidden, {_V14['hidden']} Leans held back; KRONOS models vs Pinnacle fair price;", 1)
            return t

        D._due, D.edges, D.board, D.summary_text, D._v14 = _due, edges, board, summary_text, True
        done += [f"NBA window x{NBA_WINDOW_MULT}", "edges/board filter", "summary notes"]
    return done


# ---------------------------------------------------------------- 2) honest CLV + block
def honest_clv(con):
    """Paper rows with a valid close and a fair-at-flag: did the sharp no-vig price move toward us?"""
    rows = con.execute("""select sport, market, coalesce(player,'') player, coalesce(note,'') note, coalesce(sharp_flag,'NO READ') flag,
                          price, fair_prob, clv_pp, result, pnl, stake from bets where paper=1 and clv_pp is not null
                          and fair_prob is not null and fair_prob>0 and fair_prob<1 and price>1""").fetchall()
    groups, flags = {}, {}
    for r in rows:
        mv = float(r["clv_pp"]) / 100 + 1 / float(r["price"]) - float(r["fair_prob"])
        kind = "price edge" if r["note"].startswith("price edge") else "model"
        fam = "props" if r["player"] else "game lines"
        item = (mv, r)
        groups.setdefault(f"{kind}: all", []).append(item)
        groups.setdefault(f"{kind}: {r['sport']} {fam}", []).append(item)
        if kind == "price edge":
            flags.setdefault(r["flag"], []).append(item)

    def line(name, its):
        n = len(its)
        m = sum(x for x, _ in its) / n
        sd = _v14_math.sqrt(sum((x - m) ** 2 for x, _ in its) / (n - 1)) if n > 1 else 0.0
        z = m / (sd / _v14_math.sqrt(n)) if sd > 0 else 0.0
        tw = sum(x > 0.0005 for x, _ in its) / n
        done = [r for _, r in its if r["result"] in ("W", "L", "P")]
        st = sum(float(r["stake"] or 0) for r in done)
        u = sum(float(r["pnl"] or 0) for r in done)
        rec = f"{sum(r['result'] == 'W' for r in done)}-{sum(r['result'] == 'L' for r in done)}"
        roi = f"{u / st:+.1%}" if st else "n/a"
        verdict = "REAL edge" if z >= 2 else "losing value" if z <= -2 else "not proven"
        return f"    {name}: n {n} | sharp move {m * 100:+.2f}pp (z {z:+.1f}, {tw:.0%} toward us) | {rec} | ROI {roi} | {verdict}"

    out = ["  HONEST CLV (Pinnacle no-vig at close minus at flag, on our side; + = the sharp market agreed with us):"]
    for k in sorted(groups, key=lambda k: (not k.endswith(": all"), k)):
        if len(groups[k]) >= 15:
            out.append(line(k, groups[k]))
    out.append("  same, price edges by money flag (n 15+):")
    for k, its in sorted(flags.items(), key=lambda kv: -len(kv[1])):
        if len(its) >= 15:
            out.append(line(f"[{k}]", its))
    return out


def graduation_lines(con):
    r = con.execute("select v from meta where k='signal_weights'").fetchone()
    if not r:
        return ["  signal graduation: no fit stored yet"]
    try:
        js = _v14_json.loads(r[0])
    except Exception:                                                  # noqa: BLE001
        return ["  signal graduation: unreadable fit"]
    st, z = js.get("status") or {}, js.get("z") or {}
    items = sorted(st.items(), key=lambda kv: -abs(z.get(kv[0], 0)))
    s = "; ".join(f"{k} {v}" + (f" z {z[k]:+.1f}" if k in z and "z " not in v else "") for k, v in items)
    return [f"  signal graduation (fit {js.get('ts', '?')}, {js.get('n_rows', '?')} rows; needs |z| >= 2 in the fitted test): {s}"]


import json as _v14_json  # noqa: E402


def _v14_block():
    L_ = ["", "", f"FIX v1.4 ({V14}; honest-numbers batch):",
          f"  desk patches: {_V14['desk']}",
          f"  soccer 1X2 CLV repair: {_V14['repair']}"]
    t = _V14["haircut"]
    if HAIRCUT_ON:
        hc = ", ".join(f"{g} {v[0] * 100:.1f}pp (hit-fair {v[1] * 100:+.1f}±{v[2] * 100:.1f}, n {v[3]})"
                       for g, v in sorted(t.items(), key=lambda kv: -kv[1][3])) or "not measured yet"
        L_ += [f"  fair haircut: on | {hc}",
               f"    stopped {_V14['hc_stopped']} of {_V14['hc_checked']} edges since start"
               f"{'' if _V14['fresh'] else ' (no edge checked yet)'} | last: {_V14['hc_last'] or 'none yet'}",
               "    EV shown on PRICE EDGES is still the raw number; every listed edge has already cleared the haircut."]
    else:
        L_.append("  fair haircut: off (HAIRCUT=0)")
    L_.append(f"  model Leans: {'hidden unless the projection gate is earned' if HIDE_LEANS_ON else 'shown (HIDE_MODEL_LEANS=0)'}"
              f" | held back at last summary: {_V14['hidden']}")
    c = _v14_db()
    try:
        try:
            L_ += honest_clv(c)
        except Exception as e:                                         # noqa: BLE001
            L_.append(f"  honest CLV failed: {str(e)[:150]}")
        try:
            L_ += graduation_lines(c)
        except Exception as e:                                         # noqa: BLE001
            L_.append(f"  signal graduation failed: {str(e)[:150]}")
    finally:
        c.close()
    return "\n".join(L_) + "\n"


def _v14_loop():
    for _ in range(240):                                               # modules and the desk register at start-up
        g = getattr(_v14_sys.modules.get("__main__"), "__dict__", {})
        if "Desk" in g and "_close_fair" in g and _V14["desk"] == "not patched yet":
            try:
                _V14["desk"] = ", ".join(_v14_patch_desk(g)) or "nothing to patch"
            except Exception as e:                                     # noqa: BLE001
                _V14["desk"] = f"patch failed: {str(e)[:150]}"
        _v14_wrap_fresh()
        if _V14["desk"] != "not patched yet" and getattr(_v14_sys.modules.get("jerry_live"), "_v14_fresh", False):
            break
        _v14_time.sleep(5)
    print(f"[v1.4] desk: {_V14['desk']} | haircut check "
          f"{'on' if getattr(_v14_sys.modules.get('jerry_live'), '_v14_fresh', False) else 'NOT INSTALLED'}", flush=True)
    _v14_time.sleep(60)
    while True:
        if _V14["repair"] in ("not run yet", "waiting for jerry_reason") or _V14["repair"].startswith("failed"):
            c = _v14_db()
            try:
                _V14["repair"] = repair_soccer_clv(c)
            except Exception as e:                                     # noqa: BLE001
                _V14["repair"] = f"failed: {str(e)[:150]}"
            finally:
                c.close()
        _v14_time.sleep(600)


_orig_edge_block_v14 = _edge_block


def _edge_block():
    try:
        return _v14_block() + _orig_edge_block_v14()
    except Exception as _e:                                            # noqa: BLE001
        return f"\n\nFIX v1.4: block failed ({str(_e)[:120]})\n" + _orig_edge_block_v14()


_v14_thr.Thread(target=_v14_loop, daemon=True).start()
print(f"[v1.4] {V14} loaded", flush=True)


# ================================================================= fix-v1.5 (2026-11-24): numbers layer + game sim
# Owner asked (2026-11-24):
#  A) NUMEROLOGY, all sports, expanded. Every upcoming game side and player prop is scanned for number alignments:
#     - significant numbers: master 11/22/33, every repdigit (44, 55 ... 111, 222, 333 ... 1111), karmic 13/14/16/19,
#       7, and round milestones (every 50 and 100). Extra numbers: Railway NUM_EXTRA=23,69 (comma list).
#     - date numerology of the game day (ET): m+d+20+yy, m+d+yy, m+d, all digits, short digits, day of year, days left.
#     - gematria of team, coach and player names in four ciphers (English ordinal, full reduction, reverse ordinal,
#       reverse reduction); a match is a cipher value that equals one of the date values, or a significant number.
#     - milestones: the team's next win number this season (NFL/NBA/NHL), the NFL head coach's next career win
#       (nflverse games since 1999, which covers every active coach's full career except anyone who started earlier),
#       a player's next TD (NFL, this season) or next goal (NHL, this season), a player's season points total
#       crossing a significant number at tonight's line (NBA), and jersey numbers (ESPN rosters, daily).
#     - the line itself: a spread, total or prop line whose whole number is significant.
#     Every alignment is logged with the side it favours and the sharp fair price at the time, then graded from
#     final scores and box scores. A number TYPE earns weight the same way every KRONOS signal does: it must beat
#     the fair price on its own (z >= 2, 200+ graded sides). Earned types shift the sim's win/cover % by their
#     measured effect, shown as "numbers-adjusted". Unearned types are shown, never counted. Plays (rules v2) are
#     untouched: real-money plays still need a DK/FD price edge in a LIVE market.
#  B) SIM on every tracked game, every sport: 10,000 runs from KRONOS's own projected score (not the market's),
#     whole-number projected final, win % (draw % in soccer), cover % and Over/Under % at the sharp line, next to the
#     sharp fair price. NFL/NBA spread uses the measured projection error; NHL/soccer use Poisson goals.
#     (Time of possession needs a play-by-play sim: it stays in the full-analysis pages, not the desk.)
import math as _v15_math, os as _v15_os, re as _v15_re, sys as _v15_sys, threading as _v15_thr, time as _v15_time
import json as _v15_json, sqlite3 as _v15_sql, unicodedata as _v15_ud
from datetime import datetime as _v15_dt, timedelta as _v15_td, timezone as _v15_tz

V15 = "fix-v1.5-2026-11-24"
_V15_UTC = _v15_tz.utc
NUMBERS_ON = _v15_os.environ.get("NUMBERS", "1") != "0"
SIM_ON = _v15_os.environ.get("KRONOS_SIM", "1") != "0"
SIM_N = int(_v15_os.environ.get("SIM_N", "10000"))
NUM_EARN_N, NUM_EARN_Z = 200, 2.0
_V15 = {"numbers": "not run yet", "grade": "not run yet", "rosters": "not run yet", "sim": "not run yet",
        "sim_lines": [], "num_lines": [], "score_lines": []}
try:
    from zoneinfo import ZoneInfo as _v15_Z
    _V15_ET = _v15_Z("America/New_York")
except Exception:                                                      # noqa: BLE001
    _V15_ET = _V15_UTC


def _v15_db():
    c = _v15_sql.connect(_v15_os.path.join(_v15_os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db"), timeout=60)
    c.row_factory = _v15_sql.Row
    try:
        c.execute("pragma busy_timeout=60000")
    except Exception:                                                  # noqa: BLE001
        pass
    return c


def _v15_ts(x):
    try:
        t = _v15_dt.fromisoformat(str(x).replace("Z", "+00:00"))
        return t if t.tzinfo else t.replace(tzinfo=_V15_UTC)
    except Exception:                                                  # noqa: BLE001
        return None


def _v15_norm(s):
    s = _v15_ud.normalize("NFKD", str(s or "")).encode("ascii", "ignore").decode().lower()
    s = _v15_re.sub(r"[^a-z0-9 ]+", " ", s)
    s = _v15_re.sub(r"\b(jr|sr|ii|iii|iv|fc|cf|afc|sc)\b", " ", s)
    return " ".join(s.split())


def _v15_same(a, b):
    a, b = _v15_norm(a), _v15_norm(b)
    if not a or not b:
        return False
    if a == b or a in b or b in a:
        return True
    ta, tb = set(a.split()), set(b.split())
    return len(ta & tb) / max(min(len(ta), len(tb)), 1) >= 0.6


# ---------------------------------------------------------------- number classes
def _v15_extra():
    out = set()
    for x in _v15_os.environ.get("NUM_EXTRA", "").split(","):
        try:
            out.add(int(x.strip()))
        except ValueError:
            pass
    return out


NUM_EXTRA = _v15_extra()


def num_type(n):
    """The class of a significant whole number, or None. Order matters: the most specific class wins."""
    try:
        n = int(n)
    except (TypeError, ValueError):
        return None
    if n <= 0:
        return None
    s = str(n)
    if n in (11, 22, 33):
        return "master"
    if len(s) >= 2 and len(set(s)) == 1:
        return "repdigit"
    if n in (13, 14, 16, 19):
        return "karmic"
    if n == 7:
        return "seven"
    if n in NUM_EXTRA:
        return "extra"
    if n >= 50 and n % 50 == 0:
        return "milestone"
    return None


# ---------------------------------------------------------------- gematria + date numerology
def _v15_red(n):
    while n > 9 and n not in (11, 22, 33):
        n = sum(int(c) for c in str(n))
    return n


def gematria(name):
    """Four standard ciphers on the letters of a name."""
    letters = [c for c in _v15_norm(name) if "a" <= c <= "z"]
    if not letters:
        return {}
    o = [ord(c) - 96 for c in letters]
    return {"ordinal": sum(o), "reduction": sum(_v15_red(v) if v > 9 else v for v in o),
            "reverse": sum(27 - v for v in o), "rev_reduction": sum(_v15_red(27 - v) if 27 - v > 9 else 27 - v for v in o)}


def date_values(dt_et):
    m, d, y = dt_et.month, dt_et.day, dt_et.year
    yy = y % 100
    digits = [int(c) for c in f"{m}{d}{y}"]
    sdig = [int(c) for c in f"{m}{d}{yy}"]
    doy = dt_et.timetuple().tm_yday
    days_in = 366 if (y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)) else 365
    return {"m+d+20+yy": m + d + 20 + yy, "m+d+yy": m + d + yy, "m+d": m + d, "digits": sum(digits),
            "short digits": sum(sdig), "day of year": doy, "days left": days_in - doy}


def name_alignments(name, dvals, who):
    """Cipher values of a name that equal a date value or are significant numbers."""
    out = []
    for cipher, v in gematria(name).items():
        hit_d = [k for k, dv in dvals.items() if dv == v]
        if hit_d:
            out.append(("date-gematria", f"{who} {cipher} {v} = date {hit_d[0]}"))
        t = num_type(v)
        if t:
            out.append((t, f"{who} {cipher} = {v}"))
    return out


# ---------------------------------------------------------------- data: records, coaches, players, rosters
_V15C = {"nfl": None, "nfl_ts": 0.0, "nflw": None, "nflw_ts": 0.0}


def _v15_nfl_games():
    ck = _v15_sys.modules.get("kronos_checklist")
    if ck is None or not hasattr(ck, "games"):
        return [], {}
    if _V15C["nfl"] is None or _v15_time.time() - _V15C["nfl_ts"] > 6 * 3600:
        try:
            _V15C["nfl"] = ck.games()
            _V15C["nfl_ts"] = _v15_time.time()
        except Exception:                                              # noqa: BLE001
            pass
    return _V15C["nfl"] or [], getattr(ck, "NFL_ABBR", {})


def _v15_int(x):
    try:
        return int(float(x))
    except (TypeError, ValueError):
        return None


def nfl_context(team_full, commence):
    """(season wins so far, head coach, coach career wins since 1999) from nflverse games."""
    rows, abbr = _v15_nfl_games()
    ab = abbr.get(team_full)
    if not rows or not ab:
        return None, None, None
    season = commence.year if commence.month >= 3 else commence.year - 1
    day = commence.astimezone(_V15_ET).date().isoformat()
    wins, coach, cw, last_coach = 0, None, 0, None
    for r in rows:
        hs, as_ = _v15_int(r.get("home_score")), _v15_int(r.get("away_score"))
        side = "home" if r.get("home_team") == ab else "away" if r.get("away_team") == ab else None
        if side is None:
            continue
        if str(r.get("gameday", ""))[:10] == day:
            coach = r.get(f"{side}_coach") or coach
        if hs is None or as_ is None or str(r.get("gameday", ""))[:10] >= day:
            continue
        won = (hs > as_) if side == "home" else (as_ > hs)
        if _v15_int(r.get("season")) == season and r.get("game_type", "REG") == "REG" and won:
            wins += 1
        last_coach = r.get(f"{side}_coach") or last_coach
    coach = coach or last_coach
    if coach:
        for r in rows:
            hs, as_ = _v15_int(r.get("home_score")), _v15_int(r.get("away_score"))
            if hs is None or as_ is None or str(r.get("gameday", ""))[:10] >= day:
                continue
            if r.get("home_coach") == coach and hs > as_:
                cw += 1
            elif r.get("away_coach") == coach and as_ > hs:
                cw += 1
    return wins, coach, (cw if coach else None)


def season_wins_box(con, sport, team, commence):
    """NBA/NHL wins this season from stored ESPN/NHL results."""
    start = f"{commence.year if commence.month >= 8 else commence.year - 1}-08-01"
    day = commence.astimezone(_V15_ET).date().isoformat()
    w = n = 0
    for r in con.execute("select home, away, home_score, away_score from game_results where sport=? and game_date>=? and game_date<?",
                         (sport, start, day)):
        if _v15_same(r["home"], team):
            n += 1
            w += (r["home_score"] or 0) > (r["away_score"] or 0)
        elif _v15_same(r["away"], team):
            n += 1
            w += (r["away_score"] or 0) > (r["home_score"] or 0)
    return (w, n) if n else (None, 0)


def season_stat_box(con, sport, player, stat, commence):
    start = f"{commence.year if commence.month >= 8 else commence.year - 1}-08-01"
    day = commence.astimezone(_V15_ET).date().isoformat()
    pn = _v15_norm(player)
    tot, games = 0.0, 0
    for r in con.execute("select stats from box_lines where sport=? and game_date>=? and game_date<? and player_norm=?",
                         (sport, start, day, pn)):
        try:
            v = _v15_json.loads(r["stats"]).get(stat)
        except Exception:                                              # noqa: BLE001
            v = None
        if v is not None:
            tot += float(v)
            games += 1
    return (tot, games) if games else (None, 0)


def _v15_nfl_week_df(season):
    jg = _v15_sys.modules.get("jerry_grade")
    if jg is None:
        return None
    if _V15C["nflw"] is None or _v15_time.time() - _V15C["nflw_ts"] > 3 * 3600:
        p = _v15_os.path.join(getattr(jg, "CACHE", "/data/cache"), f"player_week_{season}.csv.gz")
        try:
            import pandas as _pd
            _V15C["nflw"] = _pd.read_csv(p, low_memory=False) if _v15_os.path.exists(p) else None
        except Exception:                                              # noqa: BLE001
            _V15C["nflw"] = None
        _V15C["nflw_ts"] = _v15_time.time()
    return _V15C["nflw"]


def _v15_name_col(df):
    for c in ("player_display_name", "player_name", "full_name", "name"):
        if c in df.columns:
            return c
    return None


def nfl_player_tds(player, season, before_week):
    df = _v15_nfl_week_df(season)
    if df is None or "week" not in df.columns:
        return None
    nc = _v15_name_col(df)
    if not nc:
        return None
    pn = _v15_norm(player)
    sub = df[(df[nc].map(_v15_norm) == pn) & (df["week"] < before_week)]
    if "season" in df.columns:
        sub = sub[sub["season"] == season]
    if sub.empty:
        return None
    tot = 0.0
    for c in ("rushing_tds", "receiving_tds"):
        if c in sub.columns:
            tot += float(sub[c].fillna(0).sum())
    return int(tot)


ESPN_PATH = {"NFL": "football/nfl", "NBA": "basketball/nba", "NHL": "hockey/nhl", "EPL": "soccer/eng.1",
             "UCL": "soccer/uefa.champions"}


def _v15_get_json(url, timeout=20):
    import requests
    r = requests.get(url, timeout=timeout, headers={"User-Agent": "Mozilla/5.0 (KRONOS desk)"})
    r.raise_for_status()
    return r.json()


def refresh_rosters(con, now, get=_v15_get_json):
    """Jersey numbers from ESPN team rosters, once a day per sport. Free endpoint, no Odds API credits."""
    con.execute("""create table if not exists num_roster(sport text, team text, player text, player_norm text, jersey int,
                   ts text, primary key(sport, player_norm))""")
    done = []
    for sp, path in ESPN_PATH.items():
        last = con.execute("select max(ts) from num_roster where sport=?", (sp,)).fetchone()[0]
        if last and (_v15_ts(last) or now) > now - _v15_td(hours=24):
            continue
        n = 0
        try:
            teams = get(f"https://site.api.espn.com/apis/site/v2/sports/{path}/teams?limit=100")
            tl = [t.get("team", t) for lg in teams.get("sports", [{}])[0].get("leagues", [{}]) for t in lg.get("teams", [])]
        except Exception:                                              # noqa: BLE001
            tl = []
        for t in tl:
            con.commit()                               # fix-v2.0.4: was one save per sport (32 ESPN calls with the database locked)
            try:
                js = get(f"https://site.api.espn.com/apis/site/v2/sports/{path}/teams/{t['id']}/roster")
            except Exception:                                          # noqa: BLE001
                continue
            ath = []
            for a in js.get("athletes", []) or []:
                ath.extend(a.get("items", []) if isinstance(a, dict) and "items" in a else [a])
            for a in ath:
                nm = a.get("fullName") or a.get("displayName")
                j = _v15_int(a.get("jersey"))
                if nm and j is not None:
                    con.execute("insert or replace into num_roster values(?,?,?,?,?,?)",
                                (sp, t.get("displayName", ""), nm, _v15_norm(nm), j, now.isoformat(timespec="seconds")))
                    n += 1
        con.commit()
        done.append(f"{sp} {n}")
    return ", ".join(done) or "up to date"


def jersey_of(con, sport, player):
    r = con.execute("select jersey from num_roster where sport=? and player_norm=?", (sport, _v15_norm(player))).fetchone()
    return r[0] if r else None


# ---------------------------------------------------------------- fair prices
def _v15_devig(prices):
    jr = _v15_sys.modules.get("jerry_reason")
    if jr is not None and hasattr(jr, "power_devig"):
        return jr.power_devig(prices)
    raw = [1.0 / p for p in prices if p and p > 1]
    return [x / sum(raw) for x in raw] if len(raw) >= 2 else None


SHARP_ORDER = ("pinnacle", "betonlineag", "lowvig", "betfair_ex_eu")


def game_fairs(con, event_id):
    """{(market, outcome): (line, fair)} from the sharpest book quoting the market."""
    out = {}
    q = [dict(r) for r in con.execute("""select market, outcome, line, book, price from last_quote where event_id=?
                                         and coalesce(player,'')='' and market in ('h2h','spreads','totals')""", (event_id,))]
    for mk in ("h2h", "spreads", "totals"):
        for bk in SHARP_ORDER:
            rs = [r for r in q if r["market"] == mk and r["book"] == bk and r["price"]]
            if mk == "h2h" and len(rs) in (2, 3) or mk != "h2h" and len(rs) == 2:
                fw = _v15_devig([r["price"] for r in rs])
                if fw:
                    for r, f in zip(rs, fw):
                        out[(mk, r["outcome"])] = (r["line"], f)
                break
    return out


def prop_fairs(con, event_id):
    """{(market, player, outcome): (line, fair)}: average de-vig across books quoting both sides at one line."""
    q = [dict(r) for r in con.execute("""select market, player, outcome, line, book, price from last_quote where event_id=?
                                         and coalesce(player,'')<>''""", (event_id,))]
    by = {}
    for r in q:
        by.setdefault((r["market"], r["player"], r["book"], r["line"]), {})[r["outcome"]] = r["price"]
    acc = {}
    for (mk, pl, bk, ln), sides in by.items():
        if len(sides) != 2:
            continue
        ks = list(sides)
        fw = _v15_devig([sides[k] for k in ks])
        if not fw:
            continue
        for k, f in zip(ks, fw):
            acc.setdefault((mk, pl, k, ln), []).append(f)
    out = {}
    for (mk, pl, k, ln), fs in acc.items():
        key = (mk, pl, k)
        if key not in out or len(fs) > out[key][2]:
            out[key] = (ln, sum(fs) / len(fs), len(fs))
    return {k: (v[0], v[1]) for k, v in out.items()}


# ---------------------------------------------------------------- the scan
NBA_STAT = {"player_points": "pts", "player_rebounds": "reb", "player_assists": "ast", "player_blocks": "blk",
            "player_threes": "fg3m"}
NHL_STAT = {"player_goals": "goals", "player_shots_on_goal": "sog", "player_points": "points", "player_assists": "assists"}


def _v15_ensure(con):
    con.execute("""create table if not exists num_signals(event_id text, sport text, commence text, market text, outcome text,
                   player text, line real, fair real, hits text, types text, ts text, result text, graded_ts text,
                   primary key(event_id, market, outcome, player))""")
    con.execute("""create table if not exists kronos_sim(event_id text primary key, sport text, home text, away text,
                   commence text, home_score int, away_score int, p_home real, p_draw real, p_away real, spread_line real,
                   p_home_cover real, total_line real, p_over real, fair_home real, fair_home_cover real, fair_over real,
                   n int, ts text)""")
    con.execute("""create table if not exists num_roster(sport text, team text, player text, player_norm text, jersey int,
                   ts text, primary key(sport, player_norm))""")


def team_hits(con, sport, team, commence, dvals):
    hits = list(name_alignments(team, dvals, team))
    nick = team.split()[-1] if team.split() else team
    if nick != team:
        hits += [(t, d) for t, d in name_alignments(nick, dvals, nick) if t == "date-gematria"]
    try:
        hits += _v15_team_milestones(con, sport, team, commence, dvals)
    except Exception:                                                  # noqa: BLE001
        pass
    return hits


def _v15_team_milestones(con, sport, team, commence, dvals):
    hits = []
    if sport == "NFL":
        w, coach, cw = nfl_context(team, commence)
        if w is not None and num_type(w + 1):
            hits.append((num_type(w + 1), f"{team} going for win #{w + 1} this season"))
        if coach:
            hits += [(t, d) for t, d in name_alignments(coach, dvals, f"coach {coach}") if t == "date-gematria"]
            if cw is not None and num_type(cw + 1):
                hits.append((num_type(cw + 1), f"coach {coach} going for career win #{cw + 1}"))
    elif sport in ("NBA", "NHL"):
        w, n = season_wins_box(con, sport, team, commence)
        if w is not None and num_type(w + 1):
            hits.append((num_type(w + 1), f"{team} going for win #{w + 1} this season ({n} games on file)"))
    return hits


def player_hits(con, sport, player, market, line, commence, dvals):
    hits = [(t, d) for t, d in name_alignments(player, dvals, player) if t == "date-gematria"]
    j = jersey_of(con, sport, player)
    if j is not None:
        if num_type(j):
            hits.append((num_type(j), f"{player} wears #{j}"))
        dk = [k for k, v in dvals.items() if v == j]
        if dk:
            hits.append(("date-gematria", f"{player} #{j} = date {dk[0]}"))
    if line is not None and num_type(int(float(line))):
        hits.append((num_type(int(float(line))), f"line {line}"))
    try:
        if sport == "NFL" and market == "player_anytime_td":
            ck = _v15_sys.modules.get("jerry_grade")
            wk = ck.nfl_week_of(commence.isoformat()) if ck and hasattr(ck, "nfl_week_of") else None
            if isinstance(wk, tuple):                                  # v1.5.2: (season, week) -> week
                wk = wk[1]
            season = commence.year if commence.month >= 3 else commence.year - 1
            td = nfl_player_tds(player, season, wk) if wk else None
            if td is not None and num_type(td + 1):
                hits.append((num_type(td + 1), f"{player} going for TD #{td + 1} this season"))
        elif sport == "NHL" and market in ("player_goals", "player_points"):
            stat = NHL_STAT[market]
            tot, _g = season_stat_box(con, sport, player, stat, commence)
            if tot is not None and num_type(int(tot) + 1):
                hits.append((num_type(int(tot) + 1), f"{player} going for {stat[:-1] if stat.endswith('s') else stat} #{int(tot) + 1} this season"))
        elif sport == "NBA" and market in NBA_STAT and line is not None:
            tot, _g = season_stat_box(con, sport, player, NBA_STAT[market], commence)
            if tot is not None:
                lo, hi = int(tot) + 1, int(tot + float(line)) + 1
                cross = [n for n in range(lo, hi + 1) if num_type(n) in ("master", "repdigit", "milestone")]
                if cross:
                    hits.append((num_type(cross[-1]), f"{player} season {NBA_STAT[market]} {int(tot)} -> {cross[-1]} reachable at the line"))
    except Exception:                                                  # noqa: BLE001
        pass
    return hits


def _v15_types(hits):
    return ",".join(sorted({t for t, _d in hits}))


def scan_numbers(con, now):
    """Log every number alignment for games in the next 48h with the fair price at the time. Locked at start."""
    _v15_ensure(con)
    hi = (now + _v15_td(hours=48)).isoformat(timespec="seconds")
    evs = [dict(r) for r in con.execute("select event_id, sport, home, away, commence from events where commence>? and commence<?",
                                        (now.isoformat(timespec="seconds"), hi))]
    n_side = n_prop = 0
    lines = []
    for ev in evs:
        c = _v15_ts(ev["commence"])
        if c is None or ev["sport"] not in ("NFL", "NBA", "NHL", "EPL", "UCL", "UFC"):
            continue
        dvals = date_values(c.astimezone(_V15_ET))
        fairs = game_fairs(con, ev["event_id"])
        per_team = {}
        for team in (ev["home"], ev["away"]):
            per_team[team] = team_hits(con, ev["sport"], team, c, dvals)
        sp = fairs.get(("spreads", ev["home"]))
        tot = fairs.get(("totals", "Over"))
        line_hits = []
        if sp and sp[0] is not None and num_type(int(abs(float(sp[0])))):
            line_hits.append((num_type(int(abs(float(sp[0])))), f"spread {abs(float(sp[0])):g}"))
        if tot and tot[0] is not None and num_type(int(float(tot[0]))):
            line_hits.append((num_type(int(float(tot[0]))), f"total {float(tot[0]):g}"))
        for team, hits in per_team.items():
            for mk in ("h2h", "spreads"):
                f = fairs.get((mk, team))
                if not f or not hits:
                    continue
                con.execute("""insert into num_signals(event_id, sport, commence, market, outcome, player, line, fair, hits, types, ts)
                               values(?,?,?,?,?,'',?,?,?,?,?) on conflict(event_id, market, outcome, player) do update set
                               line=excluded.line, fair=excluded.fair, hits=excluded.hits, types=excluded.types, ts=excluded.ts
                               where num_signals.result is null""",
                            (ev["event_id"], ev["sport"], ev["commence"], mk, team, f[0], round(f[1], 4),
                             _v15_json.dumps([d for _t, d in hits]), _v15_types(hits), now.isoformat(timespec="seconds")))
                n_side += 1
        pf = prop_fairs(con, ev["event_id"])
        prop_lines = []
        for (mk, pl, oc), (ln, f) in pf.items():
            if oc not in ("Over", "Yes"):
                continue
            hits = player_hits(con, ev["sport"], pl, mk, ln, c, dvals)
            if not hits:
                continue
            con.execute("""insert into num_signals(event_id, sport, commence, market, outcome, player, line, fair, hits, types, ts)
                           values(?,?,?,?,?,?,?,?,?,?,?) on conflict(event_id, market, outcome, player) do update set
                           line=excluded.line, fair=excluded.fair, hits=excluded.hits, types=excluded.types, ts=excluded.ts
                           where num_signals.result is null""",
                        (ev["event_id"], ev["sport"], ev["commence"], mk, oc, pl, ln, round(f, 4),
                         _v15_json.dumps([d for _t, d in hits]), _v15_types(hits), now.isoformat(timespec="seconds")))
            n_prop += 1
            if any(t != "date-gematria" for t, _d in hits) or len(hits) >= 2:
                prop_lines.append(f"{pl} {oc} {'' if ln is None else ln} {mk.replace('player_', '')}: " + "; ".join(d for _t, d in hits[:3]))
        if any(per_team.values()) or line_hits:
            when = c.astimezone(_V15_ET).strftime("%a %m/%d %I:%M%p ET")
            lines.append(f"  {ev['sport']} {when} {ev['away']} @ {ev['home']} | date {dvals['m+d+20+yy']}/{dvals['m+d+yy']}/{dvals['digits']}")
            for team, hits in per_team.items():
                if hits:
                    lines.append(f"     {team}: " + "; ".join(d for _t, d in hits[:6]))
            if line_hits:
                lines.append("     lines: " + "; ".join(d for _t, d in line_hits))
            for pl_ in prop_lines[:6]:
                lines.append(f"     prop {pl_}")
    con.commit()
    _V15["num_lines"] = lines[:120]
    return f"{now.isoformat(timespec='minutes')} {len(evs)} games, {n_side} team sides and {n_prop} props with alignments logged"


# ---------------------------------------------------------------- grading
def _v15_settle_side(market, outcome, line, home, away, hs, as_):
    if hs is None or as_ is None:
        return None
    if market == "h2h":
        if outcome == "Draw":
            return "W" if hs == as_ else "L"
        mine, theirs = (hs, as_) if _v15_same(outcome, home) else (as_, hs) if _v15_same(outcome, away) else (None, None)
        if mine is None:
            return None
        return "W" if mine > theirs else "L" if mine < theirs else "P"
    if market == "spreads" and line is not None:
        if abs(float(line) * 4) % 2 == 1:
            return None                                                # quarter (Asian) lines: not graded here
        mine, theirs = (hs, as_) if _v15_same(outcome, home) else (as_, hs) if _v15_same(outcome, away) else (None, None)
        if mine is None:
            return None
        m = mine + float(line) - theirs
        return "W" if m > 0 else "L" if m < 0 else "P"
    return None


def _v15_final(con, ev):
    r = con.execute("select home_score, away_score from final_scores where event_id=?", (ev["event_id"],)).fetchone() \
        if con.execute("select 1 from sqlite_master where name='final_scores'").fetchone() else None
    if r and r[0] is not None:
        return float(r[0]), float(r[1])
    if ev["sport"] in ("NBA", "NHL") and con.execute("select 1 from sqlite_master where name='game_results'").fetchone():
        c = _v15_ts(ev["commence"])
        days = {(c - _v15_td(hours=8)).astimezone(_V15_ET).date().isoformat(), c.astimezone(_V15_ET).date().isoformat()}
        for g in con.execute(f"select home, away, home_score, away_score from game_results where sport=? and game_date in ({','.join('?' * len(days))})",
                             (ev["sport"], *days)):
            if _v15_same(g["home"], ev["home"]) and _v15_same(g["away"], ev["away"]):
                return float(g["home_score"]), float(g["away_score"])
    return None


def _v15_prop_value(con, row):
    sport, mk = row["sport"], row["market"]
    c = _v15_ts(row["commence"])
    if sport in ("NBA", "NHL"):
        stat = (NBA_STAT if sport == "NBA" else NHL_STAT).get(mk)
        if not stat:
            return None
        days = {(c - _v15_td(hours=8)).astimezone(_V15_ET).date().isoformat(), c.astimezone(_V15_ET).date().isoformat()}
        r = con.execute(f"select stats from box_lines where sport=? and player_norm=? and game_date in ({','.join('?' * len(days))})",
                        (sport, _v15_norm(row["player"]), *days)).fetchone()
        if not r:
            return None
        st = _v15_json.loads(r["stats"])
        if st.get("played") is False:
            return "V"
        return st.get(stat)
    if sport == "NFL":
        jg = _v15_sys.modules.get("jerry_grade")
        if jg is None:
            return None
        season = c.year if c.month >= 3 else c.year - 1
        wk = jg.nfl_week_of(row["commence"]) if hasattr(jg, "nfl_week_of") else None
        if isinstance(wk, tuple):                                      # v1.5.2: nfl_week_of returns (season, week)
            wk = wk[1]
        df = _v15_nfl_week_df(season)
        if df is None or wk is None:
            return None
        nc = _v15_name_col(df)
        sub = df[(df[nc].map(_v15_norm) == _v15_norm(row["player"])) & (df["week"] == wk)] if nc else None
        if sub is None or sub.empty:
            return None
        col, _style = getattr(jg, "NFL_PROP_COLUMN", {}).get(mk, (None, None))
        if col == "_anytime_td":
            return sum(float(sub.iloc[0].get(k) or 0) for k in ("rushing_tds", "receiving_tds"))
        return float(sub.iloc[0].get(col)) if col and col in sub.columns else None
    return None


def grade_numbers(con, now):
    _v15_ensure(con)
    cut = (now - _v15_td(hours=4)).isoformat(timespec="seconds")
    old = (now - _v15_td(days=8)).isoformat(timespec="seconds")
    rows = [dict(r) for r in con.execute("select * from num_signals where result is null and commence<? and commence>?", (cut, old))]
    jg = _v15_sys.modules.get("jerry_grade")
    g = 0
    for r in rows:
        ev = con.execute("select event_id, sport, home, away, commence from events where event_id=?", (r["event_id"],)).fetchone()
        if not ev:
            continue
        res = None
        if not r["player"]:
            fs = _v15_final(con, dict(ev))
            if fs:
                res = _v15_settle_side(r["market"], r["outcome"], r["line"], ev["home"], ev["away"], fs[0], fs[1]) or "X"
        else:
            v = _v15_prop_value(con, r)
            if v == "V":
                res = "V"
            elif v is not None and jg is not None and hasattr(jg, "settle_prop"):
                res = jg.settle_prop(r["market"], r["outcome"], r["line"], v)
        if res:
            con.execute("update num_signals set result=?, graded_ts=? where event_id=? and market=? and outcome=? and player=?",
                        (res, now.isoformat(timespec="seconds"), r["event_id"], r["market"], r["outcome"], r["player"]))
            g += 1
    stale = con.execute("update num_signals set result='X' where result is null and commence<=?", (old,)).rowcount
    con.commit()
    return f"{now.isoformat(timespec='minutes')} graded {g} of {len(rows)} due ({stale} too old to grade)"


def number_scorecard(con):
    """Per number type: graded sides carrying it, hit rate minus fair (beat the price?), z, earned or not."""
    _v15_ensure(con)
    rows = [dict(r) for r in con.execute("select types, fair, result from num_signals where result in ('W','L') and fair>0 and fair<1")]
    out, eff = [], {}
    if not rows:
        return ["  no graded alignments yet (games grade ~4h after the final)"], eff
    types = sorted({t for r in rows for t in (r["types"] or "").split(",") if t})
    for t in types + ["ANY"]:
        sub = rows if t == "ANY" else [r for r in rows if t in (r["types"] or "").split(",")]
        n = len(sub)
        if n == 0:
            continue
        d = sum((r["result"] == "W") - r["fair"] for r in sub) / n
        se = _v15_math.sqrt(sum(r["fair"] * (1 - r["fair"]) for r in sub)) / n
        z = d / se if se > 0 else 0.0
        w = sum(r["result"] == "W" for r in sub)
        earned = n >= NUM_EARN_N and z >= NUM_EARN_Z
        if earned and t != "ANY":
            eff[t] = d
        tag = "EARNED: shifts the sim" if earned else ("hurting (z <= -2)" if z <= -2 and n >= 50 else f"not proven ({n}/{NUM_EARN_N}, needs z >= {NUM_EARN_Z:g})")
        out.append(f"  {t}: {w}/{n} hit ({w / n:.0%}) vs fair {sum(r['fair'] for r in sub) / n:.0%} | beat the price by {d * 100:+.1f}pp (z {z:+.1f}) | {tag}")
    return out, eff


# ---------------------------------------------------------------- B) the sim
_V15_SD = {"NFL": (13.5, 13.5), "NBA": (14.0, 19.0)}           # margin, total sd fallbacks


def _v15_sds(con, sport):
    jr = _v15_sys.modules.get("jerry_reason")
    try:
        v = (jr.grade_spins(con) or {}).get(sport) if jr is not None else None
    except Exception:                                                  # noqa: BLE001
        v = None
    sm, st = _V15_SD.get(sport, (13.5, 13.5))
    if v and (v.get("games") or 0) >= 30:
        if v.get("margin_mae_jerry"):
            sm = float(v["margin_mae_jerry"]) * 1.2533
        if v.get("total_mae_jerry"):
            st = float(v["total_mae_jerry"]) * 1.2533
    return sm, st


def sim_game(sport, home_pts, away_pts, spread_home, total, sds=None, n=SIM_N, seed=11):
    import numpy as _np
    rng = _np.random.default_rng(seed)
    if sport in ("NHL", "EPL", "UCL"):
        h = rng.poisson(max(home_pts, 0.05), n).astype(float)
        a = rng.poisson(max(away_pts, 0.05), n).astype(float)
    else:
        sm, st = sds or _V15_SD.get(sport, (13.5, 13.5))
        vm, vt = sm ** 2, st ** 2
        var = (vm + vt) / 4
        rho = max(min((vt - vm) / (vt + vm), 0.9), -0.9)
        cov = [[var, rho * var], [rho * var, var]]
        hs = rng.multivariate_normal([home_pts, away_pts], cov, n)
        h, a = _np.maximum(_np.round(hs[:, 0]), 0), _np.maximum(_np.round(hs[:, 1]), 0)
    m, t = h - a, h + a
    if sport in ("EPL", "UCL"):
        p_home, p_draw, p_away = float((m > 0).mean()), float((m == 0).mean()), float((m < 0).mean())
    else:
        tie = float((m == 0).mean())                                    # NFL/NHL overtime (NBA ties are rounding): coin flip
        p_home, p_draw, p_away = float((m > 0).mean()) + tie / 2, 0.0, float((m < 0).mean()) + tie / 2
    out = {"home": int(round(float(_np.median(h)))), "away": int(round(float(_np.median(a)))),
           "p_home": p_home, "p_draw": p_draw, "p_away": p_away, "n": n}
    if out["home"] == out["away"] and sport not in ("EPL", "UCL"):
        if p_home >= p_away:
            out["home"] += 1
        else:
            out["away"] += 1
    if spread_home is not None:
        cv = m + float(spread_home)
        dec = float((cv != 0).mean())
        out["p_home_cover"] = float((cv > 0).mean()) / dec if dec else None
    if total is not None:
        dec = float((t != float(total)).mean())
        out["p_over"] = float((t > float(total)).mean()) / dec if dec else None
    return out


def run_sims(con, now):
    _v15_ensure(con)
    if not con.execute("select 1 from sqlite_master where name='jerry_numbers'").fetchone():
        return "no projections table yet"
    hi = (now + _v15_td(days=4)).isoformat(timespec="seconds")
    rows = [dict(r) for r in con.execute("""select event_id, sport, home, away, commence, home_pts, away_pts from jerry_numbers
                                            where commence>? and commence<? and home_pts is not null and away_pts is not null
                                            order by commence""", (now.isoformat(timespec="seconds"), hi))]
    _o, eff = number_scorecard(con)
    sds_cache, lines = {}, []
    for r in rows:
        sp = r["sport"]
        if sp not in sds_cache and sp in ("NFL", "NBA"):
            sds_cache[sp] = _v15_sds(con, sp)
        f = game_fairs(con, r["event_id"])
        s_home = f.get(("spreads", r["home"]))
        t_over = f.get(("totals", "Over"))
        res = sim_game(sp, float(r["home_pts"]), float(r["away_pts"]), s_home[0] if s_home else None,
                       t_over[0] if t_over else None, sds_cache.get(sp))
        fh = f.get(("h2h", r["home"]))
        con.execute("insert or replace into kronos_sim values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    (r["event_id"], sp, r["home"], r["away"], r["commence"], res["home"], res["away"], res["p_home"],
                     res["p_draw"], res["p_away"], s_home[0] if s_home else None, res.get("p_home_cover"),
                     t_over[0] if t_over else None, res.get("p_over"), fh[1] if fh else None,
                     s_home[1] if s_home else None, t_over[1] if t_over else None, res["n"], now.isoformat(timespec="seconds")))
        c = _v15_ts(r["commence"]).astimezone(_V15_ET).strftime("%a %m/%d %I:%M%p ET")
        win = (f"{r['home']} {res['p_home']:.0%} / draw {res['p_draw']:.0%} / {r['away']} {res['p_away']:.0%}"
               if sp in ("EPL", "UCL") else f"{r['home']} win {res['p_home']:.0%}")
        if fh:
            win += f" (fair {fh[1]:.0%})"
        L = [f"  {sp} {c} {r['away']} @ {r['home']} | KRONOS sim {r['away']} {res['away']} - {r['home']} {res['home']} | {win}"]
        bits = []
        if s_home and res.get("p_home_cover") is not None:
            bits.append(f"{r['home']} {float(s_home[0]):+g} covers {res['p_home_cover']:.0%} (fair {s_home[1]:.0%})")
        if t_over and res.get("p_over") is not None:
            bits.append(f"total {float(t_over[0]):g}: Over {res['p_over']:.0%} / Under {1 - res['p_over']:.0%} (fair Over {t_over[1]:.0%})")
        if eff:
            ns = con.execute("select outcome, market, types from num_signals where event_id=? and coalesce(player,'')='' and market in ('h2h','spreads')",
                             (r["event_id"],)).fetchall()
            adj = []
            for x in ns:
                sh = sum(eff.get(t, 0.0) for t in (x["types"] or "").split(","))
                if sh:
                    base = res["p_home"] if x["market"] == "h2h" and x["outcome"] == r["home"] else \
                        res["p_away"] if x["market"] == "h2h" else \
                        (res.get("p_home_cover") if x["outcome"] == r["home"] else 1 - (res.get("p_home_cover") or 0.5))
                    if base is not None:
                        adj.append(f"{x['outcome']} {x['market'].replace('h2h', 'win').replace('spreads', 'cover')} "
                                   f"{min(max(base + sh, 0.01), 0.99):.0%} numbers-adjusted")
            if adj:
                bits.append("; ".join(adj))
        if bits:
            L.append("     " + " | ".join(bits))
        lines += L
    con.commit()
    _V15["sim_lines"] = lines[:160]
    return f"{now.isoformat(timespec='minutes')} {len(rows)} games x {SIM_N:,} runs"


# ---------------------------------------------------------------- loop + feed block
def _v15_pass():
    now = _v15_dt.now(_V15_UTC)
    c = _v15_db()
    try:
        def step(key, fn):
            try:
                _V15[key] = fn()
            except Exception as e:                                     # noqa: BLE001
                _V15[key] = f"failed: {str(e)[:150]}"
                print(f"[v1.5] {key} failed: {e}", flush=True)
        if NUMBERS_ON:
            step("rosters", lambda: refresh_rosters(c, now))
            step("numbers", lambda: scan_numbers(c, now))
            step("grade", lambda: grade_numbers(c, now))
            try:
                _V15["score_lines"] = number_scorecard(c)[0]
            except Exception as e:                                     # noqa: BLE001
                _V15["score_lines"] = [f"  scorecard failed: {str(e)[:150]}"]
        if SIM_ON:
            step("sim", lambda: run_sims(c, now))
    finally:
        c.close()


def _v15_loop():
    _v15_time.sleep(240)                                               # after the desk's first pulls and model run
    while True:
        try:
            _v15_pass()
        except Exception as e:                                         # noqa: BLE001
            print(f"[v1.5] pass failed: {e}", flush=True)
        _v15_time.sleep(int(_v15_os.environ.get("NUMBERS_EVERY_SEC", "1800")))


def _v15_block():
    L_ = ["", "", f"KRONOS SIM ({V15}; {SIM_N:,} runs per game from KRONOS's own projection, at the sharp line; fair = sharp no-vig): {_V15['sim']}"]
    L_ += _V15["sim_lines"] or ["  no games simulated yet"]
    L_ += ["", "KRONOS NUMBERS (numerology + gematria + milestones, all sports; logged with the fair price, graded, earns weight only by beating the price):",
           f"  scan: {_V15['numbers']} | grading: {_V15['grade']} | rosters: {_V15['rosters']}",
           "  scorecard by number type (hit rate vs the fair price):"]
    L_ += _V15["score_lines"] or ["  not run yet"]
    L_.append("  alignments, next 48h:")
    L_ += _V15["num_lines"] or ["  none found yet"]
    return "\n".join(L_) + "\n"


_orig_edge_block_v15 = _edge_block


def _edge_block():
    try:
        return _v15_block() + _orig_edge_block_v15()
    except Exception as _e:                                            # noqa: BLE001
        return f"\n\nKRONOS SIM/NUMBERS: block failed ({str(_e)[:120]})\n" + _orig_edge_block_v15()


_v15_thr.Thread(target=_v15_loop, daemon=True).start()
print(f"[v1.5] {V15} loaded", flush=True)


# ================================================================= fix-v1.5.1 (2026-11-24): one-time clock prop pulls + FK fix
# Owner asked (2026-11-24) for a one-time NFL prop pull at noon ET on Thanksgiving for all three games, to build a
# parlay. General form, no upload needed next time: Railway PROP_PULL_AT = "2026-11-26T12:00@NFL" (ET clock time
# @ sport; several separated by ';'). At that time KRONOS pulls the sport's props (posted markets only, 10 books)
# for every game that day still to start, once, then runs the price-edge scan and sends a Telegram line.
# Cost: one credit per prop market per game (NFL: 6 x games). Spends at props priority, never below the reserve.
# Also: soccer suffixes (FK, FC, SC, AC ...) are no longer read as a team's nickname in the numbers layer.
V151 = "fix-v1.5.1-2026-11-24"
_V151 = {"status": "no clock pulls set", "done": []}
_V151_SUFFIX = {"fk", "fc", "sc", "cf", "afc", "ac", "ss", "sk", "bk", "if", "sv", "vfb", "rc", "as", "ssc", "us"}


def _v151_parse(spec):
    out = []
    for part in (spec or "").split(";"):
        part = part.strip()
        if not part:
            continue
        ts, _, sp = part.partition("@")
        try:
            t = _v15_dt.fromisoformat(ts.strip()).replace(tzinfo=_V15_ET)
        except ValueError:
            continue
        out.append((t.astimezone(_V15_UTC), (sp.strip() or "NFL").upper(), part))
    return out


def _v151_run(when, sport, key, now):
    g = getattr(_v15_sys.modules.get("__main__"), "__dict__", {})
    desk, db = g.get("DESK"), g.get("db")
    if desk is None or db is None or sport not in g.get("SPORTS", {}):
        return f"{key}: desk not ready"
    props = g["SPORTS"][sport]["props"]
    unit = g.get("BOOK_UNITS", 1)
    day = when.astimezone(_V15_ET).date()
    con = db()
    try:
        evs = [r["event_id"] for r in con.execute("select event_id, commence from events where sport=? and commence>?",
                                                   (sport, now.isoformat(timespec="seconds")))
               if (_v15_ts(r["commence"]) or now).astimezone(_V15_ET).date() == day]
        got = skipped = 0
        for eid in evs:
            if not desk.can_spend(con, len(props) * unit, now, priority="props"):
                skipped += 1
                continue
            try:
                desk.pull_props(con, sport, eid, now, is_close=False)
                got += 1
            except Exception as e:                                     # noqa: BLE001
                skipped += 1
                print(f"[v1.5.1] prop pull {eid} failed: {e}", flush=True)
        con.execute("insert or replace into meta(k,v) values(?,?)", (f"clock_pull_{key}", now.isoformat(timespec="seconds")))
        n_props = con.execute(f"""select count(distinct player||market) from last_quote where player<>'' and event_id in
                                  ({",".join("?" * len(evs)) or "''"})""", evs).fetchone()[0] if evs else 0
        con.commit()
    finally:
        con.close()
    msg = (f"KRONOS clock prop pull ({when.astimezone(_V15_ET).strftime('%a %I:%M %p ET')}, {sport}): "
           f"{got} of {len(evs)} games pulled, {n_props} player markets on the board" + (f", {skipped} skipped (credits)" if skipped else ""))
    try:
        jl = _v15_sys.modules.get("jerry_live")
        if jl is not None and hasattr(jl, "telegram") and _v15_os.environ.get("TELEGRAM_BOT_TOKEN"):
            jl.telegram(msg)
    except Exception:                                                  # noqa: BLE001
        pass
    return msg


def _v151_loop():
    _v15_time.sleep(90)
    while True:
        try:
            now = _v15_dt.now(_V15_UTC)
            jobs = _v151_parse(_v15_os.environ.get("PROP_PULL_AT", ""))
            pend = []
            for when, sport, key in jobs:
                c = _v15_db()
                try:
                    done = c.execute("select v from meta where k=?", (f"clock_pull_{key}",)).fetchone()
                finally:
                    c.close()
                if done:
                    continue
                if when <= now <= when + _v15_td(minutes=20):
                    r = _v151_run(when, sport, key, now)
                    _V151["done"].append(r)
                    print(f"[v1.5.1] {r}", flush=True)
                elif now < when:
                    pend.append(f"{sport} at {when.astimezone(_V15_ET).strftime('%a %m/%d %I:%M %p ET')}")
            _V151["status"] = ("scheduled: " + ", ".join(pend)) if pend else ("no clock pulls pending" if jobs else "no clock pulls set")
        except Exception as e:                                         # noqa: BLE001
            _V151["status"] = f"failed: {str(e)[:150]}"
        _v15_time.sleep(60)


_orig_team_hits_v151 = team_hits


def team_hits(con, sport, team, commence, dvals):
    parts = team.split()
    hits = list(name_alignments(team, dvals, team))
    nick = next((p for p in reversed(parts) if _v15_norm(p) not in _V151_SUFFIX and len(_v15_norm(p)) > 2), team)
    if nick != team:
        hits += [(t, d) for t, d in name_alignments(nick, dvals, nick) if t == "date-gematria"]
    try:
        hits += _v15_team_milestones(con, sport, team, commence, dvals)
    except Exception:                                                  # noqa: BLE001
        pass
    return hits


_orig_v15_block_v151 = _v15_block


def _v15_block():
    t = _orig_v15_block_v151()
    extra = f"  clock prop pulls ({V151}): {_V151['status']}" + "".join(f"\n    {d}" for d in _V151["done"][-5:])
    return t.replace("\nKRONOS NUMBERS", "\n" + extra + "\n\nKRONOS NUMBERS", 1)


_v15_thr.Thread(target=_v151_loop, daemon=True).start()
print(f"[v1.5.1] {V151} loaded", flush=True)


# ---------------------------------------------------------------- FIX v1.5.2 (2026-11-28)
# 1. Numbers-layer NFL prop grading: nfl_week_of() returns (season, week); the grader compared the
#    week column to the whole tuple and crashed every 30 min ("operands could not be broadcast").
#    Same tuple fed the TD-milestone check, which failed silently. Both now use the week number.
# 2. NBA moneyline: the reasoning text quoted the favourite's win % on underdog calls, and edges
#    above 8% (BIG_EDGE, already called "a bug, not a bet" by the health check) still went out as Leans.
#    They are now Sit at source, and this sweep demotes any upcoming Lean/Play above 8% from any model.
V152 = "fix-v1.5.2-2026-11-28"
_V152_CAP = float(_v15_os.environ.get("SANITY_EDGE_CAP", "0.08"))
_V152 = {"status": "not run yet", "demoted": 0}


def _v152_sweep():
    now = _v15_dt.now(_V15_UTC).isoformat(timespec="seconds")
    c = _v15_db()
    try:
        n = c.execute("""update model_probs set call='Sit',
                         reasoning=coalesce(reasoning,'') || ' Sit (v1.5.2): edge above the sanity cap, treated as a model error.'
                         where (call like 'Lean%' or call like 'Play%') and abs(coalesce(edge,0))>?
                         and event_id in (select event_id from events where commence>?)""", (_V152_CAP, now)).rowcount
        c.commit()
    finally:
        c.close()
    return n


def _v152_loop():
    _v15_time.sleep(120)
    while True:
        try:
            n = _v152_sweep()
            _V152["demoted"] += n
            _V152["status"] = (f"edge cap {_V152_CAP:.0%}: {_V152['demoted']} calls demoted to Sit this session"
                               f" (last check {_v15_dt.now(_V15_ET).strftime('%I:%M %p ET')})")
            if n:
                print(f"[v1.5.2] demoted {n} calls above {_V152_CAP:.0%} edge to Sit", flush=True)
        except Exception as e:                                         # noqa: BLE001
            _V152["status"] = f"sweep failed: {str(e)[:150]}"
        _v15_time.sleep(60)


_orig_v15_block_v152 = _v15_block


def _v15_block():
    t = _orig_v15_block_v152()
    extra = f"  sanity cap ({V152}): {_V152['status']}"
    return t.replace("\nKRONOS NUMBERS", "\n" + extra + "\n\nKRONOS NUMBERS", 1)


_v15_thr.Thread(target=_v152_loop, daemon=True).start()
print(f"[v1.5.2] {V152} loaded", flush=True)


# ================================================================= fix-v2.0 (2026-11-28): profit batch. CODE FROZEN until 2027-01-11
# Owner's brief (2026-11-28, "KRONOS Path to Profitability"): 1,389 graded paper bets, -16.18u, no market at the gate.
# What this batch changes, checked against the code and the live feed rather than the brief alone:
#  1) GHOST QUOTES. last_quote keeps a book's price forever once that book stops listing a player (a prop pulled off
#     the board on injury doubt looks like a stale, generous price). The freshness check is per book+market, not per
#     player, so those rows were flagged, could not be bet, and graded badly. Every pull now records which quotes were
#     actually in it; a price edge needs the DK/FD quote AND the books behind the fair price to be in the latest pull.
#  2) FULL BIAS. Flagged edges hit ~3.0pp less often than "fair". The v1.4 haircut used the 1-SE lower bound (1.8pp,
#     0.0pp for NFL props) on the Pinnacle fair before the consensus step. v2.0 subtracts the full measured shortfall
#     (shrunk toward the pooled figure for small groups) from the FINAL fair price. Raw and adjusted are both logged.
#  3) LATE FLAGS. A flag inside 60 minutes of start is dropped unless a fresh Out explains it.
#  4) DIRTY ROWS. Translated lines, one-sided or odd-margin quotes, props with fewer than 4 live two-way books at the
#     line, and questionable / role-change / low-minutes / line-moved players are stopped (news rows keep role tags).
#  5) NEWS. The news scan existed but ran every 10 minutes with a 6-a-day re-pull cap. It now runs every 60 seconds for
#     NFL/NBA games inside 4 hours, has a 24-a-day cap, re-pulls props again 5-10 minutes later, and logs a "news"
#     paper bet when 3+ other books have moved a teammate's line and DraftKings/FanDuel has not.
#  6) GATE. The live-money gate passed on CLV that is mostly the starting edge. It now also needs 150+ graded v2.0
#     rows, market-close CLV z >= 2 (median no-vig close across books, at the bet's line) and a positive ROI.
#  7) CALLS and BOOSTS. Several calls can be pasted in one Telegram message; a daily reminder goes out when none are
#     logged. Every boost priced with `boost` is stored and graded.
#  8) CONCENTRATION. Price edges: NFL and NBA only. NHL/EPL prop pulls off, NHL/EPL/UCL/UFC game lines at most once an
#     hour (closes kept, so projections, sims and the prediction ledger keep working). Date gematria can no longer
#     earn weight (it already had none).
#  9) PROOF. At start-up the v2.0 rules are replayed walk-forward over the desk's own graded edges and the 4-6%
#     bucket is broken down; both print in the feed.
# Railway: FIX20=0 turns the whole batch off. Nothing else should be tuned before the 2027-01-11 review.
import json as _v20_json, math as _v20_math, os as _v20_os, re as _v20_re, sqlite3 as _v20_sql, sys as _v20_sys
import threading as _v20_thr, time as _v20_time
from datetime import datetime as _v20_dt, timedelta as _v20_td, timezone as _v20_tz
from zoneinfo import ZoneInfo as _v20_Zone

V20 = "fix-v2.0-2026-11-28"
V20_FREEZE_UNTIL = "2027-01-11"
V20_ON = _v20_os.environ.get("FIX20", "1") != "0"
_V20_UTC = _v20_tz.utc
_V20_ET = _v20_Zone("America/New_York")
V20_SPORTS = tuple(s.strip().upper() for s in _v20_os.environ.get("V20_PRICE_SPORTS", "NFL,NBA").split(",") if s.strip())
V20_CT = ("draftkings", "fanduel")
V20_LATE_MIN = 60.0                     # flags closer to start than this need a fresh Out
V20_MIN_BOOKS = 4                       # live two-way books behind a prop's fair price
V20_HOLD = (1.0, 1.15)                  # a normal two-way margin at the book being bet
V20_BIAS_PRIOR, V20_BIAS_PRIOR_N, V20_BIAS_CAP = -0.030, 300, 0.06
V20_NEWS_WINDOW_MIN = 45.0
V20_NEWS_PULLS_DAY = 24
V20_NEWS_POLL_SEC = 60
V20_FOLLOWUP_MIN = (5.0, 10.0)
V20_GAP_BOOKS = 3
V20_SLOW_SPORTS, V20_SLOW_MIN = ("NHL", "EPL", "UCL", "UFC"), 60
V20_NO_PROP_SPORTS = ("NHL", "EPL")
V20_GATE_N, V20_GATE_Z = 150, 2.0
V20_DIRTY = ("QUESTIONABLE", "ROLE CHANGE", "LOW MINUTES", "MINUTES UNVERIFIED", "LOW SNAPS", "SNAPS UNVERIFIED", "LINE MOVED")
V20_DIRTY_NEWS = ("QUESTIONABLE",)
_V20 = {"installed": {}, "err": None, "edge_state": {}, "last_stop": None, "bias": {}, "bias_ts": 0.0,
        "news": "not run yet", "news_ticks": 0, "gap": 0, "followups": 0, "replay": ["  replay: not run yet"],
        "audit": ["  4-6% bucket: not run yet"], "desk": "not patched yet", "nudge": None, "news_cache": (0.0, {})}
_V20_NEWS_LOCK = _v20_thr.Lock()


def _v20_db():
    c = _v20_sql.connect(_v20_os.path.join(_v20_os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db"), timeout=60)
    c.row_factory = _v20_sql.Row
    try:
        c.execute("pragma busy_timeout=60000")
    except Exception:                                                  # noqa: BLE001
        pass
    return c


def _v20_iso(t):
    return t.astimezone(_V20_UTC).isoformat(timespec="seconds")


def _v20_ts(x):
    try:
        t = _v20_dt.fromisoformat(str(x).replace("Z", "+00:00"))
        return t if t.tzinfo else t.replace(tzinfo=_V20_UTC)
    except Exception:                                                  # noqa: BLE001
        return None


def _v20_has(con, table):
    return con.execute("select 1 from sqlite_master where type='table' and name=?", (table,)).fetchone() is not None


def _v20_fam(market):
    m = str(market or "")
    return "props" if m.startswith("player_") else {"h2h": "moneyline", "spreads": "spread", "totals": "total"}.get(m, m)


def _v20_ensure(con):
    con.execute("""create table if not exists v20_seen(event_id text, book text, market text, outcome text, player text,
                   ts text, primary key(event_id, book, market, outcome, player))""")
    con.execute("create table if not exists v20_pull(event_id text, market text, ts text, primary key(event_id, market))")
    con.execute("""create table if not exists v20_log(bet_id integer primary key, ts text, event_id text, sport text,
                   commence text, market text, player text, outcome text, book text, line real, price real,
                   raw_fair real, bias real, adj_fair real, adj_ev real, mins real, news int, kind text,
                   close_fair real, close_n int, clv real, clv_src text)""")
    con.execute("""create table if not exists v20_boosts(id integer primary key, ts text, raw text, odds real, fair real,
                   ev real, legs text, result text default 'pending', pnl real, graded_ts text)""")
    con.execute("create table if not exists meta(k text primary key, v text)")


# ---------------------------------------------------------------- 1) live quotes (no ghosts)
def _v20_seen_write(con, rows, now):
    """Called after every desk store(): which quotes were in this pull, and when each event+market was last pulled."""
    ts = _v20_iso(now)
    seen, pulls = [], set()
    for g, book, market, outcome, player, _line, _price in rows:
        eid = g["id"] if isinstance(g, dict) else g
        seen.append((eid, book, market, outcome, player or "", ts))
        pulls.add((eid, market, ts))
    if not seen:
        return 0
    _v20_ensure(con)
    con.executemany("insert or replace into v20_seen values(?,?,?,?,?,?)", seen)
    con.executemany("insert or replace into v20_pull values(?,?,?)", list(pulls))
    return len(seen)


def _v20_live(con, event_id, market=None, player=None):
    """last_quote rows that were present in the most recent pull of their event+market."""
    q = """select q.event_id, q.book, q.market, q.outcome, q.player, q.line, q.price, q.ts from last_quote q
           join v20_seen s on s.event_id=q.event_id and s.book=q.book and s.market=q.market and s.outcome=q.outcome
                and s.player=q.player
           join v20_pull p on p.event_id=q.event_id and p.market=q.market
           where q.event_id=? and s.ts>=p.ts and q.price>1"""
    args = [event_id]
    if market is not None:
        q += " and q.market=?"
        args.append(market)
    if player is not None:
        q += " and q.player=?"
        args.append(player or "")
    return [dict(r) for r in con.execute(q, args)]


def _v20_two_way(a, b):
    ia, ib = 1.0 / float(a), 1.0 / float(b)
    return ia / (ia + ib)


def _v20_quote_check(live, row):
    """None when the DK/FD quote is on the board with a normal two-sided market, else a short reason."""
    bk, out, mk = row["book"], row["outcome"], row["market"]
    mine = [q for q in live if q["book"] == bk and q["outcome"] == out]
    if not mine:
        return f"quote no longer on the board at {bk}"
    m = mine[0]
    if abs(float(m["price"]) - float(row["price"])) > 1e-9:
        return f"price changed at {bk}"
    sides = {q["outcome"] for q in live if q["book"] == bk}
    if len(sides) == 3 and mk == "h2h":
        return None                                                    # soccer 1X2: no two-way check
    others = [q for q in live if q["book"] == bk and q["outcome"] != out]
    if len(others) != 1:
        return f"one-sided quote at {bk}"
    o = others[0]
    if m["line"] is not None or o["line"] is not None:
        if m["line"] is None or o["line"] is None:
            return f"split quote at {bk}"
        want = -float(m["line"]) if mk == "spreads" else float(m["line"])
        if abs(float(o["line"]) - want) > 1e-9:
            return f"split-line quote at {bk}"
    hold = 1.0 / float(m["price"]) + 1.0 / float(o["price"])
    if not (V20_HOLD[0] <= hold <= V20_HOLD[1]):
        return f"odd margin at {bk} ({hold:.3f})"
    return None


# ---------------------------------------------------------------- 2) full bias, shrunk
def _v20_junk(stop):
    s = str(stop or "")
    if s.startswith("v2 dirty"):
        return True
    if s.startswith("unavailable"):
        return not ("fair haircut" in s or "soft book led" in s)
    return False


def _v20_cand_rows(con):
    if not _v20_has(con, "candidates"):
        return []
    cols = {r[1] for r in con.execute("pragma table_info(candidates)")}
    if "result" not in cols:
        return []
    rows = con.execute("""select sport, market, coalesce(player,'') player, book, fair, ev, price, first_price, first_ts,
                          commence, stop, coalesce(tags,'') tags, coalesce(line_adj,0) line_adj, result
                          from candidates where result in ('W','L') and fair>0 and fair<1""").fetchall()
    return [dict(r) for r in rows if not _v20_junk(r["stop"])]


def _v20_group(sport, player):
    return f"{sport} {'props' if player else 'game lines'}"


def _v20_bias_from(sums):
    """sums: {group: [sum(hit - fair), n]} incl. 'all' -> {group: (shrunk bias, n, raw bias or None)}."""
    s_all, n_all = sums.get("all", [0.0, 0])
    b_all = (s_all + V20_BIAS_PRIOR_N * V20_BIAS_PRIOR) / (n_all + V20_BIAS_PRIOR_N)
    out = {"all": (b_all, n_all, (s_all / n_all) if n_all else None)}
    for g, (s, n) in sums.items():
        if g != "all":
            out[g] = ((s + V20_BIAS_PRIOR_N * b_all) / (n + V20_BIAS_PRIOR_N), n, (s / n) if n else None)
    return out


def _v20_bias_table(con):
    sums = {"all": [0.0, 0]}
    for r in _v20_cand_rows(con):
        d = (r["result"] == "W") - float(r["fair"])
        for g in ("all", _v20_group(r["sport"], r["player"])):
            a = sums.setdefault(g, [0.0, 0])
            a[0] += d
            a[1] += 1
    return _v20_bias_from(sums)


def _v20_bias_for(tbl, sport, player):
    """Probability to ADD to fair (zero or negative: fair is never raised)."""
    g = tbl.get(_v20_group(sport, player)) or tbl.get("all") or (V20_BIAS_PRIOR, 0, None)
    return max(-V20_BIAS_CAP, min(0.0, float(g[0])))


def _v20_bias(con):
    if _v20_time.time() - _V20["bias_ts"] > 3600 or not _V20["bias"]:
        try:
            _V20["bias"] = _v20_bias_table(con)
        except Exception as e:                                         # noqa: BLE001
            _V20["err"] = f"bias table failed: {str(e)[:120]}"
            _V20["bias"] = _V20["bias"] or _v20_bias_from({"all": [0.0, 0]})
        _V20["bias_ts"] = _v20_time.time()
    return _V20["bias"]


# ---------------------------------------------------------------- 3) news window
def _v20_nick(s):
    n = _v20_re.sub(r"[^a-z ]", "", str(s).lower()).split()
    return n[-1] if n else ""


def _v20_norm(s):
    try:
        return _pnorm(s)                                               # the desk's own player normaliser
    except Exception:                                                  # noqa: BLE001
        return _v20_re.sub(r"[^a-z]", "", str(s or "").lower())


def _v20_fresh_news(con, now, cache_sec=20):
    """{event_id: [(team nick, out player norm, out player, ts)]} for Outs first seen inside the news window."""
    t0, cached = _V20["news_cache"]
    if _v20_time.time() - t0 < cache_sec:
        return cached
    out = {}
    lo = (now - _v20_td(days=1)).strftime("%Y-%m-%d")
    try:
        rows = con.execute("select k, v from meta where k like 'news:%' and v>=?", (lo,)).fetchall()
    except Exception:                                                  # noqa: BLE001
        rows = []
    for r in rows:
        parts = str(r[0]).split(":", 2)
        ts = _v20_ts(r[1])
        if len(parts) != 3 or ts is None:
            continue
        age = (now - ts).total_seconds() / 60.0
        if age < -1 or age > V20_NEWS_WINDOW_MIN:
            continue
        eid, player = parts[1], parts[2]
        team = None
        try:
            t = con.execute("select team from news_snap where player=? order by ts desc limit 1", (player,)).fetchone()
            team = t[0] if t else None
        except Exception:                                              # noqa: BLE001
            team = None
        out.setdefault(eid, []).append((_v20_nick(team) if team else "", _v20_norm(player), player, ts))
    _V20["news_cache"] = (_v20_time.time(), out)
    return out


def _v20_team_of(con, sport, player):
    try:
        r = con.execute("select team from player_team where sport=? and player_norm=?", (sport, _v20_norm(player))).fetchone()
        return _v20_nick(r[0]) if r and r[0] else ""
    except Exception:                                                  # noqa: BLE001
        return ""


def _v20_is_news(con, news, sport, event_id, player):
    outs = news.get(event_id)
    if not outs:
        return False
    if not player:
        return True                                                    # a game line in a game with a fresh Out
    pn = _v20_norm(player)
    tn = _v20_team_of(con, sport, player)
    return bool(tn) and any(nick and nick == tn and pn != onorm for nick, onorm, _p, _t in outs)


# ---------------------------------------------------------------- 4) the price-edge filter
def _v20_judge(con, jl, now, row, tbl, news):
    """-> (reason or None, info). info carries raw/adjusted fair for the log."""
    sport, market, player = row["sport"], row["market"], row.get("player") or ""
    info = {"news": 0, "raw": float(row["fair"]), "bias": 0.0, "adj": float(row["fair"]), "ev": float(row["ev"]), "mins": None}
    if sport not in V20_SPORTS:
        return f"v2 market: {sport} price edges are paused", info
    ct = _v20_ts(row["commence"])
    mins = (ct - now).total_seconds() / 60.0 if ct else None
    info["mins"] = mins
    is_news = _v20_is_news(con, news, sport, row["event_id"], player)
    info["news"] = int(is_news)
    if row.get("line_adj"):
        return "v2 dirty: translated line", info
    tags = str(row.get("activity") or "")
    bad = next((t for t in (V20_DIRTY_NEWS if is_news else V20_DIRTY) if t in tags), None)
    if bad:
        return f"v2 dirty: {bad.lower()}", info
    live = _v20_live(con, row["event_id"], market, player)
    why = _v20_quote_check(live, row)
    if why:
        return f"v2 dirty: {why}", info
    three_way = market == "h2h" and len({q["outcome"] for q in live}) == 3
    if market != "spreads" and not three_way:
        wmap = None
        if player:
            try:
                wmap = jl.learned_book_weights(con, sport, market) or None
            except Exception:                                          # noqa: BLE001
                wmap = None
        f_live, n_live = jl._consensus_fair(live, row["outcome"], row["line"], row["book"], wmap)
        if player and (f_live is None or n_live < V20_MIN_BOOKS):
            return f"v2 dirty: only {n_live} live two-way books at this line", info
        if f_live is not None:
            info["raw"] = float(f_live)
    elif player:
        return "v2 dirty: no multi-book fair for this prop", info
    if mins is not None and mins < V20_LATE_MIN and not is_news:
        return f"v2 late: {mins:.0f} min to start and no fresh Out", info
    b = _v20_bias_for(tbl, sport, player)
    info["bias"] = b
    info["adj"] = min(max(info["raw"] + b, 0.01), 0.99)
    info["ev"] = float(row["price"]) * info["adj"] - 1.0
    if info["ev"] < float(getattr(jl, "PRICE_EDGE_MIN", 0.015)):
        return (f"v2 bias: fair {info['raw']:.1%} less {-b * 100:.1f}pp leaves EV {info['ev']:+.1%}"), info
    return None, info


def _v20_filter(con, jl, now, out, before):
    _v20_ensure(con)
    tbl = _v20_bias(con)
    news = _v20_fresh_news(con, now)
    keep = []
    for row in out:
        key = (row["event_id"], row["market"], row["outcome"], row.get("player") or "")
        reason, info = _v20_judge(con, jl, now, row, tbl, news)
        cls = None
        if reason:
            cls = _v20_re.sub(r"(?<![a-z])[-+]?\d+(\.\d+)?(%|pp)?", "#", reason)[:60]
            if cls.startswith("v2 bias"):
                cls = "v2 bias"
        _V20["edge_state"][key + (row["book"],)] = cls                # one entry per edge, latest verdict (not one per scan)
        if reason:
            _V20["last_stop"] = (f"{now.astimezone(_V20_ET).strftime('%b %d %I:%M %p ET')} {row.get('player') or row['market']} "
                                 f"{row['outcome']} {row['book']} {row['price']}: {reason}")
            con.execute("delete from value_edges where event_id=? and market=? and outcome=? and player=? and book=?",
                        key + (row["book"],))
            con.execute("""delete from bets where id>? and paper=1 and event_id=? and market=? and selection=?
                           and coalesce(player,'')=? and note like 'price edge%'""", (before,) + key)
            if _v20_has(con, "candidates"):
                con.execute("""update candidates set stop=? where event_id=? and market=? and outcome=? and player=?
                               and book=?""", (reason[:200],) + key + (row["book"],))
            continue
        row = dict(row, fair=round(info["adj"], 4), ev=round(info["ev"], 4), v20_news=info["news"], v20_raw_fair=info["raw"])
        keep.append(row)
        con.execute("""update value_edges set fair=?, ev=? where event_id=? and market=? and outcome=? and player=?
                       and book=?""", (row["fair"], row["ev"]) + key + (row["book"],))
        b = con.execute("""select id from bets where id>? and paper=1 and event_id=? and market=? and selection=?
                           and coalesce(player,'')=? and note like 'price edge%'""", (before,) + key).fetchone()
        if b:
            try:
                con.execute("update bets set model_prob=?, fair_prob=?, edge=? where id=?",
                            (row["fair"], row["fair"], row["ev"], b[0]))
            except Exception:                                          # noqa: BLE001
                con.execute("update bets set model_prob=? where id=?", (row["fair"], b[0]))
            con.execute("""insert or replace into v20_log(bet_id, ts, event_id, sport, commence, market, player, outcome,
                           book, line, price, raw_fair, bias, adj_fair, adj_ev, mins, news, kind)
                           values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                        (b[0], _v20_iso(now), row["event_id"], row["sport"], row["commence"], row["market"], key[3],
                         row["outcome"], row["book"], row["line"], row["price"], round(info["raw"], 4), round(info["bias"], 4),
                         row["fair"], row["ev"], info["mins"], info["news"], "news" if info["news"] else "price"))
    n_new = con.execute("select count(*) from bets where id>? and paper=1 and note like 'price edge%'", (before,)).fetchone()[0]
    return keep, n_new


def _v20_wrap_price():
    jl = _v20_sys.modules.get("jerry_live")
    if jl is None or getattr(jl, "_v20_price", False) or not hasattr(jl, "price_edges"):
        return bool(jl is not None and getattr(jl, "_v20_price", False))
    orig = jl.price_edges

    def price_edges(con, now):
        if not V20_ON:
            return orig(con, now)
        before = con.execute("select coalesce(max(id),0) from bets").fetchone()[0]
        out, n = orig(con, now)
        try:
            return _v20_filter(con, jl, now, out, before)
        except Exception as e:                                         # noqa: BLE001
            # fail closed: if the v2.0 rules cannot run, nothing is flagged or logged from this scan
            _V20["err"] = f"{_v20_iso(now)} filter failed, scan dropped: {str(e)[:160]}"
            try:
                con.execute("delete from bets where id>? and paper=1 and note like 'price edge%'", (before,))
                con.execute("delete from value_edges where event_id in (select event_id from events where commence>?)",
                            (now.isoformat(timespec="seconds"),))
            except Exception:                                          # noqa: BLE001
                pass
            return [], 0

    jl.price_edges, jl._v20_price = price_edges, True
    return True


# ---------------------------------------------------------------- 5) news: faster scan, follow-up pull, line-gap bets
def _v20_median(xs):
    xs = sorted(xs)
    n = len(xs)
    return None if not n else xs[n // 2] if n % 2 else (xs[n // 2 - 1] + xs[n // 2]) / 2.0


def _v20_news_gap(con, now, tg=None):
    """A teammate's prop where 3+ other books now sit at a different line and DK/FD has not moved: log a news paper bet
    on the stale side (Over when the market moved up, Under when it moved down)."""
    _v20_ensure(con)
    jl = _v20_sys.modules.get("jerry_live")
    made = 0
    for eid, outs in _v20_fresh_news(con, now, cache_sec=0).items():
        ev = con.execute("select event_id, sport, home, away, commence from events where event_id=?", (eid,)).fetchone()
        if not ev or ev["sport"] not in V20_SPORTS:
            continue
        ct = _v20_ts(ev["commence"])
        if ct is None or (ct - now).total_seconds() < 180:
            continue
        by = {}
        for q in _v20_live(con, eid):
            if q["player"]:
                by.setdefault((q["market"], q["player"]), {}).setdefault(q["book"], {})[q["outcome"]] = q
        for (market, player), books in by.items():
            if not _v20_is_news(con, {eid: outs}, ev["sport"], eid, player):
                continue
            others = {}
            for bk, s in books.items():
                o, u = s.get("Over"), s.get("Under")
                if bk in V20_CT or not o or not u or o["line"] is None or u["line"] is None:
                    continue
                if abs(float(o["line"]) - float(u["line"])) > 1e-9:
                    continue
                others[bk] = (float(o["line"]), _v20_two_way(o["price"], u["price"]))
            for bk in V20_CT:
                s = books.get(bk) or {}
                o, u = s.get("Over"), s.get("Under")
                if not o or not u or o["line"] is None or u["line"] is None or abs(float(o["line"]) - float(u["line"])) > 1e-9:
                    continue
                hold = 1.0 / float(o["price"]) + 1.0 / float(u["price"])
                if not (V20_HOLD[0] <= hold <= V20_HOLD[1]):
                    continue
                L_ = float(o["line"])
                up = [v for v in others.values() if v[0] > L_ + 1e-9]
                dn = [v for v in others.values() if v[0] < L_ - 1e-9]
                same = len(others) - len(up) - len(dn)
                if len(up) >= V20_GAP_BOOKS and len(up) > same + len(dn):
                    side, q, moved = "Over", o, up
                    fair_lb = _v20_median([p for _l, p in up])                 # P(over the HIGHER line): a floor
                elif len(dn) >= V20_GAP_BOOKS and len(dn) > same + len(up):
                    side, q, moved = "Under", u, dn
                    fair_lb = 1.0 - _v20_median([p for _l, p in dn])           # P(under the LOWER line): a floor
                else:
                    continue
                if con.execute("""select 1 from bets where paper=1 and event_id=? and market=? and selection=? and
                                  coalesce(player,'')=? and note like 'price edge%'""", (eid, market, side, player)).fetchone():
                    continue
                their = _v20_median([l for l, _p in moved])
                who = ", ".join(sorted({p for _n, _pn, p, _t in outs}))[:60]
                note = (f"price edge (news line gap) {len(moved)} books at {their:g} vs {L_:g} at {bk} after {who} ruled out")
                mins = (ct - now).total_seconds() / 60.0
                con.execute("""insert into bets(placed_ts, sport, event_id, game, commence, market, selection, player, line, price,
                               book, stake, model_prob, note, paper) values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,1)""",
                            (now.isoformat(timespec="seconds"), ev["sport"], eid, f"{ev['away']} @ {ev['home']}", ev["commence"],
                             market, side, player, L_, float(q["price"]), bk, 1.0, round(fair_lb, 4), note[:300]))
                bid = con.execute("select last_insert_rowid()").fetchone()[0]
                try:
                    ver = jl.model_version(ev["sport"], market, "price") if jl else None
                    con.execute("""update bets set evidence_kind='price', sharp_flag='NEWS', model_version=?, hours_to_start=?,
                                   fair_prob=? where id=?""", (ver, round(mins / 60.0, 2), round(fair_lb, 4), bid))
                except Exception:                                      # noqa: BLE001
                    pass
                con.execute("""insert or replace into v20_log(bet_id, ts, event_id, sport, commence, market, player, outcome,
                               book, line, price, raw_fair, bias, adj_fair, adj_ev, mins, news, kind)
                               values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,1,'news')""",
                            (bid, _v20_iso(now), eid, ev["sport"], ev["commence"], market, player, side, bk, L_,
                             float(q["price"]), round(fair_lb, 4), 0.0, round(fair_lb, 4), None, mins))
                made += 1
                if tg:
                    try:
                        tg(f"KRONOS NEWS EDGE (paper, unproven)\n{player} {side} {L_:g} {market.replace('player_', '').replace('_', ' ')} "
                           f"at {'DraftKings' if bk == 'draftkings' else 'FanDuel'} {float(q['price']):.2f}\n"
                           f"{len(moved)} other books are now at {their:g} after {who} was ruled out.\n"
                           f"{ev['away']} @ {ev['home']}, starts in {mins:.0f} min. Check the price is still there before betting.")
                    except Exception:                                  # noqa: BLE001
                        pass
    if made:
        con.commit()
    _V20["gap"] += made
    return made


def _v20_followups(con, now):
    """One more prop pull 5-10 minutes after a fresh Out, to catch books that moved late while DK/FD stayed put."""
    ke = _v20_sys.modules.get("kronos_edge")
    m = _v20_sys.modules.get("__main__")
    sports = getattr(m, "SPORTS", None)
    if ke is None or not sports:
        return 0
    n = 0
    day = now.strftime("%Y%m%d")
    for eid, outs in _v20_fresh_news(con, now, cache_sec=0).items():
        age = max((now - t).total_seconds() / 60.0 for _n, _pn, _p, t in outs)
        if not (V20_FOLLOWUP_MIN[0] <= age <= V20_FOLLOWUP_MIN[1]):
            continue
        k = f"v20_fu:{eid}"
        last = con.execute("select v from meta where k=?", (k,)).fetchone()
        lt = _v20_ts(last[0]) if last else None
        if lt and (now - lt).total_seconds() < 20 * 60:
            continue
        ev = con.execute("select sport, commence from events where event_id=?", (eid,)).fetchone()
        ct = _v20_ts(ev["commence"]) if ev else None
        if not ev or ev["sport"] not in V20_SPORTS or ct is None or (ct - now).total_seconds() < 300:
            continue
        used = int((con.execute("select v from meta where k=?", (f"news_pulls:{day}",)).fetchone() or [0])[0] or 0)
        if used >= V20_NEWS_PULLS_DAY:
            continue
        props = ",".join((sports.get(ev["sport"]) or {}).get("props", []))
        if not props:
            continue
        con.execute("insert or replace into meta(k,v) values(?,?)", (k, _v20_iso(now)))
        con.execute("insert or replace into meta(k,v) values(?,?)", (f"news_pulls:{day}", str(used + 1)))
        con.commit()
        try:
            ke.pull_event(con, ev["sport"], eid, props, label="news-props", now=now)
            n += 1
        except Exception as e:                                         # noqa: BLE001
            _V20["news"] = f"follow-up pull failed: {str(e)[:100]}"
    _V20["followups"] += n
    return n


def _v20_news_tick():
    now = _v20_dt.now(_V20_UTC)
    ke = _v20_sys.modules.get("kronos_edge")
    if ke is None:
        return
    c = _v20_db()
    try:
        hi = _v20_iso(now + _v20_td(hours=4))
        ph = ",".join("?" * len(V20_SPORTS))
        if not c.execute(f"select 1 from events where sport in ({ph}) and commence>? and commence<? limit 1",
                         (*V20_SPORTS, _v20_iso(now), hi)).fetchone():
            _V20["news"] = f"{now.astimezone(_V20_ET).strftime('%I:%M %p ET')} idle: no NFL/NBA game inside 4 hours"
            return
        ke.ensure(c)
        rep = ke.news_scan(c, tg=_tg_out)
        fu = _v20_followups(c, now)
        gap = _v20_news_gap(c, now, tg=_tg_out)
        _V20["news_ticks"] += 1
        _V20["news"] = (f"{now.astimezone(_V20_ET).strftime('%I:%M %p ET')} scan {_v20_json.dumps(rep)[:160]} | "
                        f"follow-up pulls {fu} | line-gap bets {gap}")
    finally:
        c.close()


# ---------------------------------------------------------------- 6) market-close CLV, scores, gate
def _v20_close_fair(con, event_id, market, player, outcome, line, commence):
    """Median no-vig closing probability for this side across books still quoting the bet's line. -> (fair, n books)."""
    last = {}
    for t in con.execute("""select book, outcome, line, price from ticks where event_id=? and market=? and player=?
                            and is_close=1 and ts<=? order by ts""", (event_id, market, player or "", commence)):
        if t["price"] and float(t["price"]) > 1:
            last[(t["book"], t["outcome"])] = (t["line"], float(t["price"]))
    fairs = []
    for bk in {b for b, _o in last}:
        sides = {o: v for (b, o), v in last.items() if b == bk}
        if outcome not in sides or len(sides) != 2:
            continue
        me = sides[outcome]
        other = next(v for o, v in sides.items() if o != outcome)
        if line is not None:
            if me[0] is None or abs(float(me[0]) - float(line)) > 1e-9:
                continue
            want = -float(line) if market == "spreads" else float(line)
            if other[0] is None or abs(float(other[0]) - want) > 1e-9:
                continue
        fairs.append(_v20_two_way(me[1], other[1]))
    if len(fairs) < 3:
        return None, len(fairs)
    return _v20_median(fairs), len(fairs)


def _v20_close_fill(con, now):
    _v20_ensure(con)
    lo = _v20_iso(now - _v20_td(days=4))
    rows = con.execute("""select l.bet_id, l.event_id, l.market, l.player, l.outcome, l.line, l.price, l.commence, l.close_n,
                          b.clv_pp, b.clv_valid from v20_log l join bets b on b.id=l.bet_id
                          where l.clv is null and l.commence<? and l.commence>?""", (_v20_iso(now - _v20_td(minutes=10)), lo)).fetchall()
    n = 0
    for r in rows:
        f, k = _v20_close_fair(con, r["event_id"], r["market"], r["player"], r["outcome"], r["line"], r["commence"])
        if f is not None:
            con.execute("update v20_log set close_fair=?, close_n=?, clv=?, clv_src='market close' where bet_id=?",
                        (round(f, 4), k, round(f - 1.0 / float(r["price"]), 4), r["bet_id"]))
            n += 1
        elif r["clv_pp"] is not None and r["clv_valid"]:
            con.execute("update v20_log set close_n=?, clv=?, clv_src='sharp close (line moved)' where bet_id=?",
                        (k, round(float(r["clv_pp"]) / 100.0, 4), r["bet_id"]))
            n += 1
        elif r["close_n"] is None:
            con.execute("update v20_log set close_n=? where bet_id=?", (k, r["bet_id"]))
    con.commit()
    return n


def _v20_scores(con):
    """{(sport, family, kind): stats} for kind in price/news/all, from bets flagged under v2.0 only."""
    _v20_ensure(con)
    out = {}
    rows = con.execute("""select l.sport, l.market, l.kind, l.adj_fair, l.clv, b.result, b.pnl, b.stake
                          from v20_log l join bets b on b.id=l.bet_id""").fetchall()
    for r in rows:
        for kind in (r["kind"], "all"):
            a = out.setdefault((r["sport"], _v20_fam(r["market"]), kind),
                               {"n": 0, "w": 0, "l": 0, "pnl": 0.0, "st": 0.0, "clv": [], "resid": [], "var": 0.0})
            a["n"] += 1
            if r["result"] in ("W", "L", "P"):
                a["w"] += r["result"] == "W"
                a["l"] += r["result"] == "L"
                a["pnl"] += float(r["pnl"] or 0)
                a["st"] += float(r["stake"] or 0)
                if r["result"] in ("W", "L") and r["adj_fair"] and r["kind"] == "price":
                    a["resid"].append((r["result"] == "W") - float(r["adj_fair"]))
                    a["var"] += float(r["adj_fair"]) * (1 - float(r["adj_fair"]))
            if r["clv"] is not None and r["result"] != "V":
                a["clv"].append(float(r["clv"]))
    for a in out.values():
        n = len(a["clv"])
        a["n_clv"] = n
        a["clv_mean"] = sum(a["clv"]) / n if n else None
        a["z"] = None
        if n >= 2:
            sd = _v20_math.sqrt(sum((x - a["clv_mean"]) ** 2 for x in a["clv"]) / (n - 1))
            a["z"] = a["clv_mean"] / (sd / _v20_math.sqrt(n)) if sd > 0 else 0.0
        a["roi"] = a["pnl"] / a["st"] if a["st"] else None
        a["graded"] = a["w"] + a["l"]
        a["pass"] = bool(n >= V20_GATE_N and a["z"] is not None and a["z"] >= V20_GATE_Z and a["roi"] is not None and a["roi"] > 0)
    return out


def _v20_score_line(k, a):
    clv = f"{a['clv_mean'] * 100:+.2f}pp (z {a['z']:+.1f})" if a.get("z") is not None else "n/a"
    roi = f"{a['roi']:+.1%}" if a.get("roi") is not None else "n/a"
    cal = ""
    if len(a["resid"]) >= 20:
        d = sum(a["resid"]) / len(a["resid"])
        se = _v20_math.sqrt(a["var"]) / len(a["resid"])
        cal = f" | hit minus adjusted fair {d * 100:+.1f}pp ± {se * 100:.1f}"
    return (f"    {k[0]} {k[1]} [{k[2]}]: {a['n']} logged | {a['w']}-{a['l']} | {a['pnl']:+.2f}u | ROI {roi} | "
            f"market-close CLV {clv} on {a['n_clv']}/{V20_GATE_N}{cal} | {'PASSES THE GATE' if a['pass'] else 'paper'}")


def _v20_wrap_fix():
    kf = _v20_sys.modules.get("kronos_fix")
    if kf is None or getattr(kf, "_v20", False):
        return bool(kf is not None and getattr(kf, "_v20", False))
    orig_gate, orig_call = kf.gate_groups, kf.call_reply

    def gate_groups(con, force=False):
        out = orig_gate(con, force)
        if not V20_ON:
            return out
        try:
            sc = _v20_scores(con)
        except Exception as e:                                         # noqa: BLE001
            sc = {}
            _V20["err"] = f"gate scores failed: {str(e)[:120]}"
        for k, gi in out.items():
            m = _v20_re.match(r"^(\S+) (.+) \(price edge.*\)$", k)
            if not m:
                continue
            a = sc.get((m.group(1), m.group(2), "all"))
            if not (a and a["pass"]):
                gi["tier"] = "PAPER"
                gi["why"] = ("v2.0 gate: " + (f"{a['n_clv']}/{V20_GATE_N} v2.0 bets with a close, "
                             f"CLV z {a['z']:+.1f}" if a and a.get("z") is not None else f"0/{V20_GATE_N} v2.0 bets with a close")
                             + f" (needs {V20_GATE_N}+, z >= {V20_GATE_Z:g}, ROI above 0)")
        return out

    def call_reply(con, txt, now=None):
        lines = [l.strip() for l in str(txt).splitlines() if l.strip()]
        if len(lines) <= 1:
            return orig_call(con, txt, now)
        outs = []
        for l in lines:
            if not _v20_re.match(r"^/?call\b", l, _v20_re.I):
                l = "call " + l
            try:
                outs.append(orig_call(con, l, now))
            except Exception as e:                                     # noqa: BLE001
                outs.append(f"'{l[:50]}': not logged ({str(e)[:60]})")
        return "\n\n".join(outs)

    kf.gate_groups, kf.call_reply, kf._v20 = gate_groups, call_reply, True
    try:
        kf._GATE["ts"] = 0.0                                          # drop the cached pre-v2.0 gate
    except Exception:                                                  # noqa: BLE001
        pass
    return True


# ---------------------------------------------------------------- 7) boosts: stored and graded
def _v20_boost_log(con, text, now=None):
    ke, kf = _v20_sys.modules.get("kronos_edge"), _v20_sys.modules.get("kronos_fix")
    now = now or _v20_dt.now(_V20_UTC)
    body = _v20_re.sub(r"^/?boost\s*", "", str(text).strip(), flags=_v20_re.I)
    toks = body.split()
    if ke is None or not toks:
        return None
    odds = ke._parse_odds(toks[-1])
    if odds is None:
        return None
    legs_txt = [l.strip() for l in _v20_re.split(r"\s\+\s|\s&\s|\n", " ".join(toks[:-1])) if l.strip()]
    legs, p = [], 1.0
    for l in legs_txt:
        r = ke.price_leg(con, l, now)
        if not r.get("ok"):
            return None
        call = None
        if kf is not None:
            try:
                call, _err = kf.parse_call(con, f"call {l} 2.00", now)
            except Exception:                                          # noqa: BLE001
                call = None
        legs.append({"text": l, "fair": r["fair"], "desc": r.get("desc"), "call": call})
        p *= float(r["fair"])
    _v20_ensure(con)
    ev = p * odds - 1.0
    con.execute("insert into v20_boosts(ts, raw, odds, fair, ev, legs) values(?,?,?,?,?,?)",
                (_v20_iso(now), str(text)[:300], odds, round(p, 4), round(ev, 4), _v20_json.dumps(legs, default=str)))
    bid = con.execute("select last_insert_rowid()").fetchone()[0]
    con.commit()
    return bid, ev


def _v20_boost_grade(con, now):
    _v20_ensure(con)
    n, nfl = 0, None
    for b in con.execute("select * from v20_boosts where result='pending'").fetchall():
        try:
            legs = _v20_json.loads(b["legs"] or "[]")
        except Exception:                                              # noqa: BLE001
            legs = []
        age_h = (now - (_v20_ts(b["ts"]) or now)).total_seconds() / 3600.0
        res = []
        for lg in legs:
            c = lg.get("call")
            if not c:
                res.append("manual")
                continue
            ev = con.execute("select event_id, commence, home, away from events where event_id=?", (c["event_id"],)).fetchone()
            if not ev:
                res.append("manual")
                continue
            side, line = c["selection"], c["line"]
            if str(c["market"]).endswith("anytime_td") or str(c["market"]).endswith("scorer_anytime"):
                side, line = "Over", 0.5
            try:
                if c["sport"] == "NFL" and c.get("player") and nfl is None:
                    nfl = _nfl_data(con, now)[0]
                r = settle(con, c["sport"], ev, c["market"], side, c.get("player") or "", line, now, nfl)
            except Exception:                                          # noqa: BLE001
                r = None
            res.append(r[0] if r and r[0] else None)
        if not res or any(x is None for x in res):
            if age_h > 96:
                con.execute("update v20_boosts set result='manual', graded_ts=? where id=?", (_v20_iso(now), b["id"]))
            continue
        if "manual" in res:
            out, pnl = "manual", None
        elif "L" in res:
            out, pnl = "L", -1.0
        elif all(x == "W" for x in res):
            out, pnl = "W", float(b["odds"]) - 1.0
        else:
            out, pnl = "V", 0.0                                        # a push or a void leg: stake back
        con.execute("update v20_boosts set result=?, pnl=?, graded_ts=? where id=?", (out, pnl, _v20_iso(now), b["id"]))
        n += 1
    con.commit()
    return n


def _v20_boost_lines(con):
    _v20_ensure(con)
    rows = con.execute("select ev, result, pnl from v20_boosts").fetchall()
    if not rows:
        return ["    none logged yet. Send: boost Josh Allen over 249.5 pass yds 2.10"]
    out = []
    for name, sel in (("+EV (3%+ over fair)", lambda r: r["ev"] is not None and r["ev"] >= 0.03),
                      ("the rest", lambda r: not (r["ev"] is not None and r["ev"] >= 0.03))):
        g = [r for r in rows if sel(r)]
        d = [r for r in g if r["result"] in ("W", "L")]
        u = sum(float(r["pnl"] or 0) for r in d)
        avg = sum(float(r["ev"] or 0) for r in g) / len(g) if g else 0.0
        out.append(f"    {name}: {len(g)} logged, average EV {avg:+.1%} | {sum(r['result'] == 'W' for r in d)}-"
                   f"{sum(r['result'] == 'L' for r in d)} | {u:+.2f}u | pending {sum(r['result'] == 'pending' for r in g)}")
    return out


def _v20_wrap_edge():
    ke = _v20_sys.modules.get("kronos_edge")
    if ke is None or getattr(ke, "_v20", False):
        return bool(ke is not None and getattr(ke, "_v20", False))
    orig_scan, orig_boost = ke.news_scan, ke.boost_reply

    def news_scan(con, tg=None, now=None):
        with _V20_NEWS_LOCK:                                           # the 10-minute loop and the 60-second loop never overlap
            return orig_scan(con, tg=tg, now=now)

    def boost_reply(con, text, now=None):
        reply = orig_boost(con, text, now)
        try:
            rec = _v20_boost_log(con, text, now)
            if rec:
                reply += (f"\nLogged as boost #{rec[0]} ({'+EV: paper-traded' if rec[1] >= 0.03 else 'tracked'}); "
                          "it is graded automatically.")
        except Exception as e:                                         # noqa: BLE001
            _V20["err"] = f"boost log failed: {str(e)[:120]}"
        return reply

    ke.news_scan, ke.boost_reply = news_scan, boost_reply
    if V20_ON:
        ke.NEWS_MAX_PULLS_DAY = V20_NEWS_PULLS_DAY
        ke.ESPN = {k: v for k, v in ke.ESPN.items() if k in V20_SPORTS} or ke.ESPN
    ke._v20 = True
    return True


# ---------------------------------------------------------------- 8) desk: record what each pull contained, slow the paused sports
def _v20_patch_desk(g):
    done = []
    D = g.get("Desk")
    if D is None or getattr(D, "_v20", False):
        return done
    _store0, _due0 = D.store, D._due

    def store(self, con, sport, rows, now, is_close):
        r = _store0(self, con, sport, rows, now, is_close)
        try:
            _v20_seen_write(con, rows, now)
        except Exception as e:                                         # noqa: BLE001
            _V20["err"] = f"seen write failed: {str(e)[:120]}"
        return r

    def _due(self, con, k, every_min, now):
        if V20_ON and k.startswith("tape_") and k[5:] in V20_SLOW_SPORTS:
            every_min = max(every_min, V20_SLOW_MIN)
        return _due0(self, con, k, every_min, now)

    D.store, D._due, D._v20 = store, _due, True
    done.append("quote presence log")
    done.append(f"{'/'.join(V20_SLOW_SPORTS)} game lines at most every {V20_SLOW_MIN} min")
    slots = g.get("PROP_SLOTS_BY_SPORT")
    if V20_ON and isinstance(slots, dict):
        for sp in V20_NO_PROP_SPORTS:
            slots[sp] = ()
        done.append(f"{'/'.join(V20_NO_PROP_SPORTS)} prop pulls off")
    return done


# ---------------------------------------------------------------- 9) proof: walk-forward replay + the 4-6% bucket
def _v20_first_mins(r):
    a, b = _v20_ts(r["commence"]), _v20_ts(r["first_ts"])
    if a is None or b is None:
        return None
    return min((a - b).total_seconds() / 60.0, 120.0)                  # an early sighting is logged at the 2-hour mark


def _v20_stat(rows, fair_key="fair"):
    n = len(rows)
    if not n:
        return "none"
    w = sum(r["result"] == "W" for r in rows)
    pnl = [((float(r["first_price"] or r["price"]) - 1.0) if r["result"] == "W" else -1.0) for r in rows]
    m = sum(pnl) / n
    se = _v20_math.sqrt(sum((x - m) ** 2 for x in pnl) / (n - 1)) / _v20_math.sqrt(n) if n > 1 else 0.0
    f = sum(float(r[fair_key]) for r in rows) / n
    return f"{w}/{n} hit ({w / n:.1%}) vs fair {f:.1%} | flat ROI {m:+.1%} ± {se:.1%}"


def _v20_replay(con):
    rows = [r for r in _v20_cand_rows(con) if r["price"] and float(r["first_price"] or r["price"]) > 1 and _v20_ts(r["commence"])]
    if len(rows) < 50:
        return [f"  replay: only {len(rows)} graded edges on file, needs 50+"]
    rows.sort(key=lambda r: str(r["commence"]))
    sums = {"all": [0.0, 0]}
    stops, keep, i = {}, [], 0
    while i < len(rows):
        day = str(rows[i]["commence"])[:10]
        j = i
        while j < len(rows) and str(rows[j]["commence"])[:10] == day:
            j += 1
        tbl = _v20_bias_from(sums)                                     # only days BEFORE this one
        for r in rows[i:j]:
            price = float(r["first_price"] or r["price"])
            mins = _v20_first_mins(r)
            if r["sport"] not in V20_SPORTS:
                why = "market paused"
            elif r["line_adj"] or any(t in r["tags"] for t in V20_DIRTY):
                why = "dirty row"
            elif mins is not None and mins < V20_LATE_MIN:
                why = "late flag"
            else:
                adj = float(r["fair"]) + _v20_bias_for(tbl, r["sport"], r["player"])
                why = None if price * adj - 1.0 >= 0.015 else "bias"
                if why is None:
                    keep.append(dict(r, adj=adj))
            if why:
                stops[why] = stops.get(why, 0) + 1
        for r in rows[i:j]:
            d = (r["result"] == "W") - float(r["fair"])
            for g_ in ("all", _v20_group(r["sport"], r["player"])):
                a = sums.setdefault(g_, [0.0, 0])
                a[0] += d
                a[1] += 1
        i = j
    L_ = [f"  replay of the v2.0 rules over {len(rows)} graded edges, walk-forward (each day uses only earlier days' bias):",
          f"    every edge as flagged before: {_v20_stat(rows)}",
          f"    edges v2.0 would keep: {_v20_stat(keep, 'adj')}" if keep else "    edges v2.0 would keep: none",
          "    stopped by: " + (", ".join(f"{k} {v}" for k, v in sorted(stops.items(), key=lambda kv: -kv[1])) or "nothing"),
          "    (the ghost-quote and live-book checks cannot be replayed; they only apply to new flags)"]
    return L_


def _v20_audit(con):
    rows = [r for r in _v20_cand_rows(con) if r["ev"] is not None and 0.04 <= float(r["ev"]) < 0.06]
    if len(rows) < 30:
        return [f"  4-6% bucket: only {len(rows)} graded rows"]
    cuts = {}

    def add(k, r):
        cuts.setdefault(k, []).append(r)

    for r in rows:
        mins = _v20_first_mins(r)
        add("timing: first seen " + ("under 60 min" if mins is not None and mins < 60 else "60 min or more" if mins is not None else "unknown"), r)
        tag = next((t for t in V20_DIRTY if t in r["tags"]), None)
        add("tag: " + (tag.lower() if tag else "clean"), r)
        add("line: " + ("translated" if r["line_adj"] else "same line"), r)
        add("books: " + ("consensus" if "CONSENSUS" in r["tags"] else "Pinnacle only"), r)
        add(f"market: {r['sport']} {r['market'].replace('player_', '')}", r)
        add(f"book: {r['book']}", r)
        add("stop: " + str(r["stop"] or "").split(":")[0][:28], r)
    L_ = [f"  4-6% bucket audit ({len(rows)} graded rows; overall {_v20_stat(rows)}):"]
    for k, rs in sorted(cuts.items()):
        if len(rs) >= 8:
            L_.append(f"    {k}: {_v20_stat(rs)}")
    return L_


# ---------------------------------------------------------------- numbers layer: date gematria cannot earn weight
_orig_number_scorecard_v20 = number_scorecard


def number_scorecard(con):
    out, eff = _orig_number_scorecard_v20(con)
    if V20_ON:
        eff.pop("date-gematria", None)
        out = [ln + " | locked out in v2.0" if ln.strip().startswith("date-gematria:") else ln for ln in out]
    return out, eff


# ---------------------------------------------------------------- calls reminder
def _v20_call_nudge(con, now):
    if _v20_os.environ.get("V20_CALL_NUDGE", "1") == "0" or not _v20_has(con, "fix_calls"):
        return None
    et = now.astimezone(_V20_ET)
    if et.hour < 11 or et.hour >= 20:
        return None
    day = et.strftime("%Y-%m-%d")
    if (con.execute("select v from meta where k='v20_nudge_day'").fetchone() or [None])[0] == day:
        return None
    d0 = et.replace(hour=0, minute=0, second=0, microsecond=0).astimezone(_V20_UTC)
    if con.execute("select 1 from fix_calls where ts>=? limit 1", (_v20_iso(d0),)).fetchone():
        return None
    ph = ",".join("?" * len(V20_SPORTS))
    n = con.execute(f"select count(*) from events where sport in ({ph}) and commence>? and commence<?",
                    (*V20_SPORTS, _v20_iso(now), _v20_iso(d0 + _v20_td(hours=30)))).fetchone()[0]
    if not n:
        return None
    con.execute("insert or replace into meta(k,v) values('v20_nudge_day', ?)", (day,))
    con.commit()
    total = con.execute("select count(*) from fix_calls").fetchone()[0]
    msg = (f"KRONOS: no calls logged today ({total} all-time; the review needs 100 by Jan 11). {n} NFL/NBA games left today.\n"
           "Paste your picks, one per line:\ncall Bears +3.5 1.84\ncall Josh Allen over 249.5 pass yds 1.87")
    try:
        _tg_out(msg)
    except Exception:                                                  # noqa: BLE001
        pass
    _V20["nudge"] = day
    return msg


# ---------------------------------------------------------------- feed block
def _v20_block():
    if not V20_ON:
        return f"\n\nFIX v2.0 ({V20}): OFF (FIX20=0)\n"
    L_ = ["", "", f"FIX v2.0 ({V20}; CODE FROZEN until {V20_FREEZE_UNTIL}: no new signals, sports, price versions or tuning):",
          f"  installed: {', '.join(k for k, v in _V20['installed'].items() if v) or 'starting'}"
          + (f" | NOT installed: {', '.join(k for k, v in _V20['installed'].items() if not v)}" if not all(_V20['installed'].values()) else ""),
          f"  desk: {_V20['desk']}"]
    if _V20["err"]:
        L_.append(f"  LAST ERROR: {_V20['err']}")
    t = _V20["bias"]
    if t:
        L_.append("  fair-price bias subtracted from the final fair before an edge counts (replaces the v1.4 haircut, now off): " + ", ".join(
            f"{g} {-v[0] * 100:.1f}pp (measured {('%+.1f' % (v[2] * 100)) if v[2] is not None else 'n/a'}pp, n {v[1]})"
            for g, v in sorted(t.items(), key=lambda kv: -kv[1][1])))
    es, stops = _V20["edge_state"], {}
    for v in es.values():
        if v:
            stops[v] = stops.get(v, 0) + 1
    st = "; ".join(f"{k} x{v}" for k, v in sorted(stops.items(), key=lambda kv: -kv[1])[:10]) or "none"
    L_ += [f"  price edges since start: {len(es)} checked, {sum(v is None for v in es.values())} kept | stopped: {st}",
           f"    last stop: {_V20['last_stop'] or 'none yet'}",
           f"  news (every {V20_NEWS_POLL_SEC}s inside 4h of an NFL/NBA start, {V20_NEWS_PULLS_DAY} re-pulls a day): {_V20['news']} | "
           f"ticks {_V20['news_ticks']}, follow-ups {_V20['followups']}, line-gap bets {_V20['gap']}"]
    c = _v20_db()
    try:
        try:
            sc = _v20_scores(c)
            L_.append(f"  V2.0 SCOREBOARD (only bets flagged under these rules; gate = {V20_GATE_N}+ with a close, CLV z >= {V20_GATE_Z:g}, ROI above 0):")
            L_ += [_v20_score_line(k, a) for k, a in sorted(sc.items())] or ["    no v2.0 bets logged yet"]
        except Exception as e:                                         # noqa: BLE001
            L_.append(f"  scoreboard failed: {str(e)[:120]}")
        try:
            n_calls = c.execute("select count(*) from fix_calls").fetchone()[0] if _v20_has(c, "fix_calls") else 0
            L_.append(f"  calls logged: {n_calls}/100 by {V20_FREEZE_UNTIL} (paste several in one message, one per line)")
            L_.append("  boosts:")
            L_ += _v20_boost_lines(c)
        except Exception as e:                                         # noqa: BLE001
            L_.append(f"  calls/boosts failed: {str(e)[:120]}")
    finally:
        c.close()
    L_ += _V20["replay"] + _V20["audit"]
    return "\n".join(L_) + "\n"


_orig_edge_block_v20 = _edge_block


def _edge_block():
    try:
        return _v20_block() + _orig_edge_block_v20()
    except Exception as _e:                                            # noqa: BLE001
        return f"\n\nFIX v2.0: block failed ({str(_e)[:120]})\n" + _orig_edge_block_v20()


# ---------------------------------------------------------------- loops
def _v20_install():
    g = getattr(_v20_sys.modules.get("__main__"), "__dict__", {})
    if "Desk" in g and _V20["desk"] == "not patched yet" and globals().get("_V14", {}).get("desk") != "not patched yet":
        try:
            _V20["desk"] = ", ".join(_v20_patch_desk(g)) or "nothing to patch"
        except Exception as e:                                         # noqa: BLE001
            _V20["desk"] = f"patch failed: {str(e)[:150]}"
    _V20["installed"] = {"price filter": _v20_wrap_price(), "gate + calls": _v20_wrap_fix(), "news + boosts": _v20_wrap_edge(),
                         "desk": _V20["desk"] not in ("not patched yet",) and not _V20["desk"].startswith("patch failed")}
    return all(_V20["installed"].values())


def _v20_maintenance():
    now = _v20_dt.now(_V20_UTC)
    c = _v20_db()
    try:
        _v20_ensure(c)
        for name, fn in (("close fill", _v20_close_fill), ("boost grade", _v20_boost_grade), ("call nudge", _v20_call_nudge)):
            try:
                fn(c, now)
            except Exception as e:                                     # noqa: BLE001
                _V20["err"] = f"{name} failed: {str(e)[:120]}"
        try:
            c.execute("delete from v20_seen where event_id in (select event_id from events where commence<?)",
                      (_v20_iso(now - _v20_td(days=2)),))
            c.execute("delete from v20_pull where event_id in (select event_id from events where commence<?)",
                      (_v20_iso(now - _v20_td(days=2)),))
            c.commit()
        except Exception:                                              # noqa: BLE001
            pass
    finally:
        c.close()


def _v20_reports():
    c = _v20_db()
    try:
        for key, fn in (("replay", _v20_replay), ("audit", _v20_audit)):
            try:
                _V20[key] = fn(c)
            except Exception as e:                                     # noqa: BLE001
                _V20[key] = [f"  {key} failed: {str(e)[:120]}"]
        try:
            _V20["bias"] = _v20_bias_table(c)
            _V20["bias_ts"] = _v20_time.time()
        except Exception:                                              # noqa: BLE001
            pass
    finally:
        c.close()


def _v20_loop():
    for _ in range(240):                                               # modules and the desk register at start-up
        try:
            if _v20_install():
                break
        except Exception as e:                                         # noqa: BLE001
            _V20["err"] = f"install failed: {str(e)[:150]}"
        _v20_time.sleep(5)
    print(f"[v2.0] installed: {_V20['installed']} | desk: {_V20['desk']}", flush=True)
    if not V20_ON:
        return
    k = 0
    while True:
        try:
            if not all(_V20["installed"].values()):
                _v20_install()
            if k % 360 == 2:                                           # start-up, then every 6 hours
                _v20_reports()
            if k % 10 == 3:                                            # every 10 minutes
                _v20_maintenance()
            _v20_news_tick()
        except Exception as e:                                         # noqa: BLE001
            _V20["err"] = f"{_v20_dt.now(_V20_UTC).isoformat(timespec='seconds')} loop: {str(e)[:150]}"
        k += 1
        _v20_time.sleep(V20_NEWS_POLL_SEC)


if V20_ON:
    HAIRCUT_ON = False                                                 # v1.4's half-strength haircut is replaced by the full bias above
_v20_thr.Thread(target=_v20_loop, daemon=True).start()
print(f"[v2.0] {V20} loaded ({'on' if V20_ON else 'OFF: FIX20=0'}); code frozen until {V20_FREEZE_UNTIL}", flush=True)




# ---------------------------------------------------------------- fix v2.0.1 part 2: NBA results fallback
# If ESPN can't give an NBA final (403, timeout, or a box that doesn't add up), the same game is taken from the
# NBA's own public CDN (schedule + box score) and stored in the same tables, so grading carries on. A game already
# stored for that date and matchup is never stored twice. A one-time backfill re-ingests every NBA day since
# Dec 1 and grades the props left pending by the outage.
import re as _nb_re
import unicodedata as _nb_ud

NBA_CDN_SCHED = "https://cdn.nba.com/static/json/staticData/scheduleLeagueV2.json"
NBA_CDN_BOX = "https://cdn.nba.com/static/json/liveData/boxscore/boxscore_{}.json"
NB_BACKFILL_FROM = os.environ.get("NBA_BACKFILL_FROM", "2026-12-01")
_NB = {"installed": False, "games": 0, "incomplete": 0, "errors": 0, "espn_errors": 0, "last": "", "backfill": "",
       "self_test": ""}
_NB_SCHED = {"ts": 0.0, "rows": []}


def _nb_fold(s):
    """'Nikola Jokić' -> 'Nikola Jokic' (ESPN and the odds feed spell names without accents)."""
    return "".join(c for c in _nb_ud.normalize("NFKD", str(s or "")) if not _nb_ud.combining(c)).strip()


def _nb_get(url):
    r = requests.get(url, timeout=30)
    r.raise_for_status()
    return r.json()


def _nb_team(t):
    return _nb_fold(f"{t.get('teamCity', '')} {t.get('teamName', '')}")


def _nb_schedule():
    if _NB_SCHED["rows"] and _sh_time.time() - _NB_SCHED["ts"] < 1800:
        return _NB_SCHED["rows"]
    js = _nb_get(NBA_CDN_SCHED)
    rows = []
    for gd in (js.get("leagueSchedule") or {}).get("gameDates", []):
        for g in gd.get("games", []):
            gid = str(g.get("gameId") or "")
            if not gid.startswith("002") and not gid.startswith("006"):   # regular season + NBA Cup only
                continue
            rows.append({"id": gid, "day": str(g.get("gameDateEst") or "")[:10],
                         "status": int(g.get("gameStatus") or 0),
                         "home": _nb_team(g.get("homeTeam") or {}), "away": _nb_team(g.get("awayTeam") or {})})
    _NB_SCHED.update(ts=_sh_time.time(), rows=rows)
    return rows


def _nb_min(v):
    m = _nb_re.match(r"PT(\d+)M([\d.]+)S", str(v or ""))
    return round(int(m.group(1)) + float(m.group(2)) / 60.0, 1) if m else None


def _nb_box(gid):
    g = _nb_get(NBA_CDN_BOX.format(gid))["game"]
    box, tot = {}, {}
    for side in ("homeTeam", "awayTeam"):
        t = g[side]
        name = _nb_team(t)
        lines = []
        for p in t.get("players", []):
            s = p.get("statistics") or {}
            mins = _nb_min(s.get("minutes") or s.get("minutesCalculated"))
            played = str(p.get("played", "0")) == "1" and (mins or 0) > 0
            nm = _nb_fold(p.get("name") or f"{p.get('firstName', '')} {p.get('familyName', '')}")
            def f(k):
                try:
                    return float(s.get(k)) if played else None
                except (TypeError, ValueError):
                    return None
            lines.append({"player": nm, "pts": f("points"), "reb": f("reboundsTotal"), "ast": f("assists"),
                          "fg3m": f("threePointersMade"), "blk": f("blocks"), "min": mins if played else None,
                          "played": played, "pos": str(p.get("position") or "")})
        box[name] = lines
        ts = t.get("statistics") or {}
        try:
            tot[name] = (float(ts["fieldGoalsAttempted"]) - float(ts["reboundsOffensive"]) + float(ts["turnovers"])
                         + 0.44 * float(ts["freeThrowsAttempted"]))
        except (KeyError, TypeError, ValueError):
            pass
    poss = sum(tot.values()) / 2.0 if len(tot) == 2 else None
    gg = {"home": _nb_team(g["homeTeam"]), "away": _nb_team(g["awayTeam"]),
          "hs": int(g["homeTeam"]["score"]), "as": int(g["awayTeam"]["score"])}
    return box, poss, gg


def _nb_ingest(con, day, now_iso):
    """Store every final NBA game for this US date that isn't stored yet. Returns games stored."""
    F = sys.modules["jerry_feeds"]
    F._ensure(con)
    have = {frozenset((F._team_key(r[0]), F._team_key(r[1])))
            for r in con.execute("select home, away from game_results where sport='NBA' and game_date=?", (day,))}
    n = 0
    for s in _nb_schedule():
        if s["day"] != day or s["status"] != 3:
            continue
        key = frozenset((F._team_key(s["home"]), F._team_key(s["away"])))
        if key in have:
            continue
        sid = f"nba:{s['id']}"
        try:
            box, poss, gg = _nb_box(s["id"])
        except Exception as e:                                         # noqa: BLE001
            _NB["errors"] += 1
            _NB["last"] = f"{now_iso} box {s['id']}: {str(e)[:100]}"
            continue
        gg["id"] = sid
        ok, why = F.box_complete("NBA", box, gg)
        if not ok:
            _NB["incomplete"] += 1
            con.execute("insert or replace into meta(k,v) values(?,?)",
                        (f"feed_incomplete_NBA_{sid}", f"{now_iso} {gg['away']} @ {gg['home']}: {why}"))
            con.commit()
            continue
        con.execute("insert or replace into game_results values(?,?,?,?,?,?,?,?,?)",
                    ("NBA", day, gg["home"], gg["away"], gg["hs"], gg["as"], poss, sid, now_iso))
        for team, lines in box.items():
            for ln in lines:
                pn = F._norm(ln["player"])
                if not pn:
                    continue
                con.execute("insert or replace into box_lines values(?,?,?,?,?,?,?)",
                            ("NBA", day, sid, team, ln["player"], pn, json.dumps(ln)))
                con.execute("insert or replace into player_team values(?,?,?,?)", ("NBA", pn, team, now_iso))
        con.commit()                                                   # one game per write: never hold the lock across a download
        have.add(key)
        n += 1
    con.commit()
    _NB["games"] += n
    return n


def _ingest_safe(con, sport, day, now_iso):
    """jerry_feeds.ingest_day, same steps and tables, but every download happens with no write open and each
    game is committed on its own. The original kept one write transaction open across a whole day of box-score
    downloads (with the shield's retries, up to minutes), which is what other threads saw as 'database is locked'."""
    F = sys.modules["jerry_feeds"]
    F._ensure(con)
    con.commit()
    games = F.espn_nba_games(day) if sport == "NBA" else F.nhl_games(day)
    n = 0
    for g in games:
        if con.execute("select 1 from game_results where sport=? and source_id=?", (sport, g["id"])).fetchone():
            continue
        try:
            if sport == "NBA":
                box, poss = F.espn_nba_box(g["id"])
            else:
                box, poss = F.nhl_box(g["id"]), None
        except Exception as e:                                         # noqa: BLE001
            con.execute("insert or replace into meta(k,v) values(?,?)", (f"feed_error_{sport}", f"{now_iso} {g['id']} {str(e)[:120]}"))
            con.commit()
            continue
        ok_box, why_box = F.box_complete(sport, box, g)
        if not ok_box:
            con.execute("insert or replace into meta(k,v) values(?,?)",
                        (f"feed_incomplete_{sport}_{g['id']}", f"{now_iso} {g['away']} @ {g['home']}: {why_box}"))
            con.commit()
            continue
        con.execute("insert or replace into game_results values(?,?,?,?,?,?,?,?,?)",
                    (sport, day, g["home"], g["away"], g["hs"], g["as"], poss, g["id"], now_iso))
        for team, lines in box.items():
            for ln in lines:
                pn = F._norm(ln["player"])
                if not pn:
                    continue
                con.execute("insert or replace into box_lines values(?,?,?,?,?,?,?)",
                            (sport, day, g["id"], team, ln["player"], pn, json.dumps(ln)))
                con.execute("insert or replace into player_team values(?,?,?,?)", (sport, pn, team, now_iso))
        con.commit()
        n += 1
    return n


def _nb_wrap(orig):
    def ingest_day(con, sport, day, now_iso):
        n = 0
        try:
            n = orig(con, sport, day, now_iso) or 0
        except Exception as e:                                         # noqa: BLE001
            if sport != "NBA":
                raise
            _NB["espn_errors"] += 1
            _NB["last"] = f"{now_iso} ESPN {day}: {str(e)[:100]}"
        if sport == "NBA":
            try:
                n += _nb_ingest(con, day, now_iso)
            except Exception as e:                                     # noqa: BLE001
                _NB["errors"] += 1
                _NB["last"] = f"{now_iso} CDN {day}: {str(e)[:100]}"
        return n
    ingest_day._nb_shield = True
    return ingest_day


def _nb_gp_wrap(orig):
    """grade_props took the oldest 400 pending props only, so 400+ stuck rows (the outage left 669) blocked
    every newer prop from grading. Same pass, wider window."""
    def grade_props(con, sport, now_iso, lookback_days=3, limit=400):
        return orig(con, sport, now_iso, lookback_days, max(int(limit or 0), 3000))
    grade_props._nb_shield = True
    return grade_props


def _nb_db():
    c = sqlite3.connect(os.path.join(os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db"), timeout=60)
    c.row_factory = sqlite3.Row
    return c


def _nb_self_test():
    out = []
    for label, url in (("ESPN NBA", "https://site.api.espn.com/apis/site/v2/sports/basketball/nba/scoreboard"),
                       ("ESPN NFL injuries", "https://site.api.espn.com/apis/site/v2/sports/football/nfl/injuries"),
                       ("ESPN EPL", "https://site.api.espn.com/apis/site/v2/sports/soccer/eng.1/scoreboard"),
                       ("NBA CDN", NBA_CDN_SCHED)):
        try:
            r = requests.get(url, timeout=30)
            out.append(f"{label} {r.status_code}")
        except Exception as e:                                         # noqa: BLE001
            out.append(f"{label} {type(e).__name__}")
    return f"{_sh_now()} " + " | ".join(out)


def _nb_backfill():
    F = sys.modules["jerry_feeds"]
    c = _nb_db()
    try:
        c.execute("create table if not exists meta(k text primary key, v text)")
        key = f"nba_shield_backfill_{NB_BACKFILL_FROM}"
        done = c.execute("select v from meta where k=?", (key,)).fetchone()
        if done:
            return f"done earlier: {done[0]}"
        now = datetime.now(UTC)
        now_iso = now.isoformat(timespec="seconds")
        d, end, got = datetime.fromisoformat(NB_BACKFILL_FROM).date(), now.date(), 0
        while d <= end:
            got += F.ingest_day(c, "NBA", d.isoformat(), now_iso)
            d += timedelta(days=1)
        g = v = q = 0
        for _ in range(4):
            r = F.grade_props(c, "NBA", now_iso, limit=3000)
            g, v, q = g + r.get("graded", 0), v + r.get("voided", 0), q + r.get("quarantined", 0)
            if not r.get("graded"):
                break
        left = c.execute("""select count(*) from bets where result='pending' and sport='NBA'
                            and market like 'player_%' and commence < ?""", (now_iso,)).fetchone()[0]
        msg = f"{now_iso} {got} games stored since {NB_BACKFILL_FROM}; graded {g} (void {v}), quarantined {q}, still pending {left}"
        c.execute("insert or replace into meta(k,v) values(?,?)", (key, msg))
        c.commit()
        return msg
    finally:
        c.close()


def _nb_loop():
    for _ in range(240):                                               # wait for jerry_feeds to register
        F = sys.modules.get("jerry_feeds")
        if F is not None and hasattr(F, "ingest_day"):
            if not getattr(F.ingest_day, "_nb_shield", False):
                F.ingest_day = _nb_wrap(_ingest_safe)
            if not getattr(F.grade_props, "_nb_shield", False):
                F.grade_props = _nb_gp_wrap(F.grade_props)
            _NB["installed"] = True
            break
        _sh_time.sleep(5)
    print(f"[shield] NBA fallback installed: {_NB['installed']}", flush=True)
    if not _NB["installed"]:
        return
    _sh_time.sleep(90)                                                 # let the desk finish starting up
    try:
        _NB["self_test"] = _nb_self_test()
    except Exception as e:                                             # noqa: BLE001
        _NB["self_test"] = f"failed: {str(e)[:100]}"
    for attempt in range(3):
        try:
            _NB["backfill"] = _nb_backfill()
            break
        except Exception as e:                                         # noqa: BLE001
            _NB["backfill"] = f"attempt {attempt + 1} failed: {str(e)[:150]}"
            _sh_time.sleep(300)
    print(f"[shield] backfill: {_NB['backfill']}", flush=True)
    while True:                                                        # hourly reachability check for the feed
        _sh_time.sleep(3600)
        try:
            _NB["self_test"] = _nb_self_test()
        except Exception as e:                                         # noqa: BLE001
            _NB["self_test"] = f"failed: {str(e)[:100]}"


def _shield_block():
    codes = ", ".join(f"{k} x{v}" for k, v in sorted(_SH["codes"].items())) or "none"
    L_ = ["", "", f"FIX v2.0.1 ({SHIELD_VER}; outage fix, freeze unchanged): ESPN shield {'on' if SHIELD_ON else 'OFF'}",
          f"  ESPN/NBA calls {_SH['calls']} | ok {_SH['ok']} (after retry {_SH['retried_ok']}, via alternate host "
          f"{_SH['alt_host_ok']}) | failed {_SH['fail']} | error codes seen: {codes}",
          f"  last ok: {_SH['last_ok'] or '-'} | last error: {_SH['last_error'] or '-'}",
          f"  reachability: {_NB['self_test'] or 'pending (runs 90 s after start, then hourly)'}",
          f"  NBA fallback (cdn.nba.com): installed {_NB['installed']} | games stored {_NB['games']} | "
          f"incomplete {_NB['incomplete']} | errors {_NB['errors']} | ESPN NBA failures {_NB['espn_errors']}",
          f"  last fallback note: {_NB['last'] or '-'}",
          f"  backfill: {_NB['backfill'] or 'pending'}",
          f"  LOCK FIX ({LOCKFIX_VER}): ESPN alternate host first {'on' if SHIELD_ALT_FIRST else 'OFF'} | "
          f"writes saved before every ESPN call (rosters, soccer boxes, game-line grading, injuries/schedules)"]
    return "\n".join(L_) + "\n"


_orig_edge_block_shield = _edge_block


def _edge_block():
    try:
        s = _shield_block()
    except Exception as _e:                                            # noqa: BLE001
        s = f"\n\nFIX v2.0.1: block failed ({str(_e)[:120]})\n"
    return s + _orig_edge_block_shield()


_sh_thr.Thread(target=_nb_loop, daemon=True).start()


# ---------------------------------------------------------------- fix v2.0.2: /api/stuck (read-only diagnosis)
# Why do NBA/NHL props stay pending 24 h+ after start? For each one, walk the same steps grade_props takes and
# report the first step that fails. Reads only; changes nothing. /api/stuck?sport=NBA&limit=200
STUCK_VER = "fix-v2.0.2-stuck-diagnosis-2026-12-17"


def _st_con():
    db = os.path.join(os.environ.get("JERRY_DATA_DIR", "/data"), "desk.db")
    c = sqlite3.connect(f"file:{db}?mode=ro", uri=True, timeout=30)
    c.row_factory = sqlite3.Row
    return c


def _st_diag(sport=None, limit=200):
    F = sys.modules["jerry_feeds"]
    now = datetime.now(UTC)
    cut = (now - timedelta(hours=24)).isoformat(timespec="seconds")
    c = _st_con()
    try:
        q = """select id, sport, market, player, selection, line, commence, game, coalesce(paper,0) paper
               from bets where result='pending' and market like 'player_%' and sport in ('NBA','NHL') and commence < ?"""
        args = [cut]
        if sport:
            q += " and sport=?"
            args.append(sport)
        rows = [dict(r) for r in c.execute(q + " order by commence, id", args)]
        statmap = {"NBA": F.NBA_PROP_STAT, "NHL": F.NHL_PROP_STAT}
        reasons, by_day, items, unmatched = {}, {}, [], {}
        stored_cache = {}
        for b in rows:
            day = (b["commence"] or "")[:10]
            why, det = None, {}
            if not statmap.get(b["sport"], {}).get(b["market"]):
                why = "market not gradeable"
            else:
                try:
                    away, home = [x.strip() for x in (b["game"] or "").split("@")]
                except ValueError:
                    away = home = None
                    why = "bad game string"
            if not why:
                d0 = datetime.fromisoformat(day)
                lo, hi = (d0 - timedelta(days=1)).strftime("%Y-%m-%d"), (d0 + timedelta(days=1)).strftime("%Y-%m-%d")
                key = (b["sport"], lo, hi)
                if key not in stored_cache:
                    stored_cache[key] = [dict(g) for g in c.execute(
                        """select source_id, game_date, home, away from game_results
                           where sport=? and game_date between ? and ?""", (b["sport"], lo, hi))]
                hk, ak = F._team_key(home), F._team_key(away)
                games = [g for g in stored_cache[key] if {F._team_key(g["home"]), F._team_key(g["away"])} == {hk, ak}]
                det["team_keys"] = [ak, hk]
                if not games:
                    why = "no stored game for these teams (date +/-1)"
                    unmatched.setdefault(f"{b['sport']} {day} {b['game']}", sorted(
                        f"{g['game_date']} {g['away']} @ {g['home']}" for g in stored_cache[key]))
                else:
                    games.sort(key=lambda g: abs((datetime.fromisoformat(g["game_date"]) - d0).days))
                    g = games[0]
                    det["source_id"], det["game_date"] = g["source_id"], g["game_date"]
                    names = [r[0] for r in c.execute("select player from box_lines where sport=? and source_id=?",
                                                     (b["sport"], g["source_id"]))]
                    det["box_players"] = len(names)
                    if not names:
                        why = "game stored but no box lines"
                    else:
                        pn = F._norm(b["player"])
                        sn = (pn.split() or [""])[-1]
                        exact = [n for n in names if F._norm(n) == pn]
                        sur = [n for n in names if (F._norm(n).split() or [""])[-1] == sn]
                        if exact:
                            why = "gradeable now (exact name in box) - grading pass not reaching it"
                        elif sur:
                            why = "name differs from box (surname match)"
                            det["box_names"] = sur[:3]
                        else:
                            why = "player not in box"
            reasons[why] = reasons.get(why, 0) + 1
            by_day.setdefault(day, {}).setdefault(why, 0)
            by_day[day][why] += 1
            if len(items) < limit:
                items.append({**b, "why": why, **det})
        incomplete = [dict(r) for r in c.execute(
            "select k, v from meta where k like 'feed_incomplete_%' order by v desc limit 40")]
        errs = [dict(r) for r in c.execute(
            "select k, v from meta where k like 'feed_error_%' or k like 'injuries_error_%' order by k")]
        return {"version": STUCK_VER, "generated": now.isoformat(timespec="seconds"), "pending_24h": len(rows),
                "reasons": dict(sorted(reasons.items(), key=lambda x: -x[1])),
                "by_day": dict(sorted(by_day.items())),
                "unmatched_games": dict(list(unmatched.items())[:40]),
                "incomplete_boxes": incomplete, "feed_errors": errs, "items": items}
    finally:
        c.close()


_ST = {"ts": 0.0, "line": ""}


def _stuck_block():
    if _sh_time.time() - _ST["ts"] > 540 or not _ST["line"]:
        try:
            d = _st_diag(limit=0)
            r = "; ".join(f"{k} {v}" for k, v in d["reasons"].items()) or "none"
            days = ", ".join(f"{k[5:]}:{sum(v.values())}" for k, v in d["by_day"].items())
            um = list(d["unmatched_games"].items())[:3]
            ex = " || ".join(f"{k} -> stored: {', '.join(v[:4]) or 'nothing'}" for k, v in um)
            inc = "; ".join(f"{x['v'][:110]}" for x in d["incomplete_boxes"][:3])
            _ST["line"] = (f"  STUCK PROPS (/api/stuck, {STUCK_VER}): {d['pending_24h']} pending 24h+ | {r}\n"
                           f"    by date: {days or '-'}\n"
                           f"    unmatched examples: {ex or '-'}\n"
                           f"    held as incomplete box: {inc or '-'}")
        except Exception as e:                                         # noqa: BLE001
            _ST["line"] = f"  STUCK PROPS: diagnosis failed ({str(e)[:150]})"
        _ST["ts"] = _sh_time.time()
    return _ST["line"] + "\n"


_orig_shield_block_st = _shield_block


def _shield_block():
    return _orig_shield_block_st() + _stuck_block()


_PrevTHS_st = _hs.ThreadingHTTPServer


class _StuckServer(_PrevTHS_st):
    def __init__(self, addr, handler, *a, **k):
        class _H(handler):
            def do_GET(self):
                pu = _up.urlparse(self.path)
                if pu.path == "/api/stuck":
                    try:
                        qs = _up.parse_qs(pu.query)
                        sp = (qs.get("sport") or [""])[0].upper() or None
                        lim = int((qs.get("limit") or ["200"])[0])
                        return self.send(json.dumps(_st_diag(sp, max(0, min(lim, 2000))), default=str))
                    except Exception as e:                             # noqa: BLE001
                        return self.send(json.dumps({"error": str(e)[:300]}))
                return super().do_GET()
        super().__init__(addr, _H, *a, **k)


_hs.ThreadingHTTPServer = _StuckServer
print(f"[stuck] {STUCK_VER}: /api/stuck route added", flush=True)


# ---------------------------------------------------------------- fix v2.0.3: result gap filler
# /api/stuck showed all 636 stuck NBA props are from games played Dec 10-15 (US dates) and that no NBA game at all
# is stored for those dates: the feed only re-reads the last 2 days, and the Dec 17 backfill hit ESPN's limiter.
# Every 20 minutes this finds US dates that have props pending 6 h+ after start but whose matchup isn't stored,
# re-reads up to 3 of those dates (slowly, 20 s apart), then runs the normal grading pass. It stops by itself
# once nothing is missing. Each date is tried at most every 2 hours.
GAP_VER = "fix-v2.0.3-gap-filler-2026-12-17"
GAP_EVERY_SEC, GAP_DAYS_PER_PASS, GAP_RETRY_SEC = 1200, 3, 7200
_GAP = {"passes": 0, "days_tried": 0, "games": 0, "graded": 0, "voided": 0, "missing": "", "last": "", "err": "",
        "tried": {}}


def _gap_missing(c, F):
    """{(sport, us_date): props waiting} for pending props whose matchup has no stored game within a day."""
    cut = (datetime.now(UTC) - timedelta(hours=6)).isoformat(timespec="seconds")
    out = {}
    for b in c.execute("""select sport, commence, game from bets where result='pending' and market like 'player_%'
                          and sport in ('NBA','NHL') and commence < ?""", (cut,)):
        try:
            away, home = [x.strip() for x in (b["game"] or "").split("@")]
            t = datetime.fromisoformat(str(b["commence"]).replace("Z", "+00:00"))
        except (ValueError, TypeError):
            continue
        us = (t - timedelta(hours=5)).date()                           # US date the game was played
        lo, hi = (us - timedelta(days=1)).isoformat(), (us + timedelta(days=1)).isoformat()
        keys = {F._team_key(home), F._team_key(away)}
        hit = any({F._team_key(g[0]), F._team_key(g[1])} == keys for g in c.execute(
            "select home, away from game_results where sport=? and game_date between ? and ?", (b["sport"], lo, hi)))
        if not hit:
            k = (b["sport"], us.isoformat())
            out[k] = out.get(k, 0) + 1
    return out


def _gap_pass():
    F = sys.modules.get("jerry_feeds")
    if F is None:
        return
    c = _nb_db()
    try:
        F._ensure(c)
        c.commit()
        miss = _gap_missing(c, F)
        _GAP["missing"] = ", ".join(f"{s} {d[5:]} ({n})" for (s, d), n in sorted(miss.items())) or "none"
        if not miss:
            return
        now = datetime.now(UTC)
        now_iso = now.isoformat(timespec="seconds")
        todo = [k for k in sorted(miss, key=lambda k: -miss[k])
                if _sh_time.time() - _GAP["tried"].get(k, 0) > GAP_RETRY_SEC][:GAP_DAYS_PER_PASS]
        sports = set()
        for i, (sp, day) in enumerate(todo):
            if i:
                _sh_time.sleep(20)
            _GAP["tried"][(sp, day)] = _sh_time.time()
            _GAP["days_tried"] += 1
            try:
                got = F.ingest_day(c, sp, day, now_iso)
                _GAP["games"] += got
                _GAP["last"] = f"{now_iso} {sp} {day}: {got} games stored"
                sports.add(sp)
            except Exception as e:                                     # noqa: BLE001
                _GAP["last"] = f"{now_iso} {sp} {day}: {str(e)[:120]}"
        for sp in sports:
            r = F.grade_props(c, sp, now_iso)
            _GAP["graded"] += r.get("graded", 0)
            _GAP["voided"] += r.get("voided", 0)
        c.commit()
    finally:
        c.close()
        _GAP["passes"] += 1


def _gap_loop():
    _sh_time.sleep(240)                                                # after start-up and the shield's own checks
    while True:
        try:
            _gap_pass()
            _GAP["err"] = ""
        except Exception as e:                                         # noqa: BLE001
            _GAP["err"] = f"{_sh_now()} {str(e)[:150]}"
        _sh_time.sleep(GAP_EVERY_SEC)


_orig_shield_block_gap = _shield_block


def _shield_block():
    g = _GAP
    return (_orig_shield_block_gap()
            + f"  GAP FILLER ({GAP_VER}): passes {g['passes']} | dates re-read {g['days_tried']} | games stored "
              f"{g['games']} | graded {g['graded']} (void {g['voided']})\n"
              f"    dates still missing (props waiting): {g['missing'] or 'first pass runs 4 min after start'}\n"
              f"    last: {g['last'] or '-'}{' | error: ' + g['err'] if g['err'] else ''}\n")


_sh_thr.Thread(target=_gap_loop, daemon=True).start()
print(f"[gap] {GAP_VER} loaded", flush=True)



# ================================================================= fix-v2.1 (2026-12-21): owner-ordered batch, ahead of the freeze
# Owner's order (2026-12-21): "Keep nfl props on and nhl props on, find other books for our prices, TD plays stay.
# Make all the other changes now, not Jan 11." What this batch does, checked against the code and the live feed:
#  1) NHL PROPS BACK ON. v2.0 switched NHL prop pulls and NHL price edges off; both are on again. NFL props were
#     never off. Anytime-TD markets are untouched.
#  2) OTHER BOOKS FOR OUR PRICES. The price-edge desk already prices props off a weighted multi-book consensus
#     (v2.0). The probability track did not: its hit % was the first sharp book alone, Pinnacle first, and the
#     desk's own book weights rate Pinnacle below average on props. The track now uses every book quoting both
#     sides at the line (3+ books, normal margin), weighted by the measured book weights; single sharp book only
#     as a fallback.
#  3) MISMATCH TYPES. Every probability leg is tagged (sport, stat, side, position, STRONG, QB CHANGE, B2B, PACE)
#     and each tag is graded against the implied chance, so weak mismatch types can be cut on evidence.
#     STRONG = opponent 15%+ off league average, 7+ of last 10, 8+ games of opponent data.
#  4) NFL QB GATE. When a team's current starting QB is listed Out, Doubtful or Questionable, its pass-catcher
#     and passing Overs lose the MISMATCH tag (Unders keep it) and carry QB CHANGE.
#  5) NBA/NHL TEST TAGS. B2B OPP / PACE UP on Overs, B2B SELF / PACE DOWN on Unders. Tests only: they do not
#     make a leg a mismatch until their own record says so.
#  6) SIM GAP = NEWS CHECK. A sim that disagrees with the market by a wide margin is listed as CHECK NEWS with
#     the QB and injury status, never as a pick, and every wide gap is graded (history back-filled).
#  7) LOCK TRACER. Any database write held open 45+ seconds is logged with the thread and the code line that
#     opened it, and the passes that died on "database is locked" now retry.
# Railway: FIX21=0 turns the whole batch off.
import json as _v21_json, os as _v21_os, re as _v21_re, sqlite3 as _v21_sql, sys as _v21_sys
import threading as _v21_thr, time as _v21_time, weakref as _v21_weak
from datetime import datetime as _v21_dt, timedelta as _v21_td, timezone as _v21_tz
from zoneinfo import ZoneInfo as _v21_Zone

V21 = "fix-v2.1-2026-12-21"
V21_ON = _v21_os.environ.get("FIX21", "1") != "0"
_V21_UTC, _V21_ET = _v21_tz.utc, _v21_Zone("America/New_York")
V21_MIN_BOOKS = 3                        # books quoting both sides at the line for a consensus hit %
V21_HOLD = (1.0, 1.15)                   # a normal two-way margin
V21_DEFAULT_W = {"betonlineag": 1.5, "pinnacle": 1.0, "lowvig": 1.0, "betmgm": 0.7, "betrivers": 0.7}
V21_STRONG, V21_STRONG_FORM, V21_STRONG_N = 1.15, 0.70, 8
V21_QB_BAD = ("out", "doubtful", "questionable", "injured reserve", "suspend")
V21_PACE = 1.03
V21_GAP = {"NFL": 4.0, "NBA": 6.0}       # points of sim-vs-market margin; other sports use win-chance gap
V21_GAP_P = 0.08
V21_LOCK_WARN = 45.0
_V21 = {"lock_seen": [], "lock_n": 0, "retries": 0, "tags": ["  not run yet"], "gaps": ["  not run yet"],
        "gap_rec": "not run yet", "status": "not run yet", "consensus": {"multi": 0, "single": 0}, "qb": {}}

if V21_ON:
    V20_NO_PROP_SPORTS = tuple(s for s in V20_NO_PROP_SPORTS if s != "NHL")
    if "NHL" not in V20_SPORTS and not _v21_os.environ.get("V20_PRICE_SPORTS"):
        V20_SPORTS = tuple(V20_SPORTS) + ("NHL",)
    PROB_VERSION = "prob-v3-2026-12-21"

# ---------------------------------------------------------------- 7) lock tracer + retry
_V21_CONNS, _V21_CL = _v21_weak.WeakSet(), _v21_thr.Lock()
_v21_connect0 = _v21_sql.connect


class _V21Conn(_v21_sql.Connection):
    pass


def _v21_connect(*a, **k):
    _db = a[0] if a else k.get("database")
    if V21_ON and "factory" not in k and len(a) < 6 and str(_db) != ":memory:":
        k["factory"] = _V21Conn
    c = _v21_connect0(*a, **k)
    if isinstance(c, _V21Conn):
        try:
            f = _v21_sys._getframe(1)
            c._v21 = (_v21_thr.current_thread().name,
                      f"{_v21_os.path.basename(f.f_code.co_filename)}:{f.f_lineno} {f.f_code.co_name}")
            with _V21_CL:
                _V21_CONNS.add(c)
        except Exception:                                              # noqa: BLE001
            pass
    return c


def _v21_lock_loop():
    held, warned = {}, {}
    while True:
        _v21_time.sleep(5)
        try:
            now = _v21_time.time()
            with _V21_CL:
                conns = list(_V21_CONNS)
            live = set()
            for c in conns:
                try:
                    if not c.in_transaction:
                        continue
                except Exception:                                      # noqa: BLE001
                    continue
                k = id(c)
                live.add(k)
                t0 = held.setdefault(k, now)
                if now - t0 >= V21_LOCK_WARN and now - warned.get(k, 0) >= 60:
                    warned[k] = now
                    who = getattr(c, "_v21", ("?", "?"))
                    msg = (f"{_v21_dt.now(_V21_UTC).isoformat(timespec='seconds')} write open {now - t0:.0f}s: "
                           f"thread {who[0]}, opened at {who[1]}")
                    print(f"[lock] {msg}", flush=True)
                    _V21["lock_n"] += 1
                    _V21["lock_seen"] = (_V21["lock_seen"] + [msg])[-6:]
            for k in [k for k in held if k not in live]:
                held.pop(k, None); warned.pop(k, None)
        except Exception as e:                                         # noqa: BLE001
            print(f"[lock] tracer error: {e}", flush=True)


def _v21_retry(fn):
    def run(*a, **k):
        for i in range(3):
            try:
                return fn(*a, **k)
            except _v21_sql.OperationalError as e:
                if "locked" not in str(e).lower() or i == 2:
                    raise
                _V21["retries"] += 1
                _v21_time.sleep(20 * (i + 1))
    run.__name__ = getattr(fn, "__name__", "run")
    return run


# ---------------------------------------------------------------- 2) consensus hit %
def _v21_fair(rows, wmap):
    """rows = every quote for one (market, player, line). -> (p_over, p_under, label) or None."""
    by = {}
    for x in rows:
        if x.get("price") and x["price"] > 1 and x["outcome"] in ("Over", "Under"):
            by.setdefault(x["book"], {})[x["outcome"]] = float(x["price"])
    num = den = 0.0
    n = 0
    for bk, s in by.items():
        if len(s) != 2:
            continue
        hold = 1 / s["Over"] + 1 / s["Under"]
        if not V21_HOLD[0] <= hold <= V21_HOLD[1]:
            continue
        po = _ptwo_way(s["Over"], s["Under"])[0]
        w = float((wmap or {}).get(bk, V21_DEFAULT_W.get(bk, 1.0)) if wmap else V21_DEFAULT_W.get(bk, 1.0))
        num += po * w; den += w; n += 1
    if n >= V21_MIN_BOOKS and den > 0:
        return num / den, 1 - num / den, f"{n} books"
    for bk in PROB_SHARPS:
        s = by.get(bk)
        if s and len(s) == 2:
            po, pu = _ptwo_way(s["Over"], s["Under"])
            return po, pu, bk
    return None


# ---------------------------------------------------------------- 4) NFL starting-QB status
def _v21_nfl_qbs(c, players):
    """{team abbr: (qb name, status)} for teams whose current starter is listed Out/Doubtful/Questionable."""
    best = {}
    wk = max((l.get("week") or 0 for d in players.values() for l in d["lines"][:1]), default=0)
    for pn, d in players.items():
        if str(d.get("pos") or "").upper() != "QB":
            continue
        y = sum(l.get("passing_yards") or 0 for l in d["lines"][:2] if (l.get("week") or 0) >= wk - 2)
        if y > 0 and y > best.get(d["team"], ("", 0))[1]:
            best[d["team"]] = (pn, y)
    out = {}
    try:
        for team, player, st in c.execute("select team, player, status from news_snap where sport='NFL'"):
            if any(w in str(st).lower() for w in V21_QB_BAD):
                tid = _team_id("NFL", team)
                if tid in best and _pnorm(player) == best[tid][0]:
                    out[tid] = (player, str(st))
    except Exception:                                                  # noqa: BLE001
        pass
    return out


# ---------------------------------------------------------------- 5) rest and pace
def _v21_sched(c, sport, now):
    """-> (set of team ids that played yesterday ET, {team id: pace ratio vs league over its last 15 games})."""
    yday = (now.astimezone(_V21_ET).date() - _v21_td(days=1)).isoformat()
    since = (now - _v21_td(days=60)).date().isoformat()
    b2b, tot = set(), {}
    try:
        for gd, home, away, hs, as_ in c.execute("""select game_date, home, away, home_score, away_score from game_results
                                                    where sport=? and game_date>=? order by game_date desc""", (sport, since)):
            if hs is None or as_ is None:
                continue
            for t in (_team_id(sport, home), _team_id(sport, away)):
                if gd == yday:
                    b2b.add(t)
                if len(tot.setdefault(t, [])) < 15:
                    tot[t].append(float(hs) + float(as_))
    except Exception:                                                  # noqa: BLE001
        return b2b, {}
    allv = [v for vs in tot.values() for v in vs]
    lg = sum(allv) / len(allv) if allv else 0
    pace = {t: (sum(vs) / len(vs)) / lg for t, vs in tot.items() if len(vs) >= 8 and lg > 0}
    return b2b, pace


def _v21_pos(sport, r):
    return str(r.get("pos") or "").upper() if sport == "NFL" else ""


# ---------------------------------------------------------------- 3) the board, re-built with tags
_v21_prob_board0 = prob_board


def prob_board(c, now):
    if not V21_ON:
        return _v21_prob_board0(c, now)
    lim = (now + timedelta(hours=PROB_BOARD_H)).isoformat(timespec="seconds")
    evs = c.execute("""select event_id, sport, commence, home, away from events where commence>? and commence<?
                       and sport in ('NBA','NHL','NFL')""", (now.isoformat(timespec="seconds"), lim)).fetchall()
    season_start = (now - timedelta(days=150)).date().isoformat()
    cache, sched, out, why = {}, {}, [], []
    outs_by = {sp: _outs(c, sp) for sp in ("NBA", "NHL")}
    qbs = {}
    cons = {"multi": 0, "single": 0}
    lw = getattr(L, "learned_book_weights", None) if L is not None else None
    for ev in evs:
        sport = ev["sport"]
        if sport not in cache:
            if sport == "NFL":
                p, r, err = _nfl_data(c, now)
                if err:
                    why.append(err)
                try:
                    qbs = _v21_nfl_qbs(c, p)
                except Exception as e:                                 # noqa: BLE001
                    why.append(f"qb gate failed: {str(e)[:80]}")
            else:
                p, r = _box_data(c, sport, season_start)
                sched[sport] = _v21_sched(c, sport, now)
            cache[sport] = (p, r)
        players, ratio = cache[sport]
        b2b, pace = sched.get(sport, (set(), {}))
        stats = PROB_STAT[sport]
        q = [dict(x) for x in c.execute("""select book, market, outcome, player, line, price from last_quote
                                            where event_id=? and player!='' and market in (%s)""" %
                                         ",".join("?" * len(stats)), (ev["event_id"], *stats))]
        by = {}
        for x in q:
            by.setdefault((x["market"], x["player"], x["line"]), []).append(x)
        home_id, away_id = _team_id(sport, ev["home"]), _team_id(sport, ev["away"])
        wcache = {}
        for (market, player, line), rows in by.items():
            if line is None:
                continue
            if market not in wcache:
                try:
                    wcache[market] = (lw(c, sport, market) or None) if lw else None
                except Exception:                                      # noqa: BLE001
                    wcache[market] = None
            fair = _v21_fair(rows, wcache[market])
            if not fair:
                continue
            po, pu, sbook = fair
            cons["multi" if sbook.endswith("books") else "single"] += 1
            pdat = players.get(_pnorm(player))
            stat = stats[market]
            vals = [float(l.get(stat) or 0) for l in (pdat or {}).get("lines", []) if l.get(stat) is not None]
            pteam = (pdat or {}).get("team", "")
            if sport != "NFL":
                pteam = _team_id(sport, pteam)
            opp = away_id if pteam and pteam == home_id else home_id if pteam and pteam == away_id else None
            if sport == "NFL":
                orat = ratio.get((opp, (pdat or {}).get("pos"), stat)) if opp else None
                grp = (pdat or {}).get("pos") or ""
            else:
                grp = (pdat or {}).get("pos") or ""
                orat = (ratio.get((opp, grp, stat)) if grp else None) if opp else None
                if orat is None and opp:
                    orat, grp = ratio.get((opp, "", stat)), ""
            opp_name = ev["away"] if opp and opp == away_id else ev["home"] if opp else None
            qb = qbs.get(pteam) if sport == "NFL" else None
            qb_leg = bool(qb and stat in ("receptions", "receiving_yards", "passing_yards", "passing_tds"))
            for side, p in (("Over", po), ("Under", pu)):
                over = side == "Over"
                h10, n10, hs, ns = _hit_rates(vals, float(line), over)
                soft = [x for x in rows if x["outcome"] == side and x["book"] in ("draftkings", "fanduel")]
                ru, ru_note = (False, "")
                if sport != "NFL" and pteam:
                    ru, ru_note = _role_up(players, pdat, outs_by.get(sport, {}).get(pteam, []), stat, line, over, sport)
                form = h10 / n10 if n10 else 0.0
                mism = bool(orat and n10 >= 5 and form >= PROB_FORM and
                            ((over and orat[0] >= PROB_MISMATCH) or (not over and orat[0] <= 1 / PROB_MISMATCH)))
                strong = bool(mism and orat[1] >= V21_STRONG_N and form >= V21_STRONG_FORM and
                              ((over and orat[0] >= V21_STRONG) or (not over and orat[0] <= 1 / V21_STRONG)))
                tags = []
                if qb_leg:
                    tags.append("QB CHANGE")
                    if over:
                        mism = strong = False
                if strong:
                    tags.append("STRONG")
                if sport in ("NBA", "NHL") and opp and pteam:
                    if over and opp in b2b:
                        tags.append("B2B OPP")
                    if not over and pteam in b2b:
                        tags.append("B2B SELF")
                    pr = pace.get(opp)
                    if sport == "NBA" and pr:
                        if over and pr >= V21_PACE:
                            tags.append("PACE UP")
                        if not over and pr <= 1 / V21_PACE:
                            tags.append("PACE DOWN")
                row = {"sport": sport, "event_id": ev["event_id"], "commence": ev["commence"],
                       "game": f"{ev['away']} @ {ev['home']}", "player": player, "market": market,
                       "stat": stat, "side": side, "line": float(line), "p": round(p, 4), "sharp": sbook,
                       "h10": h10, "n10": n10, "hs": hs, "ns": ns, "opp": opp_name or opp,
                       "opp_ratio": round(orat[0], 3) if orat else None, "opp_n": orat[1] if orat else 0,
                       "dk": next((x["price"] for x in soft if x["book"] == "draftkings"), None),
                       "fd": next((x["price"] for x in soft if x["book"] == "fanduel"), None),
                       "mismatch": mism, "anchor": p >= PROB_ANCHOR,
                       "pos": grp, "role_up": ru, "role_note": ru_note, "v21_tags": tags,
                       "v21_qb": f"{qb[0]} {qb[1]}" if qb_leg else ""}
                out.append(row)
    _V21["consensus"], _V21["qb"] = cons, qbs
    out.sort(key=lambda r: (not (r["mismatch"] or r["role_up"]), -r["p"]))
    return out, why


def _v21_ensure(c):
    c.execute("""create table if not exists v21_leg_tags(event_id text, market text, selection text, player text,
                 sport text, stat text, pos text, tags text, src text, ts text,
                 primary key(event_id, market, selection, player))""")
    c.execute("""create table if not exists v21_gaps(event_id text primary key, sport text, commence text, home text,
                 away text, side text, line real, gap real, kind text, note text, ts text, result text)""")


_v21_log_all0 = prob_log_all


def prob_log_all(c, board, now):
    n = _v21_log_all0(c, board, now)
    if not V21_ON:
        return n
    try:
        _v21_ensure(c)
        for r in board:
            if "v21_tags" not in r:
                continue
            hrs = (datetime.fromisoformat(r["commence"].replace("Z", "+00:00")) - now).total_seconds() / 3600
            if not 0 < hrs <= PROB_LOG_H:
                continue
            tags = list(r["v21_tags"]) + (["MISMATCH"] if r["mismatch"] else []) + (["ROLE UP"] if r.get("role_up") else [])
            c.execute("insert or ignore into v21_leg_tags values(?,?,?,?,?,?,?,?,?,?)",
                      (r["event_id"], r["market"], r["side"], r["player"], r["sport"], r["stat"], _v21_pos(r["sport"], r),
                       ",".join(tags), r["sharp"], now.isoformat(timespec="seconds")))
    except Exception as e:                                             # noqa: BLE001
        print(f"[v2.1] tag log failed: {e}", flush=True)
    return n


_v21_prob_line0 = _prob_line


def _prob_line(r):
    s = _v21_prob_line0(r)
    if r.get("v21_tags") is None:
        return s
    extra = list(r["v21_tags"])
    if r.get("v21_qb"):
        extra = [f"QB CHANGE ({r['v21_qb']})" if t == "QB CHANGE" else t for t in extra]
    return s + (f" | {' + '.join(extra)}" if extra else "") + f" | hit % from {r['sharp']}"


def _v21_tag_lines(c):
    _v21_ensure(c)
    if not c.execute("select 1 from sqlite_master where name='prob_legs'").fetchone():
        return ["  no graded legs yet"]
    rows = c.execute("""select t.sport, t.stat, t.selection, t.pos, t.tags, l.p, l.result from v21_leg_tags t
                        join prob_legs l using(event_id, market, selection, player) where l.result in ('W','L')""").fetchall()
    if not rows:
        return ["  no v2.1 legs graded yet (tags start with legs logged after this deploy)"]
    b = {}
    def add(k, r):
        d = b.setdefault(k, [0, 0, 0.0])
        d[0] += 1; d[1] += r["result"] == "W"; d[2] += float(r["p"] or 0)
    for r in rows:
        tg = [t for t in (r["tags"] or "").split(",") if t]
        mm = "MISMATCH" in tg
        add(f"{r['sport']} all legs", r)
        if mm:
            add(f"{r['sport']} MISMATCH", r)
            add(f"{r['sport']} MISMATCH {PROB_LABEL.get(r['stat'], r['stat'])} {r['selection']}", r)
            if r["pos"]:
                add(f"{r['sport']} MISMATCH {r['pos']}", r)
        for t in tg:
            if t != "MISMATCH":
                add(f"{r['sport']} {t}", r)
    L_ = []
    for k, (n, w, e) in sorted(b.items()):
        if n >= 5:
            z = (w - e) / max((e * (1 - e / n)) ** 0.5, 1e-9)
            verdict = "beating the price" if z >= 2 else "losing to the price" if z <= -2 else "not proven"
            L_.append(f"  {k}: {w}/{n} hit ({w / n:.0%}) vs implied {e / n:.0%} | {w - e:+.1f} hits | z {z:+.1f} | {verdict}")
    return L_ or ["  fewer than 5 graded legs per tag so far"]


# ---------------------------------------------------------------- 6) sim gap = news check
def _v21_team_news(c, sport, team):
    try:
        rows = c.execute("select team, player, status from news_snap where sport=?", (sport,)).fetchall()
    except Exception:                                                  # noqa: BLE001
        return 0
    tid = _team_id(sport, team)
    return sum(1 for t, p, s in rows if _team_id(sport, t) == tid and any(w in str(s).lower() for w in ("out", "injured reserve", "doubtful")))


def _v21_gap_of(r):
    """kronos_sim row -> (side, line, gap, kind) when the sim sits far from the market, else None."""
    sp = r["sport"]
    if sp in V21_GAP and r["spread_line"] is not None:
        sim_m, mkt_m = float(r["home_score"]) - float(r["away_score"]), -float(r["spread_line"])
        gap = sim_m - mkt_m
        if abs(gap) >= V21_GAP[sp]:
            home_side = gap > 0
            return (r["home"] if home_side else r["away"],
                    float(r["spread_line"]) if home_side else -float(r["spread_line"]), abs(gap), "spread")
    elif sp not in V21_GAP and r["fair_home"] is not None and r["p_home"] is not None:
        d = float(r["p_home"]) - float(r["fair_home"])
        if abs(d) >= V21_GAP_P:
            return (r["home"] if d > 0 else r["away"], None, abs(d), "win")
    return None


def _v21_gaps(c, now):
    _v21_ensure(c)
    if not c.execute("select 1 from sqlite_master where name='kronos_sim'").fetchone():
        return ["  no sims on file yet"], "no sims yet"
    now_s = now.isoformat(timespec="seconds")
    lines = []
    for r in c.execute("select * from kronos_sim order by commence").fetchall():
        r = dict(r)
        g = _v21_gap_of(r)
        ct = _v15_ts(r["commence"])
        upcoming = bool(ct and ct > now)
        if not g:
            if upcoming:
                c.execute("delete from v21_gaps where event_id=? and result is null", (r["event_id"],))
            continue
        side, line, gap, kind = g
        note = ""
        if upcoming:
            bits = []
            if r["sport"] == "NFL":
                for t in (r["home"], r["away"]):
                    qb = _V21["qb"].get(_team_id("NFL", t))
                    if qb:
                        bits.append(f"{t} QB {qb[0]} {qb[1]}")
            for t in (r["home"], r["away"]):
                k = _v21_team_news(c, r["sport"], t)
                if k:
                    bits.append(f"{t} {k} out")
            note = "; ".join(bits) or "no injury flag on file: check lineups and the line move before trusting the sim"
            when = ct.astimezone(_V21_ET).strftime("%a %m/%d %I:%M%p ET")
            what = (f"sim likes {side} {line:+g} by {gap:.1f} pts more than the market" if kind == "spread"
                    else f"sim gives {side} {gap:.0%} more win chance than the market")
            lines.append(f"  {r['sport']} {when} {r['away']} @ {r['home']} | {what} | CHECK NEWS: {note} | not a pick")
        if not c.execute("select 1 from v21_gaps where event_id=? and result is not null", (r["event_id"],)).fetchone():
            c.execute("insert or replace into v21_gaps values(?,?,?,?,?,?,?,?,?,?,?,null)",
                      (r["event_id"], r["sport"], r["commence"], r["home"], r["away"], side, line, gap, kind, note, now_s))
    for g in c.execute("select * from v21_gaps where result is null and commence<?", (now_s,)).fetchall():
        g = dict(g)
        fin = _v15_final(c, g)
        if not fin:
            continue
        hs, as_ = fin
        m = (hs - as_) if g["side"] == g["home"] else (as_ - hs)
        v = m + float(g["line"]) if g["kind"] == "spread" else m
        c.execute("update v21_gaps set result=? where event_id=?", ("W" if v > 0 else "L" if v < 0 else "P", g["event_id"]))
    c.commit()
    rec = []
    for sp, w, l, p in c.execute("""select sport, sum(result='W'), sum(result='L'), sum(result='P') from v21_gaps
                                    where result is not null group by sport order by sport"""):
        rec.append(f"{sp} {w}-{l}" + (f"-{p}" if p else ""))
    return lines or ["  no wide gaps on the board"], (" | ".join(rec) or "none graded yet")


_v21_run_sims0 = run_sims


def run_sims(con, now):
    s = _v21_run_sims0(con, now)
    if V21_ON:
        try:
            _V21["gaps"], _V21["gap_rec"] = _v21_gaps(con, now)
        except Exception as e:                                         # noqa: BLE001
            _V21["gaps"] = [f"  gap check failed: {str(e)[:150]}"]
    return s


# ---------------------------------------------------------------- loop + feed block
def _v21_loop():
    _v21_time.sleep(300)
    while True:
        try:
            c = _v20_db()
            try:
                _V21["tags"] = _v21_tag_lines(c)
                c.commit()
            finally:
                c.close()
            _V21["status"] = f"{_v21_dt.now(_V21_UTC).isoformat(timespec='seconds')} ok"
        except Exception as e:                                         # noqa: BLE001
            _V21["status"] = f"pass failed: {str(e)[:150]}"
            print(f"[v2.1] pass failed: {e}", flush=True)
        _v21_time.sleep(900)


def _v21_block():
    cs = _V21["consensus"]
    qb = "; ".join(f"{t} {n} {s}" for t, (n, s) in sorted(_V21["qb"].items())) or "none flagged"
    L_ = ["", "", f"FIX v2.1 ({V21}; owner-ordered batch ahead of the freeze; FIX21=0 turns it off): {_V21['status']}",
          f"  on: NHL props back on (pulls + price edges; price-edge sports {'/'.join(V20_SPORTS)}) | NFL props on | TD markets unchanged",
          f"  hit % source: {cs['multi']} lines from a weighted {V21_MIN_BOOKS}+ book consensus, {cs['single']} from one sharp book (fallback)",
          f"  NFL QB gate: {qb}",
          f"  SIM GAP = NEWS CHECK (a wide sim-vs-market gap is a reason to check news, never a pick) | wide-gap sims so far, sim side vs the market line: {_V21['gap_rec']}"]
    L_ += _V21["gaps"][:20]
    L_.append("  MISMATCH TYPES (v2.1 legs only; each tag graded against the implied chance; |z| >= 2 is a real effect):")
    L_ += _V21["tags"][:60]
    L_.append(f"  LOCK TRACER: {_V21['lock_n']} long write(s) seen since start (45s+) | lock retries {_V21['retries']}")
    L_ += [f"    {m}" for m in _V21["lock_seen"]] or ["    none seen"]
    return "\n".join(L_) + "\n"


_orig_edge_block_v21 = _edge_block


def _edge_block():
    try:
        return _v21_block() + _orig_edge_block_v21()
    except Exception as _e:                                            # noqa: BLE001
        return f"\n\nFIX v2.1: block failed ({str(_e)[:120]})\n" + _orig_edge_block_v21()


if V21_ON:
    _v21_sql.connect = _v21_connect
    for _n in ("watchdog_pass", "prob_pass", "learn2_pass", "_v13_pass", "_v15_pass"):
        if callable(globals().get(_n)):
            globals()[_n] = _v21_retry(globals()[_n])
    _v21_thr.Thread(target=_v21_lock_loop, daemon=True, name="v21-lock").start()
    _v21_thr.Thread(target=_v21_loop, daemon=True, name="v21").start()
print(f"[v2.1] {V21} loaded ({'on' if V21_ON else 'off'})", flush=True)



if __name__ == "__main__":
    sys.argv = ["jerry_desk.py"] + sys.argv[1:]
    runpy.run_path("jerry_desk.py", run_name="__main__")
