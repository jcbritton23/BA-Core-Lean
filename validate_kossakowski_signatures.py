"""Approach A: Validate qualitative Lean theorem signatures on Kossakowski (2017, CC BY 4.0).

Tests structural predictions from BACore.lean, BAFunction.lean, and BARoutine.lean
without fitting point-forecast parameters:
  1. Reinforcement quality (enjoyment, mastery) vs. raw activity volume
  2. Aversive/unpleasant activity vs. resting vs. pleasant activity
  3. Anhedonia blunting of pleasantness vs. mastery (SCL-90-R item 32)
  4. High-end physical activity & sustained overactivity strain -> next-day energy/valence
  5. Functional rest: pausing when fatigued vs. when not fatigued -> next-prompt energy/valence
  6. Routine: repetition frequency vs. rated difficulty (`act_difficul`)
"""

import csv
import io
import math
import random
from collections import Counter, defaultdict
from datetime import datetime, timedelta
from pathlib import Path
from statistics import mean, median, stdev
from urllib.request import urlopen
from zipfile import ZipFile

ARCHIVE_URL = "https://osf.io/download/c6xt4/"
INACTIVE_CODES = {0, 1, 45, 49}  # nothing, resting, passive relaxation, chilling


def parse_float(val):
    if val in (None, "", "NA", "NaN"):
        return None
    return float(val)


def load_prompts(cache_path: Path):
    if cache_path.exists():
        raw = cache_path.read_bytes()
    else:
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        with urlopen(ARCHIVE_URL, timeout=30) as resp:
            raw = resp.read()
        cache_path.write_bytes(raw)

    with ZipFile(io.BytesIO(raw)) as zf:
        fname = next(
            n for n in zf.namelist()
            if Path(n).name == "ESMdata.csv" and not n.startswith("__MACOSX")
        )
        text = zf.read(fname).decode("utf-8-sig")

    dialect = csv.Sniffer().sniff(text.splitlines()[0], delimiters=",;\t")
    rows = []
    for r in csv.DictReader(io.StringIO(text), dialect=dialect):
        if r.get("resp_abort") == "1":
            continue
        day = datetime.strptime(r["date"], "%d/%m/%y").date()
        beep = int(r["beepno"])
        act1 = parse_float(r.get("act_what1"))
        act2 = parse_float(r.get("act_what2"))
        mood_down = parse_float(r.get("mood_down"))
        tired = parse_float(r.get("phy_tired"))
        phys = parse_float(r.get("phy_physact"))
        enjoy = parse_float(r.get("act_enjoy"))
        well = parse_float(r.get("act_well"))
        diff = parse_float(r.get("act_difficul"))
        anh = parse_float(r.get("SCL.90.R.32"))

        active = None
        if act1 is not None or act2 is not None:
            is_act = any(c is not None and int(c) not in INACTIVE_CODES for c in (act1, act2))
            if is_act or (act1 is not None and act2 is not None):
                active = 1.0 if is_act else 0.0

        rows.append({
            "day": day,
            "beep": beep,
            "act1": int(act1) if act1 is not None else None,
            "active": active,
            "valence": -mood_down if mood_down is not None else None,  # higher = better
            "energy": -tired if tired is not None else None,           # higher = less tired
            "tired": tired,
            "phys": phys,
            "enjoy": enjoy,
            "mastery": well,
            "effort": diff,
            "anhedonia": anh,
        })
    rows.sort(key=lambda x: (x["day"], x["beep"]))
    return rows


def ols_betas(X_rows, y):
    """Tiny pure-Python OLS with intercept. Returns (betas, r2)."""
    n = len(y)
    k = len(X_rows[0]) + 1
    X = [[1.0] + list(row) for row in X_rows]
    # Normal equations X^T X b = X^T y
    XtX = [[sum(X[i][a] * X[i][b] for i in range(n)) for b in range(k)] for a in range(k)]
    Xty = [sum(X[i][a] * y[i] for i in range(n)) for a in range(k)]
    # Gaussian elimination with partial pivoting
    M = [XtX[i] + [Xty[i]] for i in range(k)]
    for col in range(k):
        piv = max(range(col, k), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        if abs(div) < 1e-12:
            return [float("nan")] * k, float("nan")
        M[col] = [v / div for v in M[col]]
        for r in range(k):
            if r != col:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(k + 1)]
    betas = [M[i][k] for i in range(k)]
    yhat = [sum(X[i][j] * betas[j] for j in range(k)) for i in range(n)]
    ybar = mean(y)
    sst = sum((yi - ybar) ** 2 for yi in y)
    sse = sum((y[i] - yhat[i]) ** 2 for i in range(n))
    r2 = 1.0 - sse / sst if sst > 0 else 0.0
    # Standard errors
    s2 = sse / max(1, n - k)
    # Invert XtX for SEs
    inv = []
    for e_idx in range(k):
        A = [XtX[i] + [1.0 if i == e_idx else 0.0] for i in range(k)]
        for col in range(k):
            piv = max(range(col, k), key=lambda r: abs(A[r][col]))
            A[col], A[piv] = A[piv], A[col]
            div = A[col][col]
            A[col] = [v / div for v in A[col]]
            for r in range(k):
                if r != col:
                    f = A[r][col]
                    A[r] = [A[r][c] - f * A[col][c] for c in range(k + 1)]
        inv.append([A[i][k] for i in range(k)])
    ses = [math.sqrt(max(0.0, s2 * inv[j][j])) for j in range(k)]
    return betas, ses, r2


def boot_diff_ci(xs, ys, n_boot=3000, seed=42):
    rng = random.Random(seed)
    diffs = []
    nx, ny = len(xs), len(ys)
    for _ in range(n_boot):
        mx = mean(xs[rng.randrange(nx)] for _ in range(nx))
        my = mean(ys[rng.randrange(ny)] for _ in range(ny))
        diffs.append(mx - my)
    diffs.sort()
    return mean(xs) - mean(ys), diffs[int(0.025 * n_boot)], diffs[int(0.975 * n_boot)]


def pearson(xs, ys):
    mx, my = mean(xs), mean(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return num / (dx * dy) if dx > 0 and dy > 0 else float("nan")


def main():
    here = Path(__file__).resolve().parent
    prompts = load_prompts(here / "data" / "kossakowski_archive.zip")
    print(f"Loaded {len(prompts)} valid prompts across {len({p['day'] for p in prompts})} days (Kossakowski CC BY 4.0)\n")

    # Build consecutive same-day prompt pairs (t -> t+1)
    same_day_pairs = []
    for a, b in zip(prompts, prompts[1:]):
        if a["day"] == b["day"]:
            same_day_pairs.append((a, b))
    print(f"Consecutive same-day prompt pairs: {len(same_day_pairs)}")

    # === SIGNATURE 1: Reinforcement Quality vs Raw Activity (BACore Thms 4-6) ===
    print("\n=== SIG 1: Raw Activity vs Pleasantness & Mastery -> Next-Prompt Valence & Energy ===")
    complete = [
        (a, b) for a, b in same_day_pairs
        if all(a[k] is not None for k in ("active", "valence", "energy", "enjoy", "mastery"))
        and b["valence"] is not None and b["energy"] is not None
    ]
    print(f"Complete pairs: {len(complete)}")
    for outcome in ("valence", "energy"):
        y = [b[outcome] for _, b in complete]
        _, _, r2_ar = ols_betas([[a[outcome]] for a, _ in complete], y)
        b_act, se_act, r2_act = ols_betas([[a[outcome], a["active"]] for a, _ in complete], y)
        b_all, se_all, r2_all = ols_betas(
            [[a[outcome], a["active"], a["enjoy"], a["mastery"]] for a, _ in complete], y
        )
        print(f"  Next-prompt {outcome}:")
        print(f"    AR(1) only R2={r2_ar:.4f}")
        print(f"    + raw active: beta={b_act[2]:+.4f} (SE={se_act[2]:.4f}), R2={r2_act:.4f} (dR2={r2_act-r2_ar:+.4f})")
        print(
            f"    + active + enjoy + mastery: R2={r2_all:.4f} (dR2={r2_all-r2_ar:+.4f}) | "
            f"active={b_all[2]:+.4f} (SE={se_all[2]:.4f}), "
            f"enjoy={b_all[3]:+.4f} (SE={se_all[3]:.4f}), "
            f"mastery={b_all[4]:+.4f} (SE={se_all[4]:.4f})"
        )

    # === SIGNATURE 2: Aversive/Unpleasant Activity vs Resting vs Pleasant Activity (BACore Thm 5) ===
    print("\n=== SIG 2: Unpleasant Active (enjoy<=3) vs Resting/Inactive vs Pleasant Active (enjoy>=5) ===")
    unpleas = [(a, b) for a, b in complete if a["active"] == 1.0 and a["enjoy"] <= 3]
    resting = [(a, b) for a, b in complete if a["active"] == 0.0]
    pleas = [(a, b) for a, b in complete if a["active"] == 1.0 and a["enjoy"] >= 5]
    for label, grp in (("Unpleasant active (enjoy<=3)", unpleas), ("Resting/inactive", resting), ("Pleasant active (enjoy>=5)", pleas)):
        if grp:
            dv = [b["valence"] - a["valence"] for a, b in grp]
            print(f"  {label:28s}: n={len(grp):4d}, curr_val={mean(a['valence'] for a,_ in grp):+.3f}, next_val={mean(b['valence'] for _,b in grp):+.3f}, delta={mean(dv):+.3f}")
    if unpleas and resting:
        d, lo, hi = boot_diff_ci([a["valence"] for a, _ in unpleas], [a["valence"] for a, _ in resting])
        print(f"  Concurrent valence (unpleasant active - resting): {d:+.3f} (95% CI {lo:+.3f} to {hi:+.3f})")
        d2, lo2, hi2 = boot_diff_ci([b["valence"] for _, b in unpleas], [b["valence"] for _, b in resting])
        print(f"  Next-prompt valence (unpleasant active - resting): {d2:+.3f} (95% CI {lo2:+.3f} to {hi2:+.3f})")

    # === SIGNATURE 3: Anhedonia Blunting vs Mastery (BACore Thm 7) ===
    print("\n=== SIG 3: Anhedonia (SCL-90-R.32) Blunting of Enjoyment vs Mastery ===")
    # Map each day to its dated SCL-90-R.32 (nearest within +/-3 days)
    anh_by_day = {p["day"]: p["anhedonia"] for p in prompts if p["anhedonia"] is not None}
    anh_vals = sorted(set(anh_by_day.values()))
    print(f"  Distinct released SCL-90-R.32 values: {anh_vals} across {len(anh_by_day)} dated days")
    for lvl in anh_vals:
        sub = [
            (a, b) for a, b in complete
            if a["day"] in anh_by_day and anh_by_day[a["day"]] == lvl
        ]
        if len(sub) >= 20:
            # Concurrent and next-prompt associations with enjoy and mastery
            r_en_c = pearson([a["enjoy"] for a, _ in sub], [a["valence"] for a, _ in sub])
            r_ma_c = pearson([a["mastery"] for a, _ in sub], [a["valence"] for a, _ in sub])
            b_nxt, se_nxt, _ = ols_betas([[a["valence"], a["enjoy"], a["mastery"]] for a, _ in sub], [b["valence"] for _, b in sub])
            print(
                f"  Anhedonia={lvl:.0f} (n={len(sub):3d}): concurrent r(enjoy,val)={r_en_c:+.3f}, r(mastery,val)={r_ma_c:+.3f} | "
                f"next-prompt beta_enjoy={b_nxt[2]:+.3f} (SE={se_nxt[2]:.3f}), beta_mastery={b_nxt[3]:+.3f} (SE={se_nxt[3]:.3f})"
            )

    # === SIGNATURE 4: Overactivity & Cumulative Strain -> Next-Day Energy & Valence (BACore Thms 8-9) ===
    print("\n=== SIG 4: Daily Physical Activity & Sustained High Days -> Next-Day Energy & Valence ===")
    by_day = defaultdict(list)
    for p in prompts:
        by_day[p["day"]].append(p)
    daily = {}
    for day, ps in sorted(by_day.items()):
        phys = [p["phys"] for p in ps if p["phys"] is not None]
        val = [p["valence"] for p in ps if p["valence"] is not None]
        eng = [p["energy"] for p in ps if p["energy"] is not None]
        if len(phys) >= 3 and len(val) >= 3 and len(eng) >= 3:
            daily[day] = {"phys": mean(phys), "valence": mean(val), "energy": mean(eng)}
    phys_vals = [d["phys"] for d in daily.values()]
    med_p = median(phys_vals)
    sd_p = stdev(phys_vals)
    lo_cut, hi_cut = med_p - 0.5 * sd_p, med_p + 0.5 * sd_p
    bins = defaultdict(list)
    for day, d in sorted(daily.items()):
        nxt = daily.get(day + timedelta(days=1))
        prev = daily.get(day - timedelta(days=1))
        if not nxt:
            continue
        if d["phys"] < lo_cut:
            bname = "low (<med-0.5SD)"
        elif d["phys"] <= hi_cut:
            bname = "comfort band"
        else:
            bname = "high 2+ days" if (prev and prev["phys"] > hi_cut) else "high 1 day"
        bins[bname].append((d, nxt))
    print(f"  Daily phys median={med_p:.2f}, SD={sd_p:.2f} (band [{lo_cut:.2f}, {hi_cut:.2f}])")
    for bname in ("low (<med-0.5SD)", "comfort band", "high 1 day", "high 2+ days"):
        grp = bins[bname]
        if grp:
            de = [nxt["energy"] - cur["energy"] for cur, nxt in grp]
            dv = [nxt["valence"] - cur["valence"] for cur, nxt in grp]
            print(
                f"  {bname:18s}: n={len(grp):3d} | curr_eng={mean(c['energy'] for c,_ in grp):+.3f}, "
                f"next_eng={mean(n['energy'] for _,n in grp):+.3f} (delta={mean(de):+.3f}) | "
                f"next_val={mean(n['valence'] for _,n in grp):+.3f} (delta={mean(dv):+.3f})"
            )

    # === SIGNATURE 5: Functional Rest vs Pause When Fatigued vs Not Fatigued (BAFunction Thms 2 & 4) ===
    print("\n=== SIG 5: Functional Rest — Pausing When Depleted (tired>=5) vs Intact Energy (tired<=3) ===")
    for label, cond in (("Depleted (tired>=5)", lambda a: a["tired"] >= 5), ("Intact energy (tired<=3)", lambda a: a["tired"] <= 3)):
        p_rest = [(a, b) for a, b in complete if cond(a) and a["active"] == 0.0]
        p_act = [(a, b) for a, b in complete if cond(a) and a["active"] == 1.0]
        if p_rest and p_act:
            de_r = [b["energy"] - a["energy"] for a, b in p_rest]
            de_a = [b["energy"] - a["energy"] for a, b in p_act]
            dv_r = [b["valence"] - a["valence"] for a, b in p_rest]
            dv_a = [b["valence"] - a["valence"] for a, b in p_act]
            de_diff, de_lo, de_hi = boot_diff_ci(de_r, de_a)
            dv_diff, dv_lo, dv_hi = boot_diff_ci(dv_r, dv_a)
            print(f"  {label}: rest n={len(p_rest)}, active n={len(p_act)}")
            print(f"    Delta energy  (rest - active): {de_diff:+.3f} (95% CI {de_lo:+.3f} to {de_hi:+.3f}) [rest={mean(de_r):+.3f}, act={mean(de_a):+.3f}]")
            print(f"    Delta valence (rest - active): {dv_diff:+.3f} (95% CI {dv_lo:+.3f} to {dv_hi:+.3f}) [rest={mean(dv_r):+.3f}, act={mean(dv_a):+.3f}]")

    # === SIGNATURE 6: Routine — Activity Repetition vs Perceived Difficulty (BARoutine Thm 3) ===
    print("\n=== SIG 6: Routine — Activity Frequency vs Mean Effort (`act_difficul`) ===")
    by_code = defaultdict(list)
    for p in prompts:
        if p["act1"] is not None and p["act1"] not in INACTIVE_CODES and p["effort"] is not None:
            by_code[p["act1"]].append(p["effort"])
    codes = [(code, len(vals), mean(vals)) for code, vals in by_code.items() if len(vals) >= 3]
    if len(codes) >= 4:
        r_freq = pearson([math.log(c[1]) for c in codes], [c[2] for c in codes])
        print(f"  Active categories with >=3 prompts: {len(codes)}")
        print(f"  Correlation r(log(count), mean_effort) = {r_freq:+.3f} (negative = more frequent -> easier)")
        # Also compare first-half vs second-half effort within frequent categories (>=20 prompts)
        early_eff, late_eff = [], []
        for code, vals in by_code.items():
            if len(vals) >= 20:
                mid = len(vals) // 2
                early_eff.append(mean(vals[:mid]))
                late_eff.append(mean(vals[mid:]))
        if early_eff:
            print(f"  Within {len(early_eff)} frequent categories (>=20 obs): first-half effort={mean(early_eff):.3f}, second-half={mean(late_eff):.3f} (diff={mean(late_eff)-mean(early_eff):+.3f})")


if __name__ == "__main__":
    main()
