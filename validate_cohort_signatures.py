"""Approach A: Validate qualitative Lean theorem signatures on multi-person cohorts.

Uses already-processed open-source weekly files from Kuczynski (n=448, CC BY-NC 4.0)
and Van Roekel (n=68, CC BY-NC 4.0), with participant-level inference (no pooling
overlapping weeks as independent):
  A. Within-person inverted-U / comfort-band check (low vs comfort vs high activity -> next-week valence)
  B. Bidirectional BA loop & independent anhedonia drag on next-week activity (within-person OLS)
  C. Gray-zone vs. bimodal trap distribution across people
"""

import csv
import math
import os
import random
from collections import defaultdict
from pathlib import Path
from statistics import mean, median, quantiles, stdev

OLD_DIR = Path(os.environ.get("BA_COHORT_DATA_DIR", str(Path(__file__).resolve().parent / "data")))


def load_weekly(path: Path, cols):
    by_person = defaultdict(dict)
    with path.open(newline="") as f:
        for row in csv.DictReader(f):
            p = row["person"]
            w = int(row["week"])
            vals = {}
            for c in cols:
                v = row.get(c, "")
                if v not in ("", "NA"):
                    vals[c] = float(v)
            if vals:
                by_person[p][w] = vals
    return by_person


def boot_mean_ci(values, n_boot=4000, seed=42):
    rng = random.Random(seed)
    n = len(values)
    draws = [mean(values[rng.randrange(n)] for _ in range(n)) for _ in range(n_boot)]
    draws.sort()
    return mean(values), draws[int(0.025 * n_boot)], draws[int(0.975 * n_boot)]


def ols_simple(X_rows, y):
    n = len(y)
    k = len(X_rows[0]) + 1
    X = [[1.0] + list(r) for r in X_rows]
    XtX = [[sum(X[i][a] * X[i][b] for i in range(n)) for b in range(k)] for a in range(k)]
    Xty = [sum(X[i][a] * y[i] for i in range(n)) for a in range(k)]
    M = [XtX[i] + [Xty[i]] for i in range(k)]
    for col in range(k):
        piv = max(range(col, k), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        if abs(div) < 1e-12:
            return None
        M[col] = [v / div for v in M[col]]
        for r in range(k):
            if r != col:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(k + 1)]
    return [M[i][k] for i in range(k)]


def analyze_cohort(name: str, data, act_col: str):
    print(f"\n=================================================================")
    print(f"COHORT: {name} | Activity measure: {act_col} | People: {len(data)}")
    print(f"=================================================================")

    # --- SIG A: Within-person Low vs Comfort Band vs High Activity -> Next-Week Valence Change ---
    # valence = 10 - lowMood (higher = better)
    person_bins = defaultdict(lambda: defaultdict(list))
    centered_pairs = []  # (person, act_c, val_c, anh_c, nxt_act_c, nxt_val_c, nxt_anh_c)

    for person, weeks in data.items():
        elig = [
            (w, v[act_col], 10.0 - v["lowMood"], v["anhedonia"])
            for w, v in sorted(weeks.items())
            if act_col in v and "lowMood" in v and "anhedonia" in v
        ]
        if len(elig) < 4:
            continue
        m_act = mean(x[1] for x in elig)
        s_act = stdev(x[1] for x in elig)
        m_val = mean(x[2] for x in elig)
        m_anh = mean(x[3] for x in elig)
        by_w = {w: (a, v, an) for w, a, v, an in elig}
        for w, a, v, an in elig:
            if w + 1 not in by_w:
                continue
            na, nv, nan = by_w[w + 1]
            centered_pairs.append((person, a - m_act, v - m_val, an - m_anh, na - m_act, nv - m_val, nan - m_anh))
            if s_act > 1e-6:
                z = (a - m_act) / s_act
                b = "low (<-0.5SD)" if z < -0.5 else ("high (>+0.5SD)" if z > 0.5 else "comfort band")
                person_bins[person][b].append((nv - v, nv - m_val, v - m_val))
                if z > 1.0:
                    person_bins[person]["very high (>+1SD)"].append((nv - v, nv - m_val, v - m_val))

    print("\n--- SIG A: Activity Zone (relative to person's own usual) -> Next-Week Valence ---")
    for b in ("low (<-0.5SD)", "comfort band", "high (>+0.5SD)", "very high (>+1SD)"):
        # Person-level mean of (next_valence - person_mean_valence) and (next_valence - curr_valence)
        nxt_dev = [mean(x[1] for x in bins[b]) for bins in person_bins.values() if b in bins]
        curr_dev = [mean(x[2] for x in bins[b]) for bins in person_bins.values() if b in bins]
        if len(nxt_dev) >= 10:
            m_n, lo_n, hi_n = boot_mean_ci(nxt_dev)
            m_c, _, _ = boot_mean_ci(curr_dev)
            print(f"  {b:18s}: n_people={len(nxt_dev):3d} | curr_val_dev={m_c:+.3f} -> next_val_dev={m_n:+.3f} (95% CI {lo_n:+.3f} to {hi_n:+.3f})")

    # Paired within-person comparisons on next-week valence deviation
    for b1, b2 in (("comfort band", "low (<-0.5SD)"), ("high (>+0.5SD)", "comfort band"), ("very high (>+1SD)", "comfort band")):
        diffs = [
            mean(x[1] for x in bins[b1]) - mean(x[1] for x in bins[b2])
            for bins in person_bins.values()
            if b1 in bins and b2 in bins
        ]
        if len(diffs) >= 10:
            m_d, lo_d, hi_d = boot_mean_ci(diffs)
            print(f"  Paired ({b1} minus {b2}): {m_d:+.3f} (95% CI {lo_d:+.3f} to {hi_d:+.3f}, n={len(diffs)})")

    # --- SIG B: Within-Person Cross-Lagged Slopes (Participant-Bootstrapped Fixed-Effects OLS) ---
    print("\n--- SIG B: Within-Person Fixed-Effects Cross-Lags (Participant Bootstrap 95% CI) ---")
    by_p_pairs = defaultdict(list)
    for row in centered_pairs:
        by_p_pairs[row[0]].append(row[1:])
    people_ids = sorted(by_p_pairs)

    def fe_betas(pairs_list, target_idx):
        # target_idx: 3=nxt_act, 4=nxt_val, 5=nxt_anh; predictors: [0=act, 1=val, 2=anh]
        X = [[r[0], r[1], r[2]] for r in pairs_list]
        y = [r[target_idx] for r in pairs_list]
        return ols_simple(X, y)

    all_rows = [r for pid in people_ids for r in by_p_pairs[pid]]
    rng = random.Random(101)
    n_boot = 1000
    for target_name, tidx in (("next_activity", 3), ("next_valence", 4), ("next_anhedonia", 5)):
        pt = fe_betas(all_rows, tidx)
        boot_b = [[], [], []]
        for _ in range(n_boot):
            sample_rows = []
            for _ in range(len(people_ids)):
                pid = people_ids[rng.randrange(len(people_ids))]
                sample_rows.extend(by_p_pairs[pid])
            b = fe_betas(sample_rows, tidx)
            if b is not None:
                for j in range(3):
                    boot_b[j].append(b[j + 1])
        for j in range(3):
            boot_b[j].sort()
        print(f"  Predicting {target_name} (n_people={len(people_ids)}, n_pairs={len(all_rows)}):")
        for j, pname in enumerate(("activity_t", "valence_t", "anhedonia_t")):
            lo = boot_b[j][int(0.025 * len(boot_b[j]))]
            hi = boot_b[j][int(0.975 * len(boot_b[j]))]
            print(f"    {pname:12s}: beta={pt[j+1]:+.4f} (95% CI {lo:+.4f} to {hi:+.4f})")

    # --- SIG C: Gray Zone vs Bimodal Trap Distribution ---
    print("\n--- SIG C: Person-Mean Distribution (Gray Zone vs Zero-Activity Trap) ---")
    p_means = []
    for person, weeks in data.items():
        elig = [(v[act_col], 10.0 - v["lowMood"], v["anhedonia"]) for v in weeks.values()
                if act_col in v and "lowMood" in v and "anhedonia" in v]
        if len(elig) >= 4:
            p_means.append((mean(x[0] for x in elig), mean(x[1] for x in elig), mean(x[2] for x in elig)))
    acts = [x[0] for x in p_means]
    vals = [x[1] for x in p_means]
    anhs = [x[2] for x in p_means]
    near_zero_act = sum(a < 1.0 for a in acts)
    mid_gray_val = sum(3.0 <= v <= 7.0 for v in vals)
    severe_dep_val = sum(v < 3.0 for v in vals)
    high_val = sum(v > 7.0 for v in vals)
    qs_v = quantiles(vals, n=4)
    qs_a = quantiles(acts, n=4)
    print(f"  n_people={len(p_means)} | Activity Q1/Med/Q3 = {qs_a[0]:.2f} / {qs_a[1]:.2f} / {qs_a[2]:.2f} | Near-zero (<1/10): {near_zero_act} ({100*near_zero_act/len(p_means):.1f}%)")
    print(f"  Valence (0-10, higher=better) Q1/Med/Q3 = {qs_v[0]:.2f} / {qs_v[1]:.2f} / {qs_v[2]:.2f}")
    print(f"  Bands: severe (<3): {severe_dep_val} ({100*severe_dep_val/len(p_means):.1f}%), gray zone (3-7): {mid_gray_val} ({100*mid_gray_val/len(p_means):.1f}%), healthy (>7): {high_val} ({100*high_val/len(p_means):.1f}%)")


def main():
    kuc = load_weekly(OLD_DIR / "kuczynski-results/weekly.csv", ("lowMood", "anhedonia", "socialActivity"))
    analyze_cohort("Kuczynski (2021, community adults)", kuc, "socialActivity")

    vr = load_weekly(OLD_DIR / "van-roekel-results/weekly.csv", ("lowMood", "anhedonia", "socialActivity", "physicalActivity"))
    analyze_cohort("Van Roekel (2023, persistent-anhedonia young adults)", vr, "socialActivity")
    analyze_cohort("Van Roekel (2023, persistent-anhedonia young adults)", vr, "physicalActivity")


if __name__ == "__main__":
    main()
