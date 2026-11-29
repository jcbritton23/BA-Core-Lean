"""Approach A: Validate Lean BA principles + carryover on Campbell et al. (2025, Study 4).

260+ participants, 5 check-ins/day over 6 days (6,031 rows) with:
  - Activity & ActivityTimeSpent (objective behavior)
  - HappyFull (enjoyment/pleasantness), MeaningFull (valued), CompetentFull (mastery)
  - EffortFull (effort)
  - SWB (mood valence), WarnD_sad (sadness), WarnD_stress (stress)
  - CESD (baseline depression symptom level)

All cohort inferences use participant-level centering and participant-level bootstrapping.
"""

import csv
import math
import random
from collections import defaultdict
from pathlib import Path
from statistics import mean, median, quantiles


def parse_float(v):
    if v in (None, "", "NA", "NaN"):
        return None
    try:
        return float(v)
    except ValueError:
        return None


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


def boot_mean_ci(vals, n_boot=3000, seed=42):
    rng = random.Random(seed)
    n = len(vals)
    draws = [mean(vals[rng.randrange(n)] for _ in range(n)) for _ in range(n_boot)]
    draws.sort()
    return mean(vals), draws[int(0.025 * n_boot)], draws[int(0.975 * n_boot)]


def boot_fe_ols(by_person_rows, x_indices, y_idx, n_boot=600, seed=77):
    pids = sorted(by_person_rows)
    all_rows = [r for pid in pids for r in by_person_rows[pid]]
    pt = ols_simple([[r[i] for i in x_indices] for r in all_rows], [r[y_idx] for r in all_rows])
    rng = random.Random(seed)
    k = len(x_indices)
    boots = [[] for _ in range(k)]
    for _ in range(n_boot):
        samp = []
        for _ in range(len(pids)):
            samp.extend(by_person_rows[pids[rng.randrange(len(pids))]])
        b = ols_simple([[r[i] for i in x_indices] for r in samp], [r[y_idx] for r in samp])
        if b is not None:
            for j in range(k):
                boots[j].append(b[j + 1])
    res = []
    for j in range(k):
        boots[j].sort()
        res.append((pt[j + 1], boots[j][int(0.025 * len(boots[j]))], boots[j][int(0.975 * len(boots[j]))]))
    return res, len(pids), len(all_rows)


def main():
    path = Path(__file__).resolve().parent / "data" / "campbell_study4.csv"
    by_person = defaultdict(list)
    cesd_by_person = {}

    with path.open(newline="", encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            pid = row["Participant_ID"]
            order = parse_float(row["SurveyOrder"])
            day = row["Record_Date"]
            cesd = parse_float(row["CESD"])
            if cesd is not None:
                cesd_by_person[pid] = cesd
            rec = {
                "order": order,
                "day": day,
                "activity": (row.get("Activity") or "").strip().lower(),
                "mins": parse_float(row["ActivityTimeSpent"]),
                "enjoy": parse_float(row["HappyFull"]),
                "meaning": parse_float(row["MeaningFull"]),
                "mastery": parse_float(row["CompetentFull"]),
                "effort": parse_float(row["EffortFull"]),
                "swb": parse_float(row["SWB"]),
                "sad": parse_float(row["WarnD_sad"]),
                "stress": parse_float(row["WarnD_stress"]),
            }
            if rec["order"] is not None:
                by_person[pid].append(rec)

    for pid in by_person:
        by_person[pid].sort(key=lambda r: r["order"])

    print(f"Loaded {sum(len(v) for v in by_person.values())} rows across {len(by_person)} participants (Campbell et al. 2025, Study 4)")

    # Quick scale summary
    for key in ("enjoy", "meaning", "mastery", "effort", "swb", "stress", "mins"):
        vs = [r[key] for rows in by_person.values() for r in rows if r[key] is not None]
        print(f"  {key:8s}: n={len(vs):4d}, min={min(vs):.2f}, med={median(vs):.2f}, max={max(vs):.2f}")

    # Build person-centered concurrent rows AND consecutive same-day pairs (t -> t+1)
    conc_by_p = defaultdict(list)
    pair_by_p = defaultdict(list)
    diff_act_pairs_by_p = defaultdict(list)

    for pid, rows in by_person.items():
        valid = [
            r for r in rows
            if all(r[k] is not None for k in ("enjoy", "meaning", "mastery", "effort", "swb", "stress"))
        ]
        if len(valid) < 5:
            continue
        means = {k: mean(r[k] for r in valid) for k in ("enjoy", "meaning", "mastery", "effort", "swb", "stress")}
        mins_vals = [r["mins"] for r in valid if r["mins"] is not None]
        m_mins = mean(mins_vals) if mins_vals else 0.0

        for r in valid:
            mins_c = (r["mins"] - m_mins) if r["mins"] is not None else 0.0
            conc_by_p[pid].append((
                r["enjoy"] - means["enjoy"],       # 0
                r["meaning"] - means["meaning"],   # 1
                r["mastery"] - means["mastery"],   # 2
                r["effort"] - means["effort"],     # 3
                r["swb"] - means["swb"],           # 4
                r["stress"] - means["stress"],     # 5
                mins_c,                            # 6
            ))

        # Consecutive same-day check-in pairs
        for a, b in zip(valid, valid[1:]):
            if a["day"] == b["day"] and b["order"] - a["order"] == 1:
                tup = (
                    a["enjoy"] - means["enjoy"],       # 0
                    a["meaning"] - means["meaning"],   # 1
                    a["mastery"] - means["mastery"],   # 2
                    a["effort"] - means["effort"],     # 3
                    a["swb"] - means["swb"],           # 4
                    a["stress"] - means["stress"],     # 5
                    b["swb"] - means["swb"],           # 6: next_swb
                    b["stress"] - means["stress"],     # 7: next_stress
                    b["enjoy"] - means["enjoy"],       # 8: next_enjoy
                    b["meaning"] - means["meaning"],   # 9: next_meaning
                )
                pair_by_p[pid].append(tup)
                if a["activity"] and b["activity"] and a["activity"] != b["activity"]:
                    diff_act_pairs_by_p[pid].append(tup)

    # === TEST 1: Pleasantness, Valued/Meaning, Mastery, Effort -> Same-Prompt Mood & Stress ===
    print("\n=== TEST 1: All 3 BA Qualities + Effort -> Same-Check-In Mood (SWB) & Stress (Within-Person) ===")
    res_swb, np1, nr1 = boot_fe_ols(conc_by_p, [0, 1, 2, 3], 4)
    print(f"  Same-check-in Mood (SWB) [n_people={np1}, n_obs={nr1}]:")
    for name, (b, lo, hi) in zip(("enjoy (pleasant)", "meaning (valued)", "mastery (comp)", "effort"), res_swb):
        print(f"    {name:18s}: beta={b:+.4f} (95% CI {lo:+.4f} to {hi:+.4f})")

    res_str, _, _ = boot_fe_ols(conc_by_p, [0, 1, 2, 3], 5)
    print(f"  Same-check-in Stress [n_people={np1}, n_obs={nr1}]:")
    for name, (b, lo, hi) in zip(("enjoy (pleasant)", "meaning (valued)", "mastery (comp)", "effort"), res_str):
        print(f"    {name:18s}: beta={b:+.4f} (95% CI {lo:+.4f} to {hi:+.4f})")

    # === TEST 2: Same-Day Next-Check-In Mood (2-3 hrs later), Controlling for Current Mood ===
    print("\n=== TEST 2: Next-Check-In Mood (2-3 hrs later) Controlling for Current Mood ===")
    res_nxt, np2, nr2 = boot_fe_ols(pair_by_p, [4, 0, 1, 2, 3], 6)
    print(f"  Next-check-in Mood (SWB_t+1) [n_people={np2}, n_pairs={nr2}]:")
    for name, (b, lo, hi) in zip(("curr_mood (SWB_t)", "enjoy_t", "meaning_t", "mastery_t", "effort_t"), res_nxt):
        print(f"    {name:18s}: beta={b:+.4f} (95% CI {lo:+.4f} to {hi:+.4f})")

    # === TEST 3: High Effort + Low Reward (Draining) vs High Effort + High Meaning/Mastery (Valued) ===
    print("\n=== TEST 3: High Effort (Draining vs Valued/Masterful) vs Low-Effort Rest/Passive ===")
    buckets = defaultdict(lambda: defaultdict(list))
    for pid, rows in by_person.items():
        valid = [r for r in rows if all(r[k] is not None for k in ("enjoy", "meaning", "mastery", "effort", "swb", "stress"))]
        if len(valid) < 5:
            continue
        m_swb = mean(r["swb"] for r in valid)
        m_str = mean(r["stress"] for r in valid)
        for r in valid:
            if r["effort"] <= 2:
                bname = "low_effort (<=2)"
            elif r["effort"] >= 5 and r["enjoy"] <= 3 and r["meaning"] <= 3:
                bname = "high_effort_draining"
            elif r["effort"] >= 5 and (r["meaning"] >= 5 or r["mastery"] >= 5):
                bname = "high_effort_valued_mastery"
            else:
                continue
            buckets[pid][bname].append((r["swb"] - m_swb, r["stress"] - m_str))
    for bname in ("high_effort_draining", "low_effort (<=2)", "high_effort_valued_mastery"):
        swb_p = [mean(x[0] for x in bs[bname]) for bs in buckets.values() if bname in bs]
        str_p = [mean(x[1] for x in bs[bname]) for bs in buckets.values() if bname in bs]
        if len(swb_p) >= 10:
            ms, los, his = boot_mean_ci(swb_p)
            mt, lot, hit = boot_mean_ci(str_p)
            print(f"  {bname:28s} (n={len(swb_p):3d} people): mood_dev={ms:+.3f} ({los:+.3f} to {his:+.3f}) | stress_dev={mt:+.3f} ({lot:+.3f} to {hit:+.3f})")

    # === TEST 4: Depressed (Top Third CESD) vs Non-Depressed (Bottom Third CESD) ===
    print("\n=== TEST 4: High-Depression (Top Third CESD) vs Low-Depression (Bottom Third CESD) ===")
    cesd_vals = [cesd_by_person[pid] for pid in conc_by_p if pid in cesd_by_person]
    q1, _, q3 = quantiles(cesd_vals, n=4)
    low_dep = {pid: conc_by_p[pid] for pid in conc_by_p if pid in cesd_by_person and cesd_by_person[pid] <= q1}
    high_dep = {pid: conc_by_p[pid] for pid in conc_by_p if pid in cesd_by_person and cesd_by_person[pid] >= q3}
    print(f"  CESD quartiles: Q1={q1:.2f} (low_dep n={len(low_dep)}), Q3={q3:.2f} (high_dep n={len(high_dep)})")
    for label, sub in (("Low CESD (bottom 25%)", low_dep), ("High CESD (top 25%)", high_dep)):
        res, np_g, nr_g = boot_fe_ols(sub, [0, 1, 2, 3], 4)
        print(f"  {label} [n={np_g}, obs={nr_g}] -> Same-check-in Mood (SWB):")
        for name, (b, lo, hi) in zip(("enjoy", "meaning", "mastery", "effort"), res):
            print(f"    {name:10s}: beta={b:+.4f} (95% CI {lo:+.4f} to {hi:+.4f})")

    # === TEST 5: John's Carryover Hypothesis (Enjoyment_t -> Enjoyment_t+1 Across DIFFERENT Activities!) ===
    print("\n=== TEST 5: Carryover Hypothesis — Does Enjoyment_t Carry Over Into Enjoyment_t+1? ===")
    res_c1, npc1, nrc1 = boot_fe_ols(pair_by_p, [0, 4], 8)
    print(f"  All consecutive same-day pairs [n_people={npc1}, n_pairs={nrc1}] -> next_enjoy:")
    for name, (b, lo, hi) in zip(("enjoy_t", "mood_t (SWB_t)"), res_c1):
        print(f"    {name:16s}: beta={b:+.4f} (95% CI {lo:+.4f} to {hi:+.4f})")

    res_c2, npc2, nrc2 = boot_fe_ols(diff_act_pairs_by_p, [0, 4], 8)
    print(f"  STRICT: Only when Activity CHANGED (Act_t+1 != Act_t) [n_people={npc2}, n_pairs={nrc2}] -> next_enjoy:")
    for name, (b, lo, hi) in zip(("enjoy_t", "mood_t (SWB_t)"), res_c2):
        print(f"    {name:16s}: beta={b:+.4f} (95% CI {lo:+.4f} to {hi:+.4f})")


if __name__ == "__main__":
    main()
