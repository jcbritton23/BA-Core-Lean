"""Approach A (Clinical Avoidance Test): Fisher et al. (2017, openESM 0033, n=40 MDD/GAD).

Tests BAModel.lean Layer 2 & cross-layer avoidance theorems on 40 diagnosed MDD/GAD patients
(4 prompts/day over ~30 days, within-person centered, participant-level bootstrap 95% CIs):
  1. Avoidance (`avoid_activity`, `avoid_people`, `procrastination`) -> next-prompt & next-day
     valence (`-down`, `positive`), energy (`energetic`), and `anhedonia` (controlling for current state).
  2. Backward spiral arrow: do low valence (`down`), low energy (`fatigue`), and `anhedonia`
     independently predict HIGHER next-prompt `avoid_activity`?
  3. Avoidance habit persistence: does `avoid_activity_t` strongly predict `avoid_activity_{t+1}`?
  4. Depleted vs. Intact-Energy Avoidance: does stepping back/avoiding when fatigued vs.
     not fatigued differ in next-prompt energy recovery and valence?
"""

import csv
import random
from collections import defaultdict
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent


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


def boot_fe_ols(by_person_rows, x_idx, y_idx, n_boot=1000, seed=42):
    pids = sorted(by_person_rows)
    all_rows = [r for pid in pids for r in by_person_rows[pid]]
    pt = ols_simple([[r[i] for i in x_idx] for r in all_rows], [r[y_idx] for r in all_rows])
    rng = random.Random(seed)
    k = len(x_idx)
    boots = [[] for _ in range(k)]
    for _ in range(n_boot):
        samp = []
        for _ in range(len(pids)):
            samp.extend(by_person_rows[pids[rng.randrange(len(pids))]])
        b = ols_simple([[r[i] for i in x_idx] for r in samp], [r[y_idx] for r in samp])
        if b is not None:
            for j in range(k):
                boots[j].append(b[j + 1])
    out = []
    for j in range(k):
        boots[j].sort()
        out.append((pt[j + 1], boots[j][int(0.025 * len(boots[j]))], boots[j][int(0.975 * len(boots[j]))]))
    return out, len(pids), len(all_rows)


def boot_mean_ci(vals, n_boot=3000, seed=42):
    rng = random.Random(seed)
    n = len(vals)
    draws = [mean(vals[rng.randrange(n)] for _ in range(n)) for _ in range(n_boot)]
    draws.sort()
    return mean(vals), draws[int(0.025 * n_boot)], draws[int(0.975 * n_boot)]


def main():
    by_person = defaultdict(list)
    with (HERE / "data" / "fisher_ts.tsv").open(newline="", encoding="utf-8-sig") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            pid = row["id"]
            day = int(row["day"])
            rec = {
                "day": day,
                "start": row["start"],
                "down": parse_float(row["down"]),
                "positive": parse_float(row["positive"]),
                "energetic": parse_float(row["energetic"]),
                "fatigue": parse_float(row["fatigue"]),
                "anhedonia": parse_float(row["anhedonia"]),
                "avoid_act": parse_float(row["avoid_activity"]),
                "avoid_ppl": parse_float(row["avoid_people"]),
                "procrast": parse_float(row["procrastination"]),
                "worried": parse_float(row["worried"]),
            }
            if all(rec[k] is not None for k in ("down", "positive", "energetic", "fatigue", "anhedonia", "avoid_act", "avoid_ppl", "procrast")):
                # Put on 0-10 scale (Fisher raw is 0-100) for readability
                for k in ("down", "positive", "energetic", "fatigue", "anhedonia", "avoid_act", "avoid_ppl", "procrast"):
                    rec[k] /= 10.0
                rec["valence"] = 10.0 - rec["down"]  # higher = better mood
                rec["avoid_comp"] = (rec["avoid_act"] + rec["avoid_ppl"] + rec["procrast"]) / 3.0
                by_person[pid].append(rec)

    for pid in by_person:
        by_person[pid].sort(key=lambda r: (r["day"], r["start"]))

    print(f"Loaded {sum(len(v) for v in by_person.values())} complete prompts across {len(by_person)} MDD/GAD patients (Fisher 2017)")

    # Build person-centered same-day prompt pairs (t -> t+1, ~4 hrs apart) AND daily pairs (day -> day+1)
    prompt_pairs = defaultdict(list)
    daily_pairs = defaultdict(list)
    rest_vs_avoid = defaultdict(lambda: defaultdict(list))

    keys = ("valence", "positive", "energetic", "fatigue", "anhedonia", "avoid_act", "avoid_comp")
    for pid, rows in by_person.items():
        if len(rows) < 10:
            continue
        means = {k: mean(r[k] for r in rows) for k in keys}
        for a, b in zip(rows, rows[1:]):
            if a["day"] == b["day"]:
                prompt_pairs[pid].append((
                    a["valence"] - means["valence"],        # 0
                    a["energetic"] - means["energetic"],    # 1
                    a["anhedonia"] - means["anhedonia"],    # 2
                    a["avoid_act"] - means["avoid_act"],    # 3
                    a["avoid_comp"] - means["avoid_comp"],  # 4
                    b["valence"] - means["valence"],        # 5: next_valence
                    b["energetic"] - means["energetic"],    # 6: next_energetic
                    b["anhedonia"] - means["anhedonia"],    # 7: next_anhedonia
                    b["avoid_act"] - means["avoid_act"],    # 8: next_avoid_act
                    b["avoid_comp"] - means["avoid_comp"],  # 9: next_avoid_comp
                ))
                # Split high avoidance (above person mean) by fatigued vs intact energy
                if a["avoid_act"] > means["avoid_act"] + 0.5:
                    grp = "avoid_when_fatigued" if a["fatigue"] > means["fatigue"] else "avoid_when_intact_energy"
                    rest_vs_avoid[pid][grp].append((b["energetic"] - a["energetic"], b["valence"] - a["valence"], b["valence"] - means["valence"]))

        # Daily averages
        by_day = defaultdict(list)
        for r in rows:
            by_day[r["day"]].append(r)
        days = {d: {k: mean(r[k] for r in rs) for k in keys} for d, rs in by_day.items() if len(rs) >= 2}
        if len(days) < 5:
            continue
        dmeans = {k: mean(v[k] for v in days.values()) for k in keys}
        for d, cur in sorted(days.items()):
            if d + 1 not in days:
                continue
            nxt = days[d + 1]
            daily_pairs[pid].append((
                cur["valence"] - dmeans["valence"],        # 0
                cur["energetic"] - dmeans["energetic"],    # 1
                cur["anhedonia"] - dmeans["anhedonia"],    # 2
                cur["avoid_act"] - dmeans["avoid_act"],    # 3
                cur["avoid_comp"] - dmeans["avoid_comp"],  # 4
                nxt["valence"] - dmeans["valence"],        # 5
                nxt["energetic"] - dmeans["energetic"],    # 6
                nxt["anhedonia"] - dmeans["anhedonia"],    # 7
                nxt["avoid_act"] - dmeans["avoid_act"],    # 8
                nxt["avoid_comp"] - dmeans["avoid_comp"],  # 9
            ))

    for scale_name, pairs in (("SAME-DAY NEXT PROMPT (~4 hrs later)", prompt_pairs), ("NEXT DAY (day -> day+1)", daily_pairs)):
        print(f"\n==================================================================")
        print(f"TIMESCALE: {scale_name}")
        print(f"==================================================================")
        for tname, tidx in (
            ("next_valence (10-down)", 5),
            ("next_energetic", 6),
            ("next_anhedonia", 7),
            ("next_avoid_activity", 8),
        ):
            res, np_, nr_ = boot_fe_ols(pairs, [0, 1, 2, 3], tidx)
            print(f"  Predicting {tname:24s} [n={np_} patients, pairs={nr_}]:")
            for pname, (b, lo, hi) in zip(("valence_t", "energetic_t", "anhedonia_t", "avoid_act_t"), res):
                sig = " *" if (lo > 0 or hi < 0) else ""
                print(f"    {pname:14s}: beta={b:+.4f} (95% CI {lo:+.4f} to {hi:+.4f}){sig}")

    print("\n=== REST VS AVOIDANCE CHECK: High Avoid-Activity When Fatigued vs Intact Energy ===")
    for grp in ("avoid_when_fatigued", "avoid_when_intact_energy"):
        de = [mean(x[0] for x in g[grp]) for g in rest_vs_avoid.values() if grp in g]
        dv = [mean(x[1] for x in g[grp]) for g in rest_vs_avoid.values() if grp in g]
        nv = [mean(x[2] for x in g[grp]) for g in rest_vs_avoid.values() if grp in g]
        if len(de) >= 10:
            me, loe, hie = boot_mean_ci(de)
            mv, lov, hiv = boot_mean_ci(dv)
            mnv, lonv, hinv = boot_mean_ci(nv)
            print(f"  {grp:26s} (n={len(de):2d} patients): dEnergy={me:+.3f} ({loe:+.3f} to {hie:+.3f}) | dValence={mv:+.3f} ({lov:+.3f} to {hiv:+.3f}) | next_val_dev={mnv:+.3f} ({lonv:+.3f} to {hinv:+.3f})")


if __name__ == "__main__":
    main()
