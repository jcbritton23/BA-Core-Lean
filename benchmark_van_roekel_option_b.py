"""Option B (Longer Timescale — BA-Style Lifestyle Advice): Van Roekel (2023, n=68, 1-8 blocks).

5-fold cross-validation grouped by participant (strictly zero leakage from held-out people),
matched apples-to-apples against the exact saved rows in van-roekel-results/forecasts.csv:
  • Yesterday's Original Lean & Stabilized Lean & Independent Return
  • Repeat latest, Recent average, Weighted average, Full past average
  • Fair Within-Person Linear VAR(1) (around each person's visible mean through cutoff)
  • Fitted Unified BAModel (single-track BAModel.lean equations on physical/social/mood/anhedonia)
"""

import csv
import os
import random
from collections import defaultdict
from pathlib import Path
from statistics import mean

OLD_DIR = Path(os.environ.get("BA_COHORT_DATA_DIR", str(Path(__file__).resolve().parent / "data")))


def boot_mean_ci(vals, n_boot=3000, seed=42):
    rng = random.Random(seed)
    n = len(vals)
    draws = [mean(vals[rng.randrange(n)] for _ in range(n)) for _ in range(n_boot)]
    draws.sort()
    return mean(vals), draws[int(0.025 * n_boot)], draws[int(0.975 * n_boot)]


def ridge_fit(X_rows, y, lam=20.0):
    n = len(y)
    k = len(X_rows[0]) + 1
    X = [[1.0] + list(r) for r in X_rows]
    XtX = [[sum(X[i][a] * X[i][b] for i in range(n)) for b in range(k)] for a in range(k)]
    for j in range(1, k):
        XtX[j][j] += lam
    Xty = [sum(X[i][a] * y[i] for i in range(n)) for a in range(k)]
    M = [XtX[i] + [Xty[i]] for i in range(k)]
    for col in range(k):
        piv = max(range(col, k), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        M[col] = [v / div for v in M[col]]
        for r in range(k):
            if r != col:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(k + 1)]
    return [M[i][k] for i in range(k)]


def coordinate_search(loss_fn, init_params, bounds, steps, rounds=3):
    params = list(init_params)
    best = loss_fn(params)
    for r in range(rounds):
        scale = 0.5 ** r
        for j in range(len(params)):
            step = steps[j] * scale
            lo, hi = bounds[j]
            for direction in (-1.0, 1.0):
                cand = list(params)
                cand[j] = min(hi, max(lo, params[j] + direction * step))
                if cand[j] == params[j]:
                    continue
                val = loss_fn(cand)
                if val < best - 1e-6:
                    best = val
                    params = cand
    return params, best


OUTCOMES = ("physicalActivity", "socialActivity", "lowMood", "anhedonia")


def rollout_bamodel_vr(p0, s0, v0, an0, pr, sr, vr, anr, params, max_h):
    """Single-track BAModel.lean rollout on Van Roekel's 4 channels:
    activity = combined (physical + social)/2, valence = 10 - lowMood, anhedonia.
    """
    alpha_p, alpha_s, alpha_v, alpha_an, v_def, an_def, v_to_p, v_to_s, an_to_act, hi_stress = params
    pa, sa, v, an, habit = p0, s0, v0, an0, 0.0
    a_ref = 0.5 * (pr + sr)
    denom_ref = 1.0 + max(0.0, anr)
    out = []
    for _ in range(max_h):
        act = 0.5 * (pa + sa)
        pb = max(0.0, a_ref - act)
        unit_q = denom_ref / (1.0 + max(0.0, an))
        r_def = max(0.0, a_ref - act * unit_q)
        hi_ex = max(0.0, act - (a_ref + 1.0))
        v_gap = max(0.0, vr - v)
        an_ex = max(0.0, an - anr)

        t_p = pr - v_to_p * v_gap - an_to_act * an_ex
        t_s = sr - v_to_s * v_gap - an_to_act * an_ex - 0.05 * habit
        t_v = vr - v_def * r_def - hi_stress * hi_ex
        t_an = anr + an_def * r_def

        pa = max(0.0, min(10.0, pa + alpha_p * (t_p - pa)))
        sa = max(0.0, min(10.0, sa + alpha_s * (t_s - sa)))
        v = max(0.0, min(10.0, v + alpha_v * (t_v - v)))
        an = max(0.0, min(10.0, an + alpha_an * (t_an - an)))
        habit = max(0.0, habit / 2.0 + 0.25 * pb)
        out.append({"physicalActivity": pa, "socialActivity": sa, "lowMood": 10.0 - v, "anhedonia": an})
    return out


def main():
    print("=" * 80)
    print("LONG-HORIZON OPTION B: VAN ROEKEL (n=68 persistent anhedonia, 1-8 blocks)")
    print("=" * 80)

    weeks_by_p = defaultdict(dict)
    with (OLD_DIR / "van-roekel-results/weekly.csv").open(newline="") as f:
        for r in csv.DictReader(f):
            vals = {}
            for c in OUTCOMES:
                if r[c] not in ("", "NA"):
                    vals[c] = float(r[c])
            if len(vals) == len(OUTCOMES):
                weeks_by_p[r["person"]][int(r["week"])] = vals

    old_preds = defaultdict(dict)
    with (OLD_DIR / "van-roekel-results/forecasts.csv").open(newline="") as f:
        for r in csv.DictReader(f):
            if r["mode"] != "joint" or r["history_weeks"] != "0" or r["outcome"] not in OUTCOMES:
                continue
            key = (r["person"], int(r["origin"]), int(r["target"]), int(r["horizon"]))
            old_preds[key][r["outcome"]] = {
                "actual": float(r["actual"]),
                "old_orig": float(r["original"]),
                "old_stab": float(r["stabilized"]),
                "old_indep": float(r["independent"]),
                "persistence": float(r["persistence"]),
                "weighted": float(r["weighted_mean"]),
                "past_mean": float(r["past_mean"]),
            }

    origins_by_p = defaultdict(dict)
    for (p, o, t, h) in old_preds:
        origins_by_p[p].setdefault(o, []).append((h, t))

    people = sorted(origins_by_p)
    rng = random.Random(42)
    shuffled = list(people)
    rng.shuffle(shuffled)
    folds = [set(shuffled[i::5]) for i in range(5)]

    per_person_err = defaultdict(lambda: defaultdict(lambda: defaultdict(lambda: defaultdict(list))))

    for test_people in folds:
        train_people = [p for p in people if p not in test_people]

        X_var = []
        Y_var = {c: [] for c in OUTCOMES}
        train_origins = []
        for p in train_people:
            ws = weeks_by_p[p]
            for w in sorted(ws):
                if w + 1 not in ws:
                    continue
                vis = [ws[k] for k in ws if k <= w]
                if len(vis) < 2:
                    continue
                refs = {c: mean(x[c] for x in vis) for c in OUTCOMES}
                cur, nxt = ws[w], ws[w + 1]
                X_var.append([cur[c] - refs[c] for c in OUTCOMES])
                for c in OUTCOMES:
                    Y_var[c].append(nxt[c] - refs[c])
            for o, targets in origins_by_p[p].items():
                vis = [ws[k] for k in ws if k <= o]
                if not vis or o not in ws:
                    continue
                refs = {c: mean(x[c] for x in vis) for c in OUTCOMES}
                train_origins.append((ws[o], refs, targets, ws))

        W_var = {c: ridge_fit(X_var, Y_var[c], lam=30.0) for c in OUTCOMES}

        def ba_loss(params):
            tot, cnt = 0.0, 0
            for cur, refs, targets, ws in train_origins:
                max_h = max(h for h, _ in targets)
                traj = rollout_bamodel_vr(
                    cur["physicalActivity"], cur["socialActivity"], 10.0 - cur["lowMood"], cur["anhedonia"],
                    refs["physicalActivity"], refs["socialActivity"], 10.0 - refs["lowMood"], refs["anhedonia"],
                    params, max_h,
                )
                for h, t in targets:
                    if t not in ws:
                        continue
                    pred = traj[h - 1]
                    for c in OUTCOMES:
                        tot += abs(pred[c] - ws[t][c])
                        cnt += 1
            return tot / cnt

        init_p = [0.5, 0.5, 0.5, 0.5, 0.05, 0.05, 0.05, 0.05, 0.05, 0.02]
        bounds = [(0.1, 1.0)] * 4 + [(0.0, 0.4)] * 6
        steps = [0.2] * 4 + [0.06] * 6
        best_ba, _ = coordinate_search(ba_loss, init_p, bounds, steps, rounds=3)

        for p in test_people:
            ws = weeks_by_p[p]
            for o, targets in origins_by_p[p].items():
                vis = [ws[k] for k in ws if k <= o]
                refs = {c: mean(x[c] for x in vis) for c in OUTCOMES}
                cur = ws[o]
                max_h = max(h for h, _ in targets)

                # Rollout VAR(1)
                d = [cur[c] - refs[c] for c in OUTCOMES]
                var_traj = []
                for _ in range(max_h):
                    nd = [W_var[c][0] + sum(W_var[c][j + 1] * d[j] for j in range(4)) for c in OUTCOMES]
                    d = nd
                    var_traj.append({c: min(10.0, max(0.0, refs[c] + d[j])) for j, c in enumerate(OUTCOMES)})

                ba_traj = rollout_bamodel_vr(
                    cur["physicalActivity"], cur["socialActivity"], 10.0 - cur["lowMood"], cur["anhedonia"],
                    refs["physicalActivity"], refs["socialActivity"], 10.0 - refs["lowMood"], refs["anhedonia"],
                    best_ba, max_h,
                )

                for h, t in targets:
                    key = (p, o, t, h)
                    for c in OUTCOMES:
                        if c not in old_preds[key]:
                            continue
                        rec = old_preds[key][c]
                        actual = rec["actual"]
                        preds = {
                            "old_orig": rec["old_orig"],
                            "old_stab": rec["old_stab"],
                            "weighted": rec["weighted"],
                            "past_mean": rec["past_mean"],
                            "var1": var_traj[h - 1][c],
                            "new_ba": ba_traj[h - 1][c],
                        }
                        for m, prd in preds.items():
                            per_person_err[c][h][m][p].append(abs(prd - actual))
                            per_person_err[c]["all"][m][p].append(abs(prd - actual))
                            if h >= 4:
                                per_person_err[c]["h4_8"][m][p].append(abs(prd - actual))

    models = ("old_orig", "old_stab", "weighted", "past_mean", "var1", "new_ba")
    labels = {
        "old_orig": "OldLean", "old_stab": "StabLean", "weighted": "WtdAvg",
        "past_mean": "PastAvg", "var1": "VAR(1)", "new_ba": "New BA",
    }

    for c in OUTCOMES:
        print(f"\n--- Outcome: {c} (0-10 scale, participant-weighted MAE; lower is better) ---")
        hdr = f"  {'Horizon':>8s} | " + " | ".join(f"{labels[m]:>8s}" for m in models)
        print(hdr)
        print("  " + "-" * (len(hdr) - 2))
        for h in (1, 2, 4, 6, "h4_8", "all"):
            if not per_person_err[c][h]["new_ba"]:
                continue
            vals = {m: mean(mean(es) for es in per_person_err[c][h][m].values()) for m in models}
            lbl = "All 1-8" if h == "all" else ("Wks 4-8" if h == "h4_8" else f"Blk {h}")
            print(f"  {lbl:>8s} | " + " | ".join(f"{vals[m]:8.3f}" for m in models))
        for band, blbl in (("all", "All 1-8"), ("h4_8", "Wks 4-8")):
            ps = sorted(per_person_err[c][band]["new_ba"])
            for comp in ("old_stab", "weighted", "var1"):
                gains = [mean(per_person_err[c][band][comp][p]) - mean(per_person_err[c][band]["new_ba"][p]) for p in ps]
                g, lo, hi = boot_mean_ci(gains)
                print(f"  {blbl} gain (New BA over {labels[comp]:8s}): {g:+.4f} (95% CI {lo:+.4f} to {hi:+.4f})")


if __name__ == "__main__":
    main()
