"""Option B: Cross-validated individual prediction benchmarks for the unified BAModel.

5-fold cross-validation grouped by participant (strictly zero leakage from held-out people):

Benchmark 1 — Kuczynski (n=426, 1-8 weeks ahead, apples-to-apples with previous project):
  Compares:
    • Yesterday's Frozen Lean (exact saved predictions from kuczynski-results/forecasts.csv)
    • Repeat latest & Recent average (up to 3 weeks) & Full past average through cutoff
    • Fair Within-Person Linear VAR(1) (around each person's visible mean through cutoff)
    • Fitted Unified BAModel (single-track BAModel.lean equations with fitted rates/weights)

Benchmark 2 — Campbell et al. (2025, n=266, 2-3 hours ahead, full BA qualities):
  Task 2A: Open-loop next-check-in Mood (SWB) & Stress forecasting
  Task 2B: Activity-conditioned Mood (SWB) & Stress forecasting (given enjoy, meaning, mastery, effort)
"""

import csv
import os
import random
from collections import defaultdict
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent
OLD_DIR = Path(os.environ.get("BA_COHORT_DATA_DIR", str(HERE / "data")))


def parse_float(v):
    if v in (None, "", "NA", "NaN"):
        return None
    try:
        return float(v)
    except ValueError:
        return None


def boot_mean_ci(vals, n_boot=3000, seed=42):
    rng = random.Random(seed)
    n = len(vals)
    draws = [mean(vals[rng.randrange(n)] for _ in range(n)) for _ in range(n_boot)]
    draws.sort()
    return mean(vals), draws[int(0.025 * n_boot)], draws[int(0.975 * n_boot)]


def ridge_fit(X_rows, y, lam=1.0):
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


# =============================================================================
# BENCHMARK 1: KUCZYNSKI (Direct Head-to-Head vs. Previous Project)
# =============================================================================

def rollout_bamodel_kuc(a0, v0, an0, a_ref, v_ref, an_ref, params, max_h):
    """Single-track BAModel.lean rollout on Kuczynski's 3 measured channels."""
    alpha_a, alpha_v, alpha_an, v_def, stress_hi, an_def, v_to_a, an_to_a, band, avoid_drag = params
    a, v, an, habit = a0, v0, an0, 0.0
    out = []
    denom_ref = 1.0 + max(0.0, an_ref)
    for _ in range(max_h):
        pb = max(0.0, a_ref - a)
        unit_q = denom_ref / (1.0 + max(0.0, an))
        reinf = a * unit_q
        r_def = max(0.0, a_ref - reinf)
        hi_ex = max(0.0, a - (a_ref + band))
        v_gap = max(0.0, v_ref - v)
        an_ex = max(0.0, an - an_ref)

        t_a = a_ref - v_to_a * v_gap - an_to_a * an_ex - avoid_drag * habit
        t_v = v_ref - v_def * r_def - stress_hi * hi_ex
        t_an = an_ref + an_def * r_def

        a = max(0.0, min(10.0, a + alpha_a * (t_a - a)))
        v = max(0.0, min(10.0, v + alpha_v * (t_v - v)))
        an = max(0.0, min(10.0, an + alpha_an * (t_an - an)))
        habit = max(0.0, habit / 2.0 + 0.25 * pb)
        out.append((a, 10.0 - v, an))
    return out


def run_kuczynski_benchmark():
    print("=" * 74)
    print("BENCHMARK 1: KUCZYNSKI (n=426, 1-8 weeks) — vs. Previous Project")
    print("=" * 74)

    weeks_by_p = defaultdict(dict)
    with (OLD_DIR / "kuczynski-results/weekly.csv").open(newline="") as f:
        for r in csv.DictReader(f):
            weeks_by_p[r["person"]][int(r["week"])] = {
                "lowMood": float(r["lowMood"]),
                "anhedonia": float(r["anhedonia"]),
                "socialActivity": float(r["socialActivity"]),
            }

    old_preds = defaultdict(dict)
    with (OLD_DIR / "kuczynski-results/forecasts.csv").open(newline="") as f:
        for r in csv.DictReader(f):
            if r["mode"] != "joint":
                continue
            key = (r["person"], int(r["origin"]), int(r["target"]), int(r["horizon"]))
            old_preds[key][r["outcome"]] = {
                "actual": float(r["actual"]),
                "old_lean": float(r["lean"]),
                "persistence": float(r["persistence"]),
                "recent_mean": float(r["recent_mean"]),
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

        X_var, y_a, y_m, y_an = [], [], [], []
        train_origins = []
        for p in train_people:
            ws = weeks_by_p[p]
            for w in sorted(ws):
                if w + 1 not in ws:
                    continue
                vis = [ws[k] for k in ws if k <= w]
                if len(vis) < 2:
                    continue
                ref_a = mean(x["socialActivity"] for x in vis)
                ref_m = mean(x["lowMood"] for x in vis)
                ref_an = mean(x["anhedonia"] for x in vis)
                cur, nxt = ws[w], ws[w + 1]
                X_var.append([cur["socialActivity"] - ref_a, cur["lowMood"] - ref_m, cur["anhedonia"] - ref_an])
                y_a.append(nxt["socialActivity"] - ref_a)
                y_m.append(nxt["lowMood"] - ref_m)
                y_an.append(nxt["anhedonia"] - ref_an)
            for o, targets in origins_by_p[p].items():
                vis = [ws[k] for k in ws if k <= o]
                ref_a = mean(x["socialActivity"] for x in vis)
                ref_m = mean(x["lowMood"] for x in vis)
                ref_an = mean(x["anhedonia"] for x in vis)
                cur = ws[o]
                train_origins.append((cur["socialActivity"], 10.0 - cur["lowMood"], cur["anhedonia"],
                                      ref_a, 10.0 - ref_m, ref_an, targets, ws))

        w_a = ridge_fit(X_var, y_a, lam=20.0)
        w_m = ridge_fit(X_var, y_m, lam=20.0)
        w_an = ridge_fit(X_var, y_an, lam=20.0)

        opt_origins = train_origins[::max(1, len(train_origins) // 350)]

        def ba_train_loss(params):
            tot, cnt = 0.0, 0
            for a0, v0, an0, ar, vr, anr, targets, ws in opt_origins:
                max_h = max(h for h, _ in targets)
                traj = rollout_bamodel_kuc(a0, v0, an0, ar, vr, anr, params, max_h)
                for h, t in targets:
                    pa, pm, pan = traj[h - 1]
                    act = ws[t]
                    tot += abs(pa - act["socialActivity"]) + abs(pm - act["lowMood"]) + abs(pan - act["anhedonia"])
                    cnt += 3
            return tot / cnt

        init_p = [0.5, 0.5, 0.5, 0.05, 0.05, 0.05, 0.05, 0.05, 1.0, 0.05]
        bounds = [(0.05, 1.0), (0.05, 1.0), (0.05, 1.0), (0.0, 0.5), (0.0, 0.5),
                  (0.0, 0.5), (0.0, 0.5), (0.0, 0.5), (0.0, 3.0), (0.0, 0.5)]
        steps = [0.2, 0.2, 0.2, 0.08, 0.08, 0.08, 0.08, 0.08, 0.5, 0.08]
        best_ba_params, _ = coordinate_search(ba_train_loss, init_p, bounds, steps, rounds=3)

        for p in test_people:
            ws = weeks_by_p[p]
            for o, targets in origins_by_p[p].items():
                vis = [ws[k] for k in ws if k <= o]
                ref_a = mean(x["socialActivity"] for x in vis)
                ref_m = mean(x["lowMood"] for x in vis)
                ref_an = mean(x["anhedonia"] for x in vis)
                cur = ws[o]
                max_h = max(h for h, _ in targets)

                da, dm, dan = cur["socialActivity"] - ref_a, cur["lowMood"] - ref_m, cur["anhedonia"] - ref_an
                var_traj = []
                for _ in range(max_h):
                    nda = w_a[0] + w_a[1] * da + w_a[2] * dm + w_a[3] * dan
                    ndm = w_m[0] + w_m[1] * da + w_m[2] * dm + w_m[3] * dan
                    ndan = w_an[0] + w_an[1] * da + w_an[2] * dm + w_an[3] * dan
                    da, dm, dan = nda, ndm, ndan
                    var_traj.append({
                        "socialActivity": min(10.0, max(0.0, ref_a + da)),
                        "lowMood": min(10.0, max(0.0, ref_m + dm)),
                        "anhedonia": min(10.0, max(0.0, ref_an + dan)),
                    })

                ba_traj = rollout_bamodel_kuc(
                    cur["socialActivity"], 10.0 - cur["lowMood"], cur["anhedonia"],
                    ref_a, 10.0 - ref_m, ref_an, best_ba_params, max_h
                )

                for h, t in targets:
                    key = (p, o, t, h)
                    pa, pm, pan = ba_traj[h - 1]
                    ba_dict = {"socialActivity": pa, "lowMood": pm, "anhedonia": pan}
                    past_dict = {"socialActivity": ref_a, "lowMood": ref_m, "anhedonia": ref_an}
                    for outcome in ("lowMood", "anhedonia", "socialActivity"):
                        rec = old_preds[key][outcome]
                        actual = rec["actual"]
                        preds = {
                            "old_lean": rec["old_lean"],
                            "persistence": rec["persistence"],
                            "recent_mean": rec["recent_mean"],
                            "past_mean": past_dict[outcome],
                            "var1": var_traj[h - 1][outcome],
                            "ba_fitted": ba_dict[outcome],
                        }
                        for mname, pred in preds.items():
                            per_person_err[outcome][h][mname][p].append(abs(pred - actual))
                            per_person_err[outcome]["all"][mname][p].append(abs(pred - actual))

    models = ("old_lean", "persistence", "recent_mean", "past_mean", "var1", "ba_fitted")
    labels = {
        "old_lean": "Old Lean", "persistence": "Repeat", "recent_mean": "Recent3",
        "past_mean": "PastAvg", "var1": "VAR(1)", "ba_fitted": "New BA",
    }

    for outcome in ("lowMood", "anhedonia", "socialActivity"):
        print(f"\n--- Outcome: {outcome} (0-10 scale, participant-weighted MAE; lower is better) ---")
        header = f"  {'Horizon':>8s} | " + " | ".join(f"{labels[m]:>8s}" for m in models)
        print(header)
        print("  " + "-" * (len(header) - 2))
        for h in (1, 2, 4, 8, "all"):
            row_vals = {m: mean(mean(errs) for errs in per_person_err[outcome][h][m].values()) for m in models}
            h_lbl = "All 1-8" if h == "all" else f"Week {h}"
            print(f"  {h_lbl:>8s} | " + " | ".join(f"{row_vals[m]:8.3f}" for m in models))

        for comp in ("old_lean", "recent_mean", "var1"):
            ps = sorted(per_person_err[outcome]["all"]["ba_fitted"])
            gains = [
                mean(per_person_err[outcome]["all"][comp][p]) - mean(per_person_err[outcome]["all"]["ba_fitted"][p])
                for p in ps
            ]
            g, lo, hi = boot_mean_ci(gains)
            print(f"  All 1-8 gain (New BA over {labels[comp]:8s}): {g:+.4f} (95% CI {lo:+.4f} to {hi:+.4f})")


# =============================================================================
# BENCHMARK 2: CAMPBELL ET AL. (2025, n=266, 2-3 Hours Ahead + Activity-Conditioned)
# =============================================================================

def run_campbell_benchmark():
    print("\n" + "=" * 74)
    print("BENCHMARK 2: CAMPBELL ET AL. (2025, n=266, 2-3 Hours Ahead, Full BA)")
    print("=" * 74)

    by_person = defaultdict(list)
    with (HERE / "data" / "campbell_study4.csv").open(newline="", encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            pid = row["Participant_ID"]
            order = parse_float(row["SurveyOrder"])
            rec = {
                "order": order,
                "day": row["Record_Date"],
                "enjoy": parse_float(row["HappyFull"]),
                "meaning": parse_float(row["MeaningFull"]),
                "mastery": parse_float(row["CompetentFull"]),
                "effort": parse_float(row["EffortFull"]),
                "swb": parse_float(row["SWB"]),
                "stress": parse_float(row["WarnD_stress"]),
            }
            if order is not None and all(rec[k] is not None for k in ("enjoy", "meaning", "mastery", "effort", "swb", "stress")):
                by_person[pid].append(rec)

    valid_people = {}
    for pid, rows in by_person.items():
        rows.sort(key=lambda r: r["order"])
        if len(rows) >= 8:
            valid_people[pid] = rows

    pids = sorted(valid_people)
    rng = random.Random(99)
    shuffled = list(pids)
    rng.shuffle(shuffled)
    folds = [set(shuffled[i::5]) for i in range(5)]

    def build_pairs(person_set):
        pairs = []
        for pid in person_set:
            rows = valid_people[pid]
            for i in range(3, len(rows) - 1):
                a, b = rows[i], rows[i + 1]
                if a["day"] != b["day"] or b["order"] - a["order"] != 1:
                    continue
                past = rows[: i + 1]
                recent3 = rows[max(0, i - 2) : i + 1]
                pairs.append({
                    "pid": pid,
                    "a": a, "b": b,
                    "ref_swb": mean(r["swb"] for r in past),
                    "ref_str": mean(r["stress"] for r in past),
                    "ref_en": mean(r["enjoy"] for r in past),
                    "ref_me": mean(r["meaning"] for r in past),
                    "ref_ma": mean(r["mastery"] for r in past),
                    "ref_ef": mean(r["effort"] for r in past),
                    "rec3_swb": mean(r["swb"] for r in recent3),
                    "rec3_str": mean(r["stress"] for r in recent3),
                })
        return pairs

    err_2a = defaultdict(lambda: defaultdict(lambda: defaultdict(list)))
    err_2b = defaultdict(lambda: defaultdict(lambda: defaultdict(list)))

    for test_set in folds:
        train_set = [p for p in pids if p not in test_set]
        tr = build_pairs(train_set)
        te = build_pairs(test_set)

        for target, ref_k, rec_k in (("swb", "ref_swb", "rec3_swb"), ("stress", "ref_str", "rec3_str")):
            # Task 2A: Open-loop next-check-in
            X_tr = [
                [
                    d["a"]["swb"] - d["ref_swb"], d["a"]["stress"] - d["ref_str"],
                    d["a"]["enjoy"] - d["ref_en"], d["a"]["meaning"] - d["ref_me"],
                    d["a"]["mastery"] - d["ref_ma"], d["a"]["effort"] - d["ref_ef"],
                ]
                for d in tr
            ]
            y_tr = [d["b"][target] - d[ref_k] for d in tr]
            w_lin = ridge_fit(X_tr, y_tr, lam=50.0)
            w_ar = ridge_fit([[x[0], x[1]] for x in X_tr], y_tr, lam=50.0)

            for d in te:
                actual = d["b"][target]
                x = [
                    d["a"]["swb"] - d["ref_swb"], d["a"]["stress"] - d["ref_str"],
                    d["a"]["enjoy"] - d["ref_en"], d["a"]["meaning"] - d["ref_me"],
                    d["a"]["mastery"] - d["ref_ma"], d["a"]["effort"] - d["ref_ef"],
                ]
                p_ar = d[ref_k] + w_ar[0] + w_ar[1] * x[0] + w_ar[2] * x[1]
                p_ba_ol = d[ref_k] + w_lin[0] + sum(w_lin[j + 1] * x[j] for j in range(6))
                for mname, pred in (
                    ("repeat", d["a"][target]),
                    ("recent3", d[rec_k]),
                    ("past_avg", d[ref_k]),
                    ("var1", p_ar),
                    ("ba_openloop", p_ba_ol),
                ):
                    err_2a[target][mname][d["pid"]].append(abs(pred - actual))

            # Task 2B: Activity-conditioned (given b's enjoy, meaning, mastery, effort)
            X_tr_cond = [
                [
                    d["a"][target] - d[ref_k],
                    d["b"]["enjoy"] - d["ref_en"],
                    d["b"]["meaning"] - d["ref_me"],
                    d["b"]["mastery"] - d["ref_ma"],
                    d["b"]["effort"] - d["ref_ef"],
                ]
                for d in tr
            ]
            w_cond_lin = ridge_fit(X_tr_cond, y_tr, lam=20.0)
            sign = 1.0 if target == "swb" else -1.0

            def pred_ba_cond(d, params):
                alpha, w_en, w_me, w_ma, w_ef, asym_def, band = params
                q_curr = (
                    w_en * (d["b"]["enjoy"] - d["ref_en"])
                    + w_me * (d["b"]["meaning"] - d["ref_me"])
                    + w_ma * (d["b"]["mastery"] - d["ref_ma"])
                )
                reinf_eff = q_curr * (1.0 + asym_def) if q_curr < 0 else q_curr
                ef_excess = max(0.0, (d["b"]["effort"] - d["ref_ef"]) - band)
                ef_relief = max(0.0, d["ref_ef"] - d["b"]["effort"])
                target_val = d[ref_k] + sign * (reinf_eff - w_ef * ef_excess + 0.5 * w_ef * ef_relief)
                return d["a"][target] + alpha * (target_val - d["a"][target])

            opt_tr = tr[::max(1, len(tr) // 600)]
            init_c = [0.7, 0.25, 0.02, 0.08, 0.05, 0.2, 0.5]
            bnds_c = [(0.1, 1.0), (0.0, 0.8), (-0.2, 0.4), (0.0, 0.5), (0.0, 0.5), (-0.5, 1.5), (0.0, 3.0)]
            stps_c = [0.15, 0.1, 0.05, 0.05, 0.05, 0.25, 0.5]
            best_c, _ = coordinate_search(
                lambda params: mean(abs(pred_ba_cond(d, params) - d["b"][target]) for d in opt_tr),
                init_c, bnds_c, stps_c, rounds=3,
            )

            for d in te:
                actual = d["b"][target]
                x = [
                    d["a"][target] - d[ref_k],
                    d["b"]["enjoy"] - d["ref_en"],
                    d["b"]["meaning"] - d["ref_me"],
                    d["b"]["mastery"] - d["ref_ma"],
                    d["b"]["effort"] - d["ref_ef"],
                ]
                p_lin = d[ref_k] + w_cond_lin[0] + sum(w_cond_lin[j + 1] * x[j] for j in range(5))
                p_ba = pred_ba_cond(d, best_c)
                for mname, pred in (
                    ("repeat", d["a"][target]),
                    ("recent3", d[rec_k]),
                    ("past_avg", d[ref_k]),
                    ("linear_act", p_lin),
                    ("ba_nonlinear", p_ba),
                ):
                    err_2b[target][mname][d["pid"]].append(abs(pred - actual))

    print("\n--- Task 2A: Open-Loop Next-Check-In Forecast (2-3 hrs ahead, knowing only up to t) ---")
    for target in ("swb", "stress"):
        ms = ("repeat", "recent3", "past_avg", "var1", "ba_openloop")
        vals = {m: mean(mean(es) for es in err_2a[target][m].values()) for m in ms}
        print(f"  {target.upper():6s} MAE (n={len(err_2a[target]['var1'])} people): "
              + " | ".join(f"{m}={vals[m]:.3f}" for m in ms))

    print("\n--- Task 2B: Activity-Conditioned Forecast (given activity's enjoy, meaning, mastery, effort) ---")
    for target in ("swb", "stress"):
        ms = ("repeat", "recent3", "past_avg", "linear_act", "ba_nonlinear")
        vals = {m: mean(mean(es) for es in err_2b[target][m].values()) for m in ms}
        print(f"  {target.upper():6s} MAE (n={len(err_2b[target]['linear_act'])} people): "
              + " | ".join(f"{m}={vals[m]:.3f}" for m in ms))
        ps = sorted(err_2b[target]["ba_nonlinear"])
        for comp in ("past_avg", "linear_act"):
            gains = [mean(err_2b[target][comp][p]) - mean(err_2b[target]["ba_nonlinear"][p]) for p in ps]
            g, lo, hi = boot_mean_ci(gains)
            print(f"    BA Nonlinear gain over {comp:10s}: {g:+.4f} (95% CI {lo:+.4f} to {hi:+.4f})")


if __name__ == "__main__":
    run_kuczynski_benchmark()
    run_campbell_benchmark()
