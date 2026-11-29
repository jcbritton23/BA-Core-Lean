"""Option B (Clinical Forecasting): Fisher et al. (2017, openESM 0033, n=40 MDD/GAD).

Strict 5-fold cross-validation grouped by participant (8 unseen patients held out per fold;
zero leakage from test patients; every model uses ONLY each test patient's expanding past
average up through cutoff `t` — never future means!).

Outcomes (all on 0-10 scale; raw Fisher 0-100 divided by 10):
  • valence       = 10 - down  (higher = better mood)
  • energy        = energetic
  • anhedonia     = anhedonia
  • avoid_activity = avoid_activity  (mapped to BAModel `activity = 10 - avoid_activity`)

Timescales benchmarked:
  1. Same-day next prompt (~4 hours ahead), after >= 4 prior prompts warmup
  2. Next-day daily average (day -> day+1), after >= 3 prior days warmup

Models compared:
  • Repeat Latest
  • Past Avg (expanding past mean through t)
  • Recent 3 Avg (mean of last up-to-3 observations through t)
  • Fair Within-Person VAR(1) (4-channel Ridge VAR around expanding past mean, fit on train folds)
  • Fitted Unified BAModel (BAModel.lean single-track equations including habituating pullback
    relief, rest energy recovery, avoidance habit drag, and positive mood carryover; fit on train folds)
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


def step_bamodel_fisher(cur, ref, habit, params):
    """Exact single-track BAModel.lean step on Fisher's 4 measured channels.
    cur/ref are tuples: (valence, energy, anhedonia, avoid_act) on 0-10 scale.
    BAModel `activity` = 10 - avoid_act.
    """
    (alpha_v, alpha_e, alpha_an, alpha_a,
     v_def, e_def, an_def,
     v_to_a, e_to_a, an_to_a, avoid_drag,
     rest_rec, pb_comfort, mood_carry) = params

    v, e, an, av = cur
    v_ref, e_ref, an_ref, av_ref = ref
    a = 10.0 - av
    a_ref = 10.0 - av_ref

    denom_ref = 1.0 + max(0.0, an_ref)
    unit_q = denom_ref / (1.0 + max(0.0, an))
    reinf = a * unit_q
    r_def = max(0.0, a_ref - reinf)

    pb = max(0.0, a_ref - a)
    eff_rel = (pb_comfort * pb) / (1.0 + max(0.0, habit))
    v_gap = max(0.0, v_ref - v)
    e_gap = max(0.0, e_ref - e)
    an_ex = max(0.0, an - an_ref)
    rest_bonus = rest_rec * min(pb, e_gap)
    carry_bonus = mood_carry * max(0.0, v - v_ref) if a > 0.0 else 0.0

    t_v = v_ref + eff_rel + carry_bonus - v_def * r_def
    t_e = e_ref - e_def * r_def + rest_bonus
    t_an = an_ref + an_def * r_def
    t_a = a_ref - v_to_a * v_gap - e_to_a * e_gap - an_to_a * an_ex - avoid_drag * habit

    nv = max(0.0, min(10.0, v + alpha_v * (t_v - v)))
    ne = max(0.0, min(10.0, e + alpha_e * (t_e - e)))
    nan = max(0.0, min(10.0, an + alpha_an * (t_an - an)))
    na = max(0.0, min(10.0, a + alpha_a * (t_a - a)))
    return (nv, ne, nan, 10.0 - na)


def load_fisher():
    by_person = defaultdict(list)
    with (HERE / "data" / "fisher_ts.tsv").open(newline="", encoding="utf-8-sig") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            pid = row["id"]
            day = int(row["day"])
            vals = {k: parse_float(row[k]) for k in ("down", "energetic", "anhedonia", "avoid_activity")}
            if all(v is not None for v in vals.values()):
                by_person[pid].append({
                    "day": day,
                    "start": row["start"],
                    "vec": (
                        10.0 - vals["down"] / 10.0,
                        vals["energetic"] / 10.0,
                        vals["anhedonia"] / 10.0,
                        vals["avoid_activity"] / 10.0,
                    ),
                })
    for pid in by_person:
        by_person[pid].sort(key=lambda r: (r["day"], r["start"]))
    return by_person


def build_prompt_samples(by_person, warmup=4):
    """Build causal expanding-window same-day prompt pairs (t -> t+1, ~4 hrs apart)."""
    by_pid = {}
    for pid, rows in by_person.items():
        if len(rows) < warmup + 5:
            continue
        samples = []
        hist = []
        habit = 0.0
        for i in range(len(rows) - 1):
            cur = rows[i]
            nxt = rows[i + 1]
            hist.append(cur["vec"])
            ref = tuple(mean(h[c] for h in hist) for c in range(4))
            rec3 = tuple(mean(h[c] for h in hist[-3:]) for c in range(4))
            # Update causal avoidance habit (pullback = max(0, av - av_ref))
            pb = max(0.0, cur["vec"][3] - ref[3])
            habit = max(0.0, habit / 2.0 + 0.25 * pb)
            if len(hist) >= warmup and cur["day"] == nxt["day"]:
                samples.append((cur["vec"], ref, rec3, habit, nxt["vec"]))
        if samples:
            by_pid[pid] = samples
    return by_pid


def build_daily_samples(by_person, warmup=3):
    """Build causal expanding-window consecutive daily pairs (day -> day+1)."""
    by_pid = {}
    for pid, rows in by_person.items():
        by_day = defaultdict(list)
        for r in rows:
            by_day[r["day"]].append(r["vec"])
        days = sorted(
            (d, tuple(mean(v[c] for v in vs) for c in range(4)))
            for d, vs in by_day.items()
            if len(vs) >= 2
        )
        if len(days) < warmup + 3:
            continue
        samples = []
        hist = []
        habit = 0.0
        for i in range(len(days) - 1):
            d_cur, v_cur = days[i]
            d_nxt, v_nxt = days[i + 1]
            hist.append(v_cur)
            ref = tuple(mean(h[c] for h in hist) for c in range(4))
            rec3 = tuple(mean(h[c] for h in hist[-3:]) for c in range(4))
            pb = max(0.0, v_cur[3] - ref[3])
            habit = max(0.0, habit / 2.0 + 0.25 * pb)
            if len(hist) >= warmup and d_nxt == d_cur + 1:
                samples.append((v_cur, ref, rec3, habit, v_nxt))
        if samples:
            by_pid[pid] = samples
    return by_pid


def run_cv_benchmark(title, samples_by_pid):
    pids = sorted(samples_by_pid)
    rng = random.Random(42)
    shuffled = list(pids)
    rng.shuffle(shuffled)
    folds = [set(shuffled[i::5]) for i in range(5)]

    names = ("Valence (10-down)", "Energy", "Anhedonia", "Avoid Activity")
    models = ("Repeat", "Recent3", "PastAvg", "VAR1", "NewBA")
    per_person_err = {m: {c: {} for c in range(4)} for m in models}

    # Initial & bounds for BAModel params
    init_p = [0.55, 0.55, 0.55, 0.55, 0.15, 0.15, 0.15, 0.15, 0.15, 0.15, 0.15, 0.15, 0.05, 0.15]
    bounds = [
        (0.15, 0.95), (0.15, 0.95), (0.15, 0.95), (0.15, 0.95),
        (0.0, 0.8), (0.0, 0.8), (0.0, 0.8),
        (0.0, 0.8), (0.0, 0.8), (0.0, 0.8), (0.0, 0.8),
        (0.0, 0.8), (0.0, 0.4), (0.0, 0.8),
    ]
    steps = [0.15, 0.15, 0.15, 0.15, 0.15, 0.15, 0.15, 0.15, 0.15, 0.15, 0.15, 0.15, 0.08, 0.15]

    for fold_idx, test_pids in enumerate(folds):
        train_pids = [p for p in pids if p not in test_pids]
        train_samples = [s for p in train_pids for s in samples_by_pid[p]]

        # Fit Fair Within-Person Ridge VAR(1) on train folds
        X_tr = [[cur[c] - ref[c] for c in range(4)] for cur, ref, _, _, _ in train_samples]
        var_coefs = []
        for c in range(4):
            y_tr = [nxt[c] - ref[c] for _, ref, _, _, nxt in train_samples]
            var_coefs.append(ridge_fit(X_tr, y_tr, lam=10.0))

        # Fit BAModel on train folds (mean absolute error across all 4 channels)
        def ba_loss(params):
            tot = 0.0
            for cur, ref, _, habit, nxt in train_samples:
                pred = step_bamodel_fisher(cur, ref, habit, params)
                tot += (abs(pred[0] - nxt[0]) + abs(pred[1] - nxt[1])
                        + abs(pred[2] - nxt[2]) + abs(pred[3] - nxt[3]))
            return tot / (4.0 * len(train_samples))

        ba_params, _ = coordinate_search(ba_loss, init_p, bounds, steps, rounds=3)

        # Evaluate strictly out-of-sample on held-out patients
        for pid in test_pids:
            errs = {m: [[] for _ in range(4)] for m in models}
            for cur, ref, rec3, habit, nxt in samples_by_pid[pid]:
                dx = [cur[c] - ref[c] for c in range(4)]
                v_pred = [
                    max(0.0, min(10.0, ref[c] + var_coefs[c][0] + sum(var_coefs[c][j + 1] * dx[j] for j in range(4))))
                    for c in range(4)
                ]
                ba_pred = step_bamodel_fisher(cur, ref, habit, ba_params)
                for c in range(4):
                    errs["Repeat"][c].append(abs(cur[c] - nxt[c]))
                    errs["Recent3"][c].append(abs(rec3[c] - nxt[c]))
                    errs["PastAvg"][c].append(abs(ref[c] - nxt[c]))
                    errs["VAR1"][c].append(abs(v_pred[c] - nxt[c]))
                    errs["NewBA"][c].append(abs(ba_pred[c] - nxt[c]))
            for m in models:
                for c in range(4):
                    per_person_err[m][c][pid] = mean(errs[m][c])

    n_pairs = sum(len(v) for v in samples_by_pid.values())
    print("\n" + "=" * 82)
    print(f"{title}  [n={len(pids)} unseen MDD/GAD patients, {n_pairs} pairs, 5-fold CV]")
    print("=" * 82)
    print(f"{'Outcome (0-10 scale)':20s} | {'Repeat':>7s} | {'Recent3':>7s} | {'PastAvg':>7s} | {'VAR(1)':>7s} | {'New BA':>7s}")
    print("-" * 82)
    for c, name in enumerate(names):
        vals = [mean(per_person_err[m][c][p] for p in pids) for m in models]
        print(f"{name:20s} | {vals[0]:7.3f} | {vals[1]:7.3f} | {vals[2]:7.3f} | {vals[3]:7.3f} | {vals[4]:7.3f}")

    print("\nPaired participant-level 95% CIs (positive = New BA has LOWER error / wins):")
    for c, name in enumerate(names):
        for comp in ("Repeat", "Recent3", "PastAvg", "VAR1"):
            diffs = [per_person_err[comp][c][p] - per_person_err["NewBA"][c][p] for p in pids]
            m, lo, hi = boot_mean_ci(diffs)
            sig = " [BA WINS *]" if lo > 0 else (" [COMP WINS *]" if hi < 0 else " [tie]")
            print(f"  {name:16s} vs {comp:7s}: {m:+.4f} (95% CI {lo:+.4f} to {hi:+.4f}){sig}")


def main():
    by_person = load_fisher()
    prompt_samples = build_prompt_samples(by_person, warmup=4)
    daily_samples = build_daily_samples(by_person, warmup=3)
    run_cv_benchmark("FISHER OPTION B — SAME-DAY NEXT PROMPT (~4 hrs ahead)", prompt_samples)
    run_cv_benchmark("FISHER OPTION B — NEXT-DAY DAILY AVERAGE (day -> day+1)", daily_samples)


if __name__ == "__main__":
    main()
