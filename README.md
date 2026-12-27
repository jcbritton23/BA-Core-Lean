# Behavioral activation, rest and avoidance

Taking a break can help someone recover. Pulling back can also become a pattern of avoidance. How would we tell the difference?

I used behavioral activation, a therapy approach that looks at how daily activities and mood affect each other, to spell out when my model predicts each pattern. I chose the clinical questions and the cases where the distinction gets tricky. With AI assistance, I translated those ideas into [Lean](https://lean-lang.org/), which checks whether the conclusions follow from the rules.

I then used five public datasets to check for those patterns and compared the model’s forecasts with simpler predictions, like assuming someone will feel the same as they did at the last check-in.

The proofs tell us what follows from the assumptions. Whether those assumptions fit people’s lives is a separate question. This is a research model.

![How the behavioral activation model works](post-figures/ba-model-overview.png)

---

## Why Formalize a Therapy Model in Lean 4?

Most computational models in clinical psychology are written as simulations in R or Python: you plug in specific numbers for a hypothetical person and inspect the resulting curve. **Lean 4** lets you ask a different question: *under these exact behavioral rules, does a theoretical claim hold universally across every valid person and state, or is there a hidden edge case or contradiction?*

Working inside Lean's exact-rational kernel (`Rat`, zero `Float`s, zero `Mathlib` dependency) surfaced real modeling flaws early on (such as artificial `[0, 10]` mood caps, sustained overwork never building chronic fatigue, a hard zero-pleasure cliff under anhedonia, and unbounded avoidance demands) and turned them into explicit, machine-checked properties.

## Quickstart (Verify All Proofs Locally)

Requires Lean 4 (`leanprover/lean4:v4.36.0`, managed via [`elan`](https://github.com/leanprover/elan)). Because the project uses only Lean's standard core library, building and verifying every theorem takes a few seconds:

```sh
lake build
lake env lean BABurnoutTest.lean
lake env lean BAGrayZoneTest.lean
```

No `sorry`, zero warnings, zero floating-point approximations.

---

## Where to Start Reading

- **New to Lean?** Read [PLAIN_ENGLISH_GUIDE.md](PLAIN_ENGLISH_GUIDE.md) for a plain-language walkthrough of every state variable, every theorem, and all empirical findings.
- **Want the main formalization?** Start in [BAModel.lean](BAModel.lean) — one unified 9-variable `State`, one continuous `step` function, and **14 universally proved theorems**:
  1. Clinical safety invariants preserved across every step (`step_preserves_valid_state`)
  2. Personal homeostasis — any valid baseline stays fixed forever, including a quiet or grumpy baseline (`baseline_stays_fixed`)
  3. Smooth anhedonia blunting so pleasant events always help (`pure_pleasantness_always_helps`)
  4. Anhedonia blunts pleasantness, not valued or mastery reinforcement (`anhedonia_blunts_pleasure_not_values_or_mastery`)
  5. Valued/mastery overwork buffers mood and energy longer than draining overwork (`valued_mastery_overwork_holds_out_longer`)
  6. Continuous negative reinforcement when pulling back and extinction when re-engaging (`continuous_negative_reinforcement_and_extinction`)
  7. Pulling back functions as restorative **rest** when depleted and brief (`continuous_pullback_functions_as_rest`)
  8. Pulling back functions as **avoidance** under unresolved demand and drives next-step activity down (`continuous_pullback_functions_as_avoidance`)
  9. Routine practice lowers starting effort and directly lifts activity inside the loop (`routine_lifts_activity_in_spiral`)
  10. Established routines decay more slowly after a missed step (`established_routine_decays_slower`)
  11. Chronic entrenched avoidance eventually triggers real-life demand (`chronic_avoidance_triggers_disruption`)
  12. Demand past personal `demandTolerance` spills into `strain` and crashes energy (`demand_overload_triggers_strain_crash`)
  13. Global boundedness — even with no arbitrary cap on external demand shocks, autonomous dynamics never explode to infinity (`unbounded_demand_never_explodes`)
  14. Classic BA positive mood carryover into the immediate later activity's mood state (`mood_carryover_lifts_later_activity_mood`)

### Repository Map

| File | Role |
| --- | --- |
| [BAModel.lean](BAModel.lean) | **Main unified single-track BA model** (9 state variables, 14 verified theorems) |
| [PLAIN_ENGLISH_GUIDE.md](PLAIN_ENGLISH_GUIDE.md) | Plain-English explanation of the model, proofs, and all empirical tests |
| [BACore.lean](BACore.lean), [BAFunction.lean](BAFunction.lean), [BARoutine.lean](BARoutine.lean) | Earlier standalone development layers (22 theorems total), kept for learning/reference |
| [BABurnoutTest.lean](BABurnoutTest.lean) & [BAGrayZoneTest.lean](BAGrayZoneTest.lean) | Exact-rational stress tests proving the zero-activity depressive trap and interior gray-zone equilibria |
| `validate_*.py` | Observational pattern checks (within-person regressions & bootstrap 95% CIs; pure Python stdlib) |
| `benchmark_*.py` | Strict 5-fold participant-grouped CV forecasting benchmarks against linear `VAR(1)` and simple baselines |
| `post-figures/` | Publication figures generated from the Lean model and benchmark outputs |

---

## Empirical Validation Summary

We tested the model two ways across five open longitudinal datasets:
1. **Qualitative pattern checks (`validate_*.py`):** checking whether the directional dynamics described by the Lean theorems actually show up in real observational data (e.g., gray-zone stability in Kuczynski & Van Roekel, pleasantness vs. raw activity in Kossakowski & Campbell, mood spillover across different activities in Campbell, and the full bidirectional 4-hour and next-day clinical avoidance spiral in Fisher).
2. **Individual-level forecasting (`benchmark_*.py`):** translating the unified `BAModel.lean` step equations into Python and running strict 5-fold participant-grouped cross-validation (unseen participants held out, causal past averages only) against `Repeat Latest`, `Past Average`, `Recent Average`, and an out-of-sample within-person linear `VAR(1)` model.

![Forecast error across four studies](post-figures/ba-forecast-error-across-studies.png)

### Open Datasets Referenced (Not Redistributed)

Third-party research datasets are excluded from this repository via `.gitignore`. To reproduce the Python scripts locally, download the original open datasets into `data/` (or point `BA_COHORT_DATA_DIR` at processed weekly CSVs):

| Dataset | Sample & Timescale | Used For | Source |
| --- | --- | --- | --- |
| **Fisher et al. (2017)** | 40 MDD/GAD patients, ~4 hrs & daily | Clinical avoidance spiral + 4-hr & next-day forecasting | [openESM 0033](https://openesmdata.org/datasets/0033_fisher/) |
| **Campbell et al. (2025)** | 266 adults (254 in CV), ~2–3 hrs | Activity qualities (enjoy/meaning/mastery/effort), spillover + forecasting | [Nature Communications Psychology](https://www.nature.com/articles/s44271-025-00292-9) |
| **Kossakowski et al. (2017)** | $n = 1$ (1,471 prompts), ~2 hrs | Raw activity vs. enjoyment/mastery & rest energy recovery | [Journal of Open Psychology Data](https://reference-global.com/article/10.5334/jopd.29) |
| **Kuczynski et al. (2022)** | 426 community adults, 1–8 weeks | Gray-zone prevalence + weekly forecasting | [Journal of Social and Personal Relationships](https://journals.sagepub.com/doi/10.1177/02654075211045717) |
| **Van Roekel et al. (2023)** | 68 young adults with persistent anhedonia, 1–8 blocks | Gray-zone prevalence + multi-week forecasting | [University of Groningen / OSF](https://pure.rug.nl/ws/portalfiles/portal/925123822/56-Manuscript-800-1-10-20231231.pdf) |

---

## Process Note & License

This project was developed by John Britton in collaboration with AI assistants (Google Gemini's Neon and Codex). Clinical conceptualization, behavioral scope, edge-case design decisions, and empirical validation questions were human-directed; Lean 4 proof syntax, Python validation/benchmark scripts, and figures were primarily AI-implemented and verified against the Lean 4 compiler and public datasets.

Released under the [MIT License](LICENSE). Feel free to fork, critique, prove stronger theorems, or try formalizing another clinical model.
