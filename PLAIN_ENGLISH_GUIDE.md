# Behavioral Activation in Lean 4: Plain-English Guide to the Model, Theorems & Real-World Evidence

*A plain-language reading guide to [BA-Core-Lean](README.md), written so readers without a Lean background can follow every rule, every theorem, and every empirical test.*

---

## 1. What This Model Is (and Why It's Different From a Regular Simulator)

An earlier prototype of this project used floating-point numbers (`Float`) and `#guard` checks (essentially unit tests checking one hardcoded example person at a time).

In **[BAModel.lean](BAModel.lean)**, Behavioral Activation is rebuilt from the ground up as **true formal verification**:
- **Exact rational arithmetic (`Rat`)**, zero `Float`s.
- **Purely behavioral** — zero cognitive beliefs, automatic thoughts, or conscious prediction-error variables.
- **One single continuous `step` function** — no separate `.pause` vs. `.engage` track split, no forced jump to `activity = 0`, and timescale-agnostic (a "step" can be hours, days, or weeks).
- **Natural bounds only** — objective quantities (`activity`, `anhedonia`, `strain`, `demand`, `pullbackTendency`) cannot go below `0`, while subjective `valence` and `energy` have **no fake `[0, 10]` clamps**.
- **Universal theorems (`∀`)** — Lean 4's kernel mathematically checks that every theorem holds for *every possible valid person and state* (infinitely many cases), not just one sample trajectory.

---

## 2. How to Read the Core Code in [BAModel.lean](BAModel.lean)

### The 9 State Variables (`structure State`)
Every person at any moment is described by 9 numbers:

| Variable | Plain-English Meaning | Natural Bounds |
| --- | --- | --- |
| `activity` | How much objective behavioral engagement is happening | `≥ 0` |
| `valence` | Subjective feeling tone (higher = better, lower = distressed/depressed) | Unclamped |
| `energy` | Subjective activation/intensity (low = fatigued, high = energized or wired) | Unclamped |
| `anhedonia` | Smooth blunting of positive pleasantness (`1 / (1 + anhedonia)`) | `≥ 0` |
| `strain` | Cumulative energy debt from sustained activity past your recovery ceiling | `≥ 0` |
| `demand` | Unresolved external stressor/problem | `≥ 0` |
| `startingEffort` | How hard it is to initiate a comparable activity | `[minEffort, baselineEffort]` |
| `repetitions` | Count of prior practiced repetitions (slows effort decay on missed steps) | `0, 1, 2, ...` |
| `pullbackTendency` | Operant withdrawal habit, strengthened by immediate comfort of pulling back | `≥ 0` |

### The 3 Subjective Activity Qualities (`structure ActivityQuality`)
Every unit of activity carries three separate subjective appraisals (each can be positive, zero, or negative/aversive):
- **`pleasantness`** — immediate hedonic enjoyment (or unpleasantness if `< 0`)
- **`valued`** — alignment with personal values/meaning
- **`mastery`** — feeling capable/accomplished

### How One Time Step Works (`def step`)
Here are the five core equations in plain English:

1. **Pullback (No manual "pause" button!):**
   ```lean
   def pullback (p : Person) (activity : Rat) : Rat :=
     max 0 (p.usualActivity - activity)
   ```
   *Reads as:* If your activity is at or above your usual level, `pullback = 0`. If you dropped below your usual level (whether from `5 → 3` or `5 → 0`), `pullback` is how far you stepped back.

2. **Response-Contingent Reinforcement (Lewinsohn + Contextual BA):**
   ```lean
   def experiencedPleasure (anhedonia pleasantness : Rat) : Rat :=
     if 0 < pleasantness then pleasantness / (1 + max 0 anhedonia) else pleasantness

   def totalReinforcement (p : Person) (s : State) (q : ActivityQuality) : Rat :=
     s.activity * unitReinforcement p s.anhedonia q
   ```
   *Reads as:* Positive pleasantness is smoothly blunted by anhedonia (never erased to zero, and unpleasantness `< 0` is *not* erased). Total reinforcement is objective `activity` times the combined `(pleasantness, valued, mastery)` quality.

3. **Valence Target (`targetValence`):**
   Starts at `usualValence`, gets a **habituating** short-term comfort cushion from `pullback` (`pullbackRelief / (1 + pullbackTendency)`), gets a **positive mood carryover bonus** (`moodCarryover * max 0 (valence - usualValence)`, with `0 < moodCarryover < 1`) whenever prior mood is lifted and you engage in a subsequent activity (`0 < activity`), and is pulled **down** by: (a) lost reinforcement (`reinforcementDeficit`), (b) overactivity past your comfort band (`highExcess`), and (c) unresolved `demand`.

4. **Energy Target (`targetEnergy`):**
   Starts at `usualEnergy`, is pulled **down** by lost reinforcement and accumulated `strain`, pushed **up acutely** by overactivity (`highExcess` = wired/stressed), and **restored by rest** *only* when you are both pulled back (`pullback > 0`) AND genuinely depleted (`energy < usualEnergy`).

5. **Activity Target (`targetActivity` — where all 3 layers meet):**
   ```lean
   def targetActivity (p : Person) (s : State) : Rat :=
     p.usualActivity
       - p.valenceToActivity * valenceDeficit p s.valence
       - p.energyToActivity * energyDeficit p s.energy
       - p.anhedoniaToActivity * anhedoniaExcess p s.anhedonia
       - p.avoidanceDrag * s.pullbackTendency
       + p.routineLift * routineBenefit p s
   ```
   *Reads as:* Next-step activity is pulled down by low mood, low energy, high anhedonia, and learned avoidance habit (`pullbackTendency`), and lifted up by reduced starting effort from routine (`routineBenefit = baselineEffort - startingEffort`).

Every step moves `activity`, `valence`, `energy`, and `anhedonia` halfway toward their targets (`moveHalf`), halves `strain` while adding any `highExcess` (activity past `comfortBand`) **and** any `demandExcess` (demand past personal `demandTolerance`), discharges excess demand above `demandTolerance` by half while growing active demand during pullback (and triggering new demand if chronic avoidance crosses `disruptionThreshold`), and halves `pullbackTendency` (extinction when engaged!) while adding `reinforceRate * pullbackRelief` when pulled back.

---

## 3. All 14 Unified Theorems (+ 2 Stress-Test Theorems) & Their Real-World Evidence

Every Lean theorem has the shape: `theorem NAME (assumptions) : CLAIM := by PROOF`.

### Theorem 1 — Clinical Safety Invariants (`step_preserves_valid_state`, [BAModel.lean:328](BAModel.lean#L328))
* **Plain English:** If a person starts in a valid state, then after *any* time step, objective `activity`, `anhedonia`, `strain`, `demand`, and `pullbackTendency` can never go negative, and `startingEffort` stays inside `[minEffort, baselineEffort]`. Subjective `valence` and `energy` remain unclamped.
* **How the code proves it:** Unpacks `step` and checks each of the 7 inequalities simultaneously (`refine ⟨?_, ...⟩`) using Lean's built-in exact rational solver (`grind`).
* **Empirical status:** *Mathematical sanity guarantee* (no dataset needed).

### Theorem 2 — Personal Homeostasis (`baseline_stays_fixed`, [BAModel.lean:334](BAModel.lean#L334))
* **Plain English:** If a person starts at their *own* personal baseline (whether they are an active extrovert or a quiet, mildly grumpy introvert) and their usual activities supply their usual reinforcement, they stay at baseline forever (`∀ steps`).
* **How the code proves it:** Uses mathematical **induction** (`induction steps with | zero => rfl | succ n ih => ...`)—proving week 0 holds, and that if step `n` is at baseline, step `n + 1` lands right back on baseline.
* **Related stress-test theorem:** `interior_gray_zone_equilibrium` ([BAGrayZoneTest.lean:42](BAGrayZoneTest.lean#L42)) proved an exact closed-form formula showing people with moderate feedback coupling settle stably into a mild **"gray zone"** below baseline rather than collapsing all the way to zero.
* **Real-world evidence (`validate_cohort_signatures.py`):** **Supported.**
  * In **Kuczynski** ($n = 417$ community adults), only **1.4%** sat near zero activity and **1.7%** in severe depression, while **36.5%** sat stably in the middle gray zone (`3–7/10`) and **61.9%** in the healthy zone (`>7/10`).
  * In **Van Roekel** ($n = 68$ persistent-anhedonia young adults), **89.7%** (61 of 68) sat steadily in the gray zone and **0%** had near-zero social activity.

### Theorem 3 — Pleasant Events Always Help (`pure_pleasantness_always_helps`, [BAModel.lean:372](BAModel.lean#L372))
* **Plain English:** Classic Lewinsohn BA—because anhedonia blunts pleasure smoothly (`1 / (1 + anhedonia)`) rather than dropping to zero, a purely pleasant activity (`pleasantness > 0`) *always* delivers strictly positive reinforcement and improves both `valence` and `energy` compared to neutral activity, at any anhedonia level.
* **How the code proves it:** Shows `1 + max 0 anhedonia > 0`, so `pleasure / (1 + max 0 anhedonia) > 0`, which strictly shrinks `reinforcementDeficit`, raising both `targetValence` and `targetEnergy`.
* **Real-world evidence (`validate_kossakowski_signatures.py`, `validate_campbell_signatures.py`):** **Strongly supported.**
  * In **Kossakowski** ($n = 1$, 1,159 same-day prompt pairs), raw `active` vs. `inactive` added **`0.0000`** incremental $R^2$ to next-prompt mood, whereas `enjoy` reliably predicted higher next-prompt energy ($\beta = +0.067$, SE `0.033`) and pleasant active prompts had strictly positive mood (`+0.123`) vs. resting (`-0.255`) and unpleasant active (`-0.500`).
  * In **Campbell et al.** ($n = 266$, 5,896 check-ins), `enjoy` was the strongest predictor of mood ($\beta = +0.233$, 95% CI `+0.206 to +0.258`) and lower stress ($\beta = -0.252$, `-0.286 to -0.211`)—**and stayed just as strong in the most depressed 25% (`+0.263`)**!

### Theorem 4 — Anhedonia Blunts Pleasantness, Not Values or Mastery (`anhedonia_blunts_pleasure_not_values_or_mastery`, [BAModel.lean:398](BAModel.lean#L398))
* **Plain English:** Higher anhedonia strictly weakens pure pleasantness reinforcement (`a₁ < a₂` implies smaller `pleasure / (1 + a)`), while leaving `valued` and `mastery` reinforcement completely unblunted.
* **How the code proves it:** Uses an exact rational division lemma (`rat_div_lt_div_of_pos_left`: dividing a positive number by a larger denominator makes it strictly smaller), while `valued` and `mastery` don't depend on `anhedonia`.
* **Real-world evidence (`validate_campbell_signatures.py`, `validate_kossakowski_signatures.py`):** **Mixed / Partially challenged!**
  * **Surprising twist in Campbell ($n = 266$):** Splitting by baseline depression (`CES-D` bottom 25% vs. top 25%), **enjoyment was NOT blunted** in higher-depression people (`+0.263` vs. `+0.212` — known in the literature as *"mood brightening"*!).
  * **Where contextual BA WAS confirmed:** **`mastery`** reliably lifted mood (`+0.085`) and lowered stress (`-0.080`) across everyone, AND **`meaning` (valued activity)** looked flat overall (`0.000`) *only* because it was near zero in happy people (`-0.030`) and **flipped reliably positive (`+0.032`, 95% CI `+0.001 to +0.065`) specifically in the most depressed 25%!**
  * *Still open:* Testing true severe clinical anhedonia (dedicated anhedonia scale in MDD), since Campbell is a general 6-day sample and Kossakowski had only 25 prompts at the higher anhedonia score.

### Theorem 5 — Valued/Mastery Overwork Holds Out Longer Than Draining Overwork (`valued_mastery_overwork_holds_out_longer`, [BAModel.lean:416](BAModel.lean#L416))
* **Plain English:** At the exact same high workload and strain, valued/masterful work leaves both `valence` and `energy` strictly higher than draining/unrewarding work. (And draining busywork is strictly worse than doing nothing.)
* **Related stress-test theorems:** `chronic_overwork_eventually_exhausts` ([BACore.lean:426](BACore.lean#L426)) proved that even for valued/masterful overwork, acute overload starts wired (`energy > usual`) and chronic `strain` eventually drags `targetEnergy` below baseline; `depressed_zero_state_is_a_trap` ([BABurnoutTest.lean:69](BABurnoutTest.lean#L69)) proved the exact loop-gain threshold where a post-burnout crash locks into a permanent trap even after `strain` clears to `0`.
* **Real-world evidence (`validate_campbell_signatures.py`, `validate_kossakowski_signatures.py`):** **Strongly supported on effort buffering; chronic multi-week burnout still untested.**
  * **Campbell ($n = 266$):** Compared to each person's own usual average:
    * **High effort + draining** ($n = 67$ people): Mood crashed **`-0.975`** (`-1.266 to -0.713`), Stress spiked **`+1.051`** (`+0.658 to +1.443`).
    * **High effort + valued/masterful** ($n = 252$ people): Mood stayed nearly neutral at **`-0.031`** (`-0.064 to +0.001` — nearly 1 full point better!), and Stress was 9× smaller (**`+0.118`**, `+0.061 to +0.174`), though *still* above resting.
  * **Kossakowski ($n = 1$):** Unpleasant active prompts had strictly worse mood than resting both right away (`-0.245`) and 2 hours later (`-0.144`). High-movement days dipped next-day energy (`-0.240`).
  * **Domain nuance (`Van Roekel`, $n = 68$):** Pushing *physical activity* high (`>+1 SD`) in anhedonic young adults predicted **better** next-week mood (`+0.168`, `+0.050 to +0.288`)—showing short-term enjoyable physical activity sits below any burnout ceiling.
  * *Still open:* Multi-week sustained burnout (`strain` accumulating over 3+ consecutive weeks of overwork).

### Theorem 6 — Continuous Negative Reinforcement & Extinction (`continuous_negative_reinforcement_and_extinction`, [BAModel.lean:436](BAModel.lean#L436))
* **Plain English:** Pulling back below your usual activity (`activity < usualActivity`) automatically produces short-term comfort/relief, strengthening `pullbackTendency` (operant negative reinforcement). Returning to activity at or above usual automatically halves `pullbackTendency` (operant extinction).
* **How the code proves it:** When `activity < usualActivity`, `pullback > 0`, so `reinforceRate * pullbackComfort * pullback > 0`. When `activity ≥ usualActivity`, `pullback = 0`, so `pullbackTendency` becomes `pullbackTendency / 2 < pullbackTendency`.
* **Real-world evidence (`validate_campbell_signatures.py`, `validate_fisher_avoidance.py`):** **Supported.**
  * **Campbell ($n = 222$ people):** Low-effort stepping back (`effort ≤ 2`) reliably delivered immediate comfort (**`+0.128` mood**, `+0.088 to +0.167`) and immediate stress relief (**`-0.237` stress**, `-0.316 to -0.161`).
  * **Fisher ($n = 40$ MDD/GAD patients):** Avoidance strongly persisted onto the next prompt 4 hours later ($\beta = +0.256$, `+0.210 to +0.304`) and onto the next day ($\beta = +0.217$, `+0.150 to +0.286`).

### Theorem 7 — Continuous Pullback Functions as REST When Depleted (`continuous_pullback_functions_as_rest`, [BAModel.lean:459](BAModel.lean#L459))
* **Plain English:** At *any* stepped-back activity level below usual, if energy is depleted (`energy < usualEnergy`), `strain > 0`, and `demand = 0`, pulling back activates positive energy recovery (`restEnergyRecovery > 0`), halves `strain`, and never invents a fake demand.
* **Real-world evidence (`validate_kossakowski_signatures.py`, `validate_fisher_avoidance.py`):** **Partially supported (observational).**
  * **Kossakowski ($n = 1$):** Resting vs. being active preserved next-prompt energy (**`+0.188`**, `+0.057 to +0.321`; active engagement spent `-0.161` energy) while valence didn't reliably separate—supporting the energy-vs.-valence dissociation.
  * **Fisher ($n = 40$ MDD/GAD):** High `avoid_activity` when **fatigued** was followed 4 hours later by an energy rebound (**`+0.485`**, `+0.298 to +0.658`) and mood lift (**`+0.368`**)—whereas when **energy was intact**, energy did *not* reliably rebound (`+0.170`, CI crosses zero) and mood **dropped (`-0.232`)**. *(Caveat: part of the fatigued rebound reflects regression to the mean, and Fisher does not directly measure unresolved external demands.)*

### Theorem 8 — Continuous Pullback Functions as AVOIDANCE Under Unresolved Demand (`continuous_pullback_functions_as_avoidance`, [BAModel.lean:486](BAModel.lean#L486))
* **Plain English:** That *exact same* pullback (`activity < usualActivity`), when energy is intact and an unresolved `demand > 0` exists, gives **zero** energy recovery, lets `demand` stay/grow, strengthens `pullbackTendency`, lowers `valence` below usual (whenever demand cost outweighs short-term comfort), **and strictly lowers next-step `targetActivity`**—feeding directly into the downward BA spiral!
* **Real-world evidence (`validate_fisher_avoidance.py`, $n = 40$ clinically diagnosed MDD/GAD patients):** **Strongest hit of the entire project!**
  * **Forward arrow (Avoidance → worse symptoms):** Controlling for current mood, energy, and anhedonia, `avoid_activity` predicted **worse mood 4 hours later** (`-0.085`, CI `-0.133 to -0.036`) AND **the next day** (`-0.056`, CI `-0.115 to -0.002`), plus **higher anhedonia 4 hours later** (`+0.086`, `+0.037 to +0.136`) AND **the next day** (`+0.096`, `+0.056 to +0.134`).
  * **Backward arrow (All 4 `targetActivity` drags → more avoidance 4 hours later):**
    * Lower `valence` → more avoidance (`-0.059`, CI `-0.112 to -0.008`)
    * Lower `energy` → more avoidance (`-0.085`, CI `-0.142 to -0.041`)
    * Higher `anhedonia` → more avoidance (`+0.079`, CI `+0.025 to +0.140`)
    * Prior `avoid_activity` (`pullbackTendency`) → more avoidance (`+0.256`, CI `+0.210 to +0.304`)
  * *Caveat:* Unresolved external `demand` itself was not directly measured in Fisher, so this confirms the clinical avoidance ↔ symptom spiral rather than the demand-growth sub-equation.

### Theorems 9 & 10 — Routine Lifts Activity & Decays Slower (`routine_lifts_activity_in_spiral` & `established_routine_decays_slower`, [BAModel.lean:613–648](BAModel.lean#L613-L648))
* **Plain English:**
  * **Thm 9:** Holding mood, energy, anhedonia, and avoidance habit identical, lower `startingEffort` from an established routine directly lifts `targetActivity` and next-step `activity`.
  * **Thm 10:** At the same current effort, a person with more prior `repetitions` loses strictly less ground after a `.missed` step than someone with a newer routine (establishing takes more work than maintaining).
* **Real-world evidence:** **Not cleanly tested yet!**
  * Broad ESM category codes in Kossakowski ("work", "chores", "hobbies") showed slightly *higher* effort for frequent categories (`r = +0.187`) because "work" happens constantly and stays demanding. Testing Theorems 9–10 requires tracking **the same newly adopted habit or scheduled BA task** across repeated completions over weeks.

### Theorems 11, 12 & 13 — Chronic Disruption, Demand-Homeostasis Crash, & No Infinite Runaway ([BAModel.lean:658–802](BAModel.lean#L658-L802))
* **Plain English (added after adversarial runaway stress-testing):**
  * **Thm 11 (`chronic_avoidance_triggers_disruption`):** Brief rest with `demand = 0` never creates fake demands, *but* once chronic habitual avoidance crosses a person's `disruptionThreshold`, even starting from `demand = 0` eventually generates real-life demands (resolving the "permanently happy couch potato" quirk while keeping brief rest clean).
  * **Thm 12 (`demand_overload_triggers_strain_crash`):** `demand` has **no arbitrary cap** (huge external shocks can spike it arbitrarily high), but each person has a personal `demandTolerance` homeostasis (analog of `comfortBand`). Once `demand` exceeds `demandTolerance`, the overload spills directly into `strain`, triggering an energy and mood crash.
  * **Thm 13 (`unbounded_demand_never_explodes`):** Proved by induction across *all* steps (`∀ steps : Nat`) that even with no artificial cap on `demand`, `activity`, `demand`, `pullbackTendency`, and `strain` can **never** explode to $\pm\infty$ under autonomous dynamics. Meanwhile, a rigid routine that pushes `activity` past `comfortBand` naturally preserves a realistic **workaholic boom-bust burnout oscillation**.
* **Empirical status:** *Structural stability & adversarial stress-test guarantees* (chronic disruption thresholds and demand-overload crashes remain open for longitudinal clinical datasets that measure life demands directly).

### Theorem 14 — Classic BA Mood Spillover Into Immediate Later Activity (`mood_carryover_lifts_later_activity_mood`, [BAModel.lean:816–858](BAModel.lean#L816-L858))
* **Plain English:** When a person enters a subsequent active step (`0 < activity`) with lifted mood (`valence > usualValence`), positive mood carryover (`0 < moodCarryover < 1`) strictly lifts the immediate later activity's mood state for *any* subsequent activity (even a brand-new or neutral one), while decaying smoothly back toward homeostasis (`moodCarryover < 1` prevents upward manic runaway).
* **Real-world evidence (`validate_campbell_signatures.py`, Test 5):** **Strongly supported!** Filtering strictly to **3,084 pairs where people switched to a completely different activity** 2–3 hours later, previous enjoyment alone dropped to `0` (`-0.035`), while **previous mood (`SWB`) strongly predicted higher enjoyment of the brand-new activity (`+0.182`, 95% CI `+0.089 to +0.264`)**!

---

## 4. Individual-Level Prediction Tests (Option B) — Strict 5-Fold Cross-Validation

In Option B ([benchmark_option_b.py](benchmark_option_b.py), [benchmark_van_roekel_option_b.py](benchmark_van_roekel_option_b.py), [benchmark_fisher_option_b.py](benchmark_fisher_option_b.py)), we held out **entire participants** in 5 folds (zero data from test people ever touched parameter fitting). Every model received the test person's own **visible past average** up through the forecast cutoff.

Note on the linear benchmark: `VAR(1)` / `Linear` was **not** fitted individually per test person—it was trained on the *other* training participants' within-person deviations, using the exact same information `New BA` got.

### A. Kuczynski ($n = 426$ Community Adults, 1–8 Weeks Ahead — Passive Weekly Data)
*Mean Absolute Error (0–10 scale, participant-weighted; **lower is better**):*

| Outcome (All 1–8 Wks) | Earlier Prototype | Repeat Latest | Recent 3-Wk Avg | **New Fitted `BAModel`** | **Fair Within-Person `VAR(1)`** |
| --- | ---: | ---: | ---: | ---: | ---: |
| **Low mood** | `0.932` | `0.977` | `0.901` | `0.893` | **`0.876`** |
| **Anhedonia** | `0.916` | `0.943` | `0.883` | `0.889` | **`0.860`** |
| **Social contact** | `0.908` | `0.957` | `0.879` | `0.873` | **`0.847`** |

* **vs. Earlier Prototype:** New Fitted `BAModel` **beat the earlier 23-variable simulator reliably on all 3 outcomes** (`+0.027` to `+0.039`, all 95% CIs above zero).
* **vs. Fair `VAR(1)`:** **`VAR(1)` reliably beat `New BA` on all 3 outcomes** (`-0.016` to `-0.029`, all 95% CIs favoring `VAR(1)`). Why? 98.5% of Kuczynski community adults were wobbling around a steady baseline with no measured BA inputs or major clinical transitions—where symmetric linear mean-reversion is nearly unbeatable.

### B. Van Roekel ($n = 68$ Persistent-Anhedonia Young Adults, 1–8 Weeks Across an Advice Intervention)
*Mean Absolute Error (0–10 scale, participant-weighted; **lower is better**):*

| Outcome & Horizon | Earlier Proto | Earlier Stab. | Weighted Avg | **New Fitted `BAModel`** | **Fair Within-Person `VAR(1)`** |
| --- | ---: | ---: | ---: | ---: | ---: |
| **Physical activity (All 1–8)** | `0.647` | `0.647` | `0.631` | **`0.633`** | `0.637` |
| **Social activity (All 1–8)** | `0.746` | `0.732` | `0.733` | **`0.730`** | `0.732` |
| **Low mood (All 1–8 / Wks 4–8)** | `0.663` / `0.868` | `0.608` / `0.770` | `0.574` / `0.727` | `0.577` / `0.733` | **`0.539`** / **`0.662`** |
| **Anhedonia (All 1–8 / Wks 4–8)** | `0.704` / `0.828` | `0.694` / `0.815` | `0.697` / `0.816` | `0.695` / `0.814` | **`0.673`** / **`0.771`** |

* **vs. Earlier Prototype:** Beat the earlier prototype across all 4 outcomes and **reliably beat the stabilized prototype on Low Mood** (`+0.031` overall; `+0.037` at Weeks 4–8, 95% CI `+0.017 to +0.057`).
* **vs. Fair `VAR(1)`:** **Tied** on physical and social activity (tiny point edge for `New BA`, CIs crossed zero), while **`VAR(1)` reliably won on symptoms (`lowMood` and `anhedonia`)**, especially at Weeks 4–8—because `VAR(1)`'s intercept learned the average post-advice improvement drift, whereas `New BA` received no therapy/advice input and stayed anchored to baseline.

### C. Campbell et al. ($n = 254$ Unseen Adults, 2–3 Hours Ahead — Full BA Activity Qualities)
*Mean Absolute Error (participant-weighted; **lower is better**):*

| Task & Outcome | Repeat Latest | Recent 3 Avg | Past Avg | Linear Model | **New Fitted `BAModel`** |
| --- | ---: | ---: | ---: | ---: | ---: |
| **Open-loop Mood** *(no future activity)* | `0.620` | `0.568` | `0.599` | **`0.551`** | `0.552` |
| **Open-loop Stress** *(no future activity)* | `0.936` | `0.903` | `0.936` | **`0.889`** | `0.895` |
| **Activity-conditioned Mood** *(with enjoy/meaning/mastery/effort)* | `0.620` | `0.568` | `0.599` | `0.514` | **`0.513`** |
| **Activity-conditioned Stress** *(with enjoy/meaning/mastery/effort)* | `0.936` | `0.903` | `0.936` | `0.861` | **`0.856`** |

* **Takeaway:** Once real BA activity qualities (`enjoy`, `meaning`, `mastery`, `effort`) are measured at the hours timescale, prediction error drops sharply (**`+0.086` better mood**, **`+0.080` better stress** vs. personal average, both 95% CIs well above zero), and **`New BA` ties linear regression** (narrowly lower raw error on both mood and stress, CIs crossing zero).

### D. Fisher et al. ($n = 40$ Diagnosed MDD/GAD Patients, ~4 Hours Ahead & Next Day)
*Mean Absolute Error (0–10 scale, participant-weighted, 5-fold CV; **lower is better**):*

| Timescale & Outcome | Repeat Latest | Recent 3 Avg | Past Avg | Fair `VAR(1)` | **New Fitted `BAModel`** |
| --- | ---: | ---: | ---: | ---: | ---: |
| **~4 hrs: Mood (`10 - down`)** | `1.560` | `1.494` | `1.763` | `1.473` | **`1.450`** |
| **~4 hrs: Energy** | `1.570` | `1.448` | `1.560` | `1.438` | **`1.433`** |
| **~4 hrs: Anhedonia** | `1.641` | `1.546` | `1.743` | **`1.506`** | `1.527` |
| **~4 hrs: Activity avoidance** | `1.811` | `1.716` | `1.890` | `1.700` | **`1.683`** |
| **Next day: Mood (`10 - down`)** | `1.285` | `1.257` | `1.391` | `1.195` | **`1.183`** |
| **Next day: Energy** | `1.175` | `1.053` | `1.103` | `1.037` | **`1.030`** |
| **Next day: Anhedonia** | `1.291` | `1.210` | `1.304` | **`1.163`** | `1.167` |
| **Next day: Activity avoidance** | `1.403` | `1.301` | `1.328` | **`1.251`** | `1.254` |

* **Takeaway:** On the only clinically diagnosed MDD/GAD sample tracking behavioral avoidance, `New BA` **statistically beat Repeat Latest and Past Average on all 8 tests**, **statistically beat Recent 3 Avg on mood at both 4 hours and next day**, and **statistically tied `VAR(1)` across all 8 tests** while posting slightly lower average MAE at both 4 hours (`1.523 vs. 1.529`) and next day (`1.159 vs. 1.162`).

---

## 5. Main Takeaways

1. **Formalization is a theory-debugging tool, not a magic forecasting trick:** Writing exact-rational Lean 4 proofs caught real conceptual bugs—artificial `[0, 10]` mood clamps, passionate overwork never exhausting energy, an artificial `anhedonia = 1` dead-zero cliff, unbounded avoidance demands, and an awkward two-button `.pause` split.
2. **A surprisingly complete BA theory works with zero cognitive variables:** Homeostasis, gray-zone stability, burnout → exhaustion → depressive trap, functional Rest vs. Avoidance, negative reinforcement & extinction, routine effort, demand-homeostasis overload, and positive mood carryover all fit inside one 9-variable purely behavioral system.
3. **The real-world BA loop operates on an hours-to-days timescale—and shines clearest in clinical patients:** Across 40 diagnosed MDD/GAD patients (Fisher), **all four** backward drags (mood, energy, anhedonia, avoidance habit) and **both** forward costs of avoidance (worse mood & worse anhedonia 4 hours and 1 day later) held simultaneously. Across 266 adults (Campbell), enjoyment, mastery, and (for more depressed people) meaning drove mood and buffered high-effort stress—and mood carried enjoyment over into *completely different* subsequent activities.
4. **Honest forecasting verdict:** Fitting our unified `BAModel` beat simple baselines and the earlier prototype cleanly, **matched linear regression** on Fisher's clinical MDD/GAD sample, Campbell's hours-level BA qualities, and Van Roekel's activity channels, and **trailed linear `VAR(1)`** on passive multi-week symptoms where no therapy or activity-quality inputs were measured.
5. **What the field needs next:** Open-access longitudinal datasets combining **clinical transitions / BA intervention** with **activity qualities, unresolved demands/avoidance, and repeated habit effort**—the exact variables Lean showed are needed to separate nonlinear BA spirals from linear mean-reversion over months.
