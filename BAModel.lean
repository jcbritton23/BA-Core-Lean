/-
  BAModel.lean — Unified, Single-Track, Purely Behavioral Activation Model in Lean 4

  ONE single `State` (9 variables) and ONE single continuous `step` function — NO separate
  `.pause` vs. `.engage` tracks, NO forced jump to `activity = 0`, NO `Float`s, NO cognitive beliefs.

  Stepping back (`pullback = max 0 (usualActivity - activity)`) arises continuously from
  ANY activity level below usual:
    • Immediate relief (`pullbackComfort * pullback`) naturally strengthens `pullbackTendency`
      (operant negative reinforcement), while staying engaged at/above usual lets it extinguish.
    • When energy is depleted and `demand = 0`, pulling back restores energy and halves `strain` (Rest).
    • When `demand > 0` and energy is intact, that exact same pullback gives ZERO energy recovery,
      lets `demand` grow, lowers `valence`, and lowers next-step `targetActivity` (Avoidance).
    • Lower `startingEffort` from routine directly lifts `targetActivity` inside the same loop.
-/

namespace BAModel

/-- Subjective qualities of activity (per unit). Each may be positive, zero, or negative. -/
structure ActivityQuality where
  pleasantness : Rat
  valued       : Rat
  mastery      : Rat
  deriving Repr, BEq

/-- Observation of routine practice in a time step.
    (Kept as an explicit 3-way type purely for data hygiene: missing data ≠ missed practice.) -/
inductive RoutineEvent where
  | practiced
  | missed
  | unobserved
  deriving Repr, BEq

/-- Optional external world inputs in a single time step (all default to neutral / no external event). -/
structure StepEvents where
  activityChange : Rat := 0               -- external setback (< 0) or BA boost (> 0)
  demandAdded    : Rat := 0               -- new external stressor arriving (≥ 0)
  demandResolved : Rat := 0               -- stressor resolved through action/context (≥ 0)
  routine        : RoutineEvent := .unobserved
  deriving Repr, BEq

/-- Person-specific homeostasis, reinforcement weights, functional parameters, and routine rates. -/
structure Person where
  -- Personal homeostasis
  usualActivity           : Rat  -- homeostatic activity center (> 0)
  usualReinforcement      : Rat  -- usual reinforcement per step (> 0)
  usualValence            : Rat  -- subjective baseline valence (unclamped)
  usualEnergy             : Rat  -- subjective baseline energy/arousal (unclamped)
  usualAnhedonia          : Rat  -- baseline anhedonia (≥ 0)
  comfortBand             : Rat  -- recovery buffer above usualActivity (≥ 0)
  -- Reinforcement channel weights
  pleasureWeight          : Rat  -- (> 0)
  valuedWeight            : Rat  -- (> 0)
  masteryWeight           : Rat  -- (> 0)
  -- Affect & strain dynamics
  valenceFromDeficit      : Rat  -- (> 0)
  stressFromOveractivity  : Rat  -- (> 0)
  moodCarryover           : Rat  -- positive mood spillover into subsequent active mood (0 < rate < 1)
  energyFromDeficit       : Rat  -- (> 0)
  arousalFromOveractivity : Rat  -- (> 0)
  fatigueFromStrain       : Rat  -- (> 0)
  anhedoniaFromDeficit    : Rat  -- (> 0)
  -- Behavioral feedback into next activity
  valenceToActivity       : Rat  -- (> 0)
  energyToActivity        : Rat  -- (> 0)
  anhedoniaToActivity     : Rat  -- (> 0)
  -- Continuous pullback (Rest vs. Avoidance) & Demand homeostasis
  pullbackComfort         : Rat  -- immediate relief per unit of stepping back (> 0)
  restRecoveryRate        : Rat  -- energy recovery from stepping back when depleted (0 < rate ≤ 1)
  demandTolerance         : Rat  -- personal demand homeostasis (analog of comfortBand, ≥ 0)
  disruptionThreshold     : Rat  -- chronic pullbackTendency where avoidance triggers life disruption (> 0)
  demandPenalty           : Rat  -- how strongly unresolved demand lowers valence (> 0)
  demandGrowth            : Rat  -- how much an active demand grows per unit of pullback (≥ 0)
  reinforceRate           : Rat  -- how strongly pullback relief strengthens pullbackTendency (> 0)
  avoidanceDrag           : Rat  -- how strongly pullbackTendency suppresses next activity (> 0)
  -- Routine & starting effort
  baselineEffort          : Rat  -- starting effort with no routine
  minEffort               : Rat  -- effort floor when fully habitual (0 ≤ min < baseline)
  practiceRate            : Rat  -- fraction of remaining effort reduced on practice (0 < rate ≤ 1)
  decayRate               : Rat  -- base effort regained on a missed step (> 0)
  routineLift             : Rat  -- how strongly reduced effort lifts next activity (> 0)
  deriving Repr, BEq

structure ValidPerson (p : Person) : Prop where
  act_pos          : 0 < p.usualActivity
  reinf_pos        : 0 < p.usualReinforcement
  anhed_nonneg     : 0 ≤ p.usualAnhedonia
  band_nonneg      : 0 ≤ p.comfortBand
  pleasure_pos     : 0 < p.pleasureWeight
  valued_pos       : 0 < p.valuedWeight
  mastery_pos      : 0 < p.masteryWeight
  val_def_pos      : 0 < p.valenceFromDeficit
  stress_pos       : 0 < p.stressFromOveractivity
  carryover_pos    : 0 < p.moodCarryover
  carryover_lt_one : p.moodCarryover < 1
  eng_def_pos      : 0 < p.energyFromDeficit
  arousal_pos      : 0 < p.arousalFromOveractivity
  fatigue_pos      : 0 < p.fatigueFromStrain
  anhed_def_pos    : 0 < p.anhedoniaFromDeficit
  val_act_pos      : 0 < p.valenceToActivity
  eng_act_pos      : 0 < p.energyToActivity
  anhed_act_pos    : 0 < p.anhedoniaToActivity
  comfort_pos      : 0 < p.pullbackComfort
  rest_pos         : 0 < p.restRecoveryRate
  rest_le_one      : p.restRecoveryRate ≤ 1
  dem_tol_nonneg   : 0 ≤ p.demandTolerance
  disrupt_pos      : 0 < p.disruptionThreshold
  demand_pos       : 0 < p.demandPenalty
  growth_nonneg    : 0 ≤ p.demandGrowth
  reinf_rate_pos   : 0 < p.reinforceRate
  avoid_drag_pos   : 0 < p.avoidanceDrag
  min_eff_nonneg   : 0 ≤ p.minEffort
  min_lt_base_eff  : p.minEffort < p.baselineEffort
  practice_pos     : 0 < p.practiceRate
  practice_le_one  : p.practiceRate ≤ 1
  decay_pos        : 0 < p.decayRate
  routine_lift_pos : 0 < p.routineLift

/-- Single unified state: 9 variables, no artificial clamps on subjective `valence` or `energy`. -/
structure State where
  activity         : Rat   -- objective engagement (≥ 0)
  valence          : Rat   -- subjective pleasant–unpleasant mood (unclamped)
  energy           : Rat   -- subjective activation/intensity (unclamped)
  anhedonia        : Rat   -- smooth hedonic blunting (≥ 0)
  strain           : Rat   -- cumulative energy debt past recovery ceiling (≥ 0)
  demand           : Rat   -- unresolved external stressor (≥ 0)
  startingEffort   : Rat   -- current initiation effort (∈ [minEffort, baselineEffort])
  repetitions      : Nat   -- accumulated practice count
  pullbackTendency : Rat   -- operant withdrawal habit reinforced by pullback comfort (≥ 0)
  deriving Repr, BEq

/-- Well-formedness invariants on a State. -/
structure ValidState (p : Person) (s : State) : Prop where
  act_nonneg      : 0 ≤ s.activity
  anhed_nonneg    : 0 ≤ s.anhedonia
  strain_nonneg   : 0 ≤ s.strain
  demand_nonneg   : 0 ≤ s.demand
  eff_ge_min      : p.minEffort ≤ s.startingEffort
  eff_le_base     : s.startingEffort ≤ p.baselineEffort
  pullback_nonneg : 0 ≤ s.pullbackTendency

/-- Personal homeostatic baseline. -/
def baseline (p : Person) : State :=
  { activity         := p.usualActivity
    valence          := p.usualValence
    energy           := p.usualEnergy
    anhedonia        := p.usualAnhedonia
    strain           := 0
    demand           := 0
    startingEffort   := p.baselineEffort
    repetitions      := 0
    pullbackTendency := 0 }

/-! ### Continuous Component Equations (Single Track — Zero Branching Between Engage/Pause) -/

def experiencedPleasure (anhedonia pleasantness : Rat) : Rat :=
  if 0 < pleasantness then pleasantness / (1 + max 0 anhedonia) else pleasantness

def unitReinforcement (p : Person) (anhedonia : Rat) (q : ActivityQuality) : Rat :=
  p.pleasureWeight * experiencedPleasure anhedonia q.pleasantness
    + p.valuedWeight * q.valued
    + p.masteryWeight * q.mastery

def totalReinforcement (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  s.activity * unitReinforcement p s.anhedonia q

def reinforcementDeficit (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  max 0 (p.usualReinforcement - totalReinforcement p s q)

/-- Continuous pullback below personal usual activity (0 when at/above usual; > 0 when stepped back). -/
def pullback (p : Person) (activity : Rat) : Rat :=
  max 0 (p.usualActivity - activity)

/-- Immediate short-term relief/pleasantness produced by stepping back below usual activity. -/
def pullbackRelief (p : Person) (activity : Rat) : Rat :=
  p.pullbackComfort * pullback p activity

/-- Smoothly habituating comfort from pulling back: strongest when fresh (`pullbackTendency = 0`),
    fading as habitual avoidance entrenches (exact same hyperbolic form as anhedonia blunting). -/
def effectivePullbackRelief (p : Person) (s : State) : Rat :=
  pullbackRelief p s.activity / (1 + max 0 s.pullbackTendency)

/-- Activity above the person's upper recovery ceiling (`usualActivity + comfortBand`). -/
def highExcess (p : Person) (activity : Rat) : Rat :=
  max 0 (activity - (p.usualActivity + p.comfortBand))

/-- Demand above the person's personal demand homeostasis (`demandTolerance`). -/
def demandExcess (p : Person) (demand : Rat) : Rat :=
  max 0 (demand - p.demandTolerance)

def valenceDeficit (p : Person) (v : Rat) : Rat := max 0 (p.usualValence - v)
def energyDeficit (p : Person) (e : Rat) : Rat := max 0 (p.usualEnergy - e)
def anhedoniaExcess (p : Person) (a : Rat) : Rat := max 0 (a - p.usualAnhedonia)

def routineBenefit (p : Person) (s : State) : Rat :=
  p.baselineEffort - s.startingEffort

/-- Rest recovery occurs ONLY when BOTH pulling back (`pullback > 0`) AND energy is depleted (`energyDeficit > 0`). -/
def restEnergyRecovery (p : Person) (s : State) : Rat :=
  p.restRecoveryRate * min (pullback p s.activity) (energyDeficit p s.energy)

/-- Unified activity target where ALL mechanisms meet continuously. -/
def targetActivity (p : Person) (s : State) : Rat :=
  p.usualActivity
    - p.valenceToActivity * valenceDeficit p s.valence
    - p.energyToActivity * energyDeficit p s.energy
    - p.anhedoniaToActivity * anhedoniaExcess p s.anhedonia
    - p.avoidanceDrag * s.pullbackTendency
    + p.routineLift * routineBenefit p s

/-- Demand evolution (NO arbitrary ceiling!):
    • Brief rest (`demand = 0` and `pullbackTendency ≤ disruptionThreshold`) creates zero fake demands.
    • When an active demand exists (`demand > 0`) OR chronic avoidance crosses `disruptionThreshold`,
      pulling back adds `+ demandGrowth * pullback`.
    • Any demand above personal homeostasis (`demandTolerance`) triggers a crash into `strain` and
      discharges its excess by half (`demand - demandExcess / 2`), mirroring `strain` dissipation. -/
def nextDemand (p : Person) (s : State) (ev : StepEvents) : Rat :=
  let carry :=
    if 0 < s.demand ∨ p.disruptionThreshold < s.pullbackTendency then
      s.demand - demandExcess p s.demand / 2 + p.demandGrowth * pullback p s.activity
    else 0
  max 0 (carry + max 0 ev.demandAdded - max 0 ev.demandResolved)

/-- Mood spillover (classic BA & Campbell et al. +0.182): when prior mood is lifted above usual
    (`s.valence > p.usualValence`) and the person engages in a subsequent activity (`0 < s.activity`),
    that lifted mood carries over into the immediate later activity's mood state.
    Because `moodCarryover < 1`, carryover decays smoothly back toward homeostasis (no manic runaway). -/
def moodCarryoverBonus (p : Person) (s : State) : Rat :=
  if 0 < s.activity then p.moodCarryover * max 0 (s.valence - p.usualValence) else 0

/-- Unified valence target: usual valence + habituating pullback comfort + active mood carryover
    - lost reinforcement - overactivity stress - unresolved demand. -/
def targetValence (p : Person) (s : State) (q : ActivityQuality) (ev : StepEvents) : Rat :=
  p.usualValence
    + p.pleasureWeight * effectivePullbackRelief p s
    + moodCarryoverBonus p s
    - p.valenceFromDeficit * reinforcementDeficit p s q
    - p.stressFromOveractivity * highExcess p s.activity
    - p.demandPenalty * nextDemand p s ev

/-- Unified energy target: usual energy - lost reinforcement + acute arousal
    - chronic strain + restorative rest recovery (when depleted and pulling back). -/
def targetEnergy (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  p.usualEnergy
    - p.energyFromDeficit * reinforcementDeficit p s q
    + p.arousalFromOveractivity * highExcess p s.activity
    - p.fatigueFromStrain * s.strain
    + restEnergyRecovery p s

def targetAnhedonia (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  p.usualAnhedonia + p.anhedoniaFromDeficit * reinforcementDeficit p s q

def missedEffortIncrease (p : Person) (s : State) : Rat :=
  min (p.baselineEffort - s.startingEffort)
      (p.decayRate / (1 + (s.repetitions : Rat)))

def updateRoutine (p : Person) (s : State) (ev : RoutineEvent) : Rat × Nat :=
  match ev with
  | .practiced =>
    (s.startingEffort - p.practiceRate * (s.startingEffort - p.minEffort), s.repetitions + 1)
  | .missed =>
    (s.startingEffort + missedEffortIncrease p s, s.repetitions)
  | .unobserved =>
    (s.startingEffort, s.repetitions)

def moveHalf (current target : Rat) : Rat :=
  (current + target) / 2

/-- ONE single continuous time-step update (no `.pause` vs. `.engage` track split!).
    Note: `pullbackTendency` halves when engaged (`pullback = 0`, operant extinction) and
    strengthens via `reinforceRate * pullbackRelief` whenever `pullback > 0` (negative reinforcement). -/
def step (p : Person) (s : State) (q : ActivityQuality) (ev : StepEvents := {}) : State :=
  let (newEff, newReps) := updateRoutine p s ev.routine
  { activity         := max 0 (moveHalf s.activity (targetActivity p s) + ev.activityChange)
    valence          := moveHalf s.valence (targetValence p s q ev)
    energy           := moveHalf s.energy (targetEnergy p s q)
    anhedonia        := max 0 (moveHalf s.anhedonia (targetAnhedonia p s q))
    strain           := max 0 (s.strain / 2 + highExcess p s.activity + demandExcess p s.demand)
    demand           := nextDemand p s ev
    startingEffort   := newEff
    repetitions      := newReps
    pullbackTendency := max 0 (s.pullbackTendency / 2 + p.reinforceRate * pullbackRelief p s.activity) }

/-- Run the unified model forward for `steps` time steps with no external shocks. -/
def run (p : Person) (q : ActivityQuality) (initial : State) : Nat → State
  | 0     => initial
  | n + 1 => step p (run p q initial n) q

/-! ### Exact-rational helper lemmas -/

private theorem natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by grind

private theorem natCast_lt {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  induction h with
  | refl =>
    have hsucc : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := Rat.natCast_add m 1
    rw [hsucc]; grind
  | @step k _ ih =>
    have hsucc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := Rat.natCast_add k 1
    rw [hsucc]; grind

private theorem rat_mul_lt_mul_left {c x y : Rat} (hc : 0 < c) (hxy : x < y) :
    c * x < c * y := by
  have h1 : 0 < y - x := by grind
  have h2 : 0 < c * (y - x) := Rat.mul_pos hc h1
  have h3 : c * (y - x) = c * y - c * x := by grind
  grind

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hmul : 0 < a * b⁻¹ := Rat.mul_pos ha hinv
  rw [Rat.div_def]; exact hmul

private theorem rat_div_lt_div_of_pos_left {a b c : Rat}
    (ha : 0 < a) (hb : 0 < b) (hbc : b < c) :
    a / c < a / b := by
  have hc : 0 < c := by grind
  have hprod : 0 < b * c := Rat.mul_pos hb hc
  have hdiff : 0 < a * (c - b) := Rat.mul_pos ha (by grind)
  have hpos : 0 < (a * (c - b)) / (b * c) := rat_div_pos hdiff hprod
  have hbne : b ≠ 0 := by grind
  have hcne : c ≠ 0 := by grind
  have hbcne : b * c ≠ 0 := by grind
  have h1 : (a / b - a / c) * (b * c) = a * (c - b) := by
    have hba : (a / b) * b = a := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hbne, Rat.mul_one]
    have hca : (a / c) * c = a := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel c hcne, Rat.mul_one]
    grind
  have hcancel : (a / b - a / c) * (b * c) / (b * c) = a / b - a / c := by
    rw [Rat.div_def ((a / b - a / c) * (b * c)) (b * c),
        Rat.mul_assoc, Rat.mul_inv_cancel (b * c) hbcne, Rat.mul_one]
  have hsub : a / b - a / c = (a * (c - b)) / (b * c) := by
    rw [← hcancel, h1]
  grind

private theorem updateRoutine_bounds (p : Person) (hp : ValidPerson p) (s : State) (ev : RoutineEvent)
    (hLow : p.minEffort ≤ s.startingEffort) (hHigh : s.startingEffort ≤ p.baselineEffort) :
    p.minEffort ≤ (updateRoutine p s ev).1 ∧ (updateRoutine p s ev).1 ≤ p.baselineEffort := by
  cases ev with
  | unobserved => exact ⟨hLow, hHigh⟩
  | practiced =>
    simp only [updateRoutine]
    have h1 : 0 ≤ p.practiceRate * (s.startingEffort - p.minEffort) :=
      Rat.mul_nonneg (by grind [hp.practice_pos]) (by grind)
    have h2 : 0 ≤ (1 - p.practiceRate) * (s.startingEffort - p.minEffort) :=
      Rat.mul_nonneg (by grind [hp.practice_le_one]) (by grind)
    refine ⟨?_, ?_⟩ <;> grind
  | missed =>
    simp only [updateRoutine, missedEffortIncrease]
    have hden : 0 < (1 : Rat) + (s.repetitions : Rat) := by
      have hnat := natCast_nonneg s.repetitions; grind
    have hdiv : 0 < p.decayRate / (1 + (s.repetitions : Rat)) := rat_div_pos hp.decay_pos hden
    refine ⟨?_, ?_⟩ <;> grind

/-! ### Unified Single-Track Core & Cross-Layer Theorems -/

/-- Theorem 1 (Unified Invariants): Every step preserves all 7 clinical invariants simultaneously. -/
theorem step_preserves_valid_state (p : Person) (hp : ValidPerson p)
    (s : State) (hs : ValidState p s) (q : ActivityQuality) (ev : StepEvents) :
    ValidState p (step p s q ev) := by
  have hEff := updateRoutine_bounds p hp s ev.routine hs.eff_ge_min hs.eff_le_base
  refine ⟨?_, ?_, ?_, ?_, hEff.1, hEff.2, ?_⟩ <;> simp only [step, nextDemand] <;> grind

/-- Theorem 2 (Unified Homeostasis): At personal baseline, all 9 state variables stay fixed forever. -/
theorem baseline_stays_fixed (p : Person) (hp : ValidPerson p) (q : ActivityQuality)
    (hUsualReinf : p.usualReinforcement ≤ totalReinforcement p (baseline p) q)
    (steps : Nat) :
    run p q (baseline p) steps = baseline p := by
  induction steps with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [ih]
    have hact := hp.act_pos
    have hanhed := hp.anhed_nonneg
    have hband := hp.band_nonneg
    have hdef : reinforcementDeficit p (baseline p) q = 0 := by
      simp only [reinforcementDeficit]; grind
    have hpb : pullback p (baseline p).activity = 0 := by
      simp only [pullback, baseline]; grind
    have hrel : effectivePullbackRelief p (baseline p) = 0 := by
      simp only [effectivePullbackRelief, pullbackRelief, hpb]; grind
    have hhigh : highExcess p (baseline p).activity = 0 := by
      simp only [highExcess, baseline]; grind
    have hdemEx : demandExcess p (baseline p).demand = 0 := by
      have hdt := hp.dem_tol_nonneg
      simp only [demandExcess, baseline]; grind
    have hrest : restEnergyRecovery p (baseline p) = 0 := by
      simp only [restEnergyRecovery, hpb, energyDeficit]
      have he : max 0 (p.usualEnergy - (baseline p).energy) = 0 := by simp only [baseline]; grind
      rw [he]; grind
    have hdem : nextDemand p (baseline p) {} = 0 := by
      have hdis := hp.disrupt_pos
      simp only [nextDemand, baseline]
      have hnot : ¬(0 < (0 : Rat) ∨ p.disruptionThreshold < 0) := by grind
      simp only [hnot, ↓reduceIte]; grind
    have hta : targetActivity p (baseline p) = p.usualActivity := by
      simp only [targetActivity, valenceDeficit, energyDeficit, anhedoniaExcess, routineBenefit, baseline]
      have hv : max 0 (p.usualValence - p.usualValence) = 0 := by grind
      have he : max 0 (p.usualEnergy - p.usualEnergy) = 0 := by grind
      have ha : max 0 (p.usualAnhedonia - p.usualAnhedonia) = 0 := by grind
      rw [hv, he, ha]; grind
    have hrawRel : pullbackRelief p (baseline p).activity = 0 := by
      simp only [pullbackRelief, hpb]; grind
    have hmood : moodCarryoverBonus p (baseline p) = 0 := by
      simp only [moodCarryoverBonus, baseline, hact, ↓reduceIte]; grind
    simp only [step, moveHalf, targetValence, targetEnergy, targetAnhedonia,
      updateRoutine, hta, hdef, hrel, hrawRel, hmood, hhigh, hdemEx, hrest, hdem]
    simp only [baseline, State.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Theorem 3 (Lewinsohn's Pleasant Events Always Help): Smooth anhedonia blunting ensures
    pure pleasantness (`> 0`) ALWAYS lifts valence and energy at any anhedonia level. -/
theorem pure_pleasantness_always_helps (p : Person) (hp : ValidPerson p) (s : State) (pleasure : Rat)
    (hPosAct : 0 < s.activity) (hPleasure : 0 < pleasure) :
    let neutral : ActivityQuality := ⟨0, 0, 0⟩
    let pleas   : ActivityQuality := ⟨pleasure, 0, 0⟩
    0 < totalReinforcement p s pleas ∧
    (step p s neutral).valence < (step p s pleas).valence ∧
    (step p s neutral).energy < (step p s pleas).energy := by
  intro neutral pleas
  have hDenPos : 0 < 1 + max 0 s.anhedonia := by grind
  have hExpPos : 0 < experiencedPleasure s.anhedonia pleasure := by
    simp only [experiencedPleasure, hPleasure, ↓reduceIte]
    exact rat_div_pos hPleasure hDenPos
  have hUnitPos : 0 < unitReinforcement p s.anhedonia pleas := by
    simp only [unitReinforcement, pleas]
    have hm := Rat.mul_pos hp.pleasure_pos hExpPos; grind
  have hReinfPos : 0 < totalReinforcement p s pleas := Rat.mul_pos hPosAct hUnitPos
  have hNeutZero : totalReinforcement p s neutral = 0 := by
    simp only [totalReinforcement, unitReinforcement, experiencedPleasure, neutral]
    have hnot : ¬(0 < (0 : Rat)) := by grind
    simp only [hnot, ↓reduceIte]; grind
  have hDefLt : reinforcementDeficit p s pleas < reinforcementDeficit p s neutral := by
    simp only [reinforcementDeficit, hNeutZero]
    have hr := hp.reinf_pos; grind
  have hValMul := rat_mul_lt_mul_left hp.val_def_pos hDefLt
  have hEngMul := rat_mul_lt_mul_left hp.eng_def_pos hDefLt
  refine ⟨hReinfPos, ?_, ?_⟩
  · simp only [step, moveHalf, targetValence]; grind
  · simp only [step, moveHalf, targetEnergy]; grind

/-- Theorem 4 (Anhedonia Blunts Pleasantness, Not Values or Mastery). -/
theorem anhedonia_blunts_pleasure_not_values_or_mastery
    (p : Person) (hp : ValidPerson p) (a₁ a₂ pleasure val mast : Rat)
    (hNonneg : 0 ≤ a₁) (hHigher : a₁ < a₂) (hPleasure : 0 < pleasure) :
    let purePleasure  : ActivityQuality := ⟨pleasure, 0, 0⟩
    let valuedMastery : ActivityQuality := ⟨0, val, mast⟩
    unitReinforcement p a₂ purePleasure < unitReinforcement p a₁ purePleasure ∧
    unitReinforcement p a₂ valuedMastery = unitReinforcement p a₁ valuedMastery := by
  intro purePleasure valuedMastery
  have hDen1 : 0 < 1 + max 0 a₁ := by grind
  have hDenLt : 1 + max 0 a₁ < 1 + max 0 a₂ := by grind
  have hExpLt : experiencedPleasure a₂ pleasure < experiencedPleasure a₁ pleasure := by
    simp only [experiencedPleasure, hPleasure, ↓reduceIte]
    exact rat_div_lt_div_of_pos_left hPleasure hDen1 hDenLt
  have hPleasLt := rat_mul_lt_mul_left hp.pleasure_pos hExpLt
  refine ⟨?_, ?_⟩
  · simp only [unitReinforcement, purePleasure]; grind
  · simp only [unitReinforcement, valuedMastery, experiencedPleasure]
    have hnot : ¬(0 < (0 : Rat)) := by grind
    simp only [hnot, ↓reduceIte]

/-- Theorem 5 (Valued/Mastery Overwork Holds Out Longer Than Draining Overwork). -/
theorem valued_mastery_overwork_holds_out_longer
    (p : Person) (hp : ValidPerson p) (s : State) (q_valued q_draining : ActivityQuality)
    (hPosAct : 0 < s.activity)
    (hDrainingDeficit : totalReinforcement p s q_draining < p.usualReinforcement)
    (hBetterQuality : unitReinforcement p s.anhedonia q_draining <
                      unitReinforcement p s.anhedonia q_valued) :
    (step p s q_draining).valence < (step p s q_valued).valence ∧
    (step p s q_draining).energy < (step p s q_valued).energy := by
  have hReinfLt : totalReinforcement p s q_draining < totalReinforcement p s q_valued := by
    simp only [totalReinforcement]; exact rat_mul_lt_mul_left hPosAct hBetterQuality
  have hDefLt : reinforcementDeficit p s q_valued < reinforcementDeficit p s q_draining := by
    simp only [reinforcementDeficit]; grind
  have hValMul := rat_mul_lt_mul_left hp.val_def_pos hDefLt
  have hEngMul := rat_mul_lt_mul_left hp.eng_def_pos hDefLt
  refine ⟨?_, ?_⟩
  · simp only [step, moveHalf, targetValence]; grind
  · simp only [step, moveHalf, targetEnergy]; grind

/-- Theorem 6 (Continuous Negative Reinforcement & Operant Extinction — NO Manual Switch!):
    • From `pullbackTendency = 0`, ANY pullback below usual (`s.activity < p.usualActivity`)
      automatically raises `pullbackTendency > 0` via immediate `pullbackRelief`.
    • Conversely, staying engaged at/above usual (`p.usualActivity ≤ s.activity`) lets any
      existing `pullbackTendency > 0` automatically extinguish (`after < before`). -/
theorem continuous_negative_reinforcement_and_extinction
    (p : Person) (hp : ValidPerson p) (s_low s_eng : State) (q : ActivityQuality)
    (hLowAct : s_low.activity < p.usualActivity)
    (hZeroHabit : s_low.pullbackTendency = 0)
    (hEngAct : p.usualActivity ≤ s_eng.activity)
    (hPosHabit : 0 < s_eng.pullbackTendency) :
    0 < (step p s_low q).pullbackTendency ∧
    (step p s_eng q).pullbackTendency < s_eng.pullbackTendency := by
  have hPbPos : 0 < pullback p s_low.activity := by simp only [pullback]; grind
  have hRelPos : 0 < pullbackRelief p s_low.activity := by
    simp only [pullbackRelief]; exact Rat.mul_pos hp.comfort_pos hPbPos
  have hReinfPos : 0 < p.reinforceRate * pullbackRelief p s_low.activity :=
    Rat.mul_pos hp.reinf_rate_pos hRelPos
  have hPbZero : pullback p s_eng.activity = 0 := by simp only [pullback]; grind
  have hRelZero : pullbackRelief p s_eng.activity = 0 := by
    simp only [pullbackRelief, hPbZero]; grind
  refine ⟨?_, ?_⟩
  · simp only [step, hZeroHabit]; grind
  · simp only [step, hRelZero]; grind

/-- Theorem 7 (Continuous Function = REST When Depleted, Brief, & No Demand):
    At ANY stepped-back activity level (`0 ≤ s.activity < p.usualActivity`), when energy is
    depleted (`s.energy < p.usualEnergy`), strain is elevated (`0 < s.strain`), `demand = 0`,
    and pullback is not yet entrenched chronic avoidance (`s.pullbackTendency ≤ p.disruptionThreshold`):
      • `restEnergyRecovery > 0` (actively fills the real energy need!),
      • `strain` strictly drops in half (`after.strain < s.strain`), AND
      • `demand` stays `0` (genuine rest never invents a fake demand!). -/
theorem continuous_pullback_functions_as_rest
    (p : Person) (hp : ValidPerson p) (s : State) (q : ActivityQuality)
    (hPulledBack : s.activity < p.usualActivity)
    (hDepleted : s.energy < p.usualEnergy)
    (hStrained : 0 < s.strain)
    (hNoDemand : s.demand = 0)
    (hNotChronic : s.pullbackTendency ≤ p.disruptionThreshold) :
    0 < restEnergyRecovery p s ∧
    (step p s q).strain < s.strain ∧
    (step p s q).demand = 0 := by
  have hband := hp.band_nonneg
  have hdt := hp.dem_tol_nonneg
  have hPbPos : 0 < pullback p s.activity := by simp only [pullback]; grind
  have hEngDef : 0 < energyDeficit p s.energy := by simp only [energyDeficit]; grind
  have hMinPos : 0 < min (pullback p s.activity) (energyDeficit p s.energy) := by grind
  have hRestPos : 0 < restEnergyRecovery p s := by
    simp only [restEnergyRecovery]; exact Rat.mul_pos hp.rest_pos hMinPos
  have hHighZero : highExcess p s.activity = 0 := by simp only [highExcess]; grind
  have hDemExZero : demandExcess p s.demand = 0 := by simp only [demandExcess, hNoDemand]; grind
  have hDemZero : nextDemand p s {} = 0 := by
    simp only [nextDemand, hNoDemand]
    have hnot : ¬(0 < (0 : Rat) ∨ p.disruptionThreshold < s.pullbackTendency) := by grind
    simp only [hnot, ↓reduceIte]; grind
  refine ⟨hRestPos, ?_, ?_⟩
  · simp only [step, hHighZero, hDemExZero]; grind
  · simp only [step, hDemZero]

/-- Theorem 8 (Continuous Function = AVOIDANCE Under Unresolved Demand — Feeds Into Spiral!):
    At ANY stepped-back activity level (`s.activity < p.usualActivity`), when energy is intact
    (`p.usualEnergy ≤ s.energy`), `0 < demand ≤ demandTolerance`, and demand cost outweighs pullback comfort:
      • `restEnergyRecovery = 0` (zero energy need filled!),
      • `demand` stays unresolved / grows (`s.demand ≤ after.demand`),
      • `pullbackTendency` strictly increases from 0 (negative reinforcement!),
      • `valence` drops strictly below `usualValence`, AND
      • next-step `targetActivity` drops STRICTLY LOWER — driving the downward spiral on its own! -/
theorem continuous_pullback_functions_as_avoidance
    (p : Person) (hp : ValidPerson p) (s : State) (q : ActivityQuality)
    (hPulledBack : s.activity < p.usualActivity)
    (hNotDepleted : p.usualEnergy ≤ s.energy)
    (hDemand : 0 < s.demand)
    (hBelowTol : s.demand ≤ p.demandTolerance)
    (hAtUsualVal : s.valence = p.usualValence)
    (hAtUsualAnh : s.anhedonia = p.usualAnhedonia)
    (hZeroHabit : s.pullbackTendency = 0)
    (hCostExceedsComfort :
      p.pleasureWeight * pullbackRelief p s.activity <
        p.demandPenalty * (s.demand + p.demandGrowth * pullback p s.activity)) :
    let after := step p s q
    restEnergyRecovery p s = 0 ∧
    s.demand ≤ after.demand ∧
    0 < after.pullbackTendency ∧
    after.valence < p.usualValence ∧
    targetActivity p after < targetActivity p s := by
  intro after
  have hband := hp.band_nonneg
  have hg := hp.growth_nonneg
  have hanhed := hp.anhed_nonneg
  have hPbPos : 0 < pullback p s.activity := by simp only [pullback]; grind
  have hEngDefZero : energyDeficit p s.energy = 0 := by simp only [energyDeficit]; grind
  have hRestZero : restEnergyRecovery p s = 0 := by
    simp only [restEnergyRecovery, hEngDefZero]
    have hm : min (pullback p s.activity) 0 = 0 := by grind
    rw [hm]; grind
  have hDemGrowthNonneg : 0 ≤ p.demandGrowth * pullback p s.activity :=
    Rat.mul_nonneg hg (by grind)
  have hDemExZero : demandExcess p s.demand = 0 := by simp only [demandExcess]; grind
  have hActive : 0 < s.demand ∨ p.disruptionThreshold < s.pullbackTendency := Or.inl hDemand
  have hNextDem : nextDemand p s {} = s.demand + p.demandGrowth * pullback p s.activity := by
    simp only [nextDemand, hActive, ↓reduceIte, hDemExZero]
    have h0 : max 0 (0 : Rat) = 0 := by grind
    rw [h0]; grind
  have hRelPos : 0 < pullbackRelief p s.activity := by
    simp only [pullbackRelief]; exact Rat.mul_pos hp.comfort_pos hPbPos
  have hEffRel : effectivePullbackRelief p s = pullbackRelief p s.activity := by
    simp only [effectivePullbackRelief, hZeroHabit]
    have hm : max 0 (0 : Rat) = 0 := by grind
    rw [hm]; grind
  have hHabitPos : 0 < after.pullbackTendency := by
    have hr := Rat.mul_pos hp.reinf_rate_pos hRelPos
    simp only [after, step, hZeroHabit]; grind
  have hDefNonneg : 0 ≤ p.valenceFromDeficit * reinforcementDeficit p s q :=
    Rat.mul_nonneg (by grind [hp.val_def_pos]) (by simp only [reinforcementDeficit]; grind)
  have hHighZero : highExcess p s.activity = 0 := by simp only [highExcess]; grind
  have hMoodZero : moodCarryoverBonus p s = 0 := by
    by_cases h : 0 < s.activity
    · simp only [moodCarryoverBonus, hAtUsualVal, h, ↓reduceIte]; grind
    · simp only [moodCarryoverBonus, h, ↓reduceIte]
  have hValLt : after.valence < p.usualValence := by
    simp only [after, step, moveHalf, targetValence, hAtUsualVal, hEffRel, hMoodZero, hHighZero, hNextDem]
    grind
  have hAnhGe : p.usualAnhedonia ≤ after.anhedonia := by
    have hnonneg : 0 ≤ p.anhedoniaFromDeficit * reinforcementDeficit p s q :=
      Rat.mul_nonneg (by grind [hp.anhed_def_pos]) (by simp only [reinforcementDeficit]; grind)
    simp only [after, step, moveHalf, targetAnhedonia, hAtUsualAnh]; grind
  have hEffEq : after.startingEffort = s.startingEffort := by
    simp only [after, step, updateRoutine]
  have hTargetLt : targetActivity p after < targetActivity p s := by
    have hAvoidPos : 0 < p.avoidanceDrag * after.pullbackTendency :=
      Rat.mul_pos hp.avoid_drag_pos hHabitPos
    have hValPos : 0 < p.valenceToActivity * (p.usualValence - after.valence) :=
      Rat.mul_pos hp.val_act_pos (by grind)
    have hEngNonneg : 0 ≤ p.energyToActivity * energyDeficit p after.energy :=
      Rat.mul_nonneg (by grind [hp.eng_act_pos]) (by simp only [energyDeficit]; grind)
    have hAnhNonneg : 0 ≤ p.anhedoniaToActivity * (after.anhedonia - p.usualAnhedonia) :=
      Rat.mul_nonneg (by grind [hp.anhed_act_pos]) (by grind)
    simp only [targetActivity, valenceDeficit, anhedoniaExcess, routineBenefit,
      hEffEq, hAtUsualVal, hAtUsualAnh, hZeroHabit, hEngDefZero]
    have hv1 : max 0 (p.usualValence - p.usualValence) = 0 := by grind
    have hv2 : max 0 (p.usualValence - after.valence) = p.usualValence - after.valence := by grind
    have ha1 : max 0 (p.usualAnhedonia - p.usualAnhedonia) = 0 := by grind
    have ha2 : max 0 (after.anhedonia - p.usualAnhedonia) = after.anhedonia - p.usualAnhedonia := by grind
    rw [hv1, hv2, ha1, ha2]; grind
  refine ⟨hRestZero, ?_, hHabitPos, hValLt, hTargetLt⟩
  simp only [after, step, hNextDem]; grind

/-- Theorem 9 (CROSS-LAYER — Routine Directly Lifts Activity Inside the Unified Loop):
    Holding all other state variables identical, lower `startingEffort` strictly raises
    `targetActivity` and next-step `activity` (when above 0). -/
theorem routine_lifts_activity_in_spiral
    (p : Person) (hp : ValidPerson p) (s_new s_routine : State) (q : ActivityQuality)
    (hSameAct : s_routine.activity = s_new.activity)
    (hSameVal : s_routine.valence = s_new.valence)
    (hSameEng : s_routine.energy = s_new.energy)
    (hSameAnh : s_routine.anhedonia = s_new.anhedonia)
    (hSameHabit : s_routine.pullbackTendency = s_new.pullbackTendency)
    (hLowerEffort : s_routine.startingEffort < s_new.startingEffort)
    (hNotFloored : 0 < moveHalf s_routine.activity (targetActivity p s_routine)) :
    targetActivity p s_new < targetActivity p s_routine ∧
    (step p s_new q).activity < (step p s_routine q).activity := by
  have hBenLt : routineBenefit p s_new < routineBenefit p s_routine := by
    simp only [routineBenefit]; grind
  have hLiftLt := rat_mul_lt_mul_left hp.routine_lift_pos hBenLt
  have hTargLt : targetActivity p s_new < targetActivity p s_routine := by
    simp only [targetActivity, hSameVal, hSameEng, hSameAnh, hSameHabit]; grind
  refine ⟨hTargLt, ?_⟩
  simp only [step, moveHalf, hSameAct] at hNotFloored ⊢
  grind

/-- Theorem 10 (Establishing vs. Maintaining Routine): More prior repetitions mean strictly
    slower effort decay on a missed step. -/
theorem established_routine_decays_slower
    (p : Person) (hp : ValidPerson p) (s₁ s₂ : State) (q : ActivityQuality)
    (hSameEff : s₁.startingEffort = s₂.startingEffort)
    (hMoreReps : s₁.repetitions < s₂.repetitions)
    (hBelowCap : p.decayRate / (1 + (s₂.repetitions : Rat)) < p.baselineEffort - s₂.startingEffort) :
    (step p s₂ q { routine := .missed }).startingEffort <
    (step p s₁ q { routine := .missed }).startingEffort := by
  have hnat1 := natCast_nonneg s₁.repetitions
  have hcast := natCast_lt hMoreReps
  have hden1 : 0 < (1 : Rat) + (s₁.repetitions : Rat) := by grind
  have hdenLt : (1 : Rat) + (s₁.repetitions : Rat) < 1 + (s₂.repetitions : Rat) := by grind
  have hDecayLt := rat_div_lt_div_of_pos_left hp.decay_pos hden1 hdenLt
  simp only [step, updateRoutine, missedEffortIncrease, hSameEff]
  grind

/-- Theorem 11 (Chronic Avoidance Triggers Life Disruption):
    Even when a person starts with `demand = 0`, once habitual avoidance crosses their
    personal `disruptionThreshold` and they remain pulled back (with `demandGrowth > 0`),
    real-life `demand` strictly begins to accumulate (`0 < after.demand`). -/
theorem chronic_avoidance_triggers_disruption
    (p : Person) (hp : ValidPerson p) (s : State) (q : ActivityQuality)
    (hNoDemand : s.demand = 0)
    (hChronic : p.disruptionThreshold < s.pullbackTendency)
    (hPulledBack : s.activity < p.usualActivity)
    (hPosGrowth : 0 < p.demandGrowth) :
    0 < (step p s q).demand := by
  have hdt := hp.dem_tol_nonneg
  have hDemExZero : demandExcess p s.demand = 0 := by simp only [demandExcess, hNoDemand]; grind
  have hActive : 0 < s.demand ∨ p.disruptionThreshold < s.pullbackTendency := Or.inr hChronic
  have hPbPos : 0 < pullback p s.activity := by simp only [pullback]; grind
  have hGrowthPos : 0 < p.demandGrowth * pullback p s.activity := Rat.mul_pos hPosGrowth hPbPos
  simp only [step, nextDemand, hActive, ↓reduceIte, hDemExZero]
  rw [hNoDemand]
  grind

/-- Theorem 12 (Demand Past Personal Homeostasis Triggers a Strain & Energy Crash):
    When `demand` crosses a person's individual `demandTolerance` (with NO arbitrary cap),
    the excess spills directly into `strain`, strictly raising `strain` compared to an
    otherwise identical state within tolerance — and higher `strain` strictly drags down
    next-step `energy`. -/
theorem demand_overload_triggers_strain_crash
    (p : Person) (hp : ValidPerson p) (s_ok s_over : State) (q : ActivityQuality)
    (hStrainNonneg : 0 ≤ s_ok.strain)
    (hSameAct : s_over.activity = s_ok.activity)
    (hSameStrain : s_over.strain = s_ok.strain)
    (hWithinTol : s_ok.demand ≤ p.demandTolerance)
    (hOverTol : p.demandTolerance < s_over.demand) :
    let okAfter   := step p s_ok q
    let overAfter := step p s_over q
    okAfter.strain < overAfter.strain ∧
    (step p { s_over with strain := overAfter.strain } q).energy <
    (step p { s_over with strain := okAfter.strain } q).energy := by
  intro okAfter overAfter
  have hOkEx : demandExcess p s_ok.demand = 0 := by simp only [demandExcess]; grind
  have hOverExPos : 0 < demandExcess p s_over.demand := by simp only [demandExcess]; grind
  have hHighNonneg : 0 ≤ highExcess p s_ok.activity := by simp only [highExcess]; grind
  have hStrainLt : okAfter.strain < overAfter.strain := by
    simp only [okAfter, overAfter, step, hSameAct, hSameStrain, hOkEx]
    grind
  have hFatigueLt : p.fatigueFromStrain * okAfter.strain < p.fatigueFromStrain * overAfter.strain :=
    rat_mul_lt_mul_left hp.fatigue_pos hStrainLt
  refine ⟨hStrainLt, ?_⟩
  simp only [step, moveHalf, targetEnergy, reinforcementDeficit, totalReinforcement,
    highExcess, restEnergyRecovery, pullback, energyDeficit]
  grind

/-- Theorem 13 (No Infinite Runaway — Even With Completely Unbounded Demand):
    Even though external shocks can push `demand` arbitrarily high (NO artificial cap),
    under autonomous evolution (`ev = {}`), for ALL `steps : Nat`, `activity`, `demand`,
    `pullbackTendency`, and `strain` all remain strictly bounded forever by constants
    determined solely by the person's own homeostasis and initial state. -/
theorem unbounded_demand_never_explodes
    (p : Person) (hp : ValidPerson p) (initial : State) (hInit : ValidState p initial)
    (q : ActivityQuality) (steps : Nat) :
    let actBound := max initial.activity (p.usualActivity + p.routineLift * (p.baselineEffort - p.minEffort))
    let demBound := max initial.demand (p.demandTolerance + 2 * p.demandGrowth * p.usualActivity)
    let habBound := max initial.pullbackTendency (2 * p.reinforceRate * p.pullbackComfort * p.usualActivity)
    let strBound := max initial.strain
      (2 * (max 0 (actBound - (p.usualActivity + p.comfortBand)) + max 0 (demBound - p.demandTolerance)))
    let st := run p q initial steps
    ValidState p st ∧
    st.activity ≤ actBound ∧
    st.demand ≤ demBound ∧
    st.pullbackTendency ≤ habBound ∧
    st.strain ≤ strBound := by
  intro actBound demBound habBound strBound
  induction steps with
  | zero =>
    refine ⟨hInit, ?_, ?_, ?_, ?_⟩ <;> simp only [run, actBound, demBound, habBound, strBound] <;> grind
  | succ n ih =>
    rcases ih with ⟨hVal, hAct, hDem, hHab, hStr⟩
    let s := run p q initial n
    have hNextVal : ValidState p (step p s q) := step_preserves_valid_state p hp s hVal q {}
    have hActNonneg : 0 ≤ s.activity := hVal.act_nonneg
    have hDemNonneg : 0 ≤ s.demand := hVal.demand_nonneg
    have hHabNonneg : 0 ≤ s.pullbackTendency := hVal.pullback_nonneg
    have hStrNonneg : 0 ≤ s.strain := hVal.strain_nonneg
    have hEffGe : p.minEffort ≤ s.startingEffort := hVal.eff_ge_min
    have hRoutNonneg : 0 ≤ p.routineLift * (p.baselineEffort - p.minEffort) :=
      Rat.mul_nonneg (by grind [hp.routine_lift_pos]) (by grind [hp.min_lt_base_eff])
    have hActBoundNonneg : 0 ≤ actBound := by
      simp only [actBound]; have ha := hp.act_pos; grind
    have hTargActLe : targetActivity p s ≤ actBound := by
      have hv : 0 ≤ p.valenceToActivity * valenceDeficit p s.valence :=
        Rat.mul_nonneg (by grind [hp.val_act_pos]) (by simp only [valenceDeficit]; grind)
      have he : 0 ≤ p.energyToActivity * energyDeficit p s.energy :=
        Rat.mul_nonneg (by grind [hp.eng_act_pos]) (by simp only [energyDeficit]; grind)
      have ha : 0 ≤ p.anhedoniaToActivity * anhedoniaExcess p s.anhedonia :=
        Rat.mul_nonneg (by grind [hp.anhed_act_pos]) (by simp only [anhedoniaExcess]; grind)
      have hpbt : 0 ≤ p.avoidanceDrag * s.pullbackTendency :=
        Rat.mul_nonneg (by grind [hp.avoid_drag_pos]) hHabNonneg
      have hr : p.routineLift * routineBenefit p s ≤ p.routineLift * (p.baselineEffort - p.minEffort) := by
        simp only [routineBenefit]
        have hdiff : 0 ≤ p.routineLift * (s.startingEffort - p.minEffort) :=
          Rat.mul_nonneg (by grind [hp.routine_lift_pos]) (by grind)
        grind
      simp only [targetActivity, actBound]; grind
    have hNextAct : (step p s q).activity ≤ actBound := by
      simp only [step, moveHalf]; grind
    have hPbLe : pullback p s.activity ≤ p.usualActivity := by
      have hu := hp.act_pos
      simp only [pullback]; grind
    have hGrowthLe : p.demandGrowth * pullback p s.activity ≤ p.demandGrowth * p.usualActivity := by
      have hdiff : 0 ≤ p.demandGrowth * (p.usualActivity - pullback p s.activity) :=
        Rat.mul_nonneg hp.growth_nonneg (by grind)
      grind
    have hDemBoundNonneg : 0 ≤ demBound := by
      have hdt := hp.dem_tol_nonneg
      have hgu : 0 ≤ p.demandGrowth * p.usualActivity := Rat.mul_nonneg hp.growth_nonneg (by grind [hp.act_pos])
      simp only [demBound]; grind
    have hNextDem : (step p s q).demand ≤ demBound := by
      simp only [step, nextDemand]
      split
      · simp only [demandExcess, demBound] at hDem ⊢
        grind
      · grind
    have hRelLe : pullbackRelief p s.activity ≤ p.pullbackComfort * p.usualActivity := by
      simp only [pullbackRelief]
      have hdiff : 0 ≤ p.pullbackComfort * (p.usualActivity - pullback p s.activity) :=
        Rat.mul_nonneg (by grind [hp.comfort_pos]) (by grind)
      grind
    have hReinfRelLe : p.reinforceRate * pullbackRelief p s.activity ≤
        p.reinforceRate * (p.pullbackComfort * p.usualActivity) := by
      have hdiff : 0 ≤ p.reinforceRate * (p.pullbackComfort * p.usualActivity - pullbackRelief p s.activity) :=
        Rat.mul_nonneg (by grind [hp.reinf_rate_pos]) (by grind)
      grind
    have hHabBoundNonneg : 0 ≤ habBound := by
      have h1 : 0 ≤ p.reinforceRate * p.pullbackComfort :=
        Rat.mul_nonneg (by grind [hp.reinf_rate_pos]) (by grind [hp.comfort_pos])
      have h2 : 0 ≤ (p.reinforceRate * p.pullbackComfort) * p.usualActivity :=
        Rat.mul_nonneg h1 (by grind [hp.act_pos])
      simp only [habBound]; grind
    have hNextHab : (step p s q).pullbackTendency ≤ habBound := by
      simp only [step, habBound] at hHab ⊢
      grind
    have hHighLe : highExcess p s.activity ≤ max 0 (actBound - (p.usualActivity + p.comfortBand)) := by
      simp only [highExcess]; grind
    have hDemExLe : demandExcess p s.demand ≤ max 0 (demBound - p.demandTolerance) := by
      simp only [demandExcess]; grind
    have hStrBoundNonneg : 0 ≤ strBound := by
      simp only [strBound]; grind
    have hNextStr : (step p s q).strain ≤ strBound := by
      simp only [step, strBound] at hStr ⊢
      grind
    exact ⟨hNextVal, hNextAct, hNextDem, hNextHab, hNextStr⟩

/-- Theorem 14 (Classic BA Mood Spillover Into Immediate Later Activity):
    When a person enters a subsequent active step (`0 < s.activity`) with lifted mood
    (`p.usualValence < s.valence`):
      1. Mood carryover strictly lifts the next activity's mood state compared to a model
         without carryover (`moodCarryover = 0`), for ANY subsequent activity `q`.
      2. Higher prior lifted mood (`p.usualValence < s₁.valence < s₂.valence`, holding all
         other state variables equal) strictly raises the immediate later activity's mood state. -/
theorem mood_carryover_lifts_later_activity_mood
    (p : Person) (hp : ValidPerson p) (s₁ s₂ : State) (q : ActivityQuality)
    (hActive : 0 < s₁.activity)
    (hLifted : p.usualValence < s₁.valence)
    (hHigherMood : s₁.valence < s₂.valence)
    (hSameAct : s₂.activity = s₁.activity)
    (hSameAnh : s₂.anhedonia = s₁.anhedonia)
    (hSameDem : s₂.demand = s₁.demand)
    (hSameHab : s₂.pullbackTendency = s₁.pullbackTendency) :
    let pNoCarry : Person := { p with moodCarryover := 0 }
    (step pNoCarry s₁ q).valence < (step p s₁ q).valence ∧
    (step p s₁ q).valence < (step p s₂ q).valence := by
  intro pNoCarry
  have hCarryPos : 0 < moodCarryoverBonus p s₁ := by
    simp only [moodCarryoverBonus, hActive, ↓reduceIte]
    have hdiff : 0 < max 0 (s₁.valence - p.usualValence) := by grind
    exact Rat.mul_pos hp.carryover_pos hdiff
  have hNoCarryZero : moodCarryoverBonus pNoCarry s₁ = 0 := by
    simp only [moodCarryoverBonus, pNoCarry, hActive, ↓reduceIte]; grind
  have hCarryLt : moodCarryoverBonus p s₁ < moodCarryoverBonus p s₂ := by
    have hAct2 : 0 < s₂.activity := by grind
    simp only [moodCarryoverBonus, hActive, hAct2, ↓reduceIte]
    have hlt : max 0 (s₁.valence - p.usualValence) < max 0 (s₂.valence - p.usualValence) := by grind
    exact rat_mul_lt_mul_left hp.carryover_pos hlt
  refine ⟨?_, ?_⟩
  · simp only [step, moveHalf, targetValence]
    rw [hNoCarryZero]
    simp only [effectivePullbackRelief, pullbackRelief, pullback,
      reinforcementDeficit, totalReinforcement, unitReinforcement, highExcess, nextDemand,
      demandExcess, pNoCarry]
    grind
  · simp only [step, moveHalf, targetValence, effectivePullbackRelief, pullbackRelief, pullback,
      reinforcementDeficit, totalReinforcement, unitReinforcement, highExcess, nextDemand,
      demandExcess, hSameAct, hSameAnh, hSameDem, hSameHab]
    grind

end BAModel
