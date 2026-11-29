/-
  BARoutine.lean — Layer 3: Routine, Starting Effort, and Maintenance

  Key clinical ideas formalized in exact rationals (`Rat`), purely behavioral (no cognitive beliefs):
    • Repeated practice lowers `startingEffort` toward a personal minimum (`minEffort`),
      making initiation easier EVEN WHEN an activity's reinforcement value never changes.
    • A recorded gap (`missed`) lets effort drift back toward `baselineEffort`,
      but a longer practice history (`repetitions`) slows that decay
      (establishing a routine takes more work than maintaining one).
    • Missing data (`unobserved`) is strictly distinct from a recorded gap (`missed`)
      and never penalizes effort or repetitions.
    • Lower starting effort directly widens the margin to choose engagement over a
      pleasant pause/avoidance (`BAFunction`).
-/

import BAFunction

namespace BARoutine

open BACore BAFunction

/-- Observation of a comparable activity in a given time step.
    Algebraic type prevents confusing missing data with a missed attempt. -/
inductive RoutineEvent where
  | practiced   -- completed a comparable activity
  | missed      -- recorded gap / skipped attempt
  | unobserved  -- no observation recorded (missing data)
  deriving Repr, BEq

/-- Person-specific effort bounds and learning/decay rates. -/
structure RoutinePerson where
  baselineEffort : Rat  -- starting effort for an unpracticed activity
  minEffort      : Rat  -- lowest effort floor even when fully habitual (≥ 0)
  practiceRate   : Rat  -- fraction of remaining effort reduced per practiced step (0 < rate ≤ 1)
  decayRate      : Rat  -- base effort regained after a missed step with 0 prior reps (> 0)
  deriving Repr, BEq

structure ValidRoutinePerson (p : RoutinePerson) : Prop where
  min_nonneg       : 0 ≤ p.minEffort
  min_lt_baseline  : p.minEffort < p.baselineEffort
  practice_pos     : 0 < p.practiceRate
  practice_le_one  : p.practiceRate ≤ 1
  decay_pos        : 0 < p.decayRate

/-- Routine state: current initiation effort and accumulated practice count. -/
structure RoutineState where
  startingEffort : Rat
  repetitions    : Nat
  deriving Repr, BEq

/-- Initial state before any routine has been built. -/
def freshRoutine (p : RoutinePerson) : RoutineState :=
  { startingEffort := p.baselineEffort, repetitions := 0 }

/-- Effort lost (regained toward baseline) on a missed week.
    Dividing by `(1 + repetitions)` means an established routine decays strictly slower. -/
def missedEffortIncrease (p : RoutinePerson) (s : RoutineState) : Rat :=
  min (p.baselineEffort - s.startingEffort)
      (p.decayRate / (1 + (s.repetitions : Rat)))

/-- One time-step routine update. -/
def step (p : RoutinePerson) (s : RoutineState) (event : RoutineEvent) : RoutineState :=
  match event with
  | .practiced =>
    { startingEffort := s.startingEffort - p.practiceRate * (s.startingEffort - p.minEffort)
      repetitions    := s.repetitions + 1 }
  | .missed =>
    { startingEffort := s.startingEffort + missedEffortIncrease p s
      repetitions    := s.repetitions }
  | .unobserved => s

/-- Run a sequence of time-step routine events. -/
def run (p : RoutinePerson) (initial : RoutineState) : List RoutineEvent → RoutineState
  | []       => initial
  | e :: es  => run p (step p initial e) es

/-- Net behavioral drive to initiate an activity: its reinforcement value minus starting effort.
    Higher margin = easier to initiate (purely operant/behavioral, no cognitive expectations). -/
def initiationMargin (reinforcementValue : Rat) (s : RoutineState) : Rat :=
  reinforcementValue - s.startingEffort

/-- Net advantage of engaging over stepping back into a pleasant pause (`BAFunction`). -/
def engageVsPauseMargin (p : ContextPerson) (activityQuality : ActivityQuality)
    (comfort : Rat) (s : RoutineState) : Rat :=
  (qualityValenceGain p activityQuality - s.startingEffort) - p.pleasureWeight * comfort

/-! ### Helper exact-rational lemmas -/

private theorem natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by grind

private theorem natCast_lt {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  induction h with
  | refl =>
    have hsucc : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := Rat.natCast_add m 1
    rw [hsucc]; grind
  | @step k _ ih =>
    have hsucc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := Rat.natCast_add k 1
    rw [hsucc]; grind

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hmul : 0 < a * b⁻¹ := Rat.mul_pos ha hinv
  have heq : a / b = a * b⁻¹ := Rat.div_def a b
  rw [heq]; exact hmul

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

/-! ### Core Routine Theorems -/

/-- Theorem 1 (Data Hygiene): An unobserved week NEVER changes starting effort or repetitions. -/
theorem unobserved_preserves_routine (p : RoutinePerson) (s : RoutineState) :
    step p s .unobserved = s := rfl

/-- Theorem 2 (Effort Stays Naturally Bounded): For ANY sequence of practiced, missed, and
    unobserved weeks, starting effort always stays within `[minEffort, baselineEffort]`. -/
theorem step_preserves_effort_bounds (p : RoutinePerson) (hp : ValidRoutinePerson p)
    (s : RoutineState) (e : RoutineEvent)
    (hLow : p.minEffort ≤ s.startingEffort)
    (hHigh : s.startingEffort ≤ p.baselineEffort) :
    p.minEffort ≤ (step p s e).startingEffort ∧
    (step p s e).startingEffort ≤ p.baselineEffort := by
  cases e with
  | unobserved =>
    exact ⟨hLow, hHigh⟩
  | practiced =>
    simp only [step]
    have h1 : 0 ≤ p.practiceRate * (s.startingEffort - p.minEffort) :=
      Rat.mul_nonneg (by grind [hp.practice_pos]) (by grind)
    have h2 : 0 ≤ (1 - p.practiceRate) * (s.startingEffort - p.minEffort) :=
      Rat.mul_nonneg (by grind [hp.practice_le_one]) (by grind)
    refine ⟨?_, ?_⟩ <;> grind
  | missed =>
    simp only [step, missedEffortIncrease]
    have hden : 0 < (1 : Rat) + (s.repetitions : Rat) := by
      have hnat : (0 : Rat) ≤ (s.repetitions : Rat) := natCast_nonneg s.repetitions
      grind
    have hdiv : 0 < p.decayRate / (1 + (s.repetitions : Rat)) := rat_div_pos hp.decay_pos hden
    refine ⟨?_, ?_⟩ <;> grind

theorem run_preserves_effort_bounds (p : RoutinePerson) (hp : ValidRoutinePerson p)
    (events : List RoutineEvent) (s : RoutineState)
    (hLow : p.minEffort ≤ s.startingEffort)
    (hHigh : s.startingEffort ≤ p.baselineEffort) :
    p.minEffort ≤ (run p s events).startingEffort ∧
    (run p s events).startingEffort ≤ p.baselineEffort := by
  induction events generalizing s with
  | nil => exact ⟨hLow, hHigh⟩
  | cons e es ih =>
    have hstep := step_preserves_effort_bounds p hp s e hLow hHigh
    exact ih (step p s e) hstep.1 hstep.2

/-- Theorem 3 (Practice Lowers Effort & Raises Initiation Margin Without Changing Reinforcement):
    Whenever current effort is above `minEffort`, practicing strictly lowers `startingEffort`
    and strictly increases `initiationMargin` for ANY fixed `reinforcementValue`. -/
theorem practice_lowers_effort_and_raises_margin
    (p : RoutinePerson) (hp : ValidRoutinePerson p) (s : RoutineState) (reinforcementValue : Rat)
    (hAboveMin : p.minEffort < s.startingEffort) :
    let after := step p s .practiced
    after.startingEffort < s.startingEffort ∧
    initiationMargin reinforcementValue s < initiationMargin reinforcementValue after := by
  intro after
  have hdrop : 0 < p.practiceRate * (s.startingEffort - p.minEffort) :=
    Rat.mul_pos hp.practice_pos (by grind)
  simp only [after, step, initiationMargin]
  refine ⟨?_, ?_⟩ <;> grind

/-- Theorem 4 (Establishing vs. Maintaining — Established Routines Decay Strictly Slower):
    Given two states with the EXACT SAME current `startingEffort`, if one has strictly more
    prior repetitions (`s₁.repetitions < s₂.repetitions`) and neither hits the baseline cap,
    then missing a week costs the established routine STRICTLY LESS effort than the newer one. -/
theorem established_routine_decays_slower
    (p : RoutinePerson) (hp : ValidRoutinePerson p) (s₁ s₂ : RoutineState)
    (hSameEffort : s₁.startingEffort = s₂.startingEffort)
    (hMoreReps : s₁.repetitions < s₂.repetitions)
    (hBelowCap : p.decayRate / (1 + (s₂.repetitions : Rat)) < p.baselineEffort - s₂.startingEffort) :
    (step p s₂ .missed).startingEffort < (step p s₁ .missed).startingEffort := by
  have hnat1 : (0 : Rat) ≤ (s₁.repetitions : Rat) := natCast_nonneg s₁.repetitions
  have hcast : (s₁.repetitions : Rat) < (s₂.repetitions : Rat) := natCast_lt hMoreReps
  have hden1 : 0 < (1 : Rat) + (s₁.repetitions : Rat) := by grind
  have hdenLt : (1 : Rat) + (s₁.repetitions : Rat) < 1 + (s₂.repetitions : Rat) := by grind
  have hDecayLt : p.decayRate / (1 + (s₂.repetitions : Rat)) <
                  p.decayRate / (1 + (s₁.repetitions : Rat)) :=
    rat_div_lt_div_of_pos_left hp.decay_pos hden1 hdenLt
  simp only [step, missedEffortIncrease, hSameEffort]
  grind

/-- Theorem 5 (Routine Unlocks Action Without Higher Reinforcement):
    Even if an activity's fixed `reinforcementValue` is TOO LOW to overcome `baselineEffort`
    (so an unpracticed person wouldn't initiate: `initiationMargin < 0`), once routine has
    lowered `startingEffort < reinforcementValue`, initiation becomes positive (`0 < initiationMargin`)
    with ZERO change in reinforcement or pleasure! -/
theorem routine_unlocks_low_reinforcement_action
    (p : RoutinePerson) (s : RoutineState) (reinforcementValue : Rat)
    (hTooHardInitially : reinforcementValue < p.baselineEffort)
    (hRoutineBuilt : s.startingEffort < reinforcementValue) :
    initiationMargin reinforcementValue (freshRoutine p) < 0 ∧
    0 < initiationMargin reinforcementValue s := by
  simp only [initiationMargin, freshRoutine]
  refine ⟨?_, ?_⟩ <;> grind

/-- Theorem 6 (Routine Directly Counters Avoidance / Pause Temptation):
    Facing the EXACT SAME activity quality and the EXACT SAME pleasant pause temptation
    (`BAFunction`), a person with lower `startingEffort` from an established routine has a
    strictly larger net advantage for choosing `engage` over `pause`. -/
theorem routine_buffers_against_pause_temptation
    (cp : ContextPerson) (q : ActivityQuality) (comfort : Rat)
    (s_new s_routine : RoutineState)
    (hLowerEffort : s_routine.startingEffort < s_new.startingEffort) :
    engageVsPauseMargin cp q comfort s_new < engageVsPauseMargin cp q comfort s_routine := by
  simp only [engageVsPauseMargin]
  grind

end BARoutine
