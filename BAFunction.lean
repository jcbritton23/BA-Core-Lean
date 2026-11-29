/-
  BAFunction.lean — Layer 2: Functional Contextualism (Rest vs. Avoidance)

  Key idea (no separate "avoidance button" and no duplicate "relief" variable):
    • Stepping back (`Choice.pause`) and engaging (`Choice.engage`) are evaluated
      through the SAME `BACore.ActivityQuality` (`pleasantness`, `valued`, `mastery`).
    • Stepping back carries immediate `pleasantness > 0` (comfort / relief from effort),
      so the SAME pleasantness-based reinforcement rule strengthens pausing in BOTH
      contexts — negative reinforcement arises naturally!
    • Whether that identical pause functions as ADAPTIVE REST or HARMFUL AVOIDANCE
      emerges purely from the person's state:
        - Depleted energy (`energy < usualEnergy`) + no growing demand  => REST
        - Unresolved demand (`demand > 0`) + intact energy              => AVOIDANCE (TRAP)
-/

import BACore

namespace BAFunction

open BACore

/-- Two behavioral choices in a time step: step back (`pause`) or engage (`engage`).
    Notice `pause` is NOT pre-labeled as "rest" or "avoidance" — its function depends on context! -/
inductive Choice where
  | pause   (comfort : Rat)  -- stepping back: carries immediate pleasantness = comfort (> 0), valued = 0, mastery = 0
  | engage  (amount : Rat) (quality : ActivityQuality) (exertion : Rat) (demandResolved : Rat)
  deriving Repr, BEq

/-- Context-aware state: extends the core affect variables with:
      • `demand`        : unresolved stressor/problem (≥ 0)
      • `pauseTendency` : learned habit of stepping back, reinforced by immediate pleasantness -/
structure ContextState where
  energy        : Rat  -- subjective/physiological energy (unclamped; depleted when < usualEnergy)
  valence       : Rat  -- subjective mood valence (unclamped; higher = better)
  demand        : Rat  -- unresolved external stressor/demand (≥ 0)
  pauseTendency : Rat  -- learned tendency to step back (reinforced by immediate pleasantness)
  deriving Repr, BEq

/-- Parameters for how rest, demand, and immediate pleasantness operate. -/
structure ContextPerson where
  usualEnergy       : Rat  -- personal energy baseline
  usualValence      : Rat  -- personal valence baseline
  restRecoveryRate  : Rat  -- how much stepping back restores depleted energy (0 < rate ≤ 1)
  demandPenalty     : Rat  -- how strongly unresolved demand lowers valence (> 0)
  demandGrowth      : Rat  -- how much an unaddressed demand grows when avoided (≥ 0)
  reinforceRate     : Rat  -- how strongly immediate pleasantness strengthens a choice (> 0)
  valuedWeight      : Rat  -- valence gain from valued engagement (> 0)
  masteryWeight     : Rat  -- valence gain from mastery engagement (> 0)
  pleasureWeight    : Rat  -- immediate valence gain from pleasantness (> 0)
  deriving Repr, BEq

structure ValidContextPerson (p : ContextPerson) : Prop where
  rest_pos      : 0 < p.restRecoveryRate
  rest_le_one   : p.restRecoveryRate ≤ 1
  demand_pos    : 0 < p.demandPenalty
  growth_nonneg : 0 ≤ p.demandGrowth
  reinf_pos     : 0 < p.reinforceRate
  valued_pos    : 0 < p.valuedWeight
  mastery_pos   : 0 < p.masteryWeight
  pleasure_pos  : 0 < p.pleasureWeight

/-- Extract the unified `BACore.ActivityQuality` of any choice.
    Crucially, `pause comfort` uses the EXACT SAME `pleasantness` field as any other activity! -/
def choiceQuality : Choice → ActivityQuality
  | .pause comfort      => ⟨comfort, 0, 0⟩
  | .engage _ q _ _     => q

/-- Helper: positive energy recovery happens ONLY up to `usualEnergy` (fills a real need).
    If energy is already at or above `usualEnergy`, pausing gives zero extra recovery. -/
def energyRecovery (p : ContextPerson) (energy : Rat) : Rat :=
  p.restRecoveryRate * max 0 (p.usualEnergy - energy)

/-- Immediate subjective payoff from a choice's quality (pleasantness + valued + mastery). -/
def qualityValenceGain (p : ContextPerson) (q : ActivityQuality) : Rat :=
  p.pleasureWeight * q.pleasantness + p.valuedWeight * q.valued + p.masteryWeight * q.mastery

/-- One step in the functional model:
    • `pause`:
        - Immediate `pleasantness = comfort` reinforces `pauseTendency` (negative reinforcement!).
        - Restores `energy` ONLY if `energy < usualEnergy` (fills a real recovery need).
        - Leaves any existing `demand > 0` unresolved (and growing by `demandGrowth`).
        - Later `valence` reflects immediate comfort minus the ongoing `demandPenalty * newDemand`.
    • `engage`:
        - Costs temporary `exertion` from `energy`.
        - Reduces `demand` by `demandResolved` (floored at 0).
        - Delivers `qualityValenceGain` (pleasantness + valued + mastery) minus remaining demand penalty. -/
def step (p : ContextPerson) (s : ContextState) (c : Choice) : ContextState :=
  let q := choiceQuality c
  match c with
  | .pause _ =>
    let newEnergy := s.energy + energyRecovery p s.energy
    let newDemand := if 0 < s.demand then s.demand + p.demandGrowth else 0
    let newValence := p.usualValence + qualityValenceGain p q - p.demandPenalty * newDemand
    let newTendency := s.pauseTendency + p.reinforceRate * q.pleasantness
    { energy := newEnergy, valence := newValence, demand := newDemand, pauseTendency := newTendency }
  | .engage _ _ exertion resolved =>
    let newEnergy := s.energy - exertion
    let newDemand := max 0 (s.demand - resolved)
    let newValence := p.usualValence + qualityValenceGain p q - p.demandPenalty * newDemand
    { energy := newEnergy, valence := newValence, demand := newDemand, pauseTendency := s.pauseTendency }

/-! ### Helper exact-rational lemma -/

private theorem rat_mul_lt_mul_left {c x y : Rat} (hc : 0 < c) (hxy : x < y) :
    c * x < c * y := by
  have h1 : 0 < y - x := by grind
  have h2 : 0 < c * (y - x) := Rat.mul_pos hc h1
  have h3 : c * (y - x) = c * y - c * x := by grind
  grind

/-! ### Core Functional Contextualism Theorems -/

/-- Theorem 1 (Negative Reinforcement Arises Naturally From Pleasantness):
    Because stepping back carries `pleasantness = comfort > 0`, the SAME pleasantness channel
    strictly strengthens `pauseTendency` in EVERY state — whether it is adaptive rest OR
    harmful avoidance! -/
theorem pause_reinforced_by_pleasantness_everywhere
    (p : ContextPerson) (hp : ValidContextPerson p) (s : ContextState) (comfort : Rat)
    (hComfort : 0 < comfort) :
    s.pauseTendency < (step p s (.pause comfort)).pauseTendency := by
  simp only [step, choiceQuality]
  have hpos : 0 < p.reinforceRate * comfort := Rat.mul_pos hp.reinf_pos hComfort
  grind

/-- Theorem 2 (Function = REST When Energy Is Depleted and No Demand Is Escalating):
    When `energy < usualEnergy` and `demand = 0`, stepping back strictly restores `energy`
    toward `usualEnergy` (without overshooting `usualEnergy`) and leaves `valence > usualValence`. -/
theorem pause_functions_as_rest_when_depleted
    (p : ContextPerson) (hp : ValidContextPerson p) (s : ContextState) (comfort : Rat)
    (hComfort : 0 < comfort)
    (hDepleted : s.energy < p.usualEnergy)
    (hNoDemand : s.demand = 0) :
    let after := step p s (.pause comfort)
    s.energy < after.energy ∧
    after.energy ≤ p.usualEnergy ∧
    p.usualValence < after.valence := by
  intro after
  have hnot : ¬(0 < (0 : Rat)) := by grind
  have hGap : 0 < p.usualEnergy - s.energy := by grind
  have hRecPos : 0 < p.restRecoveryRate * (p.usualEnergy - s.energy) :=
    Rat.mul_pos hp.rest_pos hGap
  have hRecLe : p.restRecoveryRate * (p.usualEnergy - s.energy) ≤ p.usualEnergy - s.energy := by
    have h1 : 0 ≤ (1 - p.restRecoveryRate) * (p.usualEnergy - s.energy) :=
      Rat.mul_nonneg (by grind [hp.rest_le_one]) (by grind)
    grind
  have hPleasPos : 0 < p.pleasureWeight * comfort := Rat.mul_pos hp.pleasure_pos hComfort
  simp only [after, step, choiceQuality, energyRecovery, qualityValenceGain, hNoDemand, hnot, ↓reduceIte]
  have hmax : max 0 (p.usualEnergy - s.energy) = p.usualEnergy - s.energy := by grind
  rw [hmax]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Theorem 3 (Function = AVOIDANCE When Intact Energy Meets an Unresolved Demand):
    When `energy ≥ usualEnergy` (no depletion need) and `demand > 0`, that EXACT SAME
    pleasant pause:
      1. gives ZERO energy recovery (`after.energy = s.energy`),
      2. STILL strengthens `pauseTendency` via `pleasantness` (negative reinforcement!), AND
      3. leaves `valence` strictly WORSE than an effortful, zero-pleasure valued/mastery action
         that resolves the demand — whenever the unresolved demand penalty outweighs the
         short-term comfort! -/
theorem pause_functions_as_avoidance_under_demand
    (p : ContextPerson) (hp : ValidContextPerson p) (s : ContextState)
    (comfort amount val mast exertion : Rat)
    (hComfort : 0 < comfort)
    (hNotDepleted : p.usualEnergy ≤ s.energy)
    (hDemand : 0 < s.demand)
    (hValNonneg : 0 ≤ val)
    (hMastNonneg : 0 ≤ mast)
    (hCostExceedsComfort : p.pleasureWeight * comfort < p.demandPenalty * (s.demand + p.demandGrowth)) :
    let paused  := step p s (.pause comfort)
    let engaged := step p s (.engage amount ⟨0, val, mast⟩ exertion s.demand)
    paused.energy = s.energy ∧
    s.pauseTendency < paused.pauseTendency ∧
    paused.valence < engaged.valence := by
  intro paused engaged
  have hRecZero : energyRecovery p s.energy = 0 := by
    simp only [energyRecovery]
    have hmax : max 0 (p.usualEnergy - s.energy) = 0 := by grind
    rw [hmax]; grind
  have hReinfPos : 0 < p.reinforceRate * comfort := Rat.mul_pos hp.reinf_pos hComfort
  have hDemZero : max 0 (s.demand - s.demand) = 0 := by grind
  have hValGain : 0 ≤ p.valuedWeight * val := Rat.mul_nonneg (by grind [hp.valued_pos]) hValNonneg
  have hMastGain : 0 ≤ p.masteryWeight * mast := Rat.mul_nonneg (by grind [hp.mastery_pos]) hMastNonneg
  refine ⟨?_, ?_, ?_⟩
  · simp only [paused, step, hRecZero]; grind
  · exact pause_reinforced_by_pleasantness_everywhere p hp s comfort hComfort
  · simp only [paused, engaged, step, choiceQuality, qualityValenceGain, hDemand, ↓reduceIte, hDemZero]
    grind

/-- Theorem 4 (Clean Dissociation of Energy vs. Valence):
    Comparing Rest vs. an Effortful Valued/Mastery Action on a depleted person with an active demand:
      • Pausing yields strictly HIGHER immediate `energy` than exerting effort (`engaged.energy < paused.energy`).
      • Yet when the demand + valued/mastery stakes outweigh short-term comfort, engaging yields
        strictly HIGHER `valence` (`paused.valence < engaged.valence`).
    This proves `energy` and `valence` are genuinely distinct axes, not redundant copies! -/
theorem energy_and_valence_dissociate
    (p : ContextPerson) (hp : ValidContextPerson p) (s : ContextState)
    (comfort amount val mast exertion : Rat)
    (hExertion : 0 < exertion)
    (hDemand : 0 < s.demand)
    (hStakes : p.pleasureWeight * comfort <
               p.demandPenalty * (s.demand + p.demandGrowth) +
               p.valuedWeight * val + p.masteryWeight * mast) :
    let paused  := step p s (.pause comfort)
    let engaged := step p s (.engage amount ⟨0, val, mast⟩ exertion s.demand)
    engaged.energy < paused.energy ∧
    paused.valence < engaged.valence := by
  intro paused engaged
  have hRecNonneg : 0 ≤ energyRecovery p s.energy := by
    simp only [energyRecovery]
    exact Rat.mul_nonneg (by grind [hp.rest_pos]) (by grind)
  have hDemZero : max 0 (s.demand - s.demand) = 0 := by grind
  refine ⟨?_, ?_⟩
  · simp only [paused, engaged, step]; grind
  · simp only [paused, engaged, step, choiceQuality, qualityValenceGain, hDemand, ↓reduceIte, hDemZero]
    grind

end BAFunction
