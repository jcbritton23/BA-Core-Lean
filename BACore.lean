/-
  BACore.lean — Core Behavioral Activation + Affect Circumplex + Allostatic Strain in Lean 4

  Design principles:
    • Exact rational arithmetic (`Rat`) — every theorem holds universally (`∀`).
    • Internal state uses Russell's Circumplex + Anhedonia + Allostatic Strain:
        - `valence`   : subjective pleasant–unpleasant axis (unclamped; higher = better)
        - `energy`    : subjective activation/intensity axis (unclamped; low = fatigued, high = wired/energized)
        - `anhedonia` : smooth hedonic blunting (≥ 0; scales positive pleasure by `1 / (1 + anhedonia)`)
        - `strain`    : cumulative energy debt from sustained activity above recovery capacity (≥ 0)
    • Behavior uses objective `activity` (≥ 0) paired with three distinct subjective
      qualities: `pleasantness`, `valued`, and `mastery`.
-/

namespace BACore

/-- Subjective qualities of activity (per unit of activity).
    Each can be positive (rewarding), zero (neutral), or negative (aversive/draining). -/
structure ActivityQuality where
  pleasantness : Rat
  valued       : Rat
  mastery      : Rat
  deriving Repr, BEq

/-- Person-specific homeostasis, reinforcement weights, and sensitivities. -/
structure Person where
  usualActivity           : Rat  -- personal homeostatic activity center (> 0)
  usualReinforcement      : Rat  -- personal usual reinforcement per step (> 0)
  usualValence            : Rat  -- personal baseline valence (unclamped)
  usualEnergy             : Rat  -- personal baseline energy/arousal (unclamped)
  usualAnhedonia          : Rat  -- personal baseline anhedonia (≥ 0)
  comfortBand             : Rat  -- normal activity variability / recovery buffer above usual (≥ 0)
  pleasureWeight          : Rat  -- weight on experienced pleasantness (> 0)
  valuedWeight            : Rat  -- weight on valued/meaningful activity (> 0)
  masteryWeight           : Rat  -- weight on mastery/competence (> 0)
  valenceFromDeficit      : Rat  -- how strongly lost reinforcement lowers valence (> 0)
  stressFromOveractivity  : Rat  -- how strongly excess activity lowers valence (> 0)
  energyFromDeficit       : Rat  -- how strongly lost reinforcement lowers energy (> 0)
  arousalFromOveractivity : Rat  -- acute wired/arousal boost from exceeding recovery ceiling (> 0)
  fatigueFromStrain       : Rat  -- chronic energy drain from accumulated strain (> 0)
  anhedoniaFromDeficit    : Rat  -- how strongly lost reinforcement raises anhedonia (> 0)
  valenceToActivity       : Rat  -- how strongly below-usual valence lowers activity (> 0)
  energyToActivity        : Rat  -- how strongly below-usual energy lowers activity (> 0)
  anhedoniaToActivity     : Rat  -- how strongly above-usual anhedonia lowers activity (> 0)
  deriving Repr, BEq

/-- Assumptions that make a Person clinically well-formed. -/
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
  eng_def_pos      : 0 < p.energyFromDeficit
  arousal_pos      : 0 < p.arousalFromOveractivity
  fatigue_pos      : 0 < p.fatigueFromStrain
  anhed_def_pos    : 0 < p.anhedoniaFromDeficit
  val_act_pos      : 0 < p.valenceToActivity
  eng_act_pos      : 0 < p.energyToActivity
  anhed_act_pos    : 0 < p.anhedoniaToActivity

/-- State at a single time step (timescale-agnostic: could be prompts, days, or weeks):
    objective activity (≥ 0), internal circumplex (valence, energy),
    anhedonia (≥ 0), and cumulative energy debt / strain (≥ 0). -/
structure State where
  activity  : Rat
  valence   : Rat
  energy    : Rat
  anhedonia : Rat
  strain    : Rat := 0
  deriving Repr, BEq

/-- A person's personal homeostatic baseline (with zero accumulated strain). -/
def baseline (p : Person) : State :=
  { activity  := p.usualActivity
    valence   := p.usualValence
    energy    := p.usualEnergy
    anhedonia := p.usualAnhedonia
    strain    := 0 }

/-- Smooth anhedonia blunting: positive pleasantness is attenuated by `1 / (1 + anhedonia)`
    (blunted, never an artificial dead-zero cliff). Aversive unpleasantness (`≤ 0`) is NOT erased. -/
def experiencedPleasure (anhedonia pleasantness : Rat) : Rat :=
  if 0 < pleasantness then
    pleasantness / (1 + max 0 anhedonia)
  else
    pleasantness

/-- Net subjective reinforcement per unit of activity, combining all three distinct qualities. -/
def unitReinforcement (p : Person) (anhedonia : Rat) (q : ActivityQuality) : Rat :=
  p.pleasureWeight * experiencedPleasure anhedonia q.pleasantness
    + p.valuedWeight * q.valued
    + p.masteryWeight * q.mastery

/-- Response-contingent reinforcement: objective activity multiplied by subjective quality. -/
def totalReinforcement (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  s.activity * unitReinforcement p s.anhedonia q

/-- Shortfall below the person's usual reinforcement.
    If reinforcement is negative (aversive activity), this deficit is even larger than at zero. -/
def reinforcementDeficit (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  max 0 (p.usualReinforcement - totalReinforcement p s q)

/-- Activity above the person's upper recovery ceiling (`usualActivity + comfortBand`). -/
def highExcess (p : Person) (activity : Rat) : Rat :=
  max 0 (activity - (p.usualActivity + p.comfortBand))

def valenceDeficit (p : Person) (valence : Rat) : Rat :=
  max 0 (p.usualValence - valence)

def energyDeficit (p : Person) (energy : Rat) : Rat :=
  max 0 (p.usualEnergy - energy)

def anhedoniaExcess (p : Person) (anhedonia : Rat) : Rat :=
  max 0 (anhedonia - p.usualAnhedonia)

/-- Valence target: usual valence, lowered by lost reinforcement (depression)
    or by exceeding the recovery ceiling (stress/strain). -/
def targetValence (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  p.usualValence
    - p.valenceFromDeficit * reinforcementDeficit p s q
    - p.stressFromOveractivity * highExcess p s.activity

/-- Energy/arousal target:
      - lowered by lost reinforcement (depressed/sluggish),
      - raised ACUTELY by exceeding recovery ceiling (wired/agitated),
      - drained CHRONICALLY by accumulated allostatic `strain` (burnout exhaustion). -/
def targetEnergy (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  p.usualEnergy
    - p.energyFromDeficit * reinforcementDeficit p s q
    + p.arousalFromOveractivity * highExcess p s.activity
    - p.fatigueFromStrain * s.strain

/-- Anhedonia target: raised by sustained loss of positive reinforcement. -/
def targetAnhedonia (p : Person) (s : State) (q : ActivityQuality) : Rat :=
  p.usualAnhedonia + p.anhedoniaFromDeficit * reinforcementDeficit p s q

/-- Activity target: usual activity, dragged down by low valence, low energy, and anhedonia. -/
def targetActivity (p : Person) (s : State) : Rat :=
  p.usualActivity
    - p.valenceToActivity * valenceDeficit p s.valence
    - p.energyToActivity * energyDeficit p s.energy
    - p.anhedoniaToActivity * anhedoniaExcess p s.anhedonia

/-- Cumulative energy debt: normal recovery halves existing strain each step, while activity
    past the recovery ceiling (`highExcess`) adds new strain. -/
def nextStrain (p : Person) (s : State) : Rat :=
  max 0 (s.strain / 2 + highExcess p s.activity)

/-- Move halfway from current toward target in one time step. -/
def moveHalf (current target : Rat) : Rat :=
  (current + target) / 2

/-- One time-step update (timescale-agnostic).
    Objective `activity`, `anhedonia`, and `strain` stay ≥ 0; subjective `valence` and `energy` are unclamped. -/
def step (p : Person) (s : State) (q : ActivityQuality) (activityChange : Rat := 0) : State :=
  { activity  := max 0 (moveHalf s.activity (targetActivity p s) + activityChange)
    valence   := moveHalf s.valence (targetValence p s q)
    energy    := moveHalf s.energy (targetEnergy p s q)
    anhedonia := max 0 (moveHalf s.anhedonia (targetAnhedonia p s q))
    strain    := nextStrain p s }

/-- Run the model forward for `steps` time steps under constant activity quality `q`. -/
def run (p : Person) (q : ActivityQuality) (initial : State) : Nat → State
  | 0     => initial
  | n + 1 => step p (run p q initial n) q

/-! ### Exact-rational helper lemmas -/

private theorem rat_mul_lt_mul_left {c x y : Rat} (hc : 0 < c) (hxy : x < y) :
    c * x < c * y := by
  have h1 : 0 < y - x := by grind
  have h2 : 0 < c * (y - x) := Rat.mul_pos hc h1
  have h3 : c * (y - x) = c * y - c * x := by grind
  grind

private theorem rat_mul_le_mul_left {c x y : Rat} (hc : 0 ≤ c) (hxy : x ≤ y) :
    c * x ≤ c * y := by
  have h1 : 0 ≤ y - x := by grind
  have h2 : 0 ≤ c * (y - x) := Rat.mul_nonneg hc h1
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

/-! ### Core Theorems -/

/-- Theorem 1 (Physical Floors): Objective activity and allostatic strain are always non-negative. -/
theorem activity_and_strain_always_nonneg
    (p : Person) (s : State) (q : ActivityQuality) (change : Rat) :
    0 ≤ (step p s q change).activity ∧ 0 ≤ (step p s q change).strain := by
  simp only [step, nextStrain]
  refine ⟨?_, ?_⟩ <;> grind

/-- Theorem 2 (Homeostasis): At personal baseline (strain = 0), if usual activities supply
    at least usual reinforcement, all five state variables stay at baseline forever. -/
theorem baseline_stays_fixed (p : Person) (hp : ValidPerson p) (q : ActivityQuality)
    (hUsualReinf : p.usualReinforcement ≤ totalReinforcement p (baseline p) q)
    (weeks : Nat) :
    run p q (baseline p) weeks = baseline p := by
  induction weeks with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [ih]
    simp only [step, baseline, targetActivity, targetValence, targetEnergy, targetAnhedonia,
      nextStrain, reinforcementDeficit, highExcess, valenceDeficit, energyDeficit,
      anhedoniaExcess, moveHalf]
    have hact   := hp.act_pos
    have hanhed := hp.anhed_nonneg
    have hband  := hp.band_nonneg
    have hdef : max 0 (p.usualReinforcement - totalReinforcement p (baseline p) q) = 0 := by grind
    have hhigh : max 0 (p.usualActivity - (p.usualActivity + p.comfortBand)) = 0 := by grind
    have hv    : max 0 (p.usualValence - p.usualValence) = 0 := by grind
    have he    : max 0 (p.usualEnergy - p.usualEnergy) = 0 := by grind
    have ha    : max 0 (p.usualAnhedonia - p.usualAnhedonia) = 0 := by grind
    simp only [baseline] at hdef
    rw [hdef, hhigh, hv, he, ha]
    simp only [State.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Theorem 3 (Withdrawal Cuts Off All Reinforcement): At zero activity, total reinforcement
    is zero regardless of how pleasant, valued, or mastery-building activities would be. -/
theorem withdrawal_zero_reinforcement (p : Person) (s : State) (q : ActivityQuality)
    (hZero : s.activity = 0) :
    totalReinforcement p s q = 0 := by
  simp only [totalReinforcement, hZero]
  grind

/-- Theorem 4 (Raw Unrewarding Activity Never Lifts Valence): Neutral activity (0, 0, 0)
    never improves valence over doing less—and above the comfort band, worsens it. -/
theorem neutral_activity_never_lifts_valence (p : Person) (hp : ValidPerson p) (s₁ s₂ : State)
    (hSameVal : s₁.valence = s₂.valence)
    (hMore : s₁.activity ≤ s₂.activity) :
    let neutral : ActivityQuality := ⟨0, 0, 0⟩
    (step p s₂ neutral).valence ≤ (step p s₁ neutral).valence := by
  intro neutral
  have hUnit : ∀ a, unitReinforcement p a neutral = 0 := by
    intro a
    simp only [unitReinforcement, experiencedPleasure, neutral]
    have hnot : ¬(0 < (0 : Rat)) := by grind
    simp only [hnot, ↓reduceIte]
    grind
  have h1 : totalReinforcement p s₁ neutral = 0 := by simp only [totalReinforcement, hUnit]; grind
  have h2 : totalReinforcement p s₂ neutral = 0 := by simp only [totalReinforcement, hUnit]; grind
  have hStress : p.stressFromOveractivity * max 0 (s₁.activity - (p.usualActivity + p.comfortBand)) ≤
      p.stressFromOveractivity * max 0 (s₂.activity - (p.usualActivity + p.comfortBand)) :=
    rat_mul_le_mul_left (by grind [hp.stress_pos]) (by grind)
  simp only [step, moveHalf, targetValence, reinforcementDeficit, highExcess, h1, h2]
  grind

/-- Theorem 5 (Aversive Busywork Is Worse Than Doing Nothing): Positive activity with negative
    net reinforcement leaves next-week valence strictly worse than zero activity. -/
theorem aversive_activity_worse_than_inactivity (p : Person) (hp : ValidPerson p)
    (s : State) (q : ActivityQuality)
    (hPosAct : 0 < s.activity)
    (hAversive : unitReinforcement p s.anhedonia q < 0) :
    let inactive := { s with activity := 0 }
    (step p s q).valence < (step p inactive q).valence := by
  intro inactive
  have hact := hp.act_pos
  have hband := hp.band_nonneg
  have hreinf := hp.reinf_pos
  have hneg : totalReinforcement p s q < 0 := by
    simp only [totalReinforcement]
    have hpos : 0 < s.activity * (-unitReinforcement p s.anhedonia q) :=
      Rat.mul_pos hPosAct (by grind)
    grind
  have hzeroReinf : totalReinforcement p inactive q = 0 :=
    withdrawal_zero_reinforcement p inactive q rfl
  have hdef : reinforcementDeficit p inactive q < reinforcementDeficit p s q := by
    simp only [reinforcementDeficit, hzeroReinf]
    grind
  have hValDrop := rat_mul_lt_mul_left hp.val_def_pos hdef
  have hStress : 0 ≤ p.stressFromOveractivity * highExcess p s.activity :=
    Rat.mul_nonneg (by grind [hp.stress_pos]) (by simp only [highExcess]; grind)
  have hStressZero : highExcess p inactive.activity = 0 := by
    simp only [inactive, highExcess]; grind
  simp only [step, moveHalf, targetValence, hStressZero]
  have hEqVal : inactive.valence = s.valence := rfl
  rw [hEqVal]
  grind

/-- Theorem 6 (Lewinsohn's Pleasant Events Always Help):
    Because anhedonia blunts pleasure smoothly (`1 / (1 + anhedonia)`) rather than dropping to
    an artificial zero cliff, a purely pleasant activity (`pleasantness > 0`) ALWAYS delivers
    strictly positive reinforcement and improves BOTH valence and energy compared to neutral
    activity — at ANY level of anhedonia! -/
theorem pure_pleasantness_always_helps
    (p : Person) (hp : ValidPerson p) (s : State) (pleasure : Rat)
    (hPosAct : 0 < s.activity)
    (hPleasure : 0 < pleasure) :
    let neutral      : ActivityQuality := ⟨0, 0, 0⟩
    let purePleasure : ActivityQuality := ⟨pleasure, 0, 0⟩
    0 < totalReinforcement p s purePleasure ∧
    (step p s neutral).valence < (step p s purePleasure).valence ∧
    (step p s neutral).energy < (step p s purePleasure).energy := by
  intro neutral purePleasure
  have hDenPos : 0 < 1 + max 0 s.anhedonia := by grind
  have hExpPos : 0 < experiencedPleasure s.anhedonia pleasure := by
    simp only [experiencedPleasure, hPleasure, ↓reduceIte]
    exact rat_div_pos hPleasure hDenPos
  have hUnitPos : 0 < unitReinforcement p s.anhedonia purePleasure := by
    simp only [unitReinforcement, purePleasure]
    have hmul : 0 < p.pleasureWeight * experiencedPleasure s.anhedonia pleasure :=
      Rat.mul_pos hp.pleasure_pos hExpPos
    grind
  have hReinfPos : 0 < totalReinforcement p s purePleasure :=
    Rat.mul_pos hPosAct hUnitPos
  have hNeutralZero : totalReinforcement p s neutral = 0 := by
    simp only [totalReinforcement, unitReinforcement, experiencedPleasure, neutral]
    have hnot : ¬(0 < (0 : Rat)) := by grind
    simp only [hnot, ↓reduceIte]; grind
  have hDefLt : reinforcementDeficit p s purePleasure < reinforcementDeficit p s neutral := by
    simp only [reinforcementDeficit, hNeutralZero]
    have hreinf := hp.reinf_pos
    grind
  have hValMul := rat_mul_lt_mul_left hp.val_def_pos hDefLt
  have hEngMul := rat_mul_lt_mul_left hp.eng_def_pos hDefLt
  refine ⟨hReinfPos, ?_, ?_⟩
  · simp only [step, moveHalf, targetValence]; grind
  · simp only [step, moveHalf, targetEnergy]; grind

/-- Theorem 7 (Anhedonia Blunts Pleasantness, Not Values or Mastery):
    Higher anhedonia (`0 ≤ a₁ < a₂`) strictly weakens pure pleasantness reinforcement,
    while leaving valued and mastery reinforcement completely unblunted. -/
theorem anhedonia_blunts_pleasure_not_values_or_mastery
    (p : Person) (hp : ValidPerson p) (a₁ a₂ pleasure val mast : Rat)
    (hNonneg : 0 ≤ a₁)
    (hHigher : a₁ < a₂)
    (hPleasure : 0 < pleasure) :
    let purePleasure  : ActivityQuality := ⟨pleasure, 0, 0⟩
    let valuedMastery : ActivityQuality := ⟨0, val, mast⟩
    unitReinforcement p a₂ purePleasure < unitReinforcement p a₁ purePleasure ∧
    unitReinforcement p a₂ valuedMastery = unitReinforcement p a₁ valuedMastery := by
  intro purePleasure valuedMastery
  have hDen1Pos : 0 < 1 + max 0 a₁ := by grind
  have hDenLt : 1 + max 0 a₁ < 1 + max 0 a₂ := by grind
  have hExpLt : experiencedPleasure a₂ pleasure < experiencedPleasure a₁ pleasure := by
    simp only [experiencedPleasure, hPleasure, ↓reduceIte]
    exact rat_div_lt_div_of_pos_left hPleasure hDen1Pos hDenLt
  have hPleasLt := rat_mul_lt_mul_left hp.pleasure_pos hExpLt
  refine ⟨?_, ?_⟩
  · simp only [unitReinforcement, purePleasure]; grind
  · simp only [unitReinforcement, valuedMastery, experiencedPleasure]
    have hnot : ¬(0 < (0 : Rat)) := by grind
    simp only [hnot, ↓reduceIte]

/-- Theorem 8 (Circumplex Separation — Acute Withdrawal vs. Acute Overactivity):
    Starting from baseline (`strain = 0`), withdrawal (`activity = 0`) and rewarding overactivity
    BOTH lower valence, yet push energy in OPPOSITE directions (down for depression, up for acute stress). -/
theorem withdrawal_vs_overactivity_opposite_quadrants
    (p : Person) (hp : ValidPerson p) (q : ActivityQuality) (overAct : Rat)
    (hOver : p.usualActivity + p.comfortBand < overAct)
    (hOverReinf : p.usualReinforcement ≤ overAct * unitReinforcement p p.usualAnhedonia q) :
    let withdrawn  := step p { baseline p with activity := 0 } q
    let overactive := step p { baseline p with activity := overAct } q
    withdrawn.valence < p.usualValence ∧
    overactive.valence < p.usualValence ∧
    withdrawn.energy < p.usualEnergy ∧
    p.usualEnergy < overactive.energy := by
  intro withdrawn overactive
  have hact := hp.act_pos
  have hband := hp.band_nonneg
  have hreinf := hp.reinf_pos
  have hwReinf : totalReinforcement p { baseline p with activity := 0 } q = 0 :=
    withdrawal_zero_reinforcement p _ q rfl
  have hwDef : reinforcementDeficit p { baseline p with activity := 0 } q = p.usualReinforcement := by
    simp only [reinforcementDeficit, hwReinf]; grind
  have hwHigh : highExcess p 0 = 0 := by simp only [highExcess]; grind
  have hwValDrop : 0 < p.valenceFromDeficit * p.usualReinforcement :=
    Rat.mul_pos hp.val_def_pos hreinf
  have hwEngDrop : 0 < p.energyFromDeficit * p.usualReinforcement :=
    Rat.mul_pos hp.eng_def_pos hreinf
  have hoDef : reinforcementDeficit p { baseline p with activity := overAct } q = 0 := by
    simp only [reinforcementDeficit, totalReinforcement, baseline]; grind
  have hoHigh : highExcess p overAct = overAct - (p.usualActivity + p.comfortBand) := by
    simp only [highExcess]; grind
  have hoStress : 0 < p.stressFromOveractivity * (overAct - (p.usualActivity + p.comfortBand)) :=
    Rat.mul_pos hp.stress_pos (by grind)
  have hoArousal : 0 < p.arousalFromOveractivity * (overAct - (p.usualActivity + p.comfortBand)) :=
    Rat.mul_pos hp.arousal_pos (by grind)
  simp only [baseline] at hwDef hoDef
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [withdrawn, step, moveHalf, targetValence, baseline, hwDef, hwHigh]; grind
  · simp only [overactive, step, moveHalf, targetValence, baseline, hoDef, hoHigh]; grind
  · simp only [withdrawn, step, moveHalf, targetEnergy, baseline, hwDef, hwHigh]; grind
  · simp only [overactive, step, moveHalf, targetEnergy, baseline, hoDef, hoHigh]; grind

/-- Theorem 9 (Chronic Overwork Exhausts Even Rewarding/Valued Work):
    For any person whose chronic strain fatigue outweighs acute adrenaline
    (`arousalFromOveractivity < (3 / 2) * fatigueFromStrain`):
      • Week 1 of forced rewarding overwork raises energy ABOVE usual (wired!).
      • By Week 3 of sustained overwork, accumulated strain (`3/2 * excess`) pushes
        `targetEnergy` STRICTLY BELOW `usualEnergy` (exhaustion overtakes adrenaline,
        EVEN WITH ZERO REINFORCEMENT DEFICIT!). -/
theorem chronic_overwork_eventually_exhausts
    (p : Person) (hp : ValidPerson p) (q : ActivityQuality) (overAct : Rat)
    (hOver : p.usualActivity + p.comfortBand < overAct)
    (hRewarding : p.usualReinforcement ≤ overAct * unitReinforcement p p.usualAnhedonia q)
    (hBurnoutProne : p.arousalFromOveractivity < (3 / 2 : Rat) * p.fatigueFromStrain) :
    let w0 := { baseline p with activity := overAct }
    let w1 := { step p w0 q with activity := overAct }
    let w2 := { step p w1 q with activity := overAct }
    p.usualEnergy < w1.energy ∧ targetEnergy p w2 q < p.usualEnergy := by
  intro w0 w1 w2
  have hband := hp.band_nonneg
  have hact := hp.act_pos
  have hanhed := hp.anhed_nonneg
  let E := overAct - (p.usualActivity + p.comfortBand)
  have hEpos : 0 < E := by grind
  have hHigh : highExcess p overAct = E := by simp only [highExcess, E]; grind
  have hDef0 : reinforcementDeficit p w0 q = 0 := by
    simp only [reinforcementDeficit, totalReinforcement, w0, baseline]; grind
  simp only [w0, baseline] at hDef0
  -- Week 1: strain starts at 0 → energy rises above usual, new strain = E
  have hW1Eng : p.usualEnergy < w1.energy := by
    have hArousal : 0 < p.arousalFromOveractivity * E := Rat.mul_pos hp.arousal_pos hEpos
    simp only [w1, step, moveHalf, targetEnergy, w0, baseline, hDef0, hHigh]
    grind
  have hW1Strain : w1.strain = E := by
    simp only [w1, step, nextStrain, w0, baseline, hHigh]
    grind
  have hW1Anhed : w1.anhedonia = p.usualAnhedonia := by
    simp only [w1, step, moveHalf, targetAnhedonia, w0, baseline, hDef0]
    grind
  -- Week 2: strain = E → new strain = 3/2 * E, anhedonia stays at usual
  have hDef1 : reinforcementDeficit p w1 q = 0 := by
    simp only [reinforcementDeficit, totalReinforcement, hW1Anhed]
    have hact1 : w1.activity = overAct := rfl
    rw [hact1]; grind
  have hW2Strain : w2.strain = (3 / 2 : Rat) * E := by
    simp only [w2, step, nextStrain, hW1Strain]
    have hact1 : w1.activity = overAct := rfl
    rw [hact1, hHigh]; grind
  have hW2Anhed : w2.anhedonia = p.usualAnhedonia := by
    simp only [w2, step, moveHalf, targetAnhedonia, hW1Anhed, hDef1]
    grind
  have hDef2 : reinforcementDeficit p w2 q = 0 := by
    simp only [reinforcementDeficit, totalReinforcement, hW2Anhed]
    have hact2 : w2.activity = overAct := rfl
    rw [hact2]; grind
  -- Week 3 targetEnergy: arousal * E - fatigue * (3/2 * E) < 0
  have hNetDrain : p.arousalFromOveractivity * E < p.fatigueFromStrain * ((3 / 2 : Rat) * E) := by
    have hpos : 0 < ((3 / 2 : Rat) * p.fatigueFromStrain - p.arousalFromOveractivity) * E :=
      Rat.mul_pos (by grind) hEpos
    grind
  have hW2Targ : targetEnergy p w2 q < p.usualEnergy := by
    simp only [targetEnergy, hDef2, hW2Strain]
    have hact2 : w2.activity = overAct := rfl
    rw [hact2, hHigh]; grind
  exact ⟨hW1Eng, hW2Targ⟩

/-- Theorem 10 (Valued & Mastery Overwork Holds Out Longer Than Draining Overwork):
    At the EXACT SAME high overwork level and accumulated strain, valued/mastery work
    (even with `pleasantness = 0`) leaves BOTH valence and energy strictly higher than
    draining/unrewarding work. -/
theorem valued_mastery_overwork_holds_out_longer
    (p : Person) (hp : ValidPerson p) (s : State) (q_valued q_draining : ActivityQuality)
    (hPosAct : 0 < s.activity)
    (hDrainingDeficit : totalReinforcement p s q_draining < p.usualReinforcement)
    (hBetterQuality : unitReinforcement p s.anhedonia q_draining <
                      unitReinforcement p s.anhedonia q_valued) :
    (step p s q_draining).valence < (step p s q_valued).valence ∧
    (step p s q_draining).energy < (step p s q_valued).energy := by
  have hReinfLt : totalReinforcement p s q_draining < totalReinforcement p s q_valued := by
    simp only [totalReinforcement]
    exact rat_mul_lt_mul_left hPosAct hBetterQuality
  have hDefLt : reinforcementDeficit p s q_valued < reinforcementDeficit p s q_draining := by
    simp only [reinforcementDeficit]; grind
  have hValMul := rat_mul_lt_mul_left hp.val_def_pos hDefLt
  have hEngMul := rat_mul_lt_mul_left hp.eng_def_pos hDefLt
  refine ⟨?_, ?_⟩
  · simp only [step, moveHalf, targetValence]; grind
  · simp only [step, moveHalf, targetEnergy]; grind

/-- Theorem 11 ("Outside-In" BA Activation): Even when starting in a depressed, low-energy state,
    a one-week BA boost (with positively reinforcing activity inside the recovery ceiling) strictly
    improves BOTH valence and energy in week 2 compared to waiting without a boost. -/
theorem outside_in_ba_lifts_valence_and_energy
    (p : Person) (hp : ValidPerson p) (s : State) (q : ActivityQuality) (boost : Rat)
    (hBoost : 0 < boost)
    (hNotFloored : 0 ≤ moveHalf s.activity (targetActivity p s))
    (hWithinBand : (step p s q boost).activity ≤ p.usualActivity + p.comfortBand)
    (hPosReinf : 0 < unitReinforcement p (step p s q 0).anhedonia q)
    (hBelowUsualReinf : totalReinforcement p (step p s q 0) q < p.usualReinforcement) :
    let w1_no := step p s q 0
    let w1_ba := step p s q boost
    let w2_no := step p w1_no q 0
    let w2_ba := step p w1_ba q 0
    w2_no.valence < w2_ba.valence ∧ w2_no.energy < w2_ba.energy := by
  intro w1_no w1_ba w2_no w2_ba
  have hAct1 : w1_no.activity < w1_ba.activity := by simp only [w1_no, w1_ba, step]; grind
  have hSameVal1 : w1_no.valence = w1_ba.valence := rfl
  have hSameEng1 : w1_no.energy = w1_ba.energy := rfl
  have hSameAnh1 : w1_no.anhedonia = w1_ba.anhedonia := rfl
  have hSameStr1 : w1_no.strain = w1_ba.strain := rfl
  have hReinfLt : totalReinforcement p w1_no q < totalReinforcement p w1_ba q := by
    simp only [totalReinforcement, ← hSameAnh1]
    have hpos : 0 < (w1_ba.activity - w1_no.activity) * unitReinforcement p w1_no.anhedonia q :=
      Rat.mul_pos (by grind) hPosReinf
    grind
  have hDefLt : reinforcementDeficit p w1_ba q < reinforcementDeficit p w1_no q := by
    simp only [reinforcementDeficit]; grind
  have hHighBa : highExcess p w1_ba.activity = 0 := by simp only [highExcess]; grind
  have hHighNo : highExcess p w1_no.activity = 0 := by simp only [highExcess]; grind
  have hValMul := rat_mul_lt_mul_left hp.val_def_pos hDefLt
  have hEngMul := rat_mul_lt_mul_left hp.eng_def_pos hDefLt
  refine ⟨?_, ?_⟩
  · simp only [w2_no, w2_ba, step, moveHalf, targetValence, hSameVal1, hHighBa, hHighNo]; grind
  · simp only [w2_no, w2_ba, step, moveHalf, targetEnergy, hSameEng1, hSameStr1, hHighBa, hHighNo]; grind

/-- Theorem 12 (Natural Floors Without Artificial Clamps):
    With no accumulated overwork strain (`s.strain = 0`) and non-negative, non-aversive activity
    within the recovery ceiling, subjective `valence` and `energy` both have natural lower floors
    without any fake [0, 10] clamps. -/
theorem natural_valence_and_energy_floors_without_clamp (p : Person) (hp : ValidPerson p)
    (s : State) (q : ActivityQuality)
    (hNonnegAct : 0 ≤ s.activity)
    (hNotOveractive : s.activity ≤ p.usualActivity + p.comfortBand)
    (hNoStrain : s.strain = 0)
    (hNonAversive : 0 ≤ unitReinforcement p s.anhedonia q) :
    p.usualValence - p.valenceFromDeficit * p.usualReinforcement ≤ targetValence p s q ∧
    p.usualEnergy - p.energyFromDeficit * p.usualReinforcement ≤ targetEnergy p s q := by
  have hReinfNonneg : 0 ≤ totalReinforcement p s q :=
    Rat.mul_nonneg hNonnegAct hNonAversive
  have hDefLe : reinforcementDeficit p s q ≤ p.usualReinforcement := by
    simp only [reinforcementDeficit]
    have hreinf := hp.reinf_pos; grind
  have hHighZero : highExcess p s.activity = 0 := by simp only [highExcess]; grind
  have hValLe : p.valenceFromDeficit * reinforcementDeficit p s q ≤
      p.valenceFromDeficit * p.usualReinforcement :=
    rat_mul_le_mul_left (by grind [hp.val_def_pos]) hDefLe
  have hEngLe : p.energyFromDeficit * reinforcementDeficit p s q ≤
      p.energyFromDeficit * p.usualReinforcement :=
    rat_mul_le_mul_left (by grind [hp.eng_def_pos]) hDefLe
  refine ⟨?_, ?_⟩
  · simp only [targetValence, hHighZero]; grind
  · simp only [targetEnergy, hHighZero, hNoStrain]; grind

end BACore
