/-
  BAGrayZoneTest.lean — Stress-testing Grumpy Introverts & Stable "Gray Zone" Equilibria

  Two distinct clinical questions tested against BACore:
    1. A naturally grumpy introvert (low `usualActivity`, negative `usualValence < 0`,
       mild `usualAnhedonia > 0`) living at their own baseline:
       Does the model falsely spiral them, or respect their personal homeostasis?
    2. Someone chronically mildly under-reinforced (below their own baseline):
       Can the model hold them stably in a "gray zone" (`0 < activity < usualActivity`,
       mildly depressed) WITHOUT either bouncing to full happiness OR spiraling to zero?
-/

import BACore

namespace BAGrayZoneTest

open BACore

/-- Theorem 1 (No Pathologizing a Grumpy Introvert):
    Even if a person's personal baseline is mildly unhappy (`usualValence < 0`) with
    low activity and mild baseline anhedonia, as long as their quiet routine meets
    their own `usualReinforcement`, they NEVER spiral — they stay stably at baseline forever. -/
theorem grumpy_introvert_never_spirals
    (p : Person) (hp : ValidPerson p) (q : ActivityQuality)
    (_hGrumpy : p.usualValence < 0)
    (_hMildAnhed : 0 < p.usualAnhedonia)
    (hEnoughForThem : p.usualReinforcement ≤ totalReinforcement p (baseline p) q)
    (weeks : Nat) :
    run p q (baseline p) weeks = baseline p :=
  baseline_stays_fixed p hp q hEnoughForThem weeks

/-- Theorem 2 (Genuine Interior "Gray Zone" Equilibrium):
    When a person lives in a chronically mildly under-rewarding environment
    (`0 < r` with `p.usualActivity * r < p.usualReinforcement`, using unblunted valued/mastery
    quality so `unitReinforcement = r`) AND their feedback loop gain `K` is moderate
    (`K * r < 1` and `K * p.usualReinforcement < p.usualActivity`),
    there is an EXACT interior fixed point `gray` where:
      • `0 < gray.activity < p.usualActivity`  (NOT collapsed to zero, NOT at usual baseline!)
      • `gray.valence < p.usualValence`        (mildly unhappy)
      • `gray.energy < p.usualEnergy`          (mildly lower energy)
      • `p.usualAnhedonia < gray.anhedonia`    (mildly elevated anhedonia)
      • `∀ weeks, run p q gray weeks = gray`   (held stably in the gray zone forever!). -/
theorem interior_gray_zone_equilibrium
    (p : Person) (hp : ValidPerson p) (val mast : Rat)
    (hUnderReward :
      let r := p.valuedWeight * val + p.masteryWeight * mast
      0 < r ∧ p.usualActivity * r < p.usualReinforcement)
    (hModerateGain :
      let r := p.valuedWeight * val + p.masteryWeight * mast
      let K := p.valenceToActivity * p.valenceFromDeficit
             + p.energyToActivity * p.energyFromDeficit
             + p.anhedoniaToActivity * p.anhedoniaFromDeficit
      K * r < 1 ∧ K * p.usualReinforcement < p.usualActivity) :
    let q : ActivityQuality := ⟨0, val, mast⟩
    ∃ gray : State,
      0 < gray.activity ∧
      gray.activity < p.usualActivity ∧
      gray.valence < p.usualValence ∧
      gray.energy < p.usualEnergy ∧
      p.usualAnhedonia < gray.anhedonia ∧
      ∀ weeks : Nat, run p q gray weeks = gray := by
  intro q
  let r := p.valuedWeight * val + p.masteryWeight * mast
  let K := p.valenceToActivity * p.valenceFromDeficit
         + p.energyToActivity * p.energyFromDeficit
         + p.anhedoniaToActivity * p.anhedoniaFromDeficit
  have hrPos : 0 < r := hUnderReward.1
  have hUnder : p.usualActivity * r < p.usualReinforcement := hUnderReward.2
  have hKrLt : K * r < 1 := hModerateGain.1
  have hKReinfLt : K * p.usualReinforcement < p.usualActivity := hModerateGain.2
  have hDenPos : 0 < 1 - K * r := by grind
  have hDenNe : 1 - K * r ≠ 0 := by grind
  -- Exact closed-form gray-zone activity a*
  let aStar : Rat := (p.usualActivity - K * p.usualReinforcement) / (1 - K * r)
  have hInvPos : 0 < (1 - K * r)⁻¹ := Rat.inv_pos.mpr hDenPos
  have hAStarPos : 0 < aStar := by
    simp only [aStar, Rat.div_def]
    exact Rat.mul_pos (by grind) hInvPos
  have hAStarMul : aStar * (1 - K * r) = p.usualActivity - K * p.usualReinforcement := by
    simp only [aStar, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (1 - K * r) hDenNe, Rat.mul_one]
  -- Show deficit D = usualReinforcement - r * aStar > 0
  let D : Rat := p.usualReinforcement - aStar * r
  have hDPos : 0 < D := by
    have hDmul : D * (1 - K * r) = p.usualReinforcement - p.usualActivity * r := by
      simp only [D]; grind
    have hDmulPos : 0 < D * (1 - K * r) := by grind
    have hDpos' : 0 < (D * (1 - K * r)) * (1 - K * r)⁻¹ := Rat.mul_pos hDmulPos hInvPos
    have hcancel : (D * (1 - K * r)) * (1 - K * r)⁻¹ = D := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel (1 - K * r) hDenNe, Rat.mul_one]
    rw [hcancel] at hDpos'
    exact hDpos'
  have hKPos : 0 < K := by
    have h1 : 0 < p.valenceToActivity * p.valenceFromDeficit := Rat.mul_pos hp.val_act_pos hp.val_def_pos
    have h2 : 0 < p.energyToActivity * p.energyFromDeficit := Rat.mul_pos hp.eng_act_pos hp.eng_def_pos
    have h3 : 0 < p.anhedoniaToActivity * p.anhedoniaFromDeficit := Rat.mul_pos hp.anhed_act_pos hp.anhed_def_pos
    grind
  have hAStarEq : aStar = p.usualActivity - K * D := by
    simp only [D]; grind
  have hKDPos : 0 < K * D := Rat.mul_pos hKPos hDPos
  have hAStarLt : aStar < p.usualActivity := by grind
  let gray : State :=
    { activity  := aStar
      valence   := p.usualValence - p.valenceFromDeficit * D
      energy    := p.usualEnergy - p.energyFromDeficit * D
      anhedonia := p.usualAnhedonia + p.anhedoniaFromDeficit * D
      strain    := 0 }
  have hValDrop : 0 < p.valenceFromDeficit * D := Rat.mul_pos hp.val_def_pos hDPos
  have hEngDrop : 0 < p.energyFromDeficit * D := Rat.mul_pos hp.eng_def_pos hDPos
  have hAnhRise : 0 < p.anhedoniaFromDeficit * D := Rat.mul_pos hp.anhed_def_pos hDPos
  have hUnit : ∀ a, unitReinforcement p a q = r := by
    intro a
    simp only [unitReinforcement, experiencedPleasure, q]
    have hnot : ¬(0 < (0 : Rat)) := by grind
    simp only [hnot, ↓reduceIte]; grind
  have hFixedStep : step p gray q = gray := by
    have hband := hp.band_nonneg
    have hanhed := hp.anhed_nonneg
    have hDef : reinforcementDeficit p gray q = D := by
      simp only [reinforcementDeficit, totalReinforcement, hUnit, gray, D]
      grind
    have hHigh : highExcess p gray.activity = 0 := by
      simp only [highExcess, gray]; grind
    have hTargAct : targetActivity p gray = aStar := by
      simp only [targetActivity, valenceDeficit, energyDeficit, anhedoniaExcess, gray]
      have hv : max 0 (p.usualValence - (p.usualValence - p.valenceFromDeficit * D)) =
          p.valenceFromDeficit * D := by grind
      have he : max 0 (p.usualEnergy - (p.usualEnergy - p.energyFromDeficit * D)) =
          p.energyFromDeficit * D := by grind
      have ha : max 0 (p.usualAnhedonia + p.anhedoniaFromDeficit * D - p.usualAnhedonia) =
          p.anhedoniaFromDeficit * D := by grind
      rw [hv, he, ha]
      simp only [hAStarEq, K]
      grind
    simp only [step, moveHalf, targetValence, targetEnergy, targetAnhedonia, nextStrain,
      hDef, hHigh, hTargAct]
    simp only [gray, State.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
  refine ⟨gray, hAStarPos, hAStarLt, by grind, by grind, by grind, ?_⟩
  intro weeks
  induction weeks with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [ih, hFixedStep]

/-! ### Exact Rational Simulations -/

def fmtRat (x : Rat) : String :=
  let scaled := (x * 100).floor
  let sign := if scaled < 0 then "-" else ""
  let absScaled := scaled.natAbs
  let whole := absScaled / 100
  let frac := absScaled % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{sign}{whole}.{fracStr}"

def fmtState (w : Nat) (s : State) : String :=
  s!"w{w}: act={fmtRat s.activity}, val={fmtRat s.valence}, eng={fmtRat s.energy}, anh={fmtRat s.anhedonia}"

/-- Case 1: Naturally grumpy introvert (`usualActivity = 2, usualValence = -1, usualAnhedonia = 1/4`)
    hit by a temporary -1 activity setback in week 1, then left alone. -/
def grumpyIntrovert : Person :=
  { usualActivity           := 2
    usualReinforcement      := 2
    usualValence            := -1
    usualEnergy             := 3
    usualAnhedonia          := 1 / 4
    comfortBand             := 1 / 2
    pleasureWeight          := 1
    valuedWeight            := 1
    masteryWeight           := 1
    valenceFromDeficit      := 1
    stressFromOveractivity  := 2
    energyFromDeficit       := 1
    arousalFromOveractivity := 1
    fatigueFromStrain       := 1
    anhedoniaFromDeficit    := 1 / 5
    valenceToActivity       := 1 / 4
    energyToActivity        := 1 / 4
    anhedoniaToActivity     := 1 / 4 }

def quietHobbies : ActivityQuality := ⟨0, 1 / 2, 1 / 2⟩        -- unitReinf = 1 (meets their usual 2 at act=2)
def underRewardingLife : ActivityQuality := ⟨0, 3 / 10, 3 / 10⟩ -- unitReinf = 0.6 (mildly under-rewarding)

def standardPerson (coupling : Rat) : Person :=
  { grumpyIntrovert with
    usualActivity      := 5
    usualReinforcement := 5
    usualValence       := 5
    usualEnergy        := 5
    usualAnhedonia     := 0
    valenceToActivity  := coupling
    energyToActivity   := coupling
    anhedoniaToActivity := coupling }

#eval IO.println "=== Case 1: Grumpy introvert at baseline (usualAct=2, usualVal=-1) after a -1 setback ==="
#eval do
  let afterDip := step grumpyIntrovert (baseline grumpyIntrovert) quietHobbies (-1)
  for w in [0, 1, 2, 4, 8, 16] do
    IO.println (fmtState w (run grumpyIntrovert quietHobbies afterDip w))

#eval IO.println "=== Case 2: Moderate-coupling person (1/5) in chronically mildly under-rewarding life ==="
#eval do
  let p := standardPerson (1 / 5)
  for w in [0, 1, 2, 4, 8, 16, 30] do
    IO.println (fmtState w (run p underRewardingLife (baseline p) w))

#eval IO.println "=== Case 3: High-coupling vulnerable person (1) in the SAME under-rewarding life ==="
#eval do
  let p := standardPerson 1
  for w in [0, 1, 2, 4, 8, 16, 30] do
    IO.println (fmtState w (run p underRewardingLife (baseline p) w))

end BAGrayZoneTest
