/-
  BABurnoutTest.lean — Stress-testing Burnout + Allostatic Strain + Trap in BACore

  Now that `BACore` includes cumulative `strain` (allostatic energy debt) and smooth
  anhedonia blunting (`1 / (1 + anhedonia)`), let's re-run the burnout stress tests:
    • Case 1: Sustained VALUED/MASTERFUL overwork (pleasantness = 0) — starts wired,
              holds out briefly, then exhausts during overwork, and crashes when stopped.
    • Case 2: Sustained DRAINING overwork — exhausts IMMEDIATELY in week 1.
    • Theorem: `depressed_zero_state_is_a_trap` still holds universally when coupling is high.
-/

import BACore

namespace BABurnoutTest

open BACore

def makePerson (coupling : Rat) : Person :=
  { usualActivity           := 5
    usualReinforcement      := 5
    usualValence            := 5
    usualEnergy             := 5
    usualAnhedonia          := 0
    comfortBand             := 1
    pleasureWeight          := 1
    valuedWeight            := 1
    masteryWeight           := 1
    valenceFromDeficit      := 1
    stressFromOveractivity  := 2
    energyFromDeficit       := 1
    arousalFromOveractivity := 1
    fatigueFromStrain       := 1
    anhedoniaFromDeficit    := 1 / 5
    valenceToActivity       := coupling
    energyToActivity        := coupling
    anhedoniaToActivity     := coupling }

def normalQuality : ActivityQuality := ⟨1 / 2, 1 / 4, 1 / 4⟩   -- balanced life
def valuedWork    : ActivityQuality := ⟨0, 1 / 2, 1 / 2⟩       -- pleasantness faded to 0, still valued + masterful!
def drainingWork  : ActivityQuality := ⟨-1 / 2, 1 / 4, 0⟩      -- grueling unrewarding job

def fmtRat (x : Rat) : String :=
  let scaled := (x * 100).floor
  let sign := if scaled < 0 then "-" else ""
  let absScaled := scaled.natAbs
  let whole := absScaled / 100
  let frac := absScaled % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{sign}{whole}.{fracStr}"

def fmtState (w : Nat) (s : State) : String :=
  s!"w{w}: act={fmtRat s.activity}, val={fmtRat s.valence}, eng={fmtRat s.energy}, anh={fmtRat s.anhedonia}, strain={fmtRat s.strain}"

def runOverworkThenStop (p : Person) (workQuality : ActivityQuality) (overworkWeeks totalWeeks : Nat) :
    List State :=
  let rec go (w : Nat) (s : State) (acc : List State) : List State :=
    if w ≥ totalWeeks then acc.reverse
    else
      let next :=
        if w < overworkWeeks then
          step p { s with activity := 10 } workQuality 0
        else
          step p s normalQuality 0
      go (w + 1) next (next :: acc)
  go 0 (baseline p) [baseline p]

/-- Permanent trap theorem (now including `strain = 0` after the burnout dust settles). -/
theorem depressed_zero_state_is_a_trap
    (p : Person) (hp : ValidPerson p) (q : ActivityQuality)
    (hStrongLoop :
      p.usualActivity ≤
        p.valenceToActivity * (p.valenceFromDeficit * p.usualReinforcement) +
        p.energyToActivity * (p.energyFromDeficit * p.usualReinforcement) +
        p.anhedoniaToActivity * (p.anhedoniaFromDeficit * p.usualReinforcement)) :
    let trapped : State :=
      { activity  := 0
        valence   := p.usualValence - p.valenceFromDeficit * p.usualReinforcement
        energy    := p.usualEnergy - p.energyFromDeficit * p.usualReinforcement
        anhedonia := p.usualAnhedonia + p.anhedoniaFromDeficit * p.usualReinforcement
        strain    := 0 }
    ∀ weeks : Nat, run p q trapped weeks = trapped := by
  intro trapped weeks
  induction weeks with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [ih]
    have hact := hp.act_pos
    have hband := hp.band_nonneg
    have hreinf := hp.reinf_pos
    have hanhed := hp.anhed_nonneg
    have hValDrop : 0 < p.valenceFromDeficit * p.usualReinforcement :=
      Rat.mul_pos hp.val_def_pos hreinf
    have hEngDrop : 0 < p.energyFromDeficit * p.usualReinforcement :=
      Rat.mul_pos hp.eng_def_pos hreinf
    have hAnhRise : 0 < p.anhedoniaFromDeficit * p.usualReinforcement :=
      Rat.mul_pos hp.anhed_def_pos hreinf
    have hReinf : totalReinforcement p trapped q = 0 :=
      withdrawal_zero_reinforcement p trapped q rfl
    have hDef : reinforcementDeficit p trapped q = p.usualReinforcement := by
      simp only [reinforcementDeficit, hReinf]; grind
    have hHigh : highExcess p trapped.activity = 0 := by
      simp only [highExcess, trapped]; grind
    have hTargAct : targetActivity p trapped ≤ 0 := by
      simp only [targetActivity, valenceDeficit, energyDeficit, anhedoniaExcess, trapped]
      have hv : max 0 (p.usualValence - (p.usualValence - p.valenceFromDeficit * p.usualReinforcement)) =
          p.valenceFromDeficit * p.usualReinforcement := by grind
      have he : max 0 (p.usualEnergy - (p.usualEnergy - p.energyFromDeficit * p.usualReinforcement)) =
          p.energyFromDeficit * p.usualReinforcement := by grind
      have ha : max 0 (p.usualAnhedonia + p.anhedoniaFromDeficit * p.usualReinforcement - p.usualAnhedonia) =
          p.anhedoniaFromDeficit * p.usualReinforcement := by grind
      rw [hv, he, ha]; grind
    simp only [step, moveHalf, targetValence, targetEnergy, targetAnhedonia, nextStrain, hDef, hHigh]
    simp only [trapped, State.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

#eval IO.println "=== Case A: Vulnerable person, 6 wks VALUED/MASTERFUL overwork (pleasantness=0) then stop ==="
#eval do
  let states := runOverworkThenStop (makePerson 1) valuedWork 6 16
  for (s, w) in states.zipIdx do
    if w ∈ [0, 1, 2, 3, 4, 6, 7, 10, 16] then IO.println (fmtState w s)

#eval IO.println "=== Case B: Vulnerable person, 6 wks DRAINING overwork then stop ==="
#eval do
  let states := runOverworkThenStop (makePerson 1) drainingWork 6 16
  for (s, w) in states.zipIdx do
    if w ∈ [0, 1, 2, 3, 4, 6, 7, 10, 16] then IO.println (fmtState w s)

#eval IO.println "=== Case C: Resilient person (coupling=1/5), 6 wks VALUED/MASTERFUL overwork then stop ==="
#eval do
  let states := runOverworkThenStop (makePerson (1/5)) valuedWork 6 16
  for (s, w) in states.zipIdx do
    if w ∈ [0, 1, 2, 3, 4, 6, 7, 10, 16] then IO.println (fmtState w s)

end BABurnoutTest
