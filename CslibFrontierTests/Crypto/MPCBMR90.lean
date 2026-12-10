/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.BMR90

/-!
# Concrete Non-Vacuity Tests for BMR '90 Constant-Round Multiparty Garbled Circuits

Tests `CslibFrontier.Crypto.Protocols.MPC.BMR90` on a concrete 3-party, `κ = 4`, 2-gate circuit
`(x₀ ∧ x₁) ⊕ x₂`:
1. Full 0-round local evaluation correctness across all 8 inputs (`bmr90Witness_eval_all_inputs`),
   plus direct kernel `decide` evaluation (`bmr90Witness_eval_computational`).
2. Depth-independent degree-3 polynomial check (`bmr90Witness_degree_three`).
3. Semi-honest privacy bound instantiation (`bmr90Witness_semiHonest_privacy_le`) for the proper
   coalition `{0, 1}` with honest pivot `2 ∉ {0, 1}`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCBMR90

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC
open scoped NNReal

/-- Concrete 2-gate, 3-input Boolean circuit computing `(x₀ ∧ x₁) ⊕ x₂`. -/
def bmr90WitnessCircuit : BMRCircuit 3 2 where
  left g := match g with | ⟨0, _⟩ => ⟨0, by simp⟩ | ⟨1, _⟩ => ⟨3, by simp⟩
  right g := match g with | ⟨0, _⟩ => ⟨1, by simp⟩ | ⟨1, _⟩ => ⟨2, by simp⟩
  op g := match g with | ⟨0, _⟩ => fun a b => a && b | ⟨1, _⟩ => fun a b => xor a b
  outWire := ⟨4, by decide⟩

/-- Concrete toy PRF on `κ = 4`-bit keys for the 3-party, 2-gate witness. -/
def bmr90WitnessPRF : BMR90PRF 3 4 2 :=
  fun key ⟨g, α, β, side, slot⟩ b =>
    let s : ℕ := match slot with | none => 0 | some j => j.val + 1
    let idx : Fin 4 := ⟨(b.val + g.val + s) % 4, Nat.mod_lt _ (by omega)⟩
    key idx + bmr90BoolToZMod2 (xor α (xor β side))

/-- Concrete wire seeds for `n = 3` parties, `κ = 4` key bits, and 5 wires. -/
def bmr90WitnessSeeds : BMR90WireSeeds 3 4 3 2 :=
  fun i w c b => ((i.val + 2 * w.val + (if c then 1 else 0) + b.val : ℕ) : ZMod 2)

/-- Concrete per-party mask shares for `n = 3` parties and 5 wires. -/
def bmr90WitnessMasks : BMR90MaskShares 3 3 2 :=
  fun i w => decide ((i.val + w.val) % 2 = 1)

/-- The witness circuit computes `(x₀ ∧ x₁) ⊕ x₂` on all 8 inputs. -/
theorem bmr90WitnessCircuit_eval (x : Fin 3 → Bool) :
    bmr90WitnessCircuit.eval x = xor (x 0 && x 1) (x 2) := by
  change bmr90WitnessCircuit.evalWire x (bmr90GateWire ⟨1, by decide⟩) = _
  rw [BMRCircuit.evalWire_gate]
  change xor (bmr90WitnessCircuit.evalWire x (bmr90GateWire ⟨0, by decide⟩))
    (bmr90WitnessCircuit.evalWire x (bmr90InputWire ⟨2, by decide⟩)) = _
  rw [BMRCircuit.evalWire_gate, BMRCircuit.evalWire_input]
  exact congrArg (fun b => xor b (x 2)) (by
    change (bmr90WitnessCircuit.evalWire x (bmr90InputWire ⟨0, by decide⟩) &&
      bmr90WitnessCircuit.evalWire x (bmr90InputWire ⟨1, by decide⟩)) = _
    rw [BMRCircuit.evalWire_input, BMRCircuit.evalWire_input]
    rfl)

/-- 0-round local evaluation of the garbled 3-party, `κ = 4` witness circuit matches
`(x₀ ∧ x₁) ⊕ x₂` across all 8 Boolean inputs. -/
theorem bmr90Witness_eval_all_inputs (x : Fin 3 → Bool) :
    bmr90Eval bmr90WitnessPRF bmr90WitnessCircuit
        (bmr90GarbleTable bmr90WitnessPRF bmr90WitnessSeeds bmr90WitnessMasks bmr90WitnessCircuit)
        (fun i => bmr90ActiveBit bmr90WitnessMasks bmr90WitnessCircuit x (bmr90InputWire i))
        (fun i => bmr90ActiveKey bmr90WitnessSeeds bmr90WitnessMasks bmr90WitnessCircuit x
          (bmr90InputWire i))
        (bmr90TotalMask bmr90WitnessMasks bmr90WitnessCircuit.outWire) =
      xor (x 0 && x 1) (x 2) := by
  rw [bmr90Eval_correct, bmr90WitnessCircuit_eval]

/-- Direct computational check on input `(true, true, false)` via kernel `decide` (0-round local
evaluation without invoking the general correctness theorem). -/
theorem bmr90Witness_eval_computational :
    bmr90Eval bmr90WitnessPRF bmr90WitnessCircuit
        (bmr90GarbleTable bmr90WitnessPRF bmr90WitnessSeeds bmr90WitnessMasks bmr90WitnessCircuit)
        (fun i => bmr90ActiveBit bmr90WitnessMasks bmr90WitnessCircuit (fun j => j.val ≠ 2)
          (bmr90InputWire i))
        (fun i => bmr90ActiveKey bmr90WitnessSeeds bmr90WitnessMasks bmr90WitnessCircuit
          (fun j => j.val ≠ 2) (bmr90InputWire i))
        (bmr90TotalMask bmr90WitnessMasks bmr90WitnessCircuit.outWire) = true := by
  decide

/-- The witness circuit uses 4 wires (`≤ 2 * 2 ≤ 3 * 2`) and admits proper coalition `{0, 1}`
with honest pivot `2 ∉ {0, 1}`. -/
theorem bmr90Witness_coalition_nonvacuous :
    bmr90WitnessCircuit.usedWires.card = 4 ∧ (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by
  decide

/-- Degree-3 polynomial check on row `⟨0, true, false⟩`, party `1`, bit `2`. -/
theorem bmr90Witness_degree_three :
    (bmr90GarbleRowKeyPoly 3 (bmr90WitnessCircuit.op 0) true false).totalDegree ≤ 3 ∧
    (bmr90GarbleRowSignalPoly 3 (bmr90WitnessCircuit.op 0) true false).totalDegree ≤ 2 ∧
    MvPolynomial.eval
        (bmr90LocalKeyAssign bmr90WitnessPRF bmr90WitnessSeeds bmr90WitnessMasks
          bmr90WitnessCircuit 0 true false 1 2)
        (bmr90GarbleRowKeyPoly 3 (bmr90WitnessCircuit.op 0) true false) =
      (bmrGarbleRow bmr90WitnessPRF bmr90WitnessSeeds bmr90WitnessMasks
        bmr90WitnessCircuit 0 true false).1 1 2 ∧
    MvPolynomial.eval
        (bmr90LocalSignalAssign bmr90WitnessPRF bmr90WitnessSeeds bmr90WitnessMasks
          bmr90WitnessCircuit 0 true false)
        (bmr90GarbleRowSignalPoly 3 (bmr90WitnessCircuit.op 0) true false) =
      (bmrGarbleRow bmr90WitnessPRF bmr90WitnessSeeds bmr90WitnessMasks
        bmr90WitnessCircuit 0 true false).2 :=
  bmr90_garbleRow_degree_three bmr90WitnessPRF bmr90WitnessSeeds bmr90WitnessMasks
    bmr90WitnessCircuit 0 true false 1 2

/-- Semi-honest privacy bound instantiated on `bmr90WitnessCircuit` for corrupt coalition
`{0, 1}` and any distinguisher `D` under `IsQueryBounded` concrete PRF security. -/
theorem bmr90Witness_semiHonest_privacy_le (x : Fin 3 → Bool)
    (D : BMR90View 3 4 3 2 ({0, 1} : Finset (Fin 3)) → ProbComp Bool) (prfAdv : ℝ≥0)
    (hprf : ∀ B : PRF.Adversary (BMR90PRFInput 3 2) (BMR90Key 4),
      B.IsQueryBounded (Fintype.card (BMR90PRFInput 3 2)) →
        PRF.advantage bmr90WitnessPRF B ≤ prfAdv) :
    Game.advantage (bmr90RealGame bmr90WitnessPRF bmr90WitnessCircuit {0, 1} x D)
        (bmr90SimGame bmr90WitnessPRF bmr90WitnessCircuit {0, 1} x D) ≤
      6 * prfAdv := by
  have h := bmr90_semiHonest_privacy_le bmr90WitnessPRF bmr90WitnessCircuit
    ({0, 1} : Finset (Fin 3)) (h₀ := 2) x D (by decide) prfAdv hprf
  simpa [BMRCircuit.numGates] using h

end CslibFrontierTests.Crypto.MPCBMR90
