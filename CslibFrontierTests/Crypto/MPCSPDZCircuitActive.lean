/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Active
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Active SPDZ Online-Phase Simulation with Abort

Concrete non-vacuity, strict `< 1` regime (`2 / 11 < 1`), zero-shift exactness, nonzero-shift
`MACCheck` abort soundness, and negative full-corruption (`I = Finset.univ`) boundary checks for
`CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Active`, using plain module imports (no
`import all`).
-/

set_option linter.privateModule false

open scoped ENNReal
open Cslib Cslib.Circuits Cslib.Probability Cslib.Crypto.Protocols.MPC.SPDZ

/-- Three-input arithmetic circuit `(x₀ + x₁) * x₂` over `ZMod 11` (one addition, one
multiplication, one output). -/
private def mulAddCircuit11 : Circuit (arithSignature (ZMod 11)) 3 1 where
  program := (Program.empty.gate ⟨ArithOp.add, ![Wire.input 0, Wire.input 1]⟩).gate
    ⟨ArithOp.mul, ![Wire.gate 0, Wire.input 2]⟩
  outputs := ![Wire.gate 1]

/-- Non-vacuity and dishonest-majority (`|I| = 2` of `m = 3` parties) active simulation with abort
over `ZMod 11`: statistical distance is at most `2 / 11 < 1`, even for a transcript-and-weight-
adaptive residual shift `deltaShift`. -/
example (x : Fin 3 → ZMod 11)
    (adv : AuthCircuitActiveAdversary mulAddCircuit11 ({0, 1} : Finset (Fin 3))) :
    letI : Fact (Nat.Prime 11) := ⟨by decide⟩
    CloseTo (ProbComp.eval (spdzActiveReal mulAddCircuit11 ({0, 1} : Finset (Fin 3)) x adv))
      (ProbComp.eval (spdzActiveSim mulAddCircuit11 ({0, 1} : Finset (Fin 3))
        (mulAddCircuit11.eval (arithInterpretation (ZMod 11)) x) adv))
      (2 / (11 : ℝ≥0∞)) ∧ (2 / (11 : ℝ≥0∞)) < 1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hI : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  refine ⟨spdzActiveReal_closeTo_sim mulAddCircuit11 {0, 1} hI x adv, ?_⟩
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- Non-prime modulus (`q = 6`): when opening shifts vanish (`mulShifts = 0`, `outShifts = 0`),
`eval_spdzActiveReal_eq_sim_of_zero_shifts` still gives exact `0`-error simulation even though
`6` is composite (even when `deltaShift ≠ 0` triggers an abort). -/
example (x : Fin 1 → ZMod 6)
    (deltaShift : AuthCircuitActiveTranscript
        ({ program := Program.empty, outputs := ![Wire.input 0] } :
          Circuit (arithSignature (ZMod 6)) 1 1)
        ({0} : Finset (Fin 2)) →
      (Fin (circuitBatchLen ({ program := Program.empty, outputs := ![Wire.input 0] } :
          Circuit (arithSignature (ZMod 6)) 1 1)) → ZMod 6) → ZMod 6) :
    let C : Circuit (arithSignature (ZMod 6)) 1 1 :=
      { program := Program.empty, outputs := ![Wire.input 0] }
    let adv : AuthCircuitActiveAdversary C ({0} : Finset (Fin 2)) :=
      { mulShifts := fun _ => (0, 0)
        outShifts := fun _ => 0
        deltaShift := deltaShift }
    ProbComp.eval (spdzActiveReal C ({0} : Finset (Fin 2)) x adv) =
      ProbComp.eval (spdzActiveSim C ({0} : Finset (Fin 2))
        (C.eval (arithInterpretation (ZMod 6)) x) adv) := by
  have hI : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  exact eval_spdzActiveReal_eq_sim_of_zero_shifts _ {0} hI x _ rfl rfl

/-- Nonzero output shift (`outShifts 0 = 1`) on `mulAddCircuit11` with dishonest majority `{0, 1}`:
real execution accepts with probability at most `2 / 11 < 1`. -/
example (x : Fin 3 → ZMod 11)
    (deltaShift : AuthCircuitActiveTranscript mulAddCircuit11 ({0, 1} : Finset (Fin 3)) →
      (Fin (circuitBatchLen mulAddCircuit11) → ZMod 11) → ZMod 11) :
    letI : Fact (Nat.Prime 11) := ⟨by decide⟩
    let adv : AuthCircuitActiveAdversary mulAddCircuit11 ({0, 1} : Finset (Fin 3)) :=
      { mulShifts := fun _ => (0, 0)
        outShifts := fun _ => 1
        deltaShift := deltaShift }
    (ProbComp.eval (spdzActiveReal mulAddCircuit11 ({0, 1} : Finset (Fin 3)) x adv)).toOuterMeasure
      {v | v.outcome.isSome} ≤ 2 / (11 : ℝ≥0∞) := by
  have hne : (fun _ : Fin 1 => (1 : ZMod 11)) ≠ (fun _ => 0) := by
    intro h
    have h0 := congrFun h 0
    exact (by decide : (1 : ZMod 11) ≠ 0) h0
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hI : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  exact toOuterMeasure_spdzActiveReal_accept_le mulAddCircuit11 {0, 1} hI x _ (Or.inr hne)

/-- Negative full-corruption boundary (`I = Finset.univ`): when all `m = 2` parties are corrupted,
the adversary holds the entire global MAC key `alpha = ∑ i, keyShares i` and can forge a nonzero
output shift (`outShifts 0 = 1`) with probability `1` (violating `≤ 2 / 11`). -/
example :
    let C : Circuit (arithSignature (ZMod 11)) 1 1 :=
      { program := Program.empty, outputs := ![Wire.input 0] }
    let x : Fin 1 → ZMod 11 := fun _ => 0
    let zeroS : AuthShare 11 2 := ⟨0, 0, 0⟩
    let zeroT : AuthTriple 11 2 := ⟨zeroS, zeroS, zeroS⟩
    let err := circuitBatchError (evalAuthCircuitWith C (fun _ => zeroS) (fun _ => zeroT)
      (fun _ => (0, 0)) (fun _ => 1))
    let adv : AuthCircuitActiveAdversary C (Finset.univ : Finset (Fin 2)) :=
      { mulShifts := fun _ => (0, 0)
        outShifts := fun _ => 1
        deltaShift := fun tr w =>
          (∑ i : (Finset.univ : Finset (Fin 2)), tr.corruptKeyShares i) *
            linearCombAddHom err w }
    ∀ v ∈ (ProbComp.eval (spdzActiveReal C (Finset.univ : Finset (Fin 2)) x adv)).support,
      v.outcome = some (fun _ => 1) := by
  intro C x zeroS zeroT err adv v hv
  simp only [spdzActiveReal, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    ProbComp.eval_sampleEach, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    PMF.mem_support_uniformOfFintype, true_and] at hv
  rcases hv with ⟨alpha, keyShares, hk, inputs, hi, triples, ht, weights, rfl⟩
  have hkey : ∑ i : Fin 2, keyShares i = alpha := by
    rw [ProbComp.mem_support_sampleAdditiveShares_iff] at hk
    exact hk
  have hkeyI : ∑ i : (Finset.univ : Finset (Fin 2)), keyShares i.val = alpha := by
    simpa [Finset.sum_coe_sort] using hkey
  have hinputs : ∀ i, (inputs i).Valid alpha := fun i => by
    have hi' := (PMF.mem_support_pi_iff _ _).mp hi i
    simp only [sampleAuthShare, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hi'
    rcases hi' with ⟨vs, hvs, ms, hms, heq⟩
    rw [heq]
    rw [ProbComp.mem_support_sampleAdditiveShares_iff] at hvs hms
    simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, hvs, hms]
  have hinp0 : (inputs 0).secret = 0 := by
    have hi' := (PMF.mem_support_pi_iff _ _).mp hi 0
    simp only [sampleAuthShare, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hi'
    rcases hi' with ⟨vs, hvs, _, _, heq⟩
    rw [heq]
    rw [ProbComp.mem_support_sampleAdditiveShares_iff] at hvs
    exact hvs
  have htriples : ∀ g, (triples g).Valid alpha := fun g =>
    mem_support_sampleCircuitTriples_valid C alpha ht g
  have hauth := circuitPartyCheckInput_authenticFor C inputs triples adv.mulShifts adv.outShifts
    keyShares weights hinputs htriples hkey
  dsimp only at hauth
  have hsum : (∑ i : Fin 2, checkResidual (circuitPartyCheckInput
      (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts)
      keyShares weights i)) +
      (∑ i : (Finset.univ : Finset (Fin 2)), keyShares i.val) *
        linearCombAddHom err weights = 0 := by
    rw [sum_checkResidual_add_eq_zero_iff hauth, hkeyI]
    have herr : (fun l => (circuitBatchOpened
        (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts) l).value -
        (circuitBatchShares
          (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts) l).secret) = err := by
      simpa only [← circuitBatchError_apply] using
        circuitBatchError_congr C inputs (fun _ => zeroS) triples (fun _ => zeroT)
          (fun _ => (0, 0)) (fun _ => 1)
    rw [herr]
  simp only [adv, Finset.restrict, hsum, decide_true, ↓reduceIte]
  congr 1
  ext j
  fin_cases j
  simp [C, evalAuthCircuitWith, hinp0]
