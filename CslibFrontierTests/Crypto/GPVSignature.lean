/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GPVSignature
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases

/-!
# Checked witnesses for GPV salted hash-and-sign signatures

Exercises:
* Completeness `gpvSig_correct` of `gpvSigScheme` instantiated with `gpvMPTrapdoor`;
* Concrete Euclidean norm bound `gpvSIS_norm_le` for a nontrivial `SIS.IsSolution`;
* Pointwise coset-Gaussian max-probability bound `gpvCosetGaussian_apply_le`;
* Concrete `(1, 1)`-call-bounded ROM forger and two-vector `ProbComp` sampler exercising
  `gpvSisProb_eq_sisAdvantage`, `gpv_euf_cma_to_sis`, and `gpv_euf_cma_to_sisAdvantage`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.GPVSignature Cslib.Crypto.LWE.Trapdoor
open Cslib.Crypto.Protocols Cslib.Probability
open scoped NNReal

private noncomputable def testMPTrapdoor (s : ℝ) (hs : 0 < s) :
    DualRegev.GPVTrapdoor 1 (1 + 1 * 2) 2 (GPVMPTrapdoorData 1 1 2) :=
  gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs

private theorem testMPTrapdoor_short (s : ℝ) (hs : 0 < s) :
    (testMPTrapdoor s hs).SamplesShortPreimages 2 :=
  gpvMPTrapdoor_samplesShortPreimages 1 1 2 1 2 16 (by decide) s hs (by decide)

private theorem witness_gpvSig_correct (s : ℝ) (hs : 0 < s) :
    (gpvSigScheme (testMPTrapdoor s hs) Unit 2 2).Correct :=
  gpvSig_correct (testMPTrapdoor s hs) (testMPTrapdoor_short s hs)

private theorem witness_sis_norm_le :
    let A : Matrix (Fin 1) (Fin 3) (ZMod (2 ^ 2)) := Matrix.of ![![1, 1, 1]]
    let z : Fin 3 → ℤ := ![2, -2, 0]
    SIS.IsSolution A (2 * 2) z ∧ ‖gpvIntToEuclid z‖ ≤ 2 * (Real.sqrt 3 * (2 : ℕ)) := by
  intro A z
  have hsol : SIS.IsSolution A (2 * 2) z := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp [z] at h0
    · intro i
      fin_cases i <;> decide
    · funext j
      fin_cases j
      simp [Matrix.mulVec, dotProduct, A, z, Fin.sum_univ_three]
  exact ⟨hsol, gpvSIS_norm_le (w := 2) hsol⟩

example (s : ℝ) (hs : 0 < s) (A : Matrix (Fin (1 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2)))
    (t e : Fin (1 + 1 * 2) → ℤ) :
    gpvCosetGaussian A s hs t e ≤
      ENNReal.ofReal (1 / ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t)) :=
  gpvCosetGaussian_apply_le A s hs t e

private noncomputable def twoVecPreProg : ProbComp (Fin (1 + 1 * 2) → ℤ) := do
  let b ← ProbComp.uniform Bool
  return fun i : Fin (1 + 1 * 2) =>
    if b then (if i.val = 0 then 1 else if i.val = 1 then 0 else -1)
    else (if i.val = 1 then 1 else 0)

private theorem twoVecPreProg_bounded :
    ∀ e ∈ (ProbComp.eval twoVecPreProg).support, ∀ i, (e i).natAbs ≤ 2 := by
  intro e he
  supp_cases he [twoVecPreProg] with ⟨b, rfl⟩
  intro i
  cases b <;> fin_cases i <;> decide

private noncomputable def sampleConcreteForger :
    ROMSignature.Forger (Matrix (Fin (1 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2))) (Fin 2)
      (GPVSig (1 + 1 * 2) 2) (Fin 2 × GPVSalt 2) (Fin 1 → ZMod (2 ^ 2)) where
  Coins := Unit
  coins := pure ()
  forge _ _ := do
    let _ ← OracleComp.query
      (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 2) (GPVSig (1 + 1 * 2) 2)
        (Fin 1 → ZMod (2 ^ 2)))
      (Sum.inl 0)
    let _ ← OracleComp.query
      (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 2) (GPVSig (1 + 1 * 2) 2)
        (Fin 1 → ZMod (2 ^ 2)))
      (Sum.inr (1, fun _ => false))
    return (1, (fun _ => false, fun i => if i.val = 0 then 1 else 0))

private theorem sampleConcreteForger_callBounded :
    sampleConcreteForger.CallBounded 1 1 := by
  intro _ _
  refine ⟨?_, ?_⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [ROMSignature.signingCost], fun _ =>
        OracleComp.IsCostBounded.liftBind_iff.mpr
          ⟨by simp [ROMSignature.signingCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [ROMSignature.hashCost], fun _ =>
        OracleComp.IsCostBounded.liftBind_iff.mpr
          ⟨by simp [ROMSignature.hashCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

example :
    gpvSisProb 2 (ProbComp.eval twoVecPreProg) sampleConcreteForger =
      sisAdvantage (2 ^ 2) (2 * 2)
        (gpvSisSolverProbComp twoVecPreProg sampleConcreteForger (pure ())) :=
  gpvSisProb_eq_sisAdvantage twoVecPreProg sampleConcreteForger (pure ()) rfl

example (s : ℝ) (hs : 0 < s) {ε_keyGen ε_pre ε_syn p_max : ℝ≥0}
    (hkey : CloseTo
      ((ProbComp.eval (testMPTrapdoor s hs).trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin (1 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval (testMPTrapdoor s hs).trapGen).support, ∀ u,
      CloseTo
        (ProbComp.eval ((testMPTrapdoor s hs).samplePre keys.2 u))
        (gpvCondPre (ProbComp.eval twoVecPreProg) keys.1 u) ε_pre)
    (hsyn : ∀ keys ∈ (ProbComp.eval (testMPTrapdoor s hs).trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
        (gpvSyndromeDist (ProbComp.eval twoVecPreProg) keys.1) ε_syn)
    (hpmax : ∀ keys ∈ (ProbComp.eval (testMPTrapdoor s hs).trapGen).support, ∀ u e,
      gpvCondPre (ProbComp.eval twoVecPreProg) keys.1 u e ≤ p_max) :
    Game.succProbability (ROMSignature.eufCmaGame
      (gpvSigScheme (testMPTrapdoor s hs) (Fin 2) 2 2) sampleConcreteForger) ≤
      sisAdvantage (2 ^ 2) (2 * 2)
        (gpvSisSolverProbComp twoVecPreProg sampleConcreteForger (pure ())) +
        ε_keyGen + ((1 : ℕ) : ℝ≥0) * ε_pre + ((1 + 1 : ℕ) : ℝ≥0) * ε_syn +
        ((1 * (1 + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 +
        max p_max ((2 : ℝ≥0) ^ (2 * 1))⁻¹ :=
  gpv_euf_cma_to_sisAdvantage (testMPTrapdoor s hs) (testMPTrapdoor_short s hs)
    twoVecPreProg twoVecPreProg_bounded sampleConcreteForger (pure ()) rfl
    sampleConcreteForger_callBounded hkey hpre hsyn hpmax
