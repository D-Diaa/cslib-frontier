/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses for Negacyclic CRT and LPR RLWE Search-to-Decision

Exercises `CslibFrontier.Crypto.Computational.RLWE.CRT` and
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision` on explicit parameters:

1. **Concrete CRT, Galois orbit, and `rlwe_searchToDecision` witness (`d = 4, q = 17, ζ = 2`)**:
   verifies `2 * 4 ∣ 17 - 1`, `2 ^ 4 = -1`, CRT root vector `![2, 8, 15, 9]`, `negacyclicCRTEquiv`
   multiplicativity and inversion, transitive Galois slot permutation `0 ↦ 0, 1, 2, 3`,
   Galois invariance `isGaloisInvariant_of_iid_symm` for ternary noise `{-1, 0, 1}`, and
   instantiation of `rlwe_searchToDecision` with a concrete 1-sample distinguisher (`advantage ≥
   1 / 120000`) at `N = 10 ^ 16` achieving failure bound `< 1`.
2. **Negative boundary refutations**: shows that asymmetric point-mass noise `PMF.pure negacyclicX`
   violates `IsGaloisInvariant` (`tau_3(X) = X^3 ≠ X`), and that `q = 2` fails the prime splitting
   condition `2 * 2^1 ∣ q - 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.RLWESearchToDecision

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open scoped NNReal

private def witnessTernarySet : Finset (ZMod 17) := {-1, 0, 1}

private noncomputable def witnessTernaryPMF : PMF (ZMod 17) :=
  PMF.uniformOfFinset witnessTernarySet (by decide)

private theorem witnessTernaryPMF_symm (x : ZMod 17) :
    witnessTernaryPMF (-x) = witnessTernaryPMF x := by
  have hmem : (-x ∈ witnessTernarySet) ↔ (x ∈ witnessTernarySet) := by
    simp only [witnessTernarySet, Finset.mem_insert, Finset.mem_singleton,
      neg_eq_iff_eq_neg, neg_neg, neg_zero]
    tauto
  rw [witnessTernaryPMF, PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply]
  by_cases hx : x ∈ witnessTernarySet <;> simp [hmem, hx]

private def witnessDistPred (ct : Ciphertext (2 ^ 2) 17) : Bool :=
  decide (ct.mask = 0 ∧ ct.body.coeffs 0 ∈ witnessTernarySet)

private def witnessDist (B : Fin 1 → Ciphertext (2 ^ 2) 17) : ProbComp Bool :=
  pure (witnessDistPred (B 0))

private theorem witnessDist_real_prob :
    (((rlweRealBatchLaw 1 (iidPolyLaw 2 witnessTernaryPMF)).bind
        fun B => ProbComp.eval (witnessDist B)) true).toReal = 1 / (17 : ℝ) ^ 4 := by
  have h1 : (rlweRealBatchLaw 1 (iidPolyLaw 2 witnessTernaryPMF)).bind
        (fun B => ProbComp.eval (witnessDist B)) =
      (PMF.uniformOfFintype (Negacyclic (ZMod 17) (2 ^ 2))).bind fun s =>
        (rlweSampleLaw (iidPolyLaw 2 witnessTernaryPMF) s).map witnessDistPred := by
    simp only [rlweRealBatchLaw, witnessDist, ProbComp.eval_pure, PMF.bind_bind]
    refine congrArg _ (funext fun s => ?_)
    have heval := PMF.pi_map_eval (fun _ : Fin 1 =>
      rlweSampleLaw (iidPolyLaw 2 witnessTernaryPMF) s) 0
    conv_rhs => rw [← heval]
    rw [rlweBatchLaw, PMF.map_comp]
    rfl
  have hsample (s : Negacyclic (ZMod 17) (2 ^ 2)) :
      (rlweSampleLaw (iidPolyLaw 2 witnessTernaryPMF) s).map witnessDistPred =
        (PMF.uniformOfFintype (Negacyclic (ZMod 17) (2 ^ 2))).map fun a => decide (a = 0) := by
    simp only [rlweSampleLaw, pmf_norm, PMF.map]
    refine congrArg _ (funext fun a => ?_)
    have hsupp : ∀ e ∈ (iidPolyLaw 2 witnessTernaryPMF).support,
        PMF.pure (witnessDistPred ⟨a, a * s + e⟩) = PMF.pure (decide (a = 0)) := by
      intro e he
      rw [iidPolyLaw] at he
      supp_cases he with ⟨v, hv, rfl⟩
      have hv0 : v 0 ∈ witnessTernarySet := by
        simpa only [witnessTernaryPMF, PMF.mem_support_uniformOfFinset_iff] using
          (PMF.mem_support_pi_iff _ v).mp hv 0
      congr 1
      by_cases ha : a = 0
      · subst ha; simp [witnessDistPred, hv0]
      · simp [witnessDistPred, ha]
    rw [PMF.bind_congr_on_support _ _ _ hsupp, PMF.bind_const]
  rw [h1]
  simp_rw [hsample]
  rw [PMF.bind_const, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have heq : (fun a : Negacyclic (ZMod 17) (2 ^ 2) => decide (a = 0)) ⁻¹' {true} =
      {(0 : Negacyclic (ZMod 17) (2 ^ 2))} := by ext a; simp
  rw [heq, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  norm_num

private theorem witnessDist_unif_prob :
    (((rlweUniformBatchLaw (d := 2 ^ 2) (q := 17) 1).bind
        fun B => ProbComp.eval (witnessDist B)) true).toReal = 3 / (17 : ℝ) ^ 5 := by
  let R := Negacyclic (ZMod 17) (2 ^ 2)
  let T := witnessTernarySet
  have h1 : (rlweUniformBatchLaw (d := 2 ^ 2) (q := 17) 1).bind
        (fun B => ProbComp.eval (witnessDist B)) =
      (uniformCiphertext (2 ^ 2) 17).map witnessDistPred := by
    have heval := PMF.pi_map_eval (fun _ : Fin 1 => uniformCiphertext (2 ^ 2) 17) 0
    conv_rhs => rw [← heval]
    rw [rlweUniformBatchLaw, PMF.map_comp]
    simp only [witnessDist, ProbComp.eval_pure, PMF.map]
    rfl
  have hce : (PMF.uniformOfFintype R).map (fun b => b.coeffs 0) =
      PMF.uniformOfFintype (ZMod 17) := by
    calc (PMF.uniformOfFintype R).map (fun b => b.coeffs 0)
        = ((PMF.uniformOfFintype R).map Negacyclic.coeffsEquiv).map (fun v => v 0) := by
            rw [PMF.map_comp]; rfl
      _ = (PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype (ZMod 17)).map (fun v => v 0) := by
          rw [PMF.uniformOfFintype_map_equiv, PMF.pi_uniformOfFintype]
      _ = PMF.uniformOfFintype (ZMod 17) := PMF.pi_map_eval _ 0
  have hprod : ((uniformCiphertext (2 ^ 2) 17).map witnessDistPred) true =
      ((PMF.uniformOfFintype R) 0) *
        ((PMF.uniformOfFintype (ZMod 17)).map (fun x => decide (x ∈ T))) true := by
    rw [uniformCiphertext, PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.map_bind,
      PMF.bind_apply, tsum_eq_single (0 : R)]
    · rw [PMF.map_comp, ← hce, PMF.map_comp]; rfl
    · intro a ha
      have hzero :
          ((PMF.uniformOfFintype R).map (fun b => (⟨a, b⟩ : Ciphertext (2 ^ 2) 17))).map
              witnessDistPred true = 0 := by
        rw [PMF.map_comp, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
        rintro ⟨b, _, hb⟩
        simp [witnessDistPred, ha] at hb
      rw [PMF.map_comp] at hzero ⊢
      exact mul_eq_zero_of_right ((PMF.uniformOfFintype R) a) hzero
  rw [h1, hprod, ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
    Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, ZMod.card]
  have heq : (Finset.univ.filter fun x : ZMod 17 =>
      x ∈ (fun x => decide (x ∈ T)) ⁻¹' {true}) = T := by ext x; simp
  have hcard : T.card = 3 := by decide
  rw [heq, hcard]
  norm_num

private theorem witnessDist_advantage_ge :
    (1 / 120000 : ℝ) ≤
      (rlweDecisionAdvantage 1 (iidPolyLaw 2 witnessTernaryPMF) witnessDist : ℝ) := by
  rw [rlweDecisionAdvantage, Cslib.Crypto.Game.coe_advantage,
    Cslib.Crypto.Game.coe_succProbability, Cslib.Crypto.Game.coe_succProbability,
    witnessDist_real_prob, witnessDist_unif_prob]
  norm_num

private theorem witness_two_pow_eq_neg_one : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by decide

/-- Concrete non-vacuity witness at `d = 4` (`m = 2`), prime splitting modulus `q = 17`, and
primitive `8`-th root `ζ = 2` (CRT roots `![2, 8, 15, 9]`). -/
example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) witness_two_pow_eq_neg_one
    let Φ := negacyclicCRTEquiv (2 : ZMod 17) hprim
    let a : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, 3, 4]
    let b : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![5, 0, 1, 2]
    ((2 * 4 ∣ 17 - 1) ∧ (2 : ZMod 17) ^ (2 ^ 2) = -1 ∧
      (fun j : Fin 4 => (2 : ZMod 17) ^ (2 * j.val + 1)) = ![2, 8, 15, 9]) ∧
    (Φ (a * b) = Φ a * Φ b ∧ Φ.symm (Φ a) = a) ∧
    ((∀ i j : Fin 4, ∃ (k : ℕ) (hk : Odd k), k < 2 * 4 ∧ slotPerm 4 k hk i = j) ∧
      slotPerm 4 1 odd_one 0 = 0 ∧ slotPerm 4 3 ⟨1, rfl⟩ 0 = 1 ∧
      slotPerm 4 5 ⟨2, rfl⟩ 0 = 2 ∧ slotPerm 4 7 ⟨3, rfl⟩ 0 = 3) ∧
    IsGaloisInvariant (iidPolyLaw 2 witnessTernaryPMF) ∧
    (∃ solver : (Fin (rlweS2DSamples (2 ^ 2) 17 (10 ^ 16) 1) → Ciphertext (2 ^ 2) 17) →
        ProbComp (Negacyclic (ZMod 17) (2 ^ 2)),
      2 * (2 ^ 2 : ℝ) * 17 *
          Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2) < 1 ∧
      ∀ s : Negacyclic (ZMod 17) (2 ^ 2),
        (((rlweBatchLaw (rlweS2DSamples (2 ^ 2) 17 (10 ^ 16) 1)
            (iidPolyLaw 2 witnessTernaryPMF) s).bind
            fun P => ProbComp.eval (solver P)).toOuterMeasure {s' | s' ≠ s}).toReal ≤
          2 * (2 ^ 2 : ℝ) * 17 *
            Real.exp (-((10 ^ 16 : ℕ) : ℝ) *
              ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2)) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) witness_two_pow_eq_neg_one
  have hχ : IsGaloisInvariant (iidPolyLaw 2 witnessTernaryPMF) :=
    isGaloisInvariant_of_iid_symm witnessTernaryPMF witnessTernaryPMF_symm
  refine ⟨⟨by decide, witness_two_pow_eq_neg_one, ?_⟩,
    ⟨map_mul _ _ _, RingEquiv.symm_apply_apply _ _⟩,
    ⟨galois_transitive_on_slots 2, by decide, by decide, by decide, by decide⟩, hχ, ?_⟩
  · funext j; fin_cases j <;> decide
  · obtain ⟨solver, hsolver⟩ := rlwe_searchToDecision_concrete (2 : ZMod 17) hprim
      (iidPolyLaw 2 witnessTernaryPMF) hχ witnessDist (ε := 1 / 120000) (by norm_num)
      witnessDist_advantage_ge (10 ^ 16)
    refine ⟨solver, ?_, hsolver⟩
    have hexp_arg :
        -(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2 ≤ -(5000 : ℝ) := by
      norm_num
    have hexp : Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2) ≤
        1 / 5001 := by
      calc Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2)
          ≤ Real.exp (-(5000 : ℝ)) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp 5000)⁻¹ := Real.exp_neg 5000
        _ ≤ (5001 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (5000 : ℝ)])
        _ = 1 / 5001 := (one_div _).symm
    nlinarith

/-- Negative boundary: asymmetric point-mass noise supported on `X` is NOT Galois-invariant, since
`τ_3(X) = X^3 ≠ X`. -/
example :
    ¬ IsGaloisInvariant (PMF.pure (negacyclicX (R := ZMod 17) (d := 2 ^ 2))) := by
  intro hinv
  have hmap := hinv 3 ⟨1, rfl⟩
  simp only [pmf_norm] at hmap
  have heq : galoisAutomorph (R := ZMod 17) (d := 2 ^ 2) 3 ⟨1, rfl⟩ negacyclicX = negacyclicX := by
    have hv := congrFun (congrArg DFunLike.coe hmap) negacyclicX
    simpa [PMF.pure_apply, eq_comm] using hv
  have hne : galoisAutomorph (R := ZMod 17) (d := 2 ^ 2) 3 ⟨1, rfl⟩ negacyclicX ≠ negacyclicX := by
    decide
  exact hne heq

/-- Negative boundary: `q = 2` fails the prime splitting condition `2 * 2^1 ∣ q - 1` and admits no
primitive `4`-th root of unity in `ZMod 2`. -/
example :
    ¬ (2 * 2 ^ 1 ∣ 2 - 1) ∧ ¬ ∃ ζ : ZMod 2, IsPrimitiveRoot ζ (2 * 2 ^ 1) := by
  refine ⟨by decide, fun ⟨ζ, hζ⟩ => ?_⟩
  have h1 : ζ = 1 := by
    have hmul : ζ ^ (2 * 2 ^ 1) = 1 := hζ.pow_eq_one
    fin_cases ζ
    · exact absurd hmul (by decide)
    · rfl
  subst h1
  have hord := hζ.eq_orderOf
  simp [orderOf_one] at hord

/-- Checked API exercise of public CRT, Galois-transport, and search-to-decision theorems. -/
example :
    (∃ solver : (Fin (rlweS2DSamples (2 ^ 2) 17 (10 ^ 16) 1) → Ciphertext (2 ^ 2) 17) →
        ProbComp (Negacyclic (ZMod 17) (2 ^ 2)),
      1 - 2 * (2 ^ 2 : ℝ) * ((17 : ℕ) : ℝ) *
          Real.exp (-((10 ^ 16 : ℕ) : ℝ) * ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2) ≤
        Cslib.Crypto.Game.succProbability
          ((PMF.uniformOfFintype (Negacyclic (ZMod 17) (2 ^ 2))).bind fun s =>
            (rlweBatchLaw (rlweS2DSamples (2 ^ 2) 17 (10 ^ 16) 1)
              (iidPolyLaw 2 witnessTernaryPMF) s).bind fun P =>
                (ProbComp.eval (solver P)).map fun s' => decide (s' = s))) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) witness_two_pow_eq_neg_one
  have hχ : IsGaloisInvariant (iidPolyLaw 2 witnessTernaryPMF) :=
    isGaloisInvariant_of_iid_symm witnessTernaryPMF witnessTernaryPMF_symm
  have _ := negacyclicEval_eq_dft (2 : ZMod 17) witness_two_pow_eq_neg_one
  have _ := negacyclicEval_eq_vandermonde (2 : ZMod 17) witness_two_pow_eq_neg_one
  have _ := galoisAutomorph_crt_permute (2 : ZMod 17) witness_two_pow_eq_neg_one 3 ⟨1, rfl⟩
  have _ := galoisRingEquiv_apply (R := ZMod 17) 2 3 ⟨1, rfl⟩
  have _ := rlweSampleLaw_eq_shiftCtLaw (iidPolyLaw 2 witnessTernaryPMF)
    (0 : Negacyclic (ZMod 17) (2 ^ 2))
  have _ := rlweHybridLaw_zero (2 : ZMod 17) hprim 0 (iidPolyLaw 2 witnessTernaryPMF)
  have _ := rlweHybridLaw_last (2 : ZMod 17) hprim 0 (iidPolyLaw 2 witnessTernaryPMF)
  have _ := slot_shift_real_and_hybrid (2 : ZMod 17) hprim 0 (iidPolyLaw 2 witnessTernaryPMF) 0 0
  have _ := rlweSampleLaw_map_aut hχ 3 ⟨1, rfl⟩ 0
  have _ := rlweSampleLaw_map_rerandomize (iidPolyLaw 2 witnessTernaryPMF) 0 0
  have _ := rlweDecisionAdvantage_eq_moduleLWE (iidPolyLaw 2 witnessTernaryPMF) witnessDist
  exact rlwe_searchToDecision_uniform_concrete (2 : ZMod 17) hprim
    (iidPolyLaw 2 witnessTernaryPMF) hχ witnessDist (ε := 1 / 120000) (by norm_num)
    witnessDist_advantage_ge (10 ^ 16)

end CslibFrontierTests.Crypto.RLWESearchToDecision
