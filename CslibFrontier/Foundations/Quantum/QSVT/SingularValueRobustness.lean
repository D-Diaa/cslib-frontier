/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.QSVT.BlockEncoding
public import CslibFrontier.Foundations.Quantum.QSVT.QSPPolynomials
public import CslibFrontier.Foundations.Quantum.QSVT.QuantumSignalProcessing
public import CslibFrontier.Foundations.Quantum.QSVT.SingularValueTransformation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QSVT Perturbation Robustness and Block-Encoding Error Transfer

This module proves **Lemma 22** of Gilyén, Su, Low, and Wiebe
([GilyenSuLowWiebe2019], §3.3, pp. 23–24) and transfers block-encoding approximation error through
real-polynomial QSVT:

* `Cslib.Quantum.QSVT.l2_opNorm_svTransform_sub_le_sqrt`: for a degree-`≤ d` polynomial `P`
  (`1 ≤ d`) satisfying Theorem 4 / Corollary 8 and contractions `A, Atilde` (`‖A‖ ≤ 1`,
  `‖Atilde‖ ≤ 1`), `‖P^{(SV)}(A) - P^{(SV)}(Atilde)‖ ≤ 4 d √‖A - Atilde‖`.
* `Cslib.Quantum.QSVT.l2_opNorm_svTransform_sub_le_sqrt_natDegree`: exact `P.natDegree` version of
  Lemma 22.
* `Cslib.Quantum.QSVT.qspRealBlockUnitary`,
  `Cslib.Quantum.QSVT.IsBlockEncoding.svTransform_of_real`:
  error transfer through Corollary 18 QSVT gives a
  `(1, Bool × κ, (false, k₀), 4 d √(ε / α))`-block-encoding of `P_R^{(SV)}(A / α)`.
-/

public section

namespace Cslib.Quantum.QSVT

open Matrix Finset
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

private def pairSumEquiv (ι : Type*) : (Bool × Bool) × ι ≃ Bool × (ι ⊕ ι) where
  toFun p := (p.1.1, if p.1.2 then Sum.inr p.2 else Sum.inl p.2)
  invFun q := match q.2 with
    | Sum.inl i => ((q.1, false), i)
    | Sum.inr i => ((q.1, true), i)
  left_inv p := by rcases p with ⟨⟨_, b⟩, _⟩; cases b <;> rfl
  right_inv q := by rcases q with ⟨_, _ | _⟩ <;> rfl

private noncomputable def halmosPairUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Δ : Matrix ι ι ℂ) :
    Matrix ((Bool × Bool) × ι) ((Bool × Bool) × ι) ℂ :=
  (halmosUnitary (fromBlocks A 0 0 Δ) 1).reindex
    (pairSumEquiv ι).symm (pairSumEquiv ι).symm

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma halmosPairUnitary_mem_unitaryGroup {A Δ : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1)
    (hΔ : ‖Δ‖ ≤ 1) :
    halmosPairUnitary A Δ ∈ unitaryGroup ((Bool × Bool) × ι) ℂ := by
  have hblk_norm : ‖fromBlocks A 0 0 Δ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)]
    let v1 : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => v.ofLp (Sum.inl i))
    let v2 : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => v.ofLp (Sum.inr i))
    have hsplit : ‖v‖ ^ 2 = ‖v1‖ ^ 2 + ‖v2‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, v1, v2]
    have hmul : ‖(toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap
        (fromBlocks A 0 0 Δ) v‖ ^ 2 =
        ‖(toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap A v1‖ ^ 2 +
        ‖(toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap Δ v2‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
        (Finset.sum_congr rfl fun i _ => ?_)
      · congr 1
        simp [mulVec, dotProduct, v1]
      · congr 1
        simp [mulVec, dotProduct, v2]
    have hA_le :=
      ((toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap A).le_opNorm v1
    have hΔ_le :=
      ((toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap Δ).le_opNorm v2
    rw [← Matrix.l2_opNorm_def] at hA_le hΔ_le
    have h1 : ‖(toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap A v1‖ ^ 2 ≤
        ‖v1‖ ^ 2 := by
      calc ‖(toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap A v1‖ ^ 2
          ≤ (‖A‖ * ‖v1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA_le 2
        _ ≤ (1 * ‖v1‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) 2
        _ = ‖v1‖ ^ 2 := by ring
    have h2 : ‖(toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap Δ v2‖ ^ 2 ≤
        ‖v2‖ ^ 2 := by
      calc ‖(toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap Δ v2‖ ^ 2
          ≤ (‖Δ‖ * ‖v2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ_le 2
        _ ≤ (1 * ‖v2‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hΔ (norm_nonneg _)) 2
        _ = ‖v2‖ ^ 2 := by ring
    rw [hmul, hsplit]
    exact add_le_add h1 h2
  change (halmosUnitary (fromBlocks A 0 0 Δ) 1).submatrix (pairSumEquiv ι) (pairSumEquiv ι) ∈
    unitaryGroup ((Bool × Bool) × ι) ℂ
  exact submatrix_equiv_mem_unitary.mpr (halmosUnitary_mem_unitaryGroup zero_le_one hblk_norm)

private lemma blockExtract_halmosPairUnitary (A Δ : Matrix ι ι ℂ) :
    blockExtract (false, false) (halmosPairUnitary A Δ) = A := by
  ext i j
  have h1 := congrFun (congrFun (blockExtract_halmosUnitary_of_ne_zero (fromBlocks A 0 0 Δ)
    one_ne_zero) (Sum.inl i)) (Sum.inl j)
  simpa [blockExtract_apply, halmosPairUnitary, pairSumEquiv] using h1

private noncomputable def twoRot (ε : ℝ) : Matrix Bool Bool ℂ :=
  of fun a b =>
    match a, b with
    | false, false => (Real.sqrt (1 / (1 + ε)) : ℂ)
    | false, true  => -(Real.sqrt (ε / (1 + ε)) : ℂ)
    | true,  false => (Real.sqrt (ε / (1 + ε)) : ℂ)
    | true,  true  => (Real.sqrt (1 / (1 + ε)) : ℂ)

private lemma twoRot_mem_unitaryGroup {ε : ℝ} (hε : 0 ≤ ε) :
    twoRot ε ∈ unitaryGroup Bool ℂ := by
  have h1ε : 0 < 1 + ε := by linarith
  have h1εc : (1 + (ε : ℂ)) ≠ 0 := by exact_mod_cast h1ε.ne'
  have hc2 : (Real.sqrt (1 / (1 + ε)) : ℂ) ^ 2 = (1 / (1 + ε) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hs2 : (Real.sqrt (ε / (1 + ε)) : ℂ) ^ 2 = ((ε : ℂ) / (1 + ε)) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hc_star : star (Real.sqrt (1 / (1 + ε)) : ℂ) = (Real.sqrt (1 / (1 + ε)) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hs_star : star (Real.sqrt (ε / (1 + ε)) : ℂ) = (Real.sqrt (ε / (1 + ε)) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsum1 : (1 / (1 + (ε : ℂ))) + ((ε : ℂ) / (1 + ε)) = 1 := by
    field_simp [h1εc]
  rw [mem_unitaryGroup_iff]
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, twoRot, Matrix.of_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_neg, hc_star,
      hs_star]
  · linear_combination hc2 + hs2 + hsum1
  · ring
  · ring
  · linear_combination hs2 + hc2 + hsum1

private lemma l2_opNorm_twoRot_sub_one_le {ε : ℝ} (hε : 0 ≤ ε) :
    ‖twoRot ε - 1‖ ≤ Real.sqrt ε := by
  have h1ε : 0 < 1 + ε := by linarith
  set c := Real.sqrt (1 / (1 + ε))
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 / (1 + ε) := Real.sq_sqrt (by positivity)
  have hbound : 2 - 2 * c ≤ ε := by
    suffices hsq : 2 - ε ≤ 2 * c by linarith
    by_cases h2 : 2 ≤ ε
    · exact (sub_nonpos.mpr h2).trans (by positivity)
    · have hdiff : (2 * c) ^ 2 - (2 - ε) ^ 2 = ε ^ 2 * (3 - ε) / (1 + ε) := by
        rw [mul_pow, hc2]; field_simp; ring
      have hpos : 0 ≤ (2 * c) ^ 2 - (2 - ε) ^ 2 := by
        rw [hdiff]; exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) h1ε.le
      nlinarith
  have hRR : (twoRot ε - 1)ᴴ * (twoRot ε - 1) =
      ((2 - 2 * c : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    have hU : (twoRot ε)ᴴ * twoRot ε = 1 := (mem_unitaryGroup_iff').mp (twoRot_mem_unitaryGroup hε)
    have hsum : (twoRot ε)ᴴ + twoRot ε = ((2 * c : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
      ext a b
      cases a <;> cases b <;>
        simp only [Matrix.add_apply, conjTranspose_apply, twoRot, Matrix.of_apply,
          Matrix.smul_apply, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          smul_eq_mul, mul_one, mul_zero, Complex.star_def, map_neg, Complex.conj_ofReal] <;>
        push_cast <;> ring
    calc (twoRot ε - 1)ᴴ * (twoRot ε - 1)
        = (twoRot ε)ᴴ * twoRot ε - ((twoRot ε)ᴴ + twoRot ε) + 1 := by
            simp only [conjTranspose_sub, conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_one, Matrix.one_mul]
            noncomm_ring
      _ = ((2 - 2 * c : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
            rw [hU, hsum]
            ext a b
            cases a <;> cases b <;> simp <;> ring
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)), mul_pow,
    Real.sq_sqrt hε]
  conv_lhs =>
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ a : Bool, ‖((twoRot ε - 1) *ᵥ v.ofLp) a‖ ^ 2
  rw [Matrix.sum_norm_sq_mulVec_eq_re_dotProduct, hRR, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul]
  change (((2 - 2 * c : ℝ) : ℂ) * (star v.ofLp ⬝ᵥ v.ofLp)).re ≤ ε * ‖v‖ ^ 2
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (2 - 2 * c) * RCLike.re (star v.ofLp ⬝ᵥ v.ofLp) ≤ ε * ‖v‖ ^ 2
  rw [Matrix.re_star_dotProduct_self, ← EuclideanSpace.norm_sq_eq]
  exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

private lemma blockExtract_halmosPairUnitary_rot {ε : ℝ} (hε : 0 ≤ ε) (A Δ : Matrix ι ι ℂ) :
    let W : Matrix ((Bool × Bool) × ι) ((Bool × Bool) × ι) ℂ :=
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ twoRot ε) ⊗ₖ (1 : Matrix ι ι ℂ)
    blockExtract (false, false) (Wᴴ * halmosPairUnitary A Δ * W) =
      ((1 / (1 + ε) : ℝ) : ℂ) • A + ((ε / (1 + ε) : ℝ) : ℂ) • Δ := by
  intro W
  have h1ε : 0 ≤ 1 + ε := by linarith
  have hc2 : (Real.sqrt (1 / (1 + ε)) : ℂ) * (Real.sqrt (1 / (1 + ε)) : ℂ) =
      ((1 / (1 + ε) : ℝ) : ℂ) := by
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hs2 : (Real.sqrt (ε / (1 + ε)) : ℂ) * (Real.sqrt (ε / (1 + ε)) : ℂ) =
      ((ε / (1 + ε) : ℝ) : ℂ) := by
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hU_entry : ∀ b₁ b₂ : Bool, ∀ p q : ι,
      halmosPairUnitary A Δ ((false, b₁), p) ((false, b₂), q) =
        fromBlocks A 0 0 Δ (if b₁ then Sum.inr p else Sum.inl p)
          (if b₂ then Sum.inr q else Sum.inl q) := by
    intro b₁ b₂ p q
    have h1 := congrFun (congrFun (blockExtract_halmosUnitary_of_ne_zero (fromBlocks A 0 0 Δ)
      one_ne_zero) (if b₁ then Sum.inr p else Sum.inl p))
      (if b₂ then Sum.inr q else Sum.inl q)
    simpa [blockExtract_apply, halmosPairUnitary, pairSumEquiv] using h1
  have hW_col : ∀ b₁ b₂ : Bool, ∀ p q : ι,
      W ((b₁, b₂), p) ((false, false), q) =
        if b₁ then 0 else
          if p = q then
            (if b₂ then (Real.sqrt (ε / (1 + ε)) : ℂ) else (Real.sqrt (1 / (1 + ε)) : ℂ))
          else 0 := by
    intro b₁ b₂ p q
    cases b₁ <;> cases b₂ <;> by_cases hpq : p = q <;>
      simp [W, kroneckerMap_apply, twoRot, hpq]
  ext i j
  simp only [blockExtract_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    conjTranspose_apply, hW_col, Bool.false_eq_true, ↓reduceIte, apply_ite star, star_zero,
    Complex.star_def, Complex.conj_ofReal, zero_mul, mul_zero, ite_mul, mul_ite,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, hU_entry, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, add_zero,
    zero_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination Δ i j * hs2 + A i j * hc2

private lemma svTransform_step_le_sqrt_of_qspReflect {d : ℕ} (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ))
    {ε : ℝ} (hε : 0 ≤ ε) {A Δ : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hΔ : ‖Δ‖ ≤ 1) :
    let B : Matrix ι ι ℂ := ((1 / (1 + ε) : ℝ) : ℂ) • A + ((ε / (1 + ε) : ℝ) : ℂ) • Δ
    (¬Even d → ‖svTransformOdd (fun x => P.eval (x : ℂ)) A -
      svTransformOdd (fun x => P.eval (x : ℂ)) B‖ ≤ 2 * (d : ℝ) * Real.sqrt ε) ∧
    (Even d → ‖svTransformEven (fun x => P.eval (x : ℂ)) A -
      svTransformEven (fun x => P.eval (x : ℂ)) B‖ ≤ 2 * (d : ℝ) * Real.sqrt ε) := by
  intro B
  set U := halmosPairUnitary A Δ
  set W : Matrix ((Bool × Bool) × ι) ((Bool × Bool) × ι) ℂ :=
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ twoRot ε) ⊗ₖ (1 : Matrix ι ι ℂ)
  set Ubar := Wᴴ * U * W
  have hU_unit : U ∈ unitaryGroup ((Bool × Bool) × ι) ℂ :=
    halmosPairUnitary_mem_unitaryGroup hA hΔ
  have hW_unit : W ∈ unitaryGroup ((Bool × Bool) × ι) ℂ :=
    kronecker_mem_unitary (kronecker_mem_unitary (by simp) (twoRot_mem_unitaryGroup hε)) (by simp)
  have hWh_unit : Wᴴ ∈ unitaryGroup ((Bool × Bool) × ι) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hW_unit
  have hUbar_unit : Ubar ∈ unitaryGroup ((Bool × Bool) × ι) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hWh_unit hU_unit) hW_unit
  have hW_sub : ‖W - 1‖ ≤ Real.sqrt ε := by
    have hsub : W - 1 =
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (twoRot ε - 1)) ⊗ₖ (1 : Matrix ι ι ℂ) := by
      ext ⟨⟨a₁, a₂⟩, i⟩ ⟨⟨b₁, b₂⟩, j⟩
      by_cases ha : a₁ = b₁ <;> by_cases hb : a₂ = b₂ <;> by_cases hij : i = j <;>
        simp [W, kroneckerMap_apply, ha, hb, hij]
    rw [hsub]
    exact (Matrix.l2_opNorm_kronecker_one_le _).trans
      ((Matrix.l2_opNorm_one_kronecker_le _).trans (l2_opNorm_twoRot_sub_one_le hε))
  have hU_sub : ‖U - Ubar‖ ≤ 2 * Real.sqrt ε := by
    have hdiff : U - Ubar = (1 - Wᴴ) * U + Wᴴ * U * (1 - W) := by
      dsimp [Ubar]
      noncomm_ring
    have hWh_sub : ‖1 - Wᴴ‖ = ‖W - 1‖ := by
      nth_rw 1 [← conjTranspose_one]
      rw [← conjTranspose_sub, l2_opNorm_conjTranspose, norm_sub_rev]
    have hU1 : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup hU_unit
    have hWhU1 : ‖Wᴴ * U‖ ≤ 1 := (l2_opNorm_mul _ _).trans <|
      (mul_le_mul (l2_opNorm_le_one_of_mem_unitaryGroup hWh_unit) hU1 (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    calc ‖U - Ubar‖
        = ‖(1 - Wᴴ) * U + Wᴴ * U * (1 - W)‖ := by rw [hdiff]
      _ ≤ ‖1 - Wᴴ‖ * ‖U‖ + ‖Wᴴ * U‖ * ‖1 - W‖ :=
          (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _))
      _ ≤ ‖W - 1‖ * 1 + 1 * ‖W - 1‖ := by
          rw [hWh_sub, norm_sub_rev]
          exact add_le_add (mul_le_mul_of_nonneg_left hU1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hWhU1 (norm_nonneg _))
      _ ≤ 2 * Real.sqrt ε := by linarith [hW_sub]
  let P₀ := OrthogonalProj.ancilla (κ := Bool × Bool) (ι := ι) (false, false)
  have hseq := l2_opNorm_altPhaseSeq_sub_le hU_unit hUbar_unit P₀ P₀ Φ
  have hblk_diff : ‖blockExtract (false, false)
      (altPhaseSeq U P₀ P₀ Φ - altPhaseSeq Ubar P₀ P₀ Φ)‖ ≤ 2 * (d : ℝ) * Real.sqrt ε := by
    calc ‖blockExtract (false, false) (altPhaseSeq U P₀ P₀ Φ - altPhaseSeq Ubar P₀ P₀ Φ)‖
        ≤ ‖altPhaseSeq U P₀ P₀ Φ - altPhaseSeq Ubar P₀ P₀ Φ‖ := l2_opNorm_blockExtract_le _ _
      _ ≤ (d : ℝ) * ‖U - Ubar‖ := hseq
      _ ≤ (d : ℝ) * (2 * Real.sqrt ε) :=
          mul_le_mul_of_nonneg_left hU_sub (Nat.cast_nonneg _)
      _ = 2 * (d : ℝ) * Real.sqrt ε := by ring
  have hblk_sub : blockExtract (false, false) (altPhaseSeq U P₀ P₀ Φ - altPhaseSeq Ubar P₀ P₀ Φ) =
      blockExtract (false, false) (altPhaseSeq U P₀ P₀ Φ) -
        blockExtract (false, false) (altPhaseSeq Ubar P₀ P₀ Φ) := by
    ext i j; simp [blockExtract_apply]
  have hBU : blockExtract (false, false) U = A := blockExtract_halmosPairUnitary A Δ
  have hBUbar : blockExtract (false, false) Ubar = B := blockExtract_halmosPairUnitary_rot hε A Δ
  constructor
  · intro hnot
    have hodd : Odd d := Nat.not_even_iff_odd.mp hnot
    have h1 := blockExtract_altPhaseSeq_odd hU_unit (false, false) hodd P Φ hΦ
    have h2 := blockExtract_altPhaseSeq_odd hUbar_unit (false, false) hodd P Φ hΦ
    rw [hBU] at h1
    rw [hBUbar] at h2
    rwa [hblk_sub, h1, h2] at hblk_diff
  · intro hev
    have h1 := blockExtract_altPhaseSeq_even hU_unit (false, false) hev P Φ hΦ
    have h2 := blockExtract_altPhaseSeq_even hUbar_unit (false, false) hev P Φ hΦ
    rw [hBU] at h1
    rw [hBUbar] at h2
    rwa [hblk_sub, h1, h2] at hblk_diff

private lemma triangle_sub_mid {M : Type*} [SeminormedAddCommGroup M] (a b m : M) {C : ℝ}
    (h1 : ‖a - m‖ ≤ C) (h2 : ‖b - m‖ ≤ C) : ‖a - b‖ ≤ 2 * C := by
  calc ‖a - b‖ = ‖(a - m) - (b - m)‖ := by congr 1; abel
    _ ≤ ‖a - m‖ + ‖b - m‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add h1 h2
    _ = 2 * C := by ring

private lemma svTransform_sub_le_sqrt_of_qspReflect {d : ℕ} (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ))
    {A Atilde : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hAtilde : ‖Atilde‖ ≤ 1) :
    (¬Even d → ‖svTransformOdd (fun x => P.eval (x : ℂ)) A -
      svTransformOdd (fun x => P.eval (x : ℂ)) Atilde‖ ≤
        4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖) ∧
    (Even d → ‖svTransformEven (fun x => P.eval (x : ℂ)) A -
      svTransformEven (fun x => P.eval (x : ℂ)) Atilde‖ ≤
        4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖) := by
  by_cases hEq : A = Atilde
  · subst hEq
    constructor <;> intro _ <;> simp
  · set ε := ‖A - Atilde‖
    have hε : 0 < ε := norm_sub_pos_iff.mpr hEq
    set Δ := ((ε⁻¹ : ℝ) : ℂ) • (Atilde - A)
    have hΔ : ‖Δ‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), norm_sub_rev,
        inv_mul_cancel₀ hε.ne']
    have hB1 : ((1 / (1 + ε) : ℝ) : ℂ) • A + ((ε / (1 + ε) : ℝ) : ℂ) • Δ =
        ((1 / (1 + ε) : ℝ) : ℂ) • Atilde := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Δ]
      have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      have h1εc : (1 + (ε : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + ε : ℝ) ≠ 0)
      push_cast
      field_simp
      ring
    have hB2 : ((1 / (1 + ε) : ℝ) : ℂ) • Atilde + ((ε / (1 + ε) : ℝ) : ℂ) • (0 : Matrix ι ι ℂ) =
        ((1 / (1 + ε) : ℝ) : ℂ) • Atilde := by
      simp
    have hstep1 := svTransform_step_le_sqrt_of_qspReflect P Φ hΦ hε.le hA hΔ
    have hstep2 := svTransform_step_le_sqrt_of_qspReflect P Φ hΦ hε.le hAtilde
      (by simp : ‖(0 : Matrix ι ι ℂ)‖ ≤ 1)
    rw [hB1] at hstep1
    rw [hB2] at hstep2
    constructor
    · intro hodd
      exact (triangle_sub_mid _ _ _ (hstep1.1 hodd) (hstep2.1 hodd)).trans_eq (by ring)
    · intro hev
      exact (triangle_sub_mid _ _ _ (hstep1.2 hev) (hstep2.2 hev)).trans_eq (by ring)

/-- **Robustness of singular value transformation** ([GilyenSuLowWiebe2019], Lemma 22,
pp. 23–24): for a degree-`d` polynomial `P ∈ ℂ[X]` (`1 ≤ d`) satisfying Theorem 4 / Corollary 8
and any contraction matrices `A, Atilde` (`‖A‖ ≤ 1`, `‖Atilde‖ ≤ 1`),
`‖P^{(SV)}(A) - P^{(SV)}(Atilde)‖ ≤ 4 d √‖A - Atilde‖`. -/
theorem l2_opNorm_svTransform_sub_le_sqrt {d : ℕ} (hd : 1 ≤ d) (P : Polynomial ℂ)
    (hP_deg : P.natDegree ≤ d) (hP_par : HasParity P d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖)
    (hP_imag : Even d → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖)
    {A Atilde : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hAtilde : ‖Atilde‖ ≤ 1) :
    (Odd d → ‖svTransformOdd (fun x => P.eval (x : ℂ)) A -
      svTransformOdd (fun x => P.eval (x : ℂ)) Atilde‖ ≤
        4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖) ∧
    (Even d → ‖svTransformEven (fun x => P.eval (x : ℂ)) A -
      svTransformEven (fun x => P.eval (x : ℂ)) Atilde‖ ≤
        4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖) := by
  obtain ⟨Φ, hΦ, _, _⟩ := exists_qspReflect_of_P hd P hP_deg hP_par hP_le hP_ge hP_imag
  have hsub := svTransform_sub_le_sqrt_of_qspReflect P Φ hΦ hA hAtilde
  exact ⟨fun hodd => hsub.1 (Nat.not_even_iff_odd.mpr hodd), fun hev => hsub.2 hev⟩

/-- **Exact `P.natDegree` formulation of Lemma 22** ([GilyenSuLowWiebe2019], Lemma 22, pp. 23–24):
if `P ∈ ℂ[X]` satisfies the Corollary 8 conditions at some length `1 ≤ d` (so `P` has the parity
of `P.natDegree` when `P.natDegree > 0`, and is a unit constant when `P.natDegree = 0`), then
`‖P^{(SV)}(A) - P^{(SV)}(Atilde)‖ ≤ 4 * P.natDegree * √‖A - Atilde‖`. -/
theorem l2_opNorm_svTransform_sub_le_sqrt_natDegree {d : ℕ} (P : Polynomial ℂ)
    (_hP_deg : P.natDegree ≤ d) (hP_par : HasParity P d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖)
    (hP_imag : Even d → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖)
    {A Atilde : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hAtilde : ‖Atilde‖ ≤ 1) :
    (Odd P.natDegree → ‖svTransformOdd (fun x => P.eval (x : ℂ)) A -
      svTransformOdd (fun x => P.eval (x : ℂ)) Atilde‖ ≤
        4 * (P.natDegree : ℝ) * Real.sqrt ‖A - Atilde‖) ∧
    (Even P.natDegree → ‖svTransformEven (fun x => P.eval (x : ℂ)) A -
      svTransformEven (fun x => P.eval (x : ℂ)) Atilde‖ ≤
        4 * (P.natDegree : ℝ) * Real.sqrt ‖A - Atilde‖) := by
  have hP_nz : P ≠ 0 := by
    intro h0
    have h1 := hP_ge 1 (by norm_num)
    simp [h0] at h1
    norm_num at h1
  have hpar_deg : HasParity P P.natDegree := by
    have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_nz
    have hmod : P.natDegree % 2 = d % 2 := by
      by_contra hne
      exact hlead (hP_par P.natDegree hne)
    exact hP_par.mod_two hmod.symm
  by_cases hn0 : P.natDegree = 0
  · constructor
    · intro hodd
      rw [hn0] at hodd
      exact absurd hodd (by decide)
    · intro _
      have hPQ : P = (Polynomial.C (P.coeff 0)).comp (Polynomial.X ^ 2) := by
        rw [Polynomial.C_comp]
        exact Polynomial.eq_C_of_natDegree_eq_zero hn0
      rw [svTransformEven_polynomial hPQ A, svTransformEven_polynomial hPQ Atilde]
      simp [hn0]
  · have hn1 : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hn0
    have hmod : P.natDegree % 2 = d % 2 := by
      by_contra hne
      exact (Polynomial.leadingCoeff_ne_zero.mpr hP_nz) (hP_par P.natDegree hne)
    have hP_imag' : Even P.natDegree → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖ := fun hev =>
      hP_imag (Nat.even_iff.mpr (by rw [← hmod]; exact Nat.even_iff.mp hev))
    exact l2_opNorm_svTransform_sub_le_sqrt hn1 P le_rfl hpar_deg hP_le hP_ge hP_imag' hA hAtilde

/-- Real-polynomial block-encoding unitary for Corollary 18 QSVT on `(κ, k₀)`:
reindexes `(hadamardBool ⊗ₖ 1) * qspRealCtrlU U Π Π Φ * (hadamardBool ⊗ₖ 1)` to `(Bool × κ) × ι`
with distinguished ancilla state `(false, k₀)`. -/
@[expose] noncomputable def qspRealBlockUnitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix (κ × ι) (κ × ι) ℂ) (k₀ : κ) {d : ℕ} (Φ : Fin d → ℝ) :
    Matrix ((Bool × κ) × ι) ((Bool × κ) × ι) ℂ :=
  let P₀ := OrthogonalProj.ancilla (ι := ι) k₀
  ((hadamardBool ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ)) * qspRealCtrlU U P₀ P₀ Φ *
    (hadamardBool ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ))).reindex
      (Equiv.prodAssoc Bool κ ι).symm (Equiv.prodAssoc Bool κ ι).symm

theorem qspRealBlockUnitary_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix (κ × ι) (κ × ι) ℂ} (hU : U ∈ unitaryGroup (κ × ι) ℂ) (k₀ : κ)
    {d : ℕ} (Φ : Fin d → ℝ) :
    qspRealBlockUnitary U k₀ Φ ∈ unitaryGroup ((Bool × κ) × ι) ℂ := by
  let P₀ := OrthogonalProj.ancilla (ι := ι) k₀
  have hH : hadamardBool ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ) ∈
      unitaryGroup (Bool × (κ × ι)) ℂ :=
    kronecker_mem_unitary hadamardBool_mem_unitaryGroup (by simp)
  have hW := Submonoid.mul_mem _
    (Submonoid.mul_mem _ hH (qspRealCtrlU_mem_unitaryGroup hU P₀ P₀ Φ)) hH
  exact submatrix_equiv_mem_unitary.mpr hW

private lemma svTransform_real_block_approx
    (T : (ℝ → ℂ) → Matrix ι ι ℂ → Matrix ι ι ℂ)
    (hT_add : ∀ f g M, T (fun x => f x + g x) M = T f M + T g M)
    (hT_smul : ∀ (c : ℂ) f M, T (fun x => c * f x) M = c • T f M)
    {P : Polynomial ℂ} {P_R : Polynomial ℝ}
    (hre : ∀ x : ℝ, (1 / 2 : ℂ) * (P.eval (x : ℂ) + (starPoly P).eval (x : ℂ)) =
      Complex.ofReal (P_R.eval x))
    {A B T1 T2 : Matrix ι ι ℂ} {d : ℕ} {e : ℝ}
    (hT1 : T1 = T (fun x => P.eval (x : ℂ)) B)
    (hT2 : T2 = T (fun x => (starPoly P).eval (x : ℂ)) B)
    (hsub1 : ‖T (fun x => P.eval (x : ℂ)) A - T (fun x => P.eval (x : ℂ)) B‖ ≤
      4 * (d : ℝ) * Real.sqrt ‖A - B‖)
    (hsub2 : ‖T (fun x => (starPoly P).eval (x : ℂ)) A -
        T (fun x => (starPoly P).eval (x : ℂ)) B‖ ≤
      4 * (d : ℝ) * Real.sqrt ‖A - B‖)
    (hsqrt : Real.sqrt ‖A - B‖ ≤ Real.sqrt e) :
    ‖T (fun x => Complex.ofReal (P_R.eval x)) A - (1 / 2 : ℂ) • (T1 + T2)‖ ≤
      4 * (d : ℝ) * Real.sqrt e := by
  have hB : (1 / 2 : ℂ) • (T1 + T2) = T (fun x => Complex.ofReal (P_R.eval x)) B := by
    rw [hT1, hT2, ← hT_add, ← hT_smul]
    congr 1; ext x; exact hre x
  have hA : T (fun x => Complex.ofReal (P_R.eval x)) A =
      (1 / 2 : ℂ) • (T (fun x => P.eval (x : ℂ)) A +
        T (fun x => (starPoly P).eval (x : ℂ)) A) := by
    rw [← hT_add, ← hT_smul]
    congr 1; ext x; exact (hre x).symm
  rw [hB, hA,
    show (1 / 2 : ℂ) • (T (fun x => P.eval (x : ℂ)) A +
        T (fun x => (starPoly P).eval (x : ℂ)) A) -
        T (fun x => Complex.ofReal (P_R.eval x)) B =
        (1 / 2 : ℂ) •
          ((T (fun x => P.eval (x : ℂ)) A - T (fun x => P.eval (x : ℂ)) B) +
            (T (fun x => (starPoly P).eval (x : ℂ)) A -
              T (fun x => (starPoly P).eval (x : ℂ)) B)) by
      have hB' : T (fun x => Complex.ofReal (P_R.eval x)) B =
          (1 / 2 : ℂ) • (T (fun x => P.eval (x : ℂ)) B +
            T (fun x => (starPoly P).eval (x : ℂ)) B) := by
        rw [← hT_add, ← hT_smul]; congr 1; ext x; exact (hre x).symm
      rw [hB', ← smul_sub]
      congr 1
      noncomm_ring]
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc (1 / 2 : ℝ) * ‖(T (fun x => P.eval (x : ℂ)) A - T (fun x => P.eval (x : ℂ)) B) +
          (T (fun x => (starPoly P).eval (x : ℂ)) A -
            T (fun x => (starPoly P).eval (x : ℂ)) B)‖
      ≤ (1 / 2) * (‖T (fun x => P.eval (x : ℂ)) A - T (fun x => P.eval (x : ℂ)) B‖ +
          ‖T (fun x => (starPoly P).eval (x : ℂ)) A -
            T (fun x => (starPoly P).eval (x : ℂ)) B‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2) * (4 * (d : ℝ) * Real.sqrt ‖A - B‖ + 4 * (d : ℝ) * Real.sqrt ‖A - B‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hsub1 hsub2) (by norm_num)
    _ = 4 * (d : ℝ) * Real.sqrt ‖A - B‖ := by ring
    _ ≤ 4 * (d : ℝ) * Real.sqrt e :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)

/-- **QSVT block-encoding error transfer** ([GilyenSuLowWiebe2019], Corollary 18 & Lemma 22):
given an `(α, κ, k₀, ε)`-block-encoding `U` of `A` (`0 < α`, `‖A‖ ≤ α`) and a real polynomial
`P_R ∈ ℝ[X]` of degree `≤ d` (`1 ≤ d`) with parity `d % 2` and `|P_R| ≤ 1` on `[-1, 1]`, there
exists `Φ : Fin d → ℝ` such that `qspRealBlockUnitary U k₀ Φ` is a
`(1, Bool × κ, (false, k₀), 4 * d * √(ε / α))`-block-encoding of `P_R^{(SV)}(A / α)`. -/
theorem IsBlockEncoding.svTransform_of_real {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix (κ × ι) (κ × ι) ℂ} {k₀ : κ} {A : Matrix ι ι ℂ} {α ε : ℝ}
    (hU : IsBlockEncoding U k₀ A α ε) (hα : 0 < α) (hA : ‖A‖ ≤ α)
    {d : ℕ} (hd : 1 ≤ d) (P_R : Polynomial ℝ)
    (hP_deg : P_R.natDegree ≤ d) (hP_par : HasParity P_R d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) :
    ∃ Φ : Fin d → ℝ,
      (Odd d → IsBlockEncoding (qspRealBlockUnitary U k₀ Φ) (false, k₀)
        (svTransformOdd (fun x => Complex.ofReal (P_R.eval x)) (((α⁻¹ : ℝ) : ℂ) • A))
        1 (4 * (d : ℝ) * Real.sqrt (ε / α))) ∧
      (Even d → IsBlockEncoding (qspRealBlockUnitary U k₀ Φ) (false, k₀)
        (svTransformEven (fun x => Complex.ofReal (P_R.eval x)) (((α⁻¹ : ℝ) : ℂ) • A))
        1 (4 * (d : ℝ) * Real.sqrt (ε / α))) := by
  obtain ⟨P, Φ, _, _, hreP, hΦ, _⟩ := exists_qspReflect_of_real hd P_R hP_deg hP_par hP_le
  have hΦ_star : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      qspReflect (-Φ) x false false = (starPoly P).eval (x : ℂ) := fun x hx => by
    rw [qspReflect_neg, hΦ x hx, starPoly_eval_ofReal]
  have hre_eval : ∀ x : ℝ, (1 / 2 : ℂ) * (P.eval (x : ℂ) + (starPoly P).eval (x : ℂ)) =
      Complex.ofReal (P_R.eval x) := fun x => by
    rw [starPoly_eval_ofReal, ← rePoly_eq_iff_re_eval.mp hreP x, Complex.star_def, Complex.add_conj]
    push_cast
    ring
  have hA_scaled : ‖((α⁻¹ : ℝ) : ℂ) • A‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα.le),
      inv_mul_le_one₀ hα]
    exact hA
  have hU_blk : ‖blockExtract k₀ U‖ ≤ 1 := norm_blockExtract_le_one hU.unitary k₀
  have hdiff_le : ‖((α⁻¹ : ℝ) : ℂ) • A - blockExtract k₀ U‖ ≤ ε / α := by
    have h1 : ((α⁻¹ : ℝ) : ℂ) • A - blockExtract k₀ U =
        ((α⁻¹ : ℝ) : ℂ) • (A - (α : ℂ) • blockExtract k₀ U) := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hα.ne',
        Complex.ofReal_one, one_smul]
    rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα.le),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hU.approx (inv_nonneg.mpr hα.le)
  have hsub1 := svTransform_sub_le_sqrt_of_qspReflect P Φ hΦ hA_scaled hU_blk
  have hsub2 := svTransform_sub_le_sqrt_of_qspReflect (starPoly P) (-Φ) hΦ_star hA_scaled hU_blk
  have hsqrt_le : Real.sqrt ‖((α⁻¹ : ℝ) : ℂ) • A - blockExtract k₀ U‖ ≤ Real.sqrt (ε / α) :=
    Real.sqrt_le_sqrt hdiff_le
  have hblk_eq : blockExtract (false, k₀) (qspRealBlockUnitary U k₀ Φ) =
      (1 / 2 : ℂ) • (blockExtract k₀ (altPhaseSeq U (OrthogonalProj.ancilla k₀)
        (OrthogonalProj.ancilla k₀) Φ) +
        blockExtract k₀ (altPhaseSeq U (OrthogonalProj.ancilla k₀)
          (OrthogonalProj.ancilla k₀) (-Φ))) := by
    let P₀ := OrthogonalProj.ancilla (ι := ι) k₀
    have hH := blockExtract_hadamard_qspRealCtrlU U P₀ P₀ Φ
    ext i j
    have hij := congrFun (congrFun hH (k₀, i)) (k₀, j)
    simpa [qspRealBlockUnitary, blockExtract_apply, Equiv.prodAssoc] using hij
  refine ⟨Φ, ?_, ?_⟩
  · intro hodd
    have hnot := Nat.not_even_iff_odd.mpr hodd
    refine ⟨qspRealBlockUnitary_mem_unitaryGroup hU.unitary k₀ Φ, zero_le_one,
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _), ?_⟩
    simp only [Complex.ofReal_one, one_smul]
    rw [hblk_eq]
    exact svTransform_real_block_approx svTransformOdd svTransformOdd_add svTransformOdd_smul
      hre_eval (blockExtract_altPhaseSeq_odd hU.unitary k₀ hodd P Φ hΦ)
      (blockExtract_altPhaseSeq_odd hU.unitary k₀ hodd (starPoly P) (-Φ) hΦ_star)
      (hsub1.1 hnot) (hsub2.1 hnot) hsqrt_le
  · intro hev
    refine ⟨qspRealBlockUnitary_mem_unitaryGroup hU.unitary k₀ Φ, zero_le_one,
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _), ?_⟩
    simp only [Complex.ofReal_one, one_smul]
    rw [hblk_eq]
    exact svTransform_real_block_approx svTransformEven svTransformEven_add svTransformEven_smul
      hre_eval (blockExtract_altPhaseSeq_even hU.unitary k₀ hev P Φ hΦ)
      (blockExtract_altPhaseSeq_even hU.unitary k₀ hev (starPoly P) (-Φ) hΦ_star)
      (hsub1.2 hev) (hsub2.2 hev) hsqrt_le

end

end Cslib.Quantum.QSVT
