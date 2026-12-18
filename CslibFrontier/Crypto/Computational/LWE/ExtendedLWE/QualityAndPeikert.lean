/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.FirstErrorless
public import CslibFrontier.Crypto.Computational.LWE.ModulusSwitch
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SingularValueWeyl
public import CslibFrontier.Foundations.Probability.Gaussian.Wishart
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.Matrix.PosDef

import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Prod
import CslibFrontier.Foundations.Probability.Gaussian.Quotient
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import CslibFrontier.Foundations.Probability.Gaussian.SuccessiveMinimum
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quality of secret vectors and discrete-Gaussian tools for `extLWE`

Formalizes the secret-quality definitions and Claim 4.6
([BrakerskiLangloisPeikertRegevStehle2013], Section 4.2, pp. 14–15) together with the Gaussian and
smoothing-parameter bounds needed for the `extLWE` reduction
(Lemmas 2.5, 2.6, 2.10, and 4.7):

1. **Basis quality `ξ` (`Definition 4.5`) and binary secrets (`Claim 4.6`):**
   `HasBasisQuality z ξ` asserts a unimodular integer matrix `U : Matrix (Fin m) (Fin m) ℤ`
   whose columns `1..m-1` (`dropFirstCol U`) are orthogonal to `z` and have largest singular value
   at most `ξ` (equivalently `(ξ ^ 2 • 1 - A * Aᵀ).PosSemidef`). `hasBasisQuality_binary` shows
   that every `{0, 1}`-valued `z` has quality `ξ = 2` via permutation and upper bidiagonal
   elimination (`1 + N`) bounded by Schur's test (`Matrix.opNorm_toEuclideanCLM_le_sqrt`).
2. **Smoothing-parameter bounds on `q⁻¹ ℤ^m` (`Lemma 2.5`):**
   `smoothingParameter_gridLattice_le` and `smoothingParameter_gridLattice_1D_le_of_div` bound
   `η_ε(gridLattice m q)` and `η_{ε/m}(gridLattice 1 q)` by
   `√(Real.log (2 * m * (1 + 1 / ε)) / Real.pi) / q`.
3. **One-dimensional mod-`q` torus smoothing (`Lemma 2.6`) and Peikert convolution (`Lemma 2.10`):**
   `tvDist_unifZMod_add_torusGaussian_le` bounds `tvDist` between `U(T_q) + D_α` and Haar volume
   on `UnitAddCircle` when `η_ε(gridLattice 1 q) ≤ α`. `peikert_sample_tvDist_le` and
   `peikert_sample_closeTo` prove that sampling `x ← ν_r` then `y ← D_{L, s, x}` yields a
   marginal within `tvDist ≤ 4 * ε` (half-L1 `2 * ε ≤ 8 * ε`) of `D_{L, √(r² + s²), 0}` when
   `η_ε(L) ≤ s` and `0 < ε ≤ 1 / 2`.
4. **Gaussian covariance splitting (`gaussianVec_ellipsoid_add_eq_gaussianWeight`):**
   Splits isotropic `ν_{ξ α}` on `ℝ^m` into `U' *ᵥ g' + f` where `g' ~ ν_α` and `f` has
   covariance `(α ^ 2 / (2 * π)) • (ξ ^ 2 • 1 - U' * U'ᵀ)`.
-/

open MeasureTheory ProbabilityTheory Cslib.Probability
open scoped Cslib.Probability.PMF BigOperators ENNReal Matrix

namespace Cslib.Crypto.LWE.ExtendedLWE

@[expose] public section

section Quality

/-- Submatrix consisting of columns `1..m-1` of `U : Matrix (Fin m) (Fin m) ℤ`. -/
def dropFirstCol {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin m) (Fin (m - 1)) ℤ :=
  fun i j => U i ⟨j.val + 1, by have := j.isLt; omega⟩

/-- Entrywise cast of an integer matrix to `ℝ`. -/
def castRealMat {α β : Type*} (A : Matrix α β ℤ) : Matrix α β ℝ :=
  A.map Int.cast

/-- **Definition 4.5 (explicit basis)** ([BrakerskiLangloisPeikertRegevStehle2013], p. 14): `U` is a
quality-`ξ` unimodular basis for `z : Fin m → ℤ` if `IsUnit U.det`, columns `1..m-1` of `U` are
orthogonal to `z`, and all
singular values of `castRealMat (dropFirstCol U)` are at most `ξ`. -/
def IsQualityBasis {m : ℕ} (z : Fin m → ℤ) (ξ : ℝ)
    (U : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  IsUnit U.det ∧
    (∀ j : Fin (m - 1), (∑ i : Fin m, z i * dropFirstCol U i j) = 0) ∧
    ∀ k : Fin (Fintype.card (Fin (m - 1))),
      Cslib.ForMathlib.Matrix.singularValues (castRealMat (dropFirstCol U)) k ≤ ξ

/-- **Definition 4.5** ([BrakerskiLangloisPeikertRegevStehle2013], p. 14): `z : Fin m → ℤ` has
quality `ξ` (`ξ > 0`) if there exists `U : Matrix (Fin m) (Fin m) ℤ` satisfying
`IsQualityBasis z ξ U`. -/
def HasBasisQuality {m : ℕ} (z : Fin m → ℤ) (ξ : ℝ) : Prop :=
  ∃ U : Matrix (Fin m) (Fin m) ℤ, IsQualityBasis z ξ U

/-- Operator-norm bound `‖toEuclideanLin A v‖ ≤ ξ * ‖v‖` is equivalent to every singular value of
`A` being at most `ξ` (when `0 ≤ ξ`). -/
theorem norm_toEuclideanLin_le_iff_singularValues_le {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    {ξ : ℝ} (_hξ : 0 ≤ ξ) :
    (∀ v : EuclideanSpace ℝ (Fin r), ‖(Matrix.toEuclideanLin A) v‖ ≤ ξ * ‖v‖) ↔
      ∀ k : Fin (Fintype.card (Fin r)), Cslib.ForMathlib.Matrix.singularValues A k ≤ ξ := by
  constructor
  · intro h k
    have hk_lt : k.val < Fintype.card (Fin r) := k.isLt
    have hW : Fintype.card (Fin r) - k.val ≤ Module.finrank ℝ (⊤ : Submodule ℝ
        (EuclideanSpace ℝ (Fin r))) := by
      simp only [finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin]
      omega
    obtain ⟨v, _, hv0, hv_le⟩ :=
      Cslib.ForMathlib.Matrix.exists_ne_zero_singularValues_le_norm_toEuclideanLin A k hW
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    exact le_of_mul_le_mul_right (hv_le.trans (h v)) hv_pos
  · intro h v
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact absurd (Subsingleton.elim v 0) hv0
    let k0 : Fin (Fintype.card (Fin r)) := ⟨0, by simpa using hr⟩
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℝ {v}
    have hW : (k0.val) + 1 ≤ Module.finrank ℝ W := by
      rw [finrank_span_singleton hv0]
    obtain ⟨w, hwW, hw0, hw_le⟩ :=
      Cslib.ForMathlib.Matrix.exists_ne_zero_norm_toEuclideanLin_le_singularValues A k0 hW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwW
    have hc0 : c ≠ 0 := by
      intro hc
      subst hc
      exact hw0 (zero_smul ℝ v)
    have hc_pos : 0 < |c| := abs_pos.mpr hc0
    have hnorm_w : ‖c • v‖ = |c| * ‖v‖ := norm_smul c v
    have hmap_w : ‖(Matrix.toEuclideanLin A) (c • v)‖ = |c| * ‖(Matrix.toEuclideanLin A) v‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs]
    rw [hmap_w, hnorm_w] at hw_le
    have h0_le : |c| * ‖(Matrix.toEuclideanLin A) v‖ ≤ |c| * (ξ * ‖v‖) := by
      calc |c| * ‖(Matrix.toEuclideanLin A) v‖
          ≤ Cslib.ForMathlib.Matrix.singularValues A k0 * (|c| * ‖v‖) := hw_le
        _ ≤ ξ * (|c| * ‖v‖) := mul_le_mul_of_nonneg_right (h k0) (by positivity)
        _ = |c| * (ξ * ‖v‖) := by ring
    exact le_of_mul_le_mul_left h0_le hc_pos

private theorem norm_toEuclideanLin_transpose_le {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hA : ∀ v : EuclideanSpace ℝ (Fin r), ‖(Matrix.toEuclideanLin A) v‖ ≤ ξ * ‖v‖)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖(Matrix.toEuclideanLin Aᵀ) x‖ ≤ ξ * ‖x‖ := by
  let y := (Matrix.toEuclideanLin Aᵀ) x
  rcases eq_or_ne y 0 with hy0 | hy0
  · rw [show ‖(Matrix.toEuclideanLin Aᵀ) x‖ = ‖y‖ from rfl, hy0, norm_zero]
    exact mul_nonneg hξ (norm_nonneg x)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hsq : ‖y‖ ^ 2 ≤ (ξ * ‖x‖) * ‖y‖ := by
    calc ‖y‖ ^ 2 = @inner ℝ _ _ y y := (real_inner_self_eq_norm_sq y).symm
      _ = y.ofLp ⬝ᵥ y.ofLp := by rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      _ = (Aᵀ *ᵥ x.ofLp) ⬝ᵥ y.ofLp := rfl
      _ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose, dotProduct_comm]
      _ = @inner ℝ _ _ x ((Matrix.toEuclideanLin A) y) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
          rfl
      _ ≤ ‖x‖ * ‖(Matrix.toEuclideanLin A) y‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (ξ * ‖y‖) := mul_le_mul_of_nonneg_left (hA y) (norm_nonneg x)
      _ = (ξ * ‖x‖) * ‖y‖ := by ring
  rw [sq] at hsq
  exact le_of_mul_le_mul_right hsq hy_pos

/-- If every singular value of `A : Matrix (Fin m) (Fin r) ℝ` is at most `ξ` (`0 ≤ ξ`), then
`ξ ^ 2 • 1 - A * Aᵀ` is positive semidefinite. -/
theorem posSemidef_sub_mul_transpose_of_singularValues_le {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsv : ∀ k : Fin (Fintype.card (Fin r)), Cslib.ForMathlib.Matrix.singularValues A k ≤ ξ) :
    (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - A * Aᵀ).PosSemidef := by
  have hA : ∀ v, ‖(Matrix.toEuclideanLin A) v‖ ≤ ξ * ‖v‖ :=
    (norm_toEuclideanLin_le_iff_singularValues_le A hξ).mpr hsv
  have hAT : ∀ x, ‖(Matrix.toEuclideanLin Aᵀ) x‖ ≤ ξ * ‖x‖ :=
    norm_toEuclideanLin_transpose_le A hξ hA
  have hHerm : (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - A * Aᵀ).IsHermitian := by
    have h1 : (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian := by
      ext i j
      simp [Matrix.one_apply, eq_comm]
    have h2 : (A * Aᵀ).IsHermitian := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_conjTranspose_self A
    exact h1.sub h2
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
  let xv : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  have hquad : star x ⬝ᵥ (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - A * Aᵀ) *ᵥ x =
      ξ ^ 2 * ‖xv‖ ^ 2 - ‖(Matrix.toEuclideanLin Aᵀ) xv‖ ^ 2 := by
    have hnormx : ‖xv‖ ^ 2 = x ⬝ᵥ x := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hnormy : ‖(Matrix.toEuclideanLin Aᵀ) xv‖ ^ 2 = (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hnormx, hnormy]
  rw [hquad, sub_nonneg]
  have hle : ‖(Matrix.toEuclideanLin Aᵀ) xv‖ ≤ ξ * ‖xv‖ := hAT xv
  have hsq_le : ‖(Matrix.toEuclideanLin Aᵀ) xv‖ ^ 2 ≤ (ξ * ‖xv‖) ^ 2 := by
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin Aᵀ) xv), mul_nonneg hξ (norm_nonneg xv)]
  simpa [mul_pow] using hsq_le

/-- Conversely, if `ξ ^ 2 • 1 - A * Aᵀ` is positive semidefinite and `0 ≤ ξ`, then every singular
value of `A` is at most `ξ`. -/
theorem singularValues_le_of_posSemidef_sub_mul_transpose {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hpsd : (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - A * Aᵀ).PosSemidef) :
    ∀ k : Fin (Fintype.card (Fin r)), Cslib.ForMathlib.Matrix.singularValues A k ≤ ξ := by
  have hAT : ∀ x : EuclideanSpace ℝ (Fin m), ‖(Matrix.toEuclideanLin Aᵀ) x‖ ≤ ξ * ‖x‖ := by
    intro x
    have h0 := hpsd.dotProduct_mulVec_nonneg x.ofLp
    have hquad : star x.ofLp ⬝ᵥ (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - A * Aᵀ) *ᵥ x.ofLp =
        ξ ^ 2 * ‖x‖ ^ 2 - ‖(Matrix.toEuclideanLin Aᵀ) x‖ ^ 2 := by
      have hnormx : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hnormy : ‖(Matrix.toEuclideanLin Aᵀ) x‖ ^ 2 = (Aᵀ *ᵥ x.ofLp) ⬝ᵥ (Aᵀ *ᵥ x.ofLp) := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rfl
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hnormx, hnormy]
    rw [hquad, sub_nonneg] at h0
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin Aᵀ) x), mul_nonneg hξ (norm_nonneg x)]
  refine (norm_toEuclideanLin_le_iff_singularValues_le A hξ).mp fun v => ?_
  have := norm_toEuclideanLin_transpose_le Aᵀ hξ hAT v
  simpa [Matrix.transpose_transpose] using this

/-- **Definition 4.5** equivalence: `IsQualityBasis z ξ U` (`0 ≤ ξ`) holds iff `IsUnit U.det`,
columns `1..m-1` of `U` are orthogonal to `z`, and `ξ ^ 2 • 1 - U' * U'ᵀ` is positive
semidefinite. -/
theorem isQualityBasis_iff_posSemidef {m : ℕ} (z : Fin m → ℤ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (U : Matrix (Fin m) (Fin m) ℤ) :
    IsQualityBasis z ξ U ↔
      IsUnit U.det ∧ (∀ j : Fin (m - 1), (∑ i : Fin m, z i * dropFirstCol U i j) = 0) ∧
        (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) -
          (castRealMat (dropFirstCol U)) * (castRealMat (dropFirstCol U))ᵀ).PosSemidef := by
  constructor
  · rintro ⟨hdet, horth, hsv⟩
    exact ⟨hdet, horth, posSemidef_sub_mul_transpose_of_singularValues_le _ hξ hsv⟩
  · rintro ⟨hdet, horth, hpsd⟩
    exact ⟨hdet, horth, singularValues_le_of_posSemidef_sub_mul_transpose _ hξ hpsd⟩

private noncomputable def binaryPivotPerm {m : ℕ} (z : Fin m → ℤ) : Equiv.Perm (Fin m) :=
  let s : Finset (Fin m) := Finset.univ.filter fun i => z i = 1
  let hcard : s.card + sᶜ.card = m := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  let e1 : ↥s ⊕ ↥sᶜ ≃ Fin m :=
    (s.equivFin.sumCongr sᶜ.equivFin).trans
      (finSumFinEquiv.trans (Fin.castOrderIso hcard).toEquiv)
  let leftEquiv : ↥s ≃ ↥(s : Set (Fin m)) := Equiv.subtypeEquivRight fun _ => Iff.rfl
  let rightEquiv : ↥sᶜ ≃ ↥(s : Set (Fin m))ᶜ :=
    Equiv.subtypeEquivRight fun x => by simp
  let e2 : ↥s ⊕ ↥sᶜ ≃ Fin m :=
    (leftEquiv.sumCongr rightEquiv).trans (Equiv.Set.sumCompl (s : Set (Fin m)))
  e1.symm.trans e2

private theorem binaryPivotPerm_apply {m : ℕ} (z : Fin m → ℤ) (hz : ∀ i, z i ∈ ({0, 1} : Set ℤ))
    (j : Fin m) :
    let k := (Finset.univ.filter fun i : Fin m => z i = 1).card
    (j.val < k → z (binaryPivotPerm z j) = 1) ∧
      (k ≤ j.val → z (binaryPivotPerm z j) = 0) := by
  classical
  dsimp only [binaryPivotPerm]
  set s : Finset (Fin m) := Finset.univ.filter fun i => z i = 1
  have hcard : s.card + sᶜ.card = m := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  let e1 : ↥s ⊕ ↥sᶜ ≃ Fin m :=
    (s.equivFin.sumCongr sᶜ.equivFin).trans
      (finSumFinEquiv.trans (Fin.castOrderIso hcard).toEquiv)
  let leftEquiv : ↥s ≃ ↥(s : Set (Fin m)) := Equiv.subtypeEquivRight fun _ => Iff.rfl
  let rightEquiv : ↥sᶜ ≃ ↥(s : Set (Fin m))ᶜ :=
    Equiv.subtypeEquivRight fun x => by simp
  let e2 : ↥s ⊕ ↥sᶜ ≃ Fin m :=
    (leftEquiv.sumCongr rightEquiv).trans (Equiv.Set.sumCompl (s : Set (Fin m)))
  change (j.val < s.card → z (e2 (e1.symm j)) = 1) ∧
    (s.card ≤ j.val → z (e2 (e1.symm j)) = 0)
  cases hsum : finSumFinEquiv.symm ((Fin.castOrderIso hcard).symm j) with
  | inl a =>
    have heq : (Fin.castOrderIso hcard).symm j = finSumFinEquiv (Sum.inl a) := by
      rw [← hsum, Equiv.apply_symm_apply]
    have ha : j.val < s.card := by
      have hj : ((Fin.castOrderIso hcard).symm j).val = j.val := rfl
      rw [← hj, congrArg Fin.val heq, finSumFinEquiv_apply_left]
      exact a.isLt
    have he1 : e1.symm j = Sum.inl (s.equivFin.symm a) := by
      refine e1.symm_apply_eq.mpr ?_
      have hj_eq := congrArg (Fin.castOrderIso hcard) heq
      rw [OrderIso.apply_symm_apply] at hj_eq
      dsimp only [e1, Equiv.trans_apply]
      rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply]
      exact hj_eq
    refine ⟨fun _ => ?_, fun h => absurd ha (not_lt.mpr h)⟩
    rw [he1]
    exact (Finset.mem_filter.mp (s.equivFin.symm a).property).2
  | inr b =>
    have heq : (Fin.castOrderIso hcard).symm j = finSumFinEquiv (Sum.inr b) := by
      rw [← hsum, Equiv.apply_symm_apply]
    have hb : s.card ≤ j.val := by
      have hj : ((Fin.castOrderIso hcard).symm j).val = j.val := rfl
      rw [← hj, congrArg Fin.val heq, finSumFinEquiv_apply_right]
      exact Nat.le_add_right s.card b.val
    have he1 : e1.symm j = Sum.inr (sᶜ.equivFin.symm b) := by
      refine e1.symm_apply_eq.mpr ?_
      have hj_eq := congrArg (Fin.castOrderIso hcard) heq
      rw [OrderIso.apply_symm_apply] at hj_eq
      dsimp only [e1, Equiv.trans_apply]
      rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply]
      exact hj_eq
    refine ⟨fun h => absurd h (not_lt.mpr hb), fun _ => ?_⟩
    rw [he1]
    have hnot : (sᶜ.equivFin.symm b).val ∉ s :=
      Finset.mem_compl.mp (sᶜ.equivFin.symm b).property
    rcases hz (sᶜ.equivFin.symm b).val with h0 | h1
    · exact h0
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (sᶜ.equivFin.symm b).val, h1⟩) hnot

private def binaryCoreMatrix (m k : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j =>
    (if i = j then 1 else 0) +
      (if i.val + 1 = j.val ∧ j.val < k then (-1 : ℤ) else 0)

private theorem binaryCoreMatrix_det (m k : ℕ) : (binaryCoreMatrix m k).det = 1 := by
  have hup : (binaryCoreMatrix m k).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hlt : ¬ (i.val + 1 = j.val ∧ j.val < k) := fun h => by
      have : j.val < i.val := hij
      omega
    simp [binaryCoreMatrix, hne, hlt]
  rw [Matrix.det_of_isUpperTriangular hup]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [binaryCoreMatrix]

private theorem binaryCoreMatrix_rowSum_le (m k : ℕ) (i : Fin m) :
    ∑ j : Fin m, |castRealMat (binaryCoreMatrix m k) i j| ≤ 2 := by
  have hle : ∀ j : Fin m, |castRealMat (binaryCoreMatrix m k) i j| ≤
      (if j = i then (1 : ℝ) else 0) + (if j.val = i.val + 1 then 1 else 0) := by
    intro j
    dsimp only [castRealMat, Matrix.map_apply, binaryCoreMatrix]
    by_cases h1 : i = j <;> by_cases h2 : i.val + 1 = j.val ∧ j.val < k
    · omega
    · subst h1; simp
    · have hne : j ≠ i := fun h => h1 h.symm
      simp only [h1, h2.1, h2.2, hne, and_self, ↓reduceIte, zero_add, Int.cast_neg,
        Int.cast_one, abs_neg, abs_one, le_refl]
    · have hne : j ≠ i := fun h => h1 h.symm
      simp only [h1, h2, ↓reduceIte, add_zero, zero_add, Int.cast_zero, abs_zero, hne]
      split_ifs <;> norm_num
  calc ∑ j : Fin m, |castRealMat (binaryCoreMatrix m k) i j|
      ≤ ∑ j : Fin m, ((if j = i then (1 : ℝ) else 0) + (if j.val = i.val + 1 then 1 else 0)) :=
        Finset.sum_le_sum fun j _ => hle j
    _ = (∑ j : Fin m, if j = i then (1 : ℝ) else 0) +
          (∑ j : Fin m, if j.val = i.val + 1 then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ 1 + 1 := by
        gcongr
        · simp
        · by_cases hlt : i.val + 1 < m
          · rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
            · simp
            · intro j _ hj
              have : j.val ≠ i.val + 1 := fun heq => hj (Fin.ext heq)
              simp [this]
            · simp
          · rw [Finset.sum_eq_zero]
            · norm_num
            · intro j _
              have : j.val ≠ i.val + 1 := by have := j.isLt; omega
              simp [this]
    _ = 2 := by norm_num

private theorem binaryCoreMatrix_colSum_le (m k : ℕ) (j : Fin m) :
    ∑ i : Fin m, |castRealMat (binaryCoreMatrix m k) i j| ≤ 2 := by
  have hle : ∀ i : Fin m, |castRealMat (binaryCoreMatrix m k) i j| ≤
      (if i = j then (1 : ℝ) else 0) + (if i.val + 1 = j.val then 1 else 0) := by
    intro i
    dsimp only [castRealMat, Matrix.map_apply, binaryCoreMatrix]
    by_cases h1 : i = j <;> by_cases h2 : i.val + 1 = j.val ∧ j.val < k
    · omega
    · subst h1; simp
    · simp only [h1, h2.1, h2.2, and_self, ↓reduceIte, zero_add, Int.cast_neg,
        Int.cast_one, abs_neg, abs_one, le_refl]
    · simp only [h1, h2, ↓reduceIte, add_zero, zero_add, Int.cast_zero, abs_zero]
      split_ifs <;> norm_num
  calc ∑ i : Fin m, |castRealMat (binaryCoreMatrix m k) i j|
      ≤ ∑ i : Fin m, ((if i = j then (1 : ℝ) else 0) + (if i.val + 1 = j.val then 1 else 0)) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = (∑ i : Fin m, if i = j then (1 : ℝ) else 0) +
          (∑ i : Fin m, if i.val + 1 = j.val then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ 1 + 1 := by
        gcongr
        · simp
        · by_cases hj0 : 0 < j.val
          · rw [Finset.sum_eq_single ⟨j.val - 1, by have := j.isLt; omega⟩]
            · simp [show j.val - 1 + 1 = j.val by omega]
            · intro i _ hi
              have : i.val + 1 ≠ j.val := fun heq => hi (Fin.ext (by dsimp; omega))
              simp [this]
            · simp
          · rw [Finset.sum_eq_zero]
            · norm_num
            · intro i _
              have : i.val + 1 ≠ j.val := by omega
              simp [this]
    _ = 2 := by norm_num

open scoped Matrix.Norms.L2Operator in
private theorem binaryCoreMatrix_opNorm_le (m k : ℕ) :
    ‖castRealMat (binaryCoreMatrix m k)‖ ≤ 2 := by
  have hsqrt := Matrix.opNorm_toEuclideanCLM_le_sqrt (castRealMat (binaryCoreMatrix m k))
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)
    (binaryCoreMatrix_rowSum_le m k) (binaryCoreMatrix_colSum_le m k)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hsqrt
  simpa [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num] using hsqrt

private theorem binary_orth_dropFirstCol {m : ℕ} (z : Fin m → ℤ)
    (hz : ∀ i, z i ∈ ({0, 1} : Set ℤ)) :
    let k := (Finset.univ.filter fun i : Fin m => z i = 1).card
    let U := (binaryCoreMatrix m k).submatrix (binaryPivotPerm z).symm id
    ∀ j : Fin (m - 1), (∑ i : Fin m, z i * dropFirstCol U i j) = 0 := by
  classical
  intro k U j
  let π := binaryPivotPerm z
  let B := binaryCoreMatrix m k
  let j1 : Fin m := ⟨j.val + 1, by have := j.isLt; omega⟩
  have hj_pos : 0 < j1.val := Nat.succ_pos j.val
  have heq : (∑ i : Fin m, z i * dropFirstCol U i j) = ∑ i' : Fin m, z (π i') * B i' j1 := by
    refine Fintype.sum_equiv π.symm _ _ fun i => ?_
    dsimp only [U, dropFirstCol, B, π, j1]
    simp
  rw [heq]
  rcases lt_or_ge j1.val k with hj_lt | hj_ge
  · let prev : Fin m := ⟨j1.val - 1, by omega⟩
    have hj_prev : prev.val < k := by dsimp [prev]; omega
    have hz1 : z (π prev) = 1 := (binaryPivotPerm_apply z hz prev).1 hj_prev
    have hz2 : z (π j1) = 1 := (binaryPivotPerm_apply z hz j1).1 hj_lt
    have hne_prev : prev ≠ j1 := fun h => by
      have := congrArg Fin.val h; dsimp [prev] at this; omega
    have hsub (i' : Fin m) (hi1 : i' ≠ j1) (hi2 : i' ≠ prev) : B i' j1 = 0 := by
      have hlt : ¬ (i'.val + 1 = j1.val ∧ j1.val < k) := fun h =>
        hi2 (Fin.ext (by dsimp [prev]; omega))
      simp [B, binaryCoreMatrix, hi1, hlt]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1), Finset.sum_eq_single prev]
    · simp [B, binaryCoreMatrix, hj_lt, hz1, hz2, prev, show j1.val - 1 + 1 = j1.val by omega,
        hne_prev]
    · intro i' hi'_erase hi2
      rw [hsub i' (Finset.mem_erase.mp hi'_erase).1 hi2, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ prev⟩) hmem
  · have hsub (i' : Fin m) (hi1 : i' ≠ j1) : B i' j1 = 0 := by
      have hnot : ¬ (i'.val + 1 = j1.val ∧ j1.val < k) := fun h => by omega
      simp [B, binaryCoreMatrix, hi1, hnot]
    rw [Finset.sum_eq_single j1]
    · have hz0 : z (π j1) = 0 := (binaryPivotPerm_apply z hz j1).2 hj_ge
      simp [B, binaryCoreMatrix, hz0]
    · intro i' _ hi1
      rw [hsub i' hi1, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

open scoped Matrix.Norms.L2Operator in
private theorem binary_singularValues_dropFirstCol {m : ℕ} (z : Fin m → ℤ) (k : ℕ) :
    let π := binaryPivotPerm z
    let B := binaryCoreMatrix m k
    let U : Matrix (Fin m) (Fin m) ℤ := B.submatrix π.symm id
    ∀ n : Fin (Fintype.card (Fin (m - 1))),
      Cslib.ForMathlib.Matrix.singularValues (castRealMat (dropFirstCol U)) n ≤ 2 := by
  classical
  intro π B U
  refine (norm_toEuclideanLin_le_iff_singularValues_le _ (by norm_num : (0 : ℝ) ≤ 2)).mp ?_
  rcases m with _ | m'
  · intro v
    have hv0 : Matrix.toEuclideanLin (castRealMat (dropFirstCol U)) v = 0 := by
      ext i; exact Fin.elim0 i
    rw [hv0, norm_zero]
    positivity
  · intro v
    let w : EuclideanSpace ℝ (Fin (m' + 1)) := WithLp.toLp 2 fun i : Fin (m' + 1) =>
      if h : i.val = 0 then 0 else v ⟨i.val - 1, by have := i.isLt; omega⟩
    have hw_norm : ‖w‖ = ‖v‖ := by
      have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [w, Fin.val_zero, ↓reduceDIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp hsq
    have hmul : (Matrix.toEuclideanLin (castRealMat (dropFirstCol U))) v =
        (Matrix.toEuclideanLin (castRealMat U)) w := by
      ext i
      change (castRealMat (dropFirstCol U) *ᵥ v.ofLp) i = (castRealMat U *ᵥ w.ofLp) i
      simp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.val_zero, ↓reduceDIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [castRealMat, Matrix.map_apply, dropFirstCol, w]
      have hsucc : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (m' + 1)) = j.succ :=
        Fin.ext (by simp)
      rw [hsucc]
      simp
    have hU_norm : ‖(Matrix.toEuclideanLin (castRealMat U)) w‖ =
        ‖(Matrix.toEuclideanLin (castRealMat B)) w‖ := by
      have hsq : ‖(Matrix.toEuclideanLin (castRealMat U)) w‖ ^ 2 =
          ‖(Matrix.toEuclideanLin (castRealMat B)) w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Fintype.sum_equiv π.symm _ _ fun i => ?_
        congr 1
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hB_le : ‖(Matrix.toEuclideanLin (castRealMat B)) w‖ ≤ 2 * ‖w‖ := by
      have heq : Matrix.toEuclideanLin (castRealMat B) w =
          WithLp.toLp 2 (castRealMat B *ᵥ w.ofLp) := rfl
      rw [heq]
      exact (Matrix.l2_opNorm_mulVec (castRealMat B) w.ofLp).trans
        (mul_le_mul_of_nonneg_right (binaryCoreMatrix_opNorm_le (m' + 1) k) (norm_nonneg w))
    rw [hmul, hU_norm, ← hw_norm]
    exact hB_le

/-- **Claim 4.6** ([BrakerskiLangloisPeikertRegevStehle2013], p. 14): every binary vector
`z : Fin m → ℤ` (`z i ∈ {0, 1}`) has basis quality `ξ = 2`. -/
theorem hasBasisQuality_binary {m : ℕ} (z : Fin m → ℤ) (hz : ∀ i, z i ∈ ({0, 1} : Set ℤ)) :
    HasBasisQuality z 2 := by
  classical
  let k := (Finset.univ.filter fun i : Fin m => z i = 1).card
  let π := binaryPivotPerm z
  let B := binaryCoreMatrix m k
  let U : Matrix (Fin m) (Fin m) ℤ := B.submatrix π.symm id
  refine ⟨U, ?_, binary_orth_dropFirstCol z hz, binary_singularValues_dropFirstCol z k⟩
  rw [Matrix.det_permute π.symm B, binaryCoreMatrix_det, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π.symm) with h | h <;> simp [h]

end Quality

section SmoothingAndTorus

/-- **Lemma 2.5** ([BrakerskiLangloisPeikertRegevStehle2013], p. 7) for the `q⁻¹ ℤ^m` grid lattice
(`gridLattice m q`): `η_ε(gridLattice m q) ≤ √(ln(2 m (1 + 1 / ε)) / π) / q` for `1 ≤ m` and
`1 ≤ q`. -/
theorem smoothingParameter_gridLattice_le (m q : ℕ) [NeZero m] [NeZero q] {ε : ℝ}
    (hε : 0 < ε) :
    ZLattice.smoothingParameter (Cslib.Crypto.SIS.MR07.gridLattice m q) ε ≤
      √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) := by
  have hm_pos : 0 < m := NeZero.pos m
  have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hm_pos⟩ 1, 0, fun h => ?_⟩⟩
    have := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x ⟨0, hm_pos⟩) h
    simp at this
  have _ := Cslib.Crypto.SIS.MR07.isZLattice_intLattice (n := m) (B := 1) (by simp)
  have _ := Cslib.Crypto.SIS.MR07.discreteTopology_intLattice (n := m)
    (1 : Matrix (Fin m) (Fin m) ℤ)
  have hL : ZLattice.smoothingParameter (Cslib.Crypto.SIS.MR07.intLattice (1 : Matrix (Fin m)
      (Fin m) ℤ)) ε ≤ √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) := by
    have hsm := ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum
      (Cslib.Crypto.SIS.MR07.intLattice (1 : Matrix (Fin m) (Fin m) ℤ)) ε hε
    rw [finrank_euclideanSpace_fin] at hsm
    let e : Fin m → EuclideanSpace ℝ (Fin m) := ⇑(EuclideanSpace.basisFun (Fin m) ℝ)
    have hli : LinearIndependent ℝ e :=
      (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.linearIndependent
    have heL : ∀ i : Fin m, e i ∈ Cslib.Crypto.SIS.MR07.intLattice
        (1 : Matrix (Fin m) (Fin m) ℤ) := fun i => by
      rw [Cslib.Crypto.SIS.MR07.mem_intLattice_iff]
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      ext j
      simp only [e, EuclideanSpace.basisFun_apply, PiLp.single_apply, Matrix.one_mulVec]
      split_ifs <;> simp
    have hnorm : ∀ i : Fin m, ‖e i‖ ≤ 1 := fun i =>
      le_of_eq ((EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.norm_eq_one i)
    have hmin := ZLattice.successiveMinimum_le_of_linearIndependent hli heL
      (by norm_num : (0 : ℝ) ≤ 1) hnorm
    exact hsm.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hmin)
  rw [Cslib.Crypto.LWE.ModulusSwitch.smoothingParameter_gridLattice q hε, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hL (Nat.cast_nonneg q)

/-- **Lemma 2.5 (1D `ε / m` corollary)**: `η_{ε/m}(gridLattice 1 q)` is bounded by the same
threshold `√(ln(2 m (1 + 1 / ε)) / π) / q` for `1 ≤ m` and `1 ≤ q`. -/
theorem smoothingParameter_gridLattice_1D_le_of_div (m q : ℕ) [NeZero m] [NeZero q] {ε : ℝ}
    (hε : 0 < ε) :
    ZLattice.smoothingParameter (Cslib.Crypto.SIS.MR07.gridLattice 1 q) (ε / (m : ℝ)) ≤
      √(Real.log (2 * (m : ℝ) * (1 + 1 / ε)) / Real.pi) / (q : ℝ) := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hεm : 0 < ε / (m : ℝ) := div_pos hε (by linarith)
  have h1 := smoothingParameter_gridLattice_le 1 q hεm
  have hlog : Real.log (2 * ((1 : ℕ) : ℝ) * (1 + 1 / (ε / (m : ℝ)))) ≤
      Real.log (2 * (m : ℝ) * (1 + 1 / ε)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [Nat.cast_one, mul_one, one_div_div]
    calc 2 * (1 + (m : ℝ) / ε) = 2 + 2 * (m : ℝ) * (1 / ε) := by ring
      _ ≤ 2 * (m : ℝ) + 2 * (m : ℝ) * (1 / ε) := by linarith
      _ = 2 * (m : ℝ) * (1 + 1 / ε) := by ring
  refine h1.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Nat.cast_nonneg q))
  exact div_le_div_of_nonneg_right hlog Real.pi_pos.le

private def finOneIsometry : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 fun _ => r
  left_inv x := by ext i; fin_cases i; rfl
  right_inv r := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have h := (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp hsq
    dsimp only
    rw [Real.norm_eq_abs]
    exact h.symm

private lemma finOneIsometry_apply (x : EuclideanSpace ℝ (Fin 1)) : finOneIsometry x = x 0 := rfl

private lemma finOneIsometry_symm_apply (r : ℝ) (i : Fin 1) : (finOneIsometry.symm r) i = r := rfl

private lemma isAddFundamentalDomain_finOne :
    IsAddFundamentalDomain
      ↥(Cslib.Crypto.SIS.MR07.intLattice (1 : Matrix (Fin 1) (Fin 1) ℤ)).toAddSubgroup.op
      (finOneIsometry ⁻¹' Set.Ioc (0 : ℝ) 1) volume := by
  let L₁ := Cslib.Crypto.SIS.MR07.intLattice (1 : Matrix (Fin 1) (Fin 1) ℤ)
  have hmeas : MeasurableSet (finOneIsometry ⁻¹' Set.Ioc (0 : ℝ) 1) :=
    measurableSet_Ioc.preimage finOneIsometry.continuous.measurable
  refine IsAddFundamentalDomain.mk hmeas.nullMeasurableSet ?_ ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    let k : ℤ := -(⌈x 0⌉ - 1)
    have hk : finOneIsometry.symm (k : ℝ) ∈ L₁.toAddSubgroup := by
      rw [Submodule.mem_toAddSubgroup, Cslib.Crypto.SIS.MR07.mem_intLattice_iff]
      refine ⟨fun _ => k, ?_⟩
      ext i; fin_cases i
      simp [finOneIsometry_symm_apply, Matrix.one_mulVec]
    refine ⟨⟨AddOpposite.op (finOneIsometry.symm (k : ℝ)), hk⟩, ?_⟩
    change finOneIsometry (x + finOneIsometry.symm (k : ℝ)) ∈ Set.Ioc 0 1
    rw [map_add, finOneIsometry.apply_symm_apply, finOneIsometry_apply]
    have h1 : ((⌈x 0⌉ - 1 : ℤ) : ℝ) < x 0 := by
      by_contra hle; exact absurd (Int.ceil_le.mpr (not_lt.mp hle)) (by omega)
    have h2 : x 0 ≤ (⌈x 0⌉ : ℝ) := Int.le_ceil (x 0)
    push_cast [k] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  · intro g₁ g₂ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun y hy1 hy2 => hne ?_)
    obtain ⟨x₁, hx₁, rfl⟩ := hy1
    obtain ⟨x₂, hx₂, hx_eq⟩ := hy2
    have hmem1 := AddSubgroup.mem_op.mp g₁.property
    have hmem2 := AddSubgroup.mem_op.mp g₂.property
    rw [Submodule.mem_toAddSubgroup, Cslib.Crypto.SIS.MR07.mem_intLattice_iff] at hmem1 hmem2
    obtain ⟨k₁, hk₁⟩ := hmem1
    obtain ⟨k₂, hk₂⟩ := hmem2
    have hg1 : g₁.val.unop.ofLp 0 = (k₁ 0 : ℝ) := by
      simpa [Matrix.one_mulVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hk₁
    have hg2 : g₂.val.unop.ofLp 0 = (k₂ 0 : ℝ) := by
      simpa [Matrix.one_mulVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hk₂
    have hx₁' : x₁.ofLp 0 ∈ Set.Ioc (0 : ℝ) 1 := hx₁
    have hx₂' : x₂.ofLp 0 ∈ Set.Ioc (0 : ℝ) 1 := hx₂
    have heq0 : x₂.ofLp 0 + g₂.val.unop.ofLp 0 = x₁.ofLp 0 + g₁.val.unop.ofLp 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) hx_eq
    have hdiff : ((|k₁ 0 - k₂ 0| : ℤ) : ℝ) < 1 := by
      push_cast; rw [abs_lt]
      constructor <;> linarith [hx₁'.left, hx₁'.right, hx₂'.left, hx₂'.right]
    have hlt_z : |k₁ 0 - k₂ 0| < (1 : ℤ) := by exact_mod_cast hdiff
    have hk_eq : k₁ 0 = k₂ 0 := by
      rcases abs_cases (k₁ 0 - k₂ 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    refine Subtype.ext (AddOpposite.unop_injective ?_)
    ext i; fin_cases i
    change g₁.val.unop.ofLp 0 = g₂.val.unop.ofLp 0
    rw [hg1, hg2, hk_eq]

private lemma map_mk_restrict_Ioc_eq_volume :
    Measure.map (QuotientAddGroup.mk : ℝ → UnitAddCircle) (volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      (volume : Measure UnitAddCircle) := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have he : Measure.map (AddCircle.measurableEquivIoc (1 : ℝ) 0) (volume : Measure UnitAddCircle) =
      Measure.comap Subtype.val volume :=
    (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)).map_eq
  have hcomap : Measure.map (AddCircle.measurableEquivIoc (1 : ℝ) 0).symm
      (Measure.comap Subtype.val volume) = (volume : Measure UnitAddCircle) := by
    rw [← he, Measure.map_map (AddCircle.measurableEquivIoc (1 : ℝ) 0).symm.measurable
      (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable]
    have hcomp : (AddCircle.measurableEquivIoc (1 : ℝ) 0).symm ∘
        AddCircle.measurableEquivIoc (1 : ℝ) 0 = id := by
      ext x; simp
    rw [hcomp, Measure.map_id]
  have hIoc : Set.Ioc (0 : ℝ) 1 = Set.range (Subtype.val : ↑(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ) := by
    rw [Subtype.range_coe, zero_add]
  rw [← hcomap, hIoc, ← (MeasurableEmbedding.subtypeVal measurableSet_Ioc).map_comap volume,
    Measure.map_map QuotientAddGroup.continuous_mk.measurable measurable_subtypeVal]
  rfl

private lemma isProb_unitAddCircle : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine ⟨?_⟩
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, ENNReal.ofReal_one,
    one_mul, measure_univ]

private lemma finOneIsometry_map_gaussianWeight (α : ℝ) :
    Measure.map finOneIsometry (volume.withDensity fun x : EuclideanSpace ℝ (Fin 1) =>
        ENNReal.ofReal (gaussianWeight α (x - 0) /
          α ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) =
      volume.withDensity fun r : ℝ => ENNReal.ofReal (gaussianWeight α r / α) := by
  have hmp := finOneIsometry.measurePreserving
  ext S hS
  have hm_dens : Measurable fun r : ℝ => ENNReal.ofReal (gaussianWeight α r / α) :=
    ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.continuous_gaussianWeight α).measurable.div_const _)
  rw [Measure.map_apply finOneIsometry.continuous.measurable hS,
    withDensity_apply _ (hS.preimage finOneIsometry.continuous.measurable),
    withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage finOneIsometry.continuous.measurable),
    ← lintegral_indicator hS, ← hmp.map_eq,
    lintegral_map (hm_dens.indicator hS) finOneIsometry.continuous.measurable]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : finOneIsometry x ∈ S
  · simp only [Set.indicator_of_mem, hx, Set.mem_preimage]
    rw [sub_zero, finrank_euclideanSpace_fin, pow_one]
    simp only [ProbabilityTheory.gaussianWeight, finOneIsometry.norm_map x]
  · simp [Set.indicator_of_notMem, hx]

private lemma finOneIsometry_map_restrict :
    Measure.map finOneIsometry (volume.restrict (finOneIsometry ⁻¹' Set.Ioc (0 : ℝ) 1)) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  have hmp := finOneIsometry.measurePreserving
  ext S hS
  rw [Measure.map_apply finOneIsometry.continuous.measurable hS,
    Measure.restrict_apply (hS.preimage finOneIsometry.continuous.measurable),
    Measure.restrict_apply hS, ← Set.preimage_inter]
  exact hmp.measure_preimage (hS.inter measurableSet_Ioc).nullMeasurableSet

private theorem tvDist_torusGaussian_volume_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hη : ZLattice.smoothingParameter
      (Cslib.Crypto.SIS.MR07.intLattice (1 : Matrix (Fin 1) (Fin 1) ℤ)) ε ≤ α) :
    tvDist (torusGaussian α) (volume : Measure UnitAddCircle) ≤ ε := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let L₁ := Cslib.Crypto.SIS.MR07.intLattice (1 : Matrix (Fin 1) (Fin 1) ℤ)
  let F : Set (EuclideanSpace ℝ (Fin 1)) := finOneIsometry ⁻¹' Set.Ioc 0 1
  have _ := Cslib.Crypto.SIS.MR07.isZLattice_intLattice (n := 1) (B := 1) (by simp)
  have _ := Cslib.Crypto.SIS.MR07.discreteTopology_intLattice (n := 1)
    (1 : Matrix (Fin 1) (Fin 1) ℤ)
  let mkU : EuclideanSpace ℝ (Fin 1) →+ UnitAddCircle :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      finOneIsometry.toAddEquiv.toAddMonoidHom
  let q_lift : (EuclideanSpace ℝ (Fin 1) ⧸ L₁.toAddSubgroup) → UnitAddCircle :=
    QuotientAddGroup.lift L₁.toAddSubgroup mkU fun x hx => by
      rw [Submodule.mem_toAddSubgroup, Cslib.Crypto.SIS.MR07.mem_intLattice_iff] at hx
      obtain ⟨k, hk⟩ := hx
      refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
      change finOneIsometry x ∈ AddSubgroup.zmultiples (1 : ℝ)
      have hx0 : finOneIsometry x = (k 0 : ℝ) := by
        rw [finOneIsometry_apply, hk]; simp [Matrix.one_mulVec]
      rw [hx0]
      exact ⟨k 0, by simp⟩
  have hq_meas : Measurable q_lift :=
    QuotientAddGroup.measurable_from_quotient.mpr
      (QuotientAddGroup.continuous_mk.measurable.comp finOneIsometry.continuous.measurable)
  have hbound := ZLattice.tvDist_gaussian_shift_quotient_le_of_smoothingParameter_le
    L₁ α hα 0 isAddFundamentalDomain_finOne ε hε hη
  have htorus_eq : torusGaussian α =
      Measure.map (QuotientAddGroup.mk : ℝ → UnitAddCircle)
        (volume.withDensity fun r : ℝ => ENNReal.ofReal (gaussianWeight α r / α)) := by
    rw [torusGaussian]
    congr 1
    have hinner := ProbabilityTheory.gaussianWeight_withDensity_map_inner (E := ℝ) α hα (1 : ℝ)
    have hid : (fun x : ℝ => inner ℝ (1 : ℝ) x) = id := funext fun x => mul_one x
    rw [hid, Measure.map_id, Module.finrank_self, pow_one] at hinner
    simpa [norm_one, one_mul, mul_one] using hinner.symm
  have hcomp : q_lift ∘ QuotientAddGroup.mk =
      (QuotientAddGroup.mk : ℝ → UnitAddCircle) ∘ finOneIsometry := rfl
  have hmap1 : Measure.map q_lift (Measure.map QuotientAddGroup.mk (volume.withDensity fun x =>
      ENNReal.ofReal (gaussianWeight α (x - 0) /
        α ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))))) = torusGaussian α := by
    rw [Measure.map_map hq_meas QuotientAddGroup.measurable_coe, hcomp,
      ← Measure.map_map QuotientAddGroup.continuous_mk.measurable
        finOneIsometry.continuous.measurable,
      finOneIsometry_map_gaussianWeight α, ← htorus_eq]
  have hcov : ZLattice.covolume L₁ volume = 1 := by
    rw [Cslib.Crypto.SIS.MR07.covolume_intLattice (by simp)]
    simp
  have hmap2 : Measure.map q_lift ((ENNReal.ofReal (ZLattice.covolume L₁ volume))⁻¹ •
      Measure.map QuotientAddGroup.mk (volume.restrict F)) = (volume : Measure UnitAddCircle) := by
    rw [hcov, ENNReal.ofReal_one, inv_one, one_smul,
      Measure.map_map hq_meas QuotientAddGroup.measurable_coe, hcomp,
      ← Measure.map_map QuotientAddGroup.continuous_mk.measurable
        finOneIsometry.continuous.measurable,
      finOneIsometry_map_restrict, map_mk_restrict_Ioc_eq_volume]
  have hq_coe : Measurable (QuotientAddGroup.mk :
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) ⧸ L₁.toAddSubgroup) :=
    QuotientAddGroup.measurable_coe
  have _ : IsProbabilityMeasure (Measure.map (QuotientAddGroup.mk :
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) ⧸ L₁.toAddSubgroup)
      (volume.withDensity fun x =>
        ENNReal.ofReal (gaussianWeight α (x - 0) /
          α ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))))) :=
    (Measure.isProbabilityMeasure_map_iff hq_coe.aemeasurable).mpr (by
      simpa only [sub_zero] using ProbabilityTheory.isProbabilityMeasure_gaussianWeight
        (E := EuclideanSpace ℝ (Fin 1)) α hα)
  have _ : IsProbabilityMeasure ((ENNReal.ofReal (ZLattice.covolume L₁ volume))⁻¹ •
      Measure.map (QuotientAddGroup.mk :
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) ⧸ L₁.toAddSubgroup)
        (volume.restrict F)) := by
    rw [hcov, ENNReal.ofReal_one, inv_one, one_smul]
    refine ⟨?_⟩
    rw [Measure.map_apply hq_coe MeasurableSet.univ, Set.preimage_univ,
      ← Set.preimage_univ (f := finOneIsometry),
      ← Measure.map_apply finOneIsometry.continuous.measurable MeasurableSet.univ,
      finOneIsometry_map_restrict, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  rw [← hmap1, ← hmap2]
  exact (Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _ hq_meas).trans hbound

private lemma unifZMod_add_Ioc_slice (q : ℕ) [NeZero q] (a : ZMod q)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)) {r : ℝ | ((a.val : ℝ) + r) / (q : ℝ) ∈ S} =
      ENNReal.ofReal (q : ℝ) *
        volume (S ∩ Set.Ioc ((a.val : ℝ) / (q : ℝ)) (((a.val : ℝ) + 1) / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let A_S := S ∩ Set.Ioc ((a.val : ℝ) / (q : ℝ)) (((a.val : ℝ) + 1) / (q : ℝ))
  have hpre : {r : ℝ | ((a.val : ℝ) + r) / (q : ℝ) ∈ S} ∩ Set.Ioc (0 : ℝ) 1 =
      (fun r : ℝ => (a.val : ℝ) + r) ⁻¹' ((fun y : ℝ => (q : ℝ)⁻¹ * y) ⁻¹' A_S) := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_preimage,
      ← div_eq_inv_mul, A_S]
    constructor
    · rintro ⟨hrS, hr0, hr1⟩
      exact ⟨hrS, div_lt_div_of_pos_right (by linarith) hq_pos,
        div_le_div_of_nonneg_right (by linarith) hq_pos.le⟩
    · rintro ⟨hrS, hr_lo, hr_hi⟩
      have hlo := (div_lt_div_iff_of_pos_right hq_pos).mp hr_lo
      have hhi := (div_le_div_iff_of_pos_right hq_pos).mp hr_hi
      exact ⟨hrS, by linarith, by linarith⟩
  have hset : {r : ℝ | ((a.val : ℝ) + r) / (q : ℝ) ∈ S} =
      (fun r : ℝ => ((a.val : ℝ) + r) / (q : ℝ)) ⁻¹' S := rfl
  rw [hset, Measure.restrict_apply₀
      (hS.preimage ((measurable_const_add _).div_const _)).nullMeasurableSet,
    ← hset, hpre, measure_preimage_add volume (a.val : ℝ),
    Real.volume_preimage_mul_left (inv_ne_zero hq_pos.ne'), inv_inv, abs_of_pos hq_pos]

private lemma unifZMod_add_Ioc_partition (q : ℕ) [NeZero q] (S : Set ℝ)
    (hS : MeasurableSet S) :
    (∑ a : ZMod q, volume (S ∩ Set.Ioc ((a.val : ℝ) / (q : ℝ)) (((a.val : ℝ) + 1) / (q : ℝ)))) =
      volume (S ∩ Set.Ioc (0 : ℝ) 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hpart : (S ∩ Set.Ioc (0 : ℝ) 1) =
      ⋃ a : ZMod q, S ∩ Set.Ioc ((a.val : ℝ) / (q : ℝ)) (((a.val : ℝ) + 1) / (q : ℝ)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨hyS, hy0, hy1⟩
      let k : ℤ := ⌈y * (q : ℝ)⌉ - 1
      have hk0 : 0 ≤ k := by
        have : 1 ≤ ⌈y * (q : ℝ)⌉ := Int.ceil_pos.mpr (mul_pos hy0 hq_pos)
        omega
      have hkq : k < (q : ℤ) := by
        have hle_q : y * (q : ℝ) ≤ (q : ℤ) :=
          (mul_le_of_le_one_left hq_pos.le hy1).trans_eq (by norm_cast)
        have : ⌈y * (q : ℝ)⌉ ≤ (q : ℤ) := Int.ceil_le.mpr hle_q
        omega
      let a : ZMod q := (k.toNat : ZMod q)
      have ha_val : a.val = k.toNat := ZMod.val_natCast_of_lt (by omega)
      have ha_cast : (a.val : ℝ) = (k : ℝ) := by
        rw [ha_val]; exact_mod_cast Int.toNat_of_nonneg hk0
      refine ⟨a, hyS, ?_, ?_⟩
      · rw [ha_cast, div_lt_iff₀ hq_pos]
        by_contra hle
        have : ⌈y * (q : ℝ)⌉ ≤ k := Int.ceil_le.mpr (not_lt.mp hle)
        omega
      · rw [ha_cast, le_div_iff₀ hq_pos]
        have hceil := Int.le_ceil (y * (q : ℝ))
        have : (k : ℝ) + 1 = (⌈y * (q : ℝ)⌉ : ℝ) := by dsimp [k]; push_cast; ring
        linarith
    · rintro ⟨a, hyS, hy_lo, hy_hi⟩
      have ha0 : (0 : ℝ) ≤ (a.val : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hq_pos.le
      have ha1 : ((a.val : ℝ) + 1) / (q : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast a.val_lt) hq_pos.le
      exact ⟨hyS, ha0.trans_lt hy_lo, hy_hi.trans ha1⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun a : ZMod q =>
      S ∩ Set.Ioc ((a.val : ℝ) / (q : ℝ)) (((a.val : ℝ) + 1) / (q : ℝ))) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun y hy1 hy2 => hab ?_
    have hlt1 : (a.val : ℝ) < (b.val : ℝ) + 1 := by
      have := (div_lt_div_iff_of_pos_right hq_pos).mp (hy1.right.left.trans_le hy2.right.right)
      linarith
    have hlt2 : (b.val : ℝ) < (a.val : ℝ) + 1 := by
      have := (div_lt_div_iff_of_pos_right hq_pos).mp (hy2.right.left.trans_le hy1.right.right)
      linarith
    have h1' : (a.val : ℤ) < (b.val : ℤ) + 1 := by exact_mod_cast hlt1
    have h2' : (b.val : ℤ) < (a.val : ℤ) + 1 := by exact_mod_cast hlt2
    exact ZMod.val_injective q (by omega)
  rw [hpart, measure_iUnion hdisj fun a => hS.inter measurableSet_Ioc, tsum_fintype]

private theorem unifZMod_add_div_eq_volume (q : ℕ) [NeZero q] :
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle)).map
        (fun p : ZMod q × UnitAddCircle =>
          zmodToCircle q p.fst +
            ((((AddCircle.equivIoc (1 : ℝ) 0 p.snd : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle)) =
      (volume : Measure UnitAddCircle) := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let eqvIoc := AddCircle.equivIoc (1 : ℝ) 0
  let eqvIocR : UnitAddCircle → ℝ := fun x => (eqvIoc x : ℝ)
  have heqvR_meas : Measurable eqvIocR :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 0).measurable
  let g_unif : ZMod q × ℝ → ℝ := fun p => ((p.fst.val : ℝ) + p.snd) / (q : ℝ)
  have hg_meas : Measurable g_unif :=
    (((measurable_of_countable fun a : ZMod q => (a.val : ℝ)).comp measurable_fst).add
      measurable_snd).div_const _
  have h_sub_pres : Measure.map g_unif
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    ext S hS
    rw [Measure.map_apply hg_meas hS, Measure.prod_apply (hg_meas hS),
      PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype,
      Measure.restrict_apply hS]
    have hmul (a : ZMod q) :
        (PMF.uniformOfFintype (ZMod q)) a *
            (volume.restrict (Set.Ioc (0 : ℝ) 1)) {r : ℝ | ((a.val : ℝ) + r) / (q : ℝ) ∈ S} =
          volume (S ∩ Set.Ioc ((a.val : ℝ) / (q : ℝ)) (((a.val : ℝ) + 1) / (q : ℝ))) := by
      rw [unifZMod_add_Ioc_slice q a hS, ← mul_assoc, PMF.uniformOfFintype_apply, ZMod.card,
        ← ENNReal.ofReal_natCast q,
        ENNReal.inv_mul_cancel (by simp [NeZero.ne q]) ENNReal.ofReal_ne_top, one_mul]
    have hset (a : ZMod q) :
        Prod.mk a ⁻¹' (g_unif ⁻¹' S) = {r : ℝ | ((a.val : ℝ) + r) / (q : ℝ) ∈ S} := rfl
    simp_rw [hset, hmul]
    exact unifZMod_add_Ioc_partition q S hS
  have he : Measure.map (AddCircle.measurableEquivIoc (1 : ℝ) 0) (volume : Measure UnitAddCircle) =
      Measure.comap Subtype.val volume :=
    (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)).map_eq
  have hmap_eqv : Measure.map eqvIocR (volume : Measure UnitAddCircle) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    have h1 : Measure.map eqvIocR (volume : Measure UnitAddCircle) =
        Measure.map Subtype.val (Measure.map (AddCircle.measurableEquivIoc (1 : ℝ) 0)
          (volume : Measure UnitAddCircle)) := by
      rw [Measure.map_map measurable_subtypeVal (AddCircle.measurableEquivIoc 1 0).measurable]
      rfl
    rw [h1, he, (MeasurableEmbedding.subtypeVal measurableSet_Ioc).map_comap volume,
      Subtype.range_coe, zero_add]
  have hm_prod : Measurable fun p : ZMod q × UnitAddCircle => (p.fst, eqvIocR p.snd) :=
    measurable_fst.prodMk (heqvR_meas.comp measurable_snd)
  have hmap_prod :
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle)).map
          (fun p => (p.fst, eqvIocR p.snd)) =
        (PMF.uniformOfFintype (ZMod q)).toMeasure.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [← Measure.map_id (μ := (PMF.uniformOfFintype (ZMod q)).toMeasure), ← hmap_eqv,
      Measure.map_prod_map _ _ measurable_id heqvR_meas, Measure.map_id]
    rfl
  calc ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle)).map
        (fun p : ZMod q × UnitAddCircle =>
          zmodToCircle q p.fst +
            ((((eqvIoc p.snd : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle))
      = Measure.map (QuotientAddGroup.mk : ℝ → UnitAddCircle) (Measure.map g_unif
          (((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle)).map
            (fun p => (p.fst, eqvIocR p.snd)))) := by
        rw [Measure.map_map QuotientAddGroup.continuous_mk.measurable hg_meas,
          Measure.map_map (QuotientAddGroup.continuous_mk.measurable.comp hg_meas) hm_prod]
        congr 1; ext p; dsimp only [Function.comp_def, g_unif, eqvIocR]
        rw [add_div, QuotientAddGroup.mk_add]
        rfl
    _ = (volume : Measure UnitAddCircle) := by
        rw [hmap_prod, h_sub_pres, map_mk_restrict_Ioc_eq_volume]

private lemma zmodAddTorusGaussian_decomp (q : ℕ) [NeZero q] (a : ZMod q) (u : ℝ) :
    let eqvIoc := AddCircle.equivIoc (1 : ℝ) 0
    let shift (v : ℝ) : ZMod q := ((⌈v⌉ - 1 : ℤ) : ZMod q)
    zmodToCircle q a + ((u / (q : ℝ) : ℝ) : UnitAddCircle) =
      zmodToCircle q (a + shift u) +
        ((((eqvIoc (u : UnitAddCircle) : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro eqvIoc shift
  let r : ℝ := u - (⌈u⌉ - 1 : ℤ)
  have hr_mem : r ∈ Set.Ioc (0 : ℝ) 1 := by
    have h1 : ((⌈u⌉ - 1 : ℤ) : ℝ) < u := by
      by_contra hle; exact absurd (Int.ceil_le.mpr (not_lt.mp hle)) (by omega)
    have h2 : u ≤ (⌈u⌉ : ℝ) := Int.le_ceil u
    dsimp [r] at *
    push_cast at h1 ⊢
    exact ⟨by linarith, by linarith⟩
  have hr_eq : ((eqvIoc (u : UnitAddCircle) : ℝ)) = r := by
    have hu : (u : UnitAddCircle) = (r : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]
      rw [show -u + r = -((⌈u⌉ - 1 : ℤ) : ℝ) by dsimp [r]; ring]
      exact AddSubgroup.neg_mem _ ⟨⌈u⌉ - 1, by simp⟩
    rw [hu]
    exact AddCircle.equivIoc_coe_of_mem (by simpa using hr_mem)
  have hsplit : ((u / (q : ℝ) : ℝ) : UnitAddCircle) =
      zmodToCircle q (shift u) + ((r / (q : ℝ) : ℝ) : UnitAddCircle) := by
    have hu_eq : u / (q : ℝ) = ((⌈u⌉ - 1 : ℤ) : ℝ) / (q : ℝ) + r / (q : ℝ) := by
      dsimp [r]; ring
    rw [hu_eq, QuotientAddGroup.mk_add]
    congr 1
    simpa [shift] using (zmodToCircle_intCast q (⌈u⌉ - 1)).symm
  rw [map_add, hr_eq, hsplit]
  abel

private lemma zmodAddTorusGaussian_law_eq (q : ℕ) [NeZero q] {α : ℝ} :
    let eqvIoc := AddCircle.equivIoc (1 : ℝ) 0
    let Ψ : ZMod q × UnitAddCircle → UnitAddCircle := fun p =>
      zmodToCircle q p.fst + ((((eqvIoc p.snd : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle)
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusGaussian α)).map
        (fun p => zmodToCircle q p.fst + p.snd) =
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusGaussian ((q : ℝ) * α))).map Ψ := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  intro eqvIoc Ψ
  let shift (u : ℝ) : ZMod q := ((⌈u⌉ - 1 : ℤ) : ZMod q)
  have hshift_meas : Measurable shift :=
    (measurable_of_countable fun k : ℤ => ((k - 1 : ℤ) : ZMod q)).comp Int.measurable_ceil
  have hΨ_meas : Measurable Ψ := by
    refine ((measurable_of_countable (zmodToCircle q)).comp measurable_fst).add ?_
    refine QuotientAddGroup.continuous_mk.measurable.comp ?_
    exact (((measurable_subtypeVal.comp
      (AddCircle.measurableEquivIoc 1 0).measurable).comp measurable_snd).div_const _)
  have hscale :
      Measure.map (fun x : ℝ => (q : ℝ) * x)
          (gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal) =
        gaussianReal 0 (((q : ℝ) * α) ^ 2 / (2 * Real.pi)).toNNReal := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    congr 1; ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal']
    rw [mul_pow, mul_div_assoc, max_eq_left (by positivity), max_eq_left (by positivity)]
  have hm1 : Measurable fun p : ZMod q × UnitAddCircle => zmodToCircle q p.fst + p.snd :=
    ((measurable_of_countable (zmodToCircle q)).comp measurable_fst).add measurable_snd
  have hm2 : Measurable fun p : ZMod q × ℝ =>
      (p.fst, ((p.snd / (q : ℝ) : ℝ) : UnitAddCircle)) :=
    measurable_fst.prodMk (QuotientAddGroup.continuous_mk.measurable.comp
      (measurable_snd.div_const _))
  have hq_div_meas : Measurable fun u : ℝ => ((u / (q : ℝ) : ℝ) : UnitAddCircle) :=
    QuotientAddGroup.continuous_mk.measurable.comp (measurable_id.div_const _)
  have htorus_div : Measure.map (fun u : ℝ => ((u / (q : ℝ) : ℝ) : UnitAddCircle))
      (gaussianReal 0 (((q : ℝ) * α) ^ 2 / (2 * Real.pi)).toNNReal) = torusGaussian α := by
    rw [← hscale, Measure.map_map hq_div_meas (measurable_const_mul (q : ℝ))]
    have hcomp :
        ((fun u : ℝ => ((u / (q : ℝ) : ℝ) : UnitAddCircle)) ∘ fun x : ℝ => (q : ℝ) * x) =
          (QuotientAddGroup.mk : ℝ → UnitAddCircle) := by
      ext x; dsimp only [Function.comp_def]; rw [mul_div_cancel_left₀ _ hq_pos.ne']
    rw [hcomp, torusGaussian]
  have hprod : ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusGaussian α)) =
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
        (gaussianReal 0 (((q : ℝ) * α) ^ 2 / (2 * Real.pi)).toNNReal)).map
        (fun p => (p.fst, ((p.snd / (q : ℝ) : ℝ) : UnitAddCircle))) := by
    rw [← Measure.map_id (μ := (PMF.uniformOfFintype (ZMod q)).toMeasure), ← htorus_div,
      Measure.map_prod_map _ _ measurable_id hq_div_meas, Measure.map_id]
    rfl
  have h_lhs :
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusGaussian α)).map
          (fun p => zmodToCircle q p.fst + p.snd) =
        ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
            (gaussianReal 0 (((q : ℝ) * α) ^ 2 / (2 * Real.pi)).toNNReal)).map
          (fun p : ZMod q × ℝ =>
            zmodToCircle q p.fst + ((p.snd / (q : ℝ) : ℝ) : UnitAddCircle)) := by
    rw [hprod, Measure.map_map hm1 hm2]; rfl
  have hm_mid : Measurable fun p : ZMod q × ℝ => (p.fst + shift p.snd, (p.snd : UnitAddCircle)) :=
    ((measurable_of_countable fun p : ZMod q × ZMod q => p.fst + p.snd).comp
      (measurable_fst.prodMk (hshift_meas.comp measurable_snd))).prodMk
      (QuotientAddGroup.continuous_mk.measurable.comp measurable_snd)
  have hmid :
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
          (gaussianReal 0 (((q : ℝ) * α) ^ 2 / (2 * Real.pi)).toNNReal)).map
          (fun p : ZMod q × ℝ => (p.fst + shift p.snd, (p.snd : UnitAddCircle))) =
        (PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusGaussian ((q : ℝ) * α)) := by
    ext S hS
    rw [Measure.map_apply hm_mid hS, Measure.prod_apply_symm (hm_mid hS),
      Measure.prod_apply_symm hS, torusGaussian,
      lintegral_map (measurable_measure_prodMk_right hS) QuotientAddGroup.continuous_mk.measurable]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
    refine Finset.sum_equiv (Equiv.addRight (shift u)) (fun _ => by simp) fun a _ => ?_
    by_cases hmem : (a + shift u, (u : UnitAddCircle)) ∈ S <;>
      simp [Set.indicator, hmem, PMF.uniformOfFintype_apply]
  rw [h_lhs, ← hmid, Measure.map_map hΨ_meas hm_mid]
  congr 1; ext p; exact zmodAddTorusGaussian_decomp q p.fst p.snd

/-- **Lemma 2.6 (1D mod-`q` torus case)** ([BrakerskiLangloisPeikertRegevStehle2013], p. 7): adding
`torusGaussian α` to `zmodToCircle q` applied to a uniform element of `ZMod q` is within total
variation distance `ε`
of Haar `volume` on `UnitAddCircle` whenever `smoothingParameter (gridLattice 1 q) ε ≤ α`. -/
theorem tvDist_unifZMod_add_torusGaussian_le (q : ℕ) [NeZero q] {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hη : ZLattice.smoothingParameter (Cslib.Crypto.SIS.MR07.gridLattice 1 q) ε ≤ α) :
    tvDist (((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusGaussian α)).map
        fun p : ZMod q × UnitAddCircle => zmodToCircle q p.fst + p.snd)
      (volume : Measure UnitAddCircle) ≤ ε := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := isProb_unitAddCircle
  have _ := ProbabilityTheory.isProbabilityMeasure_torusGaussian α
  have _ := ProbabilityTheory.isProbabilityMeasure_torusGaussian ((q : ℝ) * α)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hqα_pos : 0 < (q : ℝ) * α := mul_pos hq_pos hα
  have hηR : ZLattice.smoothingParameter
      (Cslib.Crypto.SIS.MR07.intLattice (1 : Matrix (Fin 1) (Fin 1) ℤ)) ε ≤ (q : ℝ) * α := by
    calc ZLattice.smoothingParameter
          (Cslib.Crypto.SIS.MR07.intLattice (1 : Matrix (Fin 1) (Fin 1) ℤ)) ε
        = (q : ℝ) * ZLattice.smoothingParameter (Cslib.Crypto.SIS.MR07.gridLattice 1 q) ε := by
          rw [Cslib.Crypto.LWE.ModulusSwitch.smoothingParameter_gridLattice (n := 1) q hε,
            mul_inv_cancel_left₀ hq_pos.ne']
      _ ≤ (q : ℝ) * α := mul_le_mul_of_nonneg_left hη hq_pos.le
  let eqvIoc := AddCircle.equivIoc (1 : ℝ) 0
  let Ψ : ZMod q × UnitAddCircle → UnitAddCircle := fun p =>
    zmodToCircle q p.fst + ((((eqvIoc p.snd : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle)
  have hΨ_meas : Measurable Ψ := by
    refine ((measurable_of_countable (zmodToCircle q)).comp measurable_fst).add ?_
    refine QuotientAddGroup.continuous_mk.measurable.comp ?_
    exact (((measurable_subtypeVal.comp
      (AddCircle.measurableEquivIoc 1 0).measurable).comp measurable_snd).div_const _)
  calc tvDist (((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusGaussian α)).map
          fun p => zmodToCircle q p.fst + p.snd) (volume : Measure UnitAddCircle)
      = tvDist (((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
            (torusGaussian ((q : ℝ) * α))).map Ψ)
          (((PMF.uniformOfFintype (ZMod q)).toMeasure.prod volume).map Ψ) := by
        rw [zmodAddTorusGaussian_law_eq q, unifZMod_add_div_eq_volume q]
    _ ≤ tvDist ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusGaussian ((q : ℝ) * α)))
          ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod volume) :=
        Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _ hΨ_meas
    _ ≤ tvDist (PMF.uniformOfFintype (ZMod q)).toMeasure
            (PMF.uniformOfFintype (ZMod q)).toMeasure +
          tvDist (torusGaussian ((q : ℝ) * α)) (volume : Measure UnitAddCircle) :=
        tvDist_prod_le _ _ _ _
    _ ≤ 0 + ε := by
        rw [tvDist_self]
        exact add_le_add le_rfl (tvDist_torusGaussian_volume_le hqα_pos hε hηR)
    _ = ε := zero_add ε

end SmoothingAndTorus

section PeikertConvolution

private theorem measurable_gaussianMass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s) :
    Measurable fun c : E => ENNReal.ofReal (ZLattice.gaussianMass L s c) := by
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have heq : (fun c : E => ENNReal.ofReal (ZLattice.gaussianMass L s c)) =
      fun c : E => ⨆ S : Finset ↥L, ∑ z ∈ S, ENNReal.ofReal (gaussianWeight s ((z : E) - c)) := by
    ext c
    rw [← tsum_eq_iSup_sum, ZLattice.gaussianMass, ENNReal.ofReal_tsum_of_nonneg
      (fun z => (ProbabilityTheory.gaussianWeight_pos s _).le)
      (ZLattice.summable_gaussianWeight L s hs c)]
  rw [heq]
  refine Measurable.iSup fun S => Finset.measurable_sum S fun z _ => ?_
  exact ENNReal.measurable_ofReal.comp
    ((ProbabilityTheory.continuous_gaussianWeight s).measurable.comp
      (measurable_const.sub measurable_id))

/-- The map `c ↦ (ZLattice.discreteGaussian L s hs c).toMeasure` is measurable in the center
`c : E`. -/
theorem measurable_discreteGaussian_toMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s) :
    Measurable fun c : E => (ZLattice.discreteGaussian L s hs c).toMeasure := by
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun c : E => (ZLattice.discreteGaussian L s hs c).toMeasure S) =
      fun c : E => ⨆ T : Finset ↥L, ∑ z ∈ T,
        Set.indicator S (fun w => (ZLattice.discreteGaussian L s hs c) w) z := by
    ext c
    rw [← tsum_eq_iSup_sum, PMF.toMeasure_apply _ hS]
  rw [heq]
  refine Measurable.iSup fun T => Finset.measurable_sum T fun z _ => ?_
  by_cases hz : z ∈ S
  · simp only [Set.indicator_of_mem hz, ZLattice.discreteGaussian_apply]
    exact (ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.continuous_gaussianWeight s).measurable.comp
        (measurable_const.sub measurable_id))).div (measurable_gaussianMass L s hs)
  · simp only [Set.indicator_of_notMem hz, measurable_const]

/-- Two-step Peikert continuous-then-discrete Gaussian sample measure on `↥L`: sample `x ← ν_r`
from the continuous Gaussian of parameter `r` on `E`, then sample `y ← D_{L, s, x}`. -/
noncomputable def peikertSampleMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] (r s : ℝ) (hs : 0 < s) : Measure ↥L :=
  (volume.withDensity fun x : E =>
      ENNReal.ofReal (gaussianWeight r x / r ^ Module.finrank ℝ E)).bind
    fun x => (ZLattice.discreteGaussian L s hs x).toMeasure

private theorem isProbabilityMeasure_peikertSampleMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsProbabilityMeasure (peikertSampleMeasure L r s hs) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gaussianWeight (E := E) r hr
  constructor
  rw [peikertSampleMeasure,
    Measure.bind_apply MeasurableSet.univ
      (measurable_discreteGaussian_toMeasure L s hs).aemeasurable]
  simp

/-- Two-step Peikert continuous-then-discrete Gaussian `PMF` on `↥L`. -/
noncomputable def peikertSamplePMF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : PMF ↥L :=
  ⟨fun z => peikertSampleMeasure L r s hs {z}, by
    have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
    have _ := isProbabilityMeasure_peikertSampleMeasure L hr hs
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    have hdisj : Pairwise (Function.onFun Disjoint fun z : ↥L => ({z} : Set ↥L)) := by
      intro a b hab
      exact Set.disjoint_singleton.mpr hab
    rw [← measure_iUnion hdisj fun _ => measurableSet_singleton _, Set.iUnion_of_singleton,
      measure_univ]⟩

private theorem peikertSamplePMF_toMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (peikertSamplePMF L hr hs).toMeasure = peikertSampleMeasure L r s hs := by
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  ext S hS
  rw [PMF.toMeasure_apply _ hS]
  have heq : S = ⋃ z ∈ S, ({z} : Set ↥L) := by
    ext w; simp
  have htsum : (∑' z : ↥L, S.indicator (fun w => peikertSampleMeasure L r s hs {w}) z) =
      peikertSampleMeasure L r s hs S := by
    have hpart : (∑' z : ↥L, S.indicator (fun w => peikertSampleMeasure L r s hs {w}) z) =
        ∑' z : S, peikertSampleMeasure L r s hs {z.val} := by
      rw [← tsum_subtype S fun w => peikertSampleMeasure L r s hs {w}]
    have hdisj : Pairwise (Function.onFun Disjoint fun z : S => ({z.val} : Set ↥L)) := by
      intro a b hab
      exact Set.disjoint_singleton.mpr (fun h => hab (Subtype.ext h))
    rw [hpart, ← measure_iUnion hdisj fun _ => measurableSet_singleton _]
    congr 1
    ext w
    simp
  exact htsum

theorem gaussianWeight_complete_square {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (ht2 : t ^ 2 = r ^ 2 + s ^ 2) (z x : E) :
    gaussianWeight s (z - x) * gaussianWeight r x =
      gaussianWeight t z * gaussianWeight (r * s / t) (x - (r ^ 2 / t ^ 2) • z) := by
  simp only [ProbabilityTheory.gaussianWeight, ← Real.exp_add]
  congr 1
  rw [norm_sub_sq_real z x, norm_sub_sq_real x ((r ^ 2 / t ^ 2) • z), real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), real_inner_comm x z]
  field_simp
  rw [ht2]
  ring

private theorem peikert_sample_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    {r s t ε : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2)
    (hε : 0 < ε) (hη : ZLattice.smoothingParameter L ε ≤ s) (z : ↥L) :
    ENNReal.ofReal (ZLattice.covolume L volume / (t ^ Module.finrank ℝ E * (1 + ε)) *
        gaussianWeight t (z : E)) ≤ peikertSampleMeasure L r s hs {z} := by
  let d := Module.finrank ℝ E
  let u := r * s / t
  have hu : 0 < u := div_pos (mul_pos hr hs) ht
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hcov_nonneg : 0 ≤ ZLattice.covolume L volume := hcov_pos.le
  have hε1 : (0 : ℝ) < 1 + ε := by linarith
  have hbind : peikertSampleMeasure L r s hs {z} =
      ∫⁻ x : E, (ZLattice.discreteGaussian L s hs x) z *
        ENNReal.ofReal (gaussianWeight r x / r ^ d) ∂volume := by
    rw [peikertSampleMeasure, Measure.bind_apply (measurableSet_singleton z)
      (measurable_discreteGaussian_toMeasure L s hs).aemeasurable]
    simp_rw [PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z)]
    have hmeas_w : Measurable fun x : E => (ZLattice.discreteGaussian L s hs x) z := by
      simp only [ZLattice.discreteGaussian_apply]
      exact (ENNReal.measurable_ofReal.comp
        ((ProbabilityTheory.continuous_gaussianWeight s).measurable.comp
          (measurable_const.sub measurable_id))).div (measurable_gaussianMass L s hs)
    have hmeas_dens : Measurable fun x : E => ENNReal.ofReal (gaussianWeight r x / r ^ d) :=
      ENNReal.measurable_ofReal.comp
        ((ProbabilityTheory.continuous_gaussianWeight r).measurable.div_const _)
    rw [lintegral_withDensity_eq_lintegral_mul volume hmeas_dens hmeas_w]
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  let c_s : ℝ := (s ^ d / ZLattice.covolume L volume) * (1 + ε)
  have hpt (x : E) :
      ENNReal.ofReal (ZLattice.covolume L volume / (r ^ d * s ^ d * (1 + ε)) *
          gaussianWeight t (z : E)) *
        ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • (z : E))) ≤
      (ZLattice.discreteGaussian L s hs x) z * ENNReal.ofReal (gaussianWeight r x / r ^ d) := by
    have hmass_bd := (ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le L s hs ε hε hη x).2
    have hmass_pos := ZLattice.gaussianMass_pos L s hs x
    have hdiv1 : 0 ≤ gaussianWeight s ((z : E) - x) / ZLattice.gaussianMass L s x :=
      div_nonneg (ProbabilityTheory.gaussianWeight_pos s _).le hmass_pos.le
    have hdiv2 : 0 ≤ gaussianWeight r x / r ^ d :=
      div_nonneg (ProbabilityTheory.gaussianWeight_pos r x).le (pow_nonneg hr.le d)
    rw [ZLattice.discreteGaussian_apply, ← ENNReal.ofReal_div_of_pos hmass_pos,
      ← ENNReal.ofReal_mul hdiv1,
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hcov_nonneg (by positivity))
        (ProbabilityTheory.gaussianWeight_pos t _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiv_le : gaussianWeight s ((z : E) - x) / c_s ≤
        gaussianWeight s ((z : E) - x) / ZLattice.gaussianMass L s x :=
      div_le_div_of_nonneg_left (ProbabilityTheory.gaussianWeight_pos s _).le hmass_pos hmass_bd
    have hmul_le := mul_le_mul_of_nonneg_right hdiv_le hdiv2
    refine le_of_eq_of_le ?_ hmul_le
    rw [div_mul_div_comm, gaussianWeight_complete_square hr hs ht ht2 (z : E) x]
    dsimp only [c_s, u]; field_simp
  have hint_u : ∫⁻ x : E, ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • (z : E)))
      ∂volume = ENNReal.ofReal (u ^ d) := by
    have hg_int : Integrable (fun x : E => gaussianWeight u (x - (r ^ 2 / t ^ 2) • (z : E)))
        volume := by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.integrable_comp
          ((ProbabilityTheory.integrable_gaussianWeight u hu).comp_sub_right
            ((r ^ 2 / t ^ 2) • (z : E)))
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall fun _ =>
      (ProbabilityTheory.gaussianWeight_pos u _).le)]
    congr 1
    rw [integral_sub_right_eq_self (gaussianWeight u) ((r ^ 2 / t ^ 2) • (z : E)),
      ProbabilityTheory.integral_gaussianWeight u hu]
  have h_const : ENNReal.ofReal (ZLattice.covolume L volume / (t ^ d * (1 + ε)) *
      gaussianWeight t (z : E)) =
      ENNReal.ofReal (ZLattice.covolume L volume / (r ^ d * s ^ d * (1 + ε)) *
          gaussianWeight t (z : E)) * ENNReal.ofReal (u ^ d) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hcov_nonneg (by positivity))
      (ProbabilityTheory.gaussianWeight_pos t _).le)]
    congr 1; dsimp only [u]; rw [div_pow, mul_pow]; field_simp
  have hmeas_u : Measurable fun x : E =>
      ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • (z : E))) :=
    ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.continuous_gaussianWeight u).measurable.comp (measurable_id.sub_const _))
  rw [hbind, h_const, ← hint_u, ← lintegral_const_mul _ hmeas_u]
  exact lintegral_mono hpt

private theorem peikert_sample_pointwise_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    {r s t ε : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hη : ZLattice.smoothingParameter L ε ≤ s) (z : ↥L) :
    ENNReal.ofReal (1 - 2 * ε) * (ZLattice.discreteGaussian L t ht 0) z ≤
      peikertSampleMeasure L r s hs {z} := by
  let d := Module.finrank ℝ E
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hε1 : (0 : ℝ) < 1 + ε := by linarith
  have hst : s ≤ t := (sq_le_sq₀ hs.le ht.le).mp (by nlinarith [sq_nonneg r])
  have hmass_t := (ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le L t ht ε hε
    (hη.trans hst) 0).1
  have hmass_t_pos := ZLattice.gaussianMass_pos L t ht 0
  have hratio : (1 - 2 * ε) ≤ (1 - ε) / (1 + ε) := by
    rw [le_div_iff₀ hε1]
    nlinarith [sq_nonneg ε]
  refine le_trans ?_ (peikert_sample_lower_bound L hr hs ht ht2 hε hη z)
  rw [ZLattice.discreteGaussian_apply, sub_zero,
    ← ENNReal.ofReal_div_of_pos hmass_t_pos, ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 - 2 * ε) * (gaussianWeight t (z : E) / ZLattice.gaussianMass L t 0) ≤
      ((1 - ε) / (1 + ε)) * (gaussianWeight t (z : E) / ZLattice.gaussianMass L t 0) :=
    mul_le_mul_of_nonneg_right hratio (div_nonneg (ProbabilityTheory.gaussianWeight_pos t _).le
      hmass_t_pos.le)
  have h2 : (1 - ε) / ZLattice.gaussianMass L t 0 ≤ ZLattice.covolume L volume / t ^ d := by
    rw [div_le_div_iff₀ hmass_t_pos (pow_pos ht d)]
    have := mul_le_mul_of_nonneg_right hmass_t hcov_pos.le
    rw [mul_right_comm, div_mul_cancel₀ _ hcov_pos.ne'] at this
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 hε1.le)
    (ProbabilityTheory.gaussianWeight_pos t (z : E)).le
  refine h1.trans (le_trans (le_of_eq (by field_simp))
    (h3.trans_eq (by dsimp only [d]; field_simp)))

/-- **Lemma 2.10** ([BrakerskiLangloisPeikertRegevStehle2013], p. 9; Peikert 2010, Theorem 3.1,
`CloseTo` form): sampling `x ← ν_r` and `y ← D_{L, s, x}` produces a marginal `PMF` on `↥L` within
statistical distance `2 * ε`
(and hence `8 * ε`) of `D_{L, t, 0}` where `t = √(r ^ 2 + s ^ 2)`, when `η_ε(L) ≤ s` and
`0 < ε ≤ 1 / 2`. -/
theorem peikert_sample_closeTo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    {r s t ε : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hη : ZLattice.smoothingParameter L ε ≤ s) :
    CloseTo (peikertSamplePMF L hr hs) (ZLattice.discreteGaussian L t ht 0)
      (ENNReal.ofReal (2 * ε)) := by
  refine CloseTo.of_le_apply (by linarith) fun z => ?_
  change ENNReal.ofReal (1 - 2 * ε) * (ZLattice.discreteGaussian L t ht 0) z ≤
    peikertSampleMeasure L r s hs {z}
  exact peikert_sample_pointwise_le L hr hs ht ht2 hε hεhalf hη z

/-- **Lemma 2.10** ([BrakerskiLangloisPeikertRegevStehle2013], p. 9; Peikert 2010, Theorem 3.1,
`tvDist` form): total variation distance between `peikertSampleMeasure L r s hs` and
`(ZLattice.discreteGaussian L t ht 0).toMeasure` is at most `4 * ε` (and hence at most `16 * ε`).
-/
theorem peikert_sample_tvDist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    {r s t ε : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hη : ZLattice.smoothingParameter L ε ≤ s) :
    tvDist (peikertSampleMeasure L r s hs)
        (ZLattice.discreteGaussian L t ht 0).toMeasure ≤ 4 * ε := by
  have hclose := (closeTo_ofReal_iff_tvDist_le (μ := peikertSamplePMF L hr hs)
    (ν := ZLattice.discreteGaussian L t ht 0) (by linarith)).mp
    (peikert_sample_closeTo L hr hs ht ht2 hε hεhalf hη)
  rw [peikertSamplePMF_toMeasure] at hclose
  linarith

end PeikertConvolution

section GaussianVecDecomposition

/-- `Measure.pi` of i.i.d. centered Gaussians of parameter `α` coincides with `gaussianVec` of
covariance `(α ^ 2 / (2 * π)) • 1`. -/
theorem pi_gaussianReal_eq_gaussianVec (k : ℕ) (α : ℝ) :
    (Measure.pi fun _ : Fin k => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal) =
      gaussianVec ((α ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  let σ : ℝ := α / √(2 * Real.pi)
  have hscale : Measure.map (fun x : Fin k → ℝ => (σ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x)
      (gaussianVec (1 : Matrix (Fin k) (Fin k) ℝ)) =
      gaussianVec ((α ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    rw [ProbabilityTheory.gaussianVec_map Matrix.PosSemidef.one]
    congr 1
    rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    congr 1
    dsimp only [σ]
    rw [← sq, div_pow, Real.sq_sqrt (by positivity)]
  have hpi : Measure.map (fun x : Fin k → ℝ => (σ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x)
      (gaussianVec (1 : Matrix (Fin k) (Fin k) ℝ)) =
      Measure.pi fun _ : Fin k => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal := by
    rw [ProbabilityTheory.gaussianVec_one]
    have hm : (fun x : Fin k → ℝ => (σ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x) =
        fun x i => σ * x i := by
      ext x i
      simp [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul]
    rw [hm, Measure.pi_map_pi fun _ => (measurable_const_mul σ).aemeasurable]
    refine congrArg Measure.pi (funext fun _ => ?_)
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal', σ]
    rw [div_pow, Real.sq_sqrt (by positivity), mul_one, max_eq_left (by positivity)]
  exact hpi.symm.trans hscale

private lemma gaussianVec_ellipsoid_step1 {m : ℕ}
    (U' : Matrix (Fin m) (Fin (m - 1)) ℝ) {ξ α : ℝ} (hξ : 0 < ξ)
    (hsv : ∀ k : Fin (Fintype.card (Fin (m - 1))),
      Cslib.ForMathlib.Matrix.singularValues U' k ≤ ξ) :
    let c : ℝ := α ^ 2 / (2 * Real.pi)
    ((gaussianVec (c • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ))).prod
        (gaussianVec (c • (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ)))).map
        (fun p => U' *ᵥ p.fst + p.snd) =
      gaussianVec (((ξ * α) ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  intro c
  have hc : 0 ≤ c := by positivity
  have hS1 : (c • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hc
  have hS2 : (c • (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ)).PosSemidef :=
    (posSemidef_sub_mul_transpose_of_singularValues_le U' hξ.le hsv).smul hc
  have hm_u : Measurable (fun x : Fin (m - 1) → ℝ => U' *ᵥ x) := by fun_prop
  have hm_prod : Measurable (Prod.map (fun x : Fin (m - 1) → ℝ => U' *ᵥ x)
      (id : (Fin m → ℝ) → (Fin m → ℝ))) :=
    hm_u.prodMap measurable_id
  have hcomp : (fun p : (Fin (m - 1) → ℝ) × (Fin m → ℝ) => U' *ᵥ p.fst + p.snd) =
      (fun q : (Fin m → ℝ) × (Fin m → ℝ) => q.fst + q.snd) ∘
        Prod.map (fun x : Fin (m - 1) → ℝ => U' *ᵥ x) id := rfl
  have hmap_prod :
      ((gaussianVec (c • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ))).prod
          (gaussianVec (c • (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ)))).map
          (Prod.map (fun x : Fin (m - 1) → ℝ => U' *ᵥ x) id) =
        (gaussianVec (U' * (c • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * U'ᵀ)).prod
          (gaussianVec (c • (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ))) := by
    conv_rhs =>
      rw [← ProbabilityTheory.gaussianVec_map hS1 U',
        ← Measure.map_id
          (μ := gaussianVec (c • (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ))),
        Measure.map_prod_map _ _ hm_u measurable_id]
  have hpsd_u : (U' * (c • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * U'ᵀ).PosSemidef := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    exact (Matrix.posSemidef_self_mul_conjTranspose U').smul hc
  have hm_add : Measurable fun q : (Fin m → ℝ) × (Fin m → ℝ) => q.fst + q.snd :=
    measurable_fst.add measurable_snd
  rw [hcomp, ← Measure.map_map hm_add hm_prod, hmap_prod,
    ProbabilityTheory.gaussianVec_add hpsd_u hS2]
  congr 1
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← smul_add, add_sub_cancel, smul_smul]
  congr 1
  dsimp only [c]
  ring

private lemma gaussianVec_ellipsoid_step2 {m : ℕ} {ξ α : ℝ} (hξ : 0 < ξ) (hα : 0 < α) :
    Measure.map (WithLp.toLp 2)
        (gaussianVec (((ξ * α) ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin m) (Fin m) ℝ))) =
      volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (gaussianWeight (ξ * α) x /
          (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
  let σ' : ℝ := (ξ * α) / √(2 * Real.pi)
  rw [ProbabilityTheory.gaussianWeight_withDensity_eq_map_stdGaussian
      (E := EuclideanSpace ℝ (Fin m)) (ξ * α) (mul_pos hξ hα),
    ← ProbabilityTheory.map_pi_eq_stdGaussian, ← ProbabilityTheory.gaussianVec_one,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp0 : ((fun x : EuclideanSpace ℝ (Fin m) => σ' • x) ∘
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))) =
      fun x : Fin m → ℝ => σ' • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) := rfl
  have hcomp_s : (fun x : Fin m → ℝ => σ' • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))) =
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
        fun x : Fin m → ℝ => (σ' • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ x := by
    ext x i
    simp [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul]
  rw [hcomp0, hcomp_s, ← Measure.map_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.gaussianVec_map Matrix.PosSemidef.one]
  congr 2
  rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, smul_smul]
  congr 1
  dsimp only [σ']
  rw [← sq, div_pow, Real.sq_sqrt (by positivity)]

/-- Splitting isotropic continuous Gaussian noise of parameter `ξ * α` on
`EuclideanSpace ℝ (Fin m)` into `U' *ᵥ g' + f` where `g'` is i.i.d. `ν_α` on `Fin (m - 1)` and `f`
has covariance `(α ^ 2 / (2 * π)) • (ξ ^ 2 • 1 - U' * U'ᵀ)`. -/
theorem gaussianVec_ellipsoid_add_eq_gaussianWeight {m : ℕ}
    (U' : Matrix (Fin m) (Fin (m - 1)) ℝ) {ξ α : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hsv : ∀ k : Fin (Fintype.card (Fin (m - 1))),
      Cslib.ForMathlib.Matrix.singularValues U' k ≤ ξ) :
    ((Measure.pi fun _ : Fin (m - 1) =>
          gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal).prod
        (gaussianVec ((α ^ 2 / (2 * Real.pi)) •
          (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ)))).map
        (fun p : (Fin (m - 1) → ℝ) × (Fin m → ℝ) => WithLp.toLp 2 (U' *ᵥ p.fst + p.snd)) =
      volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (gaussianWeight (ξ * α) x /
          (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
  rw [pi_gaussianReal_eq_gaussianVec (m - 1) α]
  have hcomp_lp : (fun p : (Fin (m - 1) → ℝ) × (Fin m → ℝ) => WithLp.toLp 2 (U' *ᵥ p.fst + p.snd)) =
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
        (fun p => U' *ᵥ p.fst + p.snd) := rfl
  rw [hcomp_lp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianVec_ellipsoid_step1 U' hξ hsv, gaussianVec_ellipsoid_step2 hξ hα]

end GaussianVecDecomposition

end

end Cslib.Crypto.LWE.ExtendedLWE


