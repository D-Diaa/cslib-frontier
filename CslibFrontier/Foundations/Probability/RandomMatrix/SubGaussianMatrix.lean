/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SingularValueWeyl
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Foundations.Analysis.Normed.FiniteNet
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Asymptotic Sub-Gaussian Random Matrix Concentration Bounds

This file formalizes Vershynin's $\varepsilon$-net method for matrix operator norms, $\psi_2$-type
sub-Gaussian scalar and vector concentration (Bernstein-type concentration for sums of squares of
sub-Gaussian random variables), approximate-isometry singular-value equivalence, and non-asymptotic
extreme singular-value and covariance concentration inequalities for random matrices with
independent sub-Gaussian rows, following Vershynin [Vershynin2012] (`arXiv:1011.3027v7`).

## Main definitions

* `Cslib.ForMathlib.Probability.RandomMatrix.HasSubgaussianPsi2`: predicate encoding the Orlicz
  $\psi_2$-norm condition $\mathbb{E}[\exp((X / K)^2)] \le e$ for a measurable real random
  variable `X` and scale parameter `K > 0` ([Vershynin2012], Definition 5.7 and Lemma 5.5(3)).
* `Cslib.ForMathlib.Probability.RandomMatrix.HasSecondMomentMatrix`: predicate expressing that a
  random vector `X : Ω → n → ℝ` has symmetric second moment matrix
  $\Sigma = \mathbb{E}[X X^{\mathsf{T}}]$, i.e.
  $\mathbb{E}[\langle X, u \rangle^2] = u^{\mathsf{T}} \Sigma u$ for all $u \in \mathbb{R}^n$.
* `Cslib.ForMathlib.Probability.RandomMatrix.IsIsotropicVec`: specialization $\Sigma = I_n$
  ([Vershynin2012], Definition 5.19).
* `Cslib.ForMathlib.Probability.RandomMatrix.HasSubgaussianVecPsi2`: sub-Gaussian random vector
  condition $\sup_{\|u\|_2 = 1} \| \langle X, u \rangle \|_{\psi_2} \le K$ ([Vershynin2012],
  Definition 5.22).

## Main results

1. **Sphere $\varepsilon$-nets for matrix operator norms ([Vershynin2012], Lemmas 5.2–5.4) and
   approximate isometries (Lemma 5.36):**
   * `Cslib.ForMathlib.Probability.RandomMatrix.exists_euclideanSphereNet`
   * `Cslib.ForMathlib.Probability.RandomMatrix.l2_opNorm_le_of_sphere_net`
   * `Cslib.ForMathlib.Probability.RandomMatrix.l2_opNorm_le_of_quadratic_sphere_net`
   * `singularValues_mem_Icc_of_l2_opNorm_transpose_mul_sub_one_le`
   * `l2_opNorm_transpose_mul_sub_one_le_of_singularValues_mem_Icc`
2. **Sub-Gaussian $\psi_2$ equivalences, MGF, and Bernstein concentration ([Vershynin2012],
   Lemmas 5.5, 5.15, Corollary 5.17):**
   * `HasSubgaussianPsi2.tail_le`, `hasSubgaussianPsi2_of_tail`,
     `hasSubgaussianPsi2_of_hasSubgaussianMGF`,
     `HasSubgaussianPsi2.hasSubgaussianMGF_of_integral_eq_zero`
   * `Cslib.ForMathlib.Probability.RandomMatrix.HasSubgaussianPsi2.mgf_sq_sub_integral_le`
   * `Cslib.ForMathlib.Probability.RandomMatrix.measureReal_abs_sum_sq_sub_integral_ge_le`
3. **Sub-Gaussian random vectors with independent coordinates ([Vershynin2012], Lemma 5.24):**
   * `Cslib.ForMathlib.Probability.RandomMatrix.isIsotropicVec_of_iIndepFun_coords`
   * `Cslib.ForMathlib.Probability.RandomMatrix.hasSubgaussianVecPsi2_of_iIndepFun_coords`
4. **Isotropic and non-isotropic sub-Gaussian random matrices ([Vershynin2012], Theorem 5.39,
   Remark 5.40, Corollary 5.50):**
   * `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_covariance_tail`
   * `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_singularValues_tail`
   * `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_covariance_nonisotropic_tail`
   * `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_covariance_mul_tail`
   * `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_covariance_sample_complexity`
   * `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_covariance_mul_sample_complexity`

## Implementation notes

In `Theorem 5.39`, explicit dimension-free constants `C_K = 15 * K ^ 2` and
`c_K = 1 / (80 * K ^ 4)` are derived constructively using a `1/4`-net on `EuclideanSpace ℝ n` of
cardinality at most `9 ^ n`, avoiding hidden existential constants. Sample-covariance statements
explicitly require `[Nonempty m]` so `(N : ℝ)⁻¹` does not encounter Lean's `0⁻¹ = 0` junk value,
while `subgaussianMatrix_singularValues_tail` holds unconditionally for all finite `m, n`.
-/

@[expose] public section

open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

open Matrix MeasureTheory ProbabilityTheory Real

namespace Cslib.ForMathlib.Probability.RandomMatrix

/-! ### Sphere ε-nets and approximate isometries -/

section MatrixNets

/-- For every `ε > 0`, the unit sphere of `EuclideanSpace ℝ n` admits an internal `ε`-net `s` of
cardinality at most `(1 + 2 / ε) ^ Fintype.card n` ([Vershynin2012], Lemma 5.2). -/
theorem exists_euclideanSphereNet (n : Type*) [Fintype n] {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (EuclideanSpace ℝ n),
      (s.card : ℝ) ≤ (1 + 2 / ε) ^ Fintype.card n ∧
      (∀ y ∈ s, ‖y‖ = 1) ∧
      ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε := by
  simpa only [finrank_euclideanSpace] using
    Cslib.ForMathlib.NormedSpace.exists_sphereNet (EuclideanSpace ℝ n) hε

/-- Rectangular matrix `L²` operator-norm discretization on a unit-sphere `ε`-net for `ε < 1`
([Vershynin2012], Lemma 5.3). -/
theorem l2_opNorm_le_of_sphere_net {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (s : Finset (EuclideanSpace ℝ n))
    {ε C : ℝ} (hε' : ε < 1) (hC : 0 ≤ C)
    (hnet : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (hbound : ∀ y ∈ s, √(∑ i : m, (A *ᵥ y.ofLp) i ^ 2) ≤ C) :
    ‖A‖ ≤ C / (1 - ε) := by
  rw [Matrix.l2_opNorm_def]
  refine Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_sphere_net _ s hε' hC hnet ?_
  intro y hy
  have hnorm : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) y‖ = √(∑ i : m, (A *ᵥ y.ofLp) i ^ 2) := by
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  exact hnorm.symm ▸ hbound y hy

/-- Quadratic-form discretization of the `L²` operator norm of a real symmetric matrix on a
unit-sphere `ε`-net for `ε < 1 / 2` ([Vershynin2012], Lemma 5.4). -/
theorem l2_opNorm_le_of_quadratic_sphere_net {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (s : Finset (EuclideanSpace ℝ n))
    {ε C : ℝ} (hε' : ε < 1 / 2) (hC : 0 ≤ C)
    (hs : ∀ y ∈ s, ‖y‖ ≤ 1)
    (hnet : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (hbound : ∀ y ∈ s, |y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)| ≤ C) :
    ‖A‖ ≤ C / (1 - 2 * ε) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have hsym : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).IsSymmetric := by
    intro u v
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A u, v⟫ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
      Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose,
      show Aᵀ = A from by simpa only [Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hA]
  refine Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_quadratic_sphere_net _ hsym s hε' hC hs
    hnet ?_
  intro y hy
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  exact hbound y hy

private theorem l2_opNorm_hermitian_sub_one_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    ‖H - 1‖ = ‖fun i : n => hH.eigenvalues i - 1‖ := by
  have hdiff : H - 1 = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hH.eigenvectorUnitary
      (Matrix.diagonal fun i : n => hH.eigenvalues i - 1) := by
    have hdiag : (Matrix.diagonal fun i : n => hH.eigenvalues i - 1) =
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) - 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, map_sub, map_one, ← hH.spectral_theorem]
  rw [hdiff, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]

/-- Forward direction of Vershynin's approximate-isometry lemma ([Vershynin2012], Lemma 5.36):
if `‖Bᵀ * B - 1‖ ≤ max δ (δ ^ 2)` for `δ ≥ 0`, then every singular value of `B` lies in
`[1 - δ, 1 + δ]`. -/
theorem singularValues_mem_Icc_of_l2_opNorm_transpose_mul_sub_one_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hB : ‖Bᵀ * B - 1‖ ≤ max δ (δ ^ 2))
    (k : Fin (Fintype.card n)) :
    1 - δ ≤ Cslib.ForMathlib.Matrix.singularValues B k ∧
      Cslib.ForMathlib.Matrix.singularValues B k ≤ 1 + δ := by
  set H := Bᴴ * B
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hH_norm : ‖H - 1‖ ≤ max δ (δ ^ 2) := by
    simpa only [H, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) k
  have heig : Cslib.ForMathlib.Matrix.singularValues B k ^ 2 = hH.eigenvalues i₀ := by
    rw [Cslib.ForMathlib.Matrix.singularValues_sq B k]
    dsimp only [Matrix.IsHermitian.eigenvalues]
    simp only [H, i₀, Equiv.symm_apply_apply]
  have habs : |Cslib.ForMathlib.Matrix.singularValues B k ^ 2 - 1| ≤ max δ (δ ^ 2) := by
    rw [heig]
    have hle : |hH.eigenvalues i₀ - 1| ≤ ‖fun i : n => hH.eigenvalues i - 1‖ :=
      Real.norm_eq_abs _ ▸ norm_le_pi_norm (fun i : n => hH.eigenvalues i - 1) i₀
    exact hle.trans (l2_opNorm_hermitian_sub_one_eq hH ▸ hH_norm)
  have hs_nn : 0 ≤ Cslib.ForMathlib.Matrix.singularValues B k :=
    Cslib.ForMathlib.Matrix.singularValues_nonneg B k
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp habs
  have hmax : max δ (δ ^ 2) ≤ 2 * δ + δ ^ 2 :=
    max_le (by nlinarith [sq_nonneg δ]) (by nlinarith)
  refine ⟨?_, ?_⟩
  · by_cases hδ1 : 1 ≤ δ
    · linarith
    · have hmax_eq : max δ (δ ^ 2) = δ := max_eq_left (by nlinarith)
      have hsq : (1 - δ) ^ 2 ≤ Cslib.ForMathlib.Matrix.singularValues B k ^ 2 := by
        nlinarith [sq_nonneg δ]
      exact (sq_le_sq₀ (by linarith) hs_nn).mp hsq
  · have hsq : Cslib.ForMathlib.Matrix.singularValues B k ^ 2 ≤ (1 + δ) ^ 2 := by nlinarith
    exact (sq_le_sq₀ hs_nn (by linarith)).mp hsq

/-- Converse direction of Vershynin's approximate-isometry lemma ([Vershynin2012], Lemma 5.36):
if every singular value of `B` lies in `[1 - δ, 1 + δ]` for `δ ≥ 0`, then
`‖Bᵀ * B - 1‖ ≤ 3 * max δ (δ ^ 2)`. -/
theorem l2_opNorm_transpose_mul_sub_one_le_of_singularValues_mem_Icc
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ k : Fin (Fintype.card n),
      1 - δ ≤ Cslib.ForMathlib.Matrix.singularValues B k ∧
        Cslib.ForMathlib.Matrix.singularValues B k ≤ 1 + δ) :
    ‖Bᵀ * B - 1‖ ≤ 3 * max δ (δ ^ 2) := by
  set H := Bᴴ * B
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hH_eq : H - 1 = Bᵀ * B - 1 := by
    simp only [H, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hH_eq, l2_opNorm_hermitian_sub_one_eq hH,
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  let k : Fin (Fintype.card n) := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i
  have heig : hH.eigenvalues i = Cslib.ForMathlib.Matrix.singularValues B k ^ 2 := by
    rw [Cslib.ForMathlib.Matrix.singularValues_sq B k]
    rfl
  rw [heig, Real.norm_eq_abs, abs_sub_le_iff]
  obtain ⟨hlo, hhi⟩ := hB k
  have hs_nn : 0 ≤ Cslib.ForMathlib.Matrix.singularValues B k :=
    Cslib.ForMathlib.Matrix.singularValues_nonneg B k
  have hhi_sq : Cslib.ForMathlib.Matrix.singularValues B k ^ 2 ≤ (1 + δ) ^ 2 := by nlinarith
  by_cases hδ1 : δ ≤ 1
  · have hmax : δ ≤ max δ (δ ^ 2) := le_max_left _ _
    have hlo_sq : (1 - δ) ^ 2 ≤ Cslib.ForMathlib.Matrix.singularValues B k ^ 2 := by
      nlinarith
    constructor <;> nlinarith [sq_nonneg δ]
  · have hgt : 1 < δ := lt_of_not_ge hδ1
    have hmax : δ ^ 2 ≤ max δ (δ ^ 2) := le_max_right _ _
    constructor <;> nlinarith [sq_nonneg (Cslib.ForMathlib.Matrix.singularValues B k)]

end MatrixNets

/-! ### Sub-Gaussian ψ₂ random variables, equivalences, and squared Bernstein bounds -/

section SubgaussianPsi2

/-- Orlicz $\psi_2$ sub-Gaussian predicate at scale `K > 0`: `X` is `AEMeasurable` and
`𝔼[exp ((X / K) ^ 2)] ≤ e` ([Vershynin2012], Definition 5.7 and Lemma 5.5(3)). -/
structure HasSubgaussianPsi2 {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (K : ℝ) (μ : Measure Ω) : Prop where
  pos : 0 < K
  aemeasurable : AEMeasurable X μ
  integrable_exp_sq : Integrable (fun ω => Real.exp ((X ω / K) ^ 2)) μ
  integral_exp_sq_le : ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ ≤ Real.exp 1

lemma HasSubgaussianPsi2.neg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {K : ℝ}
    {μ : Measure Ω} (hX : HasSubgaussianPsi2 X K μ) :
    HasSubgaussianPsi2 (-X) K μ where
  pos := hX.pos
  aemeasurable := hX.aemeasurable.neg
  integrable_exp_sq := by
    simpa only [Pi.neg_apply, neg_div, neg_sq] using hX.integrable_exp_sq
  integral_exp_sq_le := by
    simpa only [Pi.neg_apply, neg_div, neg_sq] using hX.integral_exp_sq_le

lemma HasSubgaussianPsi2.mono {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {K K' : ℝ}
    {μ : Measure Ω} (hX : HasSubgaussianPsi2 X K μ) (hK : K ≤ K') :
    HasSubgaussianPsi2 X K' μ where
  pos := lt_of_lt_of_le hX.pos hK
  aemeasurable := hX.aemeasurable
  integrable_exp_sq := by
    have hK' : 0 < K' := lt_of_lt_of_le hX.pos hK
    refine Integrable.mono' hX.integrable_exp_sq
      (((hX.aemeasurable.div_const K').pow_const 2).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, ← sq_abs (X ω / K'),
      ← sq_abs (X ω / K), sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), abs_div, abs_div,
      abs_of_pos hK', abs_of_pos hX.pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hX.pos hK
  integral_exp_sq_le := by
    have hK' : 0 < K' := lt_of_lt_of_le hX.pos hK
    refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
      (Real.exp_pos _).le) hX.integrable_exp_sq (Filter.Eventually.of_forall fun ω => ?_))
      hX.integral_exp_sq_le
    rw [Real.exp_le_exp, ← sq_abs (X ω / K'), ← sq_abs (X ω / K),
      sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), abs_div, abs_div, abs_of_pos hK',
      abs_of_pos hX.pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hX.pos hK

lemma HasSubgaussianPsi2.const_mul {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {K c : ℝ}
    {μ : Measure Ω} (hX : HasSubgaussianPsi2 X K μ) (hc : c ≠ 0) :
    HasSubgaussianPsi2 (fun ω => c * X ω) (|c| * K) μ where
  pos := mul_pos (abs_pos.mpr hc) hX.pos
  aemeasurable := hX.aemeasurable.const_mul c
  integrable_exp_sq := by
    refine hX.integrable_exp_sq.congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    congr 1
    rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
    field_simp [hc, hX.pos.ne']
  integral_exp_sq_le := by
    calc ∫ ω, Real.exp ((c * X ω / (|c| * K)) ^ 2) ∂μ
        = ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          dsimp only
          congr 1
          rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
          field_simp [hc, hX.pos.ne']
      _ ≤ Real.exp 1 := hX.integral_exp_sq_le

lemma HasSubgaussianPsi2.comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'} {g : Ω' → ℝ} {K : ℝ}
    (hf : MeasurePreserving f μ ν) (hg : HasSubgaussianPsi2 g K ν) :
    HasSubgaussianPsi2 (g ∘ f) K μ where
  pos := hg.pos
  aemeasurable := hg.aemeasurable.comp_quasiMeasurePreserving hf.quasiMeasurePreserving
  integrable_exp_sq := hf.integrable_comp_of_integrable hg.integrable_exp_sq
  integral_exp_sq_le := by
    have h : ∫ ω, Real.exp ((g (f ω) / K) ^ 2) ∂μ = ∫ x, Real.exp ((g x / K) ^ 2) ∂ν := by
      rw [← hf.map_eq, integral_map hf.aemeasurable
        (hf.map_eq ▸ hg.integrable_exp_sq.aestronglyMeasurable)]
    simpa only [Function.comp_apply, h] using hg.integral_exp_sq_le

theorem hasSubgaussianPsi2_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 < K) :
    HasSubgaussianPsi2 (fun _ : Ω => (0 : ℝ)) K μ where
  pos := hK
  aemeasurable := aemeasurable_const
  integrable_exp_sq := by
    simpa only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero]
      using integrable_const (1 : ℝ)
  integral_exp_sq_le := by
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero,
      integral_const, probReal_univ, smul_eq_mul, mul_one, Real.one_le_exp_iff, zero_le_one]

theorem hasSubgaussianPsi2_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ} (hK : 0 < K) (hmeas : AEMeasurable X μ)
    (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ K) :
    HasSubgaussianPsi2 X K μ where
  pos := hK
  aemeasurable := hmeas
  integrable_exp_sq := by
    refine Integrable.mono' (integrable_const (Real.exp 1))
      (((hmeas.div_const K).pow_const 2).exp.aestronglyMeasurable) ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have h1 : |X ω / K| ≤ 1 := by
      rw [abs_div, abs_of_pos hK]
      exact (div_le_one hK).mpr hω
    nlinarith [sq_abs (X ω / K), abs_nonneg (X ω / K)]
  integral_exp_sq_le := by
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (integrable_const (Real.exp 1)) ?_).trans_eq ?_
    · filter_upwards [hbound] with ω hω
      rw [Real.exp_le_exp]
      have h1 : |X ω / K| ≤ 1 := by
        rw [abs_div, abs_of_pos hK]
        exact (div_le_one hK).mpr hω
      nlinarith [sq_abs (X ω / K), abs_nonneg (X ω / K)]
    · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Tail probability bound implied by `HasSubgaussianPsi2` ([Vershynin2012], Lemma 5.5,
`(3) ⇒ (1)`). -/
theorem HasSubgaussianPsi2.tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ} (hX : HasSubgaussianPsi2 X K μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ Real.exp (1 - (t / K) ^ 2) := by
  have hmul : Real.exp ((t / K) ^ 2) * μ.real {ω | t ≤ |X ω|} ≤
      ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ := by
    have h1 : Real.exp ((t / K) ^ 2) * μ.real {ω | t ≤ |X ω|} ≤
        Real.exp ((t / K) ^ 2) *
          μ.real {ω | Real.exp ((t / K) ^ 2) ≤ Real.exp ((X ω / K) ^ 2)} :=
      mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => by
        simp only [Set.mem_ofPred_eq, Real.exp_le_exp] at hω ⊢
        rw [← sq_abs (X ω / K), sq_le_sq₀ (div_nonneg ht hX.pos.le) (abs_nonneg _), abs_div,
          abs_of_pos hX.pos]
        exact div_le_div_of_nonneg_right hω hX.pos.le) (Real.exp_pos _).le
    exact h1.trans (MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hX.integrable_exp_sq
      (Real.exp ((t / K) ^ 2)))
  have hle : Real.exp ((t / K) ^ 2) * μ.real {ω | t ≤ |X ω|} ≤ Real.exp 1 :=
    hmul.trans hX.integral_exp_sq_le
  rw [Real.exp_sub, div_eq_inv_mul]
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hle

private lemma lintegral_ofReal_exp_Ioi_le {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (C * 2 * u * Real.exp (-(C + 1) * u ^ 2)) ∂volume =
      ENNReal.ofReal (C / (C + 1)) := by
  let g' : ℝ → ℝ := fun u => C * 2 * u * Real.exp (-(C + 1) * u ^ 2)
  let F : ℝ → ℝ := fun u => -(C / (C + 1)) * Real.exp (-(C + 1) * u ^ 2)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (g' u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -(C + 1) * t ^ 2) (-(C + 1) * (2 * u)) u :=
      ((hasDerivAt_pow 2 u).const_mul (-(C + 1))).congr_deriv (by ring)
    refine (h1.exp.const_mul (-(C / (C + 1)))).congr_deriv ?_
    simp only [g']
    field_simp [show C + 1 ≠ 0 by linarith]
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun u : ℝ => -(C + 1) * u ^ 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) (Filter.tendsto_pow_atTop (by norm_num))
    rw [show (0 : ℝ) = -(C / (C + 1)) * 0 by ring]
    exact (Real.tendsto_exp_atBot.comp hlim).const_mul (-(C / (C + 1)))
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g' u := fun u hu => by
    simp only [Set.mem_Ioi] at hu
    exact mul_nonneg (mul_nonneg (mul_nonneg hC (by norm_num)) hu.le) (Real.exp_pos _).le
  have hint_on : IntegrableOn g' (Set.Ioi 0) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend
  have hint_val : ∫ u in Set.Ioi 0, g' u = C / (C + 1) := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_on htend]
    simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, zero_sub, neg_neg]
  rw [← hint_val, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_restrict_of_forall_mem measurableSet_Ioi hpos)]

private lemma lintegral_ofReal_exp_sq_sub_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K C : ℝ} (hC : 0 ≤ C) (hK : 0 < K)
    (hmeas : AEMeasurable X μ)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ C * Real.exp (-(t / K) ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω / (K * √(C + 2))) ^ 2) - 1) ∂μ ≤
      ENNReal.ofReal (C / (C + 1)) := by
  let K' := K * √(C + 2)
  have hK' : 0 < K' := mul_pos hK (Real.sqrt_pos.mpr (by linarith))
  let f : Ω → ℝ := fun ω => |X ω| / K'
  let g : ℝ → ℝ := fun u => 2 * u * Real.exp (u ^ 2)
  have hg_cont : Continuous g := ((continuous_const.mul continuous_id).mul
    (Real.continuous_exp.comp (continuous_pow 2)))
  have h_ftc : ∀ ω, ∫ u in (0 : ℝ)..f ω, g u = Real.exp ((X ω / K') ^ 2) - 1 := by
    intro ω
    have hderiv : ∀ x ∈ Set.uIcc 0 (f ω),
        HasDerivAt (fun u => Real.exp (u ^ 2)) (g x) x := fun x _ =>
      (hasDerivAt_pow 2 x).exp.congr_deriv (by simp only [g]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 (f ω)),
      zero_pow (by norm_num), Real.exp_zero,
      show f ω ^ 2 = (X ω / K') ^ 2 by simp only [f, div_pow, sq_abs]]
  have hlayer := MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul μ
    (Filter.Eventually.of_forall fun ω => div_nonneg (abs_nonneg (X ω)) hK'.le)
    ((continuous_abs.measurable.comp_aemeasurable hmeas).div_const K')
    (fun t _ => hg_cont.intervalIntegrable 0 t)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
      simp only [Set.mem_Ioi] at hu; exact mul_nonneg (mul_nonneg (by norm_num) hu.le)
        (Real.exp_pos _).le)
  dsimp only [f] at h_ftc
  simp_rw [h_ftc] at hlayer
  rw [hlayer, ← lintegral_ofReal_exp_Ioi_le hC]
  refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
  simp only [Set.mem_Ioi] at hu
  have hset : {a : Ω | u ≤ f a} = {a : Ω | u * K' ≤ |X a|} := by
    ext a
    change u ≤ |X a| / K' ↔ u * K' ≤ |X a|
    exact le_div_iff₀ hK'
  have hmu : μ {a | u ≤ f a} ≤ ENNReal.ofReal (C * Real.exp (-(C + 2) * u ^ 2)) := by
    rw [hset, ← ENNReal.ofReal_toReal (measure_lt_top μ _).ne, ← MeasureTheory.measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub := htail (u * K') (mul_nonneg hu.le hK'.le)
    have hexp : -((u * K') / K) ^ 2 = -(C + 2) * u ^ 2 := by
      have hsq : √(C + 2) ^ 2 = C + 2 := Real.sq_sqrt (by linarith)
      calc -((u * (K * √(C + 2))) / K) ^ 2
          = -(u * √(C + 2)) ^ 2 := by field_simp [hK.ne']
        _ = -((√(C + 2) ^ 2) * u ^ 2) := by ring
        _ = -(C + 2) * u ^ 2 := by rw [hsq]; ring
    rwa [hexp] at hsub
  calc μ {a | u ≤ f a} * ENNReal.ofReal (g u)
      ≤ ENNReal.ofReal (C * Real.exp (-(C + 2) * u ^ 2)) * ENNReal.ofReal (g u) := by
        gcongr
    _ = ENNReal.ofReal (C * 2 * u * Real.exp (-(C + 1) * u ^ 2)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le)]
        congr 1
        calc C * Real.exp (-(C + 2) * u ^ 2) * (2 * u * Real.exp (u ^ 2))
            = C * 2 * u * (Real.exp (-(C + 2) * u ^ 2) * Real.exp (u ^ 2)) := by ring
          _ = C * 2 * u * Real.exp (-(C + 1) * u ^ 2) := by
              rw [← Real.exp_add]; congr 2; ring

/-- Sub-Gaussian equivalence from Gaussian tail bound to Orlicz `ψ₂` bound
([Vershynin2012], Lemma 5.5, `(1) ⇒ (3)`). -/
theorem hasSubgaussianPsi2_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {C K : ℝ} (hmeas : AEMeasurable X μ)
    (hC : 0 ≤ C) (hK : 0 < K)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ C * Real.exp (-(t / K) ^ 2)) :
    HasSubgaussianPsi2 X (K * √(C + 2)) μ := by
  let K' := K * √(C + 2)
  have hK' : 0 < K' := mul_pos hK (Real.sqrt_pos.mpr (by linarith))
  let h : Ω → ℝ := fun ω => Real.exp ((X ω / K') ^ 2) - 1
  have hh_nn : ∀ ω, 0 ≤ h ω := fun ω =>
    sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))
  have hh_lint := lintegral_ofReal_exp_sq_sub_one_le hC hK hmeas htail
  have hh_fin : HasFiniteIntegral h μ := by
    have hnorm : ∀ ω, ‖h ω‖ₑ = ENNReal.ofReal (h ω) := fun ω => Real.eNorm_of_nonneg (hh_nn ω)
    simpa only [HasFiniteIntegral, hnorm] using hh_lint.trans_lt ENNReal.ofReal_lt_top
  have hh_int : Integrable h μ :=
    ⟨(((hmeas.div_const K').pow_const 2).exp.sub_const 1).aestronglyMeasurable, hh_fin⟩
  have hh_le : ∫ ω, h ω ∂μ ≤ C / (C + 1) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg hC (by linarith)),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh_int
        (Filter.Eventually.of_forall hh_nn)]
    exact hh_lint
  have hexp_eq : (fun ω => Real.exp ((X ω / K') ^ 2)) = fun ω => h ω + 1 := by ext ω; ring
  have hint_exp : Integrable (fun ω => Real.exp ((X ω / K') ^ 2)) μ :=
    (hh_int.add (integrable_const (1 : ℝ))).congr (Filter.Eventually.of_forall fun ω => by
      simp only [Pi.add_apply, h]; ring)
  refine ⟨hK', hmeas, hint_exp, ?_⟩
  rw [hexp_eq, integral_add hh_int (integrable_const (1 : ℝ))]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hdiv : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- Bridge from Mathlib's `HasSubgaussianMGF` to `HasSubgaussianPsi2` whenever `8 * c ≤ K ^ 2`. -/
theorem hasSubgaussianPsi2_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ)
    {K : ℝ} (hK : 0 < K) (hKc : 8 * (c : ℝ) ≤ K ^ 2) :
    HasSubgaussianPsi2 X K μ := by
  rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hcpos
  · have hc_zero : c = 0 := NNReal.coe_injective hc0.symm
    subst hc_zero
    have hae : X =ᵐ[μ] 0 := hX.ae_eq_zero_of_hasSubgaussianMGF_zero
    exact hasSubgaussianPsi2_of_ae_abs_le hK hX.aemeasurable
      (hae.mono fun ω hω => by simp only [hω, Pi.zero_apply, abs_zero, hK.le])
  · let K₀ := √(2 * (c : ℝ))
    have hK₀ : 0 < K₀ := Real.sqrt_pos.mpr (by linarith)
    have htail : ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-(t / K₀) ^ 2) := by
      intro t ht
      have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := fun ω hω => by
        change t ≤ |X ω| at hω
        exact le_abs.mp hω
      have h1 := hX.measure_ge_le ht
      have h2 : μ.real {ω | t ≤ -X ω} ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) := hX.neg.measure_ge_le ht
      have hexp : -(t / K₀) ^ 2 = -t ^ 2 / (2 * (c : ℝ)) := by
        rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      rw [hexp]
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
      linarith
    have hpsi := hasSubgaussianPsi2_of_tail hX.aemeasurable (by norm_num) hK₀ htail
    refine hpsi.mono ?_
    have hK₀_sq : (K₀ * √(2 + 2)) ^ 2 = 8 * (c : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]; ring
    exact (sq_le_sq₀ (by positivity) hK.le).mp (hK₀_sq.symm ▸ hKc)

lemma HasSubgaussianPsi2.integrable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {K : ℝ} (hX : HasSubgaussianPsi2 X K μ) :
    Integrable (fun ω => X ω ^ 2) μ := by
  have hint_u : Integrable (fun ω => (X ω / K) ^ 2) μ := by
    refine Integrable.mono' hX.integrable_exp_sq
      (((hX.aemeasurable.div_const K).pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [Real.add_one_le_exp ((X ω / K) ^ 2)]
  have heq : (fun ω => X ω ^ 2) = fun ω => K ^ 2 * (X ω / K) ^ 2 := by
    ext ω; field_simp [hX.pos.ne']
  rw [heq]
  exact hint_u.const_mul (K ^ 2)

lemma HasSubgaussianPsi2.integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {K : ℝ} (hX : HasSubgaussianPsi2 X K μ) :
    Integrable X μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hX.integrable_sq)
    hX.aemeasurable.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|X ω| - 1), sq_abs (X ω)]

private lemma exp_le_quadratic_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => 1 + s + s ^ 2 / 2 - Real.exp s)
      (1 + t - Real.exp t) t := fun t =>
    ((((hasDerivAt_id t).const_add 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub
      (Real.hasDerivAt_exp t)).congr_deriv (by ring)
  have hnonpos : ∀ t : ℝ, 1 + t - Real.exp t ≤ 0 := fun t => by
    linarith [Real.add_one_le_exp t]
  have h0 := antitone_of_hasDerivAt_nonpos hderiv hnonpos hx
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, sub_self] at h0
  linarith

private lemma exp_le_one_add_add_sq_mul_exp_sq (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp (x ^ 2) := by
  rcases le_total x 0 with hx0 | hx0
  · have hquad := exp_le_quadratic_of_nonpos hx0
    have hge1 : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
    nlinarith [sq_nonneg x]
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hconc : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + 2 * t - Real.exp t := fun t ht => by
        have hexp : Real.exp t ≤ (1 - t) * Real.exp 0 + t * Real.exp 1 := by
          have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.mpr ht.2) ht.1
            (by ring)
          simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using this
        nlinarith [Real.exp_zero, Real.exp_one_lt_d9, ht.1, ht.2]
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s => 1 + s + s ^ 2 - Real.exp s) (1 + 2 * t - Real.exp t) t :=
        fun t _ => ((((hasDerivAt_id t).const_add 1).add (hasDerivAt_pow 2 t)).sub
          (Real.hasDerivAt_exp t)).congr_deriv (by ring)
      have hmono : MonotoneOn (fun s => 1 + s + s ^ 2 - Real.exp s) (Set.Icc 0 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (by fun_prop)
          (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht => hconc t (interior_subset ht))
      have h0 := hmono (Set.left_mem_Icc.mpr zero_le_one) ⟨hx0, hx1⟩ hx0
      simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Real.exp_zero, sub_self] at h0
      have hge1 : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
      nlinarith [sq_nonneg x]
    · have hxsq : x ≤ x ^ 2 := by nlinarith
      have hx1sq : 1 ≤ x ^ 2 := by nlinarith
      have hexp : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr hxsq
      nlinarith [Real.exp_pos (x ^ 2)]

private lemma mgf_le_of_psi2_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K t : ℝ} (hX : HasSubgaussianPsi2 X K μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (hsmall : (t * K) ^ 2 ≤ 1 / 2) :
    mgf X μ t ≤ Real.exp (6 * K ^ 2 * t ^ 2) := by
  have hpoint : ∀ ω, Real.exp (t * X ω) ≤
      1 + t * X ω + 2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2) := by
    intro ω
    have h1 := exp_le_one_add_add_sq_mul_exp_sq (t * X ω)
    have h2 : (t * X ω) ^ 2 = (t * K) ^ 2 * (X ω / K) ^ 2 := by field_simp [hX.pos.ne']
    have h3 : (t * X ω) ^ 2 ≤ (X ω / K) ^ 2 / 2 := by rw [h2]; nlinarith [sq_nonneg (X ω / K)]
    have h4 : (X ω / K) ^ 2 * Real.exp ((X ω / K) ^ 2 / 2) ≤
        2 * Real.exp ((X ω / K) ^ 2) := by
      have hlin := Real.add_one_le_exp ((X ω / K) ^ 2 / 2)
      have hsplit : Real.exp ((X ω / K) ^ 2) =
          Real.exp ((X ω / K) ^ 2 / 2) * Real.exp ((X ω / K) ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos ((X ω / K) ^ 2 / 2)]
    have h5 : (t * X ω) ^ 2 * Real.exp ((t * X ω) ^ 2) ≤
        2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2) := by
      calc (t * X ω) ^ 2 * Real.exp ((t * X ω) ^ 2)
          ≤ (t * K) ^ 2 * ((X ω / K) ^ 2 * Real.exp ((X ω / K) ^ 2 / 2)) := by
            rw [h2, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by rw [← h2]; exact h3)) (sq_nonneg _)) (sq_nonneg _)
        _ ≤ (t * K) ^ 2 * (2 * Real.exp ((X ω / K) ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = 2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2) := by ring
    linarith
  have hint1a : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have hint1b : Integrable (fun ω => t * X ω) μ := hX.integrable.const_mul t
  have hint1 : Integrable (fun ω => 1 + t * X ω) μ := hint1a.add hint1b
  have hint2 : Integrable (fun ω => 2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2)) μ :=
    hX.integrable_exp_sq.const_mul _
  have hint_rhs : Integrable (fun ω =>
      1 + t * X ω + 2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2)) μ := hint1.add hint2
  have hint_lhs : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    refine Integrable.mono' hint_rhs ((hX.aemeasurable.const_mul t).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpoint ω
  calc mgf X μ t = ∫ ω, Real.exp (t * X ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 + t * X ω + 2 * (t * K) ^ 2 * Real.exp ((X ω / K) ^ 2)) ∂μ :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = 1 + t * ∫ ω, X ω ∂μ + 2 * (t * K) ^ 2 * ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ := by
        rw [integral_add hint1 hint2, integral_add hint1a hint1b, integral_const_mul,
          integral_const_mul]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ ≤ 1 + 2 * (t * K) ^ 2 * Real.exp 1 := by
        rw [hmean, mul_zero, add_zero]
        gcongr
        exact hX.integral_exp_sq_le
    _ ≤ 1 + 6 * K ^ 2 * t ^ 2 := by nlinarith [Real.exp_one_lt_d9, sq_nonneg (t * K)]
    _ ≤ Real.exp (6 * K ^ 2 * t ^ 2) := by linarith [Real.add_one_le_exp (6 * K ^ 2 * t ^ 2)]

private lemma mgf_le_of_psi2_large {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K t : ℝ} (hX : HasSubgaussianPsi2 X K μ)
    (hbig : 1 / 2 < (t * K) ^ 2) :
    mgf X μ t ≤ Real.exp (6 * K ^ 2 * t ^ 2) := by
  have hpoint : ∀ ω, Real.exp (t * X ω) ≤
      Real.exp ((t * K) ^ 2 / 2) * (1 + Real.exp ((X ω / K) ^ 2)) := by
    intro ω
    have hcs : t * X ω ≤ (t * K) ^ 2 / 2 + (X ω / K) ^ 2 / 2 := by
      have : 0 ≤ (t * K - X ω / K) ^ 2 / 2 := by positivity
      have hid : (t * K) ^ 2 / 2 + (X ω / K) ^ 2 / 2 - t * X ω =
          (t * K - X ω / K) ^ 2 / 2 := by field_simp [hX.pos.ne']; ring
      linarith
    have hhalf : Real.exp ((X ω / K) ^ 2 / 2) ≤ 1 + Real.exp ((X ω / K) ^ 2) := by
      have : (X ω / K) ^ 2 / 2 ≤ (X ω / K) ^ 2 := by nlinarith [sq_nonneg (X ω / K)]
      linarith [Real.exp_le_exp.mpr this]
    calc Real.exp (t * X ω)
        ≤ Real.exp ((t * K) ^ 2 / 2 + (X ω / K) ^ 2 / 2) := Real.exp_le_exp.mpr hcs
      _ = Real.exp ((t * K) ^ 2 / 2) * Real.exp ((X ω / K) ^ 2 / 2) := Real.exp_add _ _
      _ ≤ Real.exp ((t * K) ^ 2 / 2) * (1 + Real.exp ((X ω / K) ^ 2)) :=
          mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
  have hint_rhs : Integrable (fun ω =>
      Real.exp ((t * K) ^ 2 / 2) * (1 + Real.exp ((X ω / K) ^ 2))) μ :=
    ((integrable_const (1 : ℝ)).add hX.integrable_exp_sq).const_mul _
  have hint_lhs : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    refine Integrable.mono' hint_rhs ((hX.aemeasurable.const_mul t).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpoint ω
  calc mgf X μ t = ∫ ω, Real.exp (t * X ω) ∂μ := rfl
    _ ≤ ∫ ω, Real.exp ((t * K) ^ 2 / 2) * (1 + Real.exp ((X ω / K) ^ 2)) ∂μ :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = Real.exp ((t * K) ^ 2 / 2) * (1 + ∫ ω, Real.exp ((X ω / K) ^ 2) ∂μ) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hX.integrable_exp_sq]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ ≤ Real.exp ((t * K) ^ 2 / 2) * (1 + Real.exp 1) := by gcongr; exact hX.integral_exp_sq_le
    _ ≤ Real.exp ((t * K) ^ 2 / 2) * Real.exp 2 := by
        gcongr
        have h4 : (1 + Real.exp 1) ≤ 4 := by linarith [Real.exp_one_lt_d9]
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith
        linarith
    _ = Real.exp ((t * K) ^ 2 / 2 + 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (6 * K ^ 2 * t ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

/-- From Orlicz `ψ₂` bound and zero mean to Mathlib's `HasSubgaussianMGF` with variance proxy
`12 * K ^ 2` ([Vershynin2012], Lemma 5.5, `(3) ⇒ (5)`). -/
theorem HasSubgaussianPsi2.hasSubgaussianMGF_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ}
    (hX : HasSubgaussianPsi2 X K μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    HasSubgaussianMGF X (Real.toNNReal (12 * K ^ 2)) μ where
  integrable_exp_mul t := by
    refine Integrable.mono' ((hX.integrable_exp_sq).const_mul (Real.exp ((t * K) ^ 2 / 2)))
      ((hX.aemeasurable.const_mul t).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    have hsq : 0 ≤ (t * K - X ω / K) ^ 2 / 2 := by positivity
    have hid : (t * K) ^ 2 / 2 + (X ω / K) ^ 2 - t * X ω =
        (t * K - X ω / K) ^ 2 / 2 + (X ω / K) ^ 2 / 2 := by
      field_simp [hX.pos.ne']; ring
    linarith [sq_nonneg (X ω / K)]
  mgf_le t := by
    rw [show (Real.toNNReal (12 * K ^ 2) : ℝ) * t ^ 2 / 2 = 6 * K ^ 2 * t ^ 2 by
      rw [Real.coe_toNNReal _ (by positivity)]; ring]
    by_cases hsmall : (t * K) ^ 2 ≤ 1 / 2
    · exact mgf_le_of_psi2_small hX hmean hsmall
    · exact mgf_le_of_psi2_large hX (lt_of_not_ge hsmall)

private lemma exp_mul_le_linear_add_sq_exp {s u : ℝ} (hs : s ≤ 1) (hu : 0 ≤ u) :
    Real.exp (s * u) ≤ 1 + s * u + s ^ 2 * (Real.exp u - 1 - u) := by
  rcases le_or_gt s 0 with hs0 | hs0
  · have hquad_neg := exp_le_quadratic_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs0 hu)
    have hq := Real.quadratic_le_exp_of_nonneg hu
    nlinarith [sq_nonneg s, show (s * u) ^ 2 / 2 = s ^ 2 * (u ^ 2 / 2) by ring]
  · have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun r => 1 + s * r + s ^ 2 * (Real.exp r - 1 - r) - Real.exp (s * r))
          (s * (1 - s + s * Real.exp t - Real.exp (s * t))) t := fun t _ => by
      have h1 : HasDerivAt (fun r => 1 + s * r) s t :=
        (((hasDerivAt_id t).const_mul s).const_add 1).congr_deriv (by ring)
      have h2 : HasDerivAt (fun r => s ^ 2 * (Real.exp r - 1 - r)) (s ^ 2 * (Real.exp t - 1)) t :=
        (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).const_mul (s ^ 2)
      have h3 : HasDerivAt (fun r => Real.exp (s * r)) (s * Real.exp (s * t)) t :=
        (((hasDerivAt_id t).const_mul s).exp).congr_deriv (by dsimp only [id]; ring)
      exact ((h1.add h2).sub h3).congr_deriv (by ring)
    have hnonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        0 ≤ s * (1 - s + s * Real.exp t - Real.exp (s * t)) := fun t ht => by
      have ht0 : 0 ≤ t := interior_subset ht
      have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr hs) hs0.le
        (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      exact mul_nonneg hs0.le (sub_nonneg.mpr hconv)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt) hnonneg
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at h0
    linarith

private lemma mgf_sq_sub_integral_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K θ : ℝ} (hX : HasSubgaussianPsi2 X K μ)
    (hθ : |θ| ≤ 1 / (2 * K ^ 2)) :
    let U : Ω → ℝ := fun ω => (X ω / K) ^ 2
    let m : ℝ := ∫ ω, U ω ∂μ
    let s : ℝ := θ * K ^ 2
    Integrable (fun ω => Real.exp (s * U ω)) μ ∧
      ∫ ω, Real.exp (s * U ω) ∂μ ≤ 1 + s * m + s ^ 2 * (Real.exp 1 - 1 - m) ∧
      m ≤ Real.exp 1 - 1 := by
  intro U m s
  have hK2pos : 0 < K ^ 2 := sq_pos_of_pos hX.pos
  have hs_le1 : s ≤ 1 := by
    have : |s| ≤ 1 / 2 := by
      rw [show |s| = |θ| * K ^ 2 by simp only [s, abs_mul, abs_of_pos hK2pos]]
      have hle := (le_div_iff₀ (mul_pos two_pos hK2pos)).mp hθ
      nlinarith
    linarith [(abs_le.mp this).2]
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω => sq_nonneg _
  have hU_int : Integrable U μ := by
    have : U = fun ω => (1 / K ^ 2) * X ω ^ 2 := by ext ω; simp only [U]; ring
    rw [this]; exact hX.integrable_sq.const_mul _
  have hU_exp_int : Integrable (fun ω => Real.exp (s * U ω)) μ := by
    refine Integrable.mono' hX.integrable_exp_sq
      ((((hX.aemeasurable.div_const K).pow_const 2).const_mul s).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_of_le_one_left (hU_nn ω) hs_le1
  have hint_lin : Integrable (fun ω => 1 + s * U ω) μ :=
    (integrable_const (1 : ℝ)).add (hU_int.const_mul s)
  have hint_sub1 : Integrable (fun ω => Real.exp (U ω) - 1) μ :=
    hX.integrable_exp_sq.sub (integrable_const 1)
  have hint_sub2 : Integrable (fun ω => Real.exp (U ω) - 1 - U ω) μ := hint_sub1.sub hU_int
  have hint_tail : Integrable (fun ω => s ^ 2 * (Real.exp (U ω) - 1 - U ω)) μ :=
    hint_sub2.const_mul (s ^ 2)
  have hint_rhs : Integrable (fun ω => 1 + s * U ω + s ^ 2 * (Real.exp (U ω) - 1 - U ω)) μ :=
    hint_lin.add hint_tail
  refine ⟨hU_exp_int, ?_, ?_⟩
  · calc ∫ ω, Real.exp (s * U ω) ∂μ
        ≤ ∫ ω, (1 + s * U ω + s ^ 2 * (Real.exp (U ω) - 1 - U ω)) ∂μ :=
          integral_mono hU_exp_int hint_rhs fun ω => exp_mul_le_linear_add_sq_exp hs_le1 (hU_nn ω)
      _ = 1 + s * m + s ^ 2 * (∫ ω, Real.exp (U ω) ∂μ - 1 - m) := by
          rw [integral_add hint_lin hint_tail,
            integral_add (integrable_const (1 : ℝ)) (hU_int.const_mul s),
            integral_const_mul, integral_const_mul, integral_sub hint_sub1 hU_int,
            integral_sub hX.integrable_exp_sq (integrable_const 1)]
          simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, U, m]
      _ ≤ 1 + s * m + s ^ 2 * (Real.exp 1 - 1 - m) := by gcongr; exact hX.integral_exp_sq_le
  · have h1 := integral_mono ((integrable_const (1 : ℝ)).add hU_int) hX.integrable_exp_sq
      fun ω => by dsimp only [Pi.add_apply]; linarith [Real.add_one_le_exp (U ω)]
    change ∫ ω, (1 : ℝ) + U ω ∂μ ≤ _ at h1
    rw [integral_add (integrable_const (1 : ℝ)) hU_int] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    linarith [hX.integral_exp_sq_le]

/-- Sub-exponential MGF bound for the centered square of a $\psi_2$ sub-Gaussian random variable
([Vershynin2012], Lemma 5.15). -/
theorem HasSubgaussianPsi2.mgf_sq_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ}
    (hX : HasSubgaussianPsi2 X K μ) {θ : ℝ} (hθ : |θ| ≤ 1 / (2 * K ^ 2)) :
    Integrable (fun ω => Real.exp (θ * (X ω ^ 2 - ∫ y, X y ^ 2 ∂μ))) μ ∧
      mgf (fun ω => X ω ^ 2 - ∫ y, X y ^ 2 ∂μ) μ θ ≤ Real.exp (5 * K ^ 4 * θ ^ 2) := by
  let U : Ω → ℝ := fun ω => (X ω / K) ^ 2
  let m : ℝ := ∫ ω, U ω ∂μ
  let s : ℝ := θ * K ^ 2
  have hK2pos : 0 < K ^ 2 := sq_pos_of_pos hX.pos
  have hs_abs : |s| ≤ 1 / 2 := by
    rw [show |s| = |θ| * K ^ 2 by simp only [s, abs_mul, abs_of_pos hK2pos]]
    have hle := (le_div_iff₀ (mul_pos two_pos hK2pos)).mp hθ
    nlinarith
  have hm_nn : 0 ≤ m := integral_nonneg fun ω => sq_nonneg _
  have hm_eq : ∫ y, X y ^ 2 ∂μ = K ^ 2 * m := by
    have hsq_eq : (fun y => X y ^ 2) = fun y => K ^ 2 * U y := funext fun y => by
      simp only [U]
      field_simp [hX.pos.ne']
    rw [hsq_eq, integral_const_mul]
  have hdiff_eq : ∀ ω, θ * (X ω ^ 2 - ∫ y, X y ^ 2 ∂μ) = s * (U ω - m) := fun ω => by
    rw [hm_eq]
    simp only [U, s]
    field_simp [hX.pos.ne']
  obtain ⟨hU_exp_int, h_int_u, hm_le⟩ := mgf_sq_sub_integral_aux hX hθ
  dsimp only [U, m, s] at h_int_u hm_le
  have hint_diff : Integrable (fun ω => Real.exp (θ * (X ω ^ 2 - ∫ y, X y ^ 2 ∂μ))) μ := by
    simp_rw [hdiff_eq]
    refine (hU_exp_int.const_mul (Real.exp (-s * m))).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [U, s]
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  refine ⟨hint_diff, ?_⟩
  have hneg_sm : -s * m ≤ 1 := by
    have : -s * m ≤ (1 / 2) * (Real.exp 1 - 1) := by
      nlinarith [(abs_le.mp hs_abs).1, hm_nn, hm_le]
    linarith [Real.exp_one_lt_d9]
  have hprod : Real.exp (-s * m) * (Real.exp 1 - 1 - m) ≤ 5 := by
    have hexp : Real.exp (-s * m) ≤ Real.exp 1 := Real.exp_le_exp.mpr hneg_sm
    have hdiff_nn : 0 ≤ Real.exp 1 - 1 - m := by linarith
    calc Real.exp (-s * m) * (Real.exp 1 - 1 - m)
        ≤ Real.exp 1 * (Real.exp 1 - 1) := by nlinarith [Real.exp_pos (-s * m)]
      _ ≤ 5 := by nlinarith [Real.exp_one_lt_d9]
  have hlin : Real.exp (-s * m) * (1 + s * m) ≤ 1 := by
    have h1 := Real.add_one_le_exp (s * m)
    have : Real.exp (-s * m) * Real.exp (s * m) = 1 := by
      rw [← Real.exp_add, show -s * m + s * m = 0 by ring, Real.exp_zero]
    nlinarith [Real.exp_pos (-s * m)]
  calc mgf (fun ω => X ω ^ 2 - ∫ y, X y ^ 2 ∂μ) μ θ
      = ∫ ω, Real.exp (s * (U ω - m)) ∂μ := by simp only [mgf, hdiff_eq]
    _ = Real.exp (-s * m) * ∫ ω, Real.exp (s * U ω) ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [show s * (U ω - m) = -s * m + s * U ω by ring, Real.exp_add]
    _ ≤ Real.exp (-s * m) * (1 + s * m + s ^ 2 * (Real.exp 1 - 1 - m)) :=
        mul_le_mul_of_nonneg_left h_int_u (Real.exp_pos _).le
    _ = Real.exp (-s * m) * (1 + s * m) + s ^ 2 * (Real.exp (-s * m) * (Real.exp 1 - 1 - m)) := by
        ring
    _ ≤ 1 + s ^ 2 * 5 := by nlinarith [sq_nonneg s]
    _ ≤ Real.exp (5 * s ^ 2) := by linarith [Real.add_one_le_exp (5 * s ^ 2)]
    _ = Real.exp (5 * K ^ 4 * θ ^ 2) := congrArg Real.exp (by dsimp only [s]; ring)

private lemma integrable_exp_mul_sum_of_aemeasurable {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : ι → Ω → ℝ} (hindep : iIndepFun Y μ)
    (hmeas : ∀ i, AEMeasurable (Y i) μ) {u : Finset ι} {t : ℝ}
    (hint : ∀ i ∈ u, Integrable (fun ω => Real.exp (t * Y i ω)) μ) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ u, Y i) ω)) μ := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Pi.zero_apply, mul_zero, Real.exp_zero]
    exact integrable_const _
  | @insert i s hi hrec =>
    have hrec' := hrec fun j hj => hint j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    exact ((hindep.indepFun_finsetSum_of_notMem₀ hmeas hi).symm.integrable_exp_mul_add
      (hint i (Finset.mem_insert_self i s)) hrec')

private lemma measureReal_signed_sum_sq_ge_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {K η θ : ℝ}
    (hθ_nn : 0 ≤ θ) (hindepY : iIndepFun Y μ)
    (hmeasY : ∀ i, AEMeasurable (Y i) μ)
    (hint : ∀ i : ι, Integrable (fun ω => Real.exp (θ * Y i ω)) μ)
    (hmgf : ∀ i : ι, mgf (Y i) μ θ ≤ Real.exp (5 * K ^ 4 * θ ^ 2))
    (hquad : min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2)) ≤ θ * η - 5 * K ^ 4 * θ ^ 2) :
    μ.real {ω | η * Fintype.card ι ≤ (∑ i : ι, Y i) ω} ≤
      Real.exp (-(Fintype.card ι : ℝ) * min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2))) := by
  have hintS := integrable_exp_mul_sum_of_aemeasurable hindepY hmeasY (u := Finset.univ)
    (t := θ) fun i _ => hint i
  have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (η * Fintype.card ι) hθ_nn hintS
  have hmgfS : mgf (∑ i : ι, Y i) μ θ ≤ Real.exp ((Fintype.card ι : ℝ) * (5 * K ^ 4 * θ ^ 2)) := by
    rw [hindepY.mgf_sum₀ hmeasY Finset.univ]
    calc ∏ i ∈ (Finset.univ : Finset ι), mgf (Y i) μ θ
        ≤ ∏ _i ∈ (Finset.univ : Finset ι), Real.exp (5 * K ^ 4 * θ ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i _ => hmgf i
      _ = Real.exp ((Fintype.card ι : ℝ) * (5 * K ^ 4 * θ ^ 2)) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul]
  calc μ.real {ω | η * Fintype.card ι ≤ (∑ i : ι, Y i) ω}
      ≤ Real.exp (-θ * (η * Fintype.card ι)) * mgf (∑ i : ι, Y i) μ θ := hch
    _ ≤ Real.exp (-θ * (η * Fintype.card ι)) *
        Real.exp ((Fintype.card ι : ℝ) * (5 * K ^ 4 * θ ^ 2)) :=
        mul_le_mul_of_nonneg_left hmgfS (Real.exp_pos _).le
    _ = Real.exp (-(Fintype.card ι : ℝ) * (θ * η - 5 * K ^ 4 * θ ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(Fintype.card ι : ℝ) * min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2))) :=
        Real.exp_le_exp.mpr (by nlinarith)

/-- Bernstein-type concentration inequality for centered sums of squares of independent $\psi_2$
sub-Gaussian random variables ([Vershynin2012], Corollary 5.17). -/
theorem measureReal_abs_sum_sq_sub_integral_ge_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {K : ℝ}
    (hindep : iIndepFun X μ) (hsub : ∀ i, HasSubgaussianPsi2 (X i) K μ)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | η * Fintype.card ι ≤ |∑ i : ι, (X i ω ^ 2 - ∫ y, X i y ^ 2 ∂μ)|} ≤
      2 * Real.exp (-(Fintype.card ι : ℝ) * min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2))) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hN0 | hNpos
  · simp only [hN0, Nat.cast_zero]
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact le_trans measureReal_le_one (by norm_num)
  have hKpos : 0 < K := (hsub (Fintype.equivFin ι |>.symm ⟨0, hNpos⟩)).pos
  let Y : ι → Ω → ℝ := fun i ω => X i ω ^ 2 - ∫ y, X i y ^ 2 ∂μ
  let Y' : ι → Ω → ℝ := fun i ω => -Y i ω
  let θ := min (η / (10 * K ^ 4)) (1 / (2 * K ^ 2))
  have hθ_nn : 0 ≤ θ := le_min (div_nonneg hη (by positivity)) (by positivity)
  have hθ_abs : |θ| ≤ 1 / (2 * K ^ 2) := abs_le.mpr ⟨by
    have h0 : 0 ≤ θ := hθ_nn
    linarith [min_le_right (η / (10 * K ^ 4)) (1 / (2 * K ^ 2))], min_le_right _ _⟩
  have hnegθ_abs : |-θ| ≤ 1 / (2 * K ^ 2) := by simpa only [abs_neg] using hθ_abs
  have hquad : min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2)) ≤ θ * η - 5 * K ^ 4 * θ ^ 2 := by
    by_cases hcase : η / (10 * K ^ 4) ≤ 1 / (2 * K ^ 2)
    · dsimp only [θ]; rw [min_eq_left hcase]; refine (min_le_left _ _).trans_eq ?_
      field_simp [hKpos.ne']; ring
    · have hgt : 1 / (2 * K ^ 2) < η / (10 * K ^ 4) := lt_of_not_ge hcase
      dsimp only [θ]; rw [min_eq_right hgt.le]; refine (min_le_right _ _).trans ?_
      have hη_gt : 5 * K ^ 2 < η := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hgt
        nlinarith [sq_pos_of_pos hKpos]
      rw [show (1 / (2 * K ^ 2)) * η - 5 * K ^ 4 * (1 / (2 * K ^ 2)) ^ 2 =
          (2 * η - 5 * K ^ 2) / (4 * K ^ 2) by field_simp [hKpos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hindepY : iIndepFun Y μ :=
    hindep.comp (fun i x => x ^ 2 - ∫ y, X i y ^ 2 ∂μ) (fun _ => by fun_prop)
  have hmeasY : ∀ i, AEMeasurable (Y i) μ := fun i =>
    ((hsub i).aemeasurable.pow_const 2).sub_const _
  have hupper := measureReal_signed_sum_sq_ge_le hθ_nn hindepY hmeasY
    (fun i => ((hsub i).mgf_sq_sub_integral_le hθ_abs).1)
    (fun i => ((hsub i).mgf_sq_sub_integral_le hθ_abs).2) hquad
  have hlower := measureReal_signed_sum_sq_ge_le hθ_nn
    (show iIndepFun Y' μ from hindepY.comp (fun _ x => -x) (fun _ => by fun_prop))
    (fun i => (hmeasY i).neg)
    (fun i => (((hsub i).mgf_sq_sub_integral_le hnegθ_abs).1).congr
      (Filter.Eventually.of_forall fun ω => by simp only [Y', Y, mul_neg, neg_mul]))
    (fun i => by
      change mgf (-Y i) μ θ ≤ _
      rw [ProbabilityTheory.mgf_neg]
      have h0 := ((hsub i).mgf_sq_sub_integral_le hnegθ_abs).2
      simpa only [neg_sq] using h0) hquad
  have hsub_union : {ω | η * Fintype.card ι ≤ |∑ i : ι, (X i ω ^ 2 - ∫ y, X i y ^ 2 ∂μ)|} ⊆
      {ω | η * Fintype.card ι ≤ (∑ i : ι, Y i) ω} ∪
        {ω | η * Fintype.card ι ≤ (∑ i : ι, Y' i) ω} := by
    intro ω hω
    change η * Fintype.card ι ≤ |∑ i : ι, Y i ω| at hω
    simpa only [Set.mem_union, Set.mem_ofPred_eq, Y', Finset.sum_apply,
      Finset.sum_neg_distrib] using le_abs.mp hω
  exact (measureReal_mono hsub_union (measure_lt_top _ _).ne).trans
    ((measureReal_union_le _ _).trans (by linarith))

end SubgaussianPsi2

/-! ### Random vectors, second-moment matrices, and independent coordinates -/

section SubgaussianVec

/-- Predicate asserting that `X : Ω → n → ℝ` has symmetric second-moment matrix `cov`, i.e.,
`covᵀ = cov` and `𝔼[(u ⬝ᵥ X)^2] = u ⬝ᵥ (cov *ᵥ u)` for every `u : n → ℝ`. -/
structure HasSecondMomentMatrix {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    (X : Ω → n → ℝ) (μ : Measure Ω) (cov : Matrix n n ℝ) : Prop where
  aemeasurable : ∀ i : n, AEMeasurable (fun ω => X ω i) μ
  integrable_sq : ∀ i : n, Integrable (fun ω => X ω i ^ 2) μ
  symm : covᵀ = cov
  quad_eq : ∀ u : n → ℝ, ∫ ω, (u ⬝ᵥ X ω) ^ 2 ∂μ = u ⬝ᵥ (cov *ᵥ u)

lemma HasSecondMomentMatrix.posSemidef {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {X : Ω → n → ℝ} {μ : Measure Ω} {cov : Matrix n n ℝ}
    (hX : HasSecondMomentMatrix X μ cov) : cov.PosSemidef := by
  refine Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX.symm
  · simpa only [RCLike.re_to_real, star_trivial, ← hX.quad_eq u] using
      integral_nonneg fun ω => sq_nonneg (u ⬝ᵥ X ω)

/-- Isotropic random vector ([Vershynin2012], Definition 5.19): `cov = 1`. -/
abbrev IsIsotropicVec {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (X : Ω → n → ℝ) (μ : Measure Ω) : Prop :=
  HasSecondMomentMatrix X μ 1

/-- Sub-Gaussian random vector at scale `K > 0` ([Vershynin2012], Definition 5.22):
every unit direction `u ⬝ᵥ u = 1` gives `HasSubgaussianPsi2 (fun ω => u ⬝ᵥ X ω) K μ`. -/
def HasSubgaussianVecPsi2 {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    (X : Ω → n → ℝ) (K : ℝ) (μ : Measure Ω) : Prop :=
  0 < K ∧ ∀ u : n → ℝ, u ⬝ᵥ u = 1 → HasSubgaussianPsi2 (fun ω => u ⬝ᵥ X ω) K μ

lemma HasSubgaussianVecPsi2.mono {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {X : Ω → n → ℝ} {K K' : ℝ} {μ : Measure Ω}
    (hX : HasSubgaussianVecPsi2 X K μ) (hK : K ≤ K') :
    HasSubgaussianVecPsi2 X K' μ :=
  ⟨lt_of_lt_of_le hX.1 hK, fun u hu => (hX.2 u hu).mono hK⟩

lemma HasSubgaussianVecPsi2.dotProduct_of_norm_eq {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {X : Ω → n → ℝ} {K : ℝ} {μ : Measure Ω} (hX : HasSubgaussianVecPsi2 X K μ)
    {u : EuclideanSpace ℝ n} (hu : ‖u‖ = 1) :
    HasSubgaussianPsi2 (fun ω => u.ofLp ⬝ᵥ X ω) K μ := by
  refine hX.2 u.ofLp ?_
  have h1 : ‖u‖ ^ 2 = 1 := by simp only [hu, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at h1
  simpa only [dotProduct, sq] using h1

lemma IsIsotropicVec.one_le_two_mul_sq {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] [Nonempty n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → n → ℝ} {K : ℝ} (hiso : IsIsotropicVec X μ) (hsub : HasSubgaussianVecPsi2 X K μ) :
    1 ≤ 2 * K ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e : n → ℝ := Pi.single i₀ 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hpsi := hsub.2 e he
  have hint_sq : ∫ ω, ((e ⬝ᵥ X ω) / K) ^ 2 ∂μ = 1 / K ^ 2 := by
    have hq := hiso.quad_eq e
    simp only [Matrix.one_mulVec, he] at hq
    rw [show (fun ω => ((e ⬝ᵥ X ω) / K) ^ 2) = fun ω => (1 / K ^ 2) * (e ⬝ᵥ X ω) ^ 2 by
      ext ω; ring, integral_const_mul, hq, mul_one]
  have h1 : 1 + 1 / K ^ 2 ≤ Real.exp 1 := by
    have hint_u : Integrable (fun ω => ((e ⬝ᵥ X ω) / K) ^ 2) μ := by
      rw [show (fun ω => ((e ⬝ᵥ X ω) / K) ^ 2) = fun ω => (1 / K ^ 2) * (e ⬝ᵥ X ω) ^ 2 by
        ext ω; ring]
      exact hpsi.integrable_sq.const_mul _
    have hint1 : Integrable (fun ω => 1 + ((e ⬝ᵥ X ω) / K) ^ 2) μ :=
      (integrable_const (1 : ℝ)).add hint_u
    have hmono := integral_mono hint1 hpsi.integrable_exp_sq fun ω => by
      linarith [Real.add_one_le_exp (((e ⬝ᵥ X ω) / K) ^ 2)]
    rw [integral_add (integrable_const 1) hint_u, hint_sq] at hmono
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hmono
    exact hmono.trans hpsi.integral_exp_sq_le
  have hle2 : 1 / K ^ 2 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  exact (div_le_iff₀ (sq_pos_of_pos hsub.1)).mp (by linarith)

/-- Independent centered unit-variance coordinates form an isotropic random vector
([Vershynin2012], Lemma 5.24, isotropy part). -/
theorem isIsotropicVec_of_iIndepFun_coords {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] {μ : Measure Ω} {X : Ω → n → ℝ}
    (hindep : iIndepFun (fun i ω => X ω i) μ)
    (hmeas : ∀ i : n, AEMeasurable (fun ω => X ω i) μ)
    (hint1 : ∀ i : n, Integrable (fun ω => X ω i) μ)
    (hint2 : ∀ i : n, Integrable (fun ω => X ω i ^ 2) μ)
    (hmean : ∀ i : n, ∫ ω, X ω i ∂μ = 0)
    (hvar : ∀ i : n, ∫ ω, X ω i ^ 2 ∂μ = 1) :
    IsIsotropicVec X μ := by
  refine ⟨hmeas, hint2, Matrix.transpose_one, fun u => ?_⟩
  simp only [Matrix.one_mulVec, dotProduct]
  have hint_prod : ∀ i j : n, Integrable (fun ω => X ω i * X ω j) μ := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simpa only [sq] using hint2 i
    · exact ((hindep.indepFun hij).integrable_mul (hint1 i) (hint1 j))
  have hexp : (fun ω => (∑ i : n, u i * X ω i) ^ 2) =
      fun ω => ∑ i : n, ∑ j : n, (u i * u j) * (X ω i * X ω j) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hint_prod i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint_prod i j).const_mul _]
  have hsingle : ∀ j : n, ∫ ω, (u i * u j) * (X ω i * X ω j) ∂μ =
      if i = j then u i * u i else 0 := by
    intro j
    rw [integral_const_mul]
    rcases eq_or_ne i j with rfl | hij
    · simp only [ite_true]
      simp_rw [← sq]
      rw [hvar i, mul_one]
    · rw [ite_eq_right_iff.mpr fun h => (hij h).elim]
      change (u i * u j) * ∫ ω, ((fun ω => X ω i) * (fun ω => X ω j)) ω ∂μ = 0
      rw [(hindep.indepFun hij).integral_mul_eq_mul_integral
        (hint1 i).aestronglyMeasurable (hint1 j).aestronglyMeasurable,
        hmean i, hmean j, mul_zero, mul_zero]
  simp_rw [hsingle, Finset.sum_ite_eq]
  rw [ite_eq_left_iff.mpr fun h => (h (Finset.mem_univ i)).elim]

/-- A random vector with independent centered $\psi_2$ sub-Gaussian coordinates at scale `K` is
a $\psi_2$ sub-Gaussian random vector at scale `10 * K` ([Vershynin2012], Lemma 5.24). -/
theorem hasSubgaussianVecPsi2_of_iIndepFun_coords {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → n → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hindep : iIndepFun (fun i ω => X ω i) μ)
    (hsub : ∀ i : n, HasSubgaussianPsi2 (fun ω => X ω i) K μ)
    (hmean : ∀ i : n, ∫ ω, X ω i ∂μ = 0) :
    HasSubgaussianVecPsi2 X (10 * K) μ := by
  refine ⟨mul_pos (by norm_num) hK, fun u hu => ?_⟩
  let c₀ : ℝ≥0 := Real.toNNReal (12 * K ^ 2)
  let c : n → ℝ≥0 := fun i => Real.toNNReal (u i ^ 2) * c₀
  have h12 : (c₀ : ℝ) = 12 * K ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hcoord : ∀ i : n, HasSubgaussianMGF (fun ω => u i * X ω i) (c i) μ := fun i => by
    have h := ((hsub i).hasSubgaussianMGF_of_integral_eq_zero (hmean i)).const_mul (u i)
    convert h using 2
    apply NNReal.eq
    change (c i : ℝ) = u i ^ 2 * (c₀ : ℝ)
    simp only [c, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
  have hindep_u : iIndepFun (fun i ω => u i * X ω i) μ :=
    hindep.comp (fun i x => u i * x) (fun _ => by fun_prop)
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hindep_u
    (s := Finset.univ) fun i _ => hcoord i
  have hcsum : ((∑ i ∈ (Finset.univ : Finset n), c i : ℝ≥0) : ℝ) = 12 * K ^ 2 := by
    have hudot : ∑ i : n, u i ^ 2 = 1 := by simpa only [dotProduct, sq] using hu
    calc ((∑ i ∈ (Finset.univ : Finset n), c i : ℝ≥0) : ℝ)
        = ∑ i : n, u i ^ 2 * (12 * K ^ 2) := by
          simp only [c, NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), h12]
      _ = (∑ i : n, u i ^ 2) * (12 * K ^ 2) := (Finset.sum_mul _ _ _).symm
      _ = 12 * K ^ 2 := by rw [hudot, one_mul]
  have hK10 : 0 < 10 * K := mul_pos (by norm_num) hK
  have hKc : 8 * ((∑ i ∈ (Finset.univ : Finset n), c i : ℝ≥0) : ℝ) ≤ (10 * K) ^ 2 := by
    rw [hcsum]; nlinarith [sq_nonneg K]
  simpa only [dotProduct] using hasSubgaussianPsi2_of_hasSubgaussianMGF hsum hK10 hKc

end SubgaussianVec

/-! ### Non-asymptotic sub-Gaussian random matrix bounds -/

section SubgaussianMatrices

private lemma exp_bound_nine_pow (n : ℕ) : (9 : ℝ) ^ n ≤ Real.exp ((45 / 16 : ℝ) * n) := by
  have h9 : (9 : ℝ) ≤ Real.exp (45 / 16 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 45 / 16) 5
    have hnorm : (9 : ℝ) ≤ ∑ i ∈ Finset.range 5, (45 / 16 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnorm.trans hsum
  calc (9 : ℝ) ^ n ≤ (Real.exp (45 / 16 : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num) h9 n
    _ = Real.exp ((45 / 16 : ℝ) * n) := by rw [← Real.exp_natCast_mul]; congr 1; ring

private lemma prob_compl_lower_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : Ω → Prop) {r : ℝ} (hr : μ.real {ω | ¬ P ω} ≤ r) :
    1 - r ≤ μ.real {ω | P ω} := by
  have huniv : (Set.univ : Set Ω) ⊆ {ω | P ω} ∪ {ω | ¬ P ω} := fun ω _ => em (P ω)
  have h1 : (1 : ℝ) ≤ μ.real {ω | P ω} + μ.real {ω | ¬ P ω} := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real ({ω | P ω} ∪ {ω | ¬ P ω}) := measureReal_mono huniv
      _ ≤ μ.real {ω | P ω} + μ.real {ω | ¬ P ω} := measureReal_union_le _ _
  linarith

private lemma dotProduct_sampleCov_sub_eq {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] (A : Matrix m n ℝ) (cov : Matrix n n ℝ) (y : n → ℝ) :
    y ⬝ᵥ (((Fintype.card m : ℝ)⁻¹ • (Aᵀ * A) - cov) *ᵥ y) =
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m, ((y ⬝ᵥ A i) ^ 2 - y ⬝ᵥ (cov *ᵥ y)) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hsum : (A *ᵥ y) ⬝ᵥ (A *ᵥ y) = ∑ i : m, (y ⬝ᵥ A i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomm : ∑ j : n, A i j * y j = ∑ j : n, y j * A i j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
  have hN : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp [hN]

private lemma cov_tail_exponent_bound {N d K t : ℝ} (hNpos : 0 < N) (hd : 0 ≤ d)
    (hKpos : 0 < K) (ht : 0 ≤ t) (hK1 : 1 ≤ 2 * K ^ 2) :
    let δ := 15 * K ^ 2 * √(d / N) + t / √N
    let η := max δ (δ ^ 2) / 2
    (45 / 16 : ℝ) * d + t ^ 2 / (80 * K ^ 4) ≤
      N * min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2)) := by
  intro δ η
  have hδ : 0 ≤ δ := by positivity
  have hmin_ge : δ ^ 2 / (80 * K ^ 4) ≤ min (η ^ 2 / (20 * K ^ 4)) (η / (4 * K ^ 2)) := by
    have hδ_le_max : δ ≤ max δ (δ ^ 2) := le_max_left _ _
    have hsq_le_max : δ ^ 2 ≤ max δ (δ ^ 2) := le_max_right _ _
    refine le_min ?_ ?_
    · have h2 : δ ^ 2 ≤ (2 * η) ^ 2 := by
        refine (sq_le_sq₀ hδ (by positivity)).mpr ?_
        dsimp only [η]
        linarith
      have h4 : δ ^ 2 ≤ 4 * η ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc δ ^ 2 * (20 * K ^ 4) ≤ (4 * η ^ 2) * (20 * K ^ 4) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = η ^ 2 * (80 * K ^ 4) := by ring
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq2 : δ ^ 2 ≤ 2 * η := by dsimp only [η]; linarith
      have hK4 : 8 * K ^ 2 ≤ 80 * K ^ 4 := by nlinarith [sq_pos_of_pos hKpos, hK1]
      nlinarith [sq_pos_of_pos hKpos]
  have hNδ : (45 / 16 : ℝ) * d + t ^ 2 / (80 * K ^ 4) ≤ N * (δ ^ 2 / (80 * K ^ 4)) := by
    have hsq : (15 * K ^ 2) ^ 2 * (d / N) + t ^ 2 / N ≤ δ ^ 2 := by
      have h1 : 0 ≤ 15 * K ^ 2 * √(d / N) := by positivity
      have h2 : 0 ≤ t / √N := by positivity
      have hsq1 : (√(d / N)) ^ 2 = d / N := Real.sq_sqrt (by positivity)
      have hsq2 : (√N) ^ 2 = N := Real.sq_sqrt hNpos.le
      have hexp : δ ^ 2 = (15 * K ^ 2) ^ 2 * (√(d / N)) ^ 2 +
          2 * (15 * K ^ 2 * √(d / N)) * (t / √N) + t ^ 2 / (√N) ^ 2 := by
        simp only [δ]; ring
      rw [hexp, hsq1, hsq2]
      nlinarith [mul_nonneg h1 h2]
    have hmul : 225 * K ^ 4 * d + t ^ 2 ≤ N * δ ^ 2 := by
      calc 225 * K ^ 4 * d + t ^ 2
          = N * ((15 * K ^ 2) ^ 2 * (d / N) + t ^ 2 / N) := by field_simp [hNpos.ne']; ring
        _ ≤ N * δ ^ 2 := mul_le_mul_of_nonneg_left hsq hNpos.le
    rw [show (45 / 16 : ℝ) * d + t ^ 2 / (80 * K ^ 4) =
        (225 * K ^ 4 * d + t ^ 2) / (80 * K ^ 4) by field_simp [hKpos.ne']; ring,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul (by positivity)
  exact hNδ.trans (mul_le_mul_of_nonneg_left hmin_ge hNpos.le)

private theorem subgaussianMatrix_covariance_tail_core {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty m] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Ω → Matrix m n ℝ) (cov : Matrix n n ℝ) {K t : ℝ}
    (ht : 0 ≤ t) (hK1 : 1 ≤ 2 * K ^ 2)
    (hindep : iIndepFun (fun i ω => A ω i) μ)
    (hmom : ∀ i : m, HasSecondMomentMatrix (fun ω => A ω i) μ cov)
    (hsub : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => A ω i) K μ) :
    let N : ℝ := Fintype.card m
    let d : ℝ := Fintype.card n
    let δ : ℝ := 15 * K ^ 2 * √(d / N) + t / √N
    μ.real {ω | max δ (δ ^ 2) < ‖N⁻¹ • ((A ω)ᵀ * A ω) - cov‖} ≤
      2 * Real.exp (-t ^ 2 / (80 * K ^ 4)) := by
  have hKpos : 0 < K := (hsub (Classical.arbitrary m)).1
  have hNpos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  set N : ℝ := (Fintype.card m : ℝ)
  set d : ℝ := (Fintype.card n : ℝ)
  set δ : ℝ := 15 * K ^ 2 * √(d / N) + t / √N
  have hδ : 0 ≤ δ := by positivity
  set η : ℝ := max δ (δ ^ 2) / 2
  have hη : 0 ≤ η := by positivity
  obtain ⟨s, hscard, hsunit, hsnet⟩ := exists_euclideanSphereNet n (ε := 1 / 4) (by norm_num)
  have hcov_sym : covᵀ = cov := (hmom (Classical.arbitrary m)).symm
  have hcov_subset : {ω | max δ (δ ^ 2) < ‖N⁻¹ • ((A ω)ᵀ * A ω) - cov‖} ⊆
      ⋃ y ∈ s, {ω | η * N ≤ |∑ i : m, ((y.ofLp ⬝ᵥ A ω i) ^ 2 -
        ∫ x, (y.ofLp ⬝ᵥ A x i) ^ 2 ∂μ)|} := by
    intro ω hω
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnone
    have hM_sym : (N⁻¹ • ((A ω)ᵀ * A ω) - cov).IsHermitian := by
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hcov_sym]
    have hM_norm : ‖N⁻¹ • ((A ω)ᵀ * A ω) - cov‖ ≤ max δ (δ ^ 2) := by
      have hnet_le := l2_opNorm_le_of_quadratic_sphere_net hM_sym s (ε := 1 / 4) (C := η)
        (by norm_num) hη (fun y hy => (hsunit y hy).le) hsnet fun y hy => ?_
      · rwa [show η / (1 - 2 * (1 / 4 : ℝ)) = max δ (δ ^ 2) by dsimp only [η]; ring] at hnet_le
      · have hy_sum := hnone y hy
        rw [dotProduct_sampleCov_sub_eq]
        simp_rw [fun i => (hmom i).quad_eq y.ofLp] at hy_sum
        rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
        exact (inv_mul_le_iff₀ hNpos).mpr (by simpa only [mul_comm N η] using hy_sum.le)
    exact not_lt_of_ge hM_norm hω
  have hexp_le := cov_tail_exponent_bound hNpos (Nat.cast_nonneg (Fintype.card n)) hKpos ht hK1
  have hterm : ∀ y ∈ s, μ.real {ω | η * N ≤ |∑ i : m, ((y.ofLp ⬝ᵥ A ω i) ^ 2 -
        ∫ x, (y.ofLp ⬝ᵥ A x i) ^ 2 ∂μ)|} ≤
      2 * Real.exp (-((45 / 16 : ℝ) * Fintype.card n + t ^ 2 / (80 * K ^ 4))) := fun y hy => by
    have hbern := measureReal_abs_sum_sq_sub_integral_ge_le
      (hindep.comp (fun _ v => y.ofLp ⬝ᵥ v) (fun _ => by fun_prop))
      (fun i => (hsub i).dotProduct_of_norm_eq (hsunit y hy)) hη
    refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    linarith [hexp_le]
  calc μ.real {ω | max δ (δ ^ 2) < ‖N⁻¹ • ((A ω)ᵀ * A ω) - cov‖}
      ≤ μ.real (⋃ y ∈ s, {ω | η * N ≤ |∑ i : m, ((y.ofLp ⬝ᵥ A ω i) ^ 2 -
          ∫ x, (y.ofLp ⬝ᵥ A x i) ^ 2 ∂μ)|}) :=
        measureReal_mono hcov_subset (measure_lt_top _ _).ne
    _ ≤ ∑ y ∈ s, μ.real {ω | η * N ≤ |∑ i : m, ((y.ofLp ⬝ᵥ A ω i) ^ 2 -
          ∫ x, (y.ofLp ⬝ᵥ A x i) ^ 2 ∂μ)|} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ s, (2 * Real.exp (-((45 / 16 : ℝ) * Fintype.card n + t ^ 2 / (80 * K ^ 4)))) :=
        Finset.sum_le_sum hterm
    _ = (s.card : ℝ) *
          (2 * Real.exp (-((45 / 16 : ℝ) * Fintype.card n + t ^ 2 / (80 * K ^ 4)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp ((45 / 16 : ℝ) * Fintype.card n) *
          (2 * Real.exp (-((45 / 16 : ℝ) * Fintype.card n + t ^ 2 / (80 * K ^ 4)))) := by
        refine mul_le_mul_of_nonneg_right (hscard.trans ?_) (by positivity)
        simpa only [show (1 + 2 / (1 / 4 : ℝ)) = 9 by norm_num] using
          exp_bound_nine_pow (Fintype.card n)
    _ = 2 * Real.exp (-t ^ 2 / (80 * K ^ 4)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Non-asymptotic sample-covariance concentration for a random matrix with independent isotropic
`ψ₂` sub-Gaussian rows ([Vershynin2012], Theorem 5.39, eq. `(5.23)`). -/
theorem subgaussianMatrix_covariance_tail {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty m] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Ω → Matrix m n ℝ) {K t : ℝ} (ht : 0 ≤ t)
    (hindep : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i : m, IsIsotropicVec (fun ω => A ω i) μ)
    (hsub : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => A ω i) K μ) :
    let N : ℝ := Fintype.card m
    let d : ℝ := Fintype.card n
    let δ : ℝ := 15 * K ^ 2 * √(d / N) + t / √N
    1 - 2 * Real.exp (-t ^ 2 / (80 * K ^ 4)) ≤
      μ.real {ω | ‖N⁻¹ • ((A ω)ᵀ * A ω) - 1‖ ≤ max δ (δ ^ 2)} := by
  dsimp only
  refine prob_compl_lower_bound μ _ ?_
  simp only [not_le]
  rcases isEmpty_or_nonempty n with hEmpty | hNe
  · have hsub_empty : {ω | max (15 * K ^ 2 * √((Fintype.card n : ℝ) / Fintype.card m) +
        t / √(Fintype.card m))
        ((15 * K ^ 2 * √((Fintype.card n : ℝ) / Fintype.card m) + t / √(Fintype.card m)) ^ 2) <
        ‖(Fintype.card m : ℝ)⁻¹ • ((A ω)ᵀ * A ω) - 1‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hzero : (Fintype.card m : ℝ)⁻¹ • ((A ω)ᵀ * A ω) - (1 : Matrix n n ℝ) = 0 := by
        ext i; exact isEmptyElim i
      rw [hzero, norm_zero]
      have hKpos : 0 < K := (hsub (Classical.arbitrary m)).1
      exact le_max_of_le_left (by positivity)
    rw [hsub_empty, measureReal_empty]
    positivity
  · have hK1 := (hiso (Classical.arbitrary m)).one_le_two_mul_sq (hsub (Classical.arbitrary m))
    exact subgaussianMatrix_covariance_tail_core A 1 ht hK1 hindep hiso hsub

private lemma sampleCov_eigenvalues_bounds {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty m] (A : Matrix m n ℝ) {M : ℝ}
    (hcov : ‖(Fintype.card m : ℝ)⁻¹ • (Aᵀ * A) - 1‖ ≤ M) (k : Fin (Fintype.card n)) :
    (Fintype.card m : ℝ) * (1 - M) ≤ Cslib.ForMathlib.Matrix.singularValues A k ^ 2 ∧
      Cslib.ForMathlib.Matrix.singularValues A k ^ 2 ≤ (Fintype.card m : ℝ) * (1 + M) := by
  set N : ℝ := (Fintype.card m : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set H := Aᴴ * A
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hH_sym : Hᵀ = H := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  have hquad : ∀ v : n → ℝ,
      N * (1 - M) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) ∧ v ⬝ᵥ (H *ᵥ v) ≤ N * (1 + M) * (v ⬝ᵥ v) := by
    intro v
    have hq := (Matrix.abs_quad_le_opNorm_mul_dotProduct (N⁻¹ • (Aᵀ * A) - 1) v).trans
      (mul_le_mul_of_nonneg_right (by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hcov)
        (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)))
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Matrix.one_mulVec] at hq
    obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hq
    have hHT : Aᵀ * A = H := by simp only [H, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hHT] at h1 h2
    have hm1 := mul_le_mul_of_nonneg_left h1 hNpos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hNpos.le
    have hNinv : N * (N⁻¹ * (v ⬝ᵥ (H *ᵥ v))) = v ⬝ᵥ (H *ᵥ v) := by
      rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
    rw [mul_sub, hNinv] at hm1 hm2
    exact ⟨by nlinarith, by nlinarith⟩
  have hlo_mat : (N * (1 - M)) • (1 : Matrix n n ℝ) ≤ H := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hH_sym]
    · simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, dotProduct_sub,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec]
      linarith [(hquad v).1]
  have hhi_mat : H ≤ (N * (1 + M)) • (1 : Matrix n n ℝ) := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hH_sym]
    · simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, dotProduct_sub,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec]
      linarith [(hquad v).2]
  let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) k
  have hs_sq : Cslib.ForMathlib.Matrix.singularValues A k ^ 2 = hH.eigenvalues i₀ := by
    rw [Cslib.ForMathlib.Matrix.singularValues_sq A k]
    dsimp only [Matrix.IsHermitian.eigenvalues]
    simp only [H, i₀, Equiv.symm_apply_apply]
  rw [hs_sq]
  exact ⟨hH.smul_one_le_iff_le_eigenvalues.mp hlo_mat i₀,
    hH.le_smul_one_iff_eigenvalues_le.mp hhi_mat i₀⟩

private lemma singularValues_mem_Icc_of_sampleCov_sub_one_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty m] (A : Matrix m n ℝ) {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t)
    (hcov : ‖(Fintype.card m : ℝ)⁻¹ • (Aᵀ * A) - 1‖ ≤
      max (15 * K ^ 2 * √((Fintype.card n : ℝ) / Fintype.card m) + t / √(Fintype.card m))
        ((15 * K ^ 2 * √((Fintype.card n : ℝ) / Fintype.card m) + t / √(Fintype.card m)) ^ 2))
    (k : Fin (Fintype.card n)) :
    √(Fintype.card m : ℝ) - 15 * K ^ 2 * √(Fintype.card n : ℝ) - t ≤
      Cslib.ForMathlib.Matrix.singularValues A k ∧
      Cslib.ForMathlib.Matrix.singularValues A k ≤
        √(Fintype.card m : ℝ) + 15 * K ^ 2 * √(Fintype.card n : ℝ) + t := by
  set N : ℝ := (Fintype.card m : ℝ)
  set d : ℝ := (Fintype.card n : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrtN : 0 < √N := Real.sqrt_pos.mpr hNpos
  set δ : ℝ := 15 * K ^ 2 * √(d / N) + t / √N
  have hδ : 0 ≤ δ := by positivity
  obtain ⟨heig_lo, heig_hi⟩ := sampleCov_eigenvalues_bounds A hcov k
  have hmul : √N * δ = 15 * K ^ 2 * √d + t := by
    calc √N * δ = 15 * K ^ 2 * (√N * √(d / N)) + √N * (t / √N) := by simp only [δ]; ring
      _ = 15 * K ^ 2 * √d + t := by
          rw [← Real.sqrt_mul hNpos.le, mul_div_cancel₀ _ hNpos.ne', mul_div_cancel₀ _ hsqrtN.ne']
  have hs_nn : 0 ≤ Cslib.ForMathlib.Matrix.singularValues A k :=
    Cslib.ForMathlib.Matrix.singularValues_nonneg A k
  have hmax : max δ (δ ^ 2) ≤ 2 * δ + δ ^ 2 :=
    max_le (by nlinarith [sq_nonneg δ]) (by nlinarith)
  refine ⟨?_, ?_⟩
  · by_cases hδ1 : 1 ≤ δ
    · have : √N * 1 ≤ √N * δ := mul_le_mul_of_nonneg_left hδ1 hsqrtN.le
      linarith
    · have hlt : δ < 1 := lt_of_not_ge hδ1
      have hmax_eq : max δ (δ ^ 2) = δ := max_eq_left (by nlinarith)
      have hsq :
          (√N - 15 * K ^ 2 * √d - t) ^ 2 ≤ Cslib.ForMathlib.Matrix.singularValues A k ^ 2 := by
        rw [show √N - 15 * K ^ 2 * √d - t = √N * (1 - δ) by linarith, mul_pow,
          Real.sq_sqrt hNpos.le]
        have h1d : (1 - δ) ^ 2 ≤ 1 - max δ (δ ^ 2) := by rw [hmax_eq]; nlinarith [sq_nonneg δ]
        exact (mul_le_mul_of_nonneg_left h1d hNpos.le).trans heig_lo
      exact (sq_le_sq₀ (by
        have : √N * δ ≤ √N * 1 := mul_le_mul_of_nonneg_left hlt.le hsqrtN.le
        linarith) hs_nn).mp hsq
  · have hsq : Cslib.ForMathlib.Matrix.singularValues A k ^ 2 ≤ (√N + 15 * K ^ 2 * √d + t) ^ 2 := by
      rw [show √N + 15 * K ^ 2 * √d + t = √N * (1 + δ) by linarith, mul_pow,
        Real.sq_sqrt hNpos.le]
      have h1d : 1 + max δ (δ ^ 2) ≤ (1 + δ) ^ 2 := by nlinarith
      exact heig_hi.trans (mul_le_mul_of_nonneg_left h1d hNpos.le)
    exact (sq_le_sq₀ hs_nn (by positivity)).mp hsq

/-- Non-asymptotic bilateral extreme singular-value concentration for a random matrix with
independent isotropic `ψ₂` sub-Gaussian rows ([Vershynin2012], Theorem 5.39, eq. `(5.22)`). -/
theorem subgaussianMatrix_singularValues_tail {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype n] [DecidableEq n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Ω → Matrix m n ℝ) {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t)
    (hindep : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i : m, IsIsotropicVec (fun ω => A ω i) μ)
    (hsub : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => A ω i) K μ) :
    let N : ℝ := Fintype.card m
    let d : ℝ := Fintype.card n
    1 - 2 * Real.exp (-t ^ 2 / (80 * K ^ 4)) ≤
      μ.real {ω | ∀ k : Fin (Fintype.card n),
        √N - 15 * K ^ 2 * √d - t ≤ Cslib.ForMathlib.Matrix.singularValues (A ω) k ∧
          Cslib.ForMathlib.Matrix.singularValues (A ω) k ≤ √N + 15 * K ^ 2 * √d + t} := by
  dsimp only
  rcases isEmpty_or_nonempty m with hm0 | hm
  · have hgood : {ω | ∀ k : Fin (Fintype.card n),
        √(Fintype.card m : ℝ) - 15 * K ^ 2 * √(Fintype.card n : ℝ) - t ≤
          Cslib.ForMathlib.Matrix.singularValues (A ω) k ∧
          Cslib.ForMathlib.Matrix.singularValues (A ω) k ≤
            √(Fintype.card m : ℝ) + 15 * K ^ 2 * √(Fintype.card n : ℝ) + t} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro k
      have hA0 : A ω = 0 := by ext i; exact isEmptyElim i
      rw [hA0, Cslib.ForMathlib.Matrix.singularValues_zero]
      have hN0 : (Fintype.card m : ℝ) = 0 := Nat.cast_eq_zero.mpr Fintype.card_eq_zero
      rw [hN0, Real.sqrt_zero]
      constructor <;> nlinarith [Real.sqrt_nonneg (Fintype.card n : ℝ), sq_nonneg K]
    rw [hgood, probReal_univ]
    have hexp : 0 < 2 * Real.exp (-t ^ 2 / (80 * K ^ 4)) := by positivity
    linarith
  · have hcov := subgaussianMatrix_covariance_tail A ht hindep hiso hsub
    refine hcov.trans (measureReal_mono fun ω hω k =>
      singularValues_mem_Icc_of_sampleCov_sub_one_le (A ω) hK ht hω k)

/-- Non-isotropic additive covariance concentration for a random matrix with independent `ψ₂`
sub-Gaussian rows sharing second-moment matrix `cov` ([Vershynin2012], Remark 5.40,
eq. `(5.25)`). -/
theorem subgaussianMatrix_covariance_nonisotropic_tail {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty m] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Ω → Matrix m n ℝ) (cov : Matrix n n ℝ) {K t : ℝ} (ht : 0 ≤ t)
    (hindep : iIndepFun (fun i ω => A ω i) μ)
    (hmom : ∀ i : m, HasSecondMomentMatrix (fun ω => A ω i) μ cov)
    (hsub : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => A ω i) K μ) :
    let K' : ℝ := max K 1
    let N : ℝ := Fintype.card m
    let d : ℝ := Fintype.card n
    let δ : ℝ := 15 * K' ^ 2 * √(d / N) + t / √N
    1 - 2 * Real.exp (-t ^ 2 / (80 * K' ^ 4)) ≤
      μ.real {ω | ‖N⁻¹ • ((A ω)ᵀ * A ω) - cov‖ ≤ max δ (δ ^ 2)} := by
  dsimp only
  refine prob_compl_lower_bound μ _ ?_
  simp only [not_le]
  let K' : ℝ := max K 1
  have hK'1 : 1 ≤ 2 * K' ^ 2 := by nlinarith [le_max_right K 1]
  have hsub' : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => A ω i) K' μ :=
    fun i => (hsub i).mono (le_max_left K 1)
  exact subgaussianMatrix_covariance_tail_core A cov ht hK'1 hindep hmom hsub'

/-- Multiplicative non-isotropic covariance concentration for `A ω = Y ω * CFC.sqrt cov` where
`Y` has independent isotropic `ψ₂` sub-Gaussian rows and `cov.PosSemidef` ([Vershynin2012],
Remark 5.40, eq. `(5.26)`). -/
theorem subgaussianMatrix_covariance_mul_tail {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty m] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Ω → Matrix m n ℝ) (cov : Matrix n n ℝ) (hcov : cov.PosSemidef) {K t : ℝ} (ht : 0 ≤ t)
    (hindep : iIndepFun (fun i ω => Y ω i) μ)
    (hiso : ∀ i : m, IsIsotropicVec (fun ω => Y ω i) μ)
    (hsub : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => Y ω i) K μ) :
    let N : ℝ := Fintype.card m
    let d : ℝ := Fintype.card n
    let δ : ℝ := 15 * K ^ 2 * √(d / N) + t / √N
    let A : Ω → Matrix m n ℝ := fun ω => Y ω * CFC.sqrt cov
    1 - 2 * Real.exp (-t ^ 2 / (80 * K ^ 4)) ≤
      μ.real {ω | ‖N⁻¹ • ((A ω)ᵀ * A ω) - cov‖ ≤ max δ (δ ^ 2) * ‖cov‖} := by
  dsimp only
  have hsqrt_psd : (CFC.sqrt cov).PosSemidef := (CFC.sqrt_nonneg cov).posSemidef
  have hsqrt_sym : (CFC.sqrt cov)ᵀ = CFC.sqrt cov := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hsqrt_psd.isHermitian
  have hsqrt_sq : CFC.sqrt cov * CFC.sqrt cov = cov := by rw [← sq, CFC.sq_sqrt cov]
  have hnorm_sq : ‖CFC.sqrt cov‖ ^ 2 = ‖cov‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt cov),
      Matrix.conjTranspose_eq_transpose_of_trivial, hsqrt_sym, hsqrt_sq]
  refine (subgaussianMatrix_covariance_tail Y ht hindep hiso hsub).trans (measureReal_mono ?_)
  intro ω hω
  change ‖(Fintype.card m : ℝ)⁻¹ • ((Y ω)ᵀ * Y ω) - 1‖ ≤ _ at hω
  change ‖(Fintype.card m : ℝ)⁻¹ • ((Y ω * CFC.sqrt cov)ᵀ * (Y ω * CFC.sqrt cov)) - cov‖ ≤ _
  have hfactor : (Fintype.card m : ℝ)⁻¹ • ((Y ω * CFC.sqrt cov)ᵀ * (Y ω * CFC.sqrt cov)) - cov =
      CFC.sqrt cov * ((Fintype.card m : ℝ)⁻¹ • ((Y ω)ᵀ * Y ω) - 1) * CFC.sqrt cov := by
    rw [Matrix.transpose_mul, hsqrt_sym]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc, hsqrt_sq]
  rw [hfactor]
  calc ‖CFC.sqrt cov * ((Fintype.card m : ℝ)⁻¹ • ((Y ω)ᵀ * Y ω) - 1) * CFC.sqrt cov‖
      ≤ ‖CFC.sqrt cov * ((Fintype.card m : ℝ)⁻¹ • ((Y ω)ᵀ * Y ω) - 1)‖ * ‖CFC.sqrt cov‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖CFC.sqrt cov‖ * ‖(Fintype.card m : ℝ)⁻¹ • ((Y ω)ᵀ * Y ω) - 1‖) * ‖CFC.sqrt cov‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖(Fintype.card m : ℝ)⁻¹ • ((Y ω)ᵀ * Y ω) - 1‖ * ‖CFC.sqrt cov‖ ^ 2 := by ring
    _ = ‖(Fintype.card m : ℝ)⁻¹ • ((Y ω)ᵀ * Y ω) - 1‖ * ‖cov‖ := by rw [hnorm_sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right hω (norm_nonneg _)

private lemma sample_complexity_delta_le_eps {K' t ε d N : ℝ} (hK' : 1 ≤ K') (ht : 1 ≤ t)
    (hε0 : 0 < ε) (hd : 0 ≤ d) (hN : 0 < N) (hcomp : 576 * K' ^ 4 * (t / ε) ^ 2 * d ≤ N) :
    15 * K' ^ 2 * √(d / N) + (√80 * K' ^ 2 * t * √d) / √N ≤ ε := by
  have hsqrt80 : √80 < 9 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsplit : (√80 * K' ^ 2 * t * √d) / √N = √80 * K' ^ 2 * t * √(d / N) := by
    rw [Real.sqrt_div hd]; ring
  have hcoeff : 15 * K' ^ 2 + √80 * K' ^ 2 * t ≤ 24 * K' ^ 2 * t := by
    rw [show 15 * K' ^ 2 + √80 * K' ^ 2 * t = (15 + √80 * t) * K' ^ 2 by ring,
      show 24 * K' ^ 2 * t = (24 * t) * K' ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hle_prod : 15 * K' ^ 2 * √(d / N) + (√80 * K' ^ 2 * t * √d) / √N ≤
      24 * K' ^ 2 * t * √(d / N) := by
    rw [hsplit]
    calc 15 * K' ^ 2 * √(d / N) + √80 * K' ^ 2 * t * √(d / N)
        = (15 * K' ^ 2 + √80 * K' ^ 2 * t) * √(d / N) := by ring
      _ ≤ 24 * K' ^ 2 * t * √(d / N) := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
  refine hle_prod.trans ?_
  have hsq : (24 * K' ^ 2 * t) ^ 2 * (d / N) ≤ ε ^ 2 := by
    have hexp : 576 * K' ^ 4 * t ^ 2 * d ≤ ε ^ 2 * N := by
      calc 576 * K' ^ 4 * t ^ 2 * d
          = 576 * K' ^ 4 * (t / ε) ^ 2 * d * ε ^ 2 := by field_simp [hε0.ne']
        _ ≤ N * ε ^ 2 := mul_le_mul_of_nonneg_right hcomp (sq_nonneg ε)
        _ = ε ^ 2 * N := by ring
    calc (24 * K' ^ 2 * t) ^ 2 * (d / N)
        = (576 * K' ^ 4 * t ^ 2 * d) / N := by ring
      _ ≤ (ε ^ 2 * N) / N := div_le_div_of_nonneg_right hexp hN.le
      _ = ε ^ 2 := mul_div_cancel_right₀ _ hN.ne'
  rw [← Real.sq_sqrt (div_nonneg hd hN.le), ← mul_pow] at hsq
  exact (sq_le_sq₀ (by positivity) hε0.le).mp hsq

private lemma sample_complexity_max_delta_le_eps {K' t ε d N : ℝ} (hK' : 1 ≤ K') (ht : 1 ≤ t)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hd : 0 ≤ d) (hN : 0 < N)
    (hcomp : 576 * K' ^ 4 * (t / ε) ^ 2 * d ≤ N) :
    let δ := 15 * K' ^ 2 * √(d / N) + (√80 * K' ^ 2 * t * √d) / √N
    max δ (δ ^ 2) ≤ ε := by
  intro δ
  have hδ_le : δ ≤ ε := sample_complexity_delta_le_eps hK' ht hε0 hd hN hcomp
  have hδ_nn : 0 ≤ δ := by positivity
  exact max_le hδ_le (by nlinarith)

/-- Sample-complexity bound for sub-Gaussian covariance estimation in the additive form
([Vershynin2012], Corollary 5.50): for `ε ∈ (0, 1)` and `t ≥ 1`, sample size
`N ≥ 576 * (max K 1) ^ 4 * (t / ε) ^ 2 * n` suffices for `‖N⁻¹ • Aᵀ A - cov‖ ≤ ε` with
probability at least `1 - 2 * exp (-t ^ 2 * n)`. -/
theorem subgaussianMatrix_covariance_sample_complexity {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty m] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Ω → Matrix m n ℝ) (cov : Matrix n n ℝ) {K ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : 1 ≤ t)
    (hindep : iIndepFun (fun i ω => A ω i) μ)
    (hmom : ∀ i : m, HasSecondMomentMatrix (fun ω => A ω i) μ cov)
    (hsub : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => A ω i) K μ)
    (hN : 576 * (max K 1) ^ 4 * (t / ε) ^ 2 * Fintype.card n ≤ Fintype.card m) :
    1 - 2 * Real.exp (-t ^ 2 * Fintype.card n) ≤
      μ.real {ω | ‖(Fintype.card m : ℝ)⁻¹ • ((A ω)ᵀ * A ω) - cov‖ ≤ ε} := by
  let K' : ℝ := max K 1
  let s : ℝ := √80 * K' ^ 2 * t * √(Fintype.card n : ℝ)
  have hs_nn : 0 ≤ s := by positivity
  have htail := subgaussianMatrix_covariance_nonisotropic_tail A cov (K := K) hs_nn hindep hmom hsub
  dsimp only at htail
  have hexp_eq : -s ^ 2 / (80 * (max K 1) ^ 4) = -t ^ 2 * Fintype.card n := by
    have hK'pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    change -(√80 * (max K 1) ^ 2 * t * √(Fintype.card n : ℝ)) ^ 2 / (80 * (max K 1) ^ 4) =
      -t ^ 2 * Fintype.card n
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (Nat.cast_nonneg (Fintype.card n))]
    field_simp [hK'pos.ne']
  rw [hexp_eq] at htail
  refine htail.trans (measureReal_mono fun ω hω => ?_)
  exact le_trans (by exact hω) (sample_complexity_max_delta_le_eps (le_max_right K 1) ht hε0 hε1
    (Nat.cast_nonneg _) (Nat.cast_pos.mpr Fintype.card_pos) hN)

/-- Multiplicative sample-complexity covariance estimation bound for `A ω = Y ω * CFC.sqrt cov`
([Vershynin2012], Corollary 5.50 combined with Remark 5.40 `(5.26)`). -/
theorem subgaussianMatrix_covariance_mul_sample_complexity {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty m] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Ω → Matrix m n ℝ) (cov : Matrix n n ℝ) (hcov : cov.PosSemidef) {K ε t : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 1 ≤ t)
    (hindep : iIndepFun (fun i ω => Y ω i) μ)
    (hiso : ∀ i : m, IsIsotropicVec (fun ω => Y ω i) μ)
    (hsub : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => Y ω i) K μ)
    (hN : 576 * (max K 1) ^ 4 * (t / ε) ^ 2 * Fintype.card n ≤ Fintype.card m) :
    let A : Ω → Matrix m n ℝ := fun ω => Y ω * CFC.sqrt cov
    1 - 2 * Real.exp (-t ^ 2 * Fintype.card n) ≤
      μ.real {ω | ‖(Fintype.card m : ℝ)⁻¹ • ((A ω)ᵀ * A ω) - cov‖ ≤ ε * ‖cov‖} := by
  dsimp only
  let K' : ℝ := max K 1
  have hsub' : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => Y ω i) K' μ :=
    fun i => (hsub i).mono (le_max_left K 1)
  let s : ℝ := √80 * K' ^ 2 * t * √(Fintype.card n : ℝ)
  have hs_nn : 0 ≤ s := by positivity
  have htail := subgaussianMatrix_covariance_mul_tail Y cov hcov (K := K') hs_nn hindep hiso hsub'
  dsimp only at htail
  have hexp_eq : -s ^ 2 / (80 * K' ^ 4) = -t ^ 2 * Fintype.card n := by
    have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    simp only [s, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 80),
      Real.sq_sqrt (Nat.cast_nonneg (Fintype.card n))]
    field_simp [hK'pos.ne']
  rw [hexp_eq] at htail
  refine htail.trans (measureReal_mono fun ω hω => ?_)
  exact le_trans (by exact hω) (mul_le_mul_of_nonneg_right
    (sample_complexity_max_delta_le_eps (le_max_right K 1) ht hε0 hε1 (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr Fintype.card_pos) hN)
    (norm_nonneg _))

end SubgaussianMatrices

/-! ### Non-vacuity witnesses -/

section NonVacuity

private lemma gaussianReal_hasSubgaussianPsi2 :
    HasSubgaussianPsi2 id 2 (gaussianReal 0 1) where
  pos := by norm_num
  aemeasurable := measurable_id.aemeasurable
  integrable_exp_sq := by
    simpa only [id_eq, div_eq_inv_mul, mul_pow, inv_pow, show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num]
      using integrable_exp_mul_sq_gaussianReal (v := 1) (c := (1 / 4 : ℝ)) (by norm_num)
  integral_exp_sq_le := by
    have hint : ∫ z : ℝ, Real.exp ((id z / 2) ^ 2) ∂gaussianReal 0 1 =
        (√(1 - 2 * ((1 / 4 : ℝ) * 1)))⁻¹ := by
      simpa only [id_eq, div_eq_inv_mul, mul_pow, inv_pow, NNReal.coe_one,
        show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num]
        using integral_exp_mul_sq_gaussianReal (v := 1) (c := (1 / 4 : ℝ)) (by norm_num)
    rw [hint]
    have hsqrt2 : (√(1 - 2 * ((1 / 4 : ℝ) * 1)))⁻¹ = √2 := by
      rw [show (1 : ℝ) - 2 * ((1 / 4 : ℝ) * 1) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_inv]
      norm_num
    rw [hsqrt2]
    have hsq : √2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma gaussianMatrix_coord_hasSubgaussianPsi2 (m n : Type*) [Fintype m]
    [Fintype n] (i : m) (j : n) :
    HasSubgaussianPsi2 (fun ω : m → n → ℝ => ω i j) 2
      (Measure.pi fun _ : m => Measure.pi fun _ : n => gaussianReal 0 1) :=
  gaussianReal_hasSubgaussianPsi2.comp_measurePreserving
    ((measurePreserving_eval (fun _ : n => gaussianReal 0 1) j).comp
      (measurePreserving_eval (fun _ : m => Measure.pi fun _ : n => gaussianReal 0 1) i))

private lemma gaussianMatrix_coord_mean_var (m n : Type*) [Fintype m] [Fintype n]
    (i : m) (j : n) :
    let μ : Measure (m → n → ℝ) :=
      Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1
    ∫ ω, ω i j ∂μ = 0 ∧ ∫ ω, ω i j ^ 2 ∂μ = 1 := by
  intro μ
  have mp := (measurePreserving_eval (fun _ : n => gaussianReal 0 1) j).comp
    (measurePreserving_eval (fun _ : m => Measure.pi fun _ : n => gaussianReal 0 1) i)
  have hmean : ∫ ω, ω i j ∂μ = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := 1), ← mp.map_eq,
      integral_map mp.aemeasurable (by fun_prop)]
    rfl
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simp only [sub_zero, NNReal.coe_one] at hv
  have hvar : ∫ ω, ω i j ^ 2 ∂μ = 1 := by
    rw [← hv, ← mp.map_eq, integral_map mp.aemeasurable (by fun_prop)]
    rfl
  exact ⟨hmean, hvar⟩

private example :
    let m := Fin 250000
    let n := Fin 1
    let Ω := m → n → ℝ
    let μ : Measure Ω := Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1
    let A : Ω → Matrix m n ℝ := fun ω i j => ω i j
    0 < μ.real {ω | ‖(Fintype.card m : ℝ)⁻¹ • ((A ω)ᵀ * A ω) - 1‖ ≤ 1 / 2} ∧
      0 < μ.real {ω | ∀ k : Fin (Fintype.card n),
        359 ≤ Cslib.ForMathlib.Matrix.singularValues (A ω) k ∧
          Cslib.ForMathlib.Matrix.singularValues (A ω) k ≤ 641} := by
  intro m n Ω μ A
  let ν : Measure (n → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have hindep : iIndepFun (fun i ω => A ω i) μ :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : m => ν) fun _ => measurable_id.aemeasurable
  have hrow_sub : ∀ i : m, HasSubgaussianPsi2 (fun ω => A ω i 0) 2 μ :=
    fun i => gaussianMatrix_coord_hasSubgaussianPsi2 m n i 0
  have hrow_vec : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => A ω i) 2 μ := fun i => by
    refine ⟨by norm_num, fun u hu => ?_⟩
    have hu_sq : u 0 ^ 2 = 1 := by
      dsimp only [n] at u hu
      simpa only [sq, dotProduct, Fin.sum_univ_one] using hu
    rcases sq_eq_one_iff.mp hu_sq with h1 | hm1
    · rw [show (fun ω => u ⬝ᵥ A ω i) = fun ω => A ω i 0 from funext fun ω => by
        simp only [n, A, dotProduct, Fin.sum_univ_one, h1, one_mul]]
      exact hrow_sub i
    · rw [show (fun ω => u ⬝ᵥ A ω i) = -(fun ω => A ω i 0) from funext fun ω => by
        simp only [n, A, Pi.neg_apply, dotProduct, Fin.sum_univ_one, hm1, neg_one_mul]]
      exact (hrow_sub i).neg
  have hrow_iso : ∀ i : m, IsIsotropicVec (fun ω => A ω i) μ := fun i => by
    refine ⟨fun j => Subsingleton.elim (0 : Fin 1) j ▸ (hrow_sub i).aemeasurable,
      fun j => Subsingleton.elim (0 : Fin 1) j ▸ (hrow_sub i).integrable_sq,
      Matrix.transpose_one, fun u => ?_⟩
    have hvar : ∫ ω, A ω i 0 ^ 2 ∂μ = 1 := (gaussianMatrix_coord_mean_var m n i 0).2
    have hdot : ∀ ω, (u ⬝ᵥ A ω i) ^ 2 = u 0 ^ 2 * A ω i 0 ^ 2 := fun ω => by
      simp only [n, A, dotProduct, Fin.sum_univ_one, mul_pow]
    simp_rw [hdot, integral_const_mul, hvar, mul_one]
    simp only [n, dotProduct, Matrix.one_mulVec, Fin.sum_univ_one, sq]
  have hN_card : 576 * (max (2 : ℝ) 1) ^ 4 * ((1 : ℝ) / (1 / 2)) ^ 2 * Fintype.card n ≤
      Fintype.card m := by norm_num [m, n]
  have hcov := subgaussianMatrix_covariance_sample_complexity A 1 (K := 2) (ε := 1 / 2) (t := 1)
    (by norm_num) (by norm_num) le_rfl hindep hrow_iso hrow_vec hN_card
  have hsv := subgaussianMatrix_singularValues_tail A (K := 2) (t := 81)
    (by norm_num) (by norm_num) hindep hrow_iso hrow_vec
  have hexp_pos1 : 0 < 1 - 2 * Real.exp (-1 ^ 2 * Fintype.card n) := by
    simp only [Fintype.card_fin, Nat.cast_one, one_pow, mul_one, Real.exp_neg, n]
    have hinv : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
    nlinarith [Real.add_one_lt_exp (one_ne_zero), inv_pos.mpr (Real.exp_pos 1)]
  have hsv_le : 0 < 1 - 2 * Real.exp (-81 ^ 2 / (80 * (2 : ℝ) ^ 4)) := by
    have hexp5 := Real.exp_le_exp.mpr (by norm_num : -81 ^ 2 / (80 * (2 : ℝ) ^ 4) ≤ -5)
    have hinv : Real.exp (-5) ≤ 1 / 6 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]
      linarith [Real.add_one_le_exp (5 : ℝ)]
    linarith
  refine ⟨lt_of_lt_of_le hexp_pos1 hcov, lt_of_lt_of_le hsv_le (hsv.trans (measureReal_mono ?_
    (measure_lt_top _ _).ne))⟩
  intro ω hω k
  have hsq : √(250000 : ℝ) = 500 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  have hωk := hω k
  simp only [m, n, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, Real.sqrt_one, hsq] at hωk
  norm_num at hωk
  exact hωk

private example :
    let m := Fin 1000000000
    let n := Fin 2
    let Ω := m → n → ℝ
    let μ : Measure Ω := Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1
    let A : Ω → Matrix m n ℝ := fun ω i j => ω i j
    0 < μ.real {ω | ‖(Fintype.card m : ℝ)⁻¹ • ((A ω)ᵀ * A ω) - 1‖ ≤ 1 / 2} := by
  intro m n Ω μ A
  let ν : Measure (n → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have hindep : iIndepFun (fun i ω => A ω i) μ :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : m => ν) fun _ => measurable_id.aemeasurable
  have hrow_entry : ∀ (i : m) (j : n), HasSubgaussianPsi2 (fun ω => A ω i j) 2 μ :=
    gaussianMatrix_coord_hasSubgaussianPsi2 m n
  have hindep_coords : ∀ i : m, iIndepFun (fun j ω => A ω i j) μ := fun i => by
    refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j =>
      (hrow_entry i j).aemeasurable).mpr ?_
    have hm1 : μ.map (fun ω j => A ω i j) = ν :=
      (measurePreserving_eval (fun _ : m => ν) i).map_eq
    have hm2 : ∀ j : n, μ.map (fun ω => A ω i j) = gaussianReal 0 1 := fun j =>
      ((measurePreserving_eval (fun _ : n => gaussianReal 0 1) j).comp
        (measurePreserving_eval (fun _ : m => ν) i)).map_eq
    rw [hm1]
    exact congrArg Measure.pi (funext fun j => (hm2 j).symm)
  have hrow_vec : ∀ i : m, HasSubgaussianVecPsi2 (fun ω => A ω i) 20 μ := fun i => by
    simpa only [show (10 : ℝ) * 2 = 20 by norm_num] using
      hasSubgaussianVecPsi2_of_iIndepFun_coords (by norm_num) (hindep_coords i)
        (hrow_entry i) fun j => (gaussianMatrix_coord_mean_var m n i j).1
  have hN_card : 576 * (max (20 : ℝ) 1) ^ 4 * ((1 : ℝ) / (1 / 2)) ^ 2 * Fintype.card n ≤
      Fintype.card m := by
    simp only [m, n, Fintype.card_fin]
    norm_num
  have hcov := subgaussianMatrix_covariance_sample_complexity A 1 (K := 20) (ε := 1 / 2) (t := 1)
    (by norm_num) (by norm_num) le_rfl hindep
    (fun i => isIsotropicVec_of_iIndepFun_coords (hindep_coords i)
      (fun j => (hrow_entry i j).aemeasurable) (fun j => (hrow_entry i j).integrable)
      (fun j => (hrow_entry i j).integrable_sq)
      (fun j => (gaussianMatrix_coord_mean_var m n i j).1)
      (fun j => (gaussianMatrix_coord_mean_var m n i j).2))
    hrow_vec hN_card
  have hexp_pos : 0 < 1 - 2 * Real.exp (-1 ^ 2 * Fintype.card n) := by
    simp only [n, Fintype.card_fin, Nat.cast_ofNat, one_pow, neg_mul, one_mul, Real.exp_neg]
    have h4 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_lt_exp one_ne_zero]
    have hinv : Real.exp 2 * (Real.exp 2)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos 2).ne'
    nlinarith [inv_pos.mpr (Real.exp_pos 2)]
  exact lt_of_lt_of_le hexp_pos hcov

end NonVacuity

end Cslib.ForMathlib.Probability.RandomMatrix
