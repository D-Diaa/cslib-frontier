/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SingularValueWeyl
public import CslibFrontier.Foundations.Probability.SubGaussianPsi2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Independence.Basic

import CslibFrontier.Foundations.Analysis.Normed.FiniteNet
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ApproximateIsometry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.MeasureTheory.Measure.FiniteNet
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Asymptotic Sub-Gaussian Random Matrix Concentration Bounds

This file formalizes Vershynin's non-asymptotic extreme singular-value and covariance
concentration inequalities for random matrices with independent sub-Gaussian rows, following
Vershynin [Vershynin2012] (`arXiv:1011.3027v7`):

* The scalar/vector $\psi_2$ probability API (`HasSubgaussianPsi2`, `HasSecondMomentMatrix`,
  `IsIsotropicVec`, `HasSubgaussianVecPsi2`) lives in
  `CslibFrontier.Foundations.Probability.SubGaussianPsi2`.
* Deterministic matrix sphere-net discretization and Lemma 5.36 approximate-isometry bounds live
  in `CslibFrontier.Foundations.LinearAlgebra.Matrix.ApproximateIsometry`.

## Main results

* `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_covariance_tail`: isotropic
  sample second-moment concentration ([Vershynin2012], Theorem 5.39, eq. `(5.23)`).
* `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_singularValues_tail`: bilateral
  extreme singular-value concentration ([Vershynin2012], Theorem 5.39, eq. `(5.22)`).
* `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_covariance_nonisotropic_tail`:
  non-isotropic additive second-moment concentration ([Vershynin2012], Remark 5.40,
  eq. `(5.25)`).
* `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_covariance_mul_tail`:
  multiplicative non-isotropic second-moment concentration ([Vershynin2012], Remark 5.40,
  eq. `(5.26)`).
* `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_covariance_sample_complexity`:
  additive sample-size bound for second-moment estimation ([Vershynin2012], Section 5.4.3 /
  footnote 20 and Corollary 5.50).
* `Cslib.ForMathlib.Probability.RandomMatrix.subgaussianMatrix_covariance_mul_sample_complexity`:
  multiplicative sample-size bound for second-moment estimation ([Vershynin2012], Remark 5.51
  combined with Remark 5.40 `(5.26)`).

## Implementation notes

Explicit dimension-free constants (`15 * K ^ 2`, `1 / (80 * K ^ 4)`, `576 * (max K 1) ^ 4`) are
computed constructively using a `1/4`-net on `EuclideanSpace ℝ n` of cardinality at most `9 ^ n`
(`Cslib.ForMathlib.NormedSpace.exists_sphereNet`) and are expressed relative to the Lemma 5.5(3)
normalization `𝔼[exp (((u ⬝ᵥ X) / K) ^ 2)] ≤ exp 1` of `HasSubgaussianVecPsi2`, which differs by
absolute constants from the moment-growth norm `‖·‖_{ψ₂}` in [Vershynin2012], Definition 5.7.

Consistent with [Vershynin2012], Section 5.4.3 and footnote 20, the matrix statements take
`HasSecondMomentMatrix · μ cov` (`cov = 𝔼[X Xᵀ]`) and therefore estimate the sample
second-moment matrix `N⁻¹ • Aᵀ A` for general rows, specializing to covariance estimation when the
rows are centered (`𝔼[X] = 0`). Statements dividing by `N = Fintype.card m` require
`[Nonempty m]` so `(N : ℝ)⁻¹` avoids Lean's `0⁻¹ = 0` convention, while
`subgaussianMatrix_singularValues_tail` holds unconditionally for all finite `m, n`.
-/

public section

open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

open Matrix MeasureTheory ProbabilityTheory Real Cslib.ForMathlib.Probability

namespace Cslib.ForMathlib.Probability.RandomMatrix

private lemma isIsotropicVec_one_le_two_mul_sq {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] [Nonempty n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → n → ℝ} {K : ℝ} (hiso : IsIsotropicVec X μ) (hsub : HasSubgaussianVecPsi2 X K μ) :
    1 ≤ 2 * K ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e : n → ℝ := Pi.single i₀ 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hq := hiso.quad_eq e
  simp only [Matrix.one_mulVec, he] at hq
  have hdiv : ∫ ω, ((e ⬝ᵥ X ω) / K) ^ 2 ∂μ = 1 / K ^ 2 := by
    rw [show (fun ω => ((e ⬝ᵥ X ω) / K) ^ 2) = fun ω => (1 / K ^ 2) * (e ⬝ᵥ X ω) ^ 2 by
      ext ω; ring, integral_const_mul, hq, mul_one]
  have hle2 : 1 / K ^ 2 ≤ 2 := by
    linarith [(hsub.2 e he).integral_div_sq_le, Real.exp_one_lt_d9]
  exact (div_le_iff₀ (sq_pos_of_pos hsub.1)).mp hle2

private lemma exp_bound_nine_pow (n : ℕ) : (9 : ℝ) ^ n ≤ Real.exp ((45 / 16 : ℝ) * n) := by
  have h9 : (9 : ℝ) ≤ Real.exp (45 / 16 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 45 / 16) 5
    have hnorm : (9 : ℝ) ≤ ∑ i ∈ Finset.range 5, (45 / 16 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnorm.trans hsum
  calc
    (9 : ℝ) ^ n ≤ (Real.exp (45 / 16 : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num) h9 n
    _ = Real.exp ((45 / 16 : ℝ) * n) := by rw [← Real.exp_natCast_mul]; congr 1; ring

private lemma prob_compl_lower_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : Ω → Prop) {r : ℝ} (hr : μ.real {ω | ¬ P ω} ≤ r) :
    1 - r ≤ μ.real {ω | P ω} := by
  have huniv : (Set.univ : Set Ω) ⊆ {ω | P ω} ∪ {ω | ¬ P ω} := fun ω _ => em (P ω)
  have h1 : (1 : ℝ) ≤ μ.real {ω | P ω} + μ.real {ω | ¬ P ω} := by
    calc
      (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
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
    · have h4 : δ ^ 2 ≤ 4 * η ^ 2 := by
        have h2 : δ ^ 2 ≤ (2 * η) ^ 2 :=
          (sq_le_sq₀ hδ (by positivity)).mpr (by dsimp only [η]; linarith)
        linarith [h2]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        δ ^ 2 * (20 * K ^ 4) ≤ (4 * η ^ 2) * (20 * K ^ 4) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = η ^ 2 * (80 * K ^ 4) := by ring
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq2 : δ ^ 2 ≤ 2 * η := by dsimp only [η]; linarith
      have hK4 : 8 * K ^ 2 ≤ 80 * K ^ 4 := by nlinarith [sq_pos_of_pos hKpos, hK1]
      nlinarith [sq_pos_of_pos hKpos]
  have hmul_sqrt : √N * δ = 15 * K ^ 2 * √d + t := by
    calc
      √N * δ = 15 * K ^ 2 * (√N * √(d / N)) + √N * (t / √N) := by simp only [δ]; ring
      _ = 15 * K ^ 2 * √d + t := by
        rw [← Real.sqrt_mul hNpos.le, mul_div_cancel₀ _ hNpos.ne',
          mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hNpos)]
  have hNδ2 : 225 * K ^ 4 * d + t ^ 2 ≤ N * δ ^ 2 := by
    have hsq : N * δ ^ 2 = (√N * δ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hNpos.le]
    rw [hsq, hmul_sqrt]
    calc
      225 * K ^ 4 * d + t ^ 2 ≤ 225 * K ^ 4 * d + t ^ 2 + 30 * (K ^ 2 * √d * t) :=
        le_add_of_nonneg_right (by positivity)
      _ = 225 * K ^ 4 * √d ^ 2 + 30 * (K ^ 2 * √d * t) + t ^ 2 := by
        rw [Real.sq_sqrt hd]; ring
      _ = (15 * K ^ 2 * √d + t) ^ 2 := by ring
  have hNδ : (45 / 16 : ℝ) * d + t ^ 2 / (80 * K ^ 4) ≤ N * (δ ^ 2 / (80 * K ^ 4)) := by
    rw [show (45 / 16 : ℝ) * d + t ^ 2 / (80 * K ^ 4) =
        (225 * K ^ 4 * d + t ^ 2) / (80 * K ^ 4) by field_simp [hKpos.ne']; ring,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hNδ2 (by positivity)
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
  dsimp only
  have hKpos : 0 < K := (hsub (Classical.arbitrary m)).1
  have hNpos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  set N : ℝ := (Fintype.card m : ℝ)
  set d : ℝ := (Fintype.card n : ℝ)
  set δ : ℝ := 15 * K ^ 2 * √(d / N) + t / √N
  set η : ℝ := max δ (δ ^ 2) / 2
  have hη : 0 ≤ η := by positivity
  obtain ⟨s, hscard, hsunit, hsnet⟩ :=
    Cslib.ForMathlib.NormedSpace.exists_sphereNet (EuclideanSpace ℝ n) (ε := 1 / 4) (by norm_num)
  rw [finrank_euclideanSpace] at hscard
  let T : Ω → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (N⁻¹ • ((A ω)ᵀ * A ω) - cov)
  have hT (ω : Ω) : (T ω).IsSymmetric := by
    refine Cslib.ForMathlib.Matrix.isSymmetric_toEuclideanCLM ?_
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hmom (Classical.arbitrary m)).symm]
  have hnet_le :=
    Cslib.ForMathlib.MeasureTheory.measureReal_opNorm_gt_le_of_quadratic_sphere_net
      μ T hT s (ε := 1 / 4) (t := η)
      (b := 2 * Real.exp (-((45 / 16 : ℝ) * Fintype.card n + t ^ 2 / (80 * K ^ 4))))
      (by norm_num) hη (fun y hy => (hsunit y hy).le) hsnet fun y hy => by
    have hset : {ω | η ≤ |inner ℝ (T ω y) y|} =
        {ω | η * N ≤ |∑ i : m, ((y.ofLp ⬝ᵥ A ω i) ^ 2 -
          ∫ x, (y.ofLp ⬝ᵥ A x i) ^ 2 ∂μ)|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, T, real_inner_comm, Matrix.inner_toEuclideanCLM]
      rw [show (N⁻¹ • ((A ω)ᵀ * A ω) - cov) =
            (Fintype.card m : ℝ)⁻¹ • ((A ω)ᵀ * A ω) - cov from rfl,
        dotProduct_sampleCov_sub_eq]
      simp_rw [fun i => (hmom i).quad_eq y.ofLp]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos), le_inv_mul_iff₀ hNpos, mul_comm N η]
    rw [hset]
    have hbern := measureReal_abs_sum_sq_sub_integral_ge_le
      (hindep.comp (fun _ v => y.ofLp ⬝ᵥ v) (fun _ => by fun_prop))
      (fun i => (hsub i).dotProduct_of_norm_eq (hsunit y hy)) hη
    exact hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith [cov_tail_exponent_bound hNpos (Nat.cast_nonneg (Fintype.card n)) hKpos ht hK1]))
      (by norm_num))
  have hnorm_eq : {ω | max δ (δ ^ 2) < ‖N⁻¹ • ((A ω)ᵀ * A ω) - cov‖} =
      {ω | η / (1 - 2 * (1 / 4 : ℝ)) < ‖T ω‖} := by
    ext ω
    dsimp only [η, T]
    simp only [Set.mem_ofPred_eq, Matrix.l2_opNorm_toEuclideanCLM,
      show max δ (δ ^ 2) / 2 / (1 - 2 * (1 / 4 : ℝ)) = max δ (δ ^ 2) by ring]
  calc
    μ.real {ω | max δ (δ ^ 2) < ‖N⁻¹ • ((A ω)ᵀ * A ω) - cov‖} =
        μ.real {ω | η / (1 - 2 * (1 / 4 : ℝ)) < ‖T ω‖} := congrArg μ.real hnorm_eq
    _ ≤ (s.card : ℝ) *
          (2 * Real.exp (-((45 / 16 : ℝ) * Fintype.card n + t ^ 2 / (80 * K ^ 4)))) := hnet_le
    _ ≤ Real.exp ((45 / 16 : ℝ) * Fintype.card n) *
          (2 * Real.exp (-((45 / 16 : ℝ) * Fintype.card n + t ^ 2 / (80 * K ^ 4)))) := by
      refine mul_le_mul_of_nonneg_right (hscard.trans ?_) (by positivity)
      simpa only [show (1 + 2 / (1 / 4 : ℝ)) = 9 by norm_num] using
        exp_bound_nine_pow (Fintype.card n)
    _ = 2 * Real.exp (-t ^ 2 / (80 * K ^ 4)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

/-- Non-asymptotic sample second-moment concentration for a random matrix with independent isotropic
`ψ₂` sub-Gaussian rows ([Vershynin2012], Theorem 5.39, eq. `(5.23)`; since the rows are
isotropic, their second-moment matrix is `1`). -/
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
  · have hK1 := isIsotropicVec_one_le_two_mul_sq (hiso (Classical.arbitrary m))
      (hsub (Classical.arbitrary m))
    exact subgaussianMatrix_covariance_tail_core A 1 ht hK1 hindep hiso hsub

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
  · have hNpos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrtN : 0 < √(Fintype.card m : ℝ) := Real.sqrt_pos.mpr hNpos
    set N : ℝ := (Fintype.card m : ℝ)
    set d : ℝ := (Fintype.card n : ℝ)
    set δ : ℝ := 15 * K ^ 2 * √(d / N) + t / √N
    have hδ : 0 ≤ δ := by positivity
    have hmul : √N * δ = 15 * K ^ 2 * √d + t := by
      calc
        √N * δ = 15 * K ^ 2 * (√N * √(d / N)) + √N * (t / √N) := by simp only [δ]; ring
        _ = 15 * K ^ 2 * √d + t := by
          rw [← Real.sqrt_mul hNpos.le, mul_div_cancel₀ _ hNpos.ne', mul_div_cancel₀ _ hsqrtN.ne']
    have hcov := subgaussianMatrix_covariance_tail A ht hindep hiso hsub
    refine hcov.trans (measureReal_mono fun ω hω k => ?_)
    have hmem :=
      Cslib.ForMathlib.Matrix.singularValues_mem_Icc_of_l2_opNorm_inv_smul_transpose_mul_sub_one_le
        (A ω) hNpos hδ hω k
    rw [show √N - 15 * K ^ 2 * √d - t = √N * (1 - δ) by linarith,
      show √N + 15 * K ^ 2 * √d + t = √N * (1 + δ) by linarith]
    exact hmem

/-- Non-isotropic additive second-moment concentration for a random matrix with independent `ψ₂`
sub-Gaussian rows sharing second-moment matrix `cov = 𝔼[X Xᵀ]` ([Vershynin2012], Remark 5.40,
eq. `(5.25)`; specializes to covariance estimation when the rows are centered). -/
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

/-- Multiplicative non-isotropic second-moment concentration for `A ω = Y ω * CFC.sqrt cov` where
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
  calc
    ‖CFC.sqrt cov * ((Fintype.card m : ℝ)⁻¹ • ((Y ω)ᵀ * Y ω) - 1) * CFC.sqrt cov‖ ≤
        ‖CFC.sqrt cov * ((Fintype.card m : ℝ)⁻¹ • ((Y ω)ᵀ * Y ω) - 1)‖ * ‖CFC.sqrt cov‖ :=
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
    calc
      15 * K' ^ 2 * √(d / N) + √80 * K' ^ 2 * t * √(d / N) =
          (15 * K' ^ 2 + √80 * K' ^ 2 * t) * √(d / N) := by ring
      _ ≤ 24 * K' ^ 2 * t * √(d / N) := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
  refine hle_prod.trans ?_
  have hsq : (24 * K' ^ 2 * t) ^ 2 * (d / N) ≤ ε ^ 2 := by
    have hexp : 576 * K' ^ 4 * t ^ 2 * d ≤ ε ^ 2 * N := by
      calc
        576 * K' ^ 4 * t ^ 2 * d = 576 * K' ^ 4 * (t / ε) ^ 2 * d * ε ^ 2 := by
          field_simp [hε0.ne']
        _ ≤ N * ε ^ 2 := mul_le_mul_of_nonneg_right hcomp (sq_nonneg ε)
        _ = ε ^ 2 * N := by ring
    calc
      (24 * K' ^ 2 * t) ^ 2 * (d / N) = (576 * K' ^ 4 * t ^ 2 * d) / N := by ring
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

/-- Sample-complexity bound for sub-Gaussian second-moment estimation in the additive form
([Vershynin2012], Section 5.4.3 / footnote 20 and Corollary 5.50): for `ε ∈ (0, 1)` and `t ≥ 1`,
sample size `N ≥ 576 * (max K 1) ^ 4 * (t / ε) ^ 2 * n` suffices for `‖N⁻¹ • Aᵀ A - cov‖ ≤ ε`
with probability at least `1 - 2 * exp (-t ^ 2 * n)`. Here `cov = 𝔼[X Xᵀ]` is the common
second-moment matrix of the rows (which equals the covariance matrix when rows are centered). -/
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

/-- Multiplicative sample-complexity second-moment estimation bound for `A ω = Y ω * CFC.sqrt cov`
where `Y` has independent isotropic $\psi_2$ rows (formalizing the general multiplicative
consequence invited in [Vershynin2012], Remark 5.51 via Remark 5.40 `(5.26)`, with raw
second-moment matrix `cov = 𝔼[X Xᵀ]` per Section 5.4.3 / footnote 20). -/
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
      (fun j => (hrow_entry i j).aemeasurable)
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
