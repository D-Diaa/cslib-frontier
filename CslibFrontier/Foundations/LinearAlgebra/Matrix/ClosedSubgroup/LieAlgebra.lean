/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lie algebra of a closed subgroup of the unitary group

This file develops the foundational real-linear and analytic theory of closed subgroups of the
complex unitary group `Matrix.unitaryGroup ι ℂ`:

* the real subspaces of skew-Hermitian and Hermitian matrices;
* closedness and compactness of `Matrix.unitaryGroup ι ℂ`;
* continuity and differentiability of the matrix exponential;
* the Lie–Trotter product formula `tendsto_lie_trotter`;
* the Lie algebra `lieAlgebra G hG` of a closed subgroup `G ≤ Matrix.unitaryGroup ι ℂ`, proved to
  be a real subspace of skew-Hermitian matrices closed under `G`-conjugation and the matrix
  commutator `[A, B] = A * B - B * A`.

## Main definitions

* `Cslib.Matrix.ClosedSubgroup.skewHermitianSubspace`: real subspace `{A | Aᴴ = -A}`.
* `Cslib.Matrix.ClosedSubgroup.hermitianSubspace`: real subspace `{H | Hᴴ = H}`.
* `Cslib.Matrix.ClosedSubgroup.lieAlgebraSet`: one-parameter-subgroup generators of `G`.
* `Cslib.Matrix.ClosedSubgroup.lieAlgebra`: the real Lie algebra of a closed subgroup
  `G ≤ Matrix.unitaryGroup ι ℂ`.

## Main results

* `Cslib.Matrix.ClosedSubgroup.isCompact_unitaryGroup` and
  `Cslib.Matrix.ClosedSubgroup.compactSpace_unitaryGroup`: compactness of the unitary group.
* `Cslib.Matrix.ClosedSubgroup.tendsto_lie_trotter`: the Lie–Trotter product formula for complex
  square matrices.
* `Cslib.Matrix.ClosedSubgroup.lieAlgebra_le_skewHermitian`: every generator in `lieAlgebra G hG`
  is skew-Hermitian.
* `Cslib.Matrix.ClosedSubgroup.conj_mem_lieAlgebra` and
  `Cslib.Matrix.ClosedSubgroup.commutator_mem_lieAlgebra`: closure under adjoint action and
  commutators.

## References

* [B. C. Hall, *Lie Groups, Lie Algebras, and Representations*][Hall2015]
* [J. von Neumann, *Über die analytischen Eigenschaften von Gruppen linearer Transformationen und
  ihrer Darstellungen*][vonNeumann1929]
-/

public section

open scoped Matrix Topology

namespace Cslib.Matrix.ClosedSubgroup

/-! ### Skew-Hermitian and Hermitian real subspaces -/

/-- The real subspace of skew-Hermitian complex matrices `{A | Aᴴ = -A}` [Hall2015]. -/
def skewHermitianSubspace (ι : Type*) :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {A | Aᴴ = -A}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Matrix.conjTranspose_zero, neg_zero]
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.conjTranspose_add, hA, hB, neg_add]
  smul_mem' := fun c {A} hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.conjTranspose_smul, star_trivial, hA, smul_neg]

@[simp]
theorem mem_skewHermitianSubspace {ι : Type*}
    {A : Matrix ι ι ℂ} : A ∈ skewHermitianSubspace ι ↔ Aᴴ = -A :=
  Iff.rfl

/-- The real subspace of Hermitian complex matrices `{H | Hᴴ = H}` [Hall2015]. -/
def hermitianSubspace (ι : Type*) :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {H | Hᴴ = H}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Matrix.conjTranspose_zero]
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.conjTranspose_add, hA, hB]
  smul_mem' := fun c {A} hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.conjTranspose_smul, star_trivial, hA]

@[simp]
theorem mem_hermitianSubspace {ι : Type*}
    {H : Matrix ι ι ℂ} : H ∈ hermitianSubspace ι ↔ Hᴴ = H :=
  Iff.rfl

/-! ### Topology and compactness of the unitary group -/

/-- The unitary group `Matrix.unitaryGroup ι ℂ` is closed in `Matrix ι ι ℂ` [Hall2015]. -/
theorem isClosed_unitaryGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsClosed (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  have hEq : (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) =
      {U : Matrix ι ι ℂ | Uᴴ * U = 1} ∩ {U : Matrix ι ι ℂ | U * Uᴴ = 1} := by
    ext U
    simp only [SetLike.mem_coe, Unitary.mem_iff, Matrix.star_eq_conjTranspose,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hEq]
  have hContStar : Continuous (fun U : Matrix ι ι ℂ => Uᴴ) := by
    change Continuous (star : Matrix ι ι ℂ → Matrix ι ι ℂ)
    exact continuous_star
  exact (isClosed_eq (hContStar.mul continuous_id) continuous_const).inter
    (isClosed_eq (continuous_id.mul hContStar) continuous_const)

/-- The unitary group `Matrix.unitaryGroup ι ℂ` is compact in `Matrix ι ι ℂ` [Hall2015]. -/
theorem isCompact_unitaryGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  open scoped Matrix.Norms.Elementwise in
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_unitaryGroup ι,
      isBounded_iff_forall_norm_le.mpr
        ⟨1, fun U hU => entrywise_sup_norm_bound_of_unitary hU⟩⟩

/-- The unitary group `Matrix.unitaryGroup ι ℂ` is a compact topological space [Hall2015]. -/
theorem compactSpace_unitaryGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CompactSpace (Matrix.unitaryGroup ι ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup ι)

/-- The image of a closed subgroup of `Matrix.unitaryGroup ι ℂ` in `Matrix ι ι ℂ` is closed. -/
theorem isClosed_val_image_of_isClosed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix.unitaryGroup ι ℂ)}
    (hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))) :
    IsClosed (Subtype.val '' (G : Set (Matrix.unitaryGroup ι ℂ))) :=
  (isClosed_unitaryGroup ι).isClosedEmbedding_subtypeVal.isClosedMap _ hG

/-! ### Continuity and differentiability of the matrix exponential -/

/-- The matrix exponential `NormedSpace.exp` is continuous on `Matrix ι ι ℂ` [Hall2015]. -/
theorem continuous_matrix_exp (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Continuous (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  exact NormedSpace.exp_continuous

/-- The exponential of a skew-Hermitian matrix is unitary ([Hall2015], Proposition 2.2). -/
theorem exp_mem_unitaryGroup_of_skewHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A ∈ skewHermitianSubspace ι) :
    NormedSpace.exp A ∈ Matrix.unitaryGroup ι ℂ := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact mem_skewHermitianSubspace.mp hA)

/-- Entrywise derivative of the one-parameter curve `s ↦ exp (s • A)`
([Hall2015], Proposition 2.4). -/
theorem hasDerivAt_exp_smul_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (t : ℝ) (a b : ι) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) a b)
      ((A * NormedSpace.exp (t • A)) a b) t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedSpace ℝ (Matrix ι ι ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  let eval : Matrix ι ι ℂ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun M => M a b
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := (continuous_apply b).comp (continuous_apply a) }
  have hf : HasFDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
      (((1 : ℝ →L[ℝ] ℝ).smulRight A).smulRight (NormedSpace.exp (t • A))) t :=
    hasFDerivAt_exp_smul_const' ℝ A t
  have hcomp : HasDerivAt (fun u : ℝ => eval (NormedSpace.exp (u • A)))
      ((eval.comp (((1 : ℝ →L[ℝ] ℝ).smulRight A).smulRight (NormedSpace.exp (t • A)))) 1) t :=
    (eval.hasFDerivAt.comp t hf).hasDerivAt
  convert hcomp using 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul, smul_eq_mul, eval, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk]
  rfl

/-! ### Lie–Trotter product formula -/

section LieTrotter

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem l2OpNorm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  have h1 : (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι => (1 : ℂ)) :=
    (Matrix.diagonal_one).symm
  rw [h1, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp only [norm_one, le_refl])

private theorem l2OpNorm_pow_le (X : Matrix ι ι ℂ) (n : ℕ) : ‖X ^ n‖ ≤ ‖X‖ ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using l2OpNorm_one_le (ι := ι)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le (X ^ k) X).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg X))

private theorem l2OpNorm_pow_sub_pow_le (X Y : Matrix ι ι ℂ) (k : ℕ) :
    ‖X ^ (k + 1) - Y ^ (k + 1)‖ ≤
      ((k + 1 : ℕ) : ℝ) * (max ‖X‖ ‖Y‖) ^ k * ‖X - Y‖ := by
  set M := max ‖X‖ ‖Y‖
  have hX : ‖X‖ ≤ M := le_max_left _ _
  have hY : ‖Y‖ ≤ M := le_max_right _ _
  have hM : 0 ≤ M := le_trans (norm_nonneg X) hX
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, Nat.cast_one, pow_zero, mul_one, one_mul, le_refl]
  | succ m ih =>
    have hsplit : X ^ (m + 2) - Y ^ (m + 2) =
        (X ^ (m + 1) - Y ^ (m + 1)) * X + Y ^ (m + 1) * (X - Y) := by
      rw [pow_succ X (m + 1), pow_succ Y (m + 1), sub_mul, mul_sub, sub_add_sub_cancel]
    have h1 : ‖(X ^ (m + 1) - Y ^ (m + 1)) * X‖ ≤
        ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖X - Y‖ :=
      (norm_mul_le _ _).trans <|
        (mul_le_mul ih hX (norm_nonneg X) (by positivity)).trans_eq (by ring)
    have h2 : ‖Y ^ (m + 1) * (X - Y)‖ ≤ M ^ (m + 1) * ‖X - Y‖ :=
      (norm_mul_le _ _).trans <|
        mul_le_mul_of_nonneg_right
          ((l2OpNorm_pow_le Y (m + 1)).trans (pow_le_pow_left₀ (norm_nonneg Y) hY _))
          (norm_nonneg _)
    rw [hsplit]
    calc ‖(X ^ (m + 1) - Y ^ (m + 1)) * X + Y ^ (m + 1) * (X - Y)‖
        ≤ ‖(X ^ (m + 1) - Y ^ (m + 1)) * X‖ + ‖Y ^ (m + 1) * (X - Y)‖ := norm_add_le _ _
      _ ≤ ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖X - Y‖ + M ^ (m + 1) * ‖X - Y‖ := add_le_add h1 h2
      _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 1) * ‖X - Y‖ := by push_cast; ring

private theorem l2OpNorm_exp_le (X : Matrix ι ι ℂ) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  let _ : NormedSpace ℝ (Matrix ι ι ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  rw [NormedSpace.exp_eq_tsum ℝ]
  have hsum_norm : Summable (fun n : ℕ => ‖((n.factorial : ℝ)⁻¹) • X ^ n‖) :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X
  calc ‖∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • X ^ n‖
      ≤ ∑' n : ℕ, ‖((n.factorial : ℝ)⁻¹) • X ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, ‖X‖ ^ n / (n.factorial : ℝ) := by
        refine hsum_norm.tsum_le_tsum (fun n => ?_) (Real.summable_pow_div_factorial ‖X‖)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (l2OpNorm_pow_le X n) (by positivity)
    _ = Real.exp ‖X‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem l2OpNorm_exp_sub_one_sub_le (X : Matrix ι ι ℂ) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  let _ : NormedSpace ℝ (Matrix ι ι ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  set f : ℕ → Matrix ι ι ℂ := fun n => ((n.factorial : ℝ)⁻¹) • X ^ n
  have hsum : Summable f := NormedSpace.expSeries_summable' (𝕂 := ℝ) X
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hsum2 : ∑ i ∈ Finset.range 2, f i = 1 + X := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one]
  have hexp : NormedSpace.exp X = ∑' n : ℕ, f n := by rw [NormedSpace.exp_eq_tsum ℝ]
  have hrem : NormedSpace.exp X - 1 - X = ∑' n : ℕ, f (n + 2) := by
    rw [hexp, ← hsplit, hsum2]
    abel
  rw [hrem]
  have hsum_norm : Summable (fun n : ℕ => ‖f (n + 2)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X).comp_injective (add_left_injective 2)
  calc ‖∑' n : ℕ, f (n + 2)‖
      ≤ ∑' n : ℕ, ‖f (n + 2)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, ‖X‖ ^ 2 * (‖X‖ ^ n / (n.factorial : ℝ)) := by
        refine hsum_norm.tsum_le_tsum (fun n => ?_)
          ((Real.summable_pow_div_factorial ‖X‖).mul_left (‖X‖ ^ 2))
        change ‖(((n + 2).factorial : ℝ)⁻¹) • X ^ (n + 2)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hfac : ((n + 2).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
          gcongr; exact Nat.le_add_right n 2
        calc (((n + 2).factorial : ℝ)⁻¹) * ‖X ^ (n + 2)‖
            ≤ (((n + 2).factorial : ℝ)⁻¹) * ‖X‖ ^ (n + 2) :=
              mul_le_mul_of_nonneg_left (l2OpNorm_pow_le X (n + 2)) (by positivity)
          _ ≤ (n.factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 2) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = ‖X‖ ^ 2 * (‖X‖ ^ n / (n.factorial : ℝ)) := by
              rw [pow_add, div_eq_inv_mul]; ring
    _ = ‖X‖ ^ 2 * Real.exp ‖X‖ := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem l2OpNorm_exp_mul_exp_sub_exp_add_le
    (A B : Matrix ι ι ℂ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B))‖ ≤
      ((4 + (‖A‖ + ‖B‖)) * (‖A‖ + ‖B‖) ^ 2 * Real.exp (‖A‖ + ‖B‖)) * t ^ 2 := by
  let _ : NormedSpace ℝ (Matrix ι ι ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  set M := ‖A‖ + ‖B‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg A) (norm_nonneg B)
  have hnorm_smul : ∀ X : Matrix ι ι ℂ, ‖t • X‖ = t * ‖X‖ := fun X => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  have htA : ‖t • A‖ ≤ t * M := by
    rw [hnorm_smul]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg B)) ht0
  have htB : ‖t • B‖ ≤ t * M := by
    rw [hnorm_smul]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg A)) ht0
  have htAB : ‖t • (A + B)‖ ≤ t * M := by
    rw [hnorm_smul]; exact mul_le_mul_of_nonneg_left (norm_add_le A B) ht0
  set RA := NormedSpace.exp (t • A) - 1 - t • A
  set RB := NormedSpace.exp (t • B) - 1 - t • B
  set RAB := NormedSpace.exp (t • (A + B)) - 1 - t • (A + B)
  have hdecomp : NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
      NormedSpace.exp (t • (A + B)) =
      RA * NormedSpace.exp (t • B) + (1 + t • A) * RB + (t • A) * (t • B) - RAB := by
    simp only [RA, RB, RAB, smul_add, sub_mul, mul_sub, add_mul, one_mul, mul_one]
    abel
  rw [hdecomp]
  have htM : t * M ≤ M := mul_le_of_le_one_left hM ht1
  have hRA : ‖RA‖ ≤ t ^ 2 * M ^ 2 * Real.exp (t * ‖A‖) := by
    calc ‖RA‖ ≤ ‖t • A‖ ^ 2 * Real.exp ‖t • A‖ := l2OpNorm_exp_sub_one_sub_le (t • A)
      _ ≤ (t * M) ^ 2 * Real.exp (t * ‖A‖) := by
          rw [hnorm_smul]; gcongr; exact le_add_of_nonneg_right (norm_nonneg B)
      _ = t ^ 2 * M ^ 2 * Real.exp (t * ‖A‖) := by ring
  have hRB : ‖RB‖ ≤ t ^ 2 * M ^ 2 * Real.exp M := by
    calc ‖RB‖ ≤ ‖t • B‖ ^ 2 * Real.exp ‖t • B‖ := l2OpNorm_exp_sub_one_sub_le (t • B)
      _ ≤ (t * M) ^ 2 * Real.exp M := by gcongr; exact htB.trans htM
      _ = t ^ 2 * M ^ 2 * Real.exp M := by ring
  have hRAB : ‖RAB‖ ≤ t ^ 2 * M ^ 2 * Real.exp M := by
    calc ‖RAB‖ ≤ ‖t • (A + B)‖ ^ 2 * Real.exp ‖t • (A + B)‖ :=
          l2OpNorm_exp_sub_one_sub_le (t • (A + B))
      _ ≤ (t * M) ^ 2 * Real.exp M := by gcongr; exact htAB.trans htM
      _ = t ^ 2 * M ^ 2 * Real.exp M := by ring
  have hTerm1 : ‖RA * NormedSpace.exp (t • B)‖ ≤ t ^ 2 * M ^ 2 * Real.exp M := by
    have hexpB : ‖NormedSpace.exp (t • B)‖ ≤ Real.exp (t * ‖B‖) := by
      simpa only [hnorm_smul] using l2OpNorm_exp_le (t • B)
    calc ‖RA * NormedSpace.exp (t • B)‖
        ≤ ‖RA‖ * ‖NormedSpace.exp (t • B)‖ := norm_mul_le _ _
      _ ≤ (t ^ 2 * M ^ 2 * Real.exp (t * ‖A‖)) * Real.exp (t * ‖B‖) :=
          mul_le_mul hRA hexpB (norm_nonneg _) (by positivity)
      _ = t ^ 2 * M ^ 2 * Real.exp (t * M) := by rw [mul_assoc, ← Real.exp_add, ← mul_add]
      _ ≤ t ^ 2 * M ^ 2 * Real.exp M := by gcongr
  have hTerm2 : ‖(1 + t • A) * RB‖ ≤ (1 + M) * (t ^ 2 * M ^ 2 * Real.exp M) :=
    (norm_mul_le _ _).trans <|
      mul_le_mul ((norm_add_le _ _).trans (add_le_add l2OpNorm_one_le (htA.trans htM)))
        hRB (norm_nonneg _) (by positivity)
  have hTerm3 : ‖(t • A) * (t • B)‖ ≤ t ^ 2 * M ^ 2 * Real.exp M := by
    calc ‖(t • A) * (t • B)‖
        ≤ ‖t • A‖ * ‖t • B‖ := norm_mul_le _ _
      _ ≤ (t * M) * (t * M) := mul_le_mul htA htB (norm_nonneg _) (by positivity)
      _ = (t ^ 2 * M ^ 2) * 1 := by ring
      _ ≤ (t ^ 2 * M ^ 2) * Real.exp M :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp hM) (by positivity)
  calc ‖RA * NormedSpace.exp (t • B) + (1 + t • A) * RB + (t • A) * (t • B) - RAB‖
      ≤ ‖RA * NormedSpace.exp (t • B) + (1 + t • A) * RB + (t • A) * (t • B)‖ + ‖RAB‖ :=
        norm_sub_le _ _
    _ ≤ ‖RA * NormedSpace.exp (t • B) + (1 + t • A) * RB‖ + ‖(t • A) * (t • B)‖ + ‖RAB‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖RA * NormedSpace.exp (t • B)‖ + ‖(1 + t • A) * RB‖ + ‖(t • A) * (t • B)‖ + ‖RAB‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ t ^ 2 * M ^ 2 * Real.exp M + (1 + M) * (t ^ 2 * M ^ 2 * Real.exp M) +
          t ^ 2 * M ^ 2 * Real.exp M + t ^ 2 * M ^ 2 * Real.exp M := by linarith
    _ = ((4 + M) * M ^ 2 * Real.exp M) * t ^ 2 := by ring

end LieTrotter

/-- **Lie–Trotter product formula** for complex square matrices ([Hall2015], Theorem 2.10). -/
theorem tendsto_lie_trotter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Filter.Tendsto
      (fun k : ℕ =>
        (NormedSpace.exp (((k : ℝ)⁻¹) • A) * NormedSpace.exp (((k : ℝ)⁻¹) • B)) ^ k)
      Filter.atTop (nhds (NormedSpace.exp (A + B))) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedSpace ℝ (Matrix ι ι ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set M := ‖A‖ + ‖B‖
  set C := Real.exp M * ((4 + M) * M ^ 2 * Real.exp M)
  have hM : 0 ≤ M := add_nonneg (norm_nonneg A) (norm_nonneg B)
  have hlim : Filter.Tendsto (fun k : ℕ => C * ((k : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k : ℕ => ((k : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h0.const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  set t : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  set X := NormedSpace.exp (t • A) * NormedSpace.exp (t • B)
  set Y := NormedSpace.exp (t • (A + B))
  have hYk : Y ^ (m + 1) = NormedSpace.exp (A + B) := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
  have hX : ‖X‖ ≤ Real.exp (t * M) := by
    have hnormA : ‖t • A‖ = t * ‖A‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hnormB : ‖t • B‖ = t * ‖B‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc ‖X‖ ≤ ‖NormedSpace.exp (t • A)‖ * ‖NormedSpace.exp (t • B)‖ := norm_mul_le _ _
      _ ≤ Real.exp (t * ‖A‖) * Real.exp (t * ‖B‖) :=
          mul_le_mul (by simpa only [hnormA] using l2OpNorm_exp_le (t • A))
            (by simpa only [hnormB] using l2OpNorm_exp_le (t • B))
            (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (t * M) := by rw [← Real.exp_add, ← mul_add]
  have hY : ‖Y‖ ≤ Real.exp (t * M) := by
    calc ‖Y‖ ≤ Real.exp ‖t • (A + B)‖ := l2OpNorm_exp_le (t • (A + B))
      _ ≤ Real.exp (t * M) := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
          exact mul_le_mul_of_nonneg_left (norm_add_le A B) ht0
  have hpow : (max ‖X‖ ‖Y‖) ^ m ≤ Real.exp M := by
    calc (max ‖X‖ ‖Y‖) ^ m
        ≤ (Real.exp (t * M)) ^ m :=
          pow_le_pow_left₀ (le_trans (norm_nonneg X) (le_max_left _ _)) (max_le hX hY) m
      _ ≤ (Real.exp (t * M)) ^ (m + 1) :=
          pow_le_pow_right₀ (Real.one_le_exp (mul_nonneg ht0 hM)) (Nat.le_succ m)
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * (t * M)) :=
          (Real.exp_natCast_mul (m + 1) (t * M)).symm
      _ = Real.exp M := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hdiff : ‖X - Y‖ ≤ ((4 + M) * M ^ 2 * Real.exp M) * t ^ 2 :=
    l2OpNorm_exp_mul_exp_sub_exp_add_le A B ht0 ht1
  rw [Real.norm_of_nonneg (norm_nonneg _), ← hYk]
  calc ‖X ^ (m + 1) - Y ^ (m + 1)‖
      ≤ ((m + 1 : ℕ) : ℝ) * (max ‖X‖ ‖Y‖) ^ m * ‖X - Y‖ := l2OpNorm_pow_sub_pow_le X Y m
    _ ≤ ((m + 1 : ℕ) : ℝ) * Real.exp M * (((4 + M) * M ^ 2 * Real.exp M) * t ^ 2) := by gcongr
    _ = C * ((((m + 1 : ℕ) : ℝ) * t) * t) := by simp only [C]; ring
    _ = C * t := by rw [mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Lie algebra of a closed subgroup of the unitary group -/

/-- The set of Lie algebra generators of a subgroup `G ≤ Matrix.unitaryGroup ι ℂ`
[Hall2015, vonNeumann1929]. -/
@[expose]
def lieAlgebraSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix.unitaryGroup ι ℂ)) : Set (Matrix ι ι ℂ) :=
  {A | ∀ t : ℝ, NormedSpace.exp (t • A) ∈ Subtype.val '' (G : Set (Matrix.unitaryGroup ι ℂ))}

/-- Every generator in `lieAlgebraSet G` is skew-Hermitian [Hall2015]. -/
theorem mem_skewHermitian_of_mem_lieAlgebraSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix.unitaryGroup ι ℂ)} {A : Matrix ι ι ℂ}
    (hA : A ∈ lieAlgebraSet G) : A ∈ skewHermitianSubspace ι := by
  rw [mem_skewHermitianSubspace]
  suffices hsum : A + Aᴴ = 0 by exact eq_neg_of_add_eq_zero_right hsum
  ext a b
  have hconst : ∀ t : ℝ,
      (NormedSpace.exp (t • A) * NormedSpace.exp (t • Aᴴ)) a b = (1 : Matrix ι ι ℂ) a b := by
    intro t
    obtain ⟨g, _, hg⟩ := hA t
    have hstar : NormedSpace.exp (t • Aᴴ) = (NormedSpace.exp (t • A))ᴴ := by
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial]
    have hu : g.val * g.valᴴ = 1 := Unitary.mul_star_self_of_mem g.property
    rw [hstar, ← hg, hu]
  have hd0 : HasDerivAt
      (fun t : ℝ => (NormedSpace.exp (t • A) * NormedSpace.exp (t • Aᴴ)) a b) 0 0 := by
    rw [show (fun t : ℝ => (NormedSpace.exp (t • A) * NormedSpace.exp (t • Aᴴ)) a b) =
        fun _ => (1 : Matrix ι ι ℂ) a b from funext hconst]
    exact hasDerivAt_const 0 _
  have hd1 : HasDerivAt
      (fun t : ℝ => (NormedSpace.exp (t • A) * NormedSpace.exp (t • Aᴴ)) a b)
      ((A + Aᴴ) a b) 0 := by
    simp_rw [Matrix.mul_apply]
    have hterm : ∀ c : ι,
        HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) a c * NormedSpace.exp (t • Aᴴ) c b)
          (A a c * (1 : Matrix ι ι ℂ) c b + (1 : Matrix ι ι ℂ) a c * Aᴴ c b) 0 := by
      intro c
      have h1 := hasDerivAt_exp_smul_entry A 0 a c
      have h2 := hasDerivAt_exp_smul_entry Aᴴ 0 c b
      simp only [zero_smul, NormedSpace.exp_zero, mul_one] at h1 h2
      simpa only [zero_smul, NormedSpace.exp_zero] using h1.fun_mul h2
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => hterm c) using 1
    simp only [Finset.sum_add_distrib, ← Matrix.mul_apply, mul_one, one_mul, Matrix.add_apply]
  exact hd1.unique hd0

/-- The real Lie algebra of a closed subgroup `G ≤ Matrix.unitaryGroup ι ℂ`
([Hall2015], Theorem 3.20; [vonNeumann1929], §II). -/
noncomputable def lieAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix.unitaryGroup ι ℂ))
    (hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))) :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := lieAlgebraSet G
  zero_mem' := by
    intro t
    refine ⟨1, G.one_mem, ?_⟩
    simp only [smul_zero, NormedSpace.exp_zero, OneMemClass.coe_one]
  add_mem' := by
    intro A B hA hB t
    have htend : Filter.Tendsto
        (fun k : ℕ =>
          (NormedSpace.exp (((k : ℝ)⁻¹) • (t • A)) *
            NormedSpace.exp (((k : ℝ)⁻¹) • (t • B))) ^ k)
        Filter.atTop (nhds (NormedSpace.exp (t • (A + B)))) := by
      simpa only [smul_add] using tendsto_lie_trotter (t • A) (t • B)
    have hmem : ∀ k : ℕ,
        (NormedSpace.exp (((k : ℝ)⁻¹) • (t • A)) *
          NormedSpace.exp (((k : ℝ)⁻¹) • (t • B))) ^ k ∈
        Subtype.val '' (G : Set (Matrix.unitaryGroup ι ℂ)) := by
      intro k
      obtain ⟨g, hg, hgv⟩ := hA (((k : ℝ)⁻¹) * t)
      obtain ⟨h, hh, hhv⟩ := hB (((k : ℝ)⁻¹) * t)
      refine ⟨(g * h) ^ k, G.pow_mem (G.mul_mem hg hh) k, ?_⟩
      simp only [smul_smul, ← hgv, ← hhv, SubmonoidClass.coe_pow, Submonoid.coe_mul]
    exact (isClosed_val_image_of_isClosed hG).mem_of_tendsto htend
      (Filter.Eventually.of_forall hmem)
  smul_mem' := by
    intro c A hA t
    rw [smul_smul]
    exact hA (t * c)

@[simp]
theorem mem_lieAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix.unitaryGroup ι ℂ)}
    {hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))}
    {A : Matrix ι ι ℂ} :
    A ∈ lieAlgebra G hG ↔ A ∈ lieAlgebraSet G :=
  Iff.rfl

/-- The Lie algebra of a closed subgroup of `Matrix.unitaryGroup ι ℂ` consists of skew-Hermitian
matrices [Hall2015]. -/
theorem lieAlgebra_le_skewHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix.unitaryGroup ι ℂ))
    (hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))) :
    lieAlgebra G hG ≤ skewHermitianSubspace ι :=
  fun _ hA => mem_skewHermitian_of_mem_lieAlgebraSet hA

/-- The Lie algebra `lieAlgebra G hG` is invariant under conjugation by elements of `G`
[Hall2015]. -/
theorem conj_mem_lieAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix.unitaryGroup ι ℂ)}
    {hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))}
    {g : Matrix.unitaryGroup ι ℂ} (hg : g ∈ G)
    {A : Matrix ι ι ℂ} (hA : A ∈ lieAlgebra G hG) :
    g.val * A * g.valᴴ ∈ lieAlgebra G hG := by
  intro t
  have hmul_star : g.val * g.valᴴ = 1 := Unitary.mul_star_self_of_mem g.property
  have hstar_mul : g.valᴴ * g.val = 1 := Unitary.star_mul_self_of_mem g.property
  have hunit : IsUnit g.val := isUnit_iff_exists.mpr ⟨g.valᴴ, hmul_star, hstar_mul⟩
  have hinv : g.val⁻¹ = g.valᴴ := Matrix.inv_eq_right_inv hmul_star
  obtain ⟨u, hu, huv⟩ := hA t
  refine ⟨g * u * g⁻¹, G.mul_mem (G.mul_mem hg hu) (G.inv_mem hg), ?_⟩
  have hconj : NormedSpace.exp (t • (g.val * A * g.valᴴ)) =
      g.val * NormedSpace.exp (t • A) * g.valᴴ := by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← hinv, Matrix.exp_conj g.val (t • A) hunit]
  rw [hconj, ← huv]
  rfl

/-- The Lie algebra `lieAlgebra G hG` is closed under the matrix commutator `A * B - B * A`
([Hall2015], Theorem 3.20; [vonNeumann1929], §II). -/
theorem commutator_mem_lieAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix.unitaryGroup ι ℂ)}
    {hG : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ))}
    {A B : Matrix ι ι ℂ}
    (hA : A ∈ lieAlgebra G hG) (hB : B ∈ lieAlgebra G hG) :
    A * B - B * A ∈ lieAlgebra G hG := by
  set γ : ℝ → Matrix ι ι ℂ :=
    fun t => NormedSpace.exp (t • A) * B * NormedSpace.exp (t • (-A))
  have hγ_mem : ∀ t : ℝ, γ t ∈ lieAlgebra G hG := by
    intro t
    obtain ⟨g, hg, hgv⟩ := hA t
    have hAskew : Aᴴ = -A :=
      mem_skewHermitianSubspace.mp (mem_skewHermitian_of_mem_lieAlgebraSet hA)
    have hstar : g.valᴴ = NormedSpace.exp (t • (-A)) := by
      rw [hgv, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hAskew]
    have h := conj_mem_lieAlgebra (hG := hG) hg hB
    rw [hstar, hgv] at h
    exact h
  have hγ0 : γ 0 = B := by
    simp only [γ, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
  have hderiv : ∀ a b : ι, HasDerivAt (fun t : ℝ => γ t a b) ((A * B - B * A) a b) 0 := by
    intro a b
    simp only [γ, Matrix.mul_apply]
    have hterm : ∀ c : ι,
        HasDerivAt
          (fun t : ℝ => (∑ d : ι, NormedSpace.exp (t • A) a d * B d c) *
            NormedSpace.exp (t • (-A)) c b)
          ((A * B) a c * (1 : Matrix ι ι ℂ) c b + B a c * (-A c b)) 0 := by
      intro c
      have hleft_term : ∀ d : ι,
          HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) a d * B d c)
            (A a d * B d c) 0 := fun d => by
        simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using
          (hasDerivAt_exp_smul_entry A 0 a d).mul_const (B d c)
      have hleft : HasDerivAt (fun t : ℝ => ∑ d : ι, NormedSpace.exp (t • A) a d * B d c)
          ((A * B) a c) 0 := by
        simpa only [Matrix.mul_apply] using
          HasDerivAt.fun_sum (u := Finset.univ) (fun d _ => hleft_term d)
      have hright : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-A)) c b) (-A c b) 0 := by
        simpa only [zero_smul, NormedSpace.exp_zero, mul_one, Matrix.neg_apply] using
          hasDerivAt_exp_smul_entry (-A) 0 c b
      have hleft0 : (∑ d : ι, NormedSpace.exp ((0 : ℝ) • A) a d * B d c) = B a c := by
        simp only [zero_smul, NormedSpace.exp_zero, ← Matrix.mul_apply, one_mul]
      have hright0 : NormedSpace.exp ((0 : ℝ) • (-A)) c b = (1 : Matrix ι ι ℂ) c b := by
        simp only [zero_smul, NormedSpace.exp_zero]
      simpa only [hleft0, hright0] using hleft.fun_mul hright
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => hterm c) using 1
    simp only [Finset.sum_add_distrib, ← Matrix.mul_apply, mul_one, Matrix.sub_apply,
      mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  have htend : Filter.Tendsto (fun t : ℝ => t⁻¹ • (γ t - B))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A * B - B * A)) := by
    change Filter.Tendsto (fun t : ℝ => fun a b : ι => (t⁻¹ • (γ t - B)) a b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun a b : ι => (A * B - B * A) a b))
    rw [tendsto_pi_nhds]
    intro a
    rw [tendsto_pi_nhds]
    intro b
    simpa only [zero_add, hγ0, Matrix.smul_apply, Matrix.sub_apply] using
      (hderiv a b).tendsto_slope_zero_right
  have hclosed : IsClosed (lieAlgebra G hG : Set (Matrix ι ι ℂ)) := by
    open scoped Matrix.Norms.Elementwise in
    let _ : NormedSpace ℝ (Matrix ι ι ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
    exact (lieAlgebra G hG).isClosed_of_finiteDimensional
  have hmem : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      t⁻¹ • (γ t - B) ∈ (lieAlgebra G hG : Set (Matrix ι ι ℂ)) :=
    Filter.Eventually.of_forall fun t =>
      (lieAlgebra G hG).smul_mem t⁻¹ ((lieAlgebra G hG).sub_mem (hγ_mem t) hB)
  exact hclosed.mem_of_tendsto htend hmem

end Cslib.Matrix.ClosedSubgroup
