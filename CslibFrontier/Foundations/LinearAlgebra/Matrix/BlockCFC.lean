/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, matrix block and reindex functional calculus)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Block-diagonal, reindex, and unitary dilation functional calculus for `RCLike` matrices

This module provides reusable helper lemmas over any `[RCLike 𝕜]` scalar field for:
* nonnegative real scalar scaling and positive-definite resolvent shifts in the Loewner order,
* unitary conjugation and `fromBlocks` functional calculus compatibility,
* the Halmos unitary dilation of a rectangular contraction and a Young-type `2 × 2` block bound,
* compression of `cfc` along an isometry that intertwines two Hermitian matrices, and
* matrix index-equivalence (`reindex`) compatibility for `cfc`, `spectrum`, and `≤`.

## Main results

* `Cslib.ForMathlib.Matrix.cfc_unitary_conj`, `Cslib.ForMathlib.Matrix.spectrum_unitary_conj`:
  unitary conjugation commutes with `cfc` and preserves the real spectrum.
* `Cslib.ForMathlib.Matrix.cfc_fromBlocks_diagonal`: `cfc` acts blockwise on `fromBlocks A 0 0 B`.
* `Cslib.ForMathlib.Matrix.fromBlocks_dilation_unitary`: the Halmos unitary dilation.
* `Cslib.ForMathlib.Matrix.fromBlocks_conj_le_smul_diagonal`: the Young-type block inequality.
* `Cslib.ForMathlib.Matrix.conjTranspose_mul_cfc_mul_of_mul_eq`: `Vᴴ * cfc f Q * V = cfc f N`
  for an isometry `V` with `Q * V = V * N`.
* `Cslib.ForMathlib.Matrix.cfc_reindex`, `Cslib.ForMathlib.Matrix.spectrum_reindex`.
-/

public section

open _root_.Matrix Finset
open scoped BigOperators MatrixOrder ComplexOrder

namespace Cslib.ForMathlib.Matrix

section OrderAndSpectral

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [RCLike 𝕜]

omit [Fintype n] [DecidableEq n] in
/-- Nonnegative real scalar multiplication preserves matrix nonnegativity in the Loewner order. -/
theorem smul_matrix_nonneg {A : Matrix n n 𝕜} (hA : 0 ≤ A) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ c • A := by
  rw [Matrix.nonneg_iff_posSemidef] at hA ⊢
  have hck : (0 : 𝕜) ≤ (c : 𝕜) := by
    rw [← RCLike.ofReal_nonneg (K := 𝕜)] at hc
    exact hc
  simpa only [← RCLike.real_smul_eq_coe_smul] using hA.smul hck

omit [Fintype n] [DecidableEq n] in
/-- Nonnegative real scalar multiplication is monotone in the Loewner order. -/
theorem smul_matrix_le_smul_matrix {A B : Matrix n n 𝕜} (hAB : A ≤ B) {c : ℝ}
    (hc : 0 ≤ c) : c • A ≤ c • B := by
  have h : (0 : Matrix n n 𝕜) ≤ c • (B - A) :=
    smul_matrix_nonneg (Matrix.le_iff.mp hAB).nonneg hc
  rw [smul_sub] at h
  exact Matrix.le_iff.mpr (Matrix.nonneg_iff_posSemidef.mp h)

omit [Fintype n] in
/-- Adding a strictly positive real multiple of the identity to a positive semidefinite matrix
yields a positive definite matrix. -/
theorem posSemidef_add_smul_one_posDef {A : Matrix n n 𝕜} (hA : 0 ≤ A) {s : ℝ}
    (hs : 0 < s) : (A + s • (1 : Matrix n n 𝕜)).PosDef := by
  have hsk : (0 : 𝕜) < (s : 𝕜) := RCLike.ofReal_pos.mpr hs
  have hs1 : (s • (1 : Matrix n n 𝕜)).PosDef := by
    simpa only [← RCLike.real_smul_eq_coe_smul] using (PosDef.one (n := n) (R := 𝕜)).smul hsk
  simpa only [add_comm] using hs1.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp hA)

end OrderAndSpectral

section FiniteOrder

variable {m n k 𝕜 : Type*} [Finite m] [Finite n] [Finite k] [RCLike 𝕜]

omit [Finite n] in
/-- Positive definiteness is upward-closed in the Loewner order. -/
theorem posDef_of_le {A B : Matrix n n 𝕜} (hA : A.PosDef) (hAB : A ≤ B) : B.PosDef := by
  simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)

omit [Finite m] in
/-- Conjugating a positive definite matrix by a rectangular isometry (`Vᴴ * V = 1`) preserves
positive definiteness. -/
theorem posDef_conjTranspose_mul_mul_of_isometry [Fintype m] [DecidableEq n]
    {T : Matrix m m 𝕜} (hT : T.PosDef) {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) :
    (Vᴴ * T * V).PosDef := by
  let _ := Fintype.ofFinite n
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · change (Vᴴ * T * V)ᴴ = Vᴴ * T * V
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hT.isHermitian.eq, Matrix.mul_assoc]
  · have hVx : V *ᵥ x ≠ 0 := fun h => by
      have h1 : (Vᴴ * V) *ᵥ x = 0 := by rw [← mulVec_mulVec, h, mulVec_zero]
      rw [hV, one_mulVec] at h1
      exact hx h1
    have hpos := hT.dotProduct_mulVec_pos hVx
    rwa [Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]
      at hpos

omit [Finite m] [Finite n] in
/-- Reindexing preserves the Loewner order. -/
theorem reindex_le_reindex (e : m ≃ n) {A B : Matrix m m 𝕜} (hAB : A ≤ B) :
    A.reindex e e ≤ B.reindex e e := by
  rw [Matrix.le_iff] at hAB ⊢
  exact hAB.submatrix e.symm

omit [Finite m] [Finite n] in
/-- Reindexing reflects and preserves the Loewner order. -/
theorem reindex_le_reindex_iff (e : m ≃ n) {A B : Matrix m m 𝕜} :
    A.reindex e e ≤ B.reindex e e ↔ A ≤ B :=
  ⟨fun h => by simpa only [reindex_apply, submatrix_submatrix, Equiv.symm_symm,
    Equiv.symm_comp_self, submatrix_id_id] using reindex_le_reindex e.symm h, reindex_le_reindex e⟩

end FiniteOrder

section OrderAndSpectral

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [RCLike 𝕜]

/-- Resolvent identity `cfc (fun t => t / (t + s)) A = 1 - s • (A + s • 1)⁻¹` for `0 ≤ A` and
`0 < s`. -/
theorem cfc_div_add_eq {A : Matrix n n 𝕜} (hA : 0 ≤ A) {s : ℝ} (hs : 0 < s) :
    cfc (fun t : ℝ => t / (t + s)) A = 1 - s • (A + s • (1 : Matrix n n 𝕜))⁻¹ := by
  have hAh : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian
  have hAff : A + s • (1 : Matrix n n 𝕜) = cfc (fun t : ℝ => t + s) A := by
    rw [add_comm, show cfc (fun t : ℝ => t + s) A = cfc (fun t : ℝ => s + 1 * t) A from
      cfc_congr fun t _ => by ring, hAh.cfc_affine s 1, one_smul]
  have hinv : (A + s • (1 : Matrix n n 𝕜))⁻¹ = cfc (fun t : ℝ => (t + s)⁻¹) A := by
    rw [hAff]
    exact hAh.inv_cfc fun i =>
      (add_pos_of_nonneg_of_pos ((Matrix.nonneg_iff_posSemidef.mp hA).eigenvalues_nonneg i) hs).ne'
  rw [hinv, ← cfc_const_one ℝ A (ha := hAh.isSelfAdjoint),
    ← cfc_smul s (fun t : ℝ => (t + s)⁻¹) A (continuousOn_spectrum_matrix A _),
    ← cfc_sub _ _ A (continuousOn_spectrum_matrix A _) (continuousOn_spectrum_matrix A _)]
  refine cfc_congr fun t ht => ?_
  obtain ⟨i, rfl⟩ := hAh.spectrum_real_eq_range_eigenvalues ▸ ht
  have hpos : hAh.eigenvalues i + s ≠ 0 :=
    (add_pos_of_nonneg_of_pos ((Matrix.nonneg_iff_posSemidef.mp hA).eigenvalues_nonneg i) hs).ne'
  simp only [smul_eq_mul]
  field_simp [hpos]
  ring

private def unitaryConjStarAlgHom (U : Matrix m n 𝕜) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    Matrix m m 𝕜 →⋆ₐ[ℝ] Matrix n n 𝕜 where
  toFun A := Uᴴ * A * U
  map_one' := by simpa only [Matrix.mul_one] using hU1
  map_mul' A B := by
    calc Uᴴ * (A * B) * U
        = Uᴴ * A * (1 * B) * U := by simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = Uᴴ * A * (U * Uᴴ * B) * U := by rw [hU2]
      _ = (Uᴴ * A * U) * (Uᴴ * B * U) := by simp only [Matrix.mul_assoc]
  map_zero' := by simp only [Matrix.mul_zero, Matrix.zero_mul]
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU1]
  map_star' A := by
    simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]

/-- Functional calculus commutes with unitary conjugation (`Uᴴ * U = 1`, `U * Uᴴ = 1`). -/
theorem cfc_unitary_conj (U : Matrix m n 𝕜) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (f : ℝ → ℝ) {T : Matrix m m 𝕜} (hT : T.IsHermitian) :
    Uᴴ * cfc f T * U = cfc f (Uᴴ * T * U) :=
  (unitaryConjStarAlgHom U hU1 hU2).map_cfc f T (continuousOn_spectrum_matrix T f)
    (unitaryConjStarAlgHom U hU1 hU2).toLinearMap.continuous_of_finiteDimensional hT.isSelfAdjoint
    (isHermitian_conjTranspose_mul_mul U hT).isSelfAdjoint

/-- Unitary conjugation preserves the real spectrum. -/
theorem spectrum_unitary_conj (U : Matrix m n 𝕜) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (T : Matrix m m 𝕜) : spectrum ℝ (Uᴴ * T * U) = spectrum ℝ T := by
  refine (AlgHom.spectrum_apply_subset (unitaryConjStarAlgHom U hU1 hU2) T).antisymm ?_
  change spectrum ℝ T ⊆ spectrum ℝ (Uᴴ * T * U)
  have h := AlgHom.spectrum_apply_subset (unitaryConjStarAlgHom Uᴴ
    (by rwa [conjTranspose_conjTranspose]) (by rwa [conjTranspose_conjTranspose])) (Uᴴ * T * U)
  change spectrum ℝ (Uᴴᴴ * (Uᴴ * T * U) * Uᴴ) ⊆ _ at h
  simp only [conjTranspose_conjTranspose, ← Matrix.mul_assoc, hU2, Matrix.one_mul] at h
  simpa only [Matrix.mul_assoc, hU2, Matrix.mul_one] using h

private def fromBlocksProdAlgHom (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    (Matrix m m 𝕜 × Matrix n n 𝕜) →ₐ[ℝ] Matrix (m ⊕ n) (m ⊕ n) 𝕜 where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, fromBlocks_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
  map_zero' := by simp only [Prod.fst_zero, Prod.snd_zero, fromBlocks_zero]
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, fromBlocks_add, add_zero]
  commutes' r := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

/-- Functional calculus on a `2 × 2` block-diagonal Hermitian matrix acts blockwise. -/
theorem cfc_fromBlocks_diagonal (f : ℝ → ℝ) {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  let S := spectrum ℝ (fromBlocks A 0 0 B) ∪ (spectrum ℝ A ∪ spectrum ℝ B)
  have hS : S.Finite := (fromBlocks A 0 0 B).finite_real_spectrum.union
    (A.finite_real_spectrum.union B.finite_real_spectrum)
  let P := Lagrange.interpolate hS.toFinset id f
  have hp (r : ℝ) (hr : r ∈ S) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hS.mem_toFinset.mpr hr)
  have hbig : IsSelfAdjoint (fromBlocks A 0 0 B) := by
    change (fromBlocks A 0 0 B)ᴴ = fromBlocks A 0 0 B
    rw [fromBlocks_conjTranspose, hA.eq, hB.eq, conjTranspose_zero, conjTranspose_zero]
  rw [(cfc_congr fun r hr => (hp r (Or.inl hr)).symm).trans (cfc_polynomial P _ hbig),
    (cfc_congr fun r hr => (hp r (Or.inr (Or.inl hr))).symm).trans
      (cfc_polynomial P A hA.isSelfAdjoint),
    (cfc_congr fun r hr => (hp r (Or.inr (Or.inr hr))).symm).trans
      (cfc_polynomial P B hB.isSelfAdjoint)]
  change Polynomial.aeval (fromBlocksProdAlgHom (𝕜 := 𝕜) m n (A, B)) P =
    fromBlocksProdAlgHom (𝕜 := 𝕜) m n (Polynomial.aeval A P, Polynomial.aeval B P)
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_prod_apply]

end OrderAndSpectral

section DilationsAndReindex

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [RCLike 𝕜]

/-- For any rectangular contraction `A` (`Aᴴ * A ≤ 1`), its adjoint is also a contraction
(`A * Aᴴ ≤ 1`). -/
theorem mul_conjTranspose_le_one_of_conjTranspose_mul_le_one {A : Matrix m n 𝕜}
    (hA : Aᴴ * A ≤ 1) : A * Aᴴ ≤ 1 := by
  let _ : Invertible (1 : Matrix m m 𝕜) := invertibleOne
  let _ : Invertible (1 : Matrix n n 𝕜) := invertibleOne
  have hblock : (fromBlocks (1 : Matrix m m 𝕜) A Aᴴ (1 : Matrix n n 𝕜)).PosSemidef := by
    refine (PosDef.fromBlocks₁₁ A (1 : Matrix n n 𝕜)
      (PosDef.one : (1 : Matrix m m 𝕜).PosDef)).mpr ?_
    simpa only [inv_one, Matrix.mul_one] using Matrix.le_iff.mp hA
  have h2 := (PosDef.fromBlocks₂₂ (1 : Matrix m m 𝕜) A
    (PosDef.one : (1 : Matrix n n 𝕜).PosDef)).mp hblock
  simpa only [inv_one, Matrix.mul_one] using Matrix.le_iff.mpr h2

private lemma cfc_sqrt_eq_aeval {M : Matrix k k 𝕜} (hM : 0 ≤ M) {P : Polynomial ℝ}
    (hP : ∀ r ∈ spectrum ℝ M, P.eval r = Real.sqrt r) : CFC.sqrt M = Polynomial.aeval M P := by
  rw [CFC.sqrt_eq_real_sqrt M hM,
    cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero)]
  exact (cfc_congr fun r hr => (hP r hr).symm).trans
    (cfc_polynomial P M (IsSelfAdjoint.of_nonneg hM))

/-- Intertwining identity `A * CFC.sqrt (1 - Aᴴ * A) = CFC.sqrt (1 - A * Aᴴ) * A` for a
rectangular contraction `A`. -/
theorem conjTranspose_mul_cfc_sqrt_comm {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1) :
    A * CFC.sqrt (1 - Aᴴ * A) = CFC.sqrt (1 - A * Aᴴ) * A := by
  have hA' : A * Aᴴ ≤ 1 := mul_conjTranspose_le_one_of_conjTranspose_mul_le_one hA
  let S := spectrum ℝ (1 - A * Aᴴ) ∪ spectrum ℝ (1 - Aᴴ * A)
  have hS : S.Finite :=
    (1 - A * Aᴴ).finite_real_spectrum.union (1 - Aᴴ * A).finite_real_spectrum
  let P := Lagrange.interpolate hS.toFinset id Real.sqrt
  have hp (r : ℝ) (hr : r ∈ S) : P.eval r = Real.sqrt r :=
    Lagrange.eval_interpolate_at_node Real.sqrt (Set.injOn_id _) (hS.mem_toFinset.mpr hr)
  rw [cfc_sqrt_eq_aeval (sub_nonneg.mpr hA) fun r hr => hp r (Or.inr hr),
    cfc_sqrt_eq_aeval (sub_nonneg.mpr hA') fun r hr => hp r (Or.inl hr)]
  induction P using Polynomial.induction_on' with
  | add p q hp' hq' => simp only [map_add, Matrix.mul_add, Matrix.add_mul, hp', hq']
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : A * (1 - Aᴴ * A) = (1 - A * Aᴴ) * A := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      calc A * (1 - Aᴴ * A) ^ (k + 1)
          = (A * (1 - Aᴴ * A) ^ k) * (1 - Aᴴ * A) := by rw [pow_succ, Matrix.mul_assoc]
        _ = ((1 - A * Aᴴ) ^ k * A) * (1 - Aᴴ * A) := by rw [ih]
        _ = (1 - A * Aᴴ) ^ k * ((1 - A * Aᴴ) * A) := by rw [Matrix.mul_assoc, hstep]
        _ = (1 - A * Aᴴ) ^ (k + 1) * A := by rw [← Matrix.mul_assoc, ← pow_succ]

/-- The Halmos unitary dilation of a rectangular contraction `A` (`Aᴴ * A ≤ 1`):
`U = fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ)` satisfies
`Uᴴ * U = 1` and `U * Uᴴ = 1`. -/
theorem fromBlocks_dilation_unitary {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1) :
    (fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ))ᴴ *
        fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ) = 1 ∧
      fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ) *
        (fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ))ᴴ = 1 := by
  have hA' : A * Aᴴ ≤ 1 := mul_conjTranspose_le_one_of_conjTranspose_mul_le_one hA
  have hXh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - A * Aᴴ))).isHermitian
  have hYh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᴴ * A))).isHermitian
  have hXX := CFC.sqrt_mul_sqrt_self (1 - A * Aᴴ) (sub_nonneg.mpr hA')
  have hYY := CFC.sqrt_mul_sqrt_self (1 - Aᴴ * A) (sub_nonneg.mpr hA)
  have hcomm := conjTranspose_mul_cfc_sqrt_comm hA
  have hcommH : CFC.sqrt (1 - Aᴴ * A) * Aᴴ = Aᴴ * CFC.sqrt (1 - A * Aᴴ) := by
    simpa only [conjTranspose_mul, hXh.eq, hYh.eq] using congrArg conjTranspose hcomm
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_neg,
    conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hXh.eq, hYh.eq]
  rw [hYY, hXX, hcomm, hcommH]
  simp only [add_sub_cancel, add_neg_cancel, sub_add_cancel, fromBlocks_one, and_self]

omit [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k] in
/-- Young-type `2 × 2` block bound for the Gram matrix of `T ≥ 0` on the columns `A`, `X`:
for `0 < ε`, `fromBlocks (Aᴴ * T * A) (Aᴴ * T * X) (Xᴴ * T * A) (Xᴴ * T * X) ≤
  fromBlocks ((1 + ε) • (Aᴴ * T * A)) 0 0 ((1 + ε⁻¹) • (Xᴴ * T * X))`. -/
theorem fromBlocks_conj_le_smul_diagonal {T : Matrix m m 𝕜} (hT : 0 ≤ T) (A : Matrix m n 𝕜)
    (X : Matrix m k 𝕜) {ε : ℝ} (hε : 0 < ε) :
    fromBlocks (Aᴴ * T * A) (Aᴴ * T * X) (Xᴴ * T * A) (Xᴴ * T * X) ≤
      fromBlocks ((1 + ε) • (Aᴴ * T * A)) 0 0 ((1 + ε⁻¹) • (Xᴴ * T * X)) := by
  have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  let C := fromCols (Real.sqrt ε • A) (-((Real.sqrt ε)⁻¹ • X))
  have hblk (B : Matrix m n 𝕜) (D : Matrix m k 𝕜) : (fromCols B D)ᴴ * T * fromCols B D =
      fromBlocks (Bᴴ * T * B) (Bᴴ * T * D) (Dᴴ * T * B) (Dᴴ * T * D) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.mul_assoc, mul_fromCols,
      fromRows_mul_fromCols]
    simp only [Matrix.mul_assoc]
  have heq : fromBlocks ((1 + ε) • (Aᴴ * T * A)) 0 0 ((1 + ε⁻¹) • (Xᴴ * T * X)) =
      fromBlocks (Aᴴ * T * A) (Aᴴ * T * X) (Xᴴ * T * A) (Xᴴ * T * X) + Cᴴ * T * C := by
    simp only [C, hblk, fromBlocks_add, conjTranspose_neg, conjTranspose_smul, star_trivial,
      Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt hε.le, mul_inv_cancel₀ hs, inv_mul_cancel₀ hs, one_smul,
      ← mul_inv, add_smul, add_neg_cancel]
  rw [Matrix.le_iff, heq, add_sub_cancel_left]
  exact (Matrix.nonneg_iff_posSemidef.mp hT).conjTranspose_mul_mul_same C

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Reindexing both sides of a Hermitian matrix by the same equivalence preserves Hermiticity. -/
lemma isHermitian_reindex (e : m ≃ n) {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    (A.reindex e e).IsHermitian := by
  change (A.reindex e e)ᴴ = A.reindex e e
  rw [Matrix.reindex_apply, conjTranspose_submatrix, hA.eq]

omit [DecidableEq m] [DecidableEq n] in
/-- Reindexing distributes over matrix multiplication. -/
lemma reindex_mul (e : m ≃ n) (A B : Matrix m m 𝕜) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- Functional calculus commutes with matrix reindexing by an equivalence. -/
theorem cfc_reindex (e : m ≃ n) (f : ℝ → ℝ) {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    cfc f (A.reindex e e) = (cfc f A).reindex e e :=
  ((reindexStarAlgEquiv ℝ 𝕜 e).toStarAlgHom.map_cfc f A (continuousOn_spectrum_matrix A f)
    (reindexStarAlgEquiv ℝ 𝕜 e).toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
    hA.isSelfAdjoint (isHermitian_reindex e hA).isSelfAdjoint).symm

/-- Real spectrum is invariant under matrix reindexing by an equivalence. -/
theorem spectrum_reindex (e : m ≃ n) (A : Matrix m m 𝕜) :
    spectrum ℝ (A.reindex e e) = spectrum ℝ A :=
  AlgEquiv.spectrum_eq (reindexAlgEquiv ℝ 𝕜 e) A

/-- The real spectrum of the zero matrix is contained in `{0}`. -/
theorem spectrum_zero_subset : spectrum ℝ (0 : Matrix n n 𝕜) ⊆ {0} := by
  intro r hr
  by_contra hr0
  rw [spectrum.mem_iff, sub_zero] at hr
  exact hr ((isUnit_iff_ne_zero.mpr hr0).map (algebraMap ℝ (Matrix n n 𝕜)))

/-- Functional calculus of the zero matrix equals `f 0 • 1`. -/
theorem cfc_zero_matrix (f : ℝ → ℝ) :
    cfc f (0 : Matrix n n 𝕜) = f 0 • (1 : Matrix n n 𝕜) := by
  have hcongr : cfc f (0 : Matrix n n 𝕜) =
      cfc (fun r => Polynomial.eval r (Polynomial.C (f 0))) (0 : Matrix n n 𝕜) :=
    cfc_congr fun r hr => by
      have hr0 : r = 0 := spectrum_zero_subset hr
      rw [hr0, Polynomial.eval_C]
  rw [hcongr, cfc_polynomial (Polynomial.C (f 0)) (0 : Matrix n n 𝕜) isHermitian_zero.isSelfAdjoint]
  simp [Algebra.algebraMap_eq_smul_one]

omit [DecidableEq m] in
/-- The real spectrum of a block-diagonal family is contained in the union of block spectra. -/
theorem spectrum_blockDiagonal_subset (T : k → Matrix n n 𝕜) :
    spectrum ℝ (blockDiagonal T) ⊆ ⋃ i : k, spectrum ℝ (T i) := by
  intro μ hμ
  by_contra hnone
  simp only [Set.mem_iUnion, not_exists] at hnone
  have hu : ∀ i : k, IsUnit (algebraMap ℝ (Matrix n n 𝕜) μ - T i) := fun i => by
    have hi := hnone i
    rwa [spectrum.mem_iff, not_not] at hi
  let invs : k → Matrix n n 𝕜 := fun i => ↑(hu i).unit⁻¹
  have halg : algebraMap ℝ (Matrix (n × k) (n × k) 𝕜) μ - blockDiagonal T =
      blockDiagonal (fun i => algebraMap ℝ (Matrix n n 𝕜) μ - T i) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hj : j₁ = j₂ <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, blockDiagonal_apply, hj]
  have hmul_r : (algebraMap ℝ (Matrix (n × k) (n × k) 𝕜) μ - blockDiagonal T) *
      blockDiagonal invs = 1 := by
    rw [halg, ← blockDiagonal_mul]
    have hone : (fun i => (algebraMap ℝ (Matrix n n 𝕜) μ - T i) * invs i) = 1 :=
      funext fun i => (hu i).mul_val_inv
    rw [hone, blockDiagonal_one]
  have hmul_l : blockDiagonal invs *
      (algebraMap ℝ (Matrix (n × k) (n × k) 𝕜) μ - blockDiagonal T) = 1 := by
    rw [halg, ← blockDiagonal_mul]
    have hone : (fun i => invs i * (algebraMap ℝ (Matrix n n 𝕜) μ - T i)) = 1 :=
      funext fun i => (hu i).val_inv_mul
    rw [hone, blockDiagonal_one]
  exact hμ ⟨⟨_, blockDiagonal invs, hmul_r, hmul_l⟩, rfl⟩

/-- The real spectrum of `fromBlocks A 0 0 B` is contained in `spectrum ℝ A ∪ spectrum ℝ B`. -/
theorem spectrum_fromBlocks_diagonal_subset (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    spectrum ℝ (fromBlocks A 0 0 B) ⊆ spectrum ℝ A ∪ spectrum ℝ B := by
  intro μ hμ
  by_contra hnone
  simp only [Set.mem_union, not_or, spectrum.mem_iff, not_not] at hnone
  let uA : Matrix m m 𝕜 := ↑hnone.1.unit⁻¹
  let uB : Matrix n n 𝕜 := ↑hnone.2.unit⁻¹
  have halg : algebraMap ℝ (Matrix (m ⊕ n) (m ⊕ n) 𝕜) μ - fromBlocks A 0 0 B =
      fromBlocks (algebraMap ℝ (Matrix m m 𝕜) μ - A) 0 0
        (algebraMap ℝ (Matrix n n 𝕜) μ - B) := by
    ext x y; rcases x with i | i <;> rcases y with j | j <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  have hmul_r : (algebraMap ℝ (Matrix (m ⊕ n) (m ⊕ n) 𝕜) μ - fromBlocks A 0 0 B) *
      fromBlocks uA 0 0 uB = 1 := by
    simp only [uA, uB, halg, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, hnone.1.mul_val_inv, hnone.2.mul_val_inv, fromBlocks_one]
  have hmul_l : fromBlocks uA 0 0 uB *
      (algebraMap ℝ (Matrix (m ⊕ n) (m ⊕ n) 𝕜) μ - fromBlocks A 0 0 B) = 1 := by
    simp only [uA, uB, halg, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, hnone.1.val_inv_mul, hnone.2.val_inv_mul, fromBlocks_one]
  exact hμ ⟨⟨_, fromBlocks uA 0 0 uB, hmul_r, hmul_l⟩, rfl⟩

/-- Compression of `cfc` along an intertwining isometry: if `Vᴴ * V = 1` and `Q * V = V * N` for
Hermitian `Q` and `N`, then `Vᴴ * cfc f Q * V = cfc f N`. -/
theorem conjTranspose_mul_cfc_mul_of_mul_eq (f : ℝ → ℝ) {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1)
    {Q : Matrix m m 𝕜} {N : Matrix n n 𝕜} (hQ : Q.IsHermitian) (hN : N.IsHermitian)
    (hQV : Q * V = V * N) : Vᴴ * cfc f Q * V = cfc f N := by
  let S := spectrum ℝ Q ∪ spectrum ℝ N
  have hS : S.Finite := Q.finite_real_spectrum.union N.finite_real_spectrum
  let R := Lagrange.interpolate hS.toFinset id f
  have hR (r : ℝ) (hr : r ∈ S) : R.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hS.mem_toFinset.mpr hr)
  rw [(cfc_congr fun r hr => (hR r (Or.inl hr)).symm).trans (cfc_polynomial R Q hQ.isSelfAdjoint),
    (cfc_congr fun r hr => (hR r (Or.inr hr)).symm).trans (cfc_polynomial R N hN.isSelfAdjoint)]
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul]
    congr 1
    induction k with
    | zero => simpa only [pow_zero, Matrix.mul_one] using hV
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [Matrix.mul_assoc, hQV]

end DilationsAndReindex

end Cslib.ForMathlib.Matrix
