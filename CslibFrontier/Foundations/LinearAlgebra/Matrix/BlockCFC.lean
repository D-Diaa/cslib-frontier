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
* unitary/isometric conjugation, block-diagonal, and `fromBlocks` functional calculus compatibility,
* finite orthonormal column extension to unitary dilations, and
* matrix index-equivalence (`reindex`) compatibility for `cfc`, `spectrum`, and `≤`.
-/

public section

open _root_.Matrix Finset
open scoped BigOperators MatrixOrder ComplexOrder

namespace Cslib.ForMathlib.Matrix

section OrderAndSpectral

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [RCLike 𝕜]

/-- Every real function is continuous on the finite real spectrum of a matrix. -/
theorem continuousOn_spectrum_matrix (A : Matrix n n 𝕜) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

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

/-- Positive definiteness is upward-closed in the Loewner order. -/
theorem posDef_of_le {A B : Matrix n n 𝕜} (hA : A.PosDef) (hAB : A ≤ B) : B.PosDef := by
  let _ := Fintype.ofFinite n
  rw [posDef_iff_dotProduct_mulVec]
  have hBh : B.IsHermitian := by
    have hsub := (Matrix.le_iff.mp hAB).isHermitian
    have hadd := hsub.add hA.isHermitian
    rwa [sub_add_cancel] at hadd
  refine ⟨hBh, fun v hv => ?_⟩
  have hdiff := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff
  exact (hA.dotProduct_mulVec_pos hv).trans_le hdiff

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

/-- A block-diagonal family of positive semidefinite matrices over `[RCLike 𝕜]` is positive
semidefinite. -/
theorem posSemidef_blockDiagonal_rclike [DecidableEq k] (A : k → Matrix n n 𝕜)
    (hA : ∀ i, (A i).PosSemidef) : (blockDiagonal A).PosSemidef := by
  let _ := Fintype.ofFinite n
  let _ := Fintype.ofFinite k
  refine PosSemidef.of_re_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · change (blockDiagonal A)ᴴ = blockDiagonal A
    rw [blockDiagonal_conjTranspose]
    exact congrArg blockDiagonal (funext fun i => (hA i).isHermitian.eq)
  · have hmul : ∀ i x, (blockDiagonal A *ᵥ v) (x, i) = (A i *ᵥ fun y => v (y, i)) x := by
      intro i x
      simp only [mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [blockDiagonal_apply]
      · intro j _ hji
        simp [blockDiagonal_apply, hji.symm]
      · simp
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun i _ => ?_
    have hi := (hA i).re_dotProduct_nonneg (fun y => v (y, i))
    simpa only [dotProduct, Pi.star_apply, map_sum, hmul i] using hi

/-- A block-diagonal family of positive definite matrices over `[RCLike 𝕜]` is positive
definite. -/
theorem posDef_blockDiagonal_rclike [DecidableEq k] (T : k → Matrix n n 𝕜)
    (hT : ∀ i, (T i).PosDef) : (blockDiagonal T).PosDef := by
  let _ := Fintype.ofFinite n
  let _ := Fintype.ofFinite k
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨(blockDiagonal_conjTranspose T).trans (congrArg blockDiagonal
      (funext fun i => (hT i).isHermitian.eq)), fun v hv => ?_⟩
  have hex : ∃ i₀ : k, (fun r => v (r, i₀)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext fun ⟨r, i⟩ => congrFun (hall i) r)
  obtain ⟨i₀, hi₀⟩ := hex
  have hmul : ∀ i r, (blockDiagonal T *ᵥ v) (r, i) = (T i *ᵥ fun q => v (q, i)) r := by
    intro i r
    simp only [mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [blockDiagonal_apply]
    · intro j _ hji
      simp [blockDiagonal_apply, hji.symm]
    · simp
  have hdot : star v ⬝ᵥ (blockDiagonal T *ᵥ v) =
      ∑ i : k, star (fun r => v (r, i)) ⬝ᵥ (T i *ᵥ fun q => v (q, i)) := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, hmul]
    exact Finset.sum_comm
  rw [hdot]
  exact Finset.sum_pos' (fun i _ => (hT i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, (hT i₀).dotProduct_mulVec_pos hi₀⟩

omit [Finite m] [Finite n] in
/-- Reindexing preserves the Loewner order. -/
theorem reindex_le_reindex (e : m ≃ n) {A B : Matrix m m 𝕜} (hAB : A ≤ B) :
    A.reindex e e ≤ B.reindex e e := by
  rw [Matrix.le_iff] at hAB ⊢
  exact hAB.submatrix e.symm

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

private def isometryConjStarAlgHom (U : Matrix m n 𝕜) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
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
theorem cfc_isometry_conj (U : Matrix m n 𝕜) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (f : ℝ → ℝ) {T : Matrix m m 𝕜} (hT : T.IsHermitian) :
    Uᴴ * cfc f T * U = cfc f (Uᴴ * T * U) := by
  let φ := isometryConjStarAlgHom U hU1 hU2
  have hφ_cont : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have hUT : (Uᴴ * T * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hT
  exact φ.map_cfc f T (continuousOn_spectrum_matrix T f) hφ_cont hT.isSelfAdjoint
    hUT.isSelfAdjoint

/-- Unitary conjugation preserves the inclusion of real spectra. -/
theorem spectrum_isometry_conj (U : Matrix m n 𝕜) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (T : Matrix m m 𝕜) : spectrum ℝ (Uᴴ * T * U) ⊆ spectrum ℝ T :=
  AlgHom.spectrum_apply_subset (isometryConjStarAlgHom U hU1 hU2) T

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

private def blockDiagonalAlgHomRCLike (n ι 𝕜 : Type*) [Fintype n] [Fintype ι]
    [DecidableEq n] [DecidableEq ι] [RCLike 𝕜] :
    (ι → Matrix n n 𝕜) →ₐ[ℝ] Matrix (n × ι) (n × ι) 𝕜 where
  toRingHom := blockDiagonalRingHom n ι 𝕜
  commutes' z := by
    change blockDiagonal (fun _ : ι => algebraMap ℝ (Matrix n n 𝕜) z) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (blockDiagonal_smul z 1).trans (congrArg (z • ·) blockDiagonal_one)

/-- Functional calculus on a block-diagonal Hermitian family over `[RCLike 𝕜]` acts blockwise. -/
theorem cfc_blockDiagonal_rclike (f : ℝ → ℝ) (A : k → Matrix n n 𝕜)
    (hA : ∀ i, (A i).IsHermitian) :
    cfc f (blockDiagonal A) = blockDiagonal (fun i => cfc f (A i)) := by
  let S := spectrum ℝ (blockDiagonal A) ∪ ⋃ i, spectrum ℝ (A i)
  have hS : S.Finite := (blockDiagonal A).finite_real_spectrum.union
    (Set.finite_iUnion fun i => (A i).finite_real_spectrum)
  let P := Lagrange.interpolate hS.toFinset id f
  have hp (r : ℝ) (hr : r ∈ S) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hS.mem_toFinset.mpr hr)
  have hbig : IsSelfAdjoint (blockDiagonal A) :=
    (blockDiagonal_conjTranspose A).trans (congrArg blockDiagonal (funext hA))
  rw [(cfc_congr fun r hr => (hp r (Or.inl hr)).symm).trans (cfc_polynomial P _ hbig)]
  simp only [fun i => (cfc_congr fun r hr =>
    (hp r (Or.inr (Set.mem_iUnion.mpr ⟨i, hr⟩))).symm).trans
      (cfc_polynomial P (A i) (show IsSelfAdjoint (A i) from hA i))]
  change Polynomial.aeval (blockDiagonalAlgHomRCLike n k 𝕜 A) P =
    blockDiagonalAlgHomRCLike n k 𝕜 fun i => Polynomial.aeval (A i) P
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]

end OrderAndSpectral

section DilationsAndReindex

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [RCLike 𝕜]

omit [DecidableEq m] in
private theorem exists_orthonormalBasis_extension_cols (V₀ : Matrix m n 𝕜) (hV₀ : V₀ᴴ * V₀ = 1) :
    let r := Fintype.card m - Fintype.card n
    ∃ b : OrthonormalBasis (n ⊕ Fin r) 𝕜 (EuclideanSpace 𝕜 m),
      ∀ j : n, b (Sum.inl j) = WithLp.toLp 2 (fun i => V₀ i j) := by
  let cols : n → EuclideanSpace 𝕜 m := fun j => WithLp.toLp 2 (fun i => V₀ i j)
  have hcols : Orthonormal 𝕜 cols := by
    rw [orthonormal_iff_ite]
    intro j k
    have hjk := congrFun (congrFun hV₀ j) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hjk
    simp only [PiLp.inner_apply, RCLike.inner_apply, cols]
    simpa [mul_comm] using hjk
  have hcard : Fintype.card n ≤ Fintype.card m := by
    have := hcols.linearIndependent.fintype_card_le_finrank
    rwa [finrank_euclideanSpace] at this
  let r := Fintype.card m - Fintype.card n
  have hcard_sum : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) = Fintype.card (n ⊕ Fin r) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
    omega
  have hOr : Orthonormal 𝕜 ((Set.range (Sum.inl : n → n ⊕ Fin r)).domRestrict
      (Sum.elim cols 0)) := by
    refine ⟨fun x => ?_, fun x y hxy => ?_⟩
    · obtain ⟨j, hj⟩ := x.property
      have hx : ((Set.range Sum.inl).domRestrict (Sum.elim cols 0)) x = cols j := by
        simp [Set.domRestrict_apply, ← hj]
      exact hx ▸ hcols.1 j
    · obtain ⟨jx, hjx⟩ := x.property
      obtain ⟨jy, hjy⟩ := y.property
      have hne : jx ≠ jy := fun h => hxy (Subtype.ext (by rw [← hjx, ← hjy, h]))
      have hx : ((Set.range Sum.inl).domRestrict (Sum.elim cols 0)) x = cols jx := by
        simp [Set.domRestrict_apply, ← hjx]
      have hy : ((Set.range Sum.inl).domRestrict (Sum.elim cols 0)) y = cols jy := by
        simp [Set.domRestrict_apply, ← hjy]
      rw [hx, hy]
      exact hcols.2 hne
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard_sum hOr
  exact ⟨b, fun j => hb (Sum.inl j) (Set.mem_range_self j)⟩

/-- Any isometry `V₀ : Matrix m n 𝕜` (`V₀ᴴ * V₀ = 1`) extends by an isometric complement `W` to a
unitary block matrix `[V₀, W]`. -/
theorem exists_unitary_extension_isometry (V₀ : Matrix m n 𝕜) (hV₀ : V₀ᴴ * V₀ = 1) :
    ∃ (r : ℕ) (W : Matrix m (Fin r) 𝕜),
      Wᴴ * W = 1 ∧ V₀ᴴ * W = 0 ∧ Wᴴ * V₀ = 0 ∧ V₀ * V₀ᴴ + W * Wᴴ = 1 := by
  let r := Fintype.card m - Fintype.card n
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_extension_cols V₀ hV₀
  let cols : n → EuclideanSpace 𝕜 m := fun j => WithLp.toLp 2 (fun i => V₀ i j)
  let W : Matrix m (Fin r) 𝕜 := Matrix.of fun i k => b (Sum.inr k) i
  have hinner (x y : n ⊕ Fin r) : (∑ i : m, star (b x i) * b y i) = if x = y then 1 else 0 := by
    have h := orthonormal_iff_ite.mp b.orthonormal x y
    simp only [PiLp.inner_apply, RCLike.inner_apply] at h
    simpa [mul_comm] using h
  let U : Matrix m (n ⊕ Fin r) 𝕜 := Matrix.of fun i => Sum.elim (V₀ i) (W i)
  have hU_left : Uᴴ * U = 1 := by
    ext x y
    rcases x with j₁ | k₁ <;> rcases y with j₂ | k₂
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Sum.inl.injEq] using
        congrFun (congrFun hV₀ j₁) j₂
    · simpa [U, W, hb j₁, cols, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, reduceCtorEq] using hinner (Sum.inl j₁) (Sum.inr k₂)
    · simpa [U, W, hb j₂, cols, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, reduceCtorEq] using hinner (Sum.inr k₁) (Sum.inl j₂)
    · simpa [U, W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Sum.inr.injEq] using hinner (Sum.inr k₁) (Sum.inr k₂)
  have hcard : Fintype.card n ≤ Fintype.card m := by
    have := b.orthonormal.linearIndependent.fintype_card_le_finrank
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at this
    omega
  let e : m ≃ n ⊕ Fin r := Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  let U' : Matrix m m 𝕜 := U.submatrix id e
  have hU'_left : U'ᴴ * U' = 1 := by
    ext i₁ i₂
    simpa [U', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
      e.injective.eq_iff] using congrFun (congrFun hU_left (e i₁)) (e i₂)
  have hU'_right : U' * U'ᴴ = 1 := mul_eq_one_comm.mp hU'_left
  refine ⟨r, W, ?_, ?_, ?_, ?_⟩
  · ext k₁ k₂; simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Sum.inr.injEq] using congrFun (congrFun hU_left (Sum.inr k₁)) (Sum.inr k₂)
  · ext j k; simpa [U, W, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hU_left (Sum.inl j)) (Sum.inr k)
  · ext k j; simpa [U, W, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hU_left (Sum.inr k)) (Sum.inl j)
  · ext i₁ i₂
    have h := congrFun (congrFun hU'_right i₁) i₂
    simp only [U', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq] at h
    rw [Fintype.sum_equiv e (fun j => U i₁ (e j) * star (U i₂ (e j)))
      (fun z => U i₁ z * star (U i₂ z)) (fun _ => rfl)] at h
    simpa [U, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type] using h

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

/-- Intertwining identity `A * CFC.sqrt (1 - Aᴴ * A) = CFC.sqrt (1 - A * Aᴴ) * A` for a
rectangular contraction `A`. -/
theorem conjTranspose_mul_cfc_sqrt_comm {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1) :
    A * CFC.sqrt (1 - Aᴴ * A) = CFC.sqrt (1 - A * Aᴴ) * A := by
  have hA' : A * Aᴴ ≤ 1 := mul_conjTranspose_le_one_of_conjTranspose_mul_le_one hA
  have h2 : (1 - Aᴴ * A).IsHermitian :=
    isHermitian_one.sub (isHermitian_conjTranspose_mul_self A)
  have h1 : (1 - A * Aᴴ).IsHermitian :=
    isHermitian_one.sub (isHermitian_mul_conjTranspose_self A)
  let S := spectrum ℝ (1 - A * Aᴴ) ∪ spectrum ℝ (1 - Aᴴ * A)
  have hS : S.Finite :=
    (1 - A * Aᴴ).finite_real_spectrum.union (1 - Aᴴ * A).finite_real_spectrum
  let P := Lagrange.interpolate hS.toFinset id Real.sqrt
  have hp (r : ℝ) (hr : r ∈ S) : P.eval r = Real.sqrt r :=
    Lagrange.eval_interpolate_at_node Real.sqrt (Set.injOn_id _) (hS.mem_toFinset.mpr hr)
  have hsqrt_m : CFC.sqrt (1 - A * Aᴴ) = Polynomial.aeval (1 - A * Aᴴ) P := by
    rw [CFC.sqrt_eq_real_sqrt _ (Matrix.le_iff.mp hA').nonneg,
      cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero)]
    exact (cfc_congr fun r hr => (hp r (Or.inl hr)).symm).trans
      (cfc_polynomial P _ h1.isSelfAdjoint)
  have hsqrt_n : CFC.sqrt (1 - Aᴴ * A) = Polynomial.aeval (1 - Aᴴ * A) P := by
    rw [CFC.sqrt_eq_real_sqrt _ (Matrix.le_iff.mp hA).nonneg,
      cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero)]
    exact (cfc_congr fun r hr => (hp r (Or.inr hr)).symm).trans
      (cfc_polynomial P _ h2.isSelfAdjoint)
  rw [hsqrt_n, hsqrt_m]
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

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- A finite sum of Hermitian matrices is Hermitian. -/
lemma isHermitian_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix n n 𝕜}
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  change (∑ i ∈ s, f i)ᴴ = ∑ i ∈ s, f i
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => hf i hi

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

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Reindexing distributes over matrix addition. -/
lemma reindex_add (e : m ≃ n) (A B : Matrix m m 𝕜) :
    (A + B).reindex e e = A.reindex e e + B.reindex e e := rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Reindexing commutes with scalar multiplication. -/
lemma reindex_smul (e : m ≃ n) (c : ℝ) (A : Matrix m m 𝕜) :
    (c • A).reindex e e = c • A.reindex e e := rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Reindexing commutes with conjugate transpose. -/
lemma reindex_conjTranspose (e : m ≃ n) (A : Matrix m m 𝕜) :
    (Aᴴ).reindex e e = (A.reindex e e)ᴴ := rfl

omit [Fintype m] [Fintype n] in
/-- Reindexing sends `1` to `1`. -/
lemma reindex_one (e : m ≃ n) : (1 : Matrix m m 𝕜).reindex e e = 1 := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_one_equiv]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Reindexing commutes with finite sums. -/
lemma reindex_sum (e : m ≃ n) {ι : Type*} (s : Finset ι) (f : ι → Matrix m m 𝕜) :
    (∑ i ∈ s, f i).reindex e e = ∑ i ∈ s, (f i).reindex e e := by
  ext x y; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜] in
/-- Applying `reindex e.symm e.symm` cancels `reindex e e`. -/
lemma reindex_self_symm (e : m ≃ n) (A : Matrix m m 𝕜) :
    (A.reindex e e).reindex e.symm e.symm = A := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply]

private def reindexUnitary (e : m ≃ n) (𝕜 : Type*) [RCLike 𝕜] : Matrix m n 𝕜 :=
  Matrix.of fun i j => if e i = j then 1 else 0

omit [Fintype n] [DecidableEq m] in
private lemma reindexUnitary_conjTranspose_mul_self (e : m ≃ n) :
    (reindexUnitary e 𝕜)ᴴ * reindexUnitary e 𝕜 = 1 := by
  ext j₁ j₂
  simp only [reindexUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm j₁)]
  · simp
  · intro i _ hi
    have : e i ≠ j₁ := fun h => hi (e.symm_apply_eq.mpr h.symm).symm
    simp [this]
  · simp

omit [Fintype m] in
private lemma reindexUnitary_mul_conjTranspose_self (e : m ≃ n) :
    reindexUnitary e 𝕜 * (reindexUnitary e 𝕜)ᴴ = 1 := by
  ext i₁ i₂
  simp only [reindexUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e i₁)]
  · simp [e.injective.eq_iff, eq_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

omit [Fintype n] [DecidableEq m] in
private lemma reindexUnitary_conj_eq (e : m ≃ n) (A : Matrix m m 𝕜) :
    (reindexUnitary e 𝕜)ᴴ * A * reindexUnitary e 𝕜 = A.reindex e e := by
  ext j₁ j₂
  simp only [reindexUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (e.symm j₂)]
  · rw [Finset.sum_eq_single (e.symm j₁)]
    · simp
    · intro i _ hi
      have : e i ≠ j₁ := fun h => hi (e.symm_apply_eq.mpr h.symm).symm
      simp [this]
    · simp
  · intro i _ hi
    have : e i ≠ j₂ := fun h => hi (e.symm_apply_eq.mpr h.symm).symm
    simp [this]
  · simp

/-- Functional calculus commutes with matrix reindexing by an equivalence. -/
theorem cfc_reindex (e : m ≃ n) (f : ℝ → ℝ) {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    cfc f (A.reindex e e) = (cfc f A).reindex e e := by
  rw [← reindexUnitary_conj_eq (𝕜 := 𝕜) e A, ← reindexUnitary_conj_eq (𝕜 := 𝕜) e (cfc f A)]
  exact (cfc_isometry_conj (reindexUnitary e 𝕜)
    (reindexUnitary_conjTranspose_mul_self e)
    (reindexUnitary_mul_conjTranspose_self e) f hA).symm

/-- Real spectrum is invariant under matrix reindexing by an equivalence. -/
theorem spectrum_reindex (e : m ≃ n) (A : Matrix m m 𝕜) :
    spectrum ℝ (A.reindex e e) = spectrum ℝ A := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← reindexUnitary_conj_eq (𝕜 := 𝕜) e A]
    exact spectrum_isometry_conj (reindexUnitary e 𝕜)
      (reindexUnitary_conjTranspose_mul_self e) (reindexUnitary_mul_conjTranspose_self e) A
  · conv_lhs => rw [← reindex_self_symm e A]
    rw [← reindexUnitary_conj_eq (𝕜 := 𝕜) e.symm (A.reindex e e)]
    exact spectrum_isometry_conj (reindexUnitary e.symm 𝕜)
      (reindexUnitary_conjTranspose_mul_self e.symm)
      (reindexUnitary_mul_conjTranspose_self e.symm) (A.reindex e e)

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

/-- Projection compression equality `P * cfc f Q * P = P * cfc f M * P` when `P * Q = M` and
`P * M = M * P = M`. -/
theorem cfc_proj_comm_eq (f : ℝ → ℝ) {P M Q : Matrix n n 𝕜}
    (hM : M.IsHermitian) (hQ : Q.IsHermitian) (hPM : P * M = M) (hMP : M * P = M)
    (hPQ : P * Q = M) : P * cfc f Q * P = P * cfc f M * P := by
  let S := spectrum ℝ Q ∪ spectrum ℝ M
  have hS : S.Finite := Q.finite_real_spectrum.union M.finite_real_spectrum
  let R := Lagrange.interpolate hS.toFinset id f
  have hR (r : ℝ) (hr : r ∈ S) : R.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hS.mem_toFinset.mpr hr)
  rw [(cfc_congr fun r hr => (hR r (Or.inl hr)).symm).trans (cfc_polynomial R Q hQ.isSelfAdjoint),
    (cfc_congr fun r hr => (hR r (Or.inr hr)).symm).trans (cfc_polynomial R M hM.isSelfAdjoint)]
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.mul_add, Matrix.add_mul]
    rw [hp, hq]
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul]
    congr 1
    induction k with
    | zero => simp only [pow_zero]
    | succ k ih =>
      calc P * Q ^ (k + 1) * P
          = P * (Q * Q ^ k) * P := by rw [pow_succ']
        _ = (P * Q) * (Q ^ k * P) := by simp only [Matrix.mul_assoc]
        _ = M * (Q ^ k * P) := by rw [hPQ]
        _ = (M * P) * (Q ^ k * P) := by rw [hMP]
        _ = M * (P * Q ^ k * P) := by simp only [Matrix.mul_assoc]
        _ = M * (P * M ^ k * P) := by rw [ih]
        _ = (M * P) * (M ^ k * P) := by simp only [Matrix.mul_assoc]
        _ = (P * M) * (M ^ k * P) := by rw [hMP, hPM]
        _ = P * (M * M ^ k) * P := by simp only [Matrix.mul_assoc]
        _ = P * M ^ (k + 1) * P := by rw [← pow_succ']

/-- Compression error `cfc f M - P * cfc f M * P = f 0 • (1 - P)` when `P * P = P` and
`P * M = M * P = M`. -/
theorem cfc_proj_sub_eq (f : ℝ → ℝ) {P M : Matrix n n 𝕜} (hPP : P * P = P)
    (hM : M.IsHermitian) (hPM : P * M = M) (hMP : M * P = M) :
    cfc f M - P * cfc f M * P = f 0 • (1 - P) := by
  let S := spectrum ℝ M ∪ {0}
  have hS : S.Finite := M.finite_real_spectrum.union (Set.finite_singleton 0)
  let R := Lagrange.interpolate hS.toFinset id f
  have hR (r : ℝ) (hr : r ∈ S) : R.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hS.mem_toFinset.mpr hr)
  rw [(cfc_congr fun r hr => (hR r (Or.inl hr)).symm).trans (cfc_polynomial R M hM.isSelfAdjoint),
    ← hR 0 (Or.inr rfl)]
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, Matrix.mul_add, Matrix.add_mul, add_smul]
    rw [← hp, ← hq]
    abel
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, ← smul_sub, Polynomial.eval_monomial]
    cases k with
    | zero => simp [hPP]
    | succ k =>
      have hpow : P * M ^ (k + 1) * P = M ^ (k + 1) := by
        induction k with
        | zero => simp [hPM, hMP]
        | succ k ih =>
          calc P * M ^ (k + 2) * P
              = (P * M ^ (k + 1)) * (M * P) := by simp only [pow_succ, Matrix.mul_assoc]
            _ = (P * M ^ (k + 1) * P) * M := by simp only [Matrix.mul_assoc, hMP, hPM]
            _ = M ^ (k + 1) * M := by rw [ih]
            _ = M ^ (k + 2) := by rw [← pow_succ]
      simp [hpow]

end DilationsAndReindex

end Cslib.ForMathlib.Matrix
