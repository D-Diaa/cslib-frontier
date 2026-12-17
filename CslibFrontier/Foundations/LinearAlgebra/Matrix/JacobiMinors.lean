/-
Copyright (c) 2026 Diaa Abuelroos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa Abuelroos
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Hom.PowersetCard

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jacobi Complementary-Minor, Sylvester, and Dodgson Condensation Identities

Purely algebraic, `Real`-free and `Complex`-free theory of Jacobi's complementary-minor
identities, adjugate minor formulas, Sylvester's determinant identity, the general Desnanot–Jacobi
identity, and Dodgson condensation over arbitrary commutative rings and fields ([HornJohnson2013],
[BrualdiSchneider1983]).

## Main definitions

* `Cslib.ForMathlib.Matrix.sylvesterMinorMatrix`: for a block matrix
  `M : Matrix (α ⊕ β) (α ⊕ β) R`, the `β × β` matrix of bordered `(α ⊕ Unit)` minors around
  `M.toBlocks₁₁`.

## Main results

* `Cslib.ForMathlib.Matrix.det_toBlocks₁₁_mul_det_of_mul_eq_smul`,
  `Cslib.ForMathlib.Matrix.det_toBlocks₁₁_adjugate`,
  `Cslib.ForMathlib.Matrix.det_toBlocks₁₁_inv`: block Jacobi complementary-minor identities for
  scalar-product pairs, adjugates, and inverses.
* `Cslib.ForMathlib.Matrix.det_submatrix_mul_eq_smul_compl`,
  `Cslib.ForMathlib.Matrix.det_submatrix_inv_mul_det`,
  `Cslib.ForMathlib.Matrix.det_submatrix_inv`,
  `Cslib.ForMathlib.Matrix.det_submatrix_adjugate`: `Equiv`-partitioned Jacobi complementary-minor
  identities on arbitrary finite index types without order hypotheses.
* `Cslib.ForMathlib.Matrix.powersetCard_sign_eq_neg_one_pow`,
  `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_inv`,
  `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_adjugate`,
  `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_inv_fin`,
  `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_adjugate_fin`: ordered `Finset` Jacobi
  complementary-minor identities with explicit `Set.powersetCard.sign` and index-sum signs.
* `Cslib.ForMathlib.Matrix.det_sylvesterMinorMatrix`,
  `Cslib.ForMathlib.Matrix.det_sylvesterMinorMatrix_fin_two`: Sylvester's determinant identity over
  arbitrary commutative rings.
* `Cslib.ForMathlib.Matrix.desnanot_jacobi_succAbove`,
  `Cslib.ForMathlib.Matrix.dodgson_condensation`: general Desnanot–Jacobi identity for any two
  deleted rows and columns and Dodgson's contiguous-minor condensation identity.

## References

* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][HornJohnson2013]
* [R. A. Brualdi and H. Schneider, *Determinantal identities: Gauss, Schur, Cauchy, Sylvester,
  Kronecker, Jacobi, Binet, Laplace, Muir, and Cayley*][BrualdiSchneider1983]
-/

assert_not_exists Real
assert_not_exists Complex

public section

open Equiv Equiv.Perm Finset _root_.Matrix
open scoped BigOperators

namespace Cslib.ForMathlib.Matrix

/-! ### 1. Block Jacobi complementary-minor identities -/

section BlockJacobi

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]

/-- Block Jacobi identity for a scalar-product pair `B * C = d • 1`:
`(toBlocks₁₁ B).det * C.det = d ^ Fintype.card α * (toBlocks₂₂ C).det`. -/
theorem det_toBlocks₁₁_mul_det_of_mul_eq_smul {B C : Matrix (α ⊕ β) (α ⊕ β) R} {d : R}
    (hBC : B * C = d • 1) :
    (Matrix.toBlocks₁₁ B).det * C.det =
      d ^ Fintype.card α * (Matrix.toBlocks₂₂ C).det := by
  let B₁₁ := Matrix.toBlocks₁₁ B
  let B₁₂ := Matrix.toBlocks₁₂ B
  let C₁₁ := Matrix.toBlocks₁₁ C
  let C₁₂ := Matrix.toBlocks₁₂ C
  let C₂₁ := Matrix.toBlocks₂₁ C
  let C₂₂ := Matrix.toBlocks₂₂ C
  have hmul :
      Matrix.fromBlocks B₁₁ B₁₂ 0 (1 : Matrix β β R) * C =
        Matrix.fromBlocks (d • (1 : Matrix α α R)) 0 C₂₁ C₂₂ := by
    have hBC' :
        Matrix.fromBlocks B₁₁ B₁₂ (Matrix.toBlocks₂₁ B) (Matrix.toBlocks₂₂ B) *
          Matrix.fromBlocks C₁₁ C₁₂ C₂₁ C₂₂ =
        Matrix.fromBlocks (d • (1 : Matrix α α R)) 0 0 (d • (1 : Matrix β β R)) := by
      rw [Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_toBlocks C, hBC,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]
    rw [Matrix.fromBlocks_multiply] at hBC'
    rcases Matrix.fromBlocks_inj.mp hBC' with ⟨h11, h12, _, _⟩
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks C]
    rw [Matrix.fromBlocks_multiply, h11, h12]
    simp [C₂₁, C₂₂]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  exact hdet

/-- Dual block Jacobi identity on the bottom-right block for `B * C = d • 1`:
`(toBlocks₂₂ B).det * C.det = d ^ Fintype.card β * (toBlocks₁₁ C).det`. -/
theorem det_toBlocks₂₂_mul_det_of_mul_eq_smul {B C : Matrix (α ⊕ β) (α ⊕ β) R} {d : R}
    (hBC : B * C = d • 1) :
    (Matrix.toBlocks₂₂ B).det * C.det =
      d ^ Fintype.card β * (Matrix.toBlocks₁₁ C).det := by
  let e : β ⊕ α ≃ α ⊕ β := Equiv.sumComm β α
  have hBC' : B.submatrix e e * C.submatrix e e = d • 1 := by
    rw [Matrix.submatrix_mul_equiv, hBC]
    ext x y
    simp [Matrix.one_apply]
  have h := det_toBlocks₁₁_mul_det_of_mul_eq_smul hBC'
  rwa [Matrix.det_submatrix_equiv_self] at h

/-- Block Jacobi identity for `B * C = 1`: `(toBlocks₁₁ B).det * C.det = (toBlocks₂₂ C).det`. -/
theorem det_toBlocks₁₁_mul_det_eq_det_toBlocks₂₂ {B C : Matrix (α ⊕ β) (α ⊕ β) R}
    (hBC : B * C = 1) :
    (Matrix.toBlocks₁₁ B).det * C.det = (Matrix.toBlocks₂₂ C).det := by
  simpa using det_toBlocks₁₁_mul_det_of_mul_eq_smul (d := (1 : R)) (by simpa using hBC)

/-- Block Jacobi identity for an inverse matrix over a commutative ring with unit determinant. -/
theorem det_toBlocks₁₁_inv_mul_det {A : Matrix (α ⊕ β) (α ⊕ β) R} (hA : IsUnit A.det) :
    (Matrix.toBlocks₁₁ A⁻¹).det * A.det = (Matrix.toBlocks₂₂ A).det :=
  det_toBlocks₁₁_mul_det_eq_det_toBlocks₂₂ (Matrix.nonsing_inv_mul A hA)

/-- Block Jacobi identity for an inverse matrix over a field. -/
theorem det_toBlocks₁₁_inv {K : Type*} [Field K] {A : Matrix (α ⊕ β) (α ⊕ β) K}
    (hA : A.det ≠ 0) :
    (Matrix.toBlocks₁₁ A⁻¹).det = A.det⁻¹ * (Matrix.toBlocks₂₂ A).det := by
  have h := det_toBlocks₁₁_inv_mul_det (isUnit_iff_ne_zero.mpr hA)
  calc
    (Matrix.toBlocks₁₁ A⁻¹).det = ((Matrix.toBlocks₁₁ A⁻¹).det * A.det) * A.det⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hA, mul_one]
    _ = A.det⁻¹ * (Matrix.toBlocks₂₂ A).det := by rw [h, mul_comm]

end BlockJacobi

/-! ### 2. `Equiv`-partitioned Jacobi identities -/

section EquivJacobi

variable {ι α β R : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [CommRing R]

private theorem det_submatrix_equiv_split (e₁ e₂ : α ⊕ β ≃ ι) (A : Matrix ι ι R) :
    (A.submatrix e₂ e₁).det = (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * A.det := by
  have hrew : A.submatrix e₂ e₁ = (A.submatrix (e₁.symm.trans e₂) id).submatrix e₁ e₁ := by
    ext x y
    simp
  have hsign : Equiv.Perm.sign (e₁.symm.trans e₂) = Equiv.Perm.sign (e₂.symm.trans e₁) := by
    rw [← Equiv.Perm.sign_inv]
    rfl
  rw [hrew, Matrix.det_submatrix_equiv_self, Matrix.det_permute, hsign]

/-- `Equiv`-partitioned Jacobi complementary-minor identity for `B * A = d • 1` on an arbitrary
finite index type `ι`. -/
theorem det_submatrix_mul_eq_smul_compl (e₁ e₂ : α ⊕ β ≃ ι) {B A : Matrix ι ι R} {d : R}
    (hBA : B * A = d • 1) :
    (B.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det * A.det =
      (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * d ^ Fintype.card α *
        (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
  have hmul : B.submatrix e₁ e₂ * A.submatrix e₂ e₁ = d • 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ e₂.bijective, hBA]
    ext x y
    simp [Matrix.one_apply]
  have hblock := det_toBlocks₁₁_mul_det_of_mul_eq_smul hmul
  rw [det_submatrix_equiv_split] at hblock
  have hs : ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R) *
      ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hmul_s := congrArg (fun x => ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R) * x) hblock
  calc
    (B.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det * A.det =
        (((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R) *
          ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R)) *
          ((B.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det * A.det) := by rw [hs, one_mul]
    _ = ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R) *
          ((Matrix.toBlocks₁₁ (B.submatrix e₁ e₂)).det *
            ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * A.det)) := by
        change _ = _ * ((B.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det * (_ * A.det))
        ring
    _ = (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * d ^ Fintype.card α *
          (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
        rw [hmul_s]
        change _ * (d ^ Fintype.card α * (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det) = _
        ring

/-- `Equiv`-partitioned Jacobi complementary-minor identity for `A⁻¹` over a commutative ring with
unit determinant. -/
theorem det_submatrix_inv_mul_det (e₁ e₂ : α ⊕ β ≃ ι) {A : Matrix ι ι R} (hA : IsUnit A.det) :
    (A⁻¹.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det * A.det =
      (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) *
        (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
  simpa using det_submatrix_mul_eq_smul_compl e₁ e₂ (d := (1 : R))
    (by simpa using Matrix.nonsing_inv_mul A hA)

/-- `Equiv`-partitioned Jacobi complementary-minor identity for `A⁻¹` over a field. -/
theorem det_submatrix_inv {K : Type*} [Field K] (e₁ e₂ : α ⊕ β ≃ ι) {A : Matrix ι ι K}
    (hA : A.det ≠ 0) :
    (A⁻¹.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det =
      (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * A.det⁻¹ *
        (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
  have h := det_submatrix_inv_mul_det e₁ e₂ (isUnit_iff_ne_zero.mpr hA)
  calc
    (A⁻¹.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det =
        ((A⁻¹.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det * A.det) * A.det⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hA, mul_one]
    _ = (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * A.det⁻¹ *
          (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
      rw [h]
      ring

/-- `Equiv`-partitioned Jacobi complementary-minor identity for the adjugate matrix over any
commutative ring when `α` is nonempty. -/
theorem det_submatrix_adjugate [Nonempty α] (e₁ e₂ : α ⊕ β ≃ ι) (A : Matrix ι ι R) :
    (A.adjugate.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det =
      (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * A.det ^ (Fintype.card α - 1) *
        (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
  let U : Matrix ι ι (MvPolynomial (ι × ι) ℤ) := Matrix.mvPolynomialX ι ι ℤ
  have hU :
      (U.adjugate.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det =
        (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * U.det ^ (Fintype.card α - 1) *
          (U.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
    have hmul := det_submatrix_mul_eq_smul_compl e₁ e₂ (Matrix.adjugate_mul U)
    have hcard : Fintype.card α - 1 + 1 = Fintype.card α :=
      Nat.sub_add_cancel Fintype.card_pos
    apply mul_right_cancel₀ (Matrix.det_mvPolynomialX_ne_zero ι ℤ)
    have hpow : U.det ^ Fintype.card α = U.det ^ (Fintype.card α - 1) * U.det := by
      conv_lhs => rw [← hcard, pow_succ]
    rw [hmul, hpow]
    ring
  let φ : MvPolynomial (ι × ι) ℤ →ₐ[ℤ] R := MvPolynomial.aeval fun p : ι × ι => A p.1 p.2
  have hφ := congrArg φ hU
  have hUA : φ.mapMatrix U = A := Matrix.mvPolynomialX_mapMatrix_aeval ℤ A
  have hUadj : φ.mapMatrix U.adjugate = A.adjugate := by
    rw [AlgHom.map_adjugate (R := ℤ), hUA]
  simp only [map_mul, map_pow, map_intCast, AlgHom.map_det] at hφ
  rw [show φ.mapMatrix (U.adjugate.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)) =
      A.adjugate.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl) from by rw [← hUadj]; rfl,
    show φ.mapMatrix U = A from hUA,
    show φ.mapMatrix (U.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)) =
      A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr) from by rw [← hUA]; rfl] at hφ
  exact hφ

/-- Principal `Equiv`-partitioned Jacobi complementary-minor identity for `A⁻¹` over a field. -/
theorem det_submatrix_inv_self {K : Type*} [Field K] (e : α ⊕ β ≃ ι) {A : Matrix ι ι K}
    (hA : A.det ≠ 0) :
    (A⁻¹.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det =
      A.det⁻¹ * (A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  simpa using det_submatrix_inv e e hA

/-- Principal `Equiv`-partitioned Jacobi complementary-minor identity for `A.adjugate`. -/
theorem det_submatrix_adjugate_self [Nonempty α] (e : α ⊕ β ≃ ι) (A : Matrix ι ι R) :
    (A.adjugate.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det =
      A.det ^ (Fintype.card α - 1) * (A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  simpa using det_submatrix_adjugate e e A

/-- Block Jacobi identity for the adjugate matrix over any commutative ring when the selected block
is nonempty: `(toBlocks₁₁ A.adjugate).det = A.det ^ (Fintype.card α - 1) * (toBlocks₂₂ A).det`. -/
theorem det_toBlocks₁₁_adjugate [Nonempty α] (A : Matrix (α ⊕ β) (α ⊕ β) R) :
    (Matrix.toBlocks₁₁ A.adjugate).det =
      A.det ^ (Fintype.card α - 1) * (Matrix.toBlocks₂₂ A).det := by
  change (A.adjugate.submatrix (Equiv.refl (α ⊕ β) ∘ Sum.inl)
      (Equiv.refl (α ⊕ β) ∘ Sum.inl)).det =
    A.det ^ (Fintype.card α - 1) *
      (A.submatrix (Equiv.refl (α ⊕ β) ∘ Sum.inr) (Equiv.refl (α ⊕ β) ∘ Sum.inr)).det
  exact det_submatrix_adjugate_self (Equiv.refl (α ⊕ β)) A

end EquivJacobi

/-! ### 3. Ordered `Finset` Jacobi complementary-minor identities -/

section FinsetJacobi

private def shuffleEquiv {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset ι) :
    Fin S.card ⊕ Fin Sᶜ.card ≃ ι where
  toFun := Sum.elim (S.orderEmbOfFin rfl) (Sᶜ.orderEmbOfFin rfl)
  invFun i :=
    if h : i ∈ S then Sum.inl ((S.orderIsoOfFin rfl).symm ⟨i, h⟩)
    else Sum.inr ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr h⟩)
  left_inv x := by
    rcases x with a | b
    · have hmem : S.orderEmbOfFin rfl a ∈ S := Finset.orderEmbOfFin_mem S rfl a
      simp only [Sum.elim_inl, hmem, ↓reduceDIte]
      exact congrArg Sum.inl ((S.orderIsoOfFin rfl).symm_apply_apply a)
    · have hmem : Sᶜ.orderEmbOfFin rfl b ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ rfl b
      have hnmem : Sᶜ.orderEmbOfFin rfl b ∉ S := Finset.mem_compl.mp hmem
      simp only [Sum.elim_inr, hnmem, ↓reduceDIte]
      exact congrArg Sum.inr ((Sᶜ.orderIsoOfFin rfl).symm_apply_apply b)
  right_inv i := by
    by_cases h : i ∈ S
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, h⟩)
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      exact congrArg Subtype.val
        ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, Finset.mem_compl.mpr h⟩)

private theorem card_lt_compl_orderEmbOfFin {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset ι) (a : Fin S.card) :
    (Finset.univ.filter fun b : Fin Sᶜ.card =>
        Sᶜ.orderEmbOfFin rfl b < S.orderEmbOfFin rfl a).card + a.val =
      (Finset.univ.filter (· < S.orderEmbOfFin rfl a)).card := by
  let x := S.orderEmbOfFin rfl a
  have hcard (T : Finset ι) : (Finset.univ.filter fun b : Fin T.card =>
      T.orderEmbOfFin rfl b < x).card = ((Finset.univ.filter (· < x)).filter (· ∈ T)).card := by
    refine Finset.card_bij (fun b _ => T.orderEmbOfFin rfl b)
      (fun b hb => Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩,
          Finset.orderEmbOfFin_mem T rfl b⟩)
      (fun _ _ _ _ h => (T.orderEmbOfFin rfl).injective h) fun y hy => ?_
    obtain ⟨b, rfl⟩ : y ∈ Set.range (T.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact (Finset.mem_filter.mp hy).2
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp
      (Finset.mem_filter.mp hy).1).2⟩, rfl⟩
  rw [show (Finset.univ.filter fun b : Fin Sᶜ.card => Sᶜ.orderEmbOfFin rfl b < x).card =
      ((Finset.univ.filter (· < x)).filter (· ∉ S)).card from by simpa using hcard Sᶜ,
    ← show ((Finset.univ.filter (· < x)).filter (· ∈ S)).card = a.val from by
      rw [← hcard S, show (Finset.univ.filter fun b : Fin S.card =>
        S.orderEmbOfFin rfl b < x) = Finset.Iio a from Finset.ext fun b => by simp [x],
        Fin.card_Iio], add_comm]
  exact (Finset.univ.filter (· < x)).card_filter_add_card_filter_not (· ∈ S)

private theorem permOfDisjoint_compl_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset ι) :
    let d : Disjoint S Sᶜ := disjoint_compl_right
    let hkm : S.card + Sᶜ.card = Fintype.card ι := by
      rw [Finset.card_add_card_compl]
    let eU := (Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ
    ∀ x : Fin (S.card + Sᶜ.card),
      (eU (finCongr hkm
        (Set.powersetCard.permOfDisjoint (s := ⟨S, rfl⟩) (t := ⟨Sᶜ, rfl⟩) d x)) : ι) =
        shuffleEquiv S (finSumFinEquiv.symm x) := by
  intro d hkm eU x
  let u : Set.powersetCard ι (S.card + Sᶜ.card) :=
    Set.powersetCard.disjUnion (s := ⟨S, rfl⟩) (t := ⟨Sᶜ, rfl⟩) d
  have hcast : ∀ y : Fin (S.card + Sᶜ.card),
      ((Set.powersetCard.orderIsoOfFin u y : u.val) : ι) = eU (finCongr hkm y) := by
    let f : Fin (S.card + Sᶜ.card) → ι := fun y => (Set.powersetCard.orderIsoOfFin u y : ι)
    let g : Fin (S.card + Sᶜ.card) → ι := fun y => eU (finCongr hkm y)
    have hf : f = (Finset.univ : Finset ι).orderEmbOfFin hkm.symm :=
      Finset.orderEmbOfFin_unique hkm.symm
        (fun _ => Finset.mem_univ _)
        (fun a b hab => (Set.powersetCard.orderIsoOfFin u).strictMono hab)
    have hg : g = (Finset.univ : Finset ι).orderEmbOfFin hkm.symm :=
      Finset.orderEmbOfFin_unique hkm.symm
        (fun _ => Finset.mem_univ _)
        (fun a b hab => eU.strictMono (by
          change (Fin.cast hkm a).val < (Fin.cast hkm b).val; exact hab))
    intro y
    exact congrFun (hf.trans hg.symm) y
  rw [← hcast]
  dsimp only [Set.powersetCard.permOfDisjoint, Equiv.trans_apply]
  change ((Set.powersetCard.orderIsoOfFin u
    ((Set.powersetCard.orderIsoOfFin u).symm _)).val : ι) = _
  rw [OrderIso.apply_symm_apply]
  rcases finSumFinEquiv.symm x with a | b <;> rfl

/-- Explicit inversion-sum formula for `Set.powersetCard.sign` over any finite linear order `ι`. -/
theorem powersetCard_sign_eq_neg_one_pow {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
    (s : Set.powersetCard ι k) :
    Set.powersetCard.sign s =
      (-1 : ℤˣ) ^ ((∑ i ∈ s.val, (Finset.univ.filter (· < i)).card) + ∑ a : Fin k, a.val) := by
  rcases s with ⟨S, rfl⟩
  have hSmem : S ∈ Set.powersetCard ι S.card := by simp
  have hScmem : Sᶜ ∈ Set.powersetCard ι Sᶜ.card := by simp
  let σ := Set.powersetCard.permOfDisjoint (s := ⟨S, hSmem⟩) (t := ⟨Sᶜ, hScmem⟩)
    disjoint_compl_right
  have hkm : S.card + Sᶜ.card = Fintype.card ι := by rw [Finset.card_add_card_compl]
  have hlt_iff (x y : Fin (S.card + Sᶜ.card)) :
      σ x < σ y ↔ shuffleEquiv S (finSumFinEquiv.symm x) <
        shuffleEquiv S (finSumFinEquiv.symm y) := by
    rw [← permOfDisjoint_compl_apply S x, ← permOfDisjoint_compl_apply S y,
      Subtype.coe_lt_coe, ((Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ).lt_iff_lt]
    simp [σ, finCongr_apply]
  rw [Set.powersetCard.sign_eq_permOfDisjoint_sign hkm ⟨S, hSmem⟩ ⟨Sᶜ, hScmem⟩
      disjoint_compl_right, Equiv.Perm.sign_eq_prod_prod_Ioi, Fin.prod_univ_add]
  have hright : ∏ b : Fin Sᶜ.card, ∏ y ∈ Finset.Ioi (Fin.natAdd S.card b),
      (if σ (Fin.natAdd S.card b) < σ y then (1 : ℤˣ) else -1) = 1 :=
    Finset.prod_eq_one fun b _ => Finset.prod_eq_one fun y hy => by
      have hlt : S.card + b.val < y.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hy)
      rw [show y = Fin.natAdd S.card ⟨y.val - S.card, by omega⟩ from
        Fin.ext (Nat.add_sub_cancel' (by omega)).symm]
      simp only [hlt_iff, finSumFinEquiv_symm_apply_natAdd, shuffleEquiv, Equiv.coe_fn_mk,
        Sum.elim_inr, OrderEmbedding.lt_iff_lt]
      simp [show b < ⟨y.val - S.card, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)]
  have hrow (a : Fin S.card) :
      (∏ y ∈ Finset.Ioi (Fin.castAdd Sᶜ.card a),
        if σ (Fin.castAdd Sᶜ.card a) < σ y then (1 : ℤˣ) else -1) =
        (-1 : ℤˣ) ^ ((Finset.univ.filter (· < S.orderEmbOfFin rfl a)).card + a.val) := by
    rw [show Finset.Ioi (Fin.castAdd Sᶜ.card a) = Finset.univ.filter (Fin.castAdd Sᶜ.card a < ·)
        from Finset.ext fun y => by simp, Finset.prod_filter, Fin.prod_univ_add]
    have hAA : ∏ a' : Fin S.card, (if Fin.castAdd Sᶜ.card a < Fin.castAdd Sᶜ.card a' then
        if σ (Fin.castAdd Sᶜ.card a) < σ (Fin.castAdd Sᶜ.card a') then (1 : ℤˣ) else -1
      else 1) = 1 := Finset.prod_eq_one fun a' _ => by
      split_ifs with h₁ h₂ <;> first | rfl | exact absurd ((hlt_iff _ _).mpr (by
        simpa [shuffleEquiv] using (S.orderEmbOfFin rfl).strictMono h₁)) h₂
    have hAB (b : Fin Sᶜ.card) : (if Fin.castAdd Sᶜ.card a < Fin.natAdd S.card b then
        if σ (Fin.castAdd Sᶜ.card a) < σ (Fin.natAdd S.card b) then (1 : ℤˣ) else -1
      else 1) = if Sᶜ.orderEmbOfFin rfl b < S.orderEmbOfFin rfl a then (-1 : ℤˣ) else 1 := by
      have hcn : Fin.castAdd Sᶜ.card a < Fin.natAdd S.card b :=
        Fin.lt_def.mpr (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _))
      have hne : S.orderEmbOfFin rfl a ≠ Sᶜ.orderEmbOfFin rfl b := fun h =>
        (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ rfl b))
          (h ▸ Finset.orderEmbOfFin_mem S rfl a)
      simp only [hcn, ↓reduceIte, hlt_iff, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, shuffleEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
      rcases hne.lt_or_gt with h | h <;> simp [h, not_lt_of_gt h]
    rw [hAA, one_mul]
    simp_rw [hAB, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, mul_one]
    have hpar := card_lt_compl_orderEmbOfFin S a
    rw [show (Finset.univ.filter (· < S.orderEmbOfFin rfl a)).card + a.val =
        (Finset.univ.filter fun b : Fin Sᶜ.card =>
          Sᶜ.orderEmbOfFin rfl b < S.orderEmbOfFin rfl a).card + 2 * a.val by omega,
      pow_add, pow_mul]
    simp
  rw [hright, mul_one, Finset.prod_congr rfl fun a _ => hrow a,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  congr 2
  rw [← Finset.sum_coe_sort S fun i => (Finset.univ.filter (· < i)).card,
    ← Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv]
  rfl

/-- Explicit index-sum formula for `Set.powersetCard.sign` on `Fin n`. -/
theorem powersetCard_sign_fin {n k : ℕ} (s : Set.powersetCard (Fin n) k) :
    Set.powersetCard.sign s = (-1 : ℤˣ) ^ ((∑ i ∈ s.val, i.val) + ∑ a : Fin k, a.val) := by
  rw [powersetCard_sign_eq_neg_one_pow]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Finset.univ.filter (· < i) = Finset.Iio i from by ext j; simp, Fin.card_Iio]

private theorem sign_shuffleEquiv_trans {ι : Type*} [Fintype ι] [LinearOrder ι]
    (I J : Finset ι) (hIJ : I.card = J.card) :
    let hIJc : Iᶜ.card = Jᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hIJ]
    let eI := shuffleEquiv I
    let eJ := (Equiv.sumCongr (finCongr hIJ) (finCongr hIJc)).trans (shuffleEquiv J)
    Equiv.Perm.sign (eJ.symm.trans eI) =
      Set.powersetCard.sign ⟨I, rfl⟩ * Set.powersetCard.sign ⟨J, hIJ.symm⟩ := by
  intro hIJc eI eJ
  have hIkm : I.card + Iᶜ.card = Fintype.card ι := by rw [Finset.card_add_card_compl]
  have hJkm : J.card + Jᶜ.card = Fintype.card ι := by rw [Finset.card_add_card_compl]
  let eU := ((Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ).toEquiv.trans
    (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hImem : I ∈ Set.powersetCard ι I.card := by simp
  have hIcmem : Iᶜ ∈ Set.powersetCard ι Iᶜ.card := by simp
  have hJmem : J ∈ Set.powersetCard ι J.card := by simp
  have hJcmem : Jᶜ ∈ Set.powersetCard ι Jᶜ.card := by simp
  let σI := Set.powersetCard.permOfDisjoint (s := ⟨I, hImem⟩) (t := ⟨Iᶜ, hIcmem⟩)
    disjoint_compl_right
  let σJ := Set.powersetCard.permOfDisjoint (s := ⟨J, hJmem⟩) (t := ⟨Jᶜ, hJcmem⟩)
    disjoint_compl_right
  let cIJ : Fin (I.card + Iᶜ.card) ≃ Fin (J.card + Jᶜ.card) :=
    finCongr (by rw [hIJ, hIJc])
  have heI : ∀ x, eI x = eU (finCongr hIkm (σI (finSumFinEquiv x))) := fun x => by
    simpa [eI, eU] using (permOfDisjoint_compl_apply I (finSumFinEquiv x)).symm
  have heJ : ∀ x, eJ x = eU (finCongr hJkm (σJ (cIJ (finSumFinEquiv x)))) := fun x => by
    have hsum : finSumFinEquiv (Equiv.sumCongr (finCongr hIJ) (finCongr hIJc) x) =
        cIJ (finSumFinEquiv x) := by
      ext
      rcases x with a | b
      · rfl
      · simp [cIJ, hIJ]
    calc
      eJ x = shuffleEquiv J (finSumFinEquiv.symm
          (finSumFinEquiv (Equiv.sumCongr (finCongr hIJ) (finCongr hIJc) x))) := by
        dsimp only [eJ]
        simp
      _ = eU (finCongr hJkm (σJ (cIJ (finSumFinEquiv x)))) := by
        rw [hsum]
        simpa [eU] using (permOfDisjoint_compl_apply J (cIJ (finSumFinEquiv x))).symm
  let τ : Equiv.Perm (Fin (J.card + Jᶜ.card)) := Equiv.permCongr cIJ σI * σJ⁻¹
  have hconj : eJ.symm.trans eI = Equiv.permCongr ((finCongr hJkm).trans eU) τ := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := eJ.surjective y
    have hL : (eJ.symm.trans eI) (eJ x) = eI x := by simp
    have hR : Equiv.permCongr ((finCongr hJkm).trans eU) τ (eJ x) =
        eU (finCongr hJkm (τ (σJ (cIJ (finSumFinEquiv x))))) := by
      rw [heJ]
      simp [Equiv.permCongr_apply]
    rw [hL, hR, heI]
    congr 1
    ext
    simp [τ, cIJ, Equiv.Perm.mul_apply, Equiv.permCongr_apply, finCongr_apply]
  have hsignI : Set.powersetCard.sign ⟨I, rfl⟩ = Equiv.Perm.sign σI := by
    convert Set.powersetCard.sign_eq_permOfDisjoint_sign hIkm ⟨I, hImem⟩ ⟨Iᶜ, hIcmem⟩
      disjoint_compl_right
  have hsignJ : Set.powersetCard.sign ⟨J, hIJ.symm⟩ = Equiv.Perm.sign σJ := by
    rw [show Set.powersetCard.sign ⟨J, hIJ.symm⟩ = Set.powersetCard.sign ⟨J, hJmem⟩ from by
      rw [powersetCard_sign_eq_neg_one_pow, powersetCard_sign_eq_neg_one_pow]
      congr 2
      rw [← Equiv.sum_comp (finCongr hIJ.symm) fun a => a.val]
      rfl]
    exact Set.powersetCard.sign_eq_permOfDisjoint_sign hJkm ⟨J, hJmem⟩ ⟨Jᶜ, hJcmem⟩
      disjoint_compl_right
  rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_inv, hsignI, hsignJ]

private theorem powersetCard_sign_mul_fin {n : ℕ} (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    ((Set.powersetCard.sign ⟨I, rfl⟩ * Set.powersetCard.sign ⟨J, hIJ.symm⟩ : ℤˣ) : ℤ) =
      (-1 : ℤ) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) := by
  rw [powersetCard_sign_fin, powersetCard_sign_fin, ← pow_add]
  have hexp :
      ((∑ i ∈ I, i.val) + ∑ a : Fin I.card, a.val) +
          ((∑ j ∈ J, j.val) + ∑ a : Fin I.card, a.val) =
        (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) + 2 * ∑ a : Fin I.card, a.val := by
    omega
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hexp, pow_add, pow_mul]
  simp

private theorem orderEmbOfFin_cast {ι : Type*} [LinearOrder ι] (S : Finset ι) {k l : ℕ}
    (hk : S.card = k) (hl : S.card = l) (a : Fin l) :
    S.orderEmbOfFin hk (finCongr (hl.symm.trans hk) a) = S.orderEmbOfFin hl a := by
  have h : (fun x : Fin l => S.orderEmbOfFin hk (finCongr (hl.symm.trans hk) x)) =
      S.orderEmbOfFin hl :=
    Finset.orderEmbOfFin_unique hl (fun x => Finset.orderEmbOfFin_mem S hk _)
      (fun x y hxy => (S.orderEmbOfFin hk).strictMono
        (by change (Fin.cast (hl.symm.trans hk) x).val < (Fin.cast (hl.symm.trans hk) y).val
            exact hxy))
  exact congrFun h a

private theorem det_submatrix_shuffle_inl_inr {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] (M : Matrix ι ι R) (I J : Finset ι) (hIJ : I.card = J.card) :
    let hIJc : Iᶜ.card = Jᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hIJ]
    let eI := shuffleEquiv I
    let eJ := (Equiv.sumCongr (finCongr hIJ) (finCongr hIJc)).trans (shuffleEquiv J)
    (M.submatrix (eI ∘ Sum.inl) (eJ ∘ Sum.inl)).det =
        (M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det ∧
      (M.submatrix (eJ ∘ Sum.inr) (eI ∘ Sum.inr)).det =
        (M.submatrix (Jᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin hIJc)).det := by
  intro hIJc eI eJ
  constructor
  · congr 1
  · rw [← Matrix.det_submatrix_equiv_self (finCongr hIJc).symm]
    congr 1

/-- Ordered `Finset` Jacobi complementary-minor identity for `A⁻¹` over a commutative ring with
unit determinant (`ι` arbitrary finite linear order). -/
theorem det_submatrix_orderEmbOfFin_inv_mul_det {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] {A : Matrix ι ι R} (hA : IsUnit A.det) (I J : Finset ι)
    (hIJ : I.card = J.card) :
    (A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det * A.det =
      ((Set.powersetCard.sign ⟨I, rfl⟩ * Set.powersetCard.sign ⟨J, hIJ.symm⟩ : ℤˣ) : ℤ) *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl)
          (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Finset.card_compl, hIJ]))).det := by
  let hIJc : Iᶜ.card = Jᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hIJ]
  let eI := shuffleEquiv I
  let eJ := (Equiv.sumCongr (finCongr hIJ) (finCongr hIJc)).trans (shuffleEquiv J)
  have h := det_submatrix_inv_mul_det eI eJ hA
  rw [sign_shuffleEquiv_trans I J hIJ, (det_submatrix_shuffle_inl_inr A⁻¹ I J hIJ).1,
    (det_submatrix_shuffle_inl_inr A I J hIJ).2] at h
  exact h

/-- Ordered `Finset` Jacobi complementary-minor identity for `A⁻¹` over a field (`ι` arbitrary
finite linear order). -/
theorem det_submatrix_orderEmbOfFin_inv {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
    {A : Matrix ι ι K} (hA : A.det ≠ 0) (I J : Finset ι) (hIJ : I.card = J.card) :
    (A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
      ((Set.powersetCard.sign ⟨I, rfl⟩ * Set.powersetCard.sign ⟨J, hIJ.symm⟩ : ℤˣ) : ℤ) *
        A.det⁻¹ *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl)
          (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Finset.card_compl, hIJ]))).det := by
  have h := det_submatrix_orderEmbOfFin_inv_mul_det (isUnit_iff_ne_zero.mpr hA) I J hIJ
  calc
    (A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
        ((A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det * A.det) *
          A.det⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hA, mul_one]
    _ = _ := by rw [h]; ring

/-- Ordered `Finset` Jacobi complementary-minor identity for `A.adjugate` over any commutative ring
when `I` is nonempty (`ι` arbitrary finite linear order). -/
theorem det_submatrix_orderEmbOfFin_adjugate {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] (A : Matrix ι ι R) {I J : Finset ι} (hI : I.Nonempty)
    (hIJ : I.card = J.card) :
    (A.adjugate.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
      ((Set.powersetCard.sign ⟨I, rfl⟩ * Set.powersetCard.sign ⟨J, hIJ.symm⟩ : ℤˣ) : ℤ) *
        A.det ^ (I.card - 1) *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl)
          (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Finset.card_compl, hIJ]))).det := by
  have h : Nonempty (Fin I.card) := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hI)
  let hIJc : Iᶜ.card = Jᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hIJ]
  let eI := shuffleEquiv I
  let eJ := (Equiv.sumCongr (finCongr hIJ) (finCongr hIJc)).trans (shuffleEquiv J)
  have h := det_submatrix_adjugate eI eJ A
  rw [sign_shuffleEquiv_trans I J hIJ, (det_submatrix_shuffle_inl_inr A.adjugate I J hIJ).1,
    (det_submatrix_shuffle_inl_inr A I J hIJ).2, Fintype.card_fin] at h
  exact h

/-- Ordered `Finset (Fin n)` Jacobi complementary-minor identity for `A⁻¹` over a field with
explicit index-sum sign `(-1) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val)`. -/
theorem det_submatrix_orderEmbOfFin_inv_fin {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) (I J : Finset (Fin n))
    (hIJ : I.card = J.card) :
    (A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
      (-1 : K) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) * A.det⁻¹ *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl)
          (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Finset.card_compl, hIJ]))).det := by
  have h := det_submatrix_orderEmbOfFin_inv hA I J hIJ
  rwa [powersetCard_sign_mul_fin I J hIJ, Int.cast_pow, Int.cast_neg, Int.cast_one] at h

/-- Ordered `Finset (Fin n)` Jacobi complementary-minor identity for `A.adjugate` over any
commutative ring with explicit index-sum sign `(-1) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val)`. -/
theorem det_submatrix_orderEmbOfFin_adjugate_fin {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {I J : Finset (Fin n)} (hI : I.Nonempty)
    (hIJ : I.card = J.card) :
    (A.adjugate.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
      (-1 : R) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) * A.det ^ (I.card - 1) *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl)
          (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Finset.card_compl, hIJ]))).det := by
  have h := det_submatrix_orderEmbOfFin_adjugate A hI hIJ
  rwa [powersetCard_sign_mul_fin I J hIJ, Int.cast_pow, Int.cast_neg, Int.cast_one] at h

/-- Principal ordered `Finset` Jacobi complementary-minor identity for `A⁻¹` over a field. -/
theorem det_submatrix_orderEmbOfFin_inv_self {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
    {A : Matrix ι ι K} (hA : A.det ≠ 0) (I : Finset ι) :
    (A⁻¹.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).det =
      A.det⁻¹ * (A.submatrix (Iᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin rfl)).det := by
  simpa [Int.units_mul_self] using det_submatrix_orderEmbOfFin_inv hA I I rfl

/-- Principal ordered `Finset` Jacobi complementary-minor identity for `A.adjugate`. -/
theorem det_submatrix_orderEmbOfFin_adjugate_self {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] (A : Matrix ι ι R) {I : Finset ι} (hI : I.Nonempty) :
    (A.adjugate.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).det =
      A.det ^ (I.card - 1) * (A.submatrix (Iᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin rfl)).det := by
  simpa [Int.units_mul_self] using det_submatrix_orderEmbOfFin_adjugate A hI rfl

end FinsetJacobi

/-! ### 4. Sylvester's determinant identity, Desnanot–Jacobi, and Dodgson condensation -/

section SylvesterDef

variable {α β R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

/-- The `β × β` matrix of `(α ⊕ Unit)` bordered minors of `M : Matrix (α ⊕ β) (α ⊕ β) R` around
its top-left block `M.toBlocks₁₁`. -/
def sylvesterMinorMatrix (M : Matrix (α ⊕ β) (α ⊕ β) R) : Matrix β β R :=
  Matrix.of fun i j =>
    (Matrix.fromBlocks M.toBlocks₁₁
      (Matrix.of fun a (_ : Unit) => M.toBlocks₁₂ a j)
      (Matrix.of fun (_ : Unit) b => M.toBlocks₂₁ i b)
      (Matrix.of fun (_ : Unit) (_ : Unit) => M.toBlocks₂₂ i j)).det

/-- Entrywise specification of `sylvesterMinorMatrix`. -/
theorem sylvesterMinorMatrix_apply (M : Matrix (α ⊕ β) (α ⊕ β) R) (i j : β) :
    sylvesterMinorMatrix M i j =
      (Matrix.fromBlocks M.toBlocks₁₁
        (Matrix.of fun a (_ : Unit) => M.toBlocks₁₂ a j)
        (Matrix.of fun (_ : Unit) b => M.toBlocks₂₁ i b)
        (Matrix.of fun (_ : Unit) (_ : Unit) => M.toBlocks₂₂ i j)).det := by
  unfold sylvesterMinorMatrix
  rfl

/-- `sylvesterMinorMatrix` evaluated on an explicit `Matrix.fromBlocks` block matrix. -/
theorem sylvesterMinorMatrix_fromBlocks (A₁₁ : Matrix α α R) (A₁₂ : Matrix α β R)
    (A₂₁ : Matrix β α R) (A₂₂ : Matrix β β R) (i j : β) :
    sylvesterMinorMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) i j =
      (Matrix.fromBlocks A₁₁
        (Matrix.of fun a (_ : Unit) => A₁₂ a j)
        (Matrix.of fun (_ : Unit) b => A₂₁ i b)
        (Matrix.of fun (_ : Unit) (_ : Unit) => A₂₂ i j)).det := by
  unfold sylvesterMinorMatrix
  rfl

/-- Ring homomorphisms commute with `sylvesterMinorMatrix`. -/
theorem map_sylvesterMinorMatrix {S : Type*} [CommRing S] (f : R →+* S)
    (M : Matrix (α ⊕ β) (α ⊕ β) R) :
    (sylvesterMinorMatrix M).map f = sylvesterMinorMatrix (M.map f) := by
  ext i j
  simp only [Matrix.map_apply, sylvesterMinorMatrix_apply, RingHom.map_det]
  congr 1
  ext (a | ⟨⟩) (b | ⟨⟩) <;> rfl

/-- Transposition commutes with `sylvesterMinorMatrix`. -/
theorem sylvesterMinorMatrix_transpose (M : Matrix (α ⊕ β) (α ⊕ β) R) :
    (sylvesterMinorMatrix M)ᵀ = sylvesterMinorMatrix Mᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, sylvesterMinorMatrix_apply]
  rw [← Matrix.det_transpose]
  congr 1
  ext (a | ⟨⟩) (b | ⟨⟩) <;> rfl

/-- Over any commutative ring with `IsUnit M.toBlocks₁₁.det`, `sylvesterMinorMatrix M` equals
`M.toBlocks₁₁.det` times the Schur complement of `M.toBlocks₁₁` in `M`. -/
theorem sylvesterMinorMatrix_eq_det_smul_schurComplement (M : Matrix (α ⊕ β) (α ⊕ β) R)
    (h11 : IsUnit M.toBlocks₁₁.det) :
    sylvesterMinorMatrix M =
      M.toBlocks₁₁.det • (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) := by
  let _ : Invertible M.toBlocks₁₁ := Matrix.invertibleOfIsUnitDet M.toBlocks₁₁ h11
  ext i j
  rw [sylvesterMinorMatrix_apply, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_unique (n := Unit), Matrix.smul_apply, smul_eq_mul]
  congr 1

end SylvesterDef

section SylvesterAndDodgson

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]

/-- **Sylvester's determinant identity** over any commutative ring when `β` is nonempty:
`(sylvesterMinorMatrix M).det = M.toBlocks₁₁.det ^ (Fintype.card β - 1) * M.det`. -/
theorem det_sylvesterMinorMatrix [Nonempty β] (M : Matrix (α ⊕ β) (α ⊕ β) R) :
    (sylvesterMinorMatrix M).det = M.toBlocks₁₁.det ^ (Fintype.card β - 1) * M.det := by
  let U : Matrix (α ⊕ β) (α ⊕ β) (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ) :=
    Matrix.mvPolynomialX (α ⊕ β) (α ⊕ β) ℤ
  have h11 : (Matrix.toBlocks₁₁ U).det ≠ 0 := fun h0 => one_ne_zero (α := ℤ) <| by
    let ev := MvPolynomial.eval fun p : (α ⊕ β) × (α ⊕ β) => if p.1 = p.2 then (1 : ℤ) else 0
    have h1 := congrArg ev h0
    rw [map_zero, RingHom.map_det, show ev.mapMatrix (Matrix.toBlocks₁₁ U) = 1 from by
      ext a b; change ev (U (Sum.inl a) (Sum.inl b)) = _; simp [ev, U, Matrix.one_apply],
      Matrix.det_one] at h1
    exact h1
  let ιP := algebraMap (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ)
    (FractionRing (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ))
  have h11F : IsUnit (Matrix.toBlocks₁₁ (U.map ιP)).det := by
    rw [show Matrix.toBlocks₁₁ (U.map ιP) = ιP.mapMatrix (Matrix.toBlocks₁₁ U) from rfl,
      ← RingHom.map_det]
    exact IsUnit.mk0 _ fun h0 =>
      h11 (IsFractionRing.injective (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ)
        (FractionRing (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ)) (h0.trans (map_zero ιP).symm))
  have hUF : (sylvesterMinorMatrix (U.map ιP)).det =
      (Matrix.toBlocks₁₁ (U.map ιP)).det ^ (Fintype.card β - 1) * (U.map ιP).det := by
    let _ : Invertible (Matrix.toBlocks₁₁ (U.map ιP)) := Matrix.invertibleOfIsUnitDet _ h11F
    have hschur := sylvesterMinorMatrix_eq_det_smul_schurComplement (U.map ιP) h11F
    have hdetM : (U.map ιP).det = (Matrix.toBlocks₁₁ (U.map ιP)).det *
        (Matrix.toBlocks₂₂ (U.map ιP) - Matrix.toBlocks₂₁ (U.map ιP) *
          (Matrix.toBlocks₁₁ (U.map ιP))⁻¹ * Matrix.toBlocks₁₂ (U.map ιP)).det := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks (U.map ιP)]
      rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    have hpow : (Matrix.toBlocks₁₁ (U.map ιP)).det ^ Fintype.card β =
        (Matrix.toBlocks₁₁ (U.map ιP)).det ^ (Fintype.card β - 1) *
          (Matrix.toBlocks₁₁ (U.map ιP)).det := by
      conv_lhs => rw [← Nat.sub_add_cancel (Fintype.card_pos (α := β)), pow_succ]
    rw [hschur, Matrix.det_smul, hpow, mul_assoc, ← hdetM]
  have hU : (sylvesterMinorMatrix U).det =
      (Matrix.toBlocks₁₁ U).det ^ (Fintype.card β - 1) * U.det := by
    apply IsFractionRing.injective (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ)
      (FractionRing (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ))
    rw [RingHom.map_det, show ιP.mapMatrix (sylvesterMinorMatrix U) =
        sylvesterMinorMatrix (U.map ιP) from by
      rw [RingHom.mapMatrix_apply, map_sylvesterMinorMatrix],
      map_mul, map_pow, RingHom.map_det, RingHom.map_det]
    exact hUF
  let φ : MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ →ₐ[ℤ] R :=
    MvPolynomial.aeval fun p : (α ⊕ β) × (α ⊕ β) => M p.1 p.2
  have hφ := congrArg φ hU
  have hUM : φ.mapMatrix U = M := Matrix.mvPolynomialX_mapMatrix_aeval ℤ M
  have hUsylv : φ.mapMatrix (sylvesterMinorMatrix U) = sylvesterMinorMatrix M := by
    rw [← hUM]; exact map_sylvesterMinorMatrix φ.toRingHom U
  rw [AlgHom.map_det, hUsylv, map_mul, map_pow, AlgHom.map_det, AlgHom.map_det,
    show φ.mapMatrix (Matrix.toBlocks₁₁ U) = Matrix.toBlocks₁₁ M from by rw [← hUM]; rfl,
    hUM] at hφ
  exact hφ

/-- **2×2 Sylvester / Desnanot–Jacobi block identity** over any commutative ring (without
invertibility assumptions on the pivot block `A`). -/
theorem det_sylvesterMinorMatrix_fin_two (A : Matrix α α R) (b₀ b₁ c₀ c₁ : α → R)
    (d₀₀ d₀₁ d₁₀ d₁₁ : R) :
    A.det *
        (Matrix.fromBlocks A
          (Matrix.of fun i (j : Fin 2) => if j = 0 then b₀ i else b₁ i)
          (Matrix.of fun (i : Fin 2) j => if i = 0 then c₀ j else c₁ j)
          !![d₀₀, d₀₁; d₁₀, d₁₁]).det =
      (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b₀ i)
          (Matrix.of fun (_ : Unit) j => c₀ j) (Matrix.of fun _ _ => d₀₀)).det *
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b₁ i)
          (Matrix.of fun (_ : Unit) j => c₁ j) (Matrix.of fun _ _ => d₁₁)).det -
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b₁ i)
          (Matrix.of fun (_ : Unit) j => c₀ j) (Matrix.of fun _ _ => d₀₁)).det *
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b₀ i)
          (Matrix.of fun (_ : Unit) j => c₁ j) (Matrix.of fun _ _ => d₁₀)).det := by
  have h := det_sylvesterMinorMatrix (Matrix.fromBlocks A
    (Matrix.of fun i (j : Fin 2) => if j = 0 then b₀ i else b₁ i)
    (Matrix.of fun (i : Fin 2) j => if i = 0 then c₀ j else c₁ j)
    !![d₀₀, d₀₁; d₁₀, d₁₁])
  rw [Fintype.card_fin, Matrix.toBlocks_fromBlocks₁₁, Matrix.det_fin_two] at h
  simpa [sylvesterMinorMatrix_fromBlocks] using h.symm

private theorem orderEmbOfFin_pair {n : ℕ} {a b : Fin n} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin n)).card = 2) :
    (({a, b} : Finset (Fin n)).orderEmbOfFin hcard : Fin 2 → Fin n) =
      fun t : Fin 2 => if t = 0 then a else b := by
  symm
  refine Finset.orderEmbOfFin_unique hcard (fun t => ?_) (fun u v huv => ?_)
  · fin_cases t <;> simp
  · fin_cases u <;> fin_cases v <;> simp_all

private theorem orderEmbOfFin_compl_pair {n : ℕ} {a b : Fin (n + 2)} (hab : a < b)
    (hcard : (({a, b} : Finset (Fin (n + 2)))ᶜ).card = n) :
    ((({a, b} : Finset (Fin (n + 2)))ᶜ).orderEmbOfFin hcard : Fin n → Fin (n + 2)) =
      b.succAbove ∘ (a.castPred (Fin.ne_last_of_lt hab)).succAbove := by
  symm
  refine Finset.orderEmbOfFin_unique hcard (fun x => ?_)
    ((Fin.strictMono_succAbove b).comp (Fin.strictMono_succAbove _))
  rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨?_, Fin.succAbove_ne b _⟩
  let a' := a.castPred (Fin.ne_last_of_lt hab)
  have ha : a = b.succAbove a' :=
    (Fin.succAbove_of_castSucc_lt b a' (by rw [Fin.castSucc_castPred]; exact hab)).symm
  intro heq
  conv_rhs at heq => rw [ha]
  exact Fin.succAbove_ne a' x (Fin.succAbove_right_injective heq)

/-- **General Desnanot–Jacobi identity** for deleting any two rows `i₀ < i₁` and any two columns
`j₀ < j₁` of an `(n + 2) × (n + 2)` matrix over an arbitrary commutative ring. -/
theorem desnanot_jacobi_succAbove {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    {i₀ i₁ j₀ j₁ : Fin (n + 2)} (hi : i₀ < i₁) (hj : j₀ < j₁) :
    A.det *
        (A.submatrix (i₁.succAbove ∘ (i₀.castPred (Fin.ne_last_of_lt hi)).succAbove)
          (j₁.succAbove ∘ (j₀.castPred (Fin.ne_last_of_lt hj)).succAbove)).det =
      (A.submatrix i₀.succAbove j₀.succAbove).det *
          (A.submatrix i₁.succAbove j₁.succAbove).det -
        (A.submatrix i₀.succAbove j₁.succAbove).det *
          (A.submatrix i₁.succAbove j₀.succAbove).det := by
  let I : Finset (Fin (n + 2)) := {i₀, i₁}
  let J : Finset (Fin (n + 2)) := {j₀, j₁}
  have hIcard : I.card = 2 := Finset.card_pair hi.ne
  have hJcard : J.card = 2 := Finset.card_pair hj.ne
  have hJI : J.card = I.card := hJcard.trans hIcard.symm
  have hIc_card : Iᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, hIcard, Nat.add_sub_cancel]
  have hJc_card : Jᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, hJcard, Nat.add_sub_cancel]
  have hjac := det_submatrix_orderEmbOfFin_adjugate_fin A (I := J) (J := I)
    ⟨j₀, Finset.mem_insert_self _ _⟩ hJI
  have hLHS :
      (A.adjugate.submatrix (J.orderEmbOfFin rfl) (I.orderEmbOfFin hJI.symm)).det =
        (-1 : R) ^ (i₀.val + i₁.val + j₀.val + j₁.val) *
          ((A.submatrix i₀.succAbove j₀.succAbove).det *
              (A.submatrix i₁.succAbove j₁.succAbove).det -
            (A.submatrix i₀.succAbove j₁.succAbove).det *
              (A.submatrix i₁.succAbove j₀.succAbove).det) := by
    rw [← Matrix.det_submatrix_equiv_self (finCongr hJcard).symm, Matrix.det_fin_two]
    have hJt : ∀ t : Fin 2, J.orderEmbOfFin rfl ((finCongr hJcard).symm t) =
        if t = 0 then j₀ else j₁ := fun t => by
      rw [finCongr_symm, orderEmbOfFin_cast J rfl hJcard t]
      exact congrFun (orderEmbOfFin_pair hj hJcard) t
    have hIt : ∀ t : Fin 2, I.orderEmbOfFin hJI.symm ((finCongr hJcard).symm t) =
        if t = 0 then i₀ else i₁ := fun t => by
      rw [finCongr_symm, orderEmbOfFin_cast I hJI.symm hIcard t]
      exact congrFun (orderEmbOfFin_pair hi hIcard) t
    simp only [Matrix.submatrix_apply, hJt, hIt, Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    ring
  have hRHS :
      (A.submatrix (Iᶜ.orderEmbOfFin rfl) (Jᶜ.orderEmbOfFin (by rw [hIc_card, hJc_card]))).det =
        (A.submatrix (i₁.succAbove ∘ (i₀.castPred (Fin.ne_last_of_lt hi)).succAbove)
          (j₁.succAbove ∘ (j₀.castPred (Fin.ne_last_of_lt hj)).succAbove)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finCongr hIc_card).symm]
    congr 1
    ext a b
    exact congrArg₂ A
      (by rw [finCongr_symm, orderEmbOfFin_cast Iᶜ rfl hIc_card a]
          exact congrFun (orderEmbOfFin_compl_pair hi hIc_card) a)
      (by rw [finCongr_symm, orderEmbOfFin_cast Jᶜ (by rw [hIc_card, hJc_card]) hJc_card b]
          exact congrFun (orderEmbOfFin_compl_pair hj hJc_card) b)
  rw [Finset.sum_pair hj.ne, Finset.sum_pair hi.ne,
    show j₀.val + j₁.val + (i₀.val + i₁.val) = i₀.val + i₁.val + j₀.val + j₁.val by omega,
    hLHS, hRHS, hJcard] at hjac
  have hmul := congrArg (fun x => (-1 : R) ^ (i₀.val + i₁.val + j₀.val + j₁.val) * x) hjac
  simpa [← mul_assoc, ← mul_pow, show (-1 : R) * -1 = 1 by ring] using hmul.symm

/-- **Dodgson condensation identity**: for any `n × n` matrix `A` over a commutative ring and any
in-bounds `(k + 2) × (k + 2)` contiguous block at `(i, j)`, the `(k + 2) × (k + 2)` minor times
the interior `k × k` minor equals the `2 × 2` determinant of the four `(k + 1) × (k + 1)` corner
minors. -/
theorem dodgson_condensation {n k i j : ℕ} (hi : i + (k + 2) ≤ n) (hj : j + (k + 2) ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (A.submatrix (fun r : Fin (k + 2) => (⟨i + r.val, by omega⟩ : Fin n))
        (fun c : Fin (k + 2) => (⟨j + c.val, by omega⟩ : Fin n))).det *
      (A.submatrix (fun r : Fin k => (⟨i + 1 + r.val, by omega⟩ : Fin n))
        (fun c : Fin k => (⟨j + 1 + c.val, by omega⟩ : Fin n))).det =
      (A.submatrix (fun r : Fin (k + 1) => (⟨i + r.val, by omega⟩ : Fin n))
        (fun c : Fin (k + 1) => (⟨j + c.val, by omega⟩ : Fin n))).det *
          (A.submatrix (fun r : Fin (k + 1) => (⟨i + 1 + r.val, by omega⟩ : Fin n))
            (fun c : Fin (k + 1) => (⟨j + 1 + c.val, by omega⟩ : Fin n))).det -
        (A.submatrix (fun r : Fin (k + 1) => (⟨i + r.val, by omega⟩ : Fin n))
          (fun c : Fin (k + 1) => (⟨j + 1 + c.val, by omega⟩ : Fin n))).det *
          (A.submatrix (fun r : Fin (k + 1) => (⟨i + 1 + r.val, by omega⟩ : Fin n))
            (fun c : Fin (k + 1) => (⟨j + c.val, by omega⟩ : Fin n))).det := by
  let row : Fin (k + 2) → Fin n := fun r => ⟨i + r.val, by omega⟩
  let col : Fin (k + 2) → Fin n := fun c => ⟨j + c.val, by omega⟩
  have hlt : (0 : Fin (k + 2)) < Fin.last (k + 1) := Fin.last_pos
  have h := desnanot_jacobi_succAbove (A.submatrix row col) hlt hlt
  have hcast : (0 : Fin (k + 2)).castPred (Fin.ne_last_of_lt hlt) = 0 := rfl
  have hmid :
      ((A.submatrix row col).submatrix
        ((Fin.last (k + 1)).succAbove ∘
          ((0 : Fin (k + 2)).castPred (Fin.ne_last_of_lt hlt)).succAbove)
        ((Fin.last (k + 1)).succAbove ∘
          ((0 : Fin (k + 2)).castPred (Fin.ne_last_of_lt hlt)).succAbove)).det =
        (A.submatrix (fun r : Fin k => (⟨i + 1 + r.val, by omega⟩ : Fin n))
          (fun c : Fin k => (⟨j + 1 + c.val, by omega⟩ : Fin n))).det := by
    congr 1; ext r c
    refine congrArg₂ A (Fin.ext ?_) (Fin.ext ?_) <;>
      · simp [row, col, hcast, Fin.succAbove_zero, Fin.succAbove_last]; omega
  have h00 : ((A.submatrix row col).submatrix (0 : Fin (k + 2)).succAbove
      (0 : Fin (k + 2)).succAbove).det =
      (A.submatrix (fun r : Fin (k + 1) => (⟨i + 1 + r.val, by omega⟩ : Fin n))
        (fun c : Fin (k + 1) => (⟨j + 1 + c.val, by omega⟩ : Fin n))).det := by
    congr 1; ext r c
    exact congrArg₂ A (Fin.ext (by simp [row]; omega)) (Fin.ext (by simp [col]; omega))
  have h11 : ((A.submatrix row col).submatrix (Fin.last (k + 1)).succAbove
      (Fin.last (k + 1)).succAbove).det =
      (A.submatrix (fun r : Fin (k + 1) => (⟨i + r.val, by omega⟩ : Fin n))
        (fun c : Fin (k + 1) => (⟨j + c.val, by omega⟩ : Fin n))).det := by
    congr 1; ext r c
    exact congrArg₂ A (Fin.ext (by simp [row])) (Fin.ext (by simp [col]))
  have h01 : ((A.submatrix row col).submatrix (0 : Fin (k + 2)).succAbove
      (Fin.last (k + 1)).succAbove).det =
      (A.submatrix (fun r : Fin (k + 1) => (⟨i + 1 + r.val, by omega⟩ : Fin n))
        (fun c : Fin (k + 1) => (⟨j + c.val, by omega⟩ : Fin n))).det := by
    congr 1; ext r c
    exact congrArg₂ A (Fin.ext (by simp [row]; omega)) (Fin.ext (by simp [col]))
  have h10 : ((A.submatrix row col).submatrix (Fin.last (k + 1)).succAbove
      (0 : Fin (k + 2)).succAbove).det =
      (A.submatrix (fun r : Fin (k + 1) => (⟨i + r.val, by omega⟩ : Fin n))
        (fun c : Fin (k + 1) => (⟨j + 1 + c.val, by omega⟩ : Fin n))).det := by
    congr 1; ext r c
    exact congrArg₂ A (Fin.ext (by simp [row])) (Fin.ext (by simp [col]; omega))
  rw [hmid, h00, h11, h01, h10] at h
  dsimp only [row, col] at h
  rw [h]
  ring

private example :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 3; 0, 4, 5; 1, 0, 6]
    let I : Finset (Fin 3) := {0, 2}
    let J : Finset (Fin 3) := {1, 2}
    (A.adjugate.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin (by decide))).det =
      (-1 : ℤ) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) * A.det ^ (I.card - 1) *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin (by decide))).det ∧
      A.det = 22 := by
  refine ⟨det_submatrix_orderEmbOfFin_adjugate_fin _ ⟨0, by decide⟩ (by decide), ?_⟩
  decide

private example :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![2, 1, 0; 1, 3, 1; 0, 1, 2]
    let I : Finset (Fin 3) := {0}
    let J : Finset (Fin 3) := {2}
    (A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin (by decide))).det =
      (-1 : ℚ) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) * A.det⁻¹ *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin (by decide))).det ∧
      A.det = 8 := by
  have hdet : (!![(2 : ℚ), 1, 0; 1, 3, 1; 0, 1, 2]).det = 8 := by
    rw [Matrix.det_fin_three]
    norm_num
  refine ⟨det_submatrix_orderEmbOfFin_inv_fin (by rw [hdet]; norm_num) _ _ (by decide), hdet⟩

end SylvesterAndDodgson

end Cslib.ForMathlib.Matrix
