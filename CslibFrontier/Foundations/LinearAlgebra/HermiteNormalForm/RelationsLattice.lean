/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.HermiteAndSmith
public import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.RowLattice
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

import CslibFrontier.Foundations.LinearAlgebra.Matrix.SmithNormalForm
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Relations Lattices, Smith Massagers, and Bounded-Modulus Hermite Normal Form

Purely algebraic formalization (without `Real` or `Complex`) of the structural and reduction
lemmas from Labahn–Storjohann [LabahnStorjohann2026] (`arXiv:2605.07784v1`) on top of
`CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.HermiteAndSmith`:

- **Row lattices and Hermite bases (`rowSpan`, `HasFullColRank`):** the `ℤ`-row lattice
  `ℒ(M)` aligned with `isIntHermiteRowForm_eq_iff_rowSpan_eq`, square nonsingular Hermite
  normal form characterization, and exact finite quotient index `|ℤᵐ / ℒ(T)| = |det T|`.
- **Integer relations lattices (`intRelationsLattice`):** the lattice
  `ℛ(M, F) = {p ∈ ℤⁿ | p ᵥ* F ∈ ℒ(M)}` ([LabahnStorjohann2026], §1.1 eq. (1) and §3.1 eq. (8)),
  kernel containment, full rank and finite index dividing `|ℤᵐ / ℒ(M)|`, determinant
  minimality characterization of bases, and unique Hermite basis existence.
- **Smith massagers (`IsSmithMassager`, `IsReducedSmithMassager`, Lemmas 6 and 16):**
  Definition 3, coprimality equivalence (Remark 4), column-modulo reduction `cmod`, existence
  for every nonsingular integer matrix, Lemma 6 (minimal denominator property of `W S⁻¹`), and
  Lemma 16 (`ℛ(M, F) = ℛ(S, F W)`).
- **Structural transformations (Lemmas 13, 14, 15, 17, 18):** block Hermite correspondence
  `[M 0; F I]` (Lemma 13), all five invariance rules including rational right multipliers
  (Lemma 14), Hermite modulus and column-modulo reduction (Lemma 15), rectangular-modulus
  massager elimination (Lemma 17), and trivial invariant-factor stripping (Lemma 18).
- **Bounded-modulus Hermite form (Lemma 9):** under `s • I ⊆ ℒ(A)` (`s > 0`), diagonal
  divisibility `T_{i,i} ∣ s`, index divisibility `∏ T_{i,i} ∣ sᵐ`, modular-row equivalence
  modulo `s`, and canonical lifting of Howell forms over `ℤ/(s²)` (`s ≥ 2`).

## Main definitions

* `Cslib.LinearAlgebra.HermiteNormalForm.rowSpan`: the `R`-row span `ℒ(M)`.
* `Cslib.LinearAlgebra.HermiteNormalForm.HasFullColRank`: injectivity of `M *ᵥ -`.
* `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice`: the relations lattice `ℛ(M, F)`.
* `Cslib.LinearAlgebra.HermiteNormalForm.cmod`: entrywise column reduction modulo diagonal entries.
* `Cslib.LinearAlgebra.HermiteNormalForm.AreCoprime`: row-lattice coprimality `ℒ(M) ⊔ ℒ(F) = ⊤`.
* `Cslib.LinearAlgebra.HermiteNormalForm.IsIntSmithForm`: nonnegative-diagonal integer Smith form.
* `Cslib.LinearAlgebra.HermiteNormalForm.IsSmithMassager`,
  `Cslib.LinearAlgebra.HermiteNormalForm.IsReducedSmithMassager`: Smith massagers (Definition 3).
* `Cslib.LinearAlgebra.HermiteNormalForm.IsHowellModForm`: canonical Howell form over `ℤ/(N)`.

## Main results

* `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_finrank`,
  `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_basis_det_dvd`: full rank and
  determinant divisibility `|det P| ∣ |det M|`.
* `Cslib.LinearAlgebra.HermiteNormalForm.IsSmithMassager.rowSpan_eq`,
  `Cslib.LinearAlgebra.HermiteNormalForm.IsSmithMassager.minimal_denominator`: Lemma 6.
* `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_smithMassager`: Lemma 16.
* `Cslib.LinearAlgebra.HermiteNormalForm.hermiteBasis_fromBlocks_relations`: Lemma 13.
* `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_congr_rowSpan`,
  `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_add_mul`,
  `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_mul_right`,
  `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_mul_right_rat`,
  `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_fromBlocks_zeroLeft`,
  `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_fromRows`: Lemma 14 (1–5).
* `Cslib.LinearAlgebra.HermiteNormalForm.existsUnique_reduced_mod_hermiteBasis`,
  `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_hermiteBasis_reduced`: Lemma 15.
* `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_fromRows_smithMassager`: Lemma 17.
* `Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_fromBlocks_one`: Lemma 18.
* `Cslib.LinearAlgebra.HermiteNormalForm.hermite_of_smul_single_mem_rowSpan`,
  `Cslib.LinearAlgebra.HermiteNormalForm.eq_hermiteBasis_of_isHowellModForm_sq`: Lemma 9.

## Scope and limitations

* Covers the algebraic and structural foundations (`Definition 3`, `Lemma 6`, `Lemma 9`,
  `Lemmas 13–18`) of [LabahnStorjohann2026]; the Las Vegas randomized bit-complexity bounds
  (Theorems 1, 2, 8, and 10) and recursive slicing algorithm (Sections 4–10) are not
  formalized.

## References

* [G. Labahn and A. Storjohann, *Computing bases in Hermite normal form of lattices of integer
  relations*][LabahnStorjohann2026], `arXiv:2605.07784v1`
-/

public section

assert_not_exists Real
assert_not_exists Complex

open scoped BigOperators Matrix

namespace Cslib.LinearAlgebra.HermiteNormalForm

open Cslib.LinearAlgebra.HermitePIDAndJordanChevalley

/-! ### Integer relations lattices `R(M, F)` -/

section RelationsLattice

/-- The integer relations lattice `ℛ(M, F) := {p ∈ ℤⁿ | p ᵥ* F ∈ ℒ(M)}`
([LabahnStorjohann2026], §1.1 eq. (1) and §3.1 eq. (8), pp. 2 and 8). -/
@[expose] def intRelationsLattice {ℓ m n : Type*} [Fintype n]
    (M : Matrix ℓ m ℤ) (F : Matrix n m ℤ) : Submodule ℤ (n → ℤ) :=
  Submodule.comap F.vecMulLinear (rowSpan M)

theorem mem_intRelationsLattice_iff_mem_rowSpan {ℓ m n : Type*} [Fintype n]
    {M : Matrix ℓ m ℤ} {F : Matrix n m ℤ} {p : n → ℤ} :
    p ∈ intRelationsLattice M F ↔ p ᵥ* F ∈ rowSpan M :=
  Iff.rfl

theorem mem_intRelationsLattice_iff {ℓ m n : Type*} [Fintype ℓ] [Fintype n]
    {M : Matrix ℓ m ℤ} {F : Matrix n m ℤ} {p : n → ℤ} :
    p ∈ intRelationsLattice M F ↔ ∃ q : ℓ → ℤ, p ᵥ* F = q ᵥ* M := by
  rw [mem_intRelationsLattice_iff_mem_rowSpan, mem_rowSpan_iff]
  exact exists_congr fun q => eq_comm

theorem forall_row_mem_intRelationsLattice_iff {ℓ m n k : Type*} [Fintype ℓ] [Fintype n]
    {M : Matrix ℓ m ℤ} {F : Matrix n m ℤ} {P : Matrix k n ℤ} :
    (∀ i : k, P i ∈ intRelationsLattice M F) ↔ ∃ Q : Matrix k ℓ ℤ, P * F = Q * M := by
  simp only [mem_intRelationsLattice_iff]
  constructor
  · intro h
    choose Q hQ using h
    refine ⟨Matrix.of Q, Matrix.ext fun i j => ?_⟩
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (hQ i) j
  · rintro ⟨Q, hQ⟩ i
    refine ⟨Q i, funext fun j => ?_⟩
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (congrFun hQ i) j

theorem ker_le_intRelationsLattice {ℓ m n : Type*} [Fintype n]
    (M : Matrix ℓ m ℤ) (F : Matrix n m ℤ) :
    LinearMap.ker F.vecMulLinear ≤ intRelationsLattice M F := by
  intro p hp
  rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hp
  rw [mem_intRelationsLattice_iff_mem_rowSpan, hp]
  exact Submodule.zero_mem _

theorem intRelationsLattice_reindex_left {ℓ₁ ℓ₂ m n : Type*} [Fintype n]
    (e : ℓ₁ ≃ ℓ₂) (M : Matrix ℓ₁ m ℤ) (F : Matrix n m ℤ) :
    intRelationsLattice (Matrix.reindex e (Equiv.refl m) M) F = intRelationsLattice M F := by
  ext p
  simp only [mem_intRelationsLattice_iff_mem_rowSpan, rowSpan_reindex_self_eq]

theorem intRelationsLattice_quotient_card_dvd {ℓ m n : ℕ}
    {M : Matrix (Fin ℓ) (Fin m) ℤ} (hM : HasFullColRank M) (F : Matrix (Fin n) (Fin m) ℤ) :
    Finite ((Fin n → ℤ) ⧸ intRelationsLattice M F) ∧
      Nat.card ((Fin n → ℤ) ⧸ intRelationsLattice M F) ∣
        Nat.card ((Fin m → ℤ) ⧸ rowSpan M) := by
  have : Finite ((Fin m → ℤ) ⧸ rowSpan M) := (hasFullColRank_iff_finite_quotient M).mp hM
  let g : (Fin n → ℤ) →+ ((Fin m → ℤ) ⧸ rowSpan M) :=
    (Submodule.mkQ (rowSpan M)).toAddMonoidHom.comp F.vecMulLinear.toAddMonoidHom
  have hker : g.ker = (intRelationsLattice M F).toAddSubgroup := by
    ext p
    simp [g, AddMonoidHom.mem_ker, Submodule.Quotient.mk_eq_zero,
      mem_intRelationsLattice_iff_mem_rowSpan]
  let e : ((Fin n → ℤ) ⧸ intRelationsLattice M F) ≃+ ((Fin n → ℤ) ⧸ g.ker) :=
    QuotientAddGroup.quotientAddEquivOfEq hker.symm
  let ψ : ((Fin n → ℤ) ⧸ intRelationsLattice M F) →+ ((Fin m → ℤ) ⧸ rowSpan M) :=
    (QuotientAddGroup.kerLift g).comp e.toAddMonoidHom
  have hψinj : Function.Injective ψ :=
    (QuotientAddGroup.kerLift_injective g).comp e.injective
  have hfin : Finite ((Fin n → ℤ) ⧸ intRelationsLattice M F) := Finite.of_injective ψ hψinj
  have hcard_eq : Nat.card ((Fin n → ℤ) ⧸ intRelationsLattice M F) = Nat.card ψ.range :=
    Nat.card_congr (Equiv.ofBijective ψ.rangeRestrict
      ⟨fun a b hab => hψinj (congrArg Subtype.val hab), ψ.rangeRestrict_surjective⟩)
  exact ⟨hfin, hcard_eq ▸ ⟨ψ.range.index, ψ.range.card_mul_index.symm⟩⟩

theorem intRelationsLattice_finrank {ℓ m n : ℕ}
    {M : Matrix (Fin ℓ) (Fin m) ℤ} (hM : HasFullColRank M) (F : Matrix (Fin n) (Fin m) ℤ) :
    Module.finrank ℤ (intRelationsLattice M F) = n := by
  obtain ⟨d, hdpos, hdmem⟩ := exists_smul_mem_rowSpan_of_hasFullColRank hM
  let L : Submodule ℤ (Fin n → ℤ) := LinearMap.range (LinearMap.lsmul ℤ (Fin n → ℤ) d)
  have hsmul_le : L ≤ intRelationsLattice M F := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.lsmul_apply, mem_intRelationsLattice_iff_mem_rowSpan, Matrix.smul_vecMul]
    exact hdmem (v ᵥ* F)
  have hinj : Function.Injective (LinearMap.lsmul ℤ (Fin n → ℤ) d) := fun u v huv =>
    funext fun i => mul_left_cancel₀ hdpos.ne' (congrFun huv i)
  have h1 := Submodule.finrank_mono hsmul_le
  have h2 := Submodule.finrank_mono (le_top : intRelationsLattice M F ≤ ⊤)
  dsimp only [L] at h1
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at h1
  rw [finrank_top, Module.finrank_fin_fun] at h2
  omega

theorem intRelationsLattice_basis_det_dvd {ℓ m n : ℕ}
    {M : Matrix (Fin ℓ) (Fin m) ℤ} (hM : HasFullColRank M) {F : Matrix (Fin n) (Fin m) ℤ}
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : rowSpan P = intRelationsLattice M F) :
    P.det ≠ 0 ∧
      Nat.card ((Fin n → ℤ) ⧸ rowSpan P) ∣ Nat.card ((Fin m → ℤ) ⧸ rowSpan M) ∧
      P.det.natAbs ∣ Nat.card ((Fin m → ℤ) ⧸ rowSpan M) := by
  have ⟨hfin, hdvd⟩ := intRelationsLattice_quotient_card_dvd hM F
  have hPfin : Finite ((Fin n → ℤ) ⧸ rowSpan P) := hP ▸ hfin
  have hPfull : HasFullColRank P := (hasFullColRank_iff_finite_quotient P).mpr hPfin
  have hPdet : P.det ≠ 0 := (hasFullColRank_square_iff_det_ne_zero P).mp hPfull
  rw [← hP] at hdvd
  refine ⟨hPdet, hdvd, ?_⟩
  rwa [← natCard_quotient_rowSpan_eq_det hPdet]

theorem intRelationsLattice_basis_det_dvd_square {m n : ℕ}
    {M : Matrix (Fin m) (Fin m) ℤ} (hM : M.det ≠ 0) {F : Matrix (Fin n) (Fin m) ℤ}
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : rowSpan P = intRelationsLattice M F) :
    P.det.natAbs ∣ M.det.natAbs := by
  have hfull : HasFullColRank M := (hasFullColRank_square_iff_det_ne_zero M).mpr hM
  have ⟨_, _, hdvd⟩ := intRelationsLattice_basis_det_dvd hfull hP
  rwa [natCard_quotient_rowSpan_eq_det hM] at hdvd

theorem intRelationsLattice_hermiteBasis_existsUnique {ℓ m n : ℕ}
    {M : Matrix (Fin ℓ) (Fin m) ℤ} (hM : HasFullColRank M) (F : Matrix (Fin n) (Fin m) ℤ) :
    ∃! H : Matrix (Fin n) (Fin n) ℤ,
      IsIntHermiteRowForm H ∧ H.det ≠ 0 ∧ rowSpan H = intRelationsLattice M F := by
  obtain ⟨k, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) (intRelationsLattice M F)
  have hrank_eq : k = n := by
    have hk := (Module.finrank_eq_card_basis b).symm
    rw [Fintype.card_fin] at hk
    exact hk.trans (intRelationsLattice_finrank hM F)
  subst k
  let P : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i => (b i).val
  have hPspan : rowSpan P = intRelationsLattice M F := by
    ext v
    constructor
    · intro hv
      obtain ⟨q, rfl⟩ := mem_rowSpan_iff.mp hv
      rw [Matrix.vecMul_eq_sum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).property
    · intro hv
      have hrep := b.sum_repr ⟨v, hv⟩
      refine mem_rowSpan_iff.mpr ⟨fun i => b.repr ⟨v, hv⟩ i, ?_⟩
      have hsum : ∑ i : Fin n, b.repr ⟨v, hv⟩ i • P i = v := by
        have hP_row : ∀ i : Fin n, P i = (b i).val := fun _ => rfl
        have h1 : (intRelationsLattice M F).subtype (∑ i : Fin n, b.repr ⟨v, hv⟩ i • b i) = v :=
          congrArg Subtype.val hrep
        simp only [map_sum, LinearMap.map_smul, Submodule.coe_subtype, ← hP_row] at h1
        exact h1
      ext j
      simpa [Matrix.vecMul_eq_sum] using congrFun hsum j
  have hPfull : HasFullColRank P :=
    (hasFullColRank_iff_finite_quotient P).mpr
      (hPspan ▸ (intRelationsLattice_quotient_card_dvd hM F).1)
  obtain ⟨_, H, ⟨hH, hHdet, hHspan⟩, _⟩ := existsUnique_hermiteBasis_of_hasFullColRank hPfull
  refine ⟨H, ⟨hH, hHdet, hHspan.trans hPspan⟩, ?_⟩
  rintro H' ⟨hH', _, hH'span⟩
  exact (isIntHermiteRowForm_eq_iff_rowSpan_eq hH' hH).mpr
    (hH'span.trans (hHspan.trans hPspan).symm)

theorem rowSpan_eq_intRelationsLattice_iff_minimal_det {ℓ m n : ℕ}
    {M : Matrix (Fin ℓ) (Fin m) ℤ} (hM : HasFullColRank M) {F : Matrix (Fin n) (Fin m) ℤ}
    {P : Matrix (Fin n) (Fin n) ℤ} (hPdet : P.det ≠ 0) :
    rowSpan P = intRelationsLattice M F ↔
      (∃ Q : Matrix (Fin n) (Fin ℓ) ℤ, P * F = Q * M) ∧
        ∀ P' : Matrix (Fin n) (Fin n) ℤ, P'.det ≠ 0 →
          (∃ Q' : Matrix (Fin n) (Fin ℓ) ℤ, P' * F = Q' * M) →
          P.det.natAbs ≤ P'.det.natAbs := by
  obtain ⟨H, ⟨_, hHdet, hHspan⟩, _⟩ := intRelationsLattice_hermiteBasis_existsUnique hM F
  have hHrows : ∃ Q_H : Matrix (Fin n) (Fin ℓ) ℤ, H * F = Q_H * M :=
    forall_row_mem_intRelationsLattice_iff.mp fun i => hHspan ▸ Submodule.subset_span ⟨i, rfl⟩
  have hdvd_of_sub : ∀ {A B : Matrix (Fin n) (Fin n) ℤ}, B.det ≠ 0 →
      rowSpan A ≤ rowSpan B → B.det.natAbs ∣ A.det.natAbs := by
    intro A B hBdet hle
    have hrows : ∀ i : Fin n, ∃ q : Fin n → ℤ, q ᵥ* B = A i := fun i =>
      mem_rowSpan_iff.mp (hle (Submodule.subset_span ⟨i, rfl⟩))
    choose G hG using hrows
    have hA : A = Matrix.of G * B := Matrix.ext fun i j => by
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using (congrFun (hG i) j).symm
    rw [hA, Matrix.det_mul, Int.natAbs_mul]
    exact dvd_mul_left _ _
  constructor
  · intro hP
    refine ⟨forall_row_mem_intRelationsLattice_iff.mp fun i => hP ▸ Submodule.subset_span ⟨i, rfl⟩,
      fun P' hP'det hP'eq => ?_⟩
    have hle : rowSpan P' ≤ rowSpan P := by
      rw [hP, rowSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact forall_row_mem_intRelationsLattice_iff.mpr hP'eq i
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hP'det) (hdvd_of_sub hPdet hle)
  · rintro ⟨hPeq, hmin⟩
    have hPsub : rowSpan P ≤ rowSpan H := by
      rw [hHspan, rowSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact forall_row_mem_intRelationsLattice_iff.mpr hPeq i
    have hdvd : H.det.natAbs ∣ P.det.natAbs := hdvd_of_sub hHdet hPsub
    have hle : P.det.natAbs ≤ H.det.natAbs := hmin H hHdet hHrows
    have hdet_eq : H.det.natAbs = P.det.natAbs :=
      Nat.le_antisymm (Nat.le_of_dvd (Int.natAbs_pos.mpr hPdet) hdvd) hle
    have hle_card : Nat.card ((Fin n → ℤ) ⧸ rowSpan H) = Nat.card ((Fin n → ℤ) ⧸ rowSpan P) := by
      rw [natCard_quotient_rowSpan_eq_det hHdet, natCard_quotient_rowSpan_eq_det hPdet, hdet_eq]
    have hsub_gp : (rowSpan P).toAddSubgroup ≤ (rowSpan H).toAddSubgroup := hPsub
    have hrel := AddSubgroup.relIndex_mul_index hsub_gp
    simp only [AddSubgroup.index_eq_card] at hrel
    have : Finite ((Fin n → ℤ) ⧸ rowSpan P) := finite_quotient_rowSpan_of_det_ne_zero hPdet
    have hpos : 0 < Nat.card ((Fin n → ℤ) ⧸ rowSpan H) := by
      rw [natCard_quotient_rowSpan_eq_det hHdet]
      exact Int.natAbs_pos.mpr hHdet
    have hcardH : Nat.card ((Fin n → ℤ) ⧸ (rowSpan H).toAddSubgroup) =
        Nat.card ((Fin n → ℤ) ⧸ rowSpan H) := rfl
    have hcardP : Nat.card ((Fin n → ℤ) ⧸ (rowSpan P).toAddSubgroup) =
        Nat.card ((Fin n → ℤ) ⧸ rowSpan P) := rfl
    have hrel1 : (rowSpan P).toAddSubgroup.relIndex (rowSpan H).toAddSubgroup = 1 := by
      rw [hcardH, hcardP, hle_card] at hrel
      exact Nat.eq_of_mul_eq_mul_right (hle_card ▸ hpos) (by simpa [one_mul] using hrel)
    have hHeqP : rowSpan P = rowSpan H := by
      apply Submodule.toAddSubgroup_injective
      exact le_antisymm hsub_gp (AddSubgroup.relIndex_eq_one.mp hrel1)
    exact hHeqP.trans hHspan

end RelationsLattice

/-! ### `cmod`, coprimality, Smith massagers (Def 3), Lemma 6, and Lemma 16 -/

section SmithMassager

/-- Column-modulo reduction `cmod(A, S)` replacing each entry `(i, j)` of `A` by `A i j % S j j`
([LabahnStorjohann2026], §2.1, p. 5). -/
@[expose] def cmod {n m : Type*} (A : Matrix n m ℤ) (S : Matrix m m ℤ) : Matrix n m ℤ :=
  Matrix.of fun i j => A i j % S j j

@[simp] theorem cmod_apply {n m : Type*} (A : Matrix n m ℤ) (S : Matrix m m ℤ) (i : n) (j : m) :
    cmod A S i j = A i j % S j j := rfl

theorem cmod_bounds {n m : Type*} {A : Matrix n m ℤ} {S : Matrix m m ℤ}
    (hS : ∀ j : m, 0 < S j j) (i : n) (j : m) :
    0 ≤ cmod A S i j ∧ cmod A S i j < S j j :=
  ⟨Int.emod_nonneg _ (hS j).ne', Int.emod_lt_of_pos _ (hS j)⟩

theorem cmod_eq_add_mul {n m : Type*} [Fintype m]
    (A : Matrix n m ℤ) {S : Matrix m m ℤ} (hdiag : ∀ i j : m, i ≠ j → S i j = 0) :
    ∃ Q : Matrix n m ℤ, cmod A S = A + Q * S := by
  classical
  refine ⟨Matrix.of fun i j => -(A i j / S j j), Matrix.ext fun i j => ?_⟩
  simp only [cmod_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · have hdiv := Int.mul_ediv_add_emod (A i j) (S j j)
    linear_combination hdiv
  · intro k _ hkj
    rw [hdiag k j hkj, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

theorem cmod_cmod {n m : Type*} (A : Matrix n m ℤ) (S : Matrix m m ℤ) :
    cmod (cmod A S) S = cmod A S := by
  ext i j
  exact Int.emod_emod (A i j) (S j j)

/-- Row-lattice coprimality of integer matrices `M` and `F` having the same column dimension:
`ℒ(M) + ℒ(F) = ℤᵐ` ([LabahnStorjohann2026], §2.1 eq. (7), p. 6). -/
@[expose] def AreCoprime {ℓ₁ ℓ₂ m : Type*}
    (M : Matrix ℓ₁ m ℤ) (F : Matrix ℓ₂ m ℤ) : Prop :=
  rowSpan M ⊔ rowSpan F = ⊤

theorem areCoprime_iff_exists_mul {m : Type*} [Fintype m] [DecidableEq m]
    (S W : Matrix m m ℤ) :
    AreCoprime S W ↔ ∃ B Q : Matrix m m ℤ, B * W - 1 = Q * S := by
  rw [AreCoprime, ← rowSpan_fromRows, rowSpan_eq_top_iff]
  constructor
  · rintro ⟨X, hX⟩
    let Q : Matrix m m ℤ := Matrix.of fun i j => -(X i (Sum.inl j))
    let B : Matrix m m ℤ := Matrix.of fun i j => X i (Sum.inr j)
    refine ⟨B, Q, Matrix.ext fun i j => ?_⟩
    have hij := congrFun (congrFun hX i) j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.one_apply] at hij
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, B, Q,
      neg_mul, Finset.sum_neg_distrib]
    linear_combination hij
  · rintro ⟨B, Q, hBW⟩
    refine ⟨Matrix.fromCols (-Q) B, Matrix.ext fun i j => ?_⟩
    have hij := congrFun (congrFun hBW i) j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at hij
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.neg_apply, Matrix.one_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination hij

theorem areCoprime_iff_hermiteBasis_eq_one {ℓ₁ ℓ₂ m : ℕ}
    {M : Matrix (Fin ℓ₁) (Fin m) ℤ} {F : Matrix (Fin ℓ₂) (Fin m) ℤ}
    {T : Matrix (Fin m) (Fin m) ℤ} (hT : IsIntHermiteRowForm T) (hdet : T.det ≠ 0)
    (hspan : rowSpan T = rowSpan M ⊔ rowSpan F) :
    AreCoprime M F ↔ T = 1 := by
  rw [AreCoprime, ← hspan]
  constructor
  · intro htop
    have h1 : IsIntHermiteRowForm (1 : Matrix (Fin m) (Fin m) ℤ) :=
      ((isIntHermiteRowForm_square_iff 1).mpr ⟨fun i j h => by simp [h.ne'],
        fun i => by simp, fun i j h => by simp [h.ne]⟩).1
    have h1span : rowSpan (1 : Matrix (Fin m) (Fin m) ℤ) = ⊤ :=
      (rowSpan_eq_top_iff 1).mpr ⟨1, mul_one 1⟩
    exact (isIntHermiteRowForm_eq_iff_rowSpan_eq hT h1).mpr (htop.trans h1span.symm)
  · rintro rfl
    exact (rowSpan_eq_top_iff 1).mpr ⟨1, mul_one 1⟩

theorem areCoprime_iff_common_right_factor_isUnit {m : ℕ}
    {M F : Matrix (Fin m) (Fin m) ℤ} (hfull : HasFullColRank (Matrix.fromRows M F)) :
    AreCoprime M F ↔ ∀ R M' F' : Matrix (Fin m) (Fin m) ℤ,
      M = M' * R → F = F' * R → IsUnit R.det := by
  constructor
  · intro hcop R M' F' hM hF
    rw [AreCoprime, ← rowSpan_fromRows] at hcop
    have hle : rowSpan (Matrix.fromRows M F) ≤ rowSpan R := by
      rw [hM, hF, ← Matrix.fromRows_mul]
      exact rowSpan_mul_le _ R
    have hRtop : rowSpan R = ⊤ := top_le_iff.mp (hcop.symm.le.trans hle)
    obtain ⟨Q, hQ⟩ := (rowSpan_eq_top_iff R).mp hRtop
    have hdet := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨Q.det, mul_comm Q.det R.det ▸ hdet⟩
  · intro hfac
    have hfull' :
        HasFullColRank (Matrix.reindex finSumFinEquiv (Equiv.refl (Fin m)) (Matrix.fromRows M F)) :=
      (hasFullColRank_reindex finSumFinEquiv (Equiv.refl (Fin m)) _).mpr hfull
    obtain ⟨_, T, ⟨_, hTdet, hTspan⟩, _⟩ := existsUnique_hermiteBasis_of_hasFullColRank hfull'
    rw [rowSpan_reindex_self_eq, rowSpan_fromRows] at hTspan
    have hMsub : rowSpan M ≤ rowSpan T := hTspan.symm ▸ le_sup_left
    have hFsub : rowSpan F ≤ rowSpan T := hTspan.symm ▸ le_sup_right
    have hMfac : ∃ M' : Matrix (Fin m) (Fin m) ℤ, M = M' * T := by
      choose G hG using fun i => mem_rowSpan_iff.mp (hMsub (Submodule.subset_span ⟨i, rfl⟩))
      exact ⟨Matrix.of G, Matrix.ext fun i j => by
        simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using (congrFun (hG i) j).symm⟩
    have hFfac : ∃ F' : Matrix (Fin m) (Fin m) ℤ, F = F' * T := by
      choose G hG using fun i => mem_rowSpan_iff.mp (hFsub (Submodule.subset_span ⟨i, rfl⟩))
      exact ⟨Matrix.of G, Matrix.ext fun i j => by
        simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using (congrFun (hG i) j).symm⟩
    obtain ⟨M', hM'⟩ := hMfac
    obtain ⟨F', hF'⟩ := hFfac
    have hunit : IsUnit T.det := hfac T M' F' hM' hF'
    obtain ⟨T_u, hTu⟩ := (Matrix.isUnit_iff_isUnit_det T).mpr hunit
    rw [AreCoprime, ← hTspan, ← hTu, ← Matrix.mul_one T_u.val, rowSpan_unit_mul]
    exact (rowSpan_eq_top_iff 1).mpr ⟨1, mul_one 1⟩

/-- Nonnegative-diagonal integer Smith normal form predicate on `Fin m × Fin m`. -/
structure IsIntSmithForm {m : ℕ} (M S : Matrix (Fin m) (Fin m) ℤ) : Prop where
  /-- `S` is diagonal. -/
  diag : ∀ i j : Fin m, i ≠ j → S i j = 0
  /-- Diagonal entries are nonnegative. -/
  diag_nonneg : ∀ i : Fin m, 0 ≤ S i i
  /-- Each diagonal entry divides all subsequent diagonal entries. -/
  dvd_of_le : ∀ i j : Fin m, i ≤ j → S i i ∣ S j j
  /-- `M` and `S` are unimodularly equivalent over `ℤ`. -/
  equiv : IsUnimodularEquiv M S

theorem IsIntSmithForm.det_natAbs_eq {m : ℕ} {M S : Matrix (Fin m) (Fin m) ℤ}
    (h : IsIntSmithForm M S) : S.det.natAbs = M.det.natAbs := by
  obtain ⟨U, V, hUV⟩ := h.equiv
  have hdet := congrArg Matrix.det hUV
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hU1 := Int.isUnit_iff_natAbs_eq.mp ((Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit)
  have hV1 := Int.isUnit_iff_natAbs_eq.mp ((Matrix.isUnit_iff_isUnit_det V.val).mp V.isUnit)
  have habs := congrArg Int.natAbs hdet
  simp only [Int.natAbs_mul, hU1, hV1, one_mul, mul_one] at habs
  exact habs.symm

theorem IsIntSmithForm.diag_pos {m : ℕ} {M S : Matrix (Fin m) (Fin m) ℤ}
    (h : IsIntSmithForm M S) (hM : M.det ≠ 0) (i : Fin m) : 0 < S i i := by
  have hSdet : S.det ≠ 0 := fun h0 =>
    hM (Int.natAbs_eq_zero.mp (h.det_natAbs_eq.symm.trans (by rw [h0, Int.natAbs_zero])))
  have hdiag : S = Matrix.diagonal (fun j => S j j) := Matrix.ext fun r c => by
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [h.diag r c hrc, hrc]
  have hprod : ∏ j : Fin m, S j j ≠ 0 := by
    rwa [hdiag, Matrix.det_diagonal] at hSdet
  have hne : S i i ≠ 0 := fun hi0 => hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi0)
  exact lt_of_le_of_ne (h.diag_nonneg i) hne.symm

theorem exists_isIntSmithForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    ∃ S : Matrix (Fin m) (Fin m) ℤ, IsIntSmithForm M S := by
  obtain ⟨P, Q, d, hP, hQ, hPAQ, hdvd⟩ := Cslib.Matrix.SmithNormalForm.exists_smithNormalForm M
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
  obtain ⟨V, hV⟩ := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
  let sgn : Fin m → ℤ := fun i =>
    if 0 ≤ d ⟨i.val, (Nat.min_self m).symm ▸ i.isLt⟩ then 1 else -1
  have hsgn_sq : ∀ i : Fin m, sgn i * sgn i = 1 := fun i => by
    dsimp only [sgn]; split_ifs <;> norm_num
  let D : (Matrix (Fin m) (Fin m) ℤ)ˣ :=
    ⟨Matrix.diagonal sgn, Matrix.diagonal sgn,
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
         congr 1; funext i; exact hsgn_sq i,
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
         congr 1; funext i; exact hsgn_sq i⟩
  let S : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.diagonal fun i => sgn i * d ⟨i.val, (Nat.min_self m).symm ▸ i.isLt⟩
  refine ⟨S, ⟨fun i j hij => Matrix.diagonal_apply_ne _ hij, fun i => ?_, fun i j hij => ?_, ?_⟩⟩
  · dsimp only [S, sgn]
    rw [Matrix.diagonal_apply_eq]
    split_ifs with h <;> linarith
  · simp only [S, Matrix.diagonal_apply_eq]
    obtain ⟨k, hk⟩ := hdvd ⟨i.val, (Nat.min_self m).symm ▸ i.isLt⟩
      ⟨j.val, (Nat.min_self m).symm ▸ j.isLt⟩ hij
    refine ⟨sgn i * sgn j * k, ?_⟩
    calc sgn j * d ⟨j.val, (Nat.min_self m).symm ▸ j.isLt⟩
        = (sgn i * sgn i) * (sgn j * (d ⟨i.val, (Nat.min_self m).symm ▸ i.isLt⟩ * k)) := by
          rw [hsgn_sq i, one_mul, hk]
      _ = (sgn i * d ⟨i.val, (Nat.min_self m).symm ▸ i.isLt⟩) * (sgn i * sgn j * k) := by ring
  · refine ⟨D * U, V, ?_⟩
    rw [Units.val_mul, hU, hV]
    simp only [Matrix.mul_assoc] at hPAQ ⊢
    rw [hPAQ]
    ext i j
    simp only [D, S, Matrix.diagonal_mul, Cslib.Matrix.SmithNormalForm.smithDiagMatrix_min_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hv, hij]

/-- A Smith massager `(S, W)` for a nonsingular integer matrix `M` ([LabahnStorjohann2026],
Definition 3, p. 6): `S` is the Smith form of `M`, `M * W ≡ 0 [mod S]` (i.e., `M * W = Q * S`),
and `W` has a left inverse modulo `S` (`∃ B Q, B * W - 1 = Q * S`). -/
structure IsSmithMassager {m : ℕ} (M S W : Matrix (Fin m) (Fin m) ℤ) : Prop where
  /-- `M` is nonsingular. -/
  nonsingular : M.det ≠ 0
  /-- `S` is the integer Smith normal form of `M`. -/
  smithForm : IsIntSmithForm M S
  /-- `M * W ≡ 0 mod S`. -/
  mul_mod : ∃ Q : Matrix (Fin m) (Fin m) ℤ, M * W = Q * S
  /-- `S` and `W` are coprime (`∃ B, B * W ≡ 1 mod S`). -/
  left_inv_mod : ∃ B Q : Matrix (Fin m) (Fin m) ℤ, B * W - 1 = Q * S

/-- A reduced Smith massager `(S, W)` for `M` additionally has `cmod W S = W`
([LabahnStorjohann2026], §2.2, p. 6). -/
structure IsReducedSmithMassager {m : ℕ} (M S W : Matrix (Fin m) (Fin m) ℤ) : Prop
    extends IsSmithMassager M S W where
  /-- `W` is reduced column-modulo `S`. -/
  reduced : cmod W S = W

theorem IsSmithMassager.cmod {m : ℕ} {M S W : Matrix (Fin m) (Fin m) ℤ}
    (h : IsSmithMassager M S W) : IsReducedSmithMassager M S (cmod W S) := by
  obtain ⟨Q₀, hQ₀⟩ := cmod_eq_add_mul W h.smithForm.diag
  obtain ⟨Q₁, hQ₁⟩ := h.mul_mod
  obtain ⟨B, Q₂, hQ₂⟩ := h.left_inv_mod
  refine ⟨⟨h.nonsingular, h.smithForm, ⟨Q₁ + M * Q₀, ?_⟩, ⟨B, Q₂ + B * Q₀, ?_⟩⟩, cmod_cmod W S⟩
  · rw [hQ₀, Matrix.mul_add, hQ₁, ← Matrix.mul_assoc, ← Matrix.add_mul]
  · rw [hQ₀, Matrix.mul_add, add_sub_right_comm, hQ₂, ← Matrix.mul_assoc, ← Matrix.add_mul]

theorem exists_reducedSmithMassager {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} (hM : M.det ≠ 0) :
    ∃ S W : Matrix (Fin m) (Fin m) ℤ, IsReducedSmithMassager M S W := by
  obtain ⟨S, hS⟩ := exists_isIntSmithForm M
  obtain ⟨U, V, hUV⟩ := hS.equiv
  have hMV : M * V.val = U⁻¹.val * S := by
    calc M * V.val = U⁻¹.val * (U.val * M * V.val) := by
          simp [Matrix.mul_assoc]
      _ = U⁻¹.val * S := by rw [hUV]
  have hbase : IsSmithMassager M S V.val :=
    ⟨hM, hS, ⟨U⁻¹.val, hMV⟩, ⟨V⁻¹.val, 0, by simp⟩⟩
  exact ⟨S, cmod V.val S, hbase.cmod⟩

/-- **Remark 4** ([LabahnStorjohann2026], p. 6): condition (ii) in Definition 3 is equivalent to
coprimality of `S` and `W`. -/
theorem isSmithMassager_iff_coprime {m : ℕ} {M S W : Matrix (Fin m) (Fin m) ℤ} :
    IsSmithMassager M S W ↔
      M.det ≠ 0 ∧ IsIntSmithForm M S ∧
      (∃ Q : Matrix (Fin m) (Fin m) ℤ, M * W = Q * S) ∧ AreCoprime S W := by
  rw [areCoprime_iff_exists_mul]
  exact ⟨fun h => ⟨h.nonsingular, h.smithForm, h.mul_mod, h.left_inv_mod⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- **Lemma 6** (lattice form, [LabahnStorjohann2026], §2.2, p. 6): for any Smith massager
`(S, W)` of `M`, `{v ∈ ℤᵐ | v ∈ ℒ(M)} = {v ∈ ℤᵐ | v W ∈ ℒ(S)}`, i.e.,
`rowSpan M = intRelationsLattice S W`. -/
theorem IsSmithMassager.rowSpan_eq {m : ℕ} {M S W : Matrix (Fin m) (Fin m) ℤ}
    (h : IsSmithMassager M S W) :
    rowSpan M = intRelationsLattice S W := by
  obtain ⟨Q, hMW⟩ := h.mul_mod
  obtain ⟨B, C, hBW⟩ := h.left_inv_mod
  have hSdet : S.det ≠ 0 := fun h0 =>
    h.nonsingular (Int.natAbs_eq_zero.mp (h.smithForm.det_natAbs_eq.symm.trans (by
      rw [h0, Int.natAbs_zero])))
  have hle : rowSpan M ≤ intRelationsLattice S W := by
    intro v hv
    obtain ⟨q, rfl⟩ := mem_rowSpan_iff.mp hv
    rw [mem_intRelationsLattice_iff_mem_rowSpan, Matrix.vecMul_vecMul, hMW,
      ← Matrix.vecMul_vecMul]
    exact mem_rowSpan_iff.mpr ⟨q ᵥ* Q, rfl⟩
  let φ : (Fin m → ℤ) →+ ((Fin m → ℤ) ⧸ rowSpan S) :=
    (Submodule.mkQ (rowSpan S)).toAddMonoidHom.comp W.vecMulLinear.toAddMonoidHom
  have hker : φ.ker = (intRelationsLattice S W).toAddSubgroup := by
    ext v
    simp [φ, AddMonoidHom.mem_ker, Submodule.Quotient.mk_eq_zero,
      mem_intRelationsLattice_iff_mem_rowSpan]
  have hsurj : Function.Surjective φ := fun z => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (rowSpan S) z
    refine ⟨y ᵥ* B, ?_⟩
    change Submodule.Quotient.mk ((y ᵥ* B) ᵥ* W) = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq, Matrix.vecMul_vecMul]
    have hdiff : y ᵥ* (B * W) - y = (y ᵥ* C) ᵥ* S := by
      have h1 : y ᵥ* (B * W - 1) = y ᵥ* (C * S) := congrArg (y ᵥ* ·) hBW
      rw [Matrix.vecMul_sub, Matrix.vecMul_one] at h1
      rw [h1, ← Matrix.vecMul_vecMul]
    rw [hdiff]
    exact mem_rowSpan_iff.mpr ⟨y ᵥ* C, rfl⟩
  have hcard_int : Nat.card ((Fin m → ℤ) ⧸ intRelationsLattice S W) = S.det.natAbs := by
    have heq1 : Nat.card ((Fin m → ℤ) ⧸ intRelationsLattice S W) = Nat.card ((Fin m → ℤ) ⧸ φ.ker) :=
      Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hker.symm).toEquiv
    have heq2 : Nat.card ((Fin m → ℤ) ⧸ φ.ker) = Nat.card ((Fin m → ℤ) ⧸ rowSpan S) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
    rw [heq1, heq2, natCard_quotient_rowSpan_eq_det hSdet]
  have hrel := AddSubgroup.relIndex_mul_index (show (rowSpan M).toAddSubgroup ≤
      (intRelationsLattice S W).toAddSubgroup from hle)
  simp only [AddSubgroup.index_eq_card] at hrel
  have hcardS : Nat.card ((Fin m → ℤ) ⧸ (intRelationsLattice S W).toAddSubgroup) =
      Nat.card ((Fin m → ℤ) ⧸ intRelationsLattice S W) := rfl
  have hcardM : Nat.card ((Fin m → ℤ) ⧸ (rowSpan M).toAddSubgroup) =
      Nat.card ((Fin m → ℤ) ⧸ rowSpan M) := rfl
  rw [hcardS, hcardM, hcard_int, h.smithForm.det_natAbs_eq,
    natCard_quotient_rowSpan_eq_det h.nonsingular] at hrel
  have hpos : 0 < M.det.natAbs := Int.natAbs_pos.mpr h.nonsingular
  have hrel1 : (rowSpan M).toAddSubgroup.relIndex (intRelationsLattice S W).toAddSubgroup = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (by simpa [one_mul] using hrel)
  exact Submodule.toAddSubgroup_injective (le_antisymm hle (AddSubgroup.relIndex_eq_one.mp hrel1))

private theorem IsSmithMassager.smith_det_ne_zero {m : ℕ} {M S W : Matrix (Fin m) (Fin m) ℤ}
    (h : IsSmithMassager M S W) : S.det ≠ 0 := fun h0 =>
  h.nonsingular (Int.natAbs_eq_zero.mp (h.smithForm.det_natAbs_eq.symm.trans (by
    rw [h0, Int.natAbs_zero])))

private theorem map_rat_det_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℤ) (hA : A.det ≠ 0) : IsUnit (A.map (Int.cast : ℤ → ℚ)).det := by
  have hd : (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) := by
    simpa using ((Int.castRingHom ℚ).map_det A).symm
  rw [hd]
  exact Ne.isUnit (Int.cast_ne_zero.mpr hA)

/-- **Lemma 6** (rational minimal-denominator form, [LabahnStorjohann2026], §2.2, p. 6):
for any Smith massager `(S, W)` of `M`, `v M⁻¹ ∈ ℤᵐ ↔ v W S⁻¹ ∈ ℤᵐ`, and a nonsingular
integer matrix `P` clears the denominators of `W S⁻¹` iff `P = Q M`, whence `|det M| ∣ |det P|`. -/
theorem IsSmithMassager.vecMul_inv_mem_int_iff {m : ℕ} {M S W : Matrix (Fin m) (Fin m) ℤ}
    (h : IsSmithMassager M S W) (v : Fin m → ℤ) :
    (∃ u : Fin m → ℤ,
      (fun j => (v j : ℚ)) ᵥ* (M.map (Int.cast : ℤ → ℚ))⁻¹ = fun j => (u j : ℚ)) ↔
      (∃ u : Fin m → ℤ,
        (fun j => (v j : ℚ)) ᵥ*
          (W.map (Int.cast : ℤ → ℚ) * (S.map (Int.cast : ℤ → ℚ))⁻¹) =
          fun j => (u j : ℚ)) := by
  have hMunit : IsUnit (M.map (Int.cast : ℤ → ℚ)).det := map_rat_det_isUnit M h.nonsingular
  have hSunit : IsUnit (S.map (Int.cast : ℤ → ℚ)).det :=
    map_rat_det_isUnit S h.smith_det_ne_zero
  have hMiff : (∃ u : Fin m → ℤ,
      (fun j => (v j : ℚ)) ᵥ* (M.map (Int.cast : ℤ → ℚ))⁻¹ = fun j => (u j : ℚ)) ↔
      v ∈ rowSpan M := by
    rw [mem_rowSpan_iff]
    refine exists_congr fun u => ?_
    constructor <;> intro hu
    · have hmul := congrArg (· ᵥ* M.map (Int.cast : ℤ → ℚ)) hu
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hMunit, Matrix.vecMul_one] at hmul
      ext j
      exact Int.cast_injective (α := ℚ) (by
        simpa [Matrix.vecMul, dotProduct] using (congrFun hmul j).symm)
    · have hcast : (fun j => (v j : ℚ)) =
          (fun j => (u j : ℚ)) ᵥ* M.map (Int.cast : ℤ → ℚ) := by
        rw [← hu]
        ext j
        simp [Matrix.vecMul, dotProduct]
      rw [hcast, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hMunit, Matrix.vecMul_one]
  have hSiff : (∃ u : Fin m → ℤ,
      (fun j => (v j : ℚ)) ᵥ* (W.map (Int.cast : ℤ → ℚ) * (S.map (Int.cast : ℤ → ℚ))⁻¹) =
        fun j => (u j : ℚ)) ↔ v ∈ intRelationsLattice S W := by
    rw [mem_intRelationsLattice_iff]
    refine exists_congr fun u => ?_
    constructor <;> intro hu
    · have hmul := congrArg (· ᵥ* S.map (Int.cast : ℤ → ℚ)) hu
      rw [Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSunit,
        Matrix.mul_one] at hmul
      ext j
      exact Int.cast_injective (α := ℚ) (by
        simpa [Matrix.vecMul, dotProduct] using congrFun hmul j)
    · have h1 : (fun j => (v j : ℚ)) ᵥ* W.map (Int.cast : ℤ → ℚ) =
          (fun j => (u j : ℚ)) ᵥ* S.map (Int.cast : ℤ → ℚ) := by
        ext j
        have hj := congrArg (Int.cast : ℤ → ℚ) (congrFun hu j)
        simpa [Matrix.vecMul, dotProduct] using hj
      have h2 := congrArg (· ᵥ* (S.map (Int.cast : ℤ → ℚ))⁻¹) h1
      simpa [Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSunit,
        Matrix.mul_one] using h2
  rw [hMiff, hSiff, h.rowSpan_eq]

theorem IsSmithMassager.minimal_denominator {m : ℕ} {M S W P : Matrix (Fin m) (Fin m) ℤ}
    (h : IsSmithMassager M S W) :
    ((∃ Q : Matrix (Fin m) (Fin m) ℤ,
      P.map (Int.cast : ℤ → ℚ) * (W.map (Int.cast : ℤ → ℚ) * (S.map (Int.cast : ℤ → ℚ))⁻¹) =
        Q.map (Int.cast : ℤ → ℚ)) ↔
      ∃ Q : Matrix (Fin m) (Fin m) ℤ, P = Q * M) ∧
      ((∃ Q : Matrix (Fin m) (Fin m) ℤ,
        P.map (Int.cast : ℤ → ℚ) * (W.map (Int.cast : ℤ → ℚ) * (S.map (Int.cast : ℤ → ℚ))⁻¹) =
          Q.map (Int.cast : ℤ → ℚ)) → M.det.natAbs ∣ P.det.natAbs) := by
  have hSunit : IsUnit (S.map (Int.cast : ℤ → ℚ)).det :=
    map_rat_det_isUnit S h.smith_det_ne_zero
  have hiff : (∃ Q : Matrix (Fin m) (Fin m) ℤ,
      P.map (Int.cast : ℤ → ℚ) * (W.map (Int.cast : ℤ → ℚ) * (S.map (Int.cast : ℤ → ℚ))⁻¹) =
        Q.map (Int.cast : ℤ → ℚ)) ↔ ∃ Q : Matrix (Fin m) (Fin m) ℤ, P = Q * M := by
    have h1 : (∃ Q : Matrix (Fin m) (Fin m) ℤ,
        P.map (Int.cast : ℤ → ℚ) * (W.map (Int.cast : ℤ → ℚ) * (S.map (Int.cast : ℤ → ℚ))⁻¹) =
          Q.map (Int.cast : ℤ → ℚ)) ↔ ∀ i : Fin m, P i ∈ intRelationsLattice S W := by
      rw [forall_row_mem_intRelationsLattice_iff]
      constructor
      · rintro ⟨Q, hQ⟩
        refine ⟨Q, Matrix.ext fun i j => ?_⟩
        have hmul := congrArg (· * S.map (Int.cast : ℤ → ℚ)) hQ
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSunit,
          Matrix.mul_one] at hmul
        exact Int.cast_injective (α := ℚ) (by
          simpa [Matrix.mul_apply] using congrFun (congrFun hmul i) j)
      · rintro ⟨Q, hQ⟩
        refine ⟨Q, ?_⟩
        have hcast : P.map (Int.cast : ℤ → ℚ) * W.map (Int.cast : ℤ → ℚ) =
            Q.map (Int.cast : ℤ → ℚ) * S.map (Int.cast : ℤ → ℚ) := by
          have hPW : (P * W).map (Int.castRingHom ℚ) = (Q * S).map (Int.castRingHom ℚ) := by
            rw [hQ]
          rw [Matrix.map_mul, Matrix.map_mul] at hPW
          exact hPW
        have hmul := congrArg (· * (S.map (Int.cast : ℤ → ℚ))⁻¹) hcast
        simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSunit, Matrix.mul_one] using hmul
    rw [h1]
    simp only [← h.rowSpan_eq, mem_rowSpan_iff]
    constructor
    · intro hrow
      choose Q hQ using hrow
      exact ⟨Matrix.of Q, Matrix.ext fun i j => by
        simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using (congrFun (hQ i) j).symm⟩
    · rintro ⟨Q, rfl⟩ i
      exact ⟨Q i, funext fun j => by simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]⟩
  refine ⟨hiff, fun hcl => ?_⟩
  obtain ⟨Q, rfl⟩ := hiff.mp hcl
  rw [Matrix.det_mul, Int.natAbs_mul]
  exact dvd_mul_left _ _

/-- **Lemma 16** ([LabahnStorjohann2026], §3.2.1, p. 10): if `(S, W)` is a Smith massager for
nonsingular `M`, then `ℛ(M, F) = ℛ(S, F * W)`. -/
theorem intRelationsLattice_smithMassager {n : Type*} [Fintype n] {m : ℕ}
    {M S W : Matrix (Fin m) (Fin m) ℤ} (F : Matrix n (Fin m) ℤ)
    (h : IsSmithMassager M S W) :
    intRelationsLattice M F = intRelationsLattice S (F * W) := by
  ext p
  simp only [mem_intRelationsLattice_iff_mem_rowSpan, ← Matrix.vecMul_vecMul, h.rowSpan_eq]

end SmithMassager

/-! ### Structural transformations and reduction rules (Lemmas 13, 14, 15, 17, 18) -/

section Transformations

/-- **Lemma 14(1)** ([LabahnStorjohann2026], §3.2, p. 9): `ℛ(M, F) = ℛ(M', F)` whenever
`ℒ(M') = ℒ(M)`. -/
theorem intRelationsLattice_congr_rowSpan {ℓ₁ ℓ₂ m n : Type*} [Fintype n]
    {M₁ : Matrix ℓ₁ m ℤ} {M₂ : Matrix ℓ₂ m ℤ} (hspan : rowSpan M₁ = rowSpan M₂)
    (F : Matrix n m ℤ) :
    intRelationsLattice M₁ F = intRelationsLattice M₂ F := by
  simp only [intRelationsLattice, hspan]

/-- **Lemma 14(2)** ([LabahnStorjohann2026], §3.2, p. 9): `ℛ(M, F) = ℛ(M, F + Q * M)` for any
integer matrix `Q`. -/
theorem intRelationsLattice_add_mul {ℓ m n : Type*} [Fintype ℓ] [Fintype n]
    (M : Matrix ℓ m ℤ) (F : Matrix n m ℤ) (Q : Matrix n ℓ ℤ) :
    intRelationsLattice M (F + Q * M) = intRelationsLattice M F := by
  ext p
  simp only [mem_intRelationsLattice_iff_mem_rowSpan, Matrix.vecMul_add, ← Matrix.vecMul_vecMul]
  have hQ : (p ᵥ* Q) ᵥ* M ∈ rowSpan M := mem_rowSpan_iff.mpr ⟨p ᵥ* Q, rfl⟩
  exact Submodule.add_mem_iff_left _ hQ

private theorem vecMul_cast_rat_eq {a m k : Type*} [Fintype a] [Fintype m]
    (u : a → ℤ) (A : Matrix a m ℤ) (R : Matrix m k ℚ) (AR : Matrix a k ℤ)
    (hAR : A.map (Int.cast : ℤ → ℚ) * R = AR.map (Int.cast : ℤ → ℚ)) :
    (fun j => ((u ᵥ* AR) j : ℚ)) = (fun j => ((u ᵥ* A) j : ℚ)) ᵥ* R := by
  have hA : (fun j => ((u ᵥ* A) j : ℚ)) =
      (fun i => (u i : ℚ)) ᵥ* A.map (Int.cast : ℤ → ℚ) := by
    ext j; simp [Matrix.vecMul, dotProduct]
  rw [hA, Matrix.vecMul_vecMul, hAR]
  ext j; simp [Matrix.vecMul, dotProduct]

/-- **Lemma 14(3)** (rational-multiplier remark, [LabahnStorjohann2026], §3.2, p. 9):
`ℛ(M, F) = ℛ(MR, FR)` whenever `R` over `ℚ` has injective `vecMulLinear` and `M R = MR`,
`F R = FR` remain integral. -/
theorem intRelationsLattice_mul_right_rat {ℓ m k n : Type*}
    [Finite ℓ] [Fintype m] [Fintype n]
    (M : Matrix ℓ m ℤ) (F : Matrix n m ℤ) (R : Matrix m k ℚ)
    (MR : Matrix ℓ k ℤ) (FR : Matrix n k ℤ)
    (hRinj : Function.Injective R.vecMulLinear)
    (hMR : M.map (Int.cast : ℤ → ℚ) * R = MR.map (Int.cast : ℤ → ℚ))
    (hFR : F.map (Int.cast : ℤ → ℚ) * R = FR.map (Int.cast : ℤ → ℚ)) :
    intRelationsLattice MR FR = intRelationsLattice M F := by
  have := Fintype.ofFinite ℓ
  ext p
  simp only [mem_intRelationsLattice_iff]
  refine exists_congr fun q => ?_
  have hLHS : (fun j => ((p ᵥ* FR) j : ℚ)) = (fun j => ((p ᵥ* F) j : ℚ)) ᵥ* R :=
    vecMul_cast_rat_eq p F R FR hFR
  have hRHS : (fun j => ((q ᵥ* MR) j : ℚ)) = (fun j => ((q ᵥ* M) j : ℚ)) ᵥ* R :=
    vecMul_cast_rat_eq q M R MR hMR
  constructor
  · intro heq
    have hqeq : (fun j => ((p ᵥ* FR) j : ℚ)) = fun j => ((q ᵥ* MR) j : ℚ) :=
      funext fun j => congrArg Int.cast (congrFun heq j)
    rw [hLHS, hRHS] at hqeq
    exact funext fun j => Int.cast_injective (α := ℚ) (congrFun (hRinj hqeq) j)
  · intro heq
    have hqeq : (fun j => ((p ᵥ* F) j : ℚ)) = fun j => ((q ᵥ* M) j : ℚ) :=
      funext fun j => congrArg Int.cast (congrFun heq j)
    have hR := congrArg R.vecMulLinear hqeq
    rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, ← hLHS, ← hRHS] at hR
    exact funext fun j => Int.cast_injective (α := ℚ) (congrFun hR j)

/-- **Lemma 14(3)** (integer nonsingular multiplier, [LabahnStorjohann2026], §3.2, p. 9):
`ℛ(M, F) = ℛ(M * R, F * R)` whenever `R` is nonsingular (`R.det ≠ 0`). -/
theorem intRelationsLattice_mul_right {ℓ m n : Type*}
    [Finite ℓ] [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix ℓ m ℤ) (F : Matrix n m ℤ) (R : Matrix m m ℤ) (hR : R.det ≠ 0) :
    intRelationsLattice (M * R) (F * R) = intRelationsLattice M F := by
  have := Fintype.ofFinite ℓ
  have hRQ : Function.Injective (R.map (Int.cast : ℤ → ℚ)).vecMulLinear :=
    Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (map_rat_det_isUnit R hR))
  exact intRelationsLattice_mul_right_rat M F (R.map Int.cast) (M * R) (F * R) hRQ
    (Matrix.ext fun i j => by simp [Matrix.mul_apply])
    (Matrix.ext fun i j => by simp [Matrix.mul_apply])

/-- **Lemma 14(4)** ([LabahnStorjohann2026], §3.2, p. 9):
`ℛ(M, F) = ℛ(diag(M', M), [0 | F])`. -/
theorem intRelationsLattice_fromBlocks_zeroLeft {ℓ' ℓ m' m n : Type*} [Fintype n]
    (M' : Matrix ℓ' m' ℤ) (M : Matrix ℓ m ℤ) (F : Matrix n m ℤ) :
    intRelationsLattice (Matrix.fromBlocks M' 0 0 M) (Matrix.fromCols 0 F) =
      intRelationsLattice M F := by
  ext p
  simp only [mem_intRelationsLattice_iff_mem_rowSpan]
  have hp : p ᵥ* Matrix.fromCols (0 : Matrix n m' ℤ) F = Sum.elim (0 : m' → ℤ) (p ᵥ* F) := by
    ext (j' | j) <;> simp [Matrix.vecMul, dotProduct, Matrix.fromCols]
  rw [hp]
  constructor
  · intro hv
    have hπ : ∀ w ∈ rowSpan (Matrix.fromBlocks M' 0 0 M), (w ∘ Sum.inr) ∈ rowSpan M := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨i' | i, rfl⟩
        · rw [show (Matrix.fromBlocks M' 0 0 M (Sum.inl i')) ∘ Sum.inr = 0 from
            funext fun j => by simp [Matrix.fromBlocks]]
          exact (rowSpan M).zero_mem
        · rw [show (Matrix.fromBlocks M' 0 0 M (Sum.inr i)) ∘ Sum.inr = M i from
            funext fun j => by simp [Matrix.fromBlocks]]
          exact Submodule.subset_span ⟨i, rfl⟩
      | zero => exact (rowSpan M).zero_mem
      | add _ _ _ _ hx hy => exact (rowSpan M).add_mem hx hy
      | smul _ _ _ hx => exact (rowSpan M).smul_mem _ hx
    exact hπ _ hv
  · intro hv
    have hsum : ∀ v ∈ rowSpan M,
        Sum.elim (0 : m' → ℤ) v ∈ rowSpan (Matrix.fromBlocks M' 0 0 M) := by
      intro v hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨i, rfl⟩ := h
        rw [show Sum.elim (0 : m' → ℤ) (M i) = Matrix.fromBlocks M' 0 0 M (Sum.inr i) from by
          ext (j' | j) <;> simp [Matrix.fromBlocks]]
        exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
      | zero =>
        rw [show Sum.elim (0 : m' → ℤ) (0 : m → ℤ) = 0 from by ext (j' | j) <;> simp]
        exact Submodule.zero_mem _
      | add u v _ _ hu hv' =>
        rw [show Sum.elim (0 : m' → ℤ) (u + v) =
            Sum.elim (0 : m' → ℤ) u + Sum.elim (0 : m' → ℤ) v from by ext (j' | j) <;> simp]
        exact Submodule.add_mem _ hu hv'
      | smul c u _ hu =>
        rw [show Sum.elim (0 : m' → ℤ) (c • u) = c • Sum.elim (0 : m' → ℤ) u from by
          ext (j' | j) <;> simp]
        exact Submodule.smul_mem _ c hu
    exact hsum (p ᵥ* F) hv

/-- **Lemma 14(5)** (explicit membership form, [LabahnStorjohann2026], §3.2, p. 9):
`p ∈ ℛ([M₁; M₂], F)` iff there exists `r` with `Sum.elim p r ∈ ℛ(M₁, [F; M₂])`. -/
theorem mem_intRelationsLattice_fromRows_iff {ℓ₁ ℓ₂ m n : Type*}
    [Fintype ℓ₂] [Fintype n]
    (M₁ : Matrix ℓ₁ m ℤ) (M₂ : Matrix ℓ₂ m ℤ) (F : Matrix n m ℤ) (p : n → ℤ) :
    p ∈ intRelationsLattice (Matrix.fromRows M₁ M₂) F ↔
      ∃ r : ℓ₂ → ℤ, Sum.elim p r ∈ intRelationsLattice M₁ (Matrix.fromRows F M₂) := by
  simp only [mem_intRelationsLattice_iff_mem_rowSpan, rowSpan_fromRows, Submodule.mem_sup,
    mem_rowSpan_iff]
  constructor
  · rintro ⟨v₁, hv₁, _, ⟨q₂, rfl⟩, hsum⟩
    refine ⟨-q₂, ?_⟩
    rw [Matrix.sumElim_vecMul_fromRows, Matrix.neg_vecMul]
    rw [show p ᵥ* F + -(q₂ ᵥ* M₂) = v₁ from funext fun j => by
      have hj := congrFun hsum j
      simp only [Pi.add_apply, Pi.neg_apply] at hj ⊢
      linarith]
    exact hv₁
  · rintro ⟨r, hr⟩
    refine ⟨_, hr, (-r) ᵥ* M₂, ⟨-r, rfl⟩, ?_⟩
    rw [Matrix.sumElim_vecMul_fromRows] at hr ⊢
    rw [Matrix.neg_vecMul]
    ext j
    simp only [Pi.add_apply, Pi.neg_apply]
    ring

/-- **Lemma 14(5)** (projection form, [LabahnStorjohann2026], §3.2, p. 9):
`ℛ([M₁; M₂], F) = ℛ(M₁, [F; M₂]) * [Iₙ; 0]`. -/
theorem intRelationsLattice_fromRows {ℓ₁ ℓ₂ m n : Type*}
    [Fintype ℓ₂] [Fintype n] [DecidableEq n]
    (M₁ : Matrix ℓ₁ m ℤ) (M₂ : Matrix ℓ₂ m ℤ) (F : Matrix n m ℤ) :
    intRelationsLattice (Matrix.fromRows M₁ M₂) F =
      Submodule.map (Matrix.fromRows (1 : Matrix n n ℤ) (0 : Matrix ℓ₂ n ℤ)).vecMulLinear
        (intRelationsLattice M₁ (Matrix.fromRows F M₂)) := by
  ext p
  rw [mem_intRelationsLattice_fromRows_iff, Submodule.mem_map]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨Sum.elim p r, hr, ?_⟩
    rw [Matrix.vecMulLinear_apply, Matrix.sumElim_vecMul_fromRows, Matrix.vecMul_one,
      Matrix.vecMul_zero, add_zero]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w ∘ Sum.inr, ?_⟩
    have heq :
        Sum.elim (w ᵥ* Matrix.fromRows (1 : Matrix n n ℤ) (0 : Matrix ℓ₂ n ℤ))
          (w ∘ Sum.inr) = w := by
      ext (i | i) <;> simp [Matrix.vecMul_fromRows]
    rwa [Matrix.vecMulLinear_apply, heq]

theorem rowSpan_fst_of_fromBlocks_upper_eq {ℓ m n : ℕ}
    {M : Matrix (Fin ℓ) (Fin m) ℤ} (F : Matrix (Fin n) (Fin m) ℤ)
    {T : Matrix (Fin m) (Fin m) ℤ} {X : Matrix (Fin m) (Fin n) ℤ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hblk : rowSpan (Matrix.fromBlocks T X 0 H) =
      rowSpan (Matrix.fromBlocks M 0 F (1 : Matrix (Fin n) (Fin n) ℤ))) :
    rowSpan T = rowSpan M ⊔ rowSpan F := by
  ext w
  rw [Submodule.mem_sup, mem_rowSpan_iff]
  constructor
  · rintro ⟨u, rfl⟩
    have hmem : (Sum.elim u 0 ᵥ* Matrix.fromBlocks T X 0 H) ∈
        rowSpan (Matrix.fromBlocks M 0 F (1 : Matrix (Fin n) (Fin n) ℤ)) := by
      rw [← hblk]
      exact mem_rowSpan_iff.mpr ⟨_, rfl⟩
    obtain ⟨qp, hqp⟩ := mem_rowSpan_iff.mp hmem
    refine ⟨qp ∘ Sum.inl ᵥ* M, mem_rowSpan_iff.mpr ⟨_, rfl⟩,
      qp ∘ Sum.inr ᵥ* F, mem_rowSpan_iff.mpr ⟨_, rfl⟩, funext fun j => ?_⟩
    have hj := congrFun hqp (Sum.inl j)
    simpa [Matrix.vecMul, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type] using hj
  · rintro ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    obtain ⟨q, rfl⟩ := mem_rowSpan_iff.mp hv₁
    obtain ⟨p, rfl⟩ := mem_rowSpan_iff.mp hv₂
    have hmem : (Sum.elim q p ᵥ* Matrix.fromBlocks M 0 F (1 : Matrix (Fin n) (Fin n) ℤ)) ∈
        rowSpan (Matrix.fromBlocks T X 0 H) := by
      rw [hblk]
      exact mem_rowSpan_iff.mpr ⟨_, rfl⟩
    obtain ⟨uv, huv⟩ := mem_rowSpan_iff.mp hmem
    refine ⟨uv ∘ Sum.inl, funext fun j => ?_⟩
    have hj := congrFun huv (Sum.inl j)
    simpa [Matrix.vecMul, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type] using hj

theorem rowSpan_snd_of_fromBlocks_relations {ℓ m n : ℕ}
    {M : Matrix (Fin ℓ) (Fin m) ℤ} (F : Matrix (Fin n) (Fin m) ℤ)
    {T : Matrix (Fin m) (Fin m) ℤ} {X : Matrix (Fin m) (Fin n) ℤ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hTdet : T.det ≠ 0)
    (hblk : rowSpan (Matrix.fromBlocks T X 0 H) =
      rowSpan (Matrix.fromBlocks M 0 F (1 : Matrix (Fin n) (Fin n) ℤ))) :
    rowSpan H = intRelationsLattice M F := by
  ext p
  rw [mem_rowSpan_iff, mem_intRelationsLattice_iff]
  constructor
  · rintro ⟨v, rfl⟩
    have hmem : (Sum.elim 0 v ᵥ* Matrix.fromBlocks T X 0 H) ∈
        rowSpan (Matrix.fromBlocks M 0 F (1 : Matrix (Fin n) (Fin n) ℤ)) := by
      rw [← hblk]
      exact mem_rowSpan_iff.mpr ⟨_, rfl⟩
    obtain ⟨qp, hqp⟩ := mem_rowSpan_iff.mp hmem
    have hfst : ∀ j, (qp ∘ Sum.inl ᵥ* M) j + (qp ∘ Sum.inr ᵥ* F) j = 0 := fun j => by
      have hj := congrFun hqp (Sum.inl j)
      simpa [Matrix.vecMul, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type] using hj
    have hsnd : qp ∘ Sum.inr = v ᵥ* H := funext fun j => by
      have hj := congrFun hqp (Sum.inr j)
      simpa [Matrix.vecMul, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type,
        Matrix.one_apply] using hj
    refine ⟨-(qp ∘ Sum.inl), funext fun j => ?_⟩
    have h1 := hfst j
    rw [hsnd] at h1
    rw [Matrix.neg_vecMul]
    simp only [Pi.neg_apply] at h1 ⊢
    linarith
  · rintro ⟨q, hq⟩
    have hmem : (Sum.elim (-q) p ᵥ* Matrix.fromBlocks M 0 F (1 : Matrix (Fin n) (Fin n) ℤ)) ∈
        rowSpan (Matrix.fromBlocks T X 0 H) := by
      rw [hblk]
      exact mem_rowSpan_iff.mpr ⟨_, rfl⟩
    obtain ⟨uv, huv⟩ := mem_rowSpan_iff.mp hmem
    have hfst : uv ∘ Sum.inl ᵥ* T = 0 := funext fun j => by
      have hj := congrFun huv (Sum.inl j)
      have hqj := congrFun hq j
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero] at hj
      have hneg : (∑ k : Fin ℓ, (-q) k * M k j) = -∑ k : Fin ℓ, q k * M k j := by
        simp [neg_mul, Finset.sum_neg_distrib]
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Function.comp_apply] at hqj ⊢
      linarith [hj, hqj, hneg]
    have hu0 : uv ∘ Sum.inl = 0 := by
      have hT' : HasFullColRank Tᵀ :=
        (hasFullColRank_square_iff_det_ne_zero Tᵀ).mpr (by simpa using hTdet)
      exact (hasFullColRank_iff_forall Tᵀ).mp hT' _ (by simpa [Matrix.mulVec_transpose] using hfst)
    refine ⟨uv ∘ Sum.inr, funext fun j => ?_⟩
    have hj := congrFun huv (Sum.inr j)
    have hu0' : ∀ a₁, uv (Sum.inl a₁) = 0 := congrFun hu0
    simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hu0'] using hj

/-- **Lemma 13** ([LabahnStorjohann2026], §3.1 eq. (9), p. 8): for full-column-rank `M` and any
`F`, `[M 0; F I]` has full column rank `m + n`, and its Hermite basis has block upper-triangular
shape `[T X; 0 H]` where `T` and `H` are square Hermite bases with `ℒ(T) = ℒ(M) + ℒ(F)` and
`ℒ(H) = ℛ(M, F)`. -/
theorem hermiteBasis_fromBlocks_relations {ℓ m n : ℕ}
    {M : Matrix (Fin ℓ) (Fin m) ℤ} (hM : HasFullColRank M) (F : Matrix (Fin n) (Fin m) ℤ) :
    let A := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks M 0 F (1 : Matrix (Fin n) (Fin n) ℤ))
    HasFullColRank A ∧ ∃ (T : Matrix (Fin m) (Fin m) ℤ) (X : Matrix (Fin m) (Fin n) ℤ)
      (H : Matrix (Fin n) (Fin n) ℤ),
      let B := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks T X 0 H)
      IsIntHermiteRowForm T ∧ T.det ≠ 0 ∧
      IsIntHermiteRowForm H ∧ H.det ≠ 0 ∧
      IsIntHermiteRowForm B ∧ B.det ≠ 0 ∧
      rowSpan B = rowSpan A ∧
      rowSpan T = rowSpan M ⊔ rowSpan F ∧
      rowSpan H = intRelationsLattice M F := by
  intro A
  have hA_blocks : HasFullColRank (Matrix.fromBlocks M 0 F (1 : Matrix (Fin n) (Fin n) ℤ)) := by
    rw [hasFullColRank_iff_forall]
    intro x hx
    have hx1 : x ∘ Sum.inl = 0 :=
      (hasFullColRank_iff_forall M).mp hM (x ∘ Sum.inl) (funext fun i => by
        simpa [Matrix.fromBlocks_mulVec] using congrFun hx (Sum.inl i))
    have hx2 : x ∘ Sum.inr = 0 := funext fun i => by
      have hi := congrFun hx (Sum.inr i)
      simpa [Matrix.fromBlocks_mulVec, hx1] using hi
    exact funext fun | Sum.inl i => congrFun hx1 i | Sum.inr i => congrFun hx2 i
  have hA : HasFullColRank A :=
    (hasFullColRank_reindex finSumFinEquiv finSumFinEquiv _).mpr hA_blocks
  obtain ⟨_, K, ⟨hK, hKdet, hKspan⟩, _⟩ := existsUnique_hermiteBasis_of_hasFullColRank hA
  obtain ⟨hKlow, hKpos, hKabove⟩ := (isIntHermiteRowForm_square_iff K).mp ⟨hK, hKdet⟩
  let Kblk := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm K
  let T := Kblk.toBlocks₁₁; let X := Kblk.toBlocks₁₂; let H := Kblk.toBlocks₂₂
  have hZ : Kblk.toBlocks₂₁ = 0 := Matrix.ext fun i j => by
    have hlt : finSumFinEquiv (Sum.inl j) < finSumFinEquiv (Sum.inr i) := by
      simp only [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd]
      omega
    exact hKlow (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) hlt
  have hB_eq : Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks T X 0 H) = K := by
    rw [← hZ, Matrix.fromBlocks_toBlocks]
    ext i j; simp [Kblk]
  have hltL : ∀ {a b : Fin m}, a < b →
      @finSumFinEquiv m n (Sum.inl a) < @finSumFinEquiv m n (Sum.inl b) := fun {a b} hab => by
    simp only [Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd]
    exact hab
  have hltR : ∀ {a b : Fin n}, a < b →
      @finSumFinEquiv m n (Sum.inr a) < @finSumFinEquiv m n (Sum.inr b) := fun {a b} hab => by
    simp only [Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd]
    exact Nat.add_lt_add_left hab m
  have hT_form : IsIntHermiteRowForm T ∧ T.det ≠ 0 := by
    refine (isIntHermiteRowForm_square_iff T).mpr
      ⟨fun i j hij => hKlow _ _ (hltL hij), fun i => hKpos (finSumFinEquiv (Sum.inl i)),
        fun i j hij => hKabove _ _ (hltL hij)⟩
  have hH_form : IsIntHermiteRowForm H ∧ H.det ≠ 0 := by
    refine (isIntHermiteRowForm_square_iff H).mpr
      ⟨fun i j hij => hKlow _ _ (hltR hij), fun i => hKpos (finSumFinEquiv (Sum.inr i)),
        fun i j hij => hKabove _ _ (hltR hij)⟩
  have hblk_span : rowSpan (Matrix.fromBlocks T X 0 H) =
      rowSpan (Matrix.fromBlocks M 0 F (1 : Matrix (Fin n) (Fin n) ℤ)) := by
    ext v
    have hv := SetLike.ext_iff.mp hKspan (v ∘ finSumFinEquiv.symm)
    rw [← hB_eq, mem_rowSpan_reindex_iff] at hv
    have hv2 := hv.trans
      (mem_rowSpan_reindex_iff finSumFinEquiv finSumFinEquiv _ (v ∘ finSumFinEquiv.symm))
    simpa [Function.comp_def] using hv2
  refine ⟨hA, T, X, H, ?_⟩
  rw [hB_eq]
  exact ⟨hT_form.1, hT_form.2, hH_form.1, hH_form.2, hK, hKdet, hKspan,
    rowSpan_fst_of_fromBlocks_upper_eq F hblk_span,
    rowSpan_snd_of_fromBlocks_relations F hT_form.2 hblk_span⟩

/-- **Lemma 15(1)** ([LabahnStorjohann2026], §3.2.1, p. 9): replacing `M` by its Hermite basis
`T` preserves `ℛ(M, F) = ℛ(T, F)`. -/
theorem intRelationsLattice_hermiteBasis {ℓ m n : ℕ}
    {M : Matrix (Fin ℓ) (Fin m) ℤ} {T : Matrix (Fin m) (Fin m) ℤ}
    (hspan : rowSpan T = rowSpan M) (F : Matrix (Fin n) (Fin m) ℤ) :
    intRelationsLattice M F = intRelationsLattice T F :=
  intRelationsLattice_congr_rowSpan hspan.symm F

/-- **Lemma 15(2)** ([LabahnStorjohann2026], §3.2.1, p. 10): given a square nonsingular Hermite
basis `T` and any `F`, there is a unique `Fbar` congruent to `F` modulo rows of `T` and
column-reduced `0 ≤ Fbar i j < T j j`, `[I F; 0 T]` has Hermite normal form `[I Fbar; 0 T]`,
and `ℛ(T, F) = ℛ(T, Fbar)`. -/
theorem exists_reduced_mod_hermiteBasis {n m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℤ} (hT : IsIntHermiteRowForm T) (hdet : T.det ≠ 0)
    (F : Matrix (Fin n) (Fin m) ℤ) :
    ∃ Q : Matrix (Fin n) (Fin m) ℤ,
      ∀ (i : Fin n) (j : Fin m), 0 ≤ (F + Q * T) i j ∧ (F + Q * T) i j < T j j := by
  obtain ⟨hTlow, hTpos, _⟩ := (isIntHermiteRowForm_square_iff T).mp ⟨hT, hdet⟩
  suffices h : ∀ k : ℕ, k ≤ m → ∃ Q : Matrix (Fin n) (Fin m) ℤ,
      (∀ (i : Fin n) (j : Fin m), j.val < k →
        0 ≤ (F + Q * T) i j ∧ (F + Q * T) i j < T j j) ∧
      (∀ (i : Fin n) (j : Fin m), k ≤ j.val → Q i j = 0) by
    obtain ⟨Q, hQred, _⟩ := h m (le_refl m)
    exact ⟨Q, fun i j => hQred i j j.isLt⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨0, fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨Q, hQred, hQzero⟩ := ih (Nat.le_of_succ_le hk)
    let j₀ : Fin m := ⟨k, hk⟩
    let Q' : Matrix (Fin n) (Fin m) ℤ := Matrix.of fun i j =>
      if j = j₀ then -((F + Q * T) i j₀ / T j₀ j₀) else Q i j
    refine ⟨Q', fun i j hj => ?_, fun i j hj => ?_⟩
    · have hdiff : (F + Q' * T) i j =
          (F + Q * T) i j - ((F + Q * T) i j₀ / T j₀ j₀) * T j₀ j := by
        let d : ℤ := (F + Q * T) i j₀ / T j₀ j₀
        have hQ'_eq : ∀ x, Q' i x = if x = j₀ then -d else Q i x := fun _ => rfl
        have hQ0 : Q i j₀ = 0 := hQzero i j₀ (le_refl k)
        have hrest : ∑ x ∈ Finset.univ.erase j₀,
            (if x = j₀ then -d else Q i x) * T x j =
            ∑ x ∈ Finset.univ.erase j₀, Q i x * T x j :=
          Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
        simp only [Matrix.add_apply, Matrix.mul_apply, hQ'_eq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        simp only [↓reduceIte, hQ0, zero_mul, zero_add]
        rw [hrest]
        dsimp only [d]
        simp only [Matrix.add_apply, Matrix.mul_apply]
        ring
      by_cases hjk : j.val < k
      · rw [hdiff, hTlow j₀ j (Fin.mk_lt_mk.mpr hjk), mul_zero, sub_zero]
        exact hQred i j hjk
      · have hj_eq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
        rw [hdiff, hj_eq]
        have hrem : (F + Q * T) i j₀ - ((F + Q * T) i j₀ / T j₀ j₀) * T j₀ j₀ =
            (F + Q * T) i j₀ % T j₀ j₀ := by
          linarith [Int.mul_ediv_add_emod ((F + Q * T) i j₀) (T j₀ j₀),
            mul_comm (T j₀ j₀) ((F + Q * T) i j₀ / T j₀ j₀)]
        rw [hrem]
        exact ⟨Int.emod_nonneg _ (by have := hTpos j₀; omega),
          Int.emod_lt_of_pos _ (by have := hTpos j₀; omega)⟩
    · have hne : j ≠ j₀ := fun h => by subst h; simp [j₀] at hj
      simp only [Q', Matrix.of_apply, hne, ↓reduceIte]
      exact hQzero i j (Nat.le_of_succ_le hj)

theorem isIntHermiteRowForm_fromBlocks_one_right {n m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℤ} (hT : IsIntHermiteRowForm T) (hdet : T.det ≠ 0)
    {G : Matrix (Fin n) (Fin m) ℤ} (hG : ∀ i j, 0 ≤ G i j ∧ G i j < T j j) :
    IsIntHermiteRowForm
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) G 0 T)) := by
  obtain ⟨hTlow, hTpos, hTabove⟩ := (isIntHermiteRowForm_square_iff T).mp ⟨hT, hdet⟩
  have hltR_iff : ∀ {a b : Fin m},
      @finSumFinEquiv n m (Sum.inr a) < @finSumFinEquiv n m (Sum.inr b) → a < b :=
    fun {a b} hab => by
      simp only [Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd] at hab
      exact Fin.mk_lt_mk.mpr (Nat.lt_of_add_lt_add_left hab)
  refine ((isIntHermiteRowForm_square_iff _).mpr
    ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩).1
  · rcases finSumFinEquiv.surjective i with ⟨i' | i', rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j' | j', rfl⟩
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      have hne : i' ≠ j' := fun h => hij.ne.symm (congrArg (fun x => finSumFinEquiv (Sum.inl x)) h)
      simp [hne]
    · simp only [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd] at hij
      omega
    · simp [Matrix.reindex_apply]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂]
      exact hTlow i' j' (hltR_iff hij)
  · rcases finSumFinEquiv.surjective i with ⟨i' | i', rfl⟩
    · simp [Matrix.reindex_apply]
    · simpa [Matrix.reindex_apply] using hTpos i'
  · rcases finSumFinEquiv.surjective i with ⟨i' | i', rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j' | j', rfl⟩
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      have hne : i' ≠ j' := fun h => hij.ne (congrArg (fun x => finSumFinEquiv (Sum.inl x)) h)
      simp [hne]
    · simpa [Matrix.reindex_apply] using hG i' j'
    · simp only [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd] at hij
      omega
    · simpa [Matrix.reindex_apply] using hTabove i' j' (hltR_iff hij)

/-- **Lemma 15(2)** ([LabahnStorjohann2026], §3.2.1, p. 10): given a square nonsingular Hermite
basis `T` and any `F`, there is a unique `Fbar` congruent to `F` modulo rows of `T` and
column-reduced `0 ≤ Fbar i j < T j j`. -/
theorem existsUnique_reduced_mod_hermiteBasis {n m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℤ} (hT : IsIntHermiteRowForm T) (hdet : T.det ≠ 0)
    (F : Matrix (Fin n) (Fin m) ℤ) :
    ∃! Fbar : Matrix (Fin n) (Fin m) ℤ,
      (∃ Q : Matrix (Fin n) (Fin m) ℤ, Fbar = F + Q * T) ∧
      ∀ (i : Fin n) (j : Fin m), 0 ≤ Fbar i j ∧ Fbar i j < T j j := by
  obtain ⟨Q, hQred⟩ := exists_reduced_mod_hermiteBasis hT hdet F
  refine ⟨F + Q * T, ⟨⟨Q, rfl⟩, hQred⟩, ?_⟩
  rintro F' ⟨⟨Q', rfl⟩, hF'⟩
  have hrmul : ∀ A B : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ,
      Matrix.reindex finSumFinEquiv finSumFinEquiv A *
        Matrix.reindex finSumFinEquiv finSumFinEquiv B =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (A * B) := fun A B => by
    simp only [Matrix.reindex_apply]
    exact Matrix.submatrix_mul_equiv A B finSumFinEquiv.symm
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hunit_span : ∀ X : Matrix (Fin n) (Fin m) ℤ,
      rowSpan (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) (F + X * T) 0 T)) =
      rowSpan (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) F 0 T)) := by
    intro X
    let Ublk : (Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ)ˣ :=
      ⟨Matrix.fromBlocks 1 X 0 1, Matrix.fromBlocks 1 (-X) 0 1,
        by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one],
        by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]⟩
    let U : (Matrix (Fin (n + m)) (Fin (n + m)) ℤ)ˣ :=
      ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv Ublk.val,
       Matrix.reindex finSumFinEquiv finSumFinEquiv Ublk.inv,
       by rw [hrmul, Ublk.val_inv]; simp,
       by rw [hrmul, Ublk.inv_val]; simp⟩
    have hmul : U.val * Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) F 0 T) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) (F + X * T) 0 T) := by
      rw [show U.val = Matrix.reindex finSumFinEquiv finSumFinEquiv Ublk.val from rfl, hrmul]
      congr 1
      simp [Ublk, Matrix.fromBlocks_multiply, add_comm F (X * T)]
    rw [← hmul, rowSpan_unit_mul]
  have heq_mat := (isIntHermiteRowForm_eq_iff_rowSpan_eq
      (isIntHermiteRowForm_fromBlocks_one_right hT hdet hF')
      (isIntHermiteRowForm_fromBlocks_one_right hT hdet hQred)).mpr
    ((hunit_span Q').trans (hunit_span Q).symm)
  exact Matrix.ext fun i j => by
    simpa [Matrix.reindex_apply] using
      congrFun (congrFun heq_mat (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inr j))

theorem intRelationsLattice_hermiteBasis_reduced {n m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℤ} {F Fbar Q : Matrix (Fin n) (Fin m) ℤ}
    (hQ : Fbar = F + Q * T) :
    intRelationsLattice T F = intRelationsLattice T Fbar := by
  rw [hQ, intRelationsLattice_add_mul]

/-- **Lemma 17** ([LabahnStorjohann2026], §3.2.1, p. 10): for nonsingular `M₁` with Smith
massager `(S, W)`, `ℛ([M₁; M₂], F) = ℛ([S; cmod(M₂ W, S)], cmod(F W, S))`. -/
theorem intRelationsLattice_fromRows_smithMassager {ℓ₂ n : Type*} [Finite ℓ₂] [Fintype n]
    {m : ℕ} {M₁ S W : Matrix (Fin m) (Fin m) ℤ}
    (M₂ : Matrix ℓ₂ (Fin m) ℤ) (F : Matrix n (Fin m) ℤ)
    (h : IsSmithMassager M₁ S W) :
    intRelationsLattice (Matrix.fromRows M₁ M₂) F =
      intRelationsLattice (Matrix.fromRows S (cmod (M₂ * W) S)) (cmod (F * W) S) := by
  have := Fintype.ofFinite ℓ₂
  have hstep1 : intRelationsLattice (Matrix.fromRows M₁ M₂) F =
      intRelationsLattice (Matrix.fromRows S (M₂ * W)) (F * W) := by
    ext p
    rw [mem_intRelationsLattice_fromRows_iff, mem_intRelationsLattice_fromRows_iff]
    rw [intRelationsLattice_smithMassager (Matrix.fromRows F M₂) h, Matrix.fromRows_mul]
  obtain ⟨Q₁, hQ₁⟩ := cmod_eq_add_mul (M₂ * W) h.smithForm.diag
  obtain ⟨Q₂, hQ₂⟩ := cmod_eq_add_mul (F * W) h.smithForm.diag
  have hspan : rowSpan (Matrix.fromRows S (cmod (M₂ * W) S)) =
      rowSpan (Matrix.fromRows S (M₂ * W)) := by
    rw [rowSpan_fromRows, rowSpan_fromRows]
    ext v
    simp only [Submodule.mem_sup, mem_rowSpan_iff]
    constructor
    · rintro ⟨v₁, ⟨q₁, rfl⟩, v₂, ⟨q₂, rfl⟩, rfl⟩
      refine ⟨(q₁ + q₂ ᵥ* Q₁) ᵥ* S, ⟨_, rfl⟩, q₂ ᵥ* (M₂ * W), ⟨q₂, rfl⟩, ?_⟩
      rw [hQ₁, Matrix.vecMul_add, Matrix.add_vecMul, Matrix.vecMul_vecMul]
      abel
    · rintro ⟨v₁, ⟨q₁, rfl⟩, v₂, ⟨q₂, rfl⟩, rfl⟩
      refine ⟨(q₁ - q₂ ᵥ* Q₁) ᵥ* S, ⟨_, rfl⟩, q₂ ᵥ* cmod (M₂ * W) S, ⟨q₂, rfl⟩, ?_⟩
      rw [hQ₁, Matrix.vecMul_add, Matrix.sub_vecMul, Matrix.vecMul_vecMul]
      abel
  have hadd : intRelationsLattice (Matrix.fromRows S (cmod (M₂ * W) S)) (cmod (F * W) S) =
      intRelationsLattice (Matrix.fromRows S (cmod (M₂ * W) S)) (F * W) := by
    let Q₂blk : Matrix n (Fin m ⊕ ℓ₂) ℤ := Matrix.fromCols Q₂ 0
    have hmul : Q₂blk * Matrix.fromRows S (cmod (M₂ * W) S) = Q₂ * S := by
      simp [Q₂blk, Matrix.fromCols_mul_fromRows]
    rw [hQ₂, ← hmul, intRelationsLattice_add_mul]
  rw [hstep1, intRelationsLattice_congr_rowSpan hspan.symm (F * W), ← hadd]

/-- **Lemma 18** ([LabahnStorjohann2026], §3.2.1, p. 10): stripping leading unit invariant
factors and corresponding columns: `ℛ(diag(I_k, Ŝ), [F₁ | F̂]) = ℛ(Ŝ, F̂)`. -/
theorem intRelationsLattice_fromBlocks_one {k mhat n : Type*}
    [Finite k] [DecidableEq k] [Finite mhat] [Fintype n]
    (Shat : Matrix mhat mhat ℤ) (F₁ : Matrix n k ℤ) (Fhat : Matrix n mhat ℤ) :
    intRelationsLattice (Matrix.fromBlocks (1 : Matrix k k ℤ) 0 0 Shat) (Matrix.fromCols F₁ Fhat) =
      intRelationsLattice Shat Fhat := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite mhat
  let S : Matrix (k ⊕ mhat) (k ⊕ mhat) ℤ := Matrix.fromBlocks 1 0 0 Shat
  let Q : Matrix n (k ⊕ mhat) ℤ := Matrix.fromCols (-F₁) 0
  have hadd : Matrix.fromCols F₁ Fhat + Q * S = Matrix.fromCols 0 Fhat := by
    ext i (j | j) <;> simp [Q, S, Matrix.fromCols_mul_fromBlocks]
  rw [← intRelationsLattice_add_mul S (Matrix.fromCols F₁ Fhat) Q, hadd]
  exact intRelationsLattice_fromBlocks_zeroLeft 1 Shat Fhat

end Transformations

/-! ### Bounded-modulus Hermite normal form (Lemma 9) -/

section BoundedModulusHNF

/-- Canonical Howell-form basis matrix over `ℤ/(N)` ([LabahnStorjohann2026], §2.3 Lemma 9, p. 7):
upper triangular with positive diagonal divisors of `N` strictly below `N`, reduced entries above
each pivot, and Howell row-closure modulo `N`. -/
structure IsHowellModForm {m : ℕ} (N : ℕ) (K : Matrix (Fin m) (Fin m) ℤ) : Prop where
  /-- Entries strictly below the diagonal vanish. -/
  upper : ∀ i j : Fin m, j < i → K i j = 0
  /-- Diagonal entries are positive. -/
  diag_pos : ∀ i : Fin m, 0 < K i i
  /-- Diagonal entries are strictly bounded by `N`. -/
  diag_lt : ∀ i : Fin m, K i i < N
  /-- Diagonal entries divide `N`. -/
  diag_dvd : ∀ i : Fin m, K i i ∣ (N : ℤ)
  /-- Entries strictly above the diagonal lie in `[0, K j j)`. -/
  above_reduced : ∀ i j : Fin m, i < j → 0 ≤ K i j ∧ K i j < K j j
  /-- Howell closure modulo `N`: any combination vanishing mod `N` before column `i` agrees mod `N`
  with a combination supported on rows `≥ i`. -/
  howell_closure : ∀ (i : Fin m) (c : Fin m → ℤ),
    (∀ t : Fin m, t < i → ((c ᵥ* K) t : ZMod N) = 0) →
    ∃ c' : Fin m → ℤ, (∀ t : Fin m, t < i → c' t = 0) ∧
      ∀ j : Fin m, ((c ᵥ* K) j : ZMod N) = ((c' ᵥ* K) j : ZMod N)

theorem hasFullColRank_of_smul_single_mem_rowSpan {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {s : ℤ} (hs : 0 < s)
    (hsI : ∀ i : Fin m, (s • Pi.single i (1 : ℤ)) ∈ rowSpan A) :
    HasFullColRank A := by
  rw [hasFullColRank_iff_forall]
  intro x hAx
  ext i
  obtain ⟨q, hq⟩ := mem_rowSpan_iff.mp (hsI i)
  have hdot : (s • Pi.single i (1 : ℤ)) ⬝ᵥ x = 0 := by
    rw [← hq, ← Matrix.dotProduct_mulVec, hAx, dotProduct_zero]
  simp only [smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul] at hdot
  exact (mul_eq_zero.mp hdot).resolve_left hs.ne'

private theorem hermite_tail_mul_vecMul {m : ℕ} {T : Matrix (Fin m) (Fin m) ℤ}
    (hlow : ∀ i j : Fin m, j < i → T i j = 0) (hpos : ∀ i : Fin m, 1 ≤ T i i)
    {v : Fin m → ℤ} (hv : v ∈ rowSpan T) (i : Fin m) (hlt : ∀ c : Fin m, c < i → v c = 0) :
    ∃ β : Fin m → ℤ, (∀ k : Fin m, k < i → β k = 0) ∧ v = β ᵥ* T := by
  obtain ⟨β, rfl⟩ := mem_rowSpan_iff.mp hv
  refine ⟨β, ?_, rfl⟩
  have hind : ∀ k : ℕ, (hk : k < m) → k < i.val → β ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hki
      have heval : (β ᵥ* T) ⟨k, hk⟩ = 0 := hlt ⟨k, hk⟩ (Fin.mk_lt_mk.mpr hki)
      simp only [Matrix.vecMul, dotProduct] at heval
      rw [Finset.sum_eq_single ⟨k, hk⟩] at heval
      · exact (mul_eq_zero.mp heval).resolve_right (by have := hpos ⟨k, hk⟩; omega)
      · intro u _ hne
        rcases lt_or_gt_of_ne hne with hlt_u | hgt_u
        · rw [ih u.val hlt_u u.isLt (lt_trans hlt_u hki), zero_mul]
        · rw [hlow u ⟨k, hk⟩ hgt_u, mul_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim
  intro k hk
  exact hind k.val k.isLt hk

theorem hermite_of_smul_single_mem_rowSpan {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {s : ℤ} (hs : 0 < s)
    (hsI : ∀ i : Fin m, (s • Pi.single i (1 : ℤ)) ∈ rowSpan A) :
    HasFullColRank A ∧ m ≤ n ∧ ∃ T : Matrix (Fin m) (Fin m) ℤ,
      IsIntHermiteRowForm T ∧ T.det ≠ 0 ∧ rowSpan T = rowSpan A ∧
      (∀ i : Fin m, T i i ∣ s ∧ 1 ≤ T i i ∧ T i i ≤ s) ∧
      (∀ i j : Fin m, i < j → 0 ≤ T i j ∧ T i j < T j j) ∧
      (∏ i : Fin m, T i i) ∣ s ^ m ∧
      T.det ∣ s ^ m ∧
      Nat.card ((Fin m → ℤ) ⧸ rowSpan A) = (∏ i : Fin m, T i i).natAbs ∧
      Nat.card ((Fin m → ℤ) ⧸ rowSpan A) ∣ s.natAbs ^ m := by
  have hA : HasFullColRank A := hasFullColRank_of_smul_single_mem_rowSpan hs hsI
  obtain ⟨hm, T, ⟨hT, hTdet, hTspan⟩, _⟩ := existsUnique_hermiteBasis_of_hasFullColRank hA
  obtain ⟨hTlow, hTpos, hTabove⟩ := (isIntHermiteRowForm_square_iff T).mp ⟨hT, hTdet⟩
  have hdvd : ∀ i : Fin m, T i i ∣ s := by
    intro i
    have hi : (s • Pi.single i (1 : ℤ)) ∈ rowSpan T := hTspan.symm ▸ hsI i
    obtain ⟨β, hβlt, hβeq⟩ := hermite_tail_mul_vecMul hTlow hTpos hi i
      (fun c hc => by simp [hc.ne])
    have hev := congrFun hβeq i
    simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Matrix.vecMul, dotProduct] at hev
    rw [Finset.sum_eq_single i] at hev
    · exact ⟨β i, by linarith⟩
    · intro u _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hβlt u hlt, zero_mul]
      · rw [hTlow u i hgt, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hprod_dvd : (∏ i : Fin m, T i i) ∣ s ^ m := by
    have h1 := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun i => T i i) (fun _ => s)
      (fun i _ => hdvd i)
    simpa using h1
  have hTdet_eq : T.det = ∏ i : Fin m, T i i := hermite_det_eq_prod_of_ne_zero hT hTdet
  have hcard_eq : Nat.card ((Fin m → ℤ) ⧸ rowSpan A) = (∏ i : Fin m, T i i).natAbs := by
    rw [natCard_quotient_rowSpan_eq_hermiteBasis_det hT hTdet hTspan, hTdet_eq]
  refine ⟨hA, hm, T, hT, hTdet, hTspan, fun i => ⟨hdvd i, hTpos i, Int.le_of_dvd hs (hdvd i)⟩,
    hTabove, hprod_dvd, hTdet_eq ▸ hprod_dvd, hcard_eq, ?_⟩
  rw [hcard_eq]
  simpa using Int.natAbs_dvd_natAbs.mpr hprod_dvd

/-- Boundary case `s = 1` of Lemma 9: if every standard basis vector lies in `rowSpan A`,
the unique integer Hermite basis is `1` and `rowSpan A = ⊤`. -/
theorem hermiteBasis_eq_one_of_one_smul_mem {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ}
    (h1 : ∀ i : Fin m, Pi.single i (1 : ℤ) ∈ rowSpan A)
    {T : Matrix (Fin m) (Fin m) ℤ} (hT : IsIntHermiteRowForm T) (hTdet : T.det ≠ 0)
    (hTspan : rowSpan T = rowSpan A) :
    T = 1 ∧ rowSpan A = ⊤ := by
  have h1' : ∀ i : Fin m, ((1 : ℤ) • Pi.single i (1 : ℤ)) ∈ rowSpan A := by
    simpa only [one_smul] using h1
  obtain ⟨_, _, T', hT', _, hT'span, hdiag, _, _, _, _, _⟩ :=
    hermite_of_smul_single_mem_rowSpan zero_lt_one h1'
  have hTeq : T = T' :=
    (isIntHermiteRowForm_eq_iff_rowSpan_eq hT hT').mpr (hTspan.trans hT'span.symm)
  subst hTeq
  obtain ⟨hTlow, _, hTabove⟩ := (isIntHermiteRowForm_square_iff T).mp ⟨hT, hTdet⟩
  have hTdiag1 : ∀ i : Fin m, T i i = 1 := fun i => by
    have hge := (hdiag i).2.1; have hle := (hdiag i).2.2; omega
  have hTeq1 : T = 1 := Matrix.ext fun i j => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · have h0 := hTabove i j hij; rw [hTdiag1 j] at h0; simp [hij.ne]; omega
    · simp [hTdiag1 i]
    · simp [hTlow i j hij, hij.ne']
  have htop : rowSpan A = ⊤ := by
    rw [← hTspan, hTeq1, rowSpan_eq_top_iff]
    exact ⟨1, mul_one 1⟩
  exact ⟨hTeq1, htop⟩

theorem mem_rowSpan_iff_of_zmodEq_of_smul_single_mem {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {s : ℤ}
    (hsI : ∀ i : Fin m, (s • Pi.single i (1 : ℤ)) ∈ rowSpan A)
    {v w : Fin m → ℤ} (hvw : ∀ j : Fin m, v j ≡ w j [ZMOD s]) :
    v ∈ rowSpan A ↔ w ∈ rowSpan A := by
  have hdiff : v - w ∈ rowSpan A := by
    have hdiv : ∀ j : Fin m, ∃ k : ℤ, v j - w j = k * s := fun j => by
      obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp (hvw j).symm)
      exact ⟨k, by linarith⟩
    choose k hk using hdiv
    have hvec : v - w = ∑ j : Fin m, k j • (s • Pi.single j (1 : ℤ)) := by
      ext j
      simp [hk j, Finset.sum_apply, Pi.single_apply]
    rw [hvec]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hsI j)
  constructor
  · intro hv
    simpa only [sub_sub_cancel] using Submodule.sub_mem _ hv hdiff
  · intro hw
    simpa only [sub_add_cancel] using Submodule.add_mem _ hdiff hw

theorem mem_rowSpan_iff_zmod {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ} {s : ℤ}
    (hs : 0 < s) (hsI : ∀ i : Fin m, (s • Pi.single i (1 : ℤ)) ∈ rowSpan A) (v : Fin m → ℤ) :
    v ∈ rowSpan A ↔
      (fun j => (v j : ZMod s.natAbs)) ∈ rowSpan (A.map (Int.cast : ℤ → ZMod s.natAbs)) := by
  have : NeZero s.natAbs := ⟨Int.natAbs_ne_zero.mpr hs.ne'⟩
  constructor
  · exact rowSpan_map_le (Int.castRingHom (ZMod s.natAbs)) A
  · intro hv
    obtain ⟨c, hc⟩ := mem_rowSpan_iff.mp hv
    let c₀ : Fin n → ℤ := fun i => (c i).val
    have hmod : ∀ j : Fin m, v j ≡ (c₀ ᵥ* A) j [ZMOD s] := fun j => by
      have hj := congrFun hc j
      have hcast : (((c₀ ᵥ* A) j : ℤ) : ZMod s.natAbs) = (v j : ZMod s.natAbs) := by
        simpa [c₀, Matrix.vecMul, dotProduct, Matrix.map_apply, Int.cast_natCast,
          ZMod.natCast_zmod_val] using hj
      rw [← sub_eq_zero] at hcast
      have hdvd : (s.natAbs : ℤ) ∣ (c₀ ᵥ* A) j - v j := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using hcast
      exact Int.modEq_iff_dvd.mpr (Int.natAbs_dvd.mp hdvd)
    rw [mem_rowSpan_iff_of_zmodEq_of_smul_single_mem hsI hmod]
    exact mem_rowSpan_iff.mpr ⟨c₀, rfl⟩

theorem rowSpan_zmod_congr_of_rowSpan_eq {n m k : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {B : Matrix (Fin k) (Fin m) ℤ}
    {N : ℕ} [NeZero N] (hspan : rowSpan B = rowSpan A) :
    rowSpan (B.map (Int.cast : ℤ → ZMod N)) =
      rowSpan (A.map (Int.cast : ℤ → ZMod N)) := by
  ext v
  obtain ⟨v₀, rfl⟩ : ∃ v₀ : Fin m → ℤ, v = fun j => (v₀ j : ZMod N) :=
    ⟨fun j => (v j).val, funext fun j => by simp⟩
  simp only [mem_rowSpan_iff]
  have hle : ∀ {r s : ℕ} {X : Matrix (Fin r) (Fin m) ℤ} {Y : Matrix (Fin s) (Fin m) ℤ},
      rowSpan X = rowSpan Y →
      (∃ c : Fin r → ZMod N,
        c ᵥ* X.map (Int.cast : ℤ → ZMod N) = fun j => (v₀ j : ZMod N)) →
      ∃ q : Fin s → ZMod N,
        q ᵥ* Y.map (Int.cast : ℤ → ZMod N) = fun j => (v₀ j : ZMod N) := by
    rintro r s X Y hXY ⟨c, hc⟩
    let c₀ : Fin r → ℤ := fun i => (c i).val
    have hc₀ : (c₀ ᵥ* X) ∈ rowSpan Y := hXY ▸ (mem_rowSpan_iff.mpr ⟨c₀, rfl⟩)
    obtain ⟨q, hq⟩ := mem_rowSpan_iff.mp hc₀
    refine ⟨fun i => (q i : ZMod N), funext fun j => ?_⟩
    have h1 : (((c₀ ᵥ* X) j : ℤ) : ZMod N) = (v₀ j : ZMod N) := by
      simpa [c₀, Matrix.vecMul, dotProduct, Matrix.map_apply, Int.cast_natCast,
        ZMod.natCast_zmod_val] using congrFun hc j
    have h2 := congrArg (Int.cast : ℤ → ZMod N) (congrFun hq j)
    simpa [Matrix.vecMul, dotProduct, Matrix.map_apply] using h2.trans h1
  exact ⟨hle hspan, hle hspan.symm⟩

private theorem sum_smul_single_apply {m : ℕ} (g : Fin m → ℤ) (j : Fin m) :
    (∑ t : Fin m, g t • (Pi.single t 1 : Fin m → ℤ)) j = g j := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Lemma 9** (forward direction, [LabahnStorjohann2026], §2.3, p. 7): if `s • I ⊆ ℒ(A)` with
`2 ≤ s`, the integer Hermite basis `T` of `A` is in `IsHowellModForm (s.natAbs ^ 2) T`, has
every entry in `[0, s.natAbs ^ 2)`, and spans the same row lattice over `ℤ/(s²)`. -/
theorem hermiteBasis_isHowellModForm {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {s : ℤ} (hs : 2 ≤ s)
    (hsI : ∀ i : Fin m, (s • Pi.single i (1 : ℤ)) ∈ rowSpan A)
    {T : Matrix (Fin m) (Fin m) ℤ} (hT : IsIntHermiteRowForm T) (hTdet : T.det ≠ 0)
    (hTspan : rowSpan T = rowSpan A) :
    IsHowellModForm (s.natAbs ^ 2) T ∧
      (∀ i j : Fin m, 0 ≤ T i j ∧ T i j < (s.natAbs ^ 2 : ℤ)) ∧
      rowSpan (T.map (Int.cast : ℤ → ZMod (s.natAbs ^ 2))) =
        rowSpan (A.map (Int.cast : ℤ → ZMod (s.natAbs ^ 2))) := by
  have hs_pos : 0 < s := by omega
  obtain ⟨_, _, T', hT', hT'det, hT'span, hdiag, habove, _, _, _, _⟩ :=
    hermite_of_smul_single_mem_rowSpan hs_pos hsI
  have hTeq : T = T' :=
    (isIntHermiteRowForm_eq_iff_rowSpan_eq hT hT').mpr (hTspan.trans hT'span.symm)
  subst hTeq
  obtain ⟨hTlow, hTpos, _⟩ := (isIntHermiteRowForm_square_iff T).mp ⟨hT, hTdet⟩
  have hs_eq : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg (by omega)
  have hs_lt_sq : s < (s.natAbs ^ 2 : ℤ) := by rw [hs_eq]; nlinarith
  have hbound : ∀ i j : Fin m, 0 ≤ T i j ∧ T i j < (s.natAbs ^ 2 : ℤ) := fun i j => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact ⟨(habove i j hij).1, (lt_of_lt_of_le (habove i j hij).2 (hdiag j).2.2).trans hs_lt_sq⟩
    · exact ⟨by have := hTpos i; omega, lt_of_le_of_lt (hdiag i).2.2 hs_lt_sq⟩
    · rw [hTlow i j hij]
      exact ⟨le_refl 0, by positivity⟩
  have hHowell : IsHowellModForm (s.natAbs ^ 2) T := by
    refine ⟨hTlow, fun i => hTpos i, fun i => lt_of_le_of_lt (hdiag i).2.2 hs_lt_sq,
      fun i => (hdiag i).1.trans ⟨s, by rw [Nat.cast_pow, hs_eq, sq]⟩, habove, fun i c hc => ?_⟩
    have hdiv_c : ∀ t : Fin m, ∃ u : ℤ, t < i → (c ᵥ* T) t = (s.natAbs ^ 2 : ℤ) * u := fun t => by
      by_cases ht : t < i
      · obtain ⟨u, hu⟩ := by
          simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow] using hc t ht
        exact ⟨u, fun _ => hu⟩
      · exact ⟨0, fun h => (ht h).elim⟩
    choose u hu using hdiv_c
    let w : Fin m → ℤ := (c ᵥ* T) - ∑ t : Fin m,
      (if t < i then (s.natAbs ^ 2 : ℤ) * u t else 0) • (Pi.single t 1 : Fin m → ℤ)
    have hw_mem : w ∈ rowSpan T := by
      refine Submodule.sub_mem _ (mem_rowSpan_iff.mpr ⟨c, rfl⟩)
        (Submodule.sum_mem _ fun t _ => ?_)
      by_cases ht : t < i
      · have hmem : ((s.natAbs ^ 2 : ℤ) * u t) • (Pi.single t 1 : Fin m → ℤ) =
            (s * u t) • (s • (Pi.single t 1 : Fin m → ℤ)) := by
          rw [smul_smul]
          congr 1
          rw [hs_eq]
          ring
        simp only [ht, ↓reduceIte, hmem, hTspan]
        exact Submodule.smul_mem _ _ (hsI t)
      · simp [ht]
    have hw_lt : ∀ t : Fin m, t < i → w t = 0 := fun t ht => by
      simp only [w, Pi.sub_apply, sum_smul_single_apply, ht, ↓reduceIte, hu t ht, sub_self]
    obtain ⟨c', hc'lt, hc'eq⟩ := hermite_tail_mul_vecMul hTlow hTpos hw_mem i hw_lt
    refine ⟨c', hc'lt, fun j => ?_⟩
    have hwj := congrFun hc'eq j
    simp only [w, Pi.sub_apply, sum_smul_single_apply] at hwj
    symm
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, ← neg_sub, dvd_neg]
    by_cases hj : j < i
    · simp only [hj, ↓reduceIte] at hwj
      rw [Nat.cast_pow]
      exact ⟨u j, by linarith⟩
    · simp only [hj, ↓reduceIte] at hwj
      exact ⟨0, by linarith⟩
  have : NeZero (s.natAbs ^ 2) := ⟨by
    have : s.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs_pos.ne'
    positivity⟩
  exact ⟨hHowell, hbound, rowSpan_zmod_congr_of_rowSpan_eq hTspan⟩

theorem IsHowellModForm.diag_dvd_of_smul_single_mem_zmod {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {s : ℤ} (hs : 2 ≤ s)
    (hsI : ∀ i : Fin m, (s • Pi.single i (1 : ℤ)) ∈ rowSpan A)
    {K : Matrix (Fin m) (Fin m) ℤ} (hK : IsHowellModForm (s.natAbs ^ 2) K)
    (hKspan : rowSpan (K.map (Int.cast : ℤ → ZMod (s.natAbs ^ 2))) =
      rowSpan (A.map (Int.cast : ℤ → ZMod (s.natAbs ^ 2)))) :
    (∀ i : Fin m, ∃ c : Fin m → ℤ, (∀ t : Fin m, t < i → c t = 0) ∧
      ∀ j : Fin m, (((s • (Pi.single i 1 : Fin m → ℤ)) j : ℤ) : ZMod (s.natAbs ^ 2)) =
        ((c ᵥ* K) j : ZMod (s.natAbs ^ 2))) ∧
    (∀ i : Fin m, K i i ∣ s) := by
  have hs_pos : 0 < s := by omega
  have hs_eq : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg hs_pos.le
  have hsq_eq : ((s.natAbs ^ 2 : ℕ) : ℤ) = s * s := by rw [Nat.cast_pow, hs_eq, sq]
  have : NeZero (s.natAbs ^ 2) := ⟨by
    have : s.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs_pos.ne'
    positivity⟩
  have hs_in_Kmod : ∀ i : Fin m, ∃ c : Fin m → ℤ,
      (∀ t : Fin m, t < i → c t = 0) ∧
      ∀ j : Fin m, (((s • (Pi.single i 1 : Fin m → ℤ)) j : ℤ) : ZMod (s.natAbs ^ 2)) =
        ((c ᵥ* K) j : ZMod (s.natAbs ^ 2)) := by
    intro i
    obtain ⟨q, hq⟩ := mem_rowSpan_iff.mp (hsI i)
    have hmemA : (fun j => ((s • (Pi.single i 1 : Fin m → ℤ)) j : ZMod (s.natAbs ^ 2))) ∈
        rowSpan (A.map (Int.cast : ℤ → ZMod (s.natAbs ^ 2))) := by
      refine mem_rowSpan_iff.mpr ⟨fun t => (q t : ZMod (s.natAbs ^ 2)), funext fun j => ?_⟩
      simpa [Matrix.vecMul, dotProduct, Matrix.map_apply] using
        congrArg (Int.cast : ℤ → ZMod (s.natAbs ^ 2)) (congrFun hq j)
    rw [← hKspan] at hmemA
    obtain ⟨cZ, hcZ⟩ := mem_rowSpan_iff.mp hmemA
    let c₀ : Fin m → ℤ := fun t => (cZ t).val
    have hc₀ : ∀ j : Fin m, (((s • (Pi.single i 1 : Fin m → ℤ)) j : ℤ) : ZMod (s.natAbs ^ 2)) =
        ((c₀ ᵥ* K) j : ZMod (s.natAbs ^ 2)) := fun j => by
      simpa [c₀, Matrix.vecMul, dotProduct, Matrix.map_apply, Int.cast_natCast,
        ZMod.natCast_zmod_val] using (congrFun hcZ j).symm
    have hlt : ∀ t : Fin m, t < i → ((c₀ ᵥ* K) t : ZMod (s.natAbs ^ 2)) = 0 := fun t ht => by
      rw [← hc₀ t]; simp [ht.ne]
    obtain ⟨c', hc'lt, hc'eq⟩ := hK.howell_closure i c₀ hlt
    exact ⟨c', hc'lt, fun j => (hc₀ j).trans (hc'eq j)⟩
  refine ⟨hs_in_Kmod, fun i => ?_⟩
  obtain ⟨c, hclt, hceq⟩ := hs_in_Kmod i
  have hi := hceq i
  simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at hi
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, hsq_eq] at hi
  obtain ⟨k, hk⟩ := hi
  have heval : (c ᵥ* K) i = c i * K i i := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single i]
    · intro u _ hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hclt u hlt, zero_mul]
      · rw [hK.upper u i hgt, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [heval] at hk
  have hcop_s : IsCoprime (1 - k * s) s := ⟨1, k, by ring⟩
  obtain ⟨a, b, hab⟩ := (hcop_s.mul_right hcop_s).symm
  obtain ⟨q, hq⟩ := hsq_eq ▸ hK.diag_dvd i
  have hcop_sq : IsCoprime (K i i) (1 - k * s) :=
    ⟨a * q, b, by linear_combination hab - a * hq⟩
  exact hcop_sq.dvd_of_dvd_mul_right ⟨c i, by linarith⟩

theorem IsHowellModForm.smul_single_mem_of_tail {m : ℕ} {s : ℤ} (hs : 0 < s)
    {K : Matrix (Fin m) (Fin m) ℤ} (hK : IsHowellModForm (s.natAbs ^ 2) K)
    (i : Fin m) (hK_dvd : K i i ∣ s)
    {c : Fin m → ℤ} (hclt : ∀ t : Fin m, t < i → c t = 0)
    (hceq : ∀ j : Fin m, (((s • (Pi.single i 1 : Fin m → ℤ)) j : ℤ) : ZMod (s.natAbs ^ 2)) =
      ((c ᵥ* K) j : ZMod (s.natAbs ^ 2)))
    (htail : ∀ j : Fin m, i < j → (s • Pi.single j (1 : ℤ)) ∈ rowSpan K) :
    (s • Pi.single i (1 : ℤ)) ∈ rowSpan K := by
  have hsq : ((s.natAbs ^ 2 : ℕ) : ℤ) = s * s := by
    rw [Nat.cast_pow, Int.natAbs_of_nonneg hs.le, sq]
  have hdiff : ∀ j : Fin m, (s * s) ∣ (s • (Pi.single i 1 : Fin m → ℤ)) j - (c ᵥ* K) j :=
    fun j => by
      have hj := hceq j
      rwa [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, hsq] at hj
  choose u hu using hdiff
  let d : ℤ := s / K i i
  have hdK : d * K i i = s := Int.ediv_mul_cancel hK_dvd
  let z : Fin m → ℤ := d • K i - s • Pi.single i (1 : ℤ)
  have heval : ∀ t ≤ i, (c ᵥ* K) t = c i * K i t := fun t hti => by
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_single i (fun w _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hclt w hlt, zero_mul]
    · rw [hK.upper w t (lt_of_le_of_lt hti hgt), mul_zero]
  have hci : c i = d * (1 - s * u i) := by
    have hui := hu i
    rw [heval i le_rfl] at hui
    simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at hui
    apply mul_right_cancel₀ (hK.diag_pos i).ne'
    linear_combination -hui - (1 - s * u i) * hdK
  have hsum_mem : ∀ g : Fin m → ℤ,
      (∑ j : Fin m, (if i < j then g j else 0) • (s • Pi.single j (1 : ℤ))) ∈ rowSpan K :=
    fun g => Submodule.sum_mem _ fun j _ => by
      split_ifs with hj
      · exact Submodule.smul_mem _ _ (htail j hj)
      · simp
  have hzu : (1 - s * u i) • z ∈ rowSpan K := by
    have hsum_eq : (1 - s * u i) • z = (c i • K i - c ᵥ* K) -
        ∑ j : Fin m, (if i < j then s * u j else 0) • (s • Pi.single j (1 : ℤ)) := by
      ext j
      simp only [z, Pi.smul_apply, Pi.sub_apply, smul_smul, sum_smul_single_apply, smul_eq_mul]
      rcases lt_trichotomy j i with hji | rfl | hij
      · simp [hK.upper i j hji, hji.ne, hji.not_gt, heval j hji.le]
      · simp only [Pi.single_apply, ↓reduceIte, mul_one, lt_irrefl, heval j le_rfl, hci]
        linear_combination (1 - s * u j) * hdK
      · have huj : -(c ᵥ* K) j = s * s * u j := by simpa [hij.ne'] using hu j
        simp only [hij, hij.ne', Pi.single_apply, ↓reduceIte, mul_zero, sub_zero, hci]
        linear_combination -huj
    rw [hsum_eq]
    exact Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (mem_rowSpan_iff.mpr ⟨c, rfl⟩)) (hsum_mem fun j => s * u j)
  have hsz : s • z ∈ rowSpan K := by
    rw [show s • z = ∑ j : Fin m, (if i < j then z j else 0) • (s • Pi.single j (1 : ℤ)) from by
      ext j
      simp only [Pi.smul_apply, smul_smul, sum_smul_single_apply, smul_eq_mul]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, mul_comm]
      · simp [z, hdK]
      · simp [z, hK.upper i j hji, hji.ne, hji.not_gt]]
    exact hsum_mem z
  rw [show s • Pi.single i (1 : ℤ) = d • K i - ((1 - s * u i) • z + u i • (s • z)) by
    ext j
    dsimp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (Submodule.add_mem _ hzu (Submodule.smul_mem _ _ hsz))

/-- **Lemma 9** (canonical lifting from `ℤ/(s²)`, [LabahnStorjohann2026], §2.3, p. 7):
if `s • I ⊆ ℒ(A)` with `2 ≤ s`, any canonical Howell basis `K` over `ℤ/(s²)` whose `ℤ/(s²)`-row
span equals that of `A` equals the unique integer Hermite basis `T` of `A`. -/
theorem eq_hermiteBasis_of_isHowellModForm_sq {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} {s : ℤ} (hs : 2 ≤ s)
    (hsI : ∀ i : Fin m, (s • Pi.single i (1 : ℤ)) ∈ rowSpan A)
    {K T : Matrix (Fin m) (Fin m) ℤ}
    (hK : IsHowellModForm (s.natAbs ^ 2) K)
    (hKspan : rowSpan (K.map (Int.cast : ℤ → ZMod (s.natAbs ^ 2))) =
      rowSpan (A.map (Int.cast : ℤ → ZMod (s.natAbs ^ 2))))
    (hT : IsIntHermiteRowForm T) (_hTdet : T.det ≠ 0) (hTspan : rowSpan T = rowSpan A) :
    K = T := by
  have hs_pos : 0 < s := by omega
  have hs_eq : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg hs_pos.le
  have hsq_eq : ((s.natAbs ^ 2 : ℕ) : ℤ) = s * s := by rw [Nat.cast_pow, hs_eq, sq]
  obtain ⟨hs_in_Kmod, hK_dvd_s⟩ := hK.diag_dvd_of_smul_single_mem_zmod hs hsI hKspan
  have hs_in_K_down : ∀ k : ℕ, k ≤ m → ∀ i : Fin m, m - k ≤ i.val →
      (s • Pi.single i (1 : ℤ)) ∈ rowSpan K := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hkm i hi
      by_cases hk : m - k ≤ i.val
      · exact ih (Nat.le_of_succ_le hkm) i hk
      · obtain ⟨c, hclt, hceq⟩ := hs_in_Kmod i
        exact hK.smul_single_mem_of_tail hs_pos i (hK_dvd_s i) hclt hceq
          fun j hj => ih (Nat.le_of_succ_le hkm) j (by omega)
  have hs_in_K : ∀ i : Fin m, (s • Pi.single i (1 : ℤ)) ∈ rowSpan K := fun i =>
    hs_in_K_down m (le_refl m) i (by omega)
  have hmod : ∀ {r : ℕ} (X : Matrix (Fin r) (Fin m) ℤ),
      (∀ i : Fin m, s • (Pi.single i 1 : Fin m → ℤ) ∈ rowSpan X) →
      ∀ v : Fin m → ℤ, v ∈ rowSpan X ↔ (fun j => (v j : ZMod (s.natAbs ^ 2))) ∈
        rowSpan (X.map (Int.cast : ℤ → ZMod (s.natAbs ^ 2))) := by
    intro r X hX v
    have hm := mem_rowSpan_iff_zmod (show (0 : ℤ) < (s.natAbs ^ 2 : ℕ) by
      rw [hsq_eq]; nlinarith) (fun i => by
        have hsmul : ((s * s) • (Pi.single i 1 : Fin m → ℤ)) =
            s • (s • (Pi.single i 1 : Fin m → ℤ)) := by
          rw [smul_smul]
        rw [hsq_eq, hsmul]
        exact Submodule.smul_mem _ _ (hX i)) v
    simpa only [Int.natAbs_natCast] using hm
  have hKspan_A : rowSpan K = rowSpan A := by
    ext v
    rw [hmod K hs_in_K v, hmod A hsI v, hKspan]
  have hK_hermite : IsIntHermiteRowForm K :=
    ((isIntHermiteRowForm_square_iff K).mpr ⟨hK.upper, fun i => hK.diag_pos i, hK.above_reduced⟩).1
  exact (isIntHermiteRowForm_eq_iff_rowSpan_eq hK_hermite hT).mpr (hKspan_A.trans hTspan.symm)

end BoundedModulusHNF

/-! ### Concrete matrix witness (Example 7 of Labahn–Storjohann 2026) -/

section Witness

private def example7M : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 2, 3; 4, 5, 6; 7, 8, 1]

private def example7S : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.diagonal ![1, 1, 24]

private def example7W : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, 19; 0, 0, 10; 0, 0, 3]

private def example7H : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 2, 3; 0, 3, 6; 0, 0, 8]

private def example7F : Matrix (Fin 2) (Fin 3) ℤ :=
  !![1, 0, 1; 0, 1, 2]

private theorem example7_isSmithMassager :
    IsSmithMassager example7M example7S example7W := by
  have hdet : example7M.det ≠ 0 := by decide
  let U : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
    ⟨!![1, 0, 0; 3, 1, -1; -49, -14, 15], !![1, 0, 0; 4, 15, 1; 7, 14, 1],
      by decide, by decide⟩
  let V : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
    ⟨!![1, 12, 19; 0, -9, -14; 0, 2, 3], !![1, 2, 3; 0, 3, 14; 0, -2, -9],
      by decide, by decide⟩
  have hS : IsIntSmithForm example7M example7S := by
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, U, V, by decide⟩
    · fin_cases i <;> fin_cases j <;> simp_all [example7S]
    · fin_cases i <;> simp [example7S]
    · fin_cases i <;> fin_cases j <;> simp_all [example7S]
  exact ⟨hdet, hS, ⟨!![0, 0, 2; 0, 0, 6; 0, 0, 9], by decide⟩,
    ⟨!![0, 0, 0; 0, 0, 0; -1, 2, 0], !![-1, 0, 0; 0, -1, 0; 0, 0, 0], by decide⟩⟩

private example : IsReducedSmithMassager example7M example7S example7W :=
  ⟨example7_isSmithMassager, by decide⟩

private example : ¬ IsSmithMassager example7M example7S 0 := by
  rintro ⟨_, _, _, B, Q, hBQ⟩
  have h22 := congrFun (congrFun hBQ 2) 2
  have hvals : (B * (0 : Matrix (Fin 3) (Fin 3) ℤ) - 1) 2 2 = -1 := by simp
  have hQS : (Q * example7S) 2 2 = Q 2 2 * 24 := by
    simp [example7S, Matrix.mul_diagonal]
  omega

private example :
    intRelationsLattice example7M example7F =
      intRelationsLattice example7S (example7F * example7W) :=
  intRelationsLattice_smithMassager example7F example7_isSmithMassager

private example :
    IsIntHermiteRowForm example7H ∧
      rowSpan example7H = intRelationsLattice example7S example7W ∧
      rowSpan example7H = rowSpan example7M := by
  have hH : IsIntHermiteRowForm example7H := by
    refine ((isIntHermiteRowForm_square_iff example7H).mpr
      ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ⟨?_, ?_⟩⟩).1
    · fin_cases i <;> fin_cases j <;> simp_all [example7H]
    · fin_cases i <;> simp [example7H]
    · fin_cases i <;> fin_cases j <;> simp_all [example7H]
    · fin_cases i <;> fin_cases j <;> simp_all [example7H]
  let UH : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
    ⟨!![1, 0, 0; 4, -1, 0; -1, 2, -1], !![1, 0, 0; 4, -1, 0; 7, -2, -1],
      by decide, by decide⟩
  have hspan : rowSpan example7H = rowSpan example7M := by
    have hmul : UH.val * example7M = example7H := by decide
    rw [← hmul, rowSpan_unit_mul]
  exact ⟨hH, hspan.trans example7_isSmithMassager.rowSpan_eq, hspan⟩

end Witness

end Cslib.LinearAlgebra.HermiteNormalForm
