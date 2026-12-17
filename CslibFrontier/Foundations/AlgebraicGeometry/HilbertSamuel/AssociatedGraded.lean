/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.GradedMultiplicity
public import Mathlib.RingTheory.Filtration

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Associated Graded Modules and the Hilbert–Samuel Polynomial

Pure-algebraic development (`assert_not_exists Real`, `assert_not_exists Complex`) of the
associated graded module `gr_F(M)` of a filtration `F`, finite-generation and rationality via
Hilbert–Serre, the Hilbert–Samuel polynomial `P_F ∈ ℚ[X]` via Artin–Rees stability, filtration
independence, exact-sequence additivity, and invariance of Hilbert–Samuel dimension under
radical equality.

## Main definitions

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.AssocGradedSummand`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.AssocGraded`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.assocGradedPiece`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.decompositionAssocGraded`: homogeneous
  summands `F_n M / F_{n+1} M`, associated graded module `gr_F(M)`, and its direct-sum
  decomposition.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertSamuelFunc`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.assocGradedPoincareSeries`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.samuelDim`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.samuelMultiplicity`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertSamuelPoly`: Hilbert–Samuel function
  `χ_F(n) = ℓ_R(M / F_n M)`, associated graded Poincaré series, Hilbert–Samuel dimension,
  multiplicity, and `ℚ[X]` polynomial `P_F`.

## Main results

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.assocGraded_serre_of_span`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.assocGraded_poincareSeries_rational`:
  rationality of the associated graded Poincaré series and dimension bound by ideal generator
  count.
* `HilbertSamuel.hilbertSamuel_polynomial_eval_eq`,
  `HilbertSamuel.hilbertSamuel_polynomial_natDegree_and_leadingCoeff`,
  `HilbertSamuel.hilbertSamuel_polynomial_existsUnique`:
  existence, uniqueness, degree, and leading coefficient of the Hilbert–Samuel polynomial `P_F`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertSamuel_filtration_independence`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertSamuel_add_of_exact`: independence of
  stable `q`-filtrations and short-exact-sequence additivity via Artin–Rees stability.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.samuelDim_le_of_surjective`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.isArtinianRing_quot_of_le_radical`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.samuelDim_eq_of_pow_le`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.samuelDim_eq_of_radical_eq`: surjection
  monotonicity and radical invariance of Hilbert–Samuel dimension.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra* [AtiyahMacdonald1969].
* H. Matsumura, *Commutative Ring Theory* [Matsumura1986].
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

namespace Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel

open scoped BigOperators DirectSum Pointwise

/-! ### 1. Associated graded modules and the Hilbert–Samuel polynomial -/

section HilbertSamuel

/-- The `n`-th homogeneous summand `F_n M / F_{n+1} M` of the associated graded module
`gr_F(M)` of a filtration `F`. -/
@[ext]
structure AssocGradedSummand (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) (n : ℕ) where
  /-- The underlying quotient class in `F.N n ⧸ (F.N (n + 1)).comap (F.N n).subtype`. -/
  val : (F.N n) ⧸ (F.N (n + 1)).comap (F.N n).subtype

instance instAddCommGroupAssocGradedSummand {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    AddCommGroup (AssocGradedSummand R F n) :=
  Equiv.addCommGroup
    { toFun := AssocGradedSummand.val
      invFun := AssocGradedSummand.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance instModuleAssocGradedSummand {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    Module R (AssocGradedSummand R F n) where
  smul r a := ⟨r • a.val⟩
  one_smul a := AssocGradedSummand.ext (one_smul R a.val)
  mul_smul r s a := AssocGradedSummand.ext (mul_smul r s a.val)
  smul_zero r := AssocGradedSummand.ext (smul_zero r)
  smul_add r a b := AssocGradedSummand.ext (smul_add r a.val b.val)
  add_smul r s a := AssocGradedSummand.ext (add_smul r s a.val)
  zero_smul a := AssocGradedSummand.ext (zero_smul R a.val)

instance instSMulQuotAssocGradedSummand {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    SMul (R ⧸ q) (AssocGradedSummand R F n) where
  smul r x := Quotient.liftOn r (fun a => a • x) fun a b h => by
    have hab : a - b ∈ (q : Submodule R R) := (Submodule.quotientRel_def q).mp h
    ext
    obtain ⟨v⟩ := x
    induction v using Submodule.Quotient.induction_on with | _ m =>
    change a • Submodule.Quotient.mk m = b • Submodule.Quotient.mk m
    rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, SetLike.val_smul]
    exact F.smul_le n (Submodule.smul_mem_smul hab m.property)

instance instModuleQuotAssocGradedSummand {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    Module (R ⧸ q) (AssocGradedSummand R F n) :=
  Function.Surjective.moduleLeft (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
    fun _ _ => rfl

instance instIsScalarTowerAssocGradedSummand {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    IsScalarTower R (R ⧸ q) (AssocGradedSummand R F n) where
  smul_assoc r s x := by
    induction s using Quotient.inductionOn with | _ s =>
    have hrs : r • Ideal.Quotient.mk q s = Ideal.Quotient.mk q (r * s) := by
      rw [Algebra.smul_def, map_mul]; rfl
    change (r • Ideal.Quotient.mk q s) • x = r • (Ideal.Quotient.mk q s • x)
    rw [hrs]
    change (r * s) • x = r • (s • x)
    rw [mul_smul]

/-- Canonical `R`-linear equivalence identifying `AssocGradedSummand R F n` with the quotient
`(F.N n) ⧸ (F.N (n + 1)).comap (F.N n).subtype`. -/
def assocGradedSummandEquivQuot (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    AssocGradedSummand R F n ≃ₗ[R] (F.N n) ⧸ (F.N (n + 1)).comap (F.N n).subtype where
  toFun := AssocGradedSummand.val
  invFun := AssocGradedSummand.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The associated graded module `gr_F(M) = ⨁_{n ≥ 0} F_n M / F_{n+1} M`. -/
abbrev AssocGraded (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) : Type _ :=
  ⨁ n : ℕ, AssocGradedSummand R F n

/-- The `n`-th homogeneous submodule of `AssocGraded R F`. -/
def assocGradedPiece (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    Submodule (R ⧸ q) (AssocGraded R F) :=
  LinearMap.range (DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) n)

/-- Equivalence between `AssocGradedSummand R F n` and `assocGradedPiece R F n`. -/
def assocGradedPieceEquivSummand (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    AssocGradedSummand R F n ≃ₗ[R ⧸ q] assocGradedPiece R F n :=
  LinearEquiv.ofInjective (DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) n)
    (DirectSum.of_injective n)

/-- Canonical direct-sum decomposition of `AssocGraded R F`. -/
@[instance_reducible]
def decompositionAssocGraded (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) :
    DirectSum.Decomposition (assocGradedPiece R F) :=
  DirectSum.Decomposition.ofAddHom (assocGradedPiece R F)
    (DirectSum.toAddMonoid fun n =>
      (DirectSum.of (fun k => assocGradedPiece R F k) n).comp
        { toFun := fun y => ⟨DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) n y, y, rfl⟩
          map_zero' := by ext; simp only [map_zero]; rfl
          map_add' := fun x y => by ext; simp only [map_add]; rfl })
    (DirectSum.addHom_ext' fun n => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.coeAddMonoidHom_of,
        DirectSum.toAddMonoid_of, AddMonoidHom.id_apply]
      rfl)
    (DirectSum.addHom_ext' fun n => AddMonoidHom.ext fun y => by
      rcases y with ⟨v, x, rfl⟩
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.coeAddMonoidHom_of,
        DirectSum.lof_eq_of, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        AddMonoidHom.id_apply])

theorem gradedLength_assocGradedPiece_eq (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    Module.length (R ⧸ q) (assocGradedPiece R F n) =
      Module.length R ((F.N n) ⧸ (F.N (n + 1)).comap (F.N n).subtype) := by
  have h1 : Module.length (R ⧸ q) (assocGradedPiece R F n) =
      Module.length (R ⧸ q) (AssocGradedSummand R F n) :=
    ((assocGradedPieceEquivSummand R F n).length_eq).symm
  have h2 : Module.length R (AssocGradedSummand R F n) =
      Module.length (R ⧸ q) (AssocGradedSummand R F n) :=
    Module.length_eq_of_surjective (R := R ⧸ q) (S := R) Ideal.Quotient.mk_surjective
  have h3 : Module.length R (AssocGradedSummand R F n) =
      Module.length R ((F.N n) ⧸ (F.N (n + 1)).comap (F.N n).subtype) :=
    (assocGradedSummandEquivQuot R F n).length_eq
  rw [h1, ← h2, h3]

private def coeffProd {R : Type*} [CommRing R] {s : ℕ} (a : Fin s → R) (e : Fin s →₀ ℕ) : R :=
  ∏ i : Fin s, a i ^ e i

private lemma coeffProd_zero {R : Type*} [CommRing R] {s : ℕ} (a : Fin s → R) :
    coeffProd a 0 = 1 := by
  dsimp only [coeffProd]
  simp only [FunLike.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one]

private lemma coeffProd_add {R : Type*} [CommRing R] {s : ℕ} (a : Fin s → R)
    (e₁ e₂ : Fin s →₀ ℕ) : coeffProd a (e₁ + e₂) = coeffProd a e₁ * coeffProd a e₂ := by
  dsimp only [coeffProd]
  simp only [FunLike.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private lemma coeffProd_mem_pow {R : Type*} [CommRing R] {q : Ideal R} {s : ℕ}
    {a : Fin s → R} (ha : ∀ i, a i ∈ q) (e : Fin s →₀ ℕ) :
    coeffProd a e ∈ q ^ e.degree := by
  classical
  dsimp only [coeffProd]
  rw [Finsupp.degree_eq_sum]
  have hpow : ∀ t : Finset (Fin s), (∏ i ∈ t, a i ^ e i) ∈ q ^ (∑ i ∈ t, e i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ha i) (e i)) ih
  exact hpow Finset.univ

private lemma lof_mk_eq_of_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {n₁ n₂ : ℕ} (h : n₁ = n₂) {v : M}
    (hv₁ : v ∈ F.N n₁) (hv₂ : v ∈ F.N n₂) :
    DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) n₁ ⟨Submodule.Quotient.mk ⟨v, hv₁⟩⟩ =
      DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) n₂ ⟨Submodule.Quotient.mk ⟨v, hv₂⟩⟩ := by
  subst h
  rfl

private def shiftSMulMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q)
    (e : Fin s →₀ ℕ) (n : ℕ) :
    ((F.N n) ⧸ (F.N (n + 1)).comap (F.N n).subtype) →ₗ[R]
      ((F.N (n + e.degree)) ⧸ (F.N (n + e.degree + 1)).comap (F.N (n + e.degree)).subtype) :=
  Submodule.mapQ ((F.N (n + 1)).comap (F.N n).subtype)
    ((F.N (n + e.degree + 1)).comap (F.N (n + e.degree)).subtype)
    { toFun := fun m => ⟨coeffProd a e • m.val, by
        rw [add_comm n e.degree]
        exact F.pow_smul_le e.degree n
          (Submodule.smul_mem_smul (coeffProd_mem_pow ha e) m.property)⟩
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
      map_smul' := fun r _ => Subtype.ext (smul_comm _ _ _) }
    (fun m hm => by
      change m.val ∈ F.N (n + 1) at hm
      change coeffProd a e • m.val ∈ F.N (n + e.degree + 1)
      rw [show n + e.degree + 1 = e.degree + (n + 1) by omega]
      exact F.pow_smul_le e.degree (n + 1) (Submodule.smul_mem_smul (coeffProd_mem_pow ha e) hm))

private def shiftSMulSummand {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q)
    (e : Fin s →₀ ℕ) (n : ℕ) :
    AssocGradedSummand R F n →ₗ[R ⧸ q] AssocGradedSummand R F (n + e.degree) where
  toFun x := ⟨shiftSMulMap F a ha e n x.val⟩
  map_add' x y := by ext; exact map_add _ x.val y.val
  map_smul' r x := by
    induction r using Quotient.inductionOn with | _ r =>
    ext
    exact map_smul (shiftSMulMap F a ha e n) r x.val

private lemma shiftSMulSummand_mk {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q)
    (e : Fin s →₀ ℕ) (n : ℕ) (v : M) (hv : v ∈ F.N n) :
    shiftSMulSummand F a ha e n ⟨Submodule.Quotient.mk ⟨v, hv⟩⟩ =
      ⟨Submodule.Quotient.mk ⟨coeffProd a e • v, by
        rw [add_comm n e.degree]
        exact F.pow_smul_le e.degree n (Submodule.smul_mem_smul (coeffProd_mem_pow ha e) hv)⟩⟩ :=
  rfl

private def monomOp {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q)
    (e : Fin s →₀ ℕ) : Module.End (R ⧸ q) (AssocGraded R F) :=
  DirectSum.toModule (R ⧸ q) ℕ (AssocGraded R F) fun n =>
    DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) (n + e.degree) ∘ₗ
      shiftSMulSummand F a ha e n

private lemma monomOp_lof_mk {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q)
    (e : Fin s →₀ ℕ) (n : ℕ) (v : M) (hv : v ∈ F.N n) :
    monomOp F a ha e (DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) n
        ⟨Submodule.Quotient.mk ⟨v, hv⟩⟩) =
      DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) (n + e.degree)
        ⟨Submodule.Quotient.mk ⟨coeffProd a e • v, by
          rw [add_comm n e.degree]
          exact F.pow_smul_le e.degree n
            (Submodule.smul_mem_smul (coeffProd_mem_pow ha e) hv)⟩⟩ := by
  dsimp only [monomOp]
  simp only [DirectSum.toModule_lof, LinearMap.coe_comp, Function.comp_apply,
    shiftSMulSummand_mk]

private lemma monomOp_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q) :
    monomOp F a ha 0 = 1 := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  obtain ⟨v⟩ := x
  induction v using Submodule.Quotient.induction_on with | _ m =>
  rcases m with ⟨v, hv⟩
  rw [LinearMap.coe_comp, Function.comp_apply, Module.End.one_eq_id, LinearMap.id_comp,
    monomOp_lof_mk]
  have h1 : coeffProd a 0 • v = v := by simp [coeffProd_zero]
  have hdeg : n + (0 : Fin s →₀ ℕ).degree = n := by simp
  have hv' : coeffProd a 0 • v ∈ F.N n := by simpa [h1] using hv
  rw [lof_mk_eq_of_eq F hdeg _ hv']
  exact congrArg (DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) n)
    (AssocGradedSummand.ext (congrArg Submodule.Quotient.mk (Subtype.ext h1)))

private lemma monomOp_add {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q)
    (e₁ e₂ : Fin s →₀ ℕ) :
    monomOp F a ha (e₁ + e₂) = monomOp F a ha e₁ * monomOp F a ha e₂ := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  obtain ⟨v⟩ := x
  induction v using Submodule.Quotient.induction_on with | _ m =>
  rcases m with ⟨v, hv⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, mul_apply_eq_comp, monomOp_lof_mk]
  have h1 : coeffProd a (e₁ + e₂) • v = coeffProd a e₁ • coeffProd a e₂ • v := by
    rw [coeffProd_add, mul_smul]
  have hdeg : n + (e₁ + e₂).degree = n + e₂.degree + e₁.degree := by rw [map_add]; omega
  have hv₂ : coeffProd a (e₁ + e₂) • v ∈ F.N (n + e₂.degree + e₁.degree) := by
    rw [h1, add_comm (n + e₂.degree) e₁.degree]
    refine F.pow_smul_le e₁.degree (n + e₂.degree)
      (Submodule.smul_mem_smul (coeffProd_mem_pow ha e₁) ?_)
    rw [add_comm n e₂.degree]
    exact F.pow_smul_le e₂.degree n (Submodule.smul_mem_smul (coeffProd_mem_pow ha e₂) hv)
  rw [lof_mk_eq_of_eq F hdeg _ hv₂]
  exact congrArg
    (DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) (n + e₂.degree + e₁.degree))
    (AssocGradedSummand.ext (congrArg Submodule.Quotient.mk (Subtype.ext h1)))

private def assocGradedAlgHom {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q) :
    MvPolynomial (Fin s) (R ⧸ q) →+* Module.End (R ⧸ q) (AssocGraded R F) :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap (R ⧸ q) (Module.End (R ⧸ q) (AssocGraded R F)))
    { toFun := fun e => monomOp F a ha (Multiplicative.toAdd e)
      map_one' := monomOp_zero F a ha
      map_mul' := fun _ _ => monomOp_add F a ha _ _ }
    (fun c _ => Algebra.commutes c _)

private lemma assocGradedAlgHom_single {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q)
    (e : Fin s →₀ ℕ) (c : R ⧸ q) :
    assocGradedAlgHom F a ha (AddMonoidAlgebra.single e c) =
      algebraMap (R ⧸ q) (Module.End (R ⧸ q) (AssocGraded R F)) c * monomOp F a ha e :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _

private lemma gradedSMul_assocGraded {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q) :
    letI : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
      Module.compHom (AssocGraded R F) (assocGradedAlgHom F a ha)
    SetLike.GradedSMul (MvPolynomial.homogeneousSubmodule (Fin s) (R ⧸ q))
      (assocGradedPiece R F) := by
  let _ : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    Module.compHom (AssocGraded R F) (assocGradedAlgHom F a ha)
  refine ⟨fun d n p v hp hv => ?_⟩
  rcases hv with ⟨x, rfl⟩
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  rw [p.as_sum, Finset.sum_smul]
  refine Submodule.sum_mem _ fun e he => ?_
  have hdeg : e.degree = d := by
    have hsum := hp.degree_eq_sum_deg_support he
    rw [Finsupp.degree_eq_sum]
    have hs : ∑ i : Fin s, e i = ∑ i ∈ e.support, e i :=
      (Finsupp.sum_fintype e (fun _ n => n) (fun _ => rfl)).symm
    omega
  change assocGradedAlgHom F a ha (AddMonoidAlgebra.single e (p.coeff e))
      (DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) n x) ∈ assocGradedPiece R F (d + n)
  rw [assocGradedAlgHom_single, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self]
  dsimp only [monomOp]
  rw [DirectSum.toModule_lof, LinearMap.coe_comp, Function.comp_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [add_comm d n, ← hdeg]
  exact ⟨shiftSMulSummand F a ha e n x, rfl⟩

private lemma isScalarTower_assocGradedAlgHom {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R)
    (ha : ∀ i, a i ∈ q) :
    letI : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
      Module.compHom (AssocGraded R F) (assocGradedAlgHom F a ha)
    IsScalarTower (R ⧸ q) (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
  let _ : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    Module.compHom (AssocGraded R F) (assocGradedAlgHom F a ha)
  ⟨fun c p v => by
    change (assocGradedAlgHom F a ha (c • p)) v = c • (assocGradedAlgHom F a ha p) v
    rw [Algebra.smul_def, map_mul, mul_apply_eq_comp]
    have hC : algebraMap (R ⧸ q) (MvPolynomial (Fin s) (R ⧸ q)) c =
        AddMonoidAlgebra.single 0 c := MvPolynomial.C_apply
    rw [hC, assocGradedAlgHom_single, monomOp_zero, mul_one, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self]⟩

private lemma assocGradedSummand_fg {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} (F : q.Filtration M)
    (k : ℕ) : (⊤ : Submodule (R ⧸ q) (AssocGradedSummand R F k)).FG := by
  have : Module.Finite R (F.N k) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite R (AssocGradedSummand R F k) :=
    Module.Finite.of_surjective
      ((assocGradedSummandEquivQuot R F k).symm.toLinearMap.comp
        (Submodule.mkQ ((F.N (k + 1)).comap (F.N k).subtype)))
      ((assocGradedSummandEquivQuot R F k).symm.surjective.comp (Submodule.mkQ_surjective _))
  have : Module.Finite (R ⧸ q) (AssocGradedSummand R F k) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ q) (AssocGradedSummand R F k)
  exact Module.Finite.fg_top

private lemma lof_mem_span_of_fg {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q)
    (S : Finset (AssocGraded R F))
    (k : ℕ) (S_k : Finset (AssocGradedSummand R F k))
    (hSk : Submodule.span (R ⧸ q) (S_k : Set (AssocGradedSummand R F k)) = ⊤)
    (hSB : ∀ y ∈ S_k, DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) k y ∈ S)
    (x : AssocGradedSummand R F k) :
    letI : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
      Module.compHom (AssocGraded R F) (assocGradedAlgHom F a ha)
    DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) k x ∈
      Submodule.span (MvPolynomial (Fin s) (R ⧸ q)) (S : Set (AssocGraded R F)) := by
  let _ : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    Module.compHom (AssocGraded R F) (assocGradedAlgHom F a ha)
  have : IsScalarTower (R ⧸ q) (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    isScalarTower_assocGradedAlgHom F a ha
  have hx : x ∈ Submodule.span (R ⧸ q) (S_k : Set (AssocGradedSummand R F k)) := by
    rw [hSk]; trivial
  let B := Submodule.span (MvPolynomial (Fin s) (R ⧸ q)) (S : Set (AssocGraded R F))
  change DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) k x ∈ B
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hSB y hy)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact B.add_mem hy hz
  | smul c y _ hy =>
    rw [map_smul, ← algebraMap_smul (MvPolynomial (Fin s) (R ⧸ q)) c]
    exact B.smul_mem _ hy

private lemma lof_X_smul_mk {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R) (ha : ∀ i, a i ∈ q)
    (m : ℕ) (i : Fin s) (y : M) (hy : y ∈ F.N m) :
    letI : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
      Module.compHom (AssocGraded R F) (assocGradedAlgHom F a ha)
    (MvPolynomial.X i : MvPolynomial (Fin s) (R ⧸ q)) •
        DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) m ⟨Submodule.Quotient.mk ⟨y, hy⟩⟩ =
      DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) (m + 1)
        ⟨Submodule.Quotient.mk ⟨a i • y, by
          rw [add_comm m 1]; exact F.pow_smul_le 1 m (Submodule.smul_mem_smul
            (by simpa only [pow_one] using ha i) hy)⟩⟩ := by
  change assocGradedAlgHom F a ha (AddMonoidAlgebra.single (Finsupp.single i 1) 1) _ = _
  rw [assocGradedAlgHom_single, map_one, one_mul, monomOp_lof_mk]
  have h1 : coeffProd a (Finsupp.single i 1) • y = a i • y := by
    dsimp only [coeffProd]
    rw [Finset.prod_eq_single i
      (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, pow_zero])
      (fun hi => absurd (Finset.mem_univ i) hi), Finsupp.single_eq_same, pow_one]
  have hdeg : m + (Finsupp.single i 1).degree = m + 1 := by rw [Finsupp.degree_single]
  have hv₂ : coeffProd a (Finsupp.single i 1) • y ∈ F.N (m + 1) := by
    rw [h1, add_comm m 1]
    exact F.pow_smul_le 1 m (Submodule.smul_mem_smul (by simpa only [pow_one] using ha i) hy)
  rw [lof_mk_eq_of_eq F hdeg _ hv₂]
  exact congrArg (DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) (m + 1))
    (AssocGradedSummand.ext (congrArg Submodule.Quotient.mk (Subtype.ext h1)))

private lemma lof_succ_mem_of_stable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) {s : ℕ} (a : Fin s → R)
    (ha : Ideal.span (Set.range a) = q) (S : Finset (AssocGraded R F))
    (m : ℕ) (hm : q • F.N m = F.N (m + 1))
    (ih : ∀ z : AssocGradedSummand R F m,
      letI : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
        Module.compHom (AssocGraded R F)
          (assocGradedAlgHom F a fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩)
      DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) m z ∈
        Submodule.span (MvPolynomial (Fin s) (R ⧸ q)) (S : Set (AssocGraded R F)))
    (x : AssocGradedSummand R F (m + 1)) :
    letI : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
      Module.compHom (AssocGraded R F)
        (assocGradedAlgHom F a fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩)
    DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) (m + 1) x ∈
      Submodule.span (MvPolynomial (Fin s) (R ⧸ q)) (S : Set (AssocGraded R F)) := by
  have haq : ∀ i, a i ∈ q := fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩
  let _ : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    Module.compHom (AssocGraded R F) (assocGradedAlgHom F a haq)
  have : IsScalarTower (R ⧸ q) (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    isScalarTower_assocGradedAlgHom F a haq
  let B := Submodule.span (MvPolynomial (Fin s) (R ⧸ q)) (S : Set (AssocGraded R F))
  let π : F.N (m + 1) →ₗ[R] AssocGraded R F :=
    (DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) (m + 1)).restrictScalars R ∘ₗ
      (assocGradedSummandEquivQuot R F (m + 1)).symm.toLinearMap ∘ₗ
      Submodule.mkQ ((F.N (m + 1 + 1)).comap (F.N (m + 1)).subtype)
  obtain ⟨v⟩ := x
  induction v using Submodule.Quotient.induction_on with | _ mv =>
  change π mv ∈ B
  have hmv : mv.val ∈ Ideal.span (Set.range a) • F.N m := by
    rw [ha, hm]; exact mv.property
  have hgoal : ∀ w (hw_mem : w ∈ Ideal.span (Set.range a) • F.N m),
      ∀ hw : w ∈ F.N (m + 1), π ⟨w, hw⟩ ∈ B := by
    intro w hw_mem
    refine Submodule.smul_induction_on' hw_mem (fun r hr y hy hw => ?_)
      (fun v₁ hv₁ v₂ hv₂ h₁ h₂ hw => ?_)
    · rw [Ideal.mem_span_range_iff_exists_fun] at hr
      rcases hr with ⟨c, rfl⟩
      have hvec : (⟨(∑ i : Fin s, c i * a i) • y, hw⟩ : F.N (m + 1)) =
          ∑ i : Fin s, ⟨(c i * a i) • y, hm ▸ Submodule.smul_mem_smul
            (q.mul_mem_left (c i) (haq i)) hy⟩ := by
        ext; simp only [Finset.sum_smul, Submodule.coe_sum]
      rw [hvec, map_sum]
      refine B.sum_mem fun i _ => ?_
      have hX := lof_X_smul_mk F a haq m i y hy
      have hsmul : π ⟨(c i * a i) • y, hm ▸ Submodule.smul_mem_smul
          (q.mul_mem_left (c i) (haq i)) hy⟩ =
          (MvPolynomial.C (Ideal.Quotient.mk q (c i)) : MvPolynomial (Fin s) (R ⧸ q)) •
            ((MvPolynomial.X i : MvPolynomial (Fin s) (R ⧸ q)) •
              DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) m
                ⟨Submodule.Quotient.mk ⟨y, hy⟩⟩) := by
        rw [hX, ← MvPolynomial.algebraMap_eq, algebraMap_smul, ← map_smul]
        refine congrArg (DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) (m + 1)) ?_
        apply AssocGradedSummand.ext
        change Submodule.Quotient.mk ⟨(c i * a i) • y, _⟩ =
          (c i • Submodule.Quotient.mk (⟨a i • y, by
            rw [add_comm m 1]; exact F.pow_smul_le 1 m
              (Submodule.smul_mem_smul (by simpa only [pow_one] using haq i) hy)⟩ : F.N (m + 1)) :
            (F.N (m + 1)) ⧸ (F.N (m + 1 + 1)).comap (F.N (m + 1)).subtype)
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_smul (c i) (a i) y))
      rw [hsmul]
      exact B.smul_mem _ (B.smul_mem _ (ih _))
    · have hv₁' : v₁ ∈ F.N (m + 1) := by rw [← hm]; rw [ha] at hv₁; exact hv₁
      have hv₂' : v₂ ∈ F.N (m + 1) := by rw [← hm]; rw [ha] at hv₂; exact hv₂
      have hadd : (⟨v₁ + v₂, hw⟩ : F.N (m + 1)) = ⟨v₁, hv₁'⟩ + ⟨v₂, hv₂'⟩ := rfl
      rw [hadd, map_add]
      exact B.add_mem (h₁ hv₁') (h₂ hv₂')
  exact hgoal mv.val hmv mv.property

private lemma finite_assocGraded_of_stable {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} (F : q.Filtration M)
    (hF : F.Stable) {s : ℕ} (a : Fin s → R) (ha : Ideal.span (Set.range a) = q) :
    letI : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
      Module.compHom (AssocGraded R F)
        (assocGradedAlgHom F a fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩)
    Module.Finite (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) := by
  classical
  have haq : ∀ i, a i ∈ q := fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩
  let _ : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    Module.compHom (AssocGraded R F) (assocGradedAlgHom F a haq)
  obtain ⟨n₀, hn₀⟩ := hF
  choose S_k hS_k using fun k => assocGradedSummand_fg F k
  let S : Finset (AssocGraded R F) :=
    (Finset.range (n₀ + 1)).biUnion fun k =>
      (S_k k).image (DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) k)
  let B : Submodule (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    Submodule.span (MvPolynomial (Fin s) (R ⧸ q)) (S : Set (AssocGraded R F))
  have hB_lof : ∀ n (x : AssocGradedSummand R F n),
      DirectSum.lof (R ⧸ q) ℕ (AssocGradedSummand R F) n x ∈ B := by
    intro n
    induction n with
    | zero =>
      exact lof_mem_span_of_fg F a haq S 0 (S_k 0) (hS_k 0) fun y hy =>
        Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _),
          Finset.mem_image_of_mem _ hy⟩
    | succ m ih =>
      rcases le_or_gt (m + 1) n₀ with hm | hm
      · exact lof_mem_span_of_fg F a haq S (m + 1) (S_k (m + 1)) (hS_k (m + 1)) fun y hy =>
          Finset.mem_biUnion.mpr ⟨m + 1, Finset.mem_range.mpr (Nat.lt_succ_of_le hm),
            Finset.mem_image_of_mem _ hy⟩
      · exact lof_succ_mem_of_stable F a ha S m (hn₀ m (Nat.lt_succ_iff.mp hm)) ih
  have hB_mem : ∀ v : AssocGraded R F, v ∈ B := fun v => by
    induction v using DirectSum.induction_on with
    | zero => exact B.zero_mem
    | of k x => exact hB_lof k x
    | add _ _ h₁ h₂ => exact B.add_mem h₁ h₂
  have hB_top : B = ⊤ := eq_top_iff.mpr fun v _ => hB_mem v
  rw [Module.finite_def, ← hB_top]
  exact Submodule.fg_span S.finite_toSet

/-- The Hilbert–Samuel function `χ_F(n) = ℓ_R(M / F_n M)` of a filtration `F`. -/
def hilbertSamuelFunc (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) (n : ℕ) : ℕ :=
  (Module.length R (M ⧸ F.N n)).toNat

/-- The Hilbert–Poincaré series of the associated graded module `gr_F(M)` over `R ⧸ q`. -/
def assocGradedPoincareSeries (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) : PowerSeries ℤ :=
  poincareSeries (R ⧸ q) (assocGradedPiece R F)

/-- The Hilbert–Samuel dimension `d(M, F)` defined as the pole order at `t = 1` of the Poincaré
series of `gr_F(M)` (equals `deg H_{M,F} + 1` on `gr_F(M)` and `deg P_{M,F}` on `M`). -/
def samuelDim (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) : ℕ :=
  hilbertPoleOrder (assocGradedPoincareSeries R F)

/-- The Hilbert–Samuel multiplicity `e(M, F) = e(gr_F(M))`. -/
def samuelMultiplicity (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) : ℕ :=
  hilbertMultiplicity (assocGradedPoincareSeries R F)

/-- The Hilbert–Samuel polynomial `P_F ∈ ℚ[X]` of a filtration `F`, whose evaluation at large
`n` equals `χ_F(n) = ℓ_R(M / F_n M)`. -/
def hilbertSamuelPoly (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) : Polynomial ℚ :=
  Polynomial.hilbertPoly
    ((((1 - Polynomial.X) ^ samuelDim R F * Polynomial.C (hilbertSamuelFunc R F 0 : ℤ) +
        Polynomial.X * hilbertNumerator (assocGradedPoincareSeries R F))).map
      (Int.castRingHom ℚ))
    (samuelDim R F + 1)

/-- Equational lemma for `hilbertSamuelFunc`. -/
theorem hilbertSamuelFunc_eq (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    hilbertSamuelFunc R F n = (Module.length R (M ⧸ F.N n)).toNat := by
  rfl

/-- Equational lemma for `assocGradedPoincareSeries`. -/
@[simp]
theorem assocGradedPoincareSeries_eq (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {q : Ideal R} (F : q.Filtration M) :
    assocGradedPoincareSeries R F = poincareSeries (R ⧸ q) (assocGradedPiece R F) := by
  rfl

/-- Equational lemma for `samuelDim`. -/
theorem samuelDim_eq (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) :
    samuelDim R F = hilbertPoleOrder (assocGradedPoincareSeries R F) := by
  rfl

/-- Equational lemma for `samuelMultiplicity`. -/
theorem samuelMultiplicity_eq (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) :
    samuelMultiplicity R F = hilbertMultiplicity (assocGradedPoincareSeries R F) := by
  rfl

theorem assocGraded_serre_of_span {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F : q.Filtration M) (hF : F.Stable) {s : ℕ} (a : Fin s → R)
    (ha : Ideal.span (Set.range a) = q) :
    (∀ n, Module.length R (AssocGradedSummand R F n) ≠ ⊤) ∧
      (∃ f : Polynomial ℤ,
        (1 - PowerSeries.X) ^ s * assocGradedPoincareSeries R F = (f : PowerSeries ℤ)) ∧
      samuelDim R F ≤ s := by
  have haq : ∀ i, a i ∈ q := fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩
  let _ := MvPolynomial.gradedAlgebra (σ := Fin s) (R := R ⧸ q)
  let _ : DirectSum.Decomposition (assocGradedPiece R F) := decompositionAssocGraded R F
  let _ : Module (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    Module.compHom (AssocGraded R F) (assocGradedAlgHom F a haq)
  let _ : IsScalarTower (R ⧸ q) (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    isScalarTower_assocGradedAlgHom F a haq
  let _ : SetLike.GradedSMul (MvPolynomial.homogeneousSubmodule (Fin s) (R ⧸ q))
      (assocGradedPiece R F) := gradedSMul_assocGraded F a haq
  let _ : Module.Finite (MvPolynomial (Fin s) (R ⧸ q)) (AssocGraded R F) :=
    finite_assocGraded_of_stable F hF a ha
  have hne : ∀ n, Module.length R (AssocGradedSummand R F n) ≠ ⊤ := fun n => by
    have hfin := length_gradedPiece_ne_top (MvPolynomial.homogeneousSubmodule (Fin s) (R ⧸ q))
      (assocGradedPiece R F) (fun i => MvPolynomial.X i) (fun _ => 1)
      (fun _ => Nat.zero_lt_one)
      (fun i => MvPolynomial.isHomogeneous_X (R := R ⧸ q) (σ := Fin s) i)
      MvPolynomial.adjoin_range_X n
    rwa [← (assocGradedPieceEquivSummand R F n).length_eq,
      ← Module.length_eq_of_surjective (R := R ⧸ q) (S := R) Ideal.Quotient.mk_surjective]
      at hfin
  obtain ⟨f, hf⟩ := hilbert_serre_poincareSeries
    (MvPolynomial.homogeneousSubmodule (Fin s) (R ⧸ q)) (assocGradedPiece R F)
    (fun i => MvPolynomial.X i) (fun _ => 1) (fun _ => Nat.zero_lt_one)
    (fun i => MvPolynomial.isHomogeneous_X (R := R ⧸ q) (σ := Fin s) i) MvPolynomial.adjoin_range_X
  simp only [pow_one, Finset.prod_const, Finset.card_fin] at hf
  exact ⟨hne, ⟨f, hf.symm⟩, hilbertPoleOrder_le_of_mul_eq_poly hf.symm⟩

private lemma exists_fin_span_ideal {R : Type*} [CommRing R] [IsNoetherianRing R] (q : Ideal R) :
    ∃ (s : ℕ) (a : Fin s → R), Ideal.span (Set.range a) = q := by
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian q)
  have hT_coe : Ideal.span (T : Set R) = q := hT
  let e : T ≃ Fin T.card := Finset.equivFin T
  refine ⟨T.card, fun i => (e.symm i).val, ?_⟩
  rw [← hT_coe]
  congr 1
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).property, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩

theorem assocGraded_poincareSeries_rational {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F : q.Filtration M) (hF : F.Stable) :
    (∀ n, Module.length R (AssocGradedSummand R F n) ≠ ⊤) ∧
      (∃ (s : ℕ) (f : Polynomial ℤ),
        (1 - PowerSeries.X) ^ s * assocGradedPoincareSeries R F = (f : PowerSeries ℤ)) := by
  obtain ⟨s, a, ha⟩ := exists_fin_span_ideal q
  obtain ⟨h1, ⟨f, hf⟩, _⟩ := assocGraded_serre_of_span F hF a ha
  exact ⟨h1, ⟨s, f, hf⟩⟩

theorem length_quot_filtration_succ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Ideal R} (F : q.Filtration M) (n : ℕ) :
    Module.length R (M ⧸ F.N (n + 1)) =
      Module.length R (AssocGradedSummand R F n) + Module.length R (M ⧸ F.N n) := by
  let incl : AssocGradedSummand R F n →ₗ[R] M ⧸ F.N (n + 1) :=
    (Submodule.mapQ ((F.N (n + 1)).comap (F.N n).subtype) (F.N (n + 1)) (F.N n).subtype
      le_rfl).comp (assocGradedSummandEquivQuot R F n).toLinearMap
  let proj : M ⧸ F.N (n + 1) →ₗ[R] M ⧸ F.N n := Submodule.factor (F.mono n)
  have hinj : Function.Injective incl := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨v⟩ := x
    induction v using Submodule.Quotient.induction_on with | _ m =>
    change Submodule.Quotient.mk m.val = (0 : M ⧸ F.N (n + 1)) at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    exact AssocGradedSummand.ext ((Submodule.Quotient.mk_eq_zero _).mpr hx)
  have hsurj : Function.Surjective proj := Submodule.factor_surjective (F.mono n)
  have hex : Function.Exact incl proj := by
    rw [LinearMap.exact_iff]
    ext y
    induction y using Submodule.Quotient.induction_on with | _ m =>
    simp only [LinearMap.mem_ker, LinearMap.mem_range, proj]
    constructor
    · intro hm
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hm
      exact ⟨⟨Submodule.Quotient.mk ⟨m, hm⟩⟩, rfl⟩
    · rintro ⟨x, hxy⟩
      rw [← hxy]
      obtain ⟨v⟩ := x
      induction v using Submodule.Quotient.induction_on with | _ m₀ =>
      change Submodule.factor (F.mono n) (Submodule.Quotient.mk m₀.val) = 0
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact m₀.property
  exact Module.length_eq_add_of_exact incl proj hinj hsurj hex

private lemma length_quot_filtration_ne_top {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F : q.Filtration M) (hF : F.Stable) (h0 : Module.length R (M ⧸ F.N 0) ≠ ⊤) :
    (∀ n, Module.length R (M ⧸ F.N n) ≠ ⊤) ∧
      ∀ n, hilbertSamuelFunc R F (n + 1) =
        gradedLength (R ⧸ q) (assocGradedPiece R F) n + hilbertSamuelFunc R F n := by
  have hgr := (assocGraded_poincareSeries_rational F hF).1
  have hlen : ∀ n, Module.length R (M ⧸ F.N n) ≠ ⊤ := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih =>
      rw [length_quot_filtration_succ]
      exact WithTop.add_ne_top.mpr ⟨hgr k, ih⟩
  refine ⟨hlen, fun n => ?_⟩
  have hsucc := length_quot_filtration_succ F n
  have h1 : (hilbertSamuelFunc R F (n + 1) : ℕ∞) =
      Module.length R (AssocGradedSummand R F n) + Module.length R (M ⧸ F.N n) := by
    rw [← hsucc, hilbertSamuelFunc_eq, ENat.natCast_toNat (hlen (n + 1))]
  have h2 : Module.length R (AssocGradedSummand R F n) =
      (gradedLength (R ⧸ q) (assocGradedPiece R F) n : ℕ∞) := by
    rw [gradedLength_eq, gradedLength_assocGradedPiece_eq,
      ← (assocGradedSummandEquivQuot R F n).length_eq, ENat.natCast_toNat (hgr n)]
  have h3 : Module.length R (M ⧸ F.N n) = (hilbertSamuelFunc R F n : ℕ∞) := by
    rw [hilbertSamuelFunc_eq, ENat.natCast_toNat (hlen n)]
  rw [h2, h3] at h1
  exact_mod_cast h1

/-- Finite `R`-length and one-step recursion for `hilbertSamuelFunc` when `F` is stable and
`F.N 0 = ⊤`. -/
theorem length_quot_filtration_ne_top_of_top {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F : q.Filtration M) (hF : F.Stable) (h0 : F.N 0 = ⊤) :
    (∀ n, Module.length R (M ⧸ F.N n) ≠ ⊤) ∧
      ∀ n, hilbertSamuelFunc R F (n + 1) =
        gradedLength (R ⧸ q) (assocGradedPiece R F) n + hilbertSamuelFunc R F n := by
  have hsub : Subsingleton (M ⧸ F.N 0) :=
    Submodule.Quotient.subsingleton_iff.mpr h0
  have hlen0 : Module.length R (M ⧸ F.N 0) ≠ ⊤ := by
    rw [Module.length_eq_zero]
    exact (WithTop.coe_zero (α := ℕ)).symm ▸ WithTop.coe_ne_top
  exact length_quot_filtration_ne_top F hF hlen0

private lemma hilbertSamuel_series_eq {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F : q.Filtration M) (hF : F.Stable) (h0 : Module.length R (M ⧸ F.N 0) ≠ ⊤) :
    let χ : PowerSeries ℤ := PowerSeries.mk fun n => (hilbertSamuelFunc R F n : ℤ)
    let num : Polynomial ℤ :=
      (1 - Polynomial.X) ^ samuelDim R F * Polynomial.C (hilbertSamuelFunc R F 0 : ℤ) +
        Polynomial.X * hilbertNumerator (assocGradedPoincareSeries R F)
    (1 - PowerSeries.X) ^ (samuelDim R F + 1) * χ = (num : PowerSeries ℤ) := by
  intro χ num
  have hsucc := (length_quot_filtration_ne_top F hF h0).2
  have hstep : (1 - PowerSeries.X) * χ =
      PowerSeries.C (hilbertSamuelFunc R F 0 : ℤ) +
        PowerSeries.X * assocGradedPoincareSeries R F := by
    ext n
    cases n with
    | zero =>
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero, map_add,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_mk, χ]
      exact (add_zero _).symm
    | succ k =>
      rw [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_succ_C, zero_add,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      simp only [χ, PowerSeries.coeff_mk, assocGradedPoincareSeries_eq, poincareSeries_coeff]
      have hk := hsucc k
      omega
  have hrat := (assocGraded_poincareSeries_rational F hF).2
  have hspec : ((1 : PowerSeries ℤ) - PowerSeries.X) ^ samuelDim R F *
      assocGradedPoincareSeries R F =
      (hilbertNumerator (assocGradedPoincareSeries R F) : PowerSeries ℤ) :=
    (hilbertPoleOrder_spec hrat).1
  rw [pow_succ, mul_assoc, hstep, mul_add,
    mul_left_comm ((1 - PowerSeries.X) ^ samuelDim R F) PowerSeries.X, hspec]
  simp only [num, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C]

theorem hilbertSamuel_polynomial_eval_eq {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F : q.Filtration M) (hF : F.Stable) (h0 : Module.length R (M ⧸ F.N 0) ≠ ⊤) :
    ∃ N : ℕ, ∀ n ≥ N, (hilbertSamuelFunc R F n : ℚ) = (hilbertSamuelPoly R F).eval (n : ℚ) := by
  let num : Polynomial ℤ :=
    (1 - Polynomial.X) ^ samuelDim R F * Polynomial.C (hilbertSamuelFunc R F 0 : ℤ) +
      Polynomial.X * hilbertNumerator (assocGradedPoincareSeries R F)
  let χ : PowerSeries ℤ := PowerSeries.mk fun n => (hilbertSamuelFunc R F n : ℤ)
  have hser := hilbertSamuel_series_eq F hF h0
  refine ⟨num.natDegree + 1, fun n hn => ?_⟩
  have hmap : PowerSeries.map (Int.castRingHom ℚ) χ =
      ((num.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ (samuelDim R F + 1)).val := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hser
    simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X,
      ← Polynomial.polynomial_map_coe] at hm
    have hmul := congrArg ((PowerSeries.invOneSubPow ℚ (samuelDim R F + 1)).val * ·) hm
    rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.val_inv, one_mul,
      mul_comm (PowerSeries.invOneSubPow ℚ (samuelDim R F + 1)).val] at hmul
    exact hmul
  have hdeg : (num.map (Int.castRingHom ℚ)).natDegree < n :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_of_succ_le hn)
  have hcoeff := Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval (samuelDim R F + 1) hdeg
  rw [← hmap, PowerSeries.coeff_map, PowerSeries.coeff_mk] at hcoeff
  dsimp only [num, hilbertSamuelPoly] at hcoeff ⊢
  change ((hilbertSamuelFunc R F n : ℤ) : ℚ) = _ at hcoeff
  rw [Int.cast_natCast] at hcoeff
  exact hcoeff

private lemma hilbertSamuelPoly_zero_of_mult_zero {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F : q.Filtration M) (hF : F.Stable) (hcase : 1 ≤ samuelDim R F ∨ F.N 0 = ⊤)
    (he0 : samuelMultiplicity R F = 0) :
    (hilbertSamuelPoly R F).natDegree = samuelDim R F ∧
      (hilbertSamuelPoly R F).leadingCoeff =
        (samuelMultiplicity R F : ℚ) / ((samuelDim R F).factorial : ℚ) := by
  have hrat := (assocGraded_poincareSeries_rational F hF).2
  have hnonneg := poincareSeries_coeff_nonneg (R ⧸ q) (assocGradedPiece R F)
  have he_cast : (samuelMultiplicity R F : ℤ) =
      (hilbertNumerator (assocGradedPoincareSeries R F)).eval 1 :=
    hilbertMultiplicity_cast_eq hrat hnonneg
  have hd0 : samuelDim R F = 0 := by
    by_contra hdne
    have hpos :=
      hilbertNumerator_eval_one_pos_of_poleOrder_pos hrat hnonneg (Nat.pos_of_ne_zero hdne)
    change 0 < (hilbertNumerator (assocGradedPoincareSeries R F)).eval 1 at hpos
    rw [← he_cast, he0] at hpos; omega
  have hP0 : assocGradedPoincareSeries R F = 0 :=
    (hilbertMultiplicity_eq_zero_iff hrat hnonneg).mp he0
  have htop : F.N 0 = ⊤ := hcase.resolve_left (by rw [hd0]; decide)
  have hc0 : hilbertSamuelFunc R F 0 = 0 := by
    have := Submodule.Quotient.subsingleton_iff.mpr htop
    rw [hilbertSamuelFunc_eq, Module.length_eq_zero, ENat.toNat_zero]
  have hg0 : hilbertNumerator (assocGradedPoincareSeries R F) = 0 :=
    (eq_hilbertPoleOrder_and_numerator (P := assocGradedPoincareSeries R F) (d := 0) (g := 0)
      (by rw [hP0, mul_zero, Polynomial.coe_zero]) (Or.inl rfl)).2
  have hH0 : hilbertSamuelPoly R F = 0 := by
    dsimp only [hilbertSamuelPoly]
    rw [hc0, hg0, Nat.cast_zero, Polynomial.C_0, mul_zero, zero_add, mul_zero,
      Polynomial.map_zero, Polynomial.hilbertPoly_zero_left]
  simp only [hH0, Polynomial.natDegree_zero, Polynomial.leadingCoeff_zero, hd0, he0,
    Nat.cast_zero, zero_div, and_self]

theorem hilbertSamuel_polynomial_natDegree_and_leadingCoeff {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R}
    [IsArtinianRing (R ⧸ q)] (F : q.Filtration M) (hF : F.Stable)
    (hcase : 1 ≤ samuelDim R F ∨ F.N 0 = ⊤) :
    (hilbertSamuelPoly R F).natDegree = samuelDim R F ∧
      (hilbertSamuelPoly R F).leadingCoeff =
        (samuelMultiplicity R F : ℚ) / ((samuelDim R F).factorial : ℚ) := by
  rcases Nat.eq_zero_or_pos (samuelMultiplicity R F) with he0 | he_pos
  · exact hilbertSamuelPoly_zero_of_mult_zero F hF hcase he0
  · let P := assocGradedPoincareSeries R F
    let d := samuelDim R F
    let g := hilbertNumerator P
    let num : Polynomial ℤ :=
      (1 - Polynomial.X) ^ d * Polynomial.C (hilbertSamuelFunc R F 0 : ℤ) + Polynomial.X * g
    let qnum : Polynomial ℚ := num.map (Int.castRingHom ℚ)
    have hrat := (assocGraded_poincareSeries_rational F hF).2
    have he_cast := hilbertMultiplicity_cast_eq hrat (poincareSeries_coeff_nonneg (R ⧸ q) _)
    have hq_ev1 : qnum.eval (1 : ℚ) = ((num.eval (1 : ℤ) : ℤ) : ℚ) := by
      rw [show qnum = num.map (Int.castRingHom ℚ) from rfl, Polynomial.eval_map,
        ← map_one (Int.castRingHom ℚ), Polynomial.eval₂_at_apply]; rfl
    have hnum_ev1 : num.eval 1 = (samuelMultiplicity R F : ℤ) := by
      rcases hcase with hd_pos | htop
      · have h0d : ((1 : ℤ) - 1) ^ d = 0 := by rw [sub_self, zero_pow (by omega)]
        simp only [num, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
          h0d, zero_mul, zero_add, one_mul]
        exact he_cast.symm
      · have hc0 : hilbertSamuelFunc R F 0 = 0 := by
          have := Submodule.Quotient.subsingleton_iff.mpr htop
          rw [hilbertSamuelFunc_eq, Module.length_eq_zero, ENat.toNat_zero]
        simp only [num, hc0, Nat.cast_zero, Polynomial.C_0, mul_zero, zero_add,
          Polynomial.eval_mul, Polynomial.eval_X, one_mul]
        exact he_cast.symm
    have hqne1 : qnum.eval 1 ≠ 0 := by rw [hq_ev1, hnum_ev1]; exact_mod_cast he_pos.ne'
    have hqne : qnum ≠ 0 := fun h0 => hqne1 (by rw [h0, Polynomial.eval_zero])
    have hrm : qnum.rootMultiplicity 1 = 0 :=
      Polynomial.rootMultiplicity_eq_zero (show ¬qnum.IsRoot 1 from hqne1)
    have hdeg : (hilbertSamuelPoly R F).natDegree = d := by
      dsimp only [hilbertSamuelPoly]; change (Polynomial.hilbertPoly qnum (d + 1)).natDegree = d
      rw [Polynomial.natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hqne
        (by rw [hrm]; omega), hrm, Nat.sub_zero, Nat.add_sub_cancel]
    refine ⟨hdeg, ?_⟩
    rw [Polynomial.leadingCoeff, hdeg]
    dsimp only [hilbertSamuelPoly]; change (Polynomial.hilbertPoly qnum (d + 1)).coeff d = _
    rw [coeff_hilbertPoly_sub_one, hq_ev1, hnum_ev1, div_eq_mul_inv]
    simp only [Int.cast_natCast]; rfl

/-- **Hilbert–Samuel polynomial theorem** (Atiyah–Macdonald 1969; Matsumura 1986):
for a stable `q`-filtration `F` with `ℓ_R(M / F_0) < ∞`, there exists a
unique polynomial `P_F ∈ ℚ[X]` matching `ℓ_R(M / F_n)` for all large `n`; when `F_0 = M` or
`1 ≤ samuelDim R F`, it has degree `samuelDim R F` and leading coefficient
`samuelMultiplicity R F / (samuelDim R F)!`. -/
theorem hilbertSamuel_polynomial_existsUnique {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F : q.Filtration M) (hF : F.Stable) (h0 : Module.length R (M ⧸ F.N 0) ≠ ⊤) :
    ∃! H : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N, (hilbertSamuelFunc R F n : ℚ) = H.eval (n : ℚ) := by
  obtain ⟨N, hN⟩ := hilbertSamuel_polynomial_eval_eq F hF h0
  exact ⟨hilbertSamuelPoly R F, ⟨N, hN⟩, fun H ⟨N', hN'⟩ =>
    poly_eq_of_eventually_eval_eq ⟨max N N', fun n hn => by
      rw [← hN' n ((le_max_right _ _).trans hn), ← hN n ((le_max_left _ _).trans hn)]⟩⟩

/-- Monotonicity of `hilbertSamuelFunc` under filtration submodule inclusion. -/
theorem hilbertSamuelFunc_le_of_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q₁ q₂ : Ideal R} (F₁ : q₁.Filtration M) (F₂ : q₂.Filtration M) {n₁ n₂ : ℕ}
    (hle : F₁.N n₁ ≤ F₂.N n₂) (hfin : Module.length R (M ⧸ F₁.N n₁) ≠ ⊤) :
    hilbertSamuelFunc R F₂ n₂ ≤ hilbertSamuelFunc R F₁ n₁ := by
  have hsurj : Function.Surjective (Submodule.factor hle) := Submodule.factor_surjective hle
  have hadd := Module.length_eq_add_of_exact (LinearMap.ker (Submodule.factor hle)).subtype
    (Submodule.factor hle) Subtype.val_injective hsurj
    (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm)
  have hle_len : Module.length R (M ⧸ F₂.N n₂) ≤ Module.length R (M ⧸ F₁.N n₁) := by
    rw [hadd]; exact le_add_self
  have hne2 : Module.length R (M ⧸ F₂.N n₂) ≠ ⊤ := ne_top_of_le_ne_top hfin hle_len
  rw [← ENat.natCast_toNat hfin, ← ENat.natCast_toNat hne2] at hle_len
  exact_mod_cast hle_len

/-- Degree comparison for polynomials in `ℚ[X]` from an asymptotic linear-argument bound. -/
theorem natDegree_le_of_comp_le {P₁ P₂ : Polynomial ℚ} {k n₀ : ℕ} (hk : 1 ≤ k)
    (h2 : ∃ N : ℕ, ∀ n ≥ N, P₂.eval (n : ℚ) ≤ P₁.eval ((k * n + n₀ : ℕ) : ℚ))
    (hP₂ : P₂ ≠ 0) (hnn₂ : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ P₂.eval (n : ℚ)) :
    P₂.natDegree ≤ P₁.natDegree := by
  obtain ⟨N₂, hN₂⟩ := h2
  let lin : Polynomial ℚ := Polynomial.C (k : ℚ) * Polynomial.X + Polynomial.C (n₀ : ℚ)
  let Q₁ : Polynomial ℚ := P₁.comp lin
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin_deg : lin.natDegree = 1 := by
    dsimp only [lin]; rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hk_ne]
  have hQ₁_deg : Q₁.natDegree = P₁.natDegree := by
    dsimp only [Q₁]; rw [Polynomial.natDegree_comp, hlin_deg, mul_one]
  have hdiff : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (Q₁ - P₂).eval (n : ℚ) :=
    ⟨N₂, fun n hn => by
      simp only [Polynomial.eval_sub, Q₁, lin, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hn' := hN₂ n hn
      push_cast at hn'
      linarith⟩
  have hlc2 : 0 < P₂.leadingCoeff := poly_eval_nonneg_leadingCoeff_pos hP₂ hnn₂
  by_contra hlt
  push Not at hlt
  have hdeg : (Q₁ - P₂).natDegree = P₂.natDegree := by
    rw [sub_eq_neg_add, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [hQ₁_deg, Polynomial.natDegree_neg]; exact hlt), Polynomial.natDegree_neg]
  have hne : Q₁ - P₂ ≠ 0 := fun h0 => by
    have := congrArg Polynomial.natDegree h0
    rw [hdeg, Polynomial.natDegree_zero] at this; omega
  have hpos := poly_eval_nonneg_leadingCoeff_pos hne hdiff
  have hlc_eq : (Q₁ - P₂).leadingCoeff = -P₂.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hQ₁_deg ▸ hlt), zero_sub, ← Polynomial.leadingCoeff]
  linarith

private lemma leadingCoeff_le_of_shift_le {P₁ P₂ : Polynomial ℚ} {n₀ : ℕ}
    (h2 : ∃ N : ℕ, ∀ n ≥ N, P₂.eval (n : ℚ) ≤ P₁.eval ((n + n₀ : ℕ) : ℚ))
    (hdeg : P₁.natDegree = P₂.natDegree) :
    P₂.leadingCoeff ≤ P₁.leadingCoeff := by
  obtain ⟨N₂, hN₂⟩ := h2
  let Q₁ : Polynomial ℚ := P₁.comp (Polynomial.X + Polynomial.C (n₀ : ℚ))
  have hQ₁_deg : Q₁.natDegree = P₁.natDegree := by
    dsimp only [Q₁]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hQ₁_lc : Q₁.leadingCoeff = P₁.leadingCoeff := by
    dsimp only [Q₁]
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have hc0 : (Q₁ - P₂).coeff P₁.natDegree = P₁.leadingCoeff - P₂.leadingCoeff := by
    rw [Polynomial.coeff_sub, ← hQ₁_deg, ← Polynomial.leadingCoeff, hQ₁_lc,
      hQ₁_deg, hdeg, ← Polynomial.leadingCoeff]
  by_contra hlt
  push Not at hlt
  have hne : Q₁ - P₂ ≠ 0 := fun h0 => by
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff P₁.natDegree) h0
    rw [hc0, Polynomial.coeff_zero] at hc
    linarith
  have hdeg' : (Q₁ - P₂).natDegree = P₂.natDegree := by
    refine le_antisymm
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [hQ₁_deg, hdeg]) le_rfl)) ?_
    rw [← hdeg]
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hc0]
    linarith
  have hpos := poly_eval_nonneg_leadingCoeff_pos hne ⟨N₂, fun n hn => by
    simp only [Polynomial.eval_sub, Q₁, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    have hn' := hN₂ n hn
    push_cast at hn'
    linarith⟩
  rw [Polynomial.leadingCoeff, hdeg', ← hdeg, hc0] at hpos
  linarith

private lemma natDegree_and_lc_eq_of_shift_le {P₁ P₂ : Polynomial ℚ} {n₀ : ℕ}
    (h1 : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ P₁.eval (n : ℚ) ∧ P₁.eval (n : ℚ) ≤ P₂.eval ((n + n₀ : ℕ) : ℚ))
    (h2 : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ P₂.eval (n : ℚ) ∧ P₂.eval (n : ℚ) ≤ P₁.eval ((n + n₀ : ℕ) : ℚ)) :
    P₁.natDegree = P₂.natDegree ∧ P₁.leadingCoeff = P₂.leadingCoeff := by
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  have h1' : ∃ N : ℕ, ∀ n ≥ N, P₁.eval (n : ℚ) ≤ P₂.eval ((1 * n + n₀ : ℕ) : ℚ) :=
    ⟨N₁, fun n hn => by simpa only [one_mul] using (hN₁ n hn).2⟩
  have h2' : ∃ N : ℕ, ∀ n ≥ N, P₂.eval (n : ℚ) ≤ P₁.eval ((1 * n + n₀ : ℕ) : ℚ) :=
    ⟨N₂, fun n hn => by simpa only [one_mul] using (hN₂ n hn).2⟩
  rcases eq_or_ne P₁ 0 with rfl | hP₁
  · have hP₂0 : P₂ = 0 := poly_eq_of_eventually_eval_eq ⟨N₂, fun n hn => by
      have hn2 := hN₂ n hn; simp only [Polynomial.eval_zero] at hn2 ⊢; linarith⟩
    rw [hP₂0]; exact ⟨rfl, rfl⟩
  · rcases eq_or_ne P₂ 0 with rfl | hP₂
    · have hP₁0 : P₁ = 0 := poly_eq_of_eventually_eval_eq ⟨N₁, fun n hn => by
        have hn1 := hN₁ n hn; simp only [Polynomial.eval_zero] at hn1 ⊢; linarith⟩
      exact absurd hP₁0 hP₁
    · have hd1 : P₂.natDegree ≤ P₁.natDegree :=
        natDegree_le_of_comp_le le_rfl h2' hP₂ ⟨N₂, fun n hn => (hN₂ n hn).1⟩
      have hd2 : P₁.natDegree ≤ P₂.natDegree :=
        natDegree_le_of_comp_le le_rfl h1' hP₁ ⟨N₁, fun n hn => (hN₁ n hn).1⟩
      have hdeg := le_antisymm hd2 hd1
      have hlc1 : P₂.leadingCoeff ≤ P₁.leadingCoeff :=
        leadingCoeff_le_of_shift_le ⟨N₂, fun n hn => (hN₂ n hn).2⟩ hdeg
      have hlc2 : P₁.leadingCoeff ≤ P₂.leadingCoeff :=
        leadingCoeff_le_of_shift_le ⟨N₁, fun n hn => (hN₁ n hn).2⟩ hdeg.symm
      exact ⟨hdeg, le_antisymm hlc2 hlc1⟩

theorem hilbertSamuel_filtration_independence {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F F' : q.Filtration M) (hF : F.Stable) (hF' : F'.Stable)
    (h0 : F.N 0 = ⊤) (h0' : F'.N 0 = ⊤) :
    samuelDim R F = samuelDim R F' ∧ samuelMultiplicity R F = samuelMultiplicity R F' := by
  obtain ⟨n₀, hn₀⟩ := hF.bounded_difference hF' (h0.trans h0'.symm)
  have hfin1 := (length_quot_filtration_ne_top_of_top F hF h0).1
  have hfin2 := (length_quot_filtration_ne_top_of_top F' hF' h0').1
  obtain ⟨N₁, hN₁⟩ := hilbertSamuel_polynomial_eval_eq F hF (hfin1 0)
  obtain ⟨N₂, hN₂⟩ := hilbertSamuel_polynomial_eval_eq F' hF' (hfin2 0)
  have hshift := natDegree_and_lc_eq_of_shift_le
    (P₁ := hilbertSamuelPoly R F) (P₂ := hilbertSamuelPoly R F') (n₀ := n₀)
    ⟨max N₁ N₂, fun n hn => by
      have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
      have hn2 : N₂ ≤ n + n₀ := le_trans ((le_max_right _ _).trans hn) (Nat.le_add_right _ _)
      rw [← hN₁ n hn1, ← hN₂ (n + n₀) hn2]
      exact ⟨Nat.cast_nonneg _,
        Nat.cast_le.mpr (hilbertSamuelFunc_le_of_le F' F (hn₀ n).2 (hfin2 (n + n₀)))⟩⟩
    ⟨max N₁ N₂, fun n hn => by
      have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
      have hn1 : N₁ ≤ n + n₀ := le_trans ((le_max_left _ _).trans hn) (Nat.le_add_right _ _)
      rw [← hN₂ n hn2, ← hN₁ (n + n₀) hn1]
      exact ⟨Nat.cast_nonneg _,
        Nat.cast_le.mpr (hilbertSamuelFunc_le_of_le F F' (hn₀ n).1 (hfin1 (n + n₀)))⟩⟩
  have hdl1 := hilbertSamuel_polynomial_natDegree_and_leadingCoeff F hF (Or.inr h0)
  have hdl2 := hilbertSamuel_polynomial_natDegree_and_leadingCoeff F' hF' (Or.inr h0')
  have hd_eq : samuelDim R F = samuelDim R F' := by rw [← hdl1.1, ← hdl2.1, hshift.1]
  refine ⟨hd_eq, ?_⟩
  have hlc_eq := hdl1.2.symm.trans (hshift.2.trans hdl2.2)
  rw [hd_eq] at hlc_eq
  have hfac_ne : ((samuelDim R F').factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact_mod_cast (div_left_inj₀ hfac_ne).mp hlc_eq

private lemma hilbertSamuelPoly_zero_eq_mult_zero {P : Polynomial ℚ} {d₀ e₀ : ℕ}
    (hPd : P.natDegree = d₀) (hPlc : P.leadingCoeff = (e₀ : ℚ) / (d₀.factorial : ℚ))
    (hP0 : P = 0) : d₀ = 0 ∧ e₀ = 0 := by
  have hfac : (d₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd0 : d₀ = 0 := by rw [← hPd, hP0, Polynomial.natDegree_zero]
  have he0_q : (e₀ : ℚ) / (d₀.factorial : ℚ) = 0 := by
    rw [← hPlc, hP0, Polynomial.leadingCoeff_zero]
  rw [div_eq_zero_iff] at he0_q
  exact ⟨hd0, by exact_mod_cast he0_q.resolve_right hfac⟩

private lemma hilbertSamuelPoly_add_deg_of_lt {H A B : Polynomial ℚ} {d da db : ℕ}
    (hsum : H = A + B) (hd : H.natDegree = d) (ha : A.natDegree = da)
    (hb : B.natDegree = db) (hlt : da < db) : d = db := by
  have hdeg : H.natDegree = db := by
    rw [hsum, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [ha, hb]; exact hlt), hb]
  exact hd.symm.trans hdeg

private lemma hilbertSamuelPoly_add_dim_and_mult {H H' H'' : Polynomial ℚ}
    {d d' d'' e e' e'' : ℕ} (hsum : H = H' + H'')
    (hnn' : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ H'.eval (n : ℚ))
    (hnn'' : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ H''.eval (n : ℚ))
    (hd : H.natDegree = d) (hlc : H.leadingCoeff = (e : ℚ) / (d.factorial : ℚ))
    (hd' : H'.natDegree = d') (hlc' : H'.leadingCoeff = (e' : ℚ) / (d'.factorial : ℚ))
    (hd'' : H''.natDegree = d'') (hlc'' : H''.leadingCoeff = (e'' : ℚ) / (d''.factorial : ℚ)) :
    d = max d' d'' ∧ (d' = d'' → e = e' + e'') := by
  have he_cancel : ∀ {P : Polynomial ℚ} {d₀ e₁ e₂ : ℕ},
      P.natDegree = d₀ → (e₁ : ℚ) / (d₀.factorial : ℚ) = (e₂ : ℚ) / (d₀.factorial : ℚ) →
        e₁ = e₂ := fun {_ d₀ e₁ e₂} _ hc => by
    have hfac : (d₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact_mod_cast (div_left_inj₀ hfac).mp hc
  rcases eq_or_ne H' 0 with rfl | hH'
  · rw [zero_add] at hsum
    obtain ⟨hd'0, he'0⟩ := hilbertSamuelPoly_zero_eq_mult_zero hd' hlc' rfl
    have hdeq : d = d'' := by rw [← hd, hsum, hd'']
    refine ⟨by rw [hdeq, hd'0, Nat.zero_max], fun _ => ?_⟩
    rw [he'0, zero_add]
    exact he_cancel hd'' (by rw [← hlc'', ← hsum, hlc, hdeq])
  · rcases eq_or_ne H'' 0 with rfl | hH''
    · rw [add_zero] at hsum
      obtain ⟨hd''0, he''0⟩ := hilbertSamuelPoly_zero_eq_mult_zero hd'' hlc'' rfl
      have hdn : d = d' := by rw [← hd, hsum, hd']
      refine ⟨by rw [hdn, hd''0, Nat.max_zero], fun _ => ?_⟩
      rw [he''0, add_zero]
      exact he_cancel hd' (by rw [← hlc', ← hsum, hlc, hdn])
    · have hlc_pos' : 0 < H'.leadingCoeff := poly_eval_nonneg_leadingCoeff_pos hH' hnn'
      have hlc_pos'' : 0 < H''.leadingCoeff := poly_eval_nonneg_leadingCoeff_pos hH'' hnn''
      rcases lt_trichotomy d' d'' with hlt | heq | hgt
      · have hdeq := hilbertSamuelPoly_add_deg_of_lt hsum hd hd' hd'' hlt
        exact ⟨by omega, fun h => by omega⟩
      · have hc' : H'.coeff d' = (e' : ℚ) / (d'.factorial : ℚ) := by
          nth_rw 1 [← hd']
          rw [← Polynomial.leadingCoeff, hlc']
        have hd''eq : H''.natDegree = d' := hd''.trans heq.symm
        have hc'' : H''.coeff d' = (e'' : ℚ) / (d'.factorial : ℚ) := by
          nth_rw 1 [← hd''eq]
          rw [← Polynomial.leadingCoeff, hlc'', heq]
        have hne0 : (H'.coeff d' + H''.coeff d') ≠ 0 := by
          have hc'_pos : H'.coeff d' = H'.leadingCoeff := by
            nth_rw 1 [← hd']
            rw [← Polynomial.leadingCoeff]
          have hc''_pos : H''.coeff d' = H''.leadingCoeff := by
            nth_rw 1 [← hd''eq]
            rw [← Polynomial.leadingCoeff]
          rw [hc'_pos, hc''_pos]
          linarith
        have hdeg : H.natDegree = d' := le_antisymm
          (hsum ▸ (Polynomial.natDegree_add_le _ _).trans (max_le hd'.le (hd''.trans heq.symm).le))
          (Polynomial.le_natDegree_of_ne_zero (by rw [hsum, Polynomial.coeff_add]; exact hne0))
        have hd_eq : d = d' := by rw [← hd, hdeg]
        have hc : H.coeff d' = (e : ℚ) / (d'.factorial : ℚ) := by
          nth_rw 1 [← hd_eq, ← hd]
          rw [← Polynomial.leadingCoeff, hlc, hd_eq]
        have h1 : H.coeff d' = H'.coeff d' + H''.coeff d' := by rw [hsum, Polynomial.coeff_add]
        rw [hc, hc', hc'', ← add_div] at h1
        norm_cast at h1
        exact ⟨by rw [hd_eq, heq, max_self], fun _ => he_cancel hd' h1⟩
      · have hdeq := hilbertSamuelPoly_add_deg_of_lt
          (hsum.trans (add_comm _ _)) hd hd'' hd' hgt
        exact ⟨by omega, fun h => by omega⟩

/-- Artin–Rees stability of the induced comap filtration along an injective linear map. -/
theorem stable_comap_of_injective {R M' M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (q : Ideal R) (f : M' →ₗ[R] M) (hf : Function.Injective f) :
    ∃ F' : q.Filtration M',
      (∀ n, F'.N n = ((q.stableFiltration (⊤ : Submodule R M)).N n).comap f) ∧
        F'.N 0 = ⊤ ∧ F'.Stable := by
  let F := q.stableFiltration (⊤ : Submodule R M)
  let F' : q.Filtration M' :=
    { N := fun n => (F.N n).comap f
      mono := fun n => Submodule.comap_mono (F.mono n)
      smul_le := fun n m' hm' => by
        rw [Submodule.mem_comap]
        refine Submodule.smul_induction_on hm' (fun r hr y hy => ?_)
          (fun x y hx hy => by rw [map_add]; exact (F.N (n + 1)).add_mem hx hy)
        rw [map_smul]; exact F.smul_le n (Submodule.smul_mem_smul hr hy) }
  let G : q.Filtration M := F ⊓ q.trivialFiltration (LinearMap.range f)
  have hG_st : G.Stable := (q.stableFiltration_stable ⊤).inter_right (q.trivialFiltration _)
  obtain ⟨k, hk⟩ := hG_st
  refine ⟨F', fun _ => rfl, by simp [F', F], k, fun n hn => le_antisymm (F'.smul_le n) ?_⟩
  intro m' hm'
  have hmem : f m' ∈ G.N (n + 1) := ⟨hm', ⟨m', rfl⟩⟩
  rw [← hk n hn] at hmem
  have hmap : G.N n = (F'.N n).map f := by
    change F.N n ⊓ LinearMap.range f = ((F.N n).comap f).map f
    rw [Submodule.map_comap_eq, inf_comm]
  rw [hmap, ← Submodule.map_smul'' q (F'.N n) f] at hmem
  obtain ⟨z', hz', hfz⟩ := hmem
  rwa [← hf hfz]

/-- Exact-sequence additivity of `hilbertSamuelFunc` using the induced comap filtration. -/
theorem hilbertSamuelFunc_add_of_exact {R M' M M'' : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M'] [Module R M'] [Module.Finite R M']
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup M''] [Module R M''] [Module.Finite R M'']
    {q : Ideal R} [IsArtinianRing (R ⧸ q)] (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (F' : q.Filtration M')
    (hF'_eq : ∀ n, F'.N n = ((q.stableFiltration (⊤ : Submodule R M)).N n).comap f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hF' : F'.Stable) (hF'0 : F'.N 0 = ⊤) (n : ℕ) :
    hilbertSamuelFunc R (q.stableFiltration (⊤ : Submodule R M)) n =
      hilbertSamuelFunc R F' n +
        hilbertSamuelFunc R (q.stableFiltration (⊤ : Submodule R M'')) n := by
  let F := q.stableFiltration (⊤ : Submodule R M)
  let F'' := q.stableFiltration (⊤ : Submodule R M'')
  have hmap_g : (F.N n).map g = F''.N n := by
    simp only [F, F'', Ideal.stableFiltration_N, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr hg]
  let fb : M' ⧸ F'.N n →ₗ[R] M ⧸ F.N n := Submodule.mapQ (F'.N n) (F.N n) f (by rw [hF'_eq])
  let gb : M ⧸ F.N n →ₗ[R] M'' ⧸ F''.N n := Submodule.mapQ (F.N n) (F''.N n) g (by
    rw [← hmap_g]; exact Submodule.le_comap_map g (F.N n))
  have hfb_inj : Function.Injective fb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | _ m' =>
    change Submodule.Quotient.mk (f m') = (0 : M ⧸ F.N n) at hx
    rw [Submodule.Quotient.mk_eq_zero, ← Submodule.mem_comap (f := f), ← hF'_eq n] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  have hgb_surj : Function.Surjective gb := fun y => by
    induction y using Submodule.Quotient.induction_on with | _ m'' =>
    obtain ⟨m, rfl⟩ := hg m''
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  have hex : Function.Exact fb gb := by
    rw [LinearMap.exact_iff]
    ext y
    induction y using Submodule.Quotient.induction_on with | _ m =>
    simp only [LinearMap.mem_ker, LinearMap.mem_range, fb, gb]
    constructor
    · intro hm
      change Submodule.Quotient.mk (g m) = (0 : M'' ⧸ F''.N n) at hm
      rw [Submodule.Quotient.mk_eq_zero, ← hmap_g] at hm
      obtain ⟨m₀, hm₀, hgm⟩ := hm
      have hker : m - m₀ ∈ LinearMap.ker g := by simp [LinearMap.mem_ker, hgm]
      rw [hfg.linearMap_ker_eq] at hker
      obtain ⟨m', hm'⟩ := hker
      refine ⟨Submodule.Quotient.mk m', ?_⟩
      change Submodule.Quotient.mk (f m') = Submodule.Quotient.mk m
      rw [hm', Submodule.Quotient.eq]
      simpa using (F.N n).neg_mem hm₀
    · rintro ⟨x, hxy⟩
      rw [← hxy]
      induction x using Submodule.Quotient.induction_on with | _ m' =>
      change Submodule.Quotient.mk (g (f m')) = (0 : M'' ⧸ F''.N n)
      rw [hfg.apply_apply_eq_zero, Submodule.Quotient.mk_zero]
  have hadd := Module.length_eq_add_of_exact fb gb hfb_inj hgb_surj hex
  have hfin := (length_quot_filtration_ne_top_of_top F (q.stableFiltration_stable ⊤)
    (by simp [F])).1 n
  have hfin' := (length_quot_filtration_ne_top_of_top F' hF' hF'0).1 n
  have hfin'' := (length_quot_filtration_ne_top_of_top F'' (q.stableFiltration_stable ⊤)
    (by simp [F''])).1 n
  rw [← ENat.natCast_toNat hfin, ← ENat.natCast_toNat hfin', ← ENat.natCast_toNat hfin''] at hadd
  exact_mod_cast hadd

theorem hilbertSamuel_add_of_exact {R M' M M'' : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M'] [Module R M'] [Module.Finite R M']
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup M''] [Module R M''] [Module.Finite R M'']
    {q : Ideal R} [IsArtinianRing (R ⧸ q)] (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    samuelDim R (q.stableFiltration (⊤ : Submodule R M)) =
        max (samuelDim R (q.stableFiltration (⊤ : Submodule R M')))
            (samuelDim R (q.stableFiltration (⊤ : Submodule R M''))) ∧
      (samuelDim R (q.stableFiltration (⊤ : Submodule R M')) =
          samuelDim R (q.stableFiltration (⊤ : Submodule R M'')) →
        samuelMultiplicity R (q.stableFiltration (⊤ : Submodule R M)) =
          samuelMultiplicity R (q.stableFiltration (⊤ : Submodule R M')) +
            samuelMultiplicity R (q.stableFiltration (⊤ : Submodule R M''))) := by
  let F := q.stableFiltration (⊤ : Submodule R M)
  let F'' := q.stableFiltration (⊤ : Submodule R M'')
  let F'₀ := q.stableFiltration (⊤ : Submodule R M')
  obtain ⟨F', hF'_eq, hF'0, hF'_st⟩ := stable_comap_of_injective q f hf
  have hF0 : F.N 0 = ⊤ := by simp [F]
  have hF''0 : F''.N 0 = ⊤ := by simp [F'']
  have hF'₀0 : F'₀.N 0 = ⊤ := by simp [F'₀]
  have hfin := (length_quot_filtration_ne_top_of_top F (q.stableFiltration_stable ⊤) hF0).1 0
  have hfin' := (length_quot_filtration_ne_top_of_top F' hF'_st hF'0).1 0
  have hfin'' := (length_quot_filtration_ne_top_of_top F'' (q.stableFiltration_stable ⊤) hF''0).1 0
  obtain ⟨N, hN⟩ := hilbertSamuel_polynomial_eval_eq F (q.stableFiltration_stable ⊤) hfin
  obtain ⟨N', hN'⟩ := hilbertSamuel_polynomial_eval_eq F' hF'_st hfin'
  obtain ⟨N'', hN''⟩ := hilbertSamuel_polynomial_eval_eq F'' (q.stableFiltration_stable ⊤) hfin''
  have hpoly : hilbertSamuelPoly R F = hilbertSamuelPoly R F' + hilbertSamuelPoly R F'' := by
    refine poly_eq_of_eventually_eval_eq ⟨max N (max N' N''), fun n hn => ?_⟩
    rw [Polynomial.eval_add, ← hN n ((le_max_left _ _).trans hn),
      ← hN' n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)),
      ← hN'' n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))]
    have hfun := hilbertSamuelFunc_add_of_exact f g F' hF'_eq hg hfg hF'_st hF'0 n
    exact_mod_cast hfun
  have hdl := hilbertSamuel_polynomial_natDegree_and_leadingCoeff F (q.stableFiltration_stable ⊤)
    (Or.inr hF0)
  have hdl' := hilbertSamuel_polynomial_natDegree_and_leadingCoeff F' hF'_st (Or.inr hF'0)
  have hdl'' := hilbertSamuel_polynomial_natDegree_and_leadingCoeff F''
    (q.stableFiltration_stable ⊤) (Or.inr hF''0)
  have hind := hilbertSamuel_filtration_independence F' F'₀ hF'_st (q.stableFiltration_stable ⊤)
    hF'0 hF'₀0
  have hres := hilbertSamuelPoly_add_dim_and_mult hpoly
    ⟨N', fun n hn => by rw [← hN' n hn]; exact Nat.cast_nonneg _⟩
    ⟨N'', fun n hn => by rw [← hN'' n hn]; exact Nat.cast_nonneg _⟩
    hdl.1 hdl.2 hdl'.1 hdl'.2 hdl''.1 hdl''.2
  rw [hind.1, hind.2] at hres
  exact hres

theorem samuelDim_le_of_surjective {R M M'' : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup M''] [Module R M''] [Module.Finite R M'']
    {q : Ideal R} [IsArtinianRing (R ⧸ q)] (g : M →ₗ[R] M'') (hg : Function.Surjective g) :
    samuelDim R (q.stableFiltration (⊤ : Submodule R M'')) ≤
      samuelDim R (q.stableFiltration (⊤ : Submodule R M)) := by
  have : Module.Finite R (LinearMap.ker g) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hadd := hilbertSamuel_add_of_exact (q := q) (LinearMap.ker g).subtype g Subtype.val_injective
    hg (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm)
  rw [hadd.1]
  exact le_max_right _ _

/-- A prime ideal of `R ⧸ q` whose comap in `R` is maximal is itself maximal. -/
theorem quot_isMaximal_of_comap {R : Type*} [CommRing R] {q : Ideal R}
    {P : Ideal (R ⧸ q)} (hP : P.IsPrime) (hmax : (P.comap (Ideal.Quotient.mk q)).IsMaximal) :
    P.IsMaximal := by
  refine ⟨⟨hP.ne_top, fun Q hPQ => ?_⟩⟩
  have hsub : P.comap (Ideal.Quotient.mk q) < Q.comap (Ideal.Quotient.mk q) := by
    refine lt_of_le_not_ge (fun x hx => hPQ.le (Ideal.mem_comap.mpr hx)) ?_
    obtain ⟨y, hyQ, hyP⟩ := not_le_iff_exists_mem_notMem.mp hPQ.not_ge
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact fun hle => hyP (Ideal.mem_comap.mp (hle (Ideal.mem_comap.mpr hyQ)))
  have hQtop : Q.comap (Ideal.Quotient.mk q) = ⊤ := hmax.out.2 _ hsub
  have h1 : (1 : R) ∈ Q.comap (Ideal.Quotient.mk q) := hQtop ▸ Submodule.mem_top
  exact (Ideal.eq_top_iff_one Q).mpr ((map_one (Ideal.Quotient.mk q)) ▸ Ideal.mem_comap.mp h1)

theorem isArtinianRing_quot_of_le_radical {R : Type*} [CommRing R] [IsNoetherianRing R]
    {q₁ q₂ : Ideal R} [IsArtinianRing (R ⧸ q₁)] (hq : q₁.radical ≤ q₂.radical) :
    IsArtinianRing (R ⧸ q₂) := by
  have hle0 : Ring.KrullDimLE 0 (R ⧸ q₂) := Ring.KrullDimLE.mk₀ fun P hP => by
    let p := P.comap (Ideal.Quotient.mk q₂)
    have hp_prime : p.IsPrime := hP.comap _
    have hq₂p : q₂ ≤ p := by
      intro x hx
      change Ideal.Quotient.mk q₂ x ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact P.zero_mem
    have hq₁p : q₁ ≤ p :=
      (Ideal.le_radical.trans hq).trans ((Ideal.radical_mono hq₂p).trans_eq hp_prime.radical)
    let P₁ : Ideal (R ⧸ q₁) := p.map (Ideal.Quotient.mk q₁)
    have hP₁_prime : P₁.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by intro x hx; rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] at hx; exact hq₁p hx)
    have hP₁_max : P₁.IsMaximal :=
      (Ring.krullDimLE_zero_iff.mp (inferInstance : Ring.KrullDimLE 0 (R ⧸ q₁))) P₁ hP₁_prime
    have hp_max : p.IsMaximal := by
      have hcomap : P₁.comap (Ideal.Quotient.mk q₁) = p :=
        (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans
          (sup_eq_left.mpr fun x hx => by
            rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
            exact hq₁p hx)
      rw [← hcomap]
      exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    exact quot_isMaximal_of_comap hP hp_max
  have : IsNoetherianRing (R ⧸ q₂) := Ideal.Quotient.isNoetherianRing q₂
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

private lemma natDegree_eq_of_comp_le {P₁ P₂ : Polynomial ℚ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hnn1 : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ P₁.eval (n : ℚ))
    (hnn2 : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ P₂.eval (n : ℚ))
    (hbd1 : ∃ N : ℕ, ∀ n ≥ N, P₁.eval (n : ℚ) ≤ P₂.eval ((k₁ * n + 0 : ℕ) : ℚ))
    (hbd2 : ∃ N : ℕ, ∀ n ≥ N, P₂.eval (n : ℚ) ≤ P₁.eval ((k₂ * n + 0 : ℕ) : ℚ)) :
    P₁.natDegree = P₂.natDegree := by
  have hbd1' := hbd1
  have hbd2' := hbd2
  obtain ⟨N₁, hN₁⟩ := hnn1
  obtain ⟨N₂, hN₂⟩ := hnn2
  obtain ⟨M₁, hM₁⟩ := hbd1
  obtain ⟨M₂, hM₂⟩ := hbd2
  rcases eq_or_ne P₁ 0 with rfl | hP₁
  · have hP₂0 : P₂ = 0 := poly_eq_of_eventually_eval_eq ⟨max N₂ M₂, fun n hn => by
      have h0 := hN₂ n ((le_max_left _ _).trans hn)
      have h1 := hM₂ n ((le_max_right _ _).trans hn)
      simp only [Polynomial.eval_zero] at h1 ⊢
      linarith⟩
    rw [hP₂0]
  · rcases eq_or_ne P₂ 0 with rfl | hP₂
    · have hP₁0 : P₁ = 0 := poly_eq_of_eventually_eval_eq ⟨max N₁ M₁, fun n hn => by
        have h0 := hN₁ n ((le_max_left _ _).trans hn)
        have h1 := hM₁ n ((le_max_right _ _).trans hn)
        simp only [Polynomial.eval_zero] at h1 ⊢
        linarith⟩
      exact absurd hP₁0 hP₁
    · exact le_antisymm
        (natDegree_le_of_comp_le hk₁ hbd1' hP₁ ⟨N₁, hN₁⟩)
        (natDegree_le_of_comp_le hk₂ hbd2' hP₂ ⟨N₂, hN₂⟩)

theorem samuelDim_eq_of_pow_le {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q₁ q₂ : Ideal R}
    [IsArtinianRing (R ⧸ q₁)] [IsArtinianRing (R ⧸ q₂)]
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hq₁ : q₂ ^ k₁ ≤ q₁) (hq₂ : q₁ ^ k₂ ≤ q₂) :
    samuelDim R (q₁.stableFiltration (⊤ : Submodule R M)) =
      samuelDim R (q₂.stableFiltration (⊤ : Submodule R M)) := by
  let F₁ := q₁.stableFiltration (⊤ : Submodule R M)
  let F₂ := q₂.stableFiltration (⊤ : Submodule R M)
  have hfin1 :=
    (length_quot_filtration_ne_top_of_top F₁ (q₁.stableFiltration_stable ⊤) (by simp [F₁])).1
  have hfin2 :=
    (length_quot_filtration_ne_top_of_top F₂ (q₂.stableFiltration_stable ⊤) (by simp [F₂])).1
  obtain ⟨N₁, hN₁⟩ := hilbertSamuel_polynomial_eval_eq F₁ (q₁.stableFiltration_stable ⊤) (hfin1 0)
  obtain ⟨N₂, hN₂⟩ := hilbertSamuel_polynomial_eval_eq F₂ (q₂.stableFiltration_stable ⊤) (hfin2 0)
  have hdl1 := hilbertSamuel_polynomial_natDegree_and_leadingCoeff F₁ (q₁.stableFiltration_stable ⊤)
    (Or.inr (by simp [F₁]))
  have hdl2 := hilbertSamuel_polynomial_natDegree_and_leadingCoeff F₂ (q₂.stableFiltration_stable ⊤)
    (Or.inr (by simp [F₂]))
  have hle12 : ∀ n, F₂.N (k₁ * n) ≤ F₁.N n := fun n => by
    change q₂ ^ (k₁ * n) • ⊤ ≤ q₁ ^ n • ⊤; rw [pow_mul]
    exact Submodule.smul_mono_left (Ideal.pow_right_mono hq₁ n)
  have hle21 : ∀ n, F₁.N (k₂ * n) ≤ F₂.N n := fun n => by
    change q₁ ^ (k₂ * n) • ⊤ ≤ q₂ ^ n • ⊤; rw [pow_mul]
    exact Submodule.smul_mono_left (Ideal.pow_right_mono hq₂ n)
  have hdeg := natDegree_eq_of_comp_le hk₁ hk₂
    ⟨N₁, fun n hn => by rw [← hN₁ n hn]; exact Nat.cast_nonneg _⟩
    ⟨N₂, fun n hn => by rw [← hN₂ n hn]; exact Nat.cast_nonneg _⟩
    ⟨max N₁ N₂, fun n hn => by
      rw [add_zero, ← hN₁ n ((le_max_left _ _).trans hn),
        ← hN₂ (k₁ * n) (((le_max_right _ _).trans hn).trans (Nat.le_mul_of_pos_left _ hk₁))]
      exact Nat.cast_le.mpr (hilbertSamuelFunc_le_of_le F₂ F₁ (hle12 n) (hfin2 (k₁ * n)))⟩
    ⟨max N₁ N₂, fun n hn => by
      rw [add_zero, ← hN₂ n ((le_max_right _ _).trans hn),
        ← hN₁ (k₂ * n) (((le_max_left _ _).trans hn).trans (Nat.le_mul_of_pos_left _ hk₂))]
      exact Nat.cast_le.mpr (hilbertSamuelFunc_le_of_le F₁ F₂ (hle21 n) (hfin1 (k₂ * n)))⟩
  rw [← hdl1.1, ← hdl2.1, hdeg]

theorem samuelDim_eq_of_radical_eq {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q₁ q₂ : Ideal R}
    [IsArtinianRing (R ⧸ q₁)] [IsArtinianRing (R ⧸ q₂)] (hq : q₁.radical = q₂.radical) :
    samuelDim R (q₁.stableFiltration (⊤ : Submodule R M)) =
      samuelDim R (q₂.stableFiltration (⊤ : Submodule R M)) := by
  obtain ⟨k₁, hk₁⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (hq ▸ Ideal.le_radical : q₂ ≤ q₁.radical) (IsNoetherian.noetherian q₂)
  obtain ⟨k₂, hk₂⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (hq.symm ▸ Ideal.le_radical : q₁ ≤ q₂.radical) (IsNoetherian.noetherian q₁)
  exact samuelDim_eq_of_pow_le (le_max_right k₁ 1) (le_max_right k₂ 1)
    ((Ideal.pow_le_pow_right (le_max_left k₁ 1)).trans hk₁)
    ((Ideal.pow_le_pow_right (le_max_left k₂ 1)).trans hk₂)

end HilbertSamuel
end Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel
