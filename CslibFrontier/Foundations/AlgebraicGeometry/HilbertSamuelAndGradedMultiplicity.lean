/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Regular.RegularSequence

import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.GradedAlgebra.FiniteType
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring

/-!
# Hilbert–Serre Theorem, Hilbert–Samuel Polynomials, Graded Multiplicity, and Bézout Degree

Pure-algebraic development (`assert_not_exists Real`, `assert_not_exists Complex`) of graded
Poincaré series, the Hilbert–Serre rationality theorem, reduced pole order and multiplicity,
exact-sequence additivity, homogeneous hypersurface and complete-intersection Bézout degree
formulas, the associated graded module of an `I`-adic filtration, Hilbert–Samuel polynomials via
Artin–Rees stability, and the Krull–Chevalley–Samuel dimension theorem for Noetherian local rings.

## Main definitions

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedLength`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.poincareSeries`: degree-`n` `R`-length and
  formal Hilbert–Poincaré series `∑_{n ≥ 0} ℓ_R(ℳ n) t^n` in `ℤ⟦X⟧`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.homogSubmodulePiece`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.homogQuotPiece`: canonical `ℕ`-gradings induced
  on any homogeneous submodule and its quotient.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertPoleOrder`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertMultiplicity`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedHilbertPoly`: canonical pole order `d(M)`
  at `t = 1`, graded multiplicity `e(M)`, and the `ℚ[X]` Hilbert polynomial for standard-graded
  modules.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.AssocGraded`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.assocGradedPiece`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertSamuelFunc`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.assocGradedPoincareSeries`: associated graded
  module of a filtration `F` and Hilbert–Samuel function `χ_F(n) = ℓ_R(M / F_n M)`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.samuelDim`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.samuelMultiplicity`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertSamuelPoly`: Hilbert–Samuel dimension,
  multiplicity, and `ℚ[X]` Hilbert–Samuel polynomial `P_F`.

## Main results

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.finite_gradedPiece`: every homogeneous piece
  `ℳ n` of a finitely generated graded module over a finitely generated `ℕ`-graded `R`-algebra has
  finite `R`-length when `R` is Artinian.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbert_serre_poincareSeries`: Hilbert–Serre
  rationality theorem `(∏ i, (1 - X ^ k i)) * P(M, X) ∈ ℤ[X]`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertPoly_graded_existsUnique`: unique Hilbert
  polynomial `H_M ∈ ℚ[X]` of degree `d - 1` and leading coefficient `e(M) / (d - 1)!`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbert_hypersurface_section_bezout`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbert_complete_intersection_bezout`:
  Bézout-type multiplicity scaling `e(M / fM) = δ · e(M)` and complete-intersection degree
  `∏ δ_j`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertMultiplicity_add_of_exact`: additivity of
  graded dimension and multiplicity on homogeneous short exact sequences.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertSamuel_polynomial_existsUnique`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertSamuel_filtration_independence`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertSamuel_add_of_exact`: Hilbert–Samuel
  polynomial theorem, independence of stable `q`-filtrations, and exact-sequence additivity.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.samuelDim_quot_nonZeroDivisor_eq`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.krull_chevalley_samuel_dimension_theorem`:
  dimension drop under non-zero-divisors in `Ring.jacobson R`, and the 4-way
  Krull–Chevalley–Samuel equality `d(R) = ht(𝔪) = dim(R) = δ(R)` for Noetherian local rings.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra* [AtiyahMacdonald1969].
* H. Matsumura, *Commutative Ring Theory* [Matsumura1986].
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry* [Eisenbud1995].
* R. Hartshorne, *Algebraic Geometry* [Hartshorne1977].
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

namespace Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel

open scoped BigOperators DirectSum Pointwise

/-! ### 1. Graded pieces, lengths, Poincaré series, and homogeneous exact sequences -/

section LengthAndSeries

/-- The finite `R`-module length of the `n`-th homogeneous piece `ℳ n` (junk `0` when infinite). -/
def gradedLength (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) (n : ℕ) : ℕ :=
  (Module.length R (ℳ n)).toNat

/-- Equational lemma for `gradedLength`. -/
theorem gradedLength_eq (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) (n : ℕ) :
    gradedLength R ℳ n = (Module.length R (ℳ n)).toNat := by
  rfl

/-- The formal Hilbert–Poincaré series `∑_{n ≥ 0} ℓ_R(ℳ n) X^n` in `PowerSeries ℤ`. -/
def poincareSeries (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (gradedLength R ℳ n : ℤ)

@[simp]
theorem poincareSeries_coeff (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) (n : ℕ) :
    PowerSeries.coeff n (poincareSeries R ℳ) = (gradedLength R ℳ n : ℤ) :=
  PowerSeries.coeff_mk n _

theorem poincareSeries_coeff_nonneg (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (poincareSeries R ℳ) := by
  simp only [poincareSeries_coeff, Nat.cast_nonneg]

private lemma gradedLength_eq_zero_of_subsingleton (R : Type*) {M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (ℳ : ℕ → Submodule R M) (n : ℕ) [Subsingleton (ℳ n)] :
    gradedLength R ℳ n = 0 := by
  simp only [gradedLength, Module.length_eq_zero, ENat.toNat_zero]

private lemma poincareSeries_eq_zero_of_subsingleton (R : Type*) {M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (ℳ : ℕ → Submodule R M) [Subsingleton M] :
    poincareSeries R ℳ = 0 := by
  ext n
  have : Subsingleton (ℳ n) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  simp only [poincareSeries_coeff, gradedLength_eq_zero_of_subsingleton, Nat.cast_zero, map_zero]

private lemma gradedLength_eq_of_linearEquiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ℕ → Submodule R M} {𝒩 : ℕ → Submodule R N} {n : ℕ}
    (e : ℳ n ≃ₗ[R] 𝒩 n) :
    gradedLength R ℳ n = gradedLength R 𝒩 n := by
  simp only [gradedLength, e.length_eq]

private lemma gradedLength_eq_add_of_exact {R M' M M'' : Type*} [Ring R]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M'']
    {ℳ' : ℕ → Submodule R M'} {ℳ : ℕ → Submodule R M} {ℳ'' : ℕ → Submodule R M''} {n : ℕ}
    (f : ℳ' n →ₗ[R] ℳ n) (g : ℳ n →ₗ[R] ℳ'' n)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hfin' : Module.length R (ℳ' n) ≠ ⊤) (hfin'' : Module.length R (ℳ'' n) ≠ ⊤) :
    gradedLength R ℳ n = gradedLength R ℳ' n + gradedLength R ℳ'' n := by
  simp only [gradedLength, Module.length_eq_add_of_exact f g hf hg hfg]
  exact ENat.toNat_add hfin' hfin''

end LengthAndSeries

section FiniteLengthPieces

private lemma span_monomials_eq_top {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {s : ℕ} (x : Fin s → A) (hx : Algebra.adjoin R (Set.range x) = ⊤) :
    Submodule.span R { a : A | ∃ e : Fin s → ℕ, a = ∏ i : Fin s, x i ^ e i } = ⊤ := by
  let S : Set A := { a : A | ∃ e : Fin s → ℕ, a = ∏ i : Fin s, x i ^ e i }
  let B : Subalgebra R A :=
    { carrier := Submodule.span R S
      mul_mem' := by
        intro a b ha hb
        refine Submodule.span_induction (fun u hu => ?_)
          (by rw [zero_mul]; exact Submodule.zero_mem _)
          (fun u v _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv)
          (fun r u _ hu => by rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ r hu) ha
        refine Submodule.span_induction (fun v hv => ?_)
          (by rw [mul_zero]; exact Submodule.zero_mem _)
          (fun v w _ _ hv hw => by rw [mul_add]; exact Submodule.add_mem _ hv hw)
          (fun r v _ hv => by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r hv) hb
        obtain ⟨eu, rfl⟩ := hu
        obtain ⟨ev, rfl⟩ := hv
        refine Submodule.subset_span ⟨eu + ev, ?_⟩
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
      one_mem' := Submodule.subset_span
        ⟨0, by simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one]⟩
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span
          ⟨0, by simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one]⟩) }
  have hle : (⊤ : Subalgebra R A) ≤ B := by
    rw [← hx, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i]
    · simp only [Pi.single_eq_same, pow_one]
    · intro j _ hj
      simp only [Pi.single_eq_of_ne hj, pow_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact eq_top_iff.mpr fun a _ => hle trivial

private lemma prod_pow_mem_graded {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {s : ℕ} {x : Fin s → A} {k : Fin s → ℕ} (hx : ∀ i, x i ∈ 𝒜 (k i)) (e : Fin s → ℕ) :
    (∏ i : Fin s, x i ^ e i) ∈ 𝒜 (∑ i : Fin s, e i * k i) := by
  have hpow : ∀ i : Fin s, x i ^ e i ∈ 𝒜 (e i * k i) := fun i => by
    induction e i with
    | zero => simpa only [pow_zero, zero_mul] using SetLike.one_mem_graded 𝒜
    | succ d ih =>
      rw [pow_succ, Nat.succ_mul]
      exact SetLike.mul_mem_graded ih (hx i)
  have hprod : ∀ (t : Finset (Fin s)),
      (∏ i ∈ t, x i ^ e i) ∈ 𝒜 (∑ i ∈ t, e i * k i) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using SetLike.one_mem_graded 𝒜
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact SetLike.mul_mem_graded (hpow a) ih
  exact hprod Finset.univ

private lemma exists_homog_generators {R A M : Type*} [CommRing R] [CommRing A]
    [AddCommGroup M] [Module R M] [Module A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [Module.Finite A M] :
    ∃ T : Finset (ℕ × M), (∀ p ∈ T, p.2 ∈ ℳ p.1) ∧
      Submodule.span A (Prod.snd '' (T : Set (ℕ × M))) = ⊤ := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := M)
  let T : Finset (ℕ × M) :=
    S.biUnion fun m => (DirectSum.decompose ℳ m).support.image fun d =>
      (d, (DirectSum.decompose ℳ m d : M))
  refine ⟨T, ?_, ?_⟩
  · intro p hp
    simp only [T, Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨m, _, d, _, rfl⟩ := hp
    exact (DirectSum.decompose ℳ m d).property
  · rw [eq_top_iff, ← hS, Submodule.span_le]
    intro m hm
    rw [← DirectSum.sum_support_decompose ℳ m]
    refine Submodule.sum_mem _ fun d hd => Submodule.subset_span ?_
    exact ⟨(d, (DirectSum.decompose ℳ m d : M)),
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩), rfl⟩

private lemma span_monomial_smul_generators_eq_top {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {s : ℕ} (x : Fin s → A) (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    (T : Finset (ℕ × M)) (hT_span : Submodule.span A (Prod.snd '' (T : Set (ℕ × M))) = ⊤) :
    Submodule.span R { w : M | ∃ (e : Fin s → ℕ) (p : ℕ × M),
      p ∈ T ∧ w = (∏ i : Fin s, x i ^ e i) • p.2 } = ⊤ := by
  let W : Submodule R M := Submodule.span R { w : M | ∃ (e : Fin s → ℕ) (p : ℕ × M),
    p ∈ T ∧ w = (∏ i : Fin s, x i ^ e i) • p.2 }
  have hB := span_monomials_eq_top x hx_gen
  have hsmul : ∀ (a : A) (m : M), m ∈ W → a • m ∈ W := by
    intro a m hm
    have ha : a ∈ Submodule.span R { a : A | ∃ e : Fin s → ℕ, a = ∏ i : Fin s, x i ^ e i } := by
      rw [hB]; trivial
    refine Submodule.span_induction (fun u hu => ?_) (by simp only [zero_smul, Submodule.zero_mem])
      (fun u v _ _ hu hv => by rw [add_smul]; exact Submodule.add_mem _ hu hv)
      (fun r u _ hu => by rw [smul_assoc]; exact W.smul_mem r hu) ha
    obtain ⟨eu, rfl⟩ := hu
    refine Submodule.span_induction (fun v hv => ?_) (by simp only [smul_zero, Submodule.zero_mem])
      (fun v w _ _ hv hw => by rw [smul_add]; exact Submodule.add_mem _ hv hw)
      (fun r v _ hv => by rw [smul_comm]; exact W.smul_mem r hv) hm
    obtain ⟨ev, p, hpT, rfl⟩ := hv
    rw [smul_smul, ← Finset.prod_mul_distrib]
    refine Submodule.subset_span ⟨eu + ev, p, hpT, ?_⟩
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
  let W' : Submodule A M :=
    { carrier := W
      add_mem' := fun ha hb => W.add_mem ha hb
      zero_mem' := W.zero_mem
      smul_mem' := hsmul }
  have hW' : W' = ⊤ := by
    rw [eq_top_iff, ← hT_span, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    exact Submodule.subset_span ⟨0, p, hp, by
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_smul]⟩
  exact eq_top_iff.mpr fun m _ => show m ∈ W' from hW' ▸ trivial

private def gradedProj {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] (n : ℕ) : M →ₗ[R] ℳ n where
  toFun m := DirectSum.decompose ℳ m n
  map_add' m₁ m₂ := by simp only [DirectSum.decompose_add, DirectSum.add_apply]
  map_smul' r m := by simp only [DirectSum.decompose_smul, DirectSum.smul_apply, RingHom.id_apply]

private lemma gradedProj_apply_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] {n : ℕ} (z : ℳ n) :
    gradedProj ℳ n z.val = z :=
  Subtype.ext (DirectSum.decompose_of_mem_same ℳ z.property)

private lemma gradedProj_apply_ne {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] {d n : ℕ} (hdn : d ≠ n)
    {w : M} (hw : w ∈ ℳ d) :
    gradedProj ℳ n w = 0 :=
  Subtype.ext (DirectSum.decompose_of_mem_ne ℳ hw hdn)

/-- Every homogeneous piece `ℳ n` of a finitely generated graded module over a finitely generated
`ℕ`-graded `R`-algebra is finitely generated over `R`. -/
theorem finite_gradedPiece {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (k : Fin s → ℕ)
    (hk : ∀ i, 0 < k i) (hx_hom : ∀ i, x i ∈ 𝒜 (k i))
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) (n : ℕ) :
    Module.Finite R (ℳ n) := by
  classical
  obtain ⟨T, hT_hom, hT_span⟩ := exists_homog_generators (A := A) ℳ
  let E : Finset (Fin s → ℕ) :=
    (Finset.univ : Finset (Fin s → Fin (n + 1))).image fun f i => (f i).val
  let G : Finset (ℳ n) :=
    ((E ×ˢ T).filter fun p => ∑ i : Fin s, p.1 i * k i + p.2.1 = n).image fun p =>
      gradedProj ℳ n ((∏ i : Fin s, x i ^ p.1 i) • p.2.2)
  refine ⟨⟨G, ?_⟩⟩
  rw [eq_top_iff]
  intro z _
  have htop := span_monomial_smul_generators_eq_top x hx_gen T hT_span
  have hz_mem : z.val ∈ (⊤ : Submodule R M) := trivial
  rw [← htop] at hz_mem
  have hz_map := Submodule.mem_map_of_mem (f := gradedProj ℳ n) hz_mem
  rw [gradedProj_apply_mem, Submodule.map_span] at hz_map
  refine Submodule.span_le.mpr (fun y hy => ?_) hz_map
  obtain ⟨w, ⟨e, p, hpT, rfl⟩, rfl⟩ := hy
  by_cases hdeg : ∑ i : Fin s, e i * k i + p.1 = n
  · refine Submodule.subset_span ?_
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(e, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hpT⟩, hdeg⟩, rfl⟩
    rw [Finset.mem_image]
    refine ⟨fun i => ⟨e i, ?_⟩, Finset.mem_univ _, rfl⟩
    have hki : 1 ≤ k i := hk i
    have hle : e i * 1 ≤ e i * k i := Nat.mul_le_mul_left (e i) hki
    have hsum_le : e i * k i ≤ ∑ j : Fin s, e j * k j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (e j * k j)) (Finset.mem_univ i)
    omega
  · have hw_mem : (∏ i : Fin s, x i ^ e i) • p.2 ∈ ℳ (∑ i : Fin s, e i * k i + p.1) :=
      SetLike.GradedSMul.smul_mem (prod_pow_mem_graded 𝒜 hx_hom e) (hT_hom p hpT)
    rw [gradedProj_apply_ne ℳ hdeg hw_mem]
    exact Submodule.zero_mem _

/-- Every homogeneous piece `ℳ n` has finite `R`-module length when `R` is Artinian. -/
theorem length_gradedPiece_ne_top {R A M : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (k : Fin s → ℕ)
    (hk : ∀ i, 0 < k i) (hx_hom : ∀ i, x i ∈ 𝒜 (k i))
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) (n : ℕ) :
    Module.length R (ℳ n) ≠ ⊤ := by
  have : Module.Finite R (ℳ n) := finite_gradedPiece 𝒜 ℳ x k hk hx_hom hx_gen n
  exact Module.length_ne_top

private lemma gradedPiece_subsingleton_of_annihilated {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [Module.Finite A M]
    {s : ℕ} (x : Fin s → A) (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    (hann : ∀ i : Fin s, ∀ w : M, x i • w = 0) :
    ∃ N : ℕ, ∀ n ≥ N, Subsingleton (ℳ n) := by
  classical
  obtain ⟨T, hT_hom, hT_span⟩ := exists_homog_generators (A := A) ℳ
  refine ⟨T.sup Prod.fst + 1, fun n hn => ⟨fun z₁ z₂ => ?_⟩⟩
  have hz0 : ∀ z : ℳ n, z = 0 := fun z => by
    have htop := span_monomial_smul_generators_eq_top x hx_gen T hT_span
    have hz_mem : (z : M) ∈ (⊤ : Submodule R M) := trivial
    rw [← htop] at hz_mem
    have hz_map := Submodule.mem_map_of_mem (f := gradedProj ℳ n) hz_mem
    rw [gradedProj_apply_mem, Submodule.map_span] at hz_map
    have hbot : Submodule.span R (gradedProj ℳ n '' { w : M | ∃ (e : Fin s → ℕ) (p : ℕ × M),
        p ∈ T ∧ w = (∏ i : Fin s, x i ^ e i) • p.2 }) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨w, ⟨e, p, hpT, rfl⟩, rfl⟩
      by_cases he : e = 0
      · subst he
        have hp_lt : p.1 < n := (Finset.le_sup hpT).trans_lt (Nat.lt_of_succ_le hn)
        have h0 : (∏ i : Fin s, x i ^ (0 : Fin s → ℕ) i) • p.2 = p.2 := by
          simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_smul]
        rw [h0]
        exact gradedProj_apply_ne ℳ hp_lt.ne (hT_hom p hpT)
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
        have hpos : 0 < e i := Nat.pos_of_ne_zero hi
        have hkill : (∏ j : Fin s, x j ^ e j) • p.2 = 0 := by
          have hpow : x i ^ e i = x i ^ (e i - 1) * x i := by
            rw [← pow_succ, Nat.sub_add_cancel hpos]
          have hfac : ∏ j : Fin s, x j ^ e j =
              (∏ j ∈ Finset.univ.erase i, x j ^ e j) * (x i ^ (e i - 1) * x i) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun j => x j ^ e j) (Finset.mem_univ i),
              hpow, mul_comm (x i ^ (e i - 1) * x i)]
          rw [hfac, mul_smul, mul_smul, hann i p.2, smul_zero, smul_zero]
        rw [hkill, map_zero]
    rw [hbot] at hz_map
    exact (Submodule.mem_bot R).mp hz_map
  exact (hz0 z₁).trans (hz0 z₂).symm

end FiniteLengthPieces

section HomogSubAndQuot

/-- The `n`-th homogeneous piece `(ℳ n).comap N.subtype` of a homogeneous submodule `N ≤ M`. -/
def homogSubmodulePiece {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ) : Submodule R N :=
  (ℳ n).comap (N.restrictScalars R).subtype

/-- The `n`-th homogeneous piece `(ℳ n).map N.mkQ` of the quotient `M ⧸ N`. -/
def homogQuotPiece {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ) : Submodule R (M ⧸ N) :=
  (ℳ n).map (N.mkQ.restrictScalars R)

theorem mem_homogSubmodulePiece_iff {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ) (x : N) :
    x ∈ homogSubmodulePiece ℳ N n ↔ (x : M) ∈ ℳ n :=
  Iff.rfl

theorem mem_homogQuotPiece_iff {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ) (q : M ⧸ N) :
    q ∈ homogQuotPiece ℳ N n ↔ ∃ m ∈ ℳ n, Submodule.Quotient.mk m = q :=
  Submodule.mem_map

open Classical in
private def homogSubmoduleDecompMap {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) :
    N →ₗ[R] ⨁ n, homogSubmodulePiece ℳ N n where
  toFun x :=
    { toFun := fun n =>
        ⟨⟨(DirectSum.decompose ℳ x.val n : M), hN n x.property⟩,
          (DirectSum.decompose ℳ x.val n).property⟩
      support' := Trunc.mk ⟨(DirectSum.decompose ℳ x.val).support.val, fun n =>
        or_iff_not_imp_left.mpr fun hn => Subtype.ext (Subtype.ext (by
          change (DirectSum.decompose ℳ x.val n : M) = 0
          by_contra h0
          exact hn (Finset.mem_val.mpr
            (((DirectSum.decompose ℳ x.val).mem_support_toFun n).mpr
              (fun h' => h0 (congrArg Subtype.val h'))))))⟩ }
  map_add' x y := by
    refine DirectSum.ext fun n => Subtype.ext (Subtype.ext ?_)
    change (DirectSum.decompose ℳ (x.val + y.val) n : M) =
      (DirectSum.decompose ℳ x.val n : M) + (DirectSum.decompose ℳ y.val n : M)
    simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  map_smul' r x := by
    refine DirectSum.ext fun n => Subtype.ext (Subtype.ext ?_)
    change (DirectSum.decompose ℳ (r • x.val) n : M) = r • (DirectSum.decompose ℳ x.val n : M)
    simp only [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul]

private lemma homogSubmoduleDecompMap_left_inv {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) :
    (DirectSum.coeLinearMap (homogSubmodulePiece ℳ N)).comp
        (homogSubmoduleDecompMap ℳ N hN) = LinearMap.id := by
  classical
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (DirectSum.coeLinearMap (homogSubmodulePiece ℳ N)
    (homogSubmoduleDecompMap ℳ N hN x)).val = x.val
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum]
  conv_rhs => rw [← DirectSum.sum_support_decompose ℳ x.val]
  have hsupp : (homogSubmoduleDecompMap ℳ N hN x).support ⊆
      (DirectSum.decompose ℳ x.val).support := by
    intro n hn
    rw [DFinsupp.mem_support_iff] at hn ⊢
    intro h0
    apply hn
    refine Subtype.ext (Subtype.ext ?_)
    change (DirectSum.decompose ℳ x.val n : M) = 0
    exact congrArg Subtype.val h0
  change (↑(∑ n ∈ (homogSubmoduleDecompMap ℳ N hN x).support,
    (homogSubmoduleDecompMap ℳ N hN x n : N)) : M) = _
  rw [Submodule.coe_sum, Finset.sum_subset hsupp]
  · exact Finset.sum_congr rfl fun n _ => rfl
  · intro n _ hnot
    rw [DFinsupp.notMem_support_iff] at hnot
    simp only [hnot, ZeroMemClass.coe_zero]

private lemma homogSubmoduleDecompMap_right_inv {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) :
    (homogSubmoduleDecompMap ℳ N hN).comp
        (DirectSum.coeLinearMap (homogSubmodulePiece ℳ N)) = LinearMap.id := by
  classical
  refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun z =>
    DirectSum.ext fun k => Subtype.ext (Subtype.ext ?_)
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  change (DirectSum.decompose ℳ (z.val : M) k : M) =
    (((DirectSum.lof R ℕ (fun i => homogSubmodulePiece ℳ N i) n z k :
      homogSubmodulePiece ℳ N k) : N) : M)
  by_cases hkn : k = n
  · subst hkn
    have hmem : (z.val : M) ∈ ℳ k := z.property
    simp only [DirectSum.decompose_of_mem_same ℳ hmem, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · have hmem : (z.val : M) ∈ ℳ n := z.property
    simp only [DirectSum.decompose_of_mem_ne ℳ hmem (Ne.symm hkn), DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ hkn, ZeroMemClass.coe_zero]

open Classical in
/-- `DirectSum.Decomposition` induced on a homogeneous submodule `N ≤ M`. -/
@[instance_reducible]
def decompositionHomogSubmodule {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) :
    DirectSum.Decomposition (homogSubmodulePiece ℳ N) :=
  DirectSum.Decomposition.ofLinearMap (homogSubmodulePiece ℳ N)
    (homogSubmoduleDecompMap ℳ N hN)
    (homogSubmoduleDecompMap_left_inv ℳ N hN)
    (homogSubmoduleDecompMap_right_inv ℳ N hN)

theorem gradedSMul_homogSubmodule {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ] (N : Submodule A M) :
    SetLike.GradedSMul 𝒜 (homogSubmodulePiece ℳ N) where
  smul_mem _ _ _ _ ha hm := SetLike.GradedSMul.smul_mem (B := ℳ) ha hm

private lemma isInternal_homogQuotPiece {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) :
    DirectSum.IsInternal (homogQuotPiece ℳ N) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro d hd
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum] at hd
    choose m hm_piece hm_mk using fun n => (d n).property
    have hsum_mem : (∑ n ∈ d.support, m n) ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero N]
      change N.mkQ (∑ n ∈ d.support, m n) = 0
      rw [map_sum]
      calc ∑ n ∈ d.support, N.mkQ (m n)
          = ∑ n ∈ d.support, (d n : M ⧸ N) := Finset.sum_congr rfl fun n _ => hm_mk n
        _ = 0 := hd
    refine DirectSum.ext fun k => Subtype.ext ?_
    simp only [DirectSum.zero_apply]
    rw [ZeroMemClass.coe_zero]
    by_cases hk : k ∈ d.support
    · rw [← hm_mk k]
      change Submodule.Quotient.mk (m k) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hcomp := hN k hsum_mem
      rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum] at hcomp
      have hsingle : ∀ n ∈ d.support, (DirectSum.decompose ℳ (m n) k : M) =
          if n = k then m k else 0 := fun n _ => by
        split_ifs with hnk
        · subst hnk; exact DirectSum.decompose_of_mem_same ℳ (hm_piece n)
        · exact DirectSum.decompose_of_mem_ne ℳ (hm_piece n) hnk
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq'] at hcomp
      simp only [hk, ↓reduceIte] at hcomp
      exact hcomp
    · rw [DFinsupp.notMem_support_iff] at hk
      simp only [hk, ZeroMemClass.coe_zero]
  · refine N.mkQ_surjective.forall.mpr fun m => ?_
    refine ⟨∑ n ∈ (DirectSum.decompose ℳ m).support,
      DirectSum.of (fun i => homogQuotPiece ℳ N i) n
        ⟨N.mkQ (DirectSum.decompose ℳ m n : M),
          ⟨(DirectSum.decompose ℳ m n : M), (DirectSum.decompose ℳ m n).property, rfl⟩⟩, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← DirectSum.sum_support_decompose ℳ m]
    change (∑ n ∈ (DirectSum.decompose ℳ m).support, _) = N.mkQ _
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => DirectSum.coeAddMonoidHom_of _ _ _

open Classical in
/-- `DirectSum.Decomposition` induced on the quotient `M ⧸ N` by a homogeneous submodule `N`. -/
@[instance_reducible]
def decompositionHomogQuot {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule A M) (hN : N.IsHomogeneous ℳ) :
    DirectSum.Decomposition (homogQuotPiece ℳ N) :=
  (isInternal_homogQuotPiece ℳ N hN).chooseDecomposition

theorem gradedSMul_homogQuot {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ] (N : Submodule A M) :
    SetLike.GradedSMul 𝒜 (homogQuotPiece ℳ N) where
  smul_mem := by
    rintro _ _ a _ ha ⟨m, hm, rfl⟩
    exact ⟨a • m, SetLike.GradedSMul.smul_mem (B := ℳ) ha hm, N.mkQ.map_smul a m⟩

private lemma gradedLength_eq_add_homogSubmodule_homogQuot {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M) (n : ℕ)
    (hfin : Module.length R (ℳ n) ≠ ⊤) :
    gradedLength R ℳ n =
      gradedLength R (homogSubmodulePiece ℳ N) n + gradedLength R (homogQuotPiece ℳ N) n := by
  let incl : homogSubmodulePiece ℳ N n →ₗ[R] ℳ n :=
    ((N.restrictScalars R).subtype.comp (homogSubmodulePiece ℳ N n).subtype).codRestrict
      (ℳ n) fun x => x.property
  let proj : ℳ n →ₗ[R] homogQuotPiece ℳ N n :=
    ((N.mkQ.restrictScalars R).comp (ℳ n).subtype).codRestrict
      (homogQuotPiece ℳ N n) fun x => ⟨x.val, x.property, rfl⟩
  have hinj : Function.Injective incl := fun a b h => by
    have h' : (a.val : M) = (b.val : M) := congrArg (fun x : ℳ n => (x : M)) h
    exact Subtype.ext (Subtype.ext h')
  have hsurj : Function.Surjective proj := by
    rintro ⟨q, m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, Subtype.ext rfl⟩
  have hex : Function.Exact incl proj := by
    rw [LinearMap.exact_iff]
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change (Submodule.Quotient.mk x : M ⧸ N) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hxN => ⟨⟨⟨x, hxN⟩, hx⟩, rfl⟩, ?_⟩
    rintro ⟨⟨⟨y, hyN⟩, _⟩, hyx⟩
    exact hyx ▸ hyN
  have hfin_sub : Module.length R (homogSubmodulePiece ℳ N n) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (Module.length_le_of_injective incl hinj)
  have hfin_quot : Module.length R (homogQuotPiece ℳ N n) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (Module.length_le_of_surjective proj hsurj)
  exact gradedLength_eq_add_of_exact incl proj hinj hsurj hex hfin_sub hfin_quot

/-- Poincaré series additivity for a homogeneous submodule `N ≤ M` and its quotient `M ⧸ N`. -/
theorem poincareSeries_eq_add_of_homogSubmodule {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (N : Submodule A M)
    (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤) :
    poincareSeries R ℳ =
      poincareSeries R (homogSubmodulePiece ℳ N) + poincareSeries R (homogQuotPiece ℳ N) := by
  ext n
  simp only [poincareSeries_coeff, map_add, gradedLength_eq_add_homogSubmodule_homogQuot ℳ N n
    (hfin n), Nat.cast_add]

private lemma isHomogeneous_ker_lsmul {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [AddCommGroup M] [Module R M] [Module A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) :
    (LinearMap.ker (LinearMap.lsmul A M y)).IsHomogeneous ℳ := by
  classical
  intro k m hm
  rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hm ⊢
  have hdec := DirectSum.sum_support_decompose ℳ m
  have hsum : ∑ i ∈ (DirectSum.decompose ℳ m).support,
      y • (DirectSum.decompose ℳ m i : M) = 0 := by
    rw [← Finset.smul_sum, hdec, hm]
  have hproj := congrArg (fun w => (DirectSum.decompose ℳ w (d + k) : M)) hsum
  rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum,
    DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at hproj
  have hsingle : ∀ i ∈ (DirectSum.decompose ℳ m).support,
      (DirectSum.decompose ℳ (y • (DirectSum.decompose ℳ m i : M)) (d + k) : M) =
        if i = k then y • (DirectSum.decompose ℳ m k : M) else 0 := by
    intro i _
    have hmem : y • (DirectSum.decompose ℳ m i : M) ∈ ℳ (d + i) :=
      SetLike.GradedSMul.smul_mem hy (DirectSum.decompose ℳ m i).property
    split_ifs with hik
    · subst hik; exact DirectSum.decompose_of_mem_same ℳ hmem
    · exact DirectSum.decompose_of_mem_ne ℳ hmem (fun heq => hik (Nat.add_left_cancel heq))
  rw [Finset.sum_congr rfl hsingle] at hproj
  by_cases hk : k ∈ (DirectSum.decompose ℳ m).support
  · simp only [Finset.sum_ite_eq', hk, ↓reduceIte] at hproj
    exact hproj
  · rw [DFinsupp.notMem_support_iff] at hk
    simp only [hk, ZeroMemClass.coe_zero, smul_zero]

private lemma isHomogeneous_range_lsmul {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [AddCommGroup M] [Module R M] [Module A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) :
    (LinearMap.range (LinearMap.lsmul A M y)).IsHomogeneous ℳ := by
  classical
  rintro n _ ⟨m, rfl⟩
  have hdec := DirectSum.sum_support_decompose ℳ m
  have heq : LinearMap.lsmul A M y m =
      ∑ i ∈ (DirectSum.decompose ℳ m).support, y • (DirectSum.decompose ℳ m i : M) := by
    rw [← Finset.smul_sum, hdec, LinearMap.lsmul_apply]
  rw [heq, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : y • (DirectSum.decompose ℳ m i : M) ∈ ℳ (d + i) :=
    SetLike.GradedSMul.smul_mem hy (DirectSum.decompose ℳ m i).property
  by_cases hdn : d + i = n
  · rw [← hdn, DirectSum.decompose_of_mem_same ℳ hmem]
    exact ⟨(DirectSum.decompose ℳ m i : M), rfl⟩
  · rw [DirectSum.decompose_of_mem_ne ℳ hmem hdn]
    exact Submodule.zero_mem _

private lemma homogSubmodulePiece_range_lsmul_lt {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d m : ℕ} (hmd : m < d) {y : A} (hy : y ∈ 𝒜 d) :
    Subsingleton (homogSubmodulePiece ℳ (LinearMap.range (LinearMap.lsmul A M y)) m) := by
  classical
  have hz0 : ∀ z : homogSubmodulePiece ℳ (LinearMap.range (LinearMap.lsmul A M y)) m, z = 0 := by
    rintro ⟨⟨w, x, hxw⟩, hwm⟩
    refine Subtype.ext (Subtype.ext ?_)
    change w = 0
    have hdec := DirectSum.sum_support_decompose ℳ x
    have heq : w = ∑ i ∈ (DirectSum.decompose ℳ x).support,
        y • (DirectSum.decompose ℳ x i : M) := by
      rw [← hxw, ← Finset.smul_sum, hdec, LinearMap.lsmul_apply]
    have hproj := congrArg (fun u => (DirectSum.decompose ℳ u m : M)) heq
    have hwm' : w ∈ ℳ m := hwm
    rw [DirectSum.decompose_of_mem_same ℳ hwm', DirectSum.decompose_sum, DirectSum.sum_apply,
      Submodule.coe_sum] at hproj
    rw [hproj]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmem : y • (DirectSum.decompose ℳ x i : M) ∈ ℳ (d + i) :=
      SetLike.GradedSMul.smul_mem hy (DirectSum.decompose ℳ x i).property
    exact DirectSum.decompose_of_mem_ne ℳ hmem (by omega)
  exact ⟨fun a b => (hz0 a).trans (hz0 b).symm⟩

private lemma lsmul_graded_surj {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) (n : ℕ) :
    Function.Surjective
      (({ toFun := fun z : ℳ n => ⟨y • z.val, z.val, rfl⟩
          map_add' := fun a b => Subtype.ext (smul_add y a.val b.val)
          map_smul' := fun r a => Subtype.ext (smul_comm y r a.val) } :
          ℳ n →ₗ[R] LinearMap.range (LinearMap.lsmul A M y)).codRestrict
        (homogSubmodulePiece ℳ (LinearMap.range (LinearMap.lsmul A M y)) (d + n))
        fun z => SetLike.GradedSMul.smul_mem hy z.property) := by
  classical
  rintro ⟨⟨w, x, hxw⟩, hwm⟩
  have hwm' : w ∈ ℳ (d + n) := hwm
  have hproj := congrArg (fun u => (DirectSum.decompose ℳ u (d + n) : M)) hxw.symm
  have hxdec := DirectSum.sum_support_decompose ℳ x
  have hsum : y • x = ∑ i ∈ (DirectSum.decompose ℳ x).support,
      y • (DirectSum.decompose ℳ x i : M) := by
    rw [← Finset.smul_sum, hxdec]
  rw [LinearMap.lsmul_apply, hsum, DirectSum.decompose_sum, DirectSum.sum_apply,
    Submodule.coe_sum, DirectSum.decompose_of_mem_same ℳ hwm'] at hproj
  have hsingle : ∀ i ∈ (DirectSum.decompose ℳ x).support,
      (DirectSum.decompose ℳ (y • (DirectSum.decompose ℳ x i : M)) (d + n) : M) =
        if i = n then y • (DirectSum.decompose ℳ x n : M) else 0 := fun i _ => by
    have hmem := SetLike.GradedSMul.smul_mem hy (DirectSum.decompose ℳ x i).property
    split_ifs with hin
    · subst hin; exact DirectSum.decompose_of_mem_same ℳ hmem
    · exact DirectSum.decompose_of_mem_ne ℳ hmem (fun heq => hin (Nat.add_left_cancel heq))
  rw [Finset.sum_congr rfl hsingle] at hproj
  refine ⟨DirectSum.decompose ℳ x n, Subtype.ext (Subtype.ext ?_)⟩
  by_cases hn : n ∈ (DirectSum.decompose ℳ x).support
  · simp only [Finset.sum_ite_eq', hn, ↓reduceIte] at hproj
    exact hproj.symm
  · have hn0 : DirectSum.decompose ℳ x n = 0 := DFinsupp.notMem_support_iff.mp hn
    simp only [Finset.sum_ite_eq', hn, ↓reduceIte] at hproj
    rw [hn0, map_zero]
    simp only [ZeroMemClass.coe_zero, hproj]

private lemma gradedLength_smul_add_eq {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) (n : ℕ)
    (hfin_n : Module.length R (ℳ n) ≠ ⊤)
    (hfin_dn : Module.length R (ℳ (d + n)) ≠ ⊤) :
    (gradedLength R ℳ (d + n) : ℤ) - gradedLength R ℳ n =
      (gradedLength R (homogQuotPiece ℳ (LinearMap.range (LinearMap.lsmul A M y))) (d + n) : ℤ) -
        gradedLength R (homogSubmodulePiece ℳ (LinearMap.ker (LinearMap.lsmul A M y))) n := by
  let K := LinearMap.ker (LinearMap.lsmul A M y)
  let Ry := LinearMap.range (LinearMap.lsmul A M y)
  let f : ℳ n →ₗ[R] Ry :=
    { toFun := fun z => ⟨y • z.val, z.val, rfl⟩
      map_add' := fun a b => Subtype.ext (smul_add y a.val b.val)
      map_smul' := fun r a => Subtype.ext (smul_comm y r a.val) }
  let g : ℳ n →ₗ[R] homogSubmodulePiece ℳ Ry (d + n) :=
    f.codRestrict (homogSubmodulePiece ℳ Ry (d + n)) fun z =>
      SetLike.GradedSMul.smul_mem hy z.property
  let inclK : homogSubmodulePiece ℳ K n →ₗ[R] ℳ n :=
    ((K.restrictScalars R).subtype.comp (homogSubmodulePiece ℳ K n).subtype).codRestrict
      (ℳ n) fun x => x.property
  have hinjK : Function.Injective inclK := fun a b h => by
    have h' : (a.val : M) = (b.val : M) := congrArg (fun x : ℳ n => (x : M)) h
    exact Subtype.ext (Subtype.ext h')
  have hsurj_g : Function.Surjective g := lsmul_graded_surj 𝒜 ℳ hy n
  have hex : Function.Exact inclK g := by
    rw [LinearMap.exact_iff]
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change y • x = 0 ↔ ∃ z : homogSubmodulePiece ℳ K n, (z.val : M) = x
    refine ⟨fun hxK => ⟨⟨⟨x, hxK⟩, hx⟩, rfl⟩, ?_⟩
    rintro ⟨⟨⟨w, hwK⟩, _⟩, rfl⟩
    exact hwK
  have hfinK : Module.length R (homogSubmodulePiece ℳ K n) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_n (Module.length_le_of_injective inclK hinjK)
  have hfinR : Module.length R (homogSubmodulePiece ℳ Ry (d + n)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_n (Module.length_le_of_surjective g hsurj_g)
  have hlen : gradedLength R ℳ n =
      gradedLength R (homogSubmodulePiece ℳ K) n +
        gradedLength R (homogSubmodulePiece ℳ Ry) (d + n) := by
    simp only [gradedLength, Module.length_eq_add_of_exact inclK g hinjK hsurj_g hex]
    exact ENat.toNat_add hfinK hfinR
  have h2 := gradedLength_eq_add_homogSubmodule_homogQuot ℳ Ry (d + n) hfin_dn
  dsimp only [K, Ry] at hlen h2
  omega

/-- Exact Hilbert–Serre step identity for homogeneous multiplication by `y ∈ 𝒜 d` (`0 < d`):
`(1 - X^d) * P(M, X) = P(M / yM, X) - X^d * P(ker(y • ·), X)`. -/
private lemma poincareSeries_smul_exact_eq {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {d : ℕ} {y : A} (hy : y ∈ 𝒜 d) (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) * poincareSeries R ℳ =
      poincareSeries R (homogQuotPiece ℳ (LinearMap.range (LinearMap.lsmul A M y))) -
        (PowerSeries.X : PowerSeries ℤ) ^ d *
          poincareSeries R (homogSubmodulePiece ℳ (LinearMap.ker (LinearMap.lsmul A M y))) := by
  ext m
  rw [sub_mul, one_mul, map_sub, map_sub,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  by_cases hm : d ≤ m
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, poincareSeries_coeff]
    exact gradedLength_smul_add_eq 𝒜 ℳ hy n (hfin n) (hfin (d + n))
  · have hlt : m < d := Nat.lt_of_not_le hm
    simp only [hm, ↓reduceIte, sub_zero, poincareSeries_coeff]
    have := homogSubmodulePiece_range_lsmul_lt 𝒜 ℳ hlt hy
    have hadd := gradedLength_eq_add_homogSubmodule_homogQuot ℳ
      (LinearMap.range (LinearMap.lsmul A M y)) m (hfin m)
    rw [gradedLength_eq_zero_of_subsingleton R
      (homogSubmodulePiece ℳ (LinearMap.range (LinearMap.lsmul A M y))) m, zero_add] at hadd
    exact congrArg Nat.cast hadd

end HomogSubAndQuot

/-! ### 2. Hilbert–Serre theorem, canonical multiplicity, Hilbert polynomial, and Bézout degree -/

section HilbertSerre

private lemma hilbert_serre_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {s : ℕ} (x : Fin s → A) (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    [Module.Finite A M] (hann : ∀ i : Fin s, 0 ≤ i.val → ∀ w : M, x i • w = 0) :
    ∃ f : Polynomial ℤ, (f : PowerSeries ℤ) =
      (∏ _i : Fin 0, (1 - (PowerSeries.X : PowerSeries ℤ) ^ 0)) * poincareSeries R ℳ := by
  obtain ⟨N, hN⟩ := gradedPiece_subsingleton_of_annihilated ℳ x hx_gen
    (fun i w => hann i (Nat.zero_le _) w)
  refine ⟨∑ n ∈ Finset.range N, Polynomial.monomial n (gradedLength R ℳ n : ℤ), ?_⟩
  rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  ext n
  simp only [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, poincareSeries_coeff]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n (fun b _ hbn => by split_ifs <;> first | rfl | omega)
      (fun h => absurd (Finset.mem_range.mpr hn) h)]
    split_ifs <;> first | rfl | omega
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    have := hN n hge
    rw [gradedLength_eq_zero_of_subsingleton, Nat.cast_zero]
    exact Finset.sum_eq_zero fun b hb => by
      have hbn : b ≠ n := by have := Finset.mem_range.mp hb; omega
      split_ifs <;> first | rfl | omega

private lemma hilbert_serre_ann_ker_quot {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {s m : ℕ} (x : Fin s → A) (idx : Fin s)
    (hidx_eq : idx.val = m) (hann : ∀ i : Fin s, m + 1 ≤ i.val → ∀ w : M, x i • w = 0) :
    (∀ i : Fin s, m ≤ i.val → ∀ w : LinearMap.ker (LinearMap.lsmul A M (x idx)), x i • w = 0) ∧
      (∀ i : Fin s, m ≤ i.val →
        ∀ w : M ⧸ LinearMap.range (LinearMap.lsmul A M (x idx)), x i • w = 0) := by
  refine ⟨fun i hi w => Subtype.ext ?_, fun i hi w => ?_⟩
  · rcases Nat.eq_or_lt_of_le hi with him | him
    · have hidx : i = idx := Fin.ext (him.symm.trans hidx_eq.symm)
      subst hidx
      exact (LinearMap.mem_ker.mp w.property : x i • w.val = 0)
    · exact hann i him w.val
  · obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    rcases Nat.eq_or_lt_of_le hi with him | him
    · have hidx : i = idx := Fin.ext (him.symm.trans hidx_eq.symm)
      subst hidx
      exact ⟨w₀, rfl⟩
    · rw [hann i him w₀]
      exact Submodule.zero_mem _

private lemma hilbert_serre_aux {R A : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {s : ℕ} (x : Fin s → A) (k : Fin s → ℕ) (hk : ∀ i, 0 < k i)
    (hx_hom : ∀ i, x i ∈ 𝒜 (k i)) (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) :
    ∀ (m : ℕ) (hm : m ≤ s) {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
      [IsScalarTower R A M] (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
      [SetLike.GradedSMul 𝒜 ℳ] [Module.Finite A M],
      (∀ i : Fin s, m ≤ i.val → ∀ w : M, x i • w = 0) →
      ∃ f : Polynomial ℤ, (f : PowerSeries ℤ) =
        (∏ i : Fin m,
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ k ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)) *
            poincareSeries R ℳ := by
  intro m
  induction m with
  | zero =>
    intro hm M _ _ _ _ ℳ _ _ _ hann
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] using
      hilbert_serre_zero x hx_gen ℳ hann
  | succ m ih =>
    classical
    intro hm M _ _ _ _ ℳ _ _ _ hann
    have hm_le : m ≤ s := Nat.le_of_succ_le hm
    let idx : Fin s := ⟨m, hm⟩
    let y : A := x idx
    let d : ℕ := k idx
    have hy : y ∈ 𝒜 d := hx_hom idx
    have hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤ :=
      length_gradedPiece_ne_top 𝒜 ℳ x k hk hx_hom hx_gen
    let K := LinearMap.ker (LinearMap.lsmul A M y)
    let Ry := LinearMap.range (LinearMap.lsmul A M y)
    have hK_hom := isHomogeneous_ker_lsmul 𝒜 ℳ hy
    have hRy_hom := isHomogeneous_range_lsmul 𝒜 ℳ hy
    let : DirectSum.Decomposition (homogSubmodulePiece ℳ K) :=
      decompositionHomogSubmodule ℳ K hK_hom
    have : SetLike.GradedSMul 𝒜 (homogSubmodulePiece ℳ K) := gradedSMul_homogSubmodule 𝒜 ℳ K
    let : DirectSum.Decomposition (homogQuotPiece ℳ Ry) :=
      decompositionHomogQuot ℳ Ry hRy_hom
    have : SetLike.GradedSMul 𝒜 (homogQuotPiece ℳ Ry) := gradedSMul_homogQuot 𝒜 ℳ Ry
    have : Algebra.FiniteType R A := ⟨⟨Finset.univ.image x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hx_gen⟩⟩
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
    have : IsNoetherian A M := inferInstance
    have : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have : Module.Finite A (M ⧸ Ry) := Module.Finite.quotient A Ry
    obtain ⟨hannK, hannQ⟩ := hilbert_serre_ann_ker_quot x idx rfl hann
    obtain ⟨fK, hfK⟩ := ih hm_le (homogSubmodulePiece ℳ K) hannK
    obtain ⟨fQ, hfQ⟩ := ih hm_le (homogQuotPiece ℳ Ry) hannQ
    refine ⟨fQ - Polynomial.X ^ d * fK, ?_⟩
    have hstep := poincareSeries_smul_exact_eq 𝒜 ℳ hy hfin
    let P_m : PowerSeries ℤ := ∏ i : Fin m,
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ k ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm_le⟩)
    have hprod_split :
        (∏ i : Fin (m + 1),
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ k ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)) =
            P_m * (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) := by
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hprod_split, mul_assoc, hstep, mul_sub,
      mul_left_comm P_m ((PowerSeries.X : PowerSeries ℤ) ^ d), ← hfQ, ← hfK]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]

/-- **Hilbert–Serre theorem** (Atiyah–Macdonald 1969; Matsumura 1986):
for any finitely generated `ℕ`-graded module `M` over a graded `R`-algebra generated by homogeneous
elements `x_0, ..., x_{s-1}` of positive degrees `k_0, ..., k_{s-1}` over an Artinian ring `R`,
`(∏ i, (1 - X ^ k i)) * poincareSeries R ℳ` is a polynomial in `ℤ[X]`. -/
theorem hilbert_serre_poincareSeries {R A M : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (k : Fin s → ℕ)
    (hk : ∀ i, 0 < k i) (hx_hom : ∀ i, x i ∈ 𝒜 (k i))
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) :
    ∃ f : Polynomial ℤ, (f : PowerSeries ℤ) =
      (∏ i : Fin s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k i)) * poincareSeries R ℳ :=
  hilbert_serre_aux 𝒜 x k hk hx_hom hx_gen s le_rfl ℳ (fun i hi => absurd hi (not_le_of_gt i.isLt))

/-- `Algebra.FiniteType` form of the Hilbert–Serre theorem: any finitely generated graded module
over a finitely generated `ℕ`-graded `R`-algebra with `R ≃+* 𝒜 0` (via `Algebra.FiniteType`)
has a rational Poincaré series. -/
theorem hilbert_serre_of_finiteType {A M : Type*} [CommRing A]
    (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜] [IsArtinianRing (𝒜 0)]
    [Algebra.FiniteType (𝒜 0) A]
    [AddCommGroup M] [Module (𝒜 0) M] [Module A M]
    [IsScalarTower (𝒜 0) A M]
    (ℳ : ℕ → Submodule (𝒜 0) M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] [Module.Finite A M] :
    ∃ (s : ℕ) (k : Fin s → ℕ) (f : Polynomial ℤ),
      (∀ i, 0 < k i) ∧
      (f : PowerSeries ℤ) =
        (∏ i : Fin s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k i)) * poincareSeries (𝒜 0) ℳ := by
  classical
  obtain ⟨S, hS_gen, hS_hom⟩ := GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero 𝒜
  let 𝒜₀ : ℕ → Submodule (𝒜 0) A := fun n =>
    { carrier := 𝒜 n
      add_mem' := fun ha hb => (𝒜 n).add_mem ha hb
      zero_mem' := (𝒜 n).zero_mem
      smul_mem' := fun r a ha => by
        rw [Algebra.smul_def, ← zero_add n]
        exact SetLike.mul_mem_graded (A := 𝒜) r.property ha }
  have : GradedRing 𝒜₀ :=
    { toGradedMonoid :=
        { one_mem := SetLike.one_mem_graded 𝒜
          mul_mem := fun _ _ _ _ ha hb => SetLike.mul_mem_graded (A := 𝒜) ha hb }
      toDecomposition :=
        { decompose' := DirectSum.decompose 𝒜
          left_inv := (DirectSum.decompose 𝒜).left_inv
          right_inv := (DirectSum.decompose 𝒜).right_inv } }
  have : SetLike.GradedSMul 𝒜₀ ℳ :=
    { smul_mem := fun _ _ _ _ ha hm => SetLike.GradedSMul.smul_mem (A := 𝒜) ha hm }
  let e : Fin S.card ≃ S := S.equivFin.symm
  let x : Fin S.card → A := fun i => (e i).val
  have hk_ex : ∀ i : Fin S.card, ∃ n, n ≠ 0 ∧ x i ∈ 𝒜₀ n := fun i => hS_hom (e i).val (e i).property
  choose k hk_ne hx_hom using hk_ex
  have hx_gen : Algebra.adjoin (𝒜 0) (Set.range x) = ⊤ := by
    have hr : Set.range x = (S : Set A) := by
      ext a
      simp only [Set.mem_range, Finset.mem_coe, x]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property,
        fun ha => ⟨e.symm ⟨a, ha⟩, by simp only [Equiv.apply_symm_apply]⟩⟩
    rw [hr, hS_gen]
  obtain ⟨f, hf⟩ := hilbert_serre_poincareSeries 𝒜₀ ℳ x k (fun i => Nat.pos_of_ne_zero (hk_ne i))
    hx_hom hx_gen
  exact ⟨S.card, k, f, fun i => Nat.pos_of_ne_zero (hk_ne i), hf⟩

end HilbertSerre

section ReducedPoleOrderAndHilbertPoly

private lemma one_sub_X_dvd_of_eval_one_eq_zero {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.eval 1 = 0) : (1 - Polynomial.X : Polynomial R) ∣ f := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hf
  refine ⟨-q, ?_⟩
  rw [hq]
  simp only [map_one]
  ring

private lemma isUnit_one_sub_X_powerSeries (R : Type*) [CommRing R] :
    IsUnit (1 - PowerSeries.X : PowerSeries R) :=
  ⟨⟨1 - PowerSeries.X, PowerSeries.mk 1,
    by rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one R,
    PowerSeries.mk_one_mul_one_sub_eq_one R⟩, rfl⟩

private lemma exists_reduced_oneSub_aux {P : PowerSeries ℤ} :
    ∀ (s : ℕ) (f : Polynomial ℤ),
      (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) →
      ∃ d : ℕ, ∃ g : Polynomial ℤ,
        d ≤ s ∧ (1 - PowerSeries.X) ^ d * P = (g : PowerSeries ℤ) ∧ (d = 0 ∨ g.eval 1 ≠ 0) := by
  intro s
  induction s with
  | zero =>
    intro f hf
    exact ⟨0, f, le_rfl, hf, Or.inl rfl⟩
  | succ s ih =>
    intro f hf
    by_cases h1 : f.eval 1 = 0
    · obtain ⟨f', hf'⟩ := one_sub_X_dvd_of_eval_one_eq_zero h1
      have hcast : (1 - PowerSeries.X) * ((1 - PowerSeries.X) ^ s * P) =
          (1 - PowerSeries.X) * (f' : PowerSeries ℤ) := by
        rw [← mul_assoc, ← pow_succ', hf, hf']
        simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
      have hred : (1 - PowerSeries.X) ^ s * P = (f' : PowerSeries ℤ) :=
        (isUnit_one_sub_X_powerSeries ℤ).mul_left_cancel hcast
      obtain ⟨d, g, hds, hdg, hcond⟩ := ih f' hred
      exact ⟨d, g, Nat.le_succ_of_le hds, hdg, hcond⟩
    · exact ⟨s + 1, f, le_rfl, hf, Or.inr h1⟩

/-- Existence and uniqueness of the reduced denominator order `d` and numerator `g ∈ ℤ[X]`
satisfying `(1 - X)^d * P = g` with `d = 0 ∨ g(1) ≠ 0`. -/
theorem existsUnique_reduced_oneSub_factor {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ)) :
    ∃! dg : ℕ × Polynomial ℤ,
      (1 - PowerSeries.X) ^ dg.1 * P = (dg.2 : PowerSeries ℤ) ∧ (dg.1 = 0 ∨ dg.2.eval 1 ≠ 0) := by
  obtain ⟨s, f, hf⟩ := hrat
  obtain ⟨d, g, _, hdg, hcond⟩ := exists_reduced_oneSub_aux s f hf
  refine ⟨(d, g), ⟨hdg, hcond⟩, ?_⟩
  rintro ⟨d', g'⟩ ⟨hdg', hcond'⟩
  have hlt_absurd : ∀ {a b : ℕ} {pa pb : Polynomial ℤ},
      a < b → (1 - PowerSeries.X) ^ a * P = (pa : PowerSeries ℤ) →
      (1 - PowerSeries.X) ^ b * P = (pb : PowerSeries ℤ) → (b = 0 ∨ pb.eval 1 ≠ 0) → False := by
    intro a b pa pb hab ha hb hcb
    have hpos : b ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a) hab)
    have hne1 : pb.eval 1 ≠ 0 := hcb.resolve_left hpos
    have hpow : pb = (1 - Polynomial.X) ^ (b - a) * pa := by
      apply Polynomial.coe_injective
      rw [← hb, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_X, ← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hab.le]
    have hsub : 0 < b - a := Nat.sub_pos_of_lt hab
    rw [hpow, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, sub_self, zero_pow hsub.ne', zero_mul] at hne1
    exact hne1 rfl
  rcases lt_trichotomy d' d with hlt | rfl | hgt
  · exact absurd hlt (fun h => hlt_absurd h hdg' hdg hcond)
  · have hcast : (g' : PowerSeries ℤ) = (g : PowerSeries ℤ) := hdg'.symm.trans hdg
    exact Prod.ext rfl (Polynomial.coe_injective ℤ hcast)
  · exact absurd hgt (fun h => hlt_absurd h hdg hdg' hcond')

open Classical in
/-- Canonical pole order `d` at `t = 1` of a Poincaré series (returns `0` if non-rational). -/
def hilbertPoleOrder (P : PowerSeries ℤ) : ℕ :=
  if h : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) then
    (existsUnique_reduced_oneSub_factor h).choose.1
  else 0

open Classical in
/-- Canonical reduced numerator `g ∈ ℤ[X]` with `(1 - X) ^ hilbertPoleOrder P * P = g`. -/
def hilbertNumerator (P : PowerSeries ℤ) : Polynomial ℤ :=
  if h : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) then
    (existsUnique_reduced_oneSub_factor h).choose.2
  else 0

/-- Graded multiplicity `e(M) = g(1)` (equals total `R`-length when `d = 0` and `(d - 1)! * lc(H)`
when `d ≥ 1`). -/
def hilbertMultiplicity (P : PowerSeries ℤ) : ℕ :=
  (hilbertNumerator P).eval 1 |>.natAbs

/-- The rational Hilbert polynomial `H_M ∈ ℚ[X]` of a standard-graded series `P`. -/
def gradedHilbertPoly (P : PowerSeries ℤ) : Polynomial ℚ :=
  Polynomial.hilbertPoly ((hilbertNumerator P).map (Int.castRingHom ℚ)) (hilbertPoleOrder P)

/-- When `hilbertPoleOrder P = 0`, `gradedHilbertPoly P = 0`. -/
theorem gradedHilbertPoly_eq_zero_of_poleOrder_zero {P : PowerSeries ℤ}
    (h : hilbertPoleOrder P = 0) : gradedHilbertPoly P = 0 := by
  rw [gradedHilbertPoly, h, Polynomial.hilbertPoly_zero_right]

theorem hilbertPoleOrder_spec {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ)) :
    (1 - PowerSeries.X) ^ hilbertPoleOrder P * P = (hilbertNumerator P : PowerSeries ℤ) ∧
      (hilbertPoleOrder P = 0 ∨ (hilbertNumerator P).eval 1 ≠ 0) := by
  dsimp only [hilbertPoleOrder, hilbertNumerator]
  split_ifs
  exact (existsUnique_reduced_oneSub_factor hrat).choose_spec.1

theorem eq_hilbertPoleOrder_and_numerator {P : PowerSeries ℤ} {d : ℕ} {g : Polynomial ℤ}
    (hdg : (1 - PowerSeries.X) ^ d * P = (g : PowerSeries ℤ)) (hcond : d = 0 ∨ g.eval 1 ≠ 0) :
    hilbertPoleOrder P = d ∧ hilbertNumerator P = g := by
  have hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) :=
    ⟨d, g, hdg⟩
  have huniq := (existsUnique_reduced_oneSub_factor hrat).choose_spec.2 (d, g) ⟨hdg, hcond⟩
  dsimp only [hilbertPoleOrder, hilbertNumerator]
  split_ifs
  exact ⟨congrArg Prod.fst huniq.symm, congrArg Prod.snd huniq.symm⟩

private lemma poly_eval_nonneg_leadingCoeff_pos {H : Polynomial ℚ} (hH : H ≠ 0)
    (hnonneg : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ H.eval (n : ℚ)) :
    0 < H.leadingCoeff := by
  by_contra hle
  obtain ⟨N, hN⟩ := hnonneg
  set P : Polynomial ℚ := -H
  have hP_lc : 0 < P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_neg]
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hle) (Polynomial.leadingCoeff_ne_zero.mpr hH))
  set d : ℕ := P.natDegree
  set S : ℚ := ∑ i ∈ Finset.range d, |P.coeff i|
  obtain ⟨M, hM⟩ := exists_nat_gt (S / P.leadingCoeff)
  set n : ℕ := max N (max 1 M)
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (le_max_left 1 M).trans (le_max_right N _)
  have hnM : S / P.leadingCoeff < (n : ℚ) :=
    hM.trans_le (by exact_mod_cast (le_max_right 1 M).trans (le_max_right N _))
  have hx0 : 0 < (n : ℚ) := lt_of_lt_of_le zero_lt_one hn1
  have htail : -(S * (n : ℚ) ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, P.coeff i * (n : ℚ) ^ i := by
    calc -(S * (n : ℚ) ^ (d - 1))
        = ∑ i ∈ Finset.range d, -(|P.coeff i| * (n : ℚ) ^ (d - 1)) := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      _ ≤ ∑ i ∈ Finset.range d, P.coeff i * (n : ℚ) ^ i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
          have hpow : (n : ℚ) ^ i ≤ (n : ℚ) ^ (d - 1) := pow_le_pow_right₀ hn1 hid
          have habs : |P.coeff i| * (n : ℚ) ^ i ≤ |P.coeff i| * (n : ℚ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
          have hneg : -(|P.coeff i| * (n : ℚ) ^ i) ≤ P.coeff i * (n : ℚ) ^ i := by
            rw [← neg_mul]
            exact mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hx0.le _)
          exact (neg_le_neg habs).trans hneg
  have hlead : S * (n : ℚ) ^ (d - 1) < P.leadingCoeff * (n : ℚ) ^ d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hS0 : S = 0 := by simp [S, hd0]
      simp [hd0, hS0, hP_lc]
    · have hS_lt : S < P.leadingCoeff * (n : ℚ) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hP_lc).mp hnM
      have hmul : S * (n : ℚ) ^ (d - 1) < (P.leadingCoeff * (n : ℚ)) * (n : ℚ) ^ (d - 1) :=
        mul_lt_mul_of_pos_right hS_lt (pow_pos hx0 _)
      rwa [mul_assoc, ← pow_succ', Nat.sub_add_cancel hdpos] at hmul
  have heval_pos : 0 < P.eval (n : ℚ) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ]
    change 0 < (∑ i ∈ Finset.range d, P.coeff i * (n : ℚ) ^ i) + P.leadingCoeff * (n : ℚ) ^ d
    linarith
  have h0 : 0 ≤ H.eval (n : ℚ) := hN n hnN
  have h1 : P.eval (n : ℚ) = -H.eval (n : ℚ) := Polynomial.eval_neg H (n : ℚ)
  linarith

private lemma poly_eq_of_eventually_eval_eq {H₁ H₂ : Polynomial ℚ}
    (h : ∃ N : ℕ, ∀ n ≥ N, H₁.eval (n : ℚ) = H₂.eval (n : ℚ)) : H₁ = H₂ := by
  by_contra hne
  obtain ⟨N, hN⟩ := h
  have hpos₁ : 0 < (H₁ - H₂).leadingCoeff :=
    poly_eval_nonneg_leadingCoeff_pos (sub_ne_zero.mpr hne)
      ⟨N, fun n hn => by rw [Polynomial.eval_sub, hN n hn, sub_self]⟩
  have hpos₂ : 0 < (H₂ - H₁).leadingCoeff :=
    poly_eval_nonneg_leadingCoeff_pos (sub_ne_zero.mpr (Ne.symm hne))
      ⟨N, fun n hn => by rw [Polynomial.eval_sub, hN n hn, sub_self]⟩
  rw [← neg_sub H₁ H₂, Polynomial.leadingCoeff_neg] at hpos₂
  linarith

theorem hilbertPoleOrder_le_of_mul_eq_poly {P : PowerSeries ℤ} {s : ℕ} {f : Polynomial ℤ}
    (hf : (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ)) :
    hilbertPoleOrder P ≤ s := by
  obtain ⟨d, g, hds, hdg, hcond⟩ := exists_reduced_oneSub_aux s f hf
  rw [(eq_hilbertPoleOrder_and_numerator hdg hcond).1]
  exact hds

/-- For `n > (hilbertNumerator P).natDegree`, `(gradedHilbertPoly P).eval n = P.coeff n`. -/
theorem gradedHilbertPoly_eval_eq {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    {n : ℕ} (hn : (hilbertNumerator P).natDegree < n) :
    (gradedHilbertPoly P).eval (n : ℚ) = (P.coeff n : ℚ) := by
  obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
  set d : ℕ := hilbertPoleOrder P
  set g : Polynomial ℤ := hilbertNumerator P
  set q : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  have hmap : PowerSeries.map (Int.castRingHom ℚ) P =
      (q : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ d).val := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hdg
    simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X,
      ← Polynomial.polynomial_map_coe] at hm
    have hmul := congrArg ((PowerSeries.invOneSubPow ℚ d).val * ·) hm
    rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.val_inv, one_mul,
      mul_comm (PowerSeries.invOneSubPow ℚ d).val] at hmul
    exact hmul
  have hdeg : q.natDegree < n := lt_of_le_of_lt Polynomial.natDegree_map_le hn
  have hcoeff := Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval d hdeg
  rw [← hmap, PowerSeries.coeff_map] at hcoeff
  simpa only [gradedHilbertPoly, eq_intCast] using hcoeff.symm

private lemma coeff_hilbertPoly_sub_one (p : Polynomial ℚ) (k : ℕ) :
    (Polynomial.hilbertPoly p (k + 1)).coeff k = p.eval 1 * ((k.factorial : ℚ)⁻¹) := by
  rw [Polynomial.hilbertPoly_succ, Polynomial.finsetSum_coeff]
  calc ∑ i ∈ p.support, (p.coeff i • Polynomial.preHilbertPoly ℚ k i).coeff k
      = ∑ i ∈ p.support, p.coeff i * ((k.factorial : ℚ)⁻¹) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_preHilbertPoly_self]
    _ = (∑ i ∈ p.support, p.coeff i) * ((k.factorial : ℚ)⁻¹) := (Finset.sum_mul _ _ _).symm
    _ = p.eval 1 * ((k.factorial : ℚ)⁻¹) := by
        rw [Polynomial.eval_eq_sum]
        simp only [one_pow, mul_one, Polynomial.sum_def]

private lemma eval_map_int_cast_one (g : Polynomial ℤ) :
    (g.map (Int.castRingHom ℚ)).eval (1 : ℚ) = ((g.eval (1 : ℤ) : ℤ) : ℚ) := by
  rw [Polynomial.eval_map, ← map_one (Int.castRingHom ℚ), Polynomial.eval₂_at_apply]
  rfl

private lemma gradedHilbertPoly_natDegree_eq {P : PowerSeries ℤ}
    (hd : 1 ≤ hilbertPoleOrder P) (hne1 : (hilbertNumerator P).eval 1 ≠ 0) :
    (gradedHilbertPoly P).natDegree = hilbertPoleOrder P - 1 := by
  set q : Polynomial ℚ := (hilbertNumerator P).map (Int.castRingHom ℚ)
  have hqne1 : q.eval 1 ≠ 0 := by rw [eval_map_int_cast_one]; exact_mod_cast hne1
  have hq_ne : q ≠ 0 := fun h0 => hqne1 (by rw [h0, Polynomial.eval_zero])
  have hrm : q.rootMultiplicity 1 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (show ¬q.IsRoot 1 from hqne1)
  dsimp only [gradedHilbertPoly]
  rw [Polynomial.natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hq_ne (hrm ▸ hd),
    hrm, Nat.sub_zero]

private lemma hilbertNumerator_eval_one_pos_of_poleOrder_pos {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hnonneg : ∀ n, 0 ≤ P.coeff n) (hd : 1 ≤ hilbertPoleOrder P) :
    0 < (hilbertNumerator P).eval 1 := by
  set d : ℕ := hilbertPoleOrder P
  set g : Polynomial ℤ := hilbertNumerator P
  set H : Polynomial ℚ := gradedHilbertPoly P
  set q : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  have hne1 : g.eval 1 ≠ 0 := (hilbertPoleOrder_spec hrat).2.resolve_left (Nat.ne_of_gt hd)
  have hq_ev1 : q.eval (1 : ℚ) = ((g.eval (1 : ℤ) : ℤ) : ℚ) := eval_map_int_cast_one g
  have hqne1 : q.eval 1 ≠ 0 := by rw [hq_ev1]; exact_mod_cast hne1
  have hH_coeff : H.coeff (d - 1) = q.eval 1 * (((d - 1).factorial : ℚ)⁻¹) := by
    dsimp only [H, gradedHilbertPoly]
    rw [show hilbertPoleOrder P = (d - 1) + 1 from (Nat.sub_add_cancel hd).symm]
    exact coeff_hilbertPoly_sub_one q (d - 1)
  have hfac_ne : (((d - 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hH_coeff_ne : H.coeff (d - 1) ≠ 0 := by
    rw [hH_coeff]
    exact mul_ne_zero hqne1 (inv_ne_zero hfac_ne)
  have hH_ne : H ≠ 0 := fun h0 => hH_coeff_ne (by rw [h0, Polynomial.coeff_zero])
  have hH_nonneg : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ H.eval (n : ℚ) := by
    refine ⟨g.natDegree + 1, fun n hn => ?_⟩
    rw [gradedHilbertPoly_eval_eq hrat (Nat.lt_of_succ_le hn)]
    exact_mod_cast hnonneg n
  have hH_lc : 0 < H.leadingCoeff := poly_eval_nonneg_leadingCoeff_pos hH_ne hH_nonneg
  have hH_deg : H.natDegree = d - 1 := gradedHilbertPoly_natDegree_eq hd hne1
  rw [Polynomial.leadingCoeff, hH_deg, hH_coeff] at hH_lc
  have hfac_pos : (0 : ℚ) < (((d - 1).factorial : ℕ) : ℚ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hq_pos : 0 < q.eval 1 := pos_of_mul_pos_left hH_lc hfac_pos.le
  rw [hq_ev1] at hq_pos
  exact_mod_cast hq_pos

private lemma hilbertNumerator_eval_one_nonneg {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hnonneg : ∀ n, 0 ≤ P.coeff n) :
    0 ≤ (hilbertNumerator P).eval 1 := by
  rcases Nat.eq_zero_or_pos (hilbertPoleOrder P) with hd0 | hdpos
  · obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
    rw [hd0, pow_zero, one_mul] at hdg
    rw [Polynomial.eval_eq_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [one_pow, mul_one]
    have hci : (hilbertNumerator P).coeff i = P.coeff i := by
      rw [← Polynomial.coeff_coe, ← hdg]
    rw [hci]
    exact hnonneg i
  · exact (hilbertNumerator_eval_one_pos_of_poleOrder_pos hrat hnonneg hdpos).le

theorem hilbertMultiplicity_cast_eq {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hnonneg : ∀ n, 0 ≤ P.coeff n) :
    (hilbertMultiplicity P : ℤ) = (hilbertNumerator P).eval 1 := by
  unfold hilbertMultiplicity
  exact Int.natAbs_of_nonneg (hilbertNumerator_eval_one_nonneg hrat hnonneg)

theorem hilbertMultiplicity_eq_zero_iff {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hnonneg : ∀ n, 0 ≤ P.coeff n) :
    hilbertMultiplicity P = 0 ↔ P = 0 := by
  constructor
  · intro he0
    have hez : (hilbertNumerator P).eval 1 = 0 := by
      rw [← hilbertMultiplicity_cast_eq hrat hnonneg, he0, Nat.cast_zero]
    rcases Nat.eq_zero_or_pos (hilbertPoleOrder P) with hd0 | hdpos
    · obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
      rw [hd0, pow_zero, one_mul] at hdg
      have hci_nonneg : ∀ i, 0 ≤ (hilbertNumerator P).coeff i := fun i => by
        have := hnonneg i; rwa [hdg, Polynomial.coeff_coe] at this
      ext n
      rw [map_zero (PowerSeries.coeff n)]
      have hle : (hilbertNumerator P).coeff n ≤ ∑ i ∈ (hilbertNumerator P).support,
          (hilbertNumerator P).coeff i := by
        by_cases hn : n ∈ (hilbertNumerator P).support
        · exact Finset.single_le_sum (fun i _ => hci_nonneg i) hn
        · rw [Polynomial.notMem_support_iff.mp hn]
          exact Finset.sum_nonneg fun i _ => hci_nonneg i
      have hsum0 : ∑ i ∈ (hilbertNumerator P).support, (hilbertNumerator P).coeff i = 0 := by
        simpa only [Polynomial.eval_eq_sum, Polynomial.sum_def, one_pow, mul_one] using hez
      have hci0 : (hilbertNumerator P).coeff n ≤ 0 := hle.trans_eq hsum0
      have hc0 : (hilbertNumerator P).coeff n = 0 := le_antisymm hci0 (hci_nonneg n)
      rwa [hdg, Polynomial.coeff_coe]
    · exact absurd hez (hilbertNumerator_eval_one_pos_of_poleOrder_pos hrat hnonneg hdpos).ne'
  · rintro rfl
    have h0 : hilbertPoleOrder 0 = 0 ∧ hilbertNumerator 0 = 0 :=
      eq_hilbertPoleOrder_and_numerator (by simp only [mul_zero, Polynomial.coe_zero]) (Or.inl rfl)
    simp only [hilbertMultiplicity, h0.2, Polynomial.eval_zero, Int.natAbs_zero]

theorem gradedHilbertPoly_natDegree_and_leadingCoeff {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hnonneg : ∀ n, 0 ≤ P.coeff n) (hd : 1 ≤ hilbertPoleOrder P) :
    gradedHilbertPoly P ≠ 0 ∧
      (gradedHilbertPoly P).natDegree = hilbertPoleOrder P - 1 ∧
      (gradedHilbertPoly P).leadingCoeff =
        (hilbertMultiplicity P : ℚ) / (((hilbertPoleOrder P - 1).factorial : ℕ) : ℚ) := by
  set d : ℕ := hilbertPoleOrder P
  set g : Polynomial ℤ := hilbertNumerator P
  set H : Polynomial ℚ := gradedHilbertPoly P
  set q : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  have hpos := hilbertNumerator_eval_one_pos_of_poleOrder_pos hrat hnonneg hd
  have hdeg : H.natDegree = d - 1 := gradedHilbertPoly_natDegree_eq hd hpos.ne'
  have hH_coeff :
      H.coeff (d - 1) = (hilbertMultiplicity P : ℚ) / (((d - 1).factorial : ℕ) : ℚ) := by
    dsimp only [H, gradedHilbertPoly]
    rw [show hilbertPoleOrder P = (d - 1) + 1 from (Nat.sub_add_cancel hd).symm,
      coeff_hilbertPoly_sub_one q (d - 1), div_eq_mul_inv, eval_map_int_cast_one]
    congr 1
    rw [← hilbertMultiplicity_cast_eq hrat hnonneg]
    rfl
  have hfac_ne : (((d - 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmul_ne : (hilbertMultiplicity P : ℚ) ≠ 0 := by
    rw [show (hilbertMultiplicity P : ℚ) = ((hilbertMultiplicity P : ℤ) : ℚ) from rfl,
      hilbertMultiplicity_cast_eq hrat hnonneg]
    exact_mod_cast hpos.ne'
  have hne : H ≠ 0 := fun h0 => by
    have hcoeff0 : H.coeff (d - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hH_coeff, div_eq_zero_iff] at hcoeff0
    exact hcoeff0.elim hmul_ne hfac_ne
  refine ⟨hne, hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hH_coeff]

/-- **Hilbert polynomial theorem for standard-graded modules** (Atiyah–Macdonald 1969;
Matsumura 1986): if `A` is generated over an Artinian ring `R` by `s`
homogeneous degree-`1` elements and `M` is finitely generated, there exists a unique polynomial
`H_M ∈ ℚ[X]` (namely `gradedHilbertPoly (poincareSeries R ℳ)`) matching `ℓ_R(ℳ n)` for all
sufficiently large `n`, of degree `d(M) - 1 ≤ s - 1` and leading coefficient `e(M) / (d(M) - 1)!`
whenever `1 ≤ d(M)`. -/
theorem hilbertPoly_graded_existsUnique {R A M : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (hx_hom : ∀ i, x i ∈ 𝒜 1)
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) :
    hilbertPoleOrder (poincareSeries R ℳ) ≤ s ∧
      ∃! H : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N, (gradedLength R ℳ n : ℚ) = H.eval (n : ℚ) := by
  obtain ⟨f, hf⟩ := hilbert_serre_poincareSeries 𝒜 ℳ x (fun _ => 1)
    (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  simp only [pow_one, Finset.prod_const, Finset.card_fin] at hf
  have hrat : ∃ (k : ℕ) (g : Polynomial ℤ),
      (1 - PowerSeries.X) ^ k * poincareSeries R ℳ = (g : PowerSeries ℤ) :=
    ⟨s, f, hf.symm⟩
  refine ⟨hilbertPoleOrder_le_of_mul_eq_poly hf.symm,
    gradedHilbertPoly (poincareSeries R ℳ), ?_, ?_⟩
  · refine ⟨(hilbertNumerator (poincareSeries R ℳ)).natDegree + 1, fun n hn => ?_⟩
    rw [gradedHilbertPoly_eval_eq hrat (Nat.lt_of_succ_le hn), poincareSeries_coeff]
    rfl
  · rintro H ⟨N, hN⟩
    refine poly_eq_of_eventually_eval_eq
      ⟨max N ((hilbertNumerator (poincareSeries R ℳ)).natDegree + 1), fun n hn => ?_⟩
    have hn1 : N ≤ n := (le_max_left _ _).trans hn
    have hn2 : (hilbertNumerator (poincareSeries R ℳ)).natDegree < n :=
      Nat.lt_of_succ_le ((le_max_right _ _).trans hn)
    rw [← hN n hn1, gradedHilbertPoly_eval_eq hrat hn2, poincareSeries_coeff]
    rfl

end ReducedPoleOrderAndHilbertPoly

/-! ### 3. Exact-sequence additivity and Bézout degree for hypersurface sections -/

section GradedSESAdditivity

private lemma gradedMap_preimage_piece {R A M M' : Type*} [CommRing R] [CommRing A]
    [AddCommGroup M] [Module R M] [Module A M]
    [AddCommGroup M'] [Module R M'] [Module A M']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℳ' : ℕ → Submodule R M') [DirectSum.Decomposition ℳ']
    (f : M →ₗ[A] M') (hf_hom : ∀ n (x : M), x ∈ ℳ n → f x ∈ ℳ' n)
    (n : ℕ) {m : M} {y : M'} (hy : y ∈ ℳ' n) (hfy : f m = y) :
    ∃ z : ℳ n, f z.val = y := by
  classical
  have hsum : y = ∑ i ∈ (DirectSum.decompose ℳ m).support, f (DirectSum.decompose ℳ m i : M) := by
    rw [← hfy, ← map_sum, DirectSum.sum_support_decompose ℳ m]
  have hproj := congrArg (fun u => (DirectSum.decompose ℳ' u n : M')) hsum
  rw [DirectSum.decompose_of_mem_same ℳ' hy, DirectSum.decompose_sum, DirectSum.sum_apply,
    Submodule.coe_sum] at hproj
  have hsingle : ∀ i ∈ (DirectSum.decompose ℳ m).support,
      (DirectSum.decompose ℳ' (f (DirectSum.decompose ℳ m i : M)) n : M') =
        if i = n then f (DirectSum.decompose ℳ m n : M) else 0 := fun i _ => by
    have hmem := hf_hom i _ (DirectSum.decompose ℳ m i).property
    split_ifs with hin
    · subst hin; exact DirectSum.decompose_of_mem_same ℳ' hmem
    · exact DirectSum.decompose_of_mem_ne ℳ' hmem hin
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq'] at hproj
  refine ⟨DirectSum.decompose ℳ m n, ?_⟩
  by_cases hn : n ∈ (DirectSum.decompose ℳ m).support
  · simp only [hn, ↓reduceIte] at hproj
    exact hproj.symm
  · have hn0 := DFinsupp.notMem_support_iff.mp hn
    simp only [hn, ↓reduceIte] at hproj
    rw [hn0, ZeroMemClass.coe_zero, map_zero, hproj]

private lemma gradedMap_surjective_piece {R A M M'' : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℳ'' : ℕ → Submodule R M'') [DirectSum.Decomposition ℳ'']
    (g : M →ₗ[A] M'') (hg : Function.Surjective g)
    (hg_hom : ∀ n (x : M), x ∈ ℳ n → g x ∈ ℳ'' n) (n : ℕ) :
    Function.Surjective (((g.restrictScalars R).comp (ℳ n).subtype).codRestrict (ℳ'' n)
      fun x => hg_hom n x.val x.property) := by
  rintro ⟨y, hy⟩
  obtain ⟨m, hm⟩ := hg y
  obtain ⟨z, hz⟩ := gradedMap_preimage_piece ℳ ℳ'' g hg_hom n hy hm
  exact ⟨z, Subtype.ext hz⟩

private lemma gradedMap_exact_piece {R A M' M M'' : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
    (ℳ' : ℕ → Submodule R M') [DirectSum.Decomposition ℳ']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℳ'' : ℕ → Submodule R M'')
    (f : M' →ₗ[A] M) (g : M →ₗ[A] M'') (hfg : Function.Exact f g)
    (hf_hom : ∀ n (x : M'), x ∈ ℳ' n → f x ∈ ℳ n)
    (hg_hom : ∀ n (x : M), x ∈ ℳ n → g x ∈ ℳ'' n) (n : ℕ) :
    Function.Exact
      (((f.restrictScalars R).comp (ℳ' n).subtype).codRestrict (ℳ n)
        fun x => hf_hom n x.val x.property)
      (((g.restrictScalars R).comp (ℳ n).subtype).codRestrict (ℳ'' n)
        fun x => hg_hom n x.val x.property) := by
  rw [LinearMap.exact_iff]
  ext ⟨x, hx⟩
  simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, ZeroMemClass.coe_zero]
  change g x = 0 ↔ ∃ a : ℳ' n, f a.val = x
  refine ⟨fun hxg => ?_, fun ⟨a, ha⟩ => (hfg x).mpr ⟨a.val, ha⟩⟩
  obtain ⟨m', hm'⟩ := (hfg x).mp hxg
  exact gradedMap_preimage_piece ℳ' ℳ f hf_hom n hx hm'

private lemma gradedLength_eq_add_of_gradedExact {R A M' M M'' : Type*}
    [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M'] [Module R M'] [Module A M']
    [IsScalarTower R A M'] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
    (ℳ' : ℕ → Submodule R M') [DirectSum.Decomposition ℳ']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℳ'' : ℕ → Submodule R M'') [DirectSum.Decomposition ℳ'']
    (f : M' →ₗ[A] M) (g : M →ₗ[A] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hf_hom : ∀ n (x : M'), x ∈ ℳ' n → f x ∈ ℳ n)
    (hg_hom : ∀ n (x : M), x ∈ ℳ n → g x ∈ ℳ'' n)
    (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤) (n : ℕ) :
    gradedLength R ℳ n = gradedLength R ℳ' n + gradedLength R ℳ'' n := by
  let fR : ℳ' n →ₗ[R] ℳ n :=
    ((f.restrictScalars R).comp (ℳ' n).subtype).codRestrict (ℳ n)
      fun x => hf_hom n x.val x.property
  let gR : ℳ n →ₗ[R] ℳ'' n :=
    ((g.restrictScalars R).comp (ℳ n).subtype).codRestrict (ℳ'' n)
      fun x => hg_hom n x.val x.property
  have hfR : Function.Injective fR := fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  have hgR : Function.Surjective gR := gradedMap_surjective_piece ℳ ℳ'' g hg hg_hom n
  have hfgR : Function.Exact fR gR := gradedMap_exact_piece ℳ' ℳ ℳ'' f g hfg hf_hom hg_hom n
  have hfin' : Module.length R (ℳ' n) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin n) (Module.length_le_of_injective fR hfR)
  have hfin'' : Module.length R (ℳ'' n) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin n) (Module.length_le_of_surjective gR hgR)
  exact gradedLength_eq_add_of_exact fR gR hfR hgR hfgR hfin' hfin''

theorem poincareSeries_eq_add_of_gradedExact {R A M' M M'' : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M'] [Module R M'] [Module A M']
    [IsScalarTower R A M'] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
    (ℳ' : ℕ → Submodule R M') [DirectSum.Decomposition ℳ']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℳ'' : ℕ → Submodule R M'') [DirectSum.Decomposition ℳ'']
    (f : M' →ₗ[A] M) (g : M →ₗ[A] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hf_hom : ∀ n (x : M'), x ∈ ℳ' n → f x ∈ ℳ n)
    (hg_hom : ∀ n (x : M), x ∈ ℳ n → g x ∈ ℳ'' n)
    (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤) :
    poincareSeries R ℳ = poincareSeries R ℳ' + poincareSeries R ℳ'' := by
  ext n
  simp only [poincareSeries_coeff, map_add,
    gradedLength_eq_add_of_gradedExact ℳ' ℳ ℳ'' f g hf hg hfg hf_hom hg_hom hfin n, Nat.cast_add]

/-- Additivity of the graded Hilbert polynomial under addition of rational power series. -/
theorem gradedHilbertPoly_add_of_exact {P P' P'' : PowerSeries ℤ}
    (hP : P = P' + P'')
    (hrat' : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P' = (f : PowerSeries ℤ))
    (hrat'' : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P'' = (f : PowerSeries ℤ)) :
    gradedHilbertPoly P = gradedHilbertPoly P' + gradedHilbertPoly P'' := by
  obtain ⟨s₁, f₁, hf₁⟩ := hrat'
  obtain ⟨s₂, f₂, hf₂⟩ := hrat''
  have hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) := by
    refine ⟨s₁ + s₂, (1 - Polynomial.X) ^ s₂ * f₁ + (1 - Polynomial.X) ^ s₁ * f₂, ?_⟩
    calc (1 - (PowerSeries.X : PowerSeries ℤ)) ^ (s₁ + s₂) * P
        = (1 - (PowerSeries.X : PowerSeries ℤ)) ^ s₂ *
            ((1 - (PowerSeries.X : PowerSeries ℤ)) ^ s₁ * P') +
          (1 - (PowerSeries.X : PowerSeries ℤ)) ^ s₁ *
            ((1 - (PowerSeries.X : PowerSeries ℤ)) ^ s₂ * P'') := by
          rw [hP]; ring
      _ = (((1 - Polynomial.X) ^ s₂ * f₁ + (1 - Polynomial.X) ^ s₁ * f₂ : Polynomial ℤ) :
          PowerSeries ℤ) := by
          rw [hf₁, hf₂]
          simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
            Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
  refine poly_eq_of_eventually_eval_eq ⟨max ((hilbertNumerator P).natDegree + 1)
    (max ((hilbertNumerator P').natDegree + 1) ((hilbertNumerator P'').natDegree + 1)),
    fun n hn => ?_⟩
  have hn0 : (hilbertNumerator P).natDegree < n := Nat.lt_of_succ_le ((le_max_left _ _).trans hn)
  have hn1 : (hilbertNumerator P').natDegree < n :=
    Nat.lt_of_succ_le ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn2 : (hilbertNumerator P'').natDegree < n :=
    Nat.lt_of_succ_le ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  rw [Polynomial.eval_add, gradedHilbertPoly_eval_eq hrat hn0,
    gradedHilbertPoly_eval_eq ⟨s₁, f₁, hf₁⟩ hn1, gradedHilbertPoly_eval_eq ⟨s₂, f₂, hf₂⟩ hn2,
    hP, map_add, Int.cast_add]

private lemma eval_one_add_shifted_poly (d₁ d₂ : ℕ) (g₁ g₂ : Polynomial ℤ) :
    ((1 - Polynomial.X) ^ (max d₁ d₂ - d₁) * g₁ +
      (1 - Polynomial.X) ^ (max d₁ d₂ - d₂) * g₂).eval 1 =
      (if d₁ = d₂ then g₁.eval 1 + g₂.eval 1 else if d₂ < d₁ then g₁.eval 1 else g₂.eval 1) := by
  rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
  · have hm : max d₁ d₂ = d₂ := max_eq_right hlt.le
    have hnz : d₂ - d₁ ≠ 0 := by omega
    simp only [hm, Nat.sub_self, pow_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self,
      zero_pow hnz, zero_mul, zero_add, hlt.ne, ↓reduceIte, not_lt_of_gt hlt]
  · have hm : max d₁ d₂ = d₁ := by rw [← heq, max_self]
    simp only [heq, max_self, Nat.sub_self, pow_zero, one_mul, Polynomial.eval_add, ↓reduceIte]
  · have hm : max d₁ d₂ = d₁ := max_eq_left hgt.le
    have hnz : d₁ - d₂ ≠ 0 := by omega
    simp only [hm, Nat.sub_self, pow_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self,
      zero_pow hnz, zero_mul, add_zero, hgt.ne', ↓reduceIte, hgt]

private lemma mul_oneSub_pow_of_le {P : PowerSeries ℤ} {d₀ : ℕ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hle : hilbertPoleOrder P ≤ d₀) :
    (1 - PowerSeries.X) ^ d₀ * P =
      (((1 - Polynomial.X) ^ (d₀ - hilbertPoleOrder P) * hilbertNumerator P : Polynomial ℤ) :
        PowerSeries ℤ) := by
  conv_lhs =>
    rw [show d₀ = (d₀ - hilbertPoleOrder P) + hilbertPoleOrder P from
        (Nat.sub_add_cancel hle).symm, pow_add, mul_assoc, (hilbertPoleOrder_spec hrat).1]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X]

theorem hilbertPoleOrder_eq_max_and_multiplicity_of_add {P P' P'' : PowerSeries ℤ}
    (hP : P = P' + P'')
    (hrat' : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P' = (f : PowerSeries ℤ))
    (hrat'' : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P'' = (f : PowerSeries ℤ))
    (hnonneg' : ∀ n, 0 ≤ P'.coeff n) (hnonneg'' : ∀ n, 0 ≤ P''.coeff n) :
    hilbertPoleOrder P = max (hilbertPoleOrder P') (hilbertPoleOrder P'') ∧
      (hilbertPoleOrder P' = hilbertPoleOrder P'' →
        hilbertMultiplicity P = hilbertMultiplicity P' + hilbertMultiplicity P'') ∧
      (hilbertPoleOrder P'' < hilbertPoleOrder P' →
        hilbertMultiplicity P = hilbertMultiplicity P') ∧
      (hilbertPoleOrder P' < hilbertPoleOrder P'' →
        hilbertMultiplicity P = hilbertMultiplicity P'') := by
  set d₁ := hilbertPoleOrder P'
  set d₂ := hilbertPoleOrder P''
  set g₁ := hilbertNumerator P'
  set g₂ := hilbertNumerator P''
  set d₀ := max d₁ d₂
  let g₀ : Polynomial ℤ :=
    (1 - Polynomial.X) ^ (d₀ - d₁) * g₁ + (1 - Polynomial.X) ^ (d₀ - d₂) * g₂
  have hdg₀ : (1 - PowerSeries.X) ^ d₀ * P = (g₀ : PowerSeries ℤ) := by
    rw [hP, mul_add, mul_oneSub_pow_of_le hrat' (le_max_left d₁ d₂),
      mul_oneSub_pow_of_le hrat'' (le_max_right d₁ d₂), Polynomial.coe_add]
  have hnonneg : ∀ n, 0 ≤ P.coeff n := fun n => by
    rw [hP, map_add]; exact add_nonneg (hnonneg' n) (hnonneg'' n)
  have hev := eval_one_add_shifted_poly d₁ d₂ g₁ g₂
  have hcond : d₀ = 0 ∨ g₀.eval 1 ≠ 0 := by
    rcases Nat.eq_zero_or_pos d₀ with hd0 | hd0_pos
    · exact Or.inl hd0
    · right
      dsimp only [g₀]
      rw [hev]
      split_ifs with heq hgt
      · have hd1 : 1 ≤ d₁ := by omega
        have hd2 : 1 ≤ d₂ := by omega
        exact (add_pos (hilbertNumerator_eval_one_pos_of_poleOrder_pos hrat' hnonneg' hd1)
          (hilbertNumerator_eval_one_pos_of_poleOrder_pos hrat'' hnonneg'' hd2)).ne'
      · have hd1 : 1 ≤ d₁ := by omega
        exact (hilbertNumerator_eval_one_pos_of_poleOrder_pos hrat' hnonneg' hd1).ne'
      · have hd2 : 1 ≤ d₂ := by omega
        exact (hilbertNumerator_eval_one_pos_of_poleOrder_pos hrat'' hnonneg'' hd2).ne'
  obtain ⟨hd_eq, hg_eq⟩ := eq_hilbertPoleOrder_and_numerator hdg₀ hcond
  have he_eq : (hilbertMultiplicity P : ℤ) = g₀.eval 1 := by
    rw [hilbertMultiplicity_cast_eq ⟨d₀, g₀, hdg₀⟩ hnonneg, hg_eq]
  have he_eq₁ : (hilbertMultiplicity P' : ℤ) = g₁.eval 1 :=
    hilbertMultiplicity_cast_eq hrat' hnonneg'
  have he_eq₂ : (hilbertMultiplicity P'' : ℤ) = g₂.eval 1 :=
    hilbertMultiplicity_cast_eq hrat'' hnonneg''
  refine ⟨hd_eq, fun heq => ?_, fun hgt => ?_, fun hlt => ?_⟩
  · have hg : g₀.eval 1 = g₁.eval 1 + g₂.eval 1 := by
      dsimp only [g₀]; rw [hev]; simp only [heq, ↓reduceIte]
    omega
  · have hg : g₀.eval 1 = g₁.eval 1 := by
      dsimp only [g₀]; rw [hev]; simp only [hgt.ne', hgt, ↓reduceIte]
    omega
  · have hg : g₀.eval 1 = g₂.eval 1 := by
      dsimp only [g₀]; rw [hev]; simp only [hlt.ne, not_lt_of_gt hlt, ↓reduceIte]
    omega

theorem hilbertMultiplicity_add_of_exact {R A M' M M'' : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M'] [Module R M'] [Module A M']
    [IsScalarTower R A M'] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (ℳ' : ℕ → Submodule R M') [DirectSum.Decomposition ℳ'] [SetLike.GradedSMul 𝒜 ℳ']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (ℳ'' : ℕ → Submodule R M'') [DirectSum.Decomposition ℳ''] [SetLike.GradedSMul 𝒜 ℳ'']
    [Module.Finite A M'] [Module.Finite A M] [Module.Finite A M'']
    {s : ℕ} (x : Fin s → A) (hx_hom : ∀ i, x i ∈ 𝒜 1)
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    (f : M' →ₗ[A] M) (g : M →ₗ[A] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hf_hom : ∀ n (m' : M'), m' ∈ ℳ' n → f m' ∈ ℳ n)
    (hg_hom : ∀ n (m : M), m ∈ ℳ n → g m ∈ ℳ'' n) :
    hilbertPoleOrder (poincareSeries R ℳ) =
        max (hilbertPoleOrder (poincareSeries R ℳ')) (hilbertPoleOrder (poincareSeries R ℳ'')) ∧
      (hilbertPoleOrder (poincareSeries R ℳ') = hilbertPoleOrder (poincareSeries R ℳ'') →
        hilbertMultiplicity (poincareSeries R ℳ) =
          hilbertMultiplicity (poincareSeries R ℳ') +
            hilbertMultiplicity (poincareSeries R ℳ'')) := by
  have hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤ :=
    length_gradedPiece_ne_top 𝒜 ℳ x (fun _ => 1) (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  have hP := poincareSeries_eq_add_of_gradedExact ℳ' ℳ ℳ'' f g hf hg hfg hf_hom hg_hom hfin
  obtain ⟨f', hf'⟩ := hilbert_serre_poincareSeries 𝒜 ℳ' x (fun _ => 1)
    (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  obtain ⟨f'', hf''⟩ := hilbert_serre_poincareSeries 𝒜 ℳ'' x (fun _ => 1)
    (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  simp only [pow_one, Finset.prod_const, Finset.card_fin] at hf' hf''
  have hres := hilbertPoleOrder_eq_max_and_multiplicity_of_add hP ⟨s, f', hf'.symm⟩
    ⟨s, f'', hf''.symm⟩ (poincareSeries_coeff_nonneg R ℳ') (poincareSeries_coeff_nonneg R ℳ'')
  exact ⟨hres.1, hres.2.1⟩

end GradedSESAdditivity

section BezoutDegree

private lemma poincareSeries_ne_zero_of_nontrivial {R : Type*} {M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    [Nontrivial M] (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤) :
    poincareSeries R ℳ ≠ 0 := by
  classical
  intro h0
  have hsub : ∀ n, Subsingleton (ℳ n) := fun n => by
    have hcoeff := congrArg (PowerSeries.coeff n) h0
    rw [poincareSeries_coeff, map_zero, Nat.cast_eq_zero, gradedLength] at hcoeff
    have hlen0 : Module.length R (ℳ n) = 0 := by
      rcases eq_or_ne (Module.length R (ℳ n)) ⊤ with htop | hne
      · exact absurd htop (hfin n)
      · rw [← ENat.natCast_toNat hne, hcoeff, Nat.cast_zero]
    exact Module.length_eq_zero_iff.mp hlen0
  have hM : ∀ m : M, m = 0 := fun m => by
    rw [← DirectSum.sum_support_decompose ℳ m]
    exact Finset.sum_eq_zero fun i _ => congrArg Subtype.val (Subsingleton.elim _ 0)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact hxy ((hM x).trans (hM y).symm)

private lemma eq_zero_of_one_sub_X_pow_mul_eq_zero {δ : ℕ} (hδ : 0 < δ) {P : PowerSeries ℤ}
    (h0 : (1 - PowerSeries.X ^ δ) * P = 0) : P = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff n) h0
    rw [sub_mul, one_mul, map_sub, map_zero, sub_eq_zero, PowerSeries.coeff_X_pow_mul'] at hc
    split_ifs at hc with hle
    · rw [hc]
      exact ih (n - δ) (Nat.sub_lt (lt_of_lt_of_le hδ hle) hδ)
    · exact hc

private lemma poleOrder_pos_of_one_sub_pow_mul_ne_zero {P P' : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hnonneg' : ∀ n, 0 ≤ P'.coeff n) (hP_ne : P ≠ 0) {δ : ℕ} (hδ : 0 < δ)
    (hrel : (1 - PowerSeries.X ^ δ) * P = P') :
    1 ≤ hilbertPoleOrder P := by
  by_contra hd0
  have hd_eq0 : hilbertPoleOrder P = 0 := Nat.eq_zero_of_not_pos hd0
  obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
  rw [hd_eq0, pow_zero, one_mul] at hdg
  let f' : Polynomial ℤ := (1 - Polynomial.X ^ δ) * hilbertNumerator P
  have hf' : (f' : PowerSeries ℤ) = P' := by
    rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, ← hdg, hrel]
  have hsum0 : ∑ i ∈ f'.support, f'.coeff i = 0 := by
    have hev : f'.eval 1 = 0 := by
      simp only [f', Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, sub_self, zero_mul]
    simpa only [Polynomial.eval_eq_sum, Polynomial.sum_def, one_pow, mul_one] using hev
  have hcoeff0 : ∀ n, P'.coeff n = 0 := fun n => by
    have hnonneg_f : ∀ i, 0 ≤ f'.coeff i := fun i => by
      rw [← Polynomial.coeff_coe, hf']; exact hnonneg' i
    have hle : f'.coeff n ≤ ∑ i ∈ f'.support, f'.coeff i := by
      by_cases hn : n ∈ f'.support
      · exact Finset.single_le_sum (fun i _ => hnonneg_f i) hn
      · rw [Polynomial.notMem_support_iff.mp hn]
        exact Finset.sum_nonneg fun i _ => hnonneg_f i
    rw [← hf', Polynomial.coeff_coe]
    exact le_antisymm (hle.trans_eq hsum0) (hnonneg_f n)
  have hP'0 : P' = 0 := by ext n; rw [hcoeff0 n, map_zero]
  rw [hP'0] at hrel
  exact hP_ne (eq_zero_of_one_sub_X_pow_mul_eq_zero hδ hrel)

private lemma hilbertPoleOrder_and_mult_mul_one_sub_pow {P P' : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hnonneg : ∀ n, 0 ≤ P.coeff n) (hnonneg' : ∀ n, 0 ≤ P'.coeff n)
    (hP_ne : P ≠ 0) {δ : ℕ} (hδ : 0 < δ)
    (hrel : (1 - PowerSeries.X ^ δ) * P = P') :
    1 ≤ hilbertPoleOrder P ∧
      hilbertPoleOrder P' = hilbertPoleOrder P - 1 ∧
      hilbertMultiplicity P' = δ * hilbertMultiplicity P := by
  set d := hilbertPoleOrder P
  set g := hilbertNumerator P
  obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
  let Q : Polynomial ℤ := ∑ j ∈ Finset.range δ, Polynomial.X ^ j
  have hQ_mul : (1 - Polynomial.X) * Q = 1 - Polynomial.X ^ δ := by
    rw [mul_comm]; exact geom_sum_mul_neg Polynomial.X δ
  have hQ_eval : Q.eval 1 = (δ : ℤ) := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hd_pos : 1 ≤ d := poleOrder_pos_of_one_sub_pow_mul_ne_zero hrat hnonneg' hP_ne hδ hrel
  have hrel' : (1 - PowerSeries.X) ^ (d - 1) * P' = ((Q * g : Polynomial ℤ) : PowerSeries ℤ) := by
    have hfac : (1 - PowerSeries.X ^ δ) = (1 - PowerSeries.X) * (Q : PowerSeries ℤ) := by
      have hm := congrArg ((↑) : Polynomial ℤ → PowerSeries ℤ) hQ_mul
      simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
        Polynomial.coe_X] using hm.symm
    have hpow : (1 - (PowerSeries.X : PowerSeries ℤ)) ^ (d - 1) *
        (1 - (PowerSeries.X : PowerSeries ℤ)) = (1 - (PowerSeries.X : PowerSeries ℤ)) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    calc (1 - PowerSeries.X) ^ (d - 1) * P'
        = (1 - PowerSeries.X) ^ (d - 1) * ((1 - PowerSeries.X) * (Q : PowerSeries ℤ) * P) := by
          rw [← hrel, hfac]
      _ = (Q : PowerSeries ℤ) * (((1 - PowerSeries.X) ^ (d - 1) * (1 - PowerSeries.X)) * P) := by
          ring
      _ = ((Q * g : Polynomial ℤ) : PowerSeries ℤ) := by rw [hpow, hdg, Polynomial.coe_mul]
  have hQg_ne : (Q * g).eval 1 ≠ 0 := by
    rw [Polynomial.eval_mul, hQ_eval]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr hδ.ne')
      ((hilbertNumerator_eval_one_pos_of_poleOrder_pos hrat hnonneg hd_pos).ne')
  obtain ⟨hd'_eq, hg'_eq⟩ := eq_hilbertPoleOrder_and_numerator hrel' (Or.inr hQg_ne)
  have hmult' : (hilbertMultiplicity P' : ℤ) = (Q * g).eval 1 := by
    rw [hilbertMultiplicity_cast_eq ⟨d - 1, Q * g, hrel'⟩ hnonneg', hg'_eq]
  have hmult : (hilbertMultiplicity P : ℤ) = g.eval 1 := hilbertMultiplicity_cast_eq hrat hnonneg
  rw [Polynomial.eval_mul, hQ_eval, ← hmult] at hmult'
  refine ⟨hd_pos, hd'_eq, ?_⟩
  exact_mod_cast hmult'

/-- **Bézout hyperplane/hypersurface section theorem** (Atiyah–Macdonald 1969; Hartshorne 1977):
if `f ∈ 𝒜 δ` (`δ ≥ 1`) is homogeneous and `M`-regular on a
nontrivial finitely generated module `M` over a standard-graded `R`-algebra (`x_i ∈ 𝒜 1`), then
`1 ≤ d(M)`, `d(M / fM) = d(M) - 1`, and `e(M / fM) = δ · e(M)`. -/
theorem hilbert_hypersurface_section_bezout {R A M : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] [Nontrivial M] {s : ℕ} (x : Fin s → A) (hx_hom : ∀ i, x i ∈ 𝒜 1)
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    {δ : ℕ} (hδ : 0 < δ) {f : A} (hf_hom : f ∈ 𝒜 δ) (hreg : IsSMulRegular M f) :
    1 ≤ hilbertPoleOrder (poincareSeries R ℳ) ∧
      hilbertPoleOrder
          (poincareSeries R (homogQuotPiece ℳ (LinearMap.range (LinearMap.lsmul A M f)))) =
        hilbertPoleOrder (poincareSeries R ℳ) - 1 ∧
      hilbertMultiplicity
          (poincareSeries R (homogQuotPiece ℳ (LinearMap.range (LinearMap.lsmul A M f)))) =
        δ * hilbertMultiplicity (poincareSeries R ℳ) := by
  have hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤ :=
    length_gradedPiece_ne_top 𝒜 ℳ x (fun _ => 1) (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  have hP_ne := poincareSeries_ne_zero_of_nontrivial ℳ hfin
  obtain ⟨fp, hfp⟩ := hilbert_serre_poincareSeries 𝒜 ℳ x (fun _ => 1)
    (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  simp only [pow_one, Finset.prod_const, Finset.card_fin] at hfp
  have hrat : ∃ (t : ℕ) (g : Polynomial ℤ),
      (1 - PowerSeries.X) ^ t * poincareSeries R ℳ = (g : PowerSeries ℤ) := ⟨s, fp, hfp.symm⟩
  have hker_bot : LinearMap.ker (LinearMap.lsmul A M f) = ⊥ := by
    ext m
    simp only [LinearMap.mem_ker, LinearMap.lsmul_apply, Submodule.mem_bot]
    exact ⟨fun h => hreg (by simpa only [smul_zero] using h), fun h => by rw [h, smul_zero]⟩
  have hsub_K : Subsingleton (LinearMap.ker (LinearMap.lsmul A M f)) := by
    rw [hker_bot]
    exact inferInstance
  have hP_K :
      poincareSeries R (homogSubmodulePiece ℳ (LinearMap.ker (LinearMap.lsmul A M f))) = 0 :=
    poincareSeries_eq_zero_of_subsingleton R _
  have hstep := poincareSeries_smul_exact_eq 𝒜 ℳ hf_hom hfin
  rw [hP_K, mul_zero, sub_zero] at hstep
  exact hilbertPoleOrder_and_mult_mul_one_sub_pow hrat (poincareSeries_coeff_nonneg R ℳ)
    (poincareSeries_coeff_nonneg R _) hP_ne hδ hstep

private lemma range_lsmul_eq_smul_top {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (r : A) :
    LinearMap.range (LinearMap.lsmul A M r) = r • (⊤ : Submodule A M) := by
  ext m
  simp only [LinearMap.mem_range, LinearMap.lsmul_apply, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_top, true_and]

private lemma poincareSeries_quotOfListCons {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (r : A) (rs : List A) :
    poincareSeries R (homogQuotPiece ℳ (Ideal.ofList (r :: rs) • (⊤ : Submodule A M))) =
      poincareSeries R (homogQuotPiece
        (homogQuotPiece ℳ (r • (⊤ : Submodule A M)))
        (Ideal.ofList rs • (⊤ : Submodule A (QuotSMulTop r M)))) := by
  ext n
  simp only [poincareSeries_coeff]
  congr 1
  let e : (M ⧸ (Ideal.ofList (r :: rs) • (⊤ : Submodule A M))) ≃ₗ[A]
      (QuotSMulTop r M ⧸ (Ideal.ofList rs • (⊤ : Submodule A (QuotSMulTop r M)))) :=
    Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs
  have he_map : (homogQuotPiece ℳ (Ideal.ofList (r :: rs) • ⊤) n).map
      (e.restrictScalars R).toLinearMap =
        homogQuotPiece (homogQuotPiece ℳ (r • (⊤ : Submodule A M))) (Ideal.ofList rs • ⊤) n := by
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_homogQuotPiece_iff]
    constructor
    · rintro ⟨q, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨Submodule.Quotient.mk m, ⟨m, hm, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨Submodule.Quotient.mk m, ⟨m, hm, rfl⟩, rfl⟩
  let eqv := ((e.restrictScalars R).submoduleMap
    (homogQuotPiece ℳ (Ideal.ofList (r :: rs) • ⊤) n)).trans (LinearEquiv.ofEq _ _ he_map)
  exact gradedLength_eq_of_linearEquiv eqv

private lemma hilbert_complete_intersection_bezout_list {R A M : Type*} [CommRing R]
    [IsArtinianRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (hx_hom : ∀ i, x i ∈ 𝒜 1)
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) :
    ∀ (rs : List A) (δs : List ℕ),
      List.Forall₂ (fun r δ => 0 < δ ∧ r ∈ 𝒜 δ) rs δs →
      RingTheory.Sequence.IsRegular M rs →
      rs.length ≤ hilbertPoleOrder (poincareSeries R ℳ) ∧
        hilbertPoleOrder
            (poincareSeries R (homogQuotPiece ℳ (Ideal.ofList rs • (⊤ : Submodule A M)))) +
          rs.length = hilbertPoleOrder (poincareSeries R ℳ) ∧
        hilbertMultiplicity
            (poincareSeries R (homogQuotPiece ℳ (Ideal.ofList rs • (⊤ : Submodule A M)))) =
          δs.prod * hilbertMultiplicity (poincareSeries R ℳ) := by
  intro rs
  induction rs generalizing M with
  | nil =>
    intro δs hfor _
    cases hfor
    have heq : Ideal.ofList ([] : List A) • (⊤ : Submodule A M) = ⊥ := by
      rw [Ideal.ofList_nil, Submodule.bot_smul]
    have hP :
        poincareSeries R (homogQuotPiece ℳ (Ideal.ofList ([] : List A) • (⊤ : Submodule A M))) =
          poincareSeries R ℳ := by
      rw [heq]
      ext n
      simp only [poincareSeries_coeff]
      congr 1
      let e : (M ⧸ (⊥ : Submodule A M)) ≃ₗ[A] M := Submodule.quotEquivOfEqBot ⊥ rfl
      have he_map : (homogQuotPiece ℳ (⊥ : Submodule A M) n).map
          (e.restrictScalars R).toLinearMap = ℳ n := by
        ext y
        simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_homogQuotPiece_iff]
        exact ⟨fun ⟨q, ⟨m, hm, hqm⟩, hy⟩ => by rw [← hy, ← hqm]; exact hm,
          fun hy => ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
      exact gradedLength_eq_of_linearEquiv (((e.restrictScalars R).submoduleMap
        (homogQuotPiece ℳ (⊥ : Submodule A M) n)).trans (LinearEquiv.ofEq _ _ he_map))
    simp only [List.length_nil, Nat.zero_le, add_zero, hP, List.prod_nil, one_mul, and_self]
  | cons r rs ih =>
    intro δs hfor hreg
    cases hfor with
    | cons hdr hfor' =>
      rename_i δ δs'
      obtain ⟨hδ_pos, hr_hom⟩ := hdr
      obtain ⟨hreg_r, hreg_rs⟩ := (RingTheory.Sequence.isRegular_cons_iff M r rs).mp hreg
      have hnt_quot : Nontrivial (M ⧸ (Ideal.ofList (r :: rs) • (⊤ : Submodule A M))) :=
        Submodule.Quotient.nontrivial_iff.mpr hreg.top_ne_smul.symm
      have hnt_M : Nontrivial M := Function.Surjective.nontrivial
        ((Ideal.ofList (r :: rs) • (⊤ : Submodule A M)).mkQ_surjective)
      have h1 := hilbert_hypersurface_section_bezout 𝒜 ℳ x hx_hom hx_gen hδ_pos hr_hom hreg_r
      rw [range_lsmul_eq_smul_top r] at h1
      have hhom_r : (r • (⊤ : Submodule A M)).IsHomogeneous ℳ := by
        rw [← range_lsmul_eq_smul_top r]
        exact isHomogeneous_range_lsmul 𝒜 ℳ hr_hom
      let : DirectSum.Decomposition (homogQuotPiece ℳ (r • (⊤ : Submodule A M))) :=
        decompositionHomogQuot ℳ (r • (⊤ : Submodule A M)) hhom_r
      have : SetLike.GradedSMul 𝒜 (homogQuotPiece ℳ (r • (⊤ : Submodule A M))) :=
        gradedSMul_homogQuot 𝒜 ℳ (r • (⊤ : Submodule A M))
      have : Module.Finite A (QuotSMulTop r M) := Module.Finite.quotient A (r • (⊤ : Submodule A M))
      have ih_res := ih (homogQuotPiece ℳ (r • (⊤ : Submodule A M))) δs' hfor' hreg_rs
      rw [poincareSeries_quotOfListCons ℳ r rs]
      have hlen_c : (r :: rs).length = rs.length + 1 := List.length_cons
      refine ⟨by omega, by omega, ?_⟩
      rw [ih_res.2.2, h1.2.2, List.prod_cons]
      ring

/-- **Bézout complete-intersection theorem** (Atiyah–Macdonald 1969; Hartshorne 1977):
if `f_0, ..., f_{r-1}` is a homogeneous regular sequence of degrees `δ_j ≥ 1` on a
finitely generated module `M` over a standard-graded Artinian-base `R`-algebra (`x_i ∈ 𝒜 1`), then
`r ≤ d(M)`, `d(M / (f)M) + r = d(M)`, and `e(M / (f)M) = (∏ j, δ_j) · e(M)`. -/
theorem hilbert_complete_intersection_bezout {R A M : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (hx_hom : ∀ i, x i ∈ 𝒜 1)
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    {r : ℕ} (f : Fin r → A) (δ : Fin r → ℕ) (hδ : ∀ j, 0 < δ j)
    (hf_hom : ∀ j, f j ∈ 𝒜 (δ j))
    (hreg : RingTheory.Sequence.IsRegular M (List.ofFn f)) :
    r ≤ hilbertPoleOrder (poincareSeries R ℳ) ∧
      hilbertPoleOrder
            (poincareSeries R
              (homogQuotPiece ℳ (Ideal.ofList (List.ofFn f) • (⊤ : Submodule A M)))) +
          r = hilbertPoleOrder (poincareSeries R ℳ) ∧
        hilbertMultiplicity
            (poincareSeries R
              (homogQuotPiece ℳ (Ideal.ofList (List.ofFn f) • (⊤ : Submodule A M)))) =
          (∏ j : Fin r, δ j) * hilbertMultiplicity (poincareSeries R ℳ) := by
  have hfor : List.Forall₂ (fun a d => 0 < d ∧ a ∈ 𝒜 d) (List.ofFn f) (List.ofFn δ) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp only [List.length_ofFn], fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨hδ ⟨i, _⟩, hf_hom ⟨i, _⟩⟩
  have hres := hilbert_complete_intersection_bezout_list 𝒜 ℳ x hx_hom hx_gen
    (List.ofFn f) (List.ofFn δ) hfor hreg
  simpa only [List.length_ofFn, List.prod_ofFn] using hres

private lemma mvPolynomial_killLast_homog (R : Type*) [CommRing R] (m n : ℕ)
    (p : MvPolynomial (Fin (m + 1)) R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R n) :
    MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin m) R) MvPolynomial.X) p ∈
      MvPolynomial.homogeneousSubmodule (Fin m) R n := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
  nth_rw 1 [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hd_deg : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, MvPolynomial.aeval_X]
  have hprod_fin : ∏ i ∈ d.support,
      (Fin.lastCases (motive := fun _ => MvPolynomial (Fin m) R)
        (0 : MvPolynomial (Fin m) R) MvPolynomial.X i) ^ d i =
      ∏ i : Fin (m + 1), (Fin.lastCases (motive := fun _ => MvPolynomial (Fin m) R)
        (0 : MvPolynomial (Fin m) R) MvPolynomial.X i) ^ d i :=
    Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hprod_fin, Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  by_cases hlast : d (Fin.last m) = 0
  · rw [hlast, pow_zero, mul_one]
    have hsum : ∑ i : Fin m, d (Fin.castSucc i) = n := by
      have hdeg_sum : d.degree = ∑ i : Fin (m + 1), d i := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul, mul_one]
        exact Finset.sum_subset (Finset.subset_univ d.support) fun i _ hi =>
          Finsupp.notMem_support_iff.mp hi
      rw [← hd_deg, hdeg_sum, Fin.sum_univ_castSucc, hlast, add_zero]
    rw [← hsum]
    have h0 : 0 + ∑ i : Fin m, d (Fin.castSucc i) = ∑ i : Fin m, d (Fin.castSucc i) := zero_add _
    rw [← h0]
    refine MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_C _ _) ?_
    exact MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ => by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X R i).pow (d (Fin.castSucc i))
  · rw [zero_pow hlast, mul_zero, mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private lemma mvPolynomial_split_last (R : Type*) [CommRing R] (m : ℕ)
    (p : MvPolynomial (Fin (m + 1)) R) :
    ∃ q r, p = MvPolynomial.X (Fin.last m) * q + MvPolynomial.rename Fin.castSucc r := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, MvPolynomial.C c, by simp only [mul_zero, zero_add, MvPolynomial.rename_C]⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, r₁, rfl⟩ := ih₁
    obtain ⟨q₂, r₂, rfl⟩ := ih₂
    exact ⟨q₁ + q₂, r₁ + r₂, by rw [map_add]; ring⟩
  | mul_X p j ih =>
    obtain ⟨q, r, rfl⟩ := ih
    refine Fin.lastCases ?_ (fun i => ?_) j
    · refine ⟨MvPolynomial.X (Fin.last m) * q + MvPolynomial.rename Fin.castSucc r, 0, ?_⟩
      simp only [map_zero, add_zero, mul_comm]
    · refine ⟨q * MvPolynomial.X (Fin.castSucc i), r * MvPolynomial.X i, ?_⟩
      simp only [map_mul, MvPolynomial.rename_X]
      ring

private lemma mvPolynomial_killLast_ker (R : Type*) [CommRing R] (m : ℕ) :
    let killLast : MvPolynomial (Fin (m + 1)) R →ₐ[R] MvPolynomial (Fin m) R :=
      MvPolynomial.aeval (Fin.lastCases 0 MvPolynomial.X)
    LinearMap.ker killLast.toLinearMap =
      (LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin (m + 1)) R)
        (MvPolynomial (Fin (m + 1)) R) (MvPolynomial.X (Fin.last m)))).restrictScalars R ∧
      (∀ q, killLast (MvPolynomial.rename Fin.castSucc q) = q) := by
  intro killLast
  have hkl : ∀ q : MvPolynomial (Fin m) R, killLast (MvPolynomial.rename Fin.castSucc q) = q :=
    fun q => by
      induction q using MvPolynomial.induction_on with
      | C c => simp only [killLast, MvPolynomial.rename_C, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p i ih =>
        simp only [killLast, map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X,
          Fin.lastCases_castSucc] at ih ⊢
        rw [ih]
  refine ⟨?_, hkl⟩
  ext p
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  change killLast p = 0 ↔ p ∈ LinearMap.range _
  rw [LinearMap.mem_range]
  constructor
  · intro hp
    obtain ⟨q, r, rfl⟩ := mvPolynomial_split_last R m p
    have hr0 : r = 0 := by
      have hkm :
          killLast (MvPolynomial.X (Fin.last m) * q + MvPolynomial.rename Fin.castSucc r) = 0 :=
        hp
      rw [map_add, map_mul, show killLast (MvPolynomial.X (Fin.last m)) = 0 from by
        simp only [killLast, MvPolynomial.aeval_X, Fin.lastCases_last],
        zero_mul, zero_add, hkl] at hkm
      exact hkm
    refine ⟨q, ?_⟩
    change MvPolynomial.X (Fin.last m) * q = _
    rw [hr0, map_zero, add_zero]
  · rintro ⟨q, rfl⟩
    change killLast (MvPolynomial.X (Fin.last m) * q) = 0
    rw [map_mul, show killLast (MvPolynomial.X (Fin.last m)) = 0 from by
      simp only [killLast, MvPolynomial.aeval_X, Fin.lastCases_last], zero_mul]

private lemma poincareSeries_mvPolynomial_succ (R : Type*) [CommRing R] [IsArtinianRing R] (m : ℕ) :
    (1 - PowerSeries.X) * poincareSeries R (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) =
      poincareSeries R (MvPolynomial.homogeneousSubmodule (Fin m) R) := by
  let A := MvPolynomial (Fin (m + 1)) R
  let B := MvPolynomial (Fin m) R
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) :=
    MvPolynomial.gradedAlgebra
  let f : A := MvPolynomial.X (Fin.last m)
  have hf_hom : f ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R 1 :=
    MvPolynomial.isHomogeneous_X R (Fin.last m)
  have hfin : ∀ n, Module.length R (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R n) ≠ ⊤ :=
    fun n => by
      have : Module.Finite R (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R n) :=
        Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin (m + 1)) R n)
      exact Module.length_ne_top
  have hreg : IsSMulRegular A f := fun p₁ p₂ h => MvPolynomial.X_mul_cancel_left_iff.mp h
  have hker_bot : LinearMap.ker (LinearMap.lsmul A A f) = ⊥ := by
    ext p
    simp only [LinearMap.mem_ker, LinearMap.lsmul_apply, Submodule.mem_bot]
    exact ⟨fun h => hreg (by simpa only [smul_zero] using h), fun h => by rw [h, smul_zero]⟩
  have hsub_K : Subsingleton (LinearMap.ker (LinearMap.lsmul A A f)) := by
    rw [hker_bot]; exact inferInstance
  have hstep := poincareSeries_smul_exact_eq (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
    (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) hf_hom hfin
  rw [poincareSeries_eq_zero_of_subsingleton R
    (homogSubmodulePiece (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
      (LinearMap.ker (LinearMap.lsmul A A f))), mul_zero, sub_zero, pow_one] at hstep
  rw [hstep]
  let killLast : A →ₐ[R] B :=
    MvPolynomial.aeval (Fin.lastCases (0 : B) MvPolynomial.X)
  obtain ⟨hker_eq, hkill_lift⟩ := mvPolynomial_killLast_ker R m
  have hsurj : Function.Surjective killLast.toLinearMap := fun q =>
    ⟨MvPolynomial.rename Fin.castSucc q, hkill_lift q⟩
  let eqv : (A ⧸ LinearMap.range (LinearMap.lsmul A A f)) ≃ₗ[R] B :=
    (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans
      (killLast.toLinearMap.quotKerEquivOfSurjective hsurj)
  ext n
  simp only [poincareSeries_coeff]
  congr 1
  have he_map : (homogQuotPiece (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
      (LinearMap.range (LinearMap.lsmul A A f)) n).map eqv.toLinearMap =
      MvPolynomial.homogeneousSubmodule (Fin m) R n := by
    ext q
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_homogQuotPiece_iff]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact mvPolynomial_killLast_homog R m n p hp
    · intro hq
      refine ⟨Submodule.Quotient.mk (MvPolynomial.rename Fin.castSucc q),
        ⟨_, hq.rename_isHomogeneous, rfl⟩, ?_⟩
      exact hkill_lift q
  exact gradedLength_eq_of_linearEquiv
    ((eqv.submoduleMap _).trans (LinearEquiv.ofEq _ _ he_map))

theorem poincareSeries_mvPolynomial (R : Type*) [CommRing R] [IsArtinianRing R] (m : ℕ) :
    (1 - PowerSeries.X) ^ m *
        poincareSeries R (MvPolynomial.homogeneousSubmodule (Fin m) R) =
      (Polynomial.C ((Module.length R R).toNat : ℤ) : PowerSeries ℤ) := by
  induction m with
  | zero =>
    rw [pow_zero, one_mul]
    ext n
    rw [poincareSeries_coeff, Polynomial.coeff_coe, Polynomial.coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [↓reduceIte]
      have eqv : MvPolynomial.homogeneousSubmodule (Fin 0) R 0 ≃ₗ[R] R :=
        { toFun := fun p => p.val.coeff 0
          invFun := fun r => ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
          map_add' := fun a b => by
            change (a.val + b.val).coeff 0 = a.val.coeff 0 + b.val.coeff 0
            rw [AddMonoidAlgebra.coeff_add]
            rfl
          map_smul' := fun r a => AddMonoidAlgebra.coeff_smul_apply r a.val 0
          left_inv := fun ⟨p, _⟩ => Subtype.ext (MvPolynomial.eq_C_of_isEmpty p).symm
          right_inv := fun r => by simp only [MvPolynomial.coeff_C, ↓reduceIte] }
      simp only [gradedLength, eqv.length_eq]
    · have hn0 : n ≠ 0 := hn.ne'
      simp only [hn0, ↓reduceIte]
      have hsub : Subsingleton (MvPolynomial.homogeneousSubmodule (Fin 0) R n) := ⟨fun a b => by
        have ha : a.val = 0 := by
          have ha0 : a.val.IsHomogeneous 0 := by
            rw [MvPolynomial.eq_C_of_isEmpty a.val]
            exact MvPolynomial.isHomogeneous_C _ _
          by_contra hne
          exact hn0 (ha0.inj_right a.property hne).symm
        have hb : b.val = 0 := by
          have hb0 : b.val.IsHomogeneous 0 := by
            rw [MvPolynomial.eq_C_of_isEmpty b.val]
            exact MvPolynomial.isHomogeneous_C _ _
          by_contra hne
          exact hn0 (hb0.inj_right b.property hne).symm
        exact Subtype.ext (ha.trans hb.symm)⟩
      rw [gradedLength_eq_zero_of_subsingleton, Nat.cast_zero]
  | succ m ih =>
    rw [pow_succ, mul_assoc, poincareSeries_mvPolynomial_succ, ih]

private lemma length_fin_pi {R : Type*} [Ring R] :
    ∀ {N : ℕ} (F : Fin N → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)],
      Module.length R ((i : Fin N) → F i) = ∑ i : Fin N, Module.length R (F i) := by
  intro N
  induction N with
  | zero =>
    intro F _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Module.length_eq_zero
  | succ k ih =>
    intro F _ _
    let eqv : ((i : Fin (k + 1)) → F i) ≃ₗ[R] F 0 × ((i : Fin k) → F i.succ) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        map_add' := fun f g => rfl
        map_smul' := fun r f => rfl
        left_inv := fun f => funext (Fin.cases rfl fun i => rfl)
        right_inv := fun ⟨a, b⟩ => Prod.ext rfl rfl }
    let inl : F 0 →ₗ[R] F 0 × ((i : Fin k) → F i.succ) := LinearMap.inl R _ _
    let snd : (F 0 × ((i : Fin k) → F i.succ)) →ₗ[R] ((i : Fin k) → F i.succ) :=
      LinearMap.snd R _ _
    have hex : Function.Exact inl snd := by
      rw [LinearMap.exact_iff]
      ext ⟨a, b⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, inl, snd, LinearMap.snd_apply,
        LinearMap.inl_apply, Prod.ext_iff]
      exact ⟨fun hb => ⟨a, rfl, hb.symm⟩, fun ⟨x, hx1, hx2⟩ => hx2 ▸ rfl⟩
    rw [eqv.length_eq, Module.length_eq_add_of_exact inl snd LinearMap.inl_injective
      LinearMap.snd_surjective hex, ih (fun i => F i.succ), Fin.sum_univ_succ]

private lemma toNat_sum_fin_aux {ι : Type*} (s : Finset ι) (f : ι → ℕ∞)
    (hf : ∀ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i ≠ ⊤) ∧ (∑ i ∈ s, f i).toNat = ∑ i ∈ s, (f i).toNat := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ENat.toNat_zero]
    exact ⟨(WithTop.coe_zero (α := ℕ)).symm ▸ WithTop.coe_ne_top, rfl⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_ne, hs_eq⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨WithTop.add_ne_top.mpr ⟨hfa, hs_ne⟩, ?_⟩
    rw [ENat.toNat_add hfa hs_ne, hs_eq]

private lemma toNat_sum_fin {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) (hf : ∀ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toNat = ∑ i ∈ s, (f i).toNat :=
  (toNat_sum_fin_aux s f hf).2

theorem length_eq_hilbertMultiplicity_of_poleOrder_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤)
    (hzero : hilbertPoleOrder (poincareSeries R ℳ) = 0)
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ),
      (1 - PowerSeries.X) ^ s * poincareSeries R ℳ = (f : PowerSeries ℤ)) :
    (Module.length R M).toNat = hilbertMultiplicity (poincareSeries R ℳ) := by
  classical
  let P := poincareSeries R ℳ
  let g := hilbertNumerator P
  obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
  rw [show hilbertPoleOrder P = 0 from hzero, pow_zero, one_mul] at hdg
  set N : ℕ := g.natDegree + 1
  have hsub : ∀ n ≥ N, Subsingleton (ℳ n) := fun n hn => by
    have hcoeff : (gradedLength R ℳ n : ℤ) = 0 := by
      rw [← poincareSeries_coeff R ℳ n, hdg, Polynomial.coeff_coe]
      exact_mod_cast Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hn)
    have hlen0 : Module.length R (ℳ n) = 0 := by
      rcases eq_or_ne (Module.length R (ℳ n)) ⊤ with htop | hne
      · exact absurd htop (hfin n)
      · rw [← ENat.natCast_toNat hne, show (Module.length R (ℳ n)).toNat = 0 from by
          exact_mod_cast hcoeff, Nat.cast_zero]
    exact Module.length_eq_zero_iff.mp hlen0
  let eqv₁ : M ≃ₗ[R] ⨁ n : ℕ, ℳ n := DirectSum.decomposeLinearEquiv ℳ
  let eqv₂ : (⨁ n : ℕ, ℳ n) ≃ₗ[R] ((i : Fin N) → ℳ i.val) :=
    { toFun := fun x i => x i.val
      invFun := fun f => ∑ i : Fin N, DirectSum.lof R ℕ (fun n => ℳ n) i.val (f i)
      map_add' := fun x y => funext fun i => rfl
      map_smul' := fun r x => funext fun i => rfl
      left_inv := fun x => DirectSum.ext fun k => by
        rw [DirectSum.sum_apply]
        by_cases hk : k < N
        · rw [Finset.sum_eq_single ⟨k, hk⟩
            (fun i _ hik => by
              rw [DirectSum.lof_eq_of]
              exact DirectSum.of_eq_of_ne _ _ _ (fun h => hik (Fin.ext h.symm)))
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · have := hsub k (Nat.le_of_not_lt hk)
          exact Subsingleton.elim _ _
      right_inv := fun f => funext fun j => by
        dsimp only
        rw [DirectSum.sum_apply, Finset.sum_eq_single j
          (fun i _ hij => by
            rw [DirectSum.lof_eq_of]
            exact DirectSum.of_eq_of_ne _ _ _ (fun h => hij (Fin.ext h.symm)))
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same] }
  have hlenM : Module.length R M = ∑ i : Fin N, Module.length R (ℳ i.val) := by
    rw [(eqv₁.trans eqv₂).length_eq, length_fin_pi]
  have hsum : (Module.length R M).toNat = ∑ i : Fin N, gradedLength R ℳ i.val := by
    rw [hlenM, toNat_sum_fin _ _ fun i _ => hfin i.val]
    rfl
  have hev : (hilbertMultiplicity P : ℤ) = ∑ i : Fin N, (gradedLength R ℳ i.val : ℤ) := by
    rw [hilbertMultiplicity_cast_eq hrat (poincareSeries_coeff_nonneg R ℳ),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_self g.natDegree), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_pow, mul_one, ← Polynomial.coeff_coe]
    rw [← hdg, poincareSeries_coeff]
  have hsum_cast : ((Module.length R M).toNat : ℤ) = (hilbertMultiplicity P : ℤ) := by
    rw [hev, hsum, Nat.cast_sum]
  exact_mod_cast hsum_cast

/-- **Bézout's degree theorem for polynomial complete intersections**: over a field `K`, for any
homogeneous regular sequence `f_0, ..., f_{r-1}` in `K[X_0, ..., X_{m-1}]` of degrees `δ_j ≥ 1`,
`r ≤ m`, the quotient has pole order `m - r` and multiplicity `∏ j, δ_j` (and when `r = m`,
`dim_K(K[X] / (f)) = ∏ j, δ_j`). -/
theorem bezout_mvPolynomial_complete_intersection (K : Type*) [Field K] {m r : ℕ}
    (f : Fin r → MvPolynomial (Fin m) K) (δ : Fin r → ℕ) (hδ : ∀ j, 0 < δ j)
    (hf_hom : ∀ j, f j ∈ MvPolynomial.homogeneousSubmodule (Fin m) K (δ j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin m) K) (List.ofFn f)) :
    r ≤ m ∧
      hilbertPoleOrder (poincareSeries K (homogQuotPiece
        (MvPolynomial.homogeneousSubmodule (Fin m) K)
        (Ideal.ofList (List.ofFn f) • (⊤ : Submodule (MvPolynomial (Fin m) K)
          (MvPolynomial (Fin m) K))))) = m - r ∧
      hilbertMultiplicity (poincareSeries K (homogQuotPiece
        (MvPolynomial.homogeneousSubmodule (Fin m) K)
        (Ideal.ofList (List.ofFn f) • (⊤ : Submodule (MvPolynomial (Fin m) K)
          (MvPolynomial (Fin m) K))))) = ∏ j : Fin r, δ j := by
  let A := MvPolynomial (Fin m) K
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin m) K) := MvPolynomial.gradedAlgebra
  let x : Fin m → A := MvPolynomial.X
  have hx_hom : ∀ i : Fin m, x i ∈ MvPolynomial.homogeneousSubmodule (Fin m) K 1 :=
    fun i => MvPolynomial.isHomogeneous_X K i
  have hx_gen : Algebra.adjoin K (Set.range x) = ⊤ := MvPolynomial.adjoin_range_X
  have : Module.Finite A A := inferInstance
  have hbase := poincareSeries_mvPolynomial K m
  have hlenK : (Module.length K K).toNat = 1 := by
    rw [Module.length_eq_one, ENat.toNat_one]
  rw [hlenK, Nat.cast_one, map_one] at hbase
  obtain ⟨hd_base, hg_base⟩ := eq_hilbertPoleOrder_and_numerator hbase
    (Or.inr (by rw [Polynomial.eval_one]; exact one_ne_zero))
  have hm_eq :
      hilbertMultiplicity (poincareSeries K (MvPolynomial.homogeneousSubmodule (Fin m) K)) = 1 := by
    simp only [hilbertMultiplicity, hg_base, Polynomial.eval_one, Int.natAbs_one]
  have hci := hilbert_complete_intersection_bezout (MvPolynomial.homogeneousSubmodule (Fin m) K)
    (MvPolynomial.homogeneousSubmodule (Fin m) K) x hx_hom hx_gen f δ hδ hf_hom hreg
  rw [hd_base, hm_eq, mul_one] at hci
  exact ⟨hci.1, by omega, hci.2.2⟩

end BezoutDegree

/-! ### 4. Associated graded modules and the Hilbert–Samuel polynomial -/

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
  simp [coeffProd]

private lemma coeffProd_add {R : Type*} [CommRing R] {s : ℕ} (a : Fin s → R)
    (e₁ e₂ : Fin s →₀ ℕ) : coeffProd a (e₁ + e₂) = coeffProd a e₁ * coeffProd a e₂ := by
  simp only [coeffProd, FunLike.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private lemma coeffProd_mem_pow {R : Type*} [CommRing R] {q : Ideal R} {s : ℕ}
    {a : Fin s → R} (ha : ∀ i, a i ∈ q) (e : Fin s →₀ ℕ) :
    coeffProd a e ∈ q ^ e.degree := by
  classical
  rw [coeffProd, Finsupp.degree_eq_sum]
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
  simp only [monomOp, DirectSum.toModule_lof, LinearMap.coe_comp, Function.comp_apply,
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
    LinearMap.smul_apply, one_apply_eq_self, monomOp, DirectSum.toModule_lof,
    LinearMap.coe_comp, Function.comp_apply]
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
    rw [coeffProd, Finset.prod_eq_single i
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
    rw [← hsucc, hilbertSamuelFunc, ENat.natCast_toNat (hlen (n + 1))]
  have h2 : Module.length R (AssocGradedSummand R F n) =
      (gradedLength (R ⧸ q) (assocGradedPiece R F) n : ℕ∞) := by
    rw [gradedLength, gradedLength_assocGradedPiece_eq,
      ← (assocGradedSummandEquivQuot R F n).length_eq, ENat.natCast_toNat (hgr n)]
  have h3 : Module.length R (M ⧸ F.N n) = (hilbertSamuelFunc R F n : ℕ∞) := by
    rw [hilbertSamuelFunc, ENat.natCast_toNat (hlen n)]
  rw [h2, h3] at h1
  exact_mod_cast h1

private lemma length_quot_filtration_ne_top_of_top {R M : Type*} [CommRing R] [IsNoetherianRing R]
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
      simp only [χ, PowerSeries.coeff_mk, assocGradedPoincareSeries, poincareSeries_coeff]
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
    rw [hilbertSamuelFunc, Module.length_eq_zero, ENat.toNat_zero]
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
          rw [hilbertSamuelFunc, Module.length_eq_zero, ENat.toNat_zero]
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

private lemma hilbertSamuelFunc_le_of_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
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

private lemma natDegree_le_of_comp_le {P₁ P₂ : Polynomial ℚ} {k n₀ : ℕ} (hk : 1 ≤ k)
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
      · have hdeg : H.natDegree = d'' := by
          rw [hsum, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rw [hd', hd'']; exact hlt), hd'']
        rw [hd] at hdeg; exact ⟨by omega, fun h => by omega⟩
      · have hc' : H'.coeff d' = (e' : ℚ) / (d'.factorial : ℚ) := by
          nth_rw 1 [← hd']
          rw [← Polynomial.leadingCoeff, hlc']
        have hd''eq : H''.natDegree = d' := hd''.trans heq.symm
        have hc'' : H''.coeff d' = (e'' : ℚ) / (d'.factorial : ℚ) := by
          nth_rw 1 [← hd''eq]
          rw [← Polynomial.leadingCoeff, hlc'', heq]
        have hne0 : (H'.coeff d' + H''.coeff d') ≠ 0 := by
          have hc'_pos : H'.coeff d' = H'.leadingCoeff := by
            nth_rw 1 [← hd']; rw [← Polynomial.leadingCoeff]
          have hc''_pos : H''.coeff d' = H''.leadingCoeff := by
            nth_rw 1 [← hd''eq]; rw [← Polynomial.leadingCoeff]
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
      · have hdeg : H.natDegree = d' := by
          rw [hsum, Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rw [hd', hd'']; exact hgt), hd']
        rw [hd] at hdeg; exact ⟨by omega, fun h => by omega⟩

private lemma stable_comap_of_injective {R M' M : Type*} [CommRing R] [IsNoetherianRing R]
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

private lemma hilbertSamuelFunc_add_of_exact {R M' M M'' : Type*} [CommRing R] [IsNoetherianRing R]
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

private lemma quot_isMaximal_of_comap {R : Type*} [CommRing R] {q : Ideal R}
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

/-! ### §5 Krull–Chevalley–Samuel dimension theorem -/

section KrullDimensionTheorem

private lemma isArtinianRing_quot_maximal {R : Type*} [CommRing R] [IsNoetherianRing R]
    (m : Ideal R) [hm : m.IsMaximal] : IsArtinianRing (R ⧸ m) := by
  have hle0 : Ring.KrullDimLE 0 (R ⧸ m) := Ring.KrullDimLE.mk₀ fun P hP => by
    have hne : P.comap (Ideal.Quotient.mk m) ≠ ⊤ := fun htop =>
      hP.ne_top ((Ideal.eq_top_iff_one P).mpr
        ((map_one (Ideal.Quotient.mk m)) ▸ Ideal.mem_comap.mp (htop ▸ Submodule.mem_top)))
    have hle : m ≤ P.comap (Ideal.Quotient.mk m) := fun x hx => by
      change Ideal.Quotient.mk m x ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact P.zero_mem
    have hcomp : P.comap (Ideal.Quotient.mk m) = m := (hm.eq_of_le hne hle).symm
    have hmax' : (P.comap (Ideal.Quotient.mk m)).IsMaximal := by rw [hcomp]; exact hm
    exact quot_isMaximal_of_comap hP hmax'
  have : IsNoetherianRing (R ⧸ m) := Ideal.Quotient.isNoetherianRing m
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

private lemma isSMulRegular_pow_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {x : R} (hx : IsSMulRegular M x) {m : M} : ∀ k : ℕ, x ^ k • m = 0 → m = 0
  | 0, h => by simpa only [pow_zero, one_smul] using h
  | k + 1, h => by
    rw [pow_succ', mul_smul] at h
    exact isSMulRegular_pow_eq_zero hx k (hx (h.trans (smul_zero x).symm))

private lemma samuelDim_pos_of_nonZeroDivisor {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    {q : Ideal R} [IsArtinianRing (R ⧸ q)] (hq_jac : q ≤ Ring.jacobson R)
    {x : R} (hxq : x ∈ q) (hxreg : IsSMulRegular M x) :
    1 ≤ samuelDim R (q.stableFiltration (⊤ : Submodule R M)) := by
  let F := q.stableFiltration (⊤ : Submodule R M)
  let P := assocGradedPoincareSeries R F
  have hrat := (assocGraded_poincareSeries_rational F (q.stableFiltration_stable ⊤)).2
  have hfin := (assocGraded_poincareSeries_rational F (q.stableFiltration_stable ⊤)).1
  by_contra hlt
  change ¬1 ≤ hilbertPoleOrder P at hlt
  have hd0 : hilbertPoleOrder P = 0 := by omega
  have hspec := (hilbertPoleOrder_spec hrat).1
  rw [hd0, pow_zero, one_mul] at hspec
  let N : ℕ := (hilbertNumerator P).natDegree + 1
  have hcoeff : (gradedLength (R ⧸ q) (assocGradedPiece R F) N : ℤ) = 0 := by
    rw [← poincareSeries_coeff (R ⧸ q) (assocGradedPiece R F) N]
    change (assocGradedPoincareSeries R F).coeff N = 0
    rw [hspec, Polynomial.coeff_coe]
    exact_mod_cast Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  have hgr_ne : Module.length (R ⧸ q) (assocGradedPiece R F N) ≠ ⊤ := by
    rw [← (assocGradedPieceEquivSummand R F N).length_eq,
      ← Module.length_eq_of_surjective (R := R ⧸ q) (S := R) Ideal.Quotient.mk_surjective]
    exact hfin N
  have hlen0 : Module.length R (AssocGradedSummand R F N) = 0 := by
    rw [Module.length_eq_of_surjective (R := R ⧸ q) (S := R) Ideal.Quotient.mk_surjective,
      (assocGradedPieceEquivSummand R F N).length_eq, ← ENat.natCast_toNat hgr_ne]
    change ((gradedLength (R ⧸ q) (assocGradedPiece R F) N : ℕ) : ℕ∞) = 0
    rw [show gradedLength (R ⧸ q) (assocGradedPiece R F) N = 0 from by exact_mod_cast hcoeff,
      Nat.cast_zero]
  have hsub : Subsingleton (AssocGradedSummand R F N) := Module.length_eq_zero_iff.mp hlen0
  have hqle : F.N N ≤ q • F.N N := by
    have hq_eq : F.N (N + 1) = q • F.N N := by
      simp only [F, Ideal.stableFiltration_N, pow_succ', mul_smul]
    have hsub' : Subsingleton ((F.N N) ⧸ (F.N (N + 1)).comap (F.N N).subtype) :=
      (assocGradedSummandEquivQuot R F N).symm.injective.subsingleton
    have htop : (F.N (N + 1)).comap (F.N N).subtype = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp hsub'
    intro v hv
    have hmem : (⟨v, hv⟩ : F.N N) ∈ (F.N (N + 1)).comap (F.N N).subtype :=
      htop ▸ Submodule.mem_top
    exact hq_eq ▸ hmem
  have hbot : F.N N = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson q (F.N N) (IsNoetherian.noetherian _) hqle hq_jac
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hxm : x ^ N • m = 0 := by
    have hmem : x ^ N • m ∈ F.N N := by
      change x ^ N • m ∈ q ^ N • (⊤ : Submodule R M)
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hxq N) Submodule.mem_top
    rwa [hbot, Submodule.mem_bot] at hmem
  exact hm (isSMulRegular_pow_eq_zero hxreg N hxm)

private lemma poly_comp_sum {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (q : Polynomial ℚ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.zero_comp]
  | @insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]

private lemma poly_finset_sum_coeff {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma coeff_X_add_one_pow_sub (i k : ℕ) :
    ((Polynomial.X + 1 : Polynomial ℚ) ^ i - Polynomial.X ^ i).coeff k =
      if k < i then (i.choose k : ℚ) else 0 := by
  rw [Polynomial.coeff_sub, add_pow, poly_finset_sum_coeff]
  have hterm : ∑ m ∈ Finset.range (i + 1),
      ((Polynomial.X : Polynomial ℚ) ^ m * 1 ^ (i - m) * (i.choose m : Polynomial ℚ)).coeff k =
      if k ∈ Finset.range (i + 1) then (i.choose k : ℚ) else 0 := by
    have h1 : ∀ m ∈ Finset.range (i + 1),
        ((Polynomial.X : Polynomial ℚ) ^ m * 1 ^ (i - m) *
          (i.choose m : Polynomial ℚ)).coeff k =
          if k = m then (i.choose m : ℚ) else 0 := fun m _ => by
      have hc : (i.choose m : Polynomial ℚ) = Polynomial.C (i.choose m : ℚ) := by simp
      rw [one_pow, mul_one, mul_comm, hc, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
  rw [hterm, Polynomial.coeff_X_pow]
  by_cases hlt : k < i
  · have hmem : k ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by omega)
    simp [hlt, hmem, hlt.ne]
  · by_cases heq : k = i
    · have hmem : k ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by omega)
      simp [heq]
    · have hnmem : k ∉ Finset.range (i + 1) := by rw [Finset.mem_range]; omega
      simp [hlt, heq, hnmem]

private lemma poly_shift_sub_coeff_pred {P : Polynomial ℚ} (hd : 1 ≤ P.natDegree) :
    (P.comp (Polynomial.X + 1) - P).coeff (P.natDegree - 1) =
      (P.natDegree : ℚ) * P.leadingCoeff := by
  let d := P.natDegree
  have hsum : P.comp (Polynomial.X + 1) - P =
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C (P.coeff i) * ((Polynomial.X + 1) ^ i - Polynomial.X ^ i) := by
    nth_rw 1 2 [P.as_sum_range_C_mul_X_pow]
    rw [poly_comp_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
  rw [hsum, poly_finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, coeff_X_add_one_pow_sub]
  rw [Finset.sum_eq_single d]
  · have hch : d.choose (d - 1) = d := by
      have : d = (d - 1) + 1 := by omega
      nth_rw 1 [this]
      rw [Nat.choose_succ_self_right]
      omega
    have hlt : P.natDegree - 1 < d := by dsimp only [d]; omega
    have hite : (if P.natDegree - 1 < d then (d.choose (P.natDegree - 1) : ℚ) else 0) =
        (d.choose (P.natDegree - 1) : ℚ) := by
      split_ifs
      rfl
    rw [hite, mul_comm (P.coeff d), hch, Polynomial.leadingCoeff]
  · intro i hi _
    rw [Finset.mem_range] at hi
    have hn : ¬ P.natDegree - 1 < i := by dsimp only [d] at *; omega
    have hite : (if P.natDegree - 1 < i then (i.choose (P.natDegree - 1) : ℚ) else 0) = 0 := by
      split_ifs
      rfl
    rw [hite, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

private lemma natDegree_sub_le_pred_of_eq {P₁ P₂ : Polynomial ℚ} {d : ℕ}
    (hd : 1 ≤ d) (hd₁ : P₁.natDegree = d) (hd₂ : P₂.natDegree = d)
    (hlc : P₁.leadingCoeff = P₂.leadingCoeff) :
    (P₁ - P₂).natDegree ≤ d - 1 := by
  rcases eq_or_ne (P₁ - P₂) 0 with h0 | hne
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · by_contra hgt
    push Not at hgt
    have hk : d ≤ (P₁ - P₂).natDegree := by omega
    have hc1 : P₁.coeff d = P₁.leadingCoeff := by rw [← hd₁, Polynomial.leadingCoeff]
    have hc2 : P₂.coeff d = P₂.leadingCoeff := by rw [← hd₂, Polynomial.leadingCoeff]
    have hcoeff : (P₁ - P₂).coeff (P₁ - P₂).natDegree = 0 := by
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le hk with heq | hlt
      · rw [← heq, hc1, hc2, hlc, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd₁ ▸ hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hd₂ ▸ hlt), sub_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, hcoeff])

private lemma samuelMultiplicity_pos_of_dim_pos {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    (F : q.Filtration M) (hF : F.Stable) (hd : 1 ≤ samuelDim R F) :
    0 < samuelMultiplicity R F := by
  have hrat := (assocGraded_poincareSeries_rational F hF).2
  have hnonneg := poincareSeries_coeff_nonneg (R ⧸ q) (assocGradedPiece R F)
  have he_cast := hilbertMultiplicity_cast_eq hrat hnonneg
  have hpos := hilbertNumerator_eval_one_pos_of_poleOrder_pos hrat hnonneg hd
  change 0 < (hilbertNumerator (assocGradedPoincareSeries R F)).eval 1 at hpos
  change 0 < hilbertMultiplicity (assocGradedPoincareSeries R F)
  omega

private lemma samuelDim_quot_nonZeroDivisor_ge {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {q : Ideal R} [IsArtinianRing (R ⧸ q)]
    {x : R} (hxq : x ∈ q) {G : q.Filtration M}
    (hG_eq : ∀ n,
      G.N n = ((q.stableFiltration (⊤ : Submodule R M)).N n).comap (LinearMap.lsmul R M x))
    (hG0 : G.N 0 = ⊤) (hG_st : G.Stable)
    (hfinF : ∀ n, Module.length R (M ⧸ (q.stableFiltration (⊤ : Submodule R M)).N n) ≠ ⊤)
    (hd_pos : 1 ≤ samuelDim R (q.stableFiltration (⊤ : Submodule R M)))
    {NF NQ : ℕ}
    (hNF : ∀ n ≥ NF,
      (hilbertSamuelFunc R (q.stableFiltration (⊤ : Submodule R M)) n : ℚ) =
        (hilbertSamuelPoly R (q.stableFiltration (⊤ : Submodule R M))).eval (n : ℚ))
    (hNQ : ∀ n ≥ NQ,
      (hilbertSamuelFunc R (q.stableFiltration
          (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x)))) n : ℚ) =
        (hilbertSamuelPoly R (q.stableFiltration
          (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x))))).eval (n : ℚ))
    (hdegF : (hilbertSamuelPoly R (q.stableFiltration (⊤ : Submodule R M))).natDegree =
      samuelDim R (q.stableFiltration (⊤ : Submodule R M)))
    (hlcF : (hilbertSamuelPoly R (q.stableFiltration (⊤ : Submodule R M))).leadingCoeff =
      (samuelMultiplicity R (q.stableFiltration (⊤ : Submodule R M)) : ℚ) /
        (((samuelDim R (q.stableFiltration (⊤ : Submodule R M))).factorial : ℕ) : ℚ))
    (hdegQ : (hilbertSamuelPoly R (q.stableFiltration
        (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x))))).natDegree =
      samuelDim R (q.stableFiltration
        (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x))))) :
    samuelDim R (q.stableFiltration (⊤ : Submodule R M)) - 1 ≤
      samuelDim R (q.stableFiltration
        (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x)))) := by
  let f := LinearMap.lsmul R M x
  let Q := M ⧸ LinearMap.range f
  let F := q.stableFiltration (⊤ : Submodule R M)
  let F_Q := q.stableFiltration (⊤ : Submodule R Q)
  have : Module.Finite R Q := Module.Finite.quotient R (LinearMap.range f)
  let D := (hilbertSamuelPoly R F).comp (Polynomial.X + 1) - hilbertSamuelPoly R F
  have hD_nn : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ D.eval (n : ℚ) ∧
      D.eval (n : ℚ) ≤ (hilbertSamuelPoly R F_Q).eval ((1 * n + 1 : ℕ) : ℚ) := by
    refine ⟨max NF NQ, fun n hn => ?_⟩
    have hF1 : NF ≤ n + 1 := le_trans ((le_max_left _ _).trans hn) (Nat.le_succ n)
    have hQ1 : NQ ≤ n + 1 := le_trans ((le_max_right _ _).trans hn) (Nat.le_succ n)
    have h_diff_fun : hilbertSamuelFunc R F n ≤ hilbertSamuelFunc R F (n + 1) :=
      hilbertSamuelFunc_le_of_le F F (F.mono n) (hfinF (n + 1))
    have hle_FG : F.N n ≤ G.N (n + 1) := fun m hm => by
      rw [hG_eq (n + 1), Submodule.mem_comap]
      exact F.smul_le n (Submodule.smul_mem_smul hxq hm)
    have h_G_le : hilbertSamuelFunc R G (n + 1) ≤ hilbertSamuelFunc R F n :=
      hilbertSamuelFunc_le_of_le F G hle_FG (hfinF n)
    have hadd := hilbertSamuelFunc_add_of_exact f (Submodule.mkQ (LinearMap.range f)) G hG_eq
      (Submodule.mkQ_surjective _) (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) hG_st hG0 (n + 1)
    change hilbertSamuelFunc R F (n + 1) =
      hilbertSamuelFunc R G (n + 1) + hilbertSamuelFunc R F_Q (n + 1) at hadd
    simp only [D, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, one_mul]
    dsimp only [F, F_Q, Q, f]
    rw [← hNF n ((le_max_left _ _).trans hn),
      show (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) by push_cast; rfl,
      ← hNF (n + 1) hF1, ← hNQ (n + 1) hQ1]
    exact ⟨by exact_mod_cast Int.sub_nonneg.mpr (Int.ofNat_le.mpr h_diff_fun),
      by exact_mod_cast show (hilbertSamuelFunc R F (n + 1) : ℤ) - hilbertSamuelFunc R F n ≤
        hilbertSamuelFunc R F_Q (n + 1) by omega⟩
  have hmult_pos := samuelMultiplicity_pos_of_dim_pos F (q.stableFiltration_stable ⊤) hd_pos
  have hD_coeff : D.coeff (samuelDim R F - 1) ≠ 0 := by
    have h1 := poly_shift_sub_coeff_pred (hdegF.symm ▸ hd_pos)
    rw [hdegF, hlcF] at h1
    change D.coeff (samuelDim R F - 1) = _ at h1
    rw [h1]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (div_ne_zero
      (Nat.cast_ne_zero.mpr hmult_pos.ne') (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hD_ne0 : D ≠ 0 := fun h0 => hD_coeff (by rw [h0, Polynomial.coeff_zero])
  have hD_deg := natDegree_le_of_comp_le le_rfl
    ⟨hD_nn.choose, fun n hn => (hD_nn.choose_spec n hn).2⟩
    hD_ne0 ⟨hD_nn.choose, fun n hn => (hD_nn.choose_spec n hn).1⟩
  rw [← hdegQ]
  exact (Polynomial.le_natDegree_of_ne_zero hD_coeff).trans hD_deg

/-- **Dimension reduction modulo a regular element** (Atiyah–Macdonald 1969; Matsumura 1986):
if `x ∈ q` is a non-zero-divisor on `M ≠ 0` and `q ⊆ J(R)`, then
`d(M / xM) + 1 = d(M)`. -/
theorem samuelDim_quot_nonZeroDivisor_eq {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    {q : Ideal R} [IsArtinianRing (R ⧸ q)] (hq_jac : q ≤ Ring.jacobson R)
    {x : R} (hxq : x ∈ q) (hxreg : IsSMulRegular M x) :
    samuelDim R (q.stableFiltration
        (⊤ : Submodule R (M ⧸ LinearMap.range (LinearMap.lsmul R M x)))) + 1 =
      samuelDim R (q.stableFiltration (⊤ : Submodule R M)) := by
  let f := LinearMap.lsmul R M x
  let Q := M ⧸ LinearMap.range f
  let F := q.stableFiltration (⊤ : Submodule R M)
  let F_Q := q.stableFiltration (⊤ : Submodule R Q)
  have : Module.Finite R Q := Module.Finite.quotient R (LinearMap.range f)
  obtain ⟨G, hG_eq, hG0, hG_st⟩ := stable_comap_of_injective q f hxreg
  have hfinF := (length_quot_filtration_ne_top_of_top F (q.stableFiltration_stable ⊤)
    (by simp [F])).1
  have hfinG := (length_quot_filtration_ne_top_of_top G hG_st hG0).1
  have hfinQ := (length_quot_filtration_ne_top_of_top F_Q (q.stableFiltration_stable ⊤)
    (by simp [F_Q])).1
  obtain ⟨NF, hNF⟩ := hilbertSamuel_polynomial_eval_eq F (q.stableFiltration_stable ⊤) (hfinF 0)
  obtain ⟨NG, hNG⟩ := hilbertSamuel_polynomial_eval_eq G hG_st (hfinG 0)
  obtain ⟨NQ, hNQ⟩ := hilbertSamuel_polynomial_eval_eq F_Q (q.stableFiltration_stable ⊤) (hfinQ 0)
  have hpoly : hilbertSamuelPoly R F = hilbertSamuelPoly R G + hilbertSamuelPoly R F_Q := by
    refine poly_eq_of_eventually_eval_eq ⟨max NF (max NG NQ), fun n hn => ?_⟩
    rw [Polynomial.eval_add, ← hNF n ((le_max_left _ _).trans hn),
      ← hNG n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)),
      ← hNQ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))]
    have hfun := hilbertSamuelFunc_add_of_exact f (Submodule.mkQ (LinearMap.range f)) G hG_eq
      (Submodule.mkQ_surjective _) (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) hG_st hG0 n
    exact_mod_cast hfun
  have hind := hilbertSamuel_filtration_independence G F hG_st (q.stableFiltration_stable ⊤)
    hG0 (by simp [F])
  have hdlF := hilbertSamuel_polynomial_natDegree_and_leadingCoeff F
    (q.stableFiltration_stable ⊤) (Or.inr (by simp [F]))
  have hdlG := hilbertSamuel_polynomial_natDegree_and_leadingCoeff G hG_st (Or.inr hG0)
  have hdlQ := hilbertSamuel_polynomial_natDegree_and_leadingCoeff F_Q
    (q.stableFiltration_stable ⊤) (Or.inr (by simp [F_Q]))
  have hd_pos : 1 ≤ samuelDim R F := samuelDim_pos_of_nonZeroDivisor hq_jac hxq hxreg
  have hle_ub : samuelDim R F_Q ≤ samuelDim R F - 1 := by
    rw [← hdlQ.1, show hilbertSamuelPoly R F_Q = hilbertSamuelPoly R F - hilbertSamuelPoly R G from
      eq_sub_of_add_eq' hpoly.symm]
    exact natDegree_sub_le_pred_of_eq hd_pos hdlF.1 (hdlG.1.trans hind.1)
      (hdlF.2.trans (by rw [← hind.1, ← hind.2, hdlG.2]))
  have hge_lb := samuelDim_quot_nonZeroDivisor_ge hxq hG_eq hG0 hG_st hfinF hd_pos hNF hNQ
    hdlF.1 hdlF.2 hdlQ.1
  dsimp only [F, F_Q, Q, f] at hle_ub hd_pos hge_lb
  omega

private lemma isSMulRegular_quot_of_prime {R : Type*} [CommRing R] (p : Ideal R) [hp : p.IsPrime]
    {x : R} (hx : x ∉ p) : IsSMulRegular (R ⧸ p) x := by
  intro y₁ y₂ hy
  rw [← sub_eq_zero, ← smul_sub] at hy
  rw [← sub_eq_zero]
  induction y₁ using Submodule.Quotient.induction_on with | _ r₁ =>
  induction y₂ using Submodule.Quotient.induction_on with | _ r₂ =>
  change Submodule.Quotient.mk (x * (r₁ - r₂)) = (0 : R ⧸ p) at hy
  rw [Submodule.Quotient.mk_eq_zero] at hy
  exact (Submodule.Quotient.mk_eq_zero p).mpr ((hp.mem_or_mem hy).resolve_left hx)

private lemma ltSeries_length_le_samuelDim (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] :
    ∀ (n : ℕ) (l : LTSeries (PrimeSpectrum R)),
      l.length = n → l.last.asIdeal = IsLocalRing.maximalIdeal R →
      n ≤ samuelDim R ((IsLocalRing.maximalIdeal R).stableFiltration
        (⊤ : Submodule R (R ⧸ (l 0).asIdeal)))
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, l, hlen, hlast => by
    let m := IsLocalRing.maximalIdeal R
    let p₀ := (l 0).asIdeal
    let i₁ : Fin (l.length + 1) := ⟨1, by omega⟩
    let p₁ := (l i₁).asIdeal
    have hp₀_prime : p₀.IsPrime := (l 0).isPrime
    have h01 : p₀ < p₁ := l.step ⟨0, by omega⟩
    obtain ⟨x, hxp₁, hxnp₀⟩ := not_le_iff_exists_mem_notMem.mp h01.not_ge
    have hp₁m : p₁ ≤ m := by
      have hle : l i₁ ≤ l.last := (l.rel_or_eq_of_le (Fin.le_last i₁)).elim (·.le) le_of_eq
      change p₁ ≤ l.last.asIdeal at hle
      rwa [hlast] at hle
    have hxm : x ∈ m := hp₁m hxp₁
    have hreg : IsSMulRegular (R ⧸ p₀) x := isSMulRegular_quot_of_prime p₀ hxnp₀
    have hnontriv : Nontrivial (R ⧸ p₀) := ⟨⟨1, 0, fun h => hp₀_prime.ne_top
      ((Ideal.eq_top_iff_one p₀).mpr ((Submodule.Quotient.mk_eq_zero p₀).mp h))⟩⟩
    have : Module.Finite R (R ⧸ p₀) :=
      Module.Finite.of_surjective (Submodule.mkQ p₀) (Submodule.mkQ_surjective p₀)
    have : IsArtinianRing (R ⧸ m) := isArtinianRing_quot_maximal m
    have hjac : m ≤ Ring.jacobson R := (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    have hdrop := samuelDim_quot_nonZeroDivisor_eq (R := R) (M := R ⧸ p₀) hjac hxm hreg
    let g₀ : (R ⧸ p₀) →ₗ[R] (R ⧸ p₁) := Submodule.factor h01.le
    have hker : LinearMap.range (LinearMap.lsmul R (R ⧸ p₀) x) ≤ LinearMap.ker g₀ := by
      rintro _ ⟨y, rfl⟩
      induction y using Submodule.Quotient.induction_on with | _ r =>
      change Submodule.Quotient.mk (x * r) = (0 : R ⧸ p₁)
      exact (Submodule.Quotient.mk_eq_zero p₁).mpr (p₁.mul_mem_right r hxp₁)
    let g := Submodule.liftQ _ g₀ hker
    have hgsurj : Function.Surjective g := fun y => by
      obtain ⟨z, rfl⟩ := Submodule.factor_surjective h01.le y
      exact ⟨Submodule.Quotient.mk z, rfl⟩
    have : Module.Finite R ((R ⧸ p₀) ⧸ LinearMap.range (LinearMap.lsmul R (R ⧸ p₀) x)) :=
      Module.Finite.quotient R _
    have : Module.Finite R (R ⧸ p₁) :=
      Module.Finite.of_surjective (Submodule.mkQ p₁) (Submodule.mkQ_surjective p₁)
    have hsurj_le := samuelDim_le_of_surjective (q := m) g hgsurj
    let l' : LTSeries (PrimeSpectrum R) :=
      { length := n
        toFun := fun i => l ⟨i.val + 1, by omega⟩
        step := fun i => l.step ⟨i.val + 1, by omega⟩ }
    have hl'last : l'.last.asIdeal = m := by
      change (l ⟨n + 1, by omega⟩).asIdeal = m
      dsimp only [m]; rw [← hlast]; congr 2; ext; simp [hlen]
    have hih := ltSeries_length_le_samuelDim R n l' rfl hl'last
    change n ≤ samuelDim R (m.stableFiltration (⊤ : Submodule R (R ⧸ p₁))) at hih
    exact (Nat.succ_le_succ (hih.trans hsurj_le)).trans hdrop.le

/-- **Krull–Chevalley–Samuel dimension theorem** (Atiyah–Macdonald 1969; Matsumura 1986):
for any Noetherian local ring `(R, 𝔪)`,
the Hilbert–Samuel dimension `d(R)` of its `𝔪`-adic filtration, the height `ht(𝔪)`, the Krull
dimension `dim(R)`, and Chevalley–Samuel's parameter count `δ(R)` (minimal number of generators of
an `𝔪`-primary ideal) all coincide. -/
theorem krull_chevalley_samuel_dimension_theorem (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] :
    let m := IsLocalRing.maximalIdeal R
    (samuelDim R (m.stableFiltration (⊤ : Submodule R R)) : ℕ∞) = m.height ∧
      (m.height : WithBot ℕ∞) = ringKrullDim R ∧
      (samuelDim R (m.stableFiltration (⊤ : Submodule R R)) : ℕ∞) =
        sInf {n : ℕ∞ | ∃ (s : ℕ) (a : Fin s → R),
          n = (s : ℕ∞) ∧ (Ideal.span (Set.range a)).radical = m} := by
  let m := IsLocalRing.maximalIdeal R
  let S : Set ℕ∞ := {n : ℕ∞ | ∃ (s : ℕ) (a : Fin s → R),
    n = (s : ℕ∞) ∧ (Ideal.span (Set.range a)).radical = m}
  have hm_max : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  have : IsArtinianRing (R ⧸ m) := isArtinianRing_quot_maximal m
  have hd_le_delta : (samuelDim R (m.stableFiltration (⊤ : Submodule R R)) : ℕ∞) ≤ sInf S := by
    refine le_sInf fun n ⟨s, a, hn, hq⟩ => ?_
    let q := Ideal.span (Set.range a)
    have hrad : m.radical ≤ q.radical := by rw [hm_max.isPrime.radical, hq]
    have : IsArtinianRing (R ⧸ q) := isArtinianRing_quot_of_le_radical hrad
    have hdim_eq := samuelDim_eq_of_radical_eq (M := R) (hq.trans hm_max.isPrime.radical.symm)
    have hserre := (assocGraded_serre_of_span (q.stableFiltration (⊤ : Submodule R R))
      (q.stableFiltration_stable ⊤) a rfl).2.2
    rw [hn, ← hdim_eq]
    exact_mod_cast hserre
  have hdelta_le_ht : sInf S ≤ m.height := by
    have : m.IsPrime := hm_max.isPrime
    obtain ⟨T, hm_min, hT_card⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing m
    let e : T ≃ Fin T.card := Finset.equivFin T
    let a : Fin T.card → R := fun i => (e.symm i).val
    have hrange : Set.range a = (T : Set R) := by
      ext x; simp only [Set.mem_range, Finset.mem_coe, a]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).property, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
    have hmin_eq : (Ideal.span (T : Set R)).minimalPrimes = {m} := by
      ext p
      refine ⟨fun hp => ?_, fun hp => hp ▸ hm_min⟩
      have : p.IsPrime := hp.isPrime
      exact le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime p)
        (hm_min.2 ⟨hp.isPrime, hp.le⟩ (IsLocalRing.le_maximalIdeal_of_isPrime p))
    have hrad : (Ideal.span (Set.range a)).radical = m := by
      rw [hrange, ← Ideal.sInf_minimalPrimes, hmin_eq, sInf_singleton]
    exact (sInf_le (s := S) (a := (T.card : ℕ∞)) ⟨T.card, a, rfl, hrad⟩).trans hT_card.le
  have hht_le_d : m.height ≤ (samuelDim R (m.stableFiltration (⊤ : Submodule R R)) : ℕ∞) := by
    have : m.IsPrime := hm_max.isPrime
    obtain ⟨l, hl_last, hl_len⟩ := Ideal.exists_ltSeries_length_eq_height m
    have hlen := ltSeries_length_le_samuelDim R l.length l rfl
      (by rw [hl_last])
    have : Module.Finite R (R ⧸ (l 0).asIdeal) :=
      Module.Finite.of_surjective (Submodule.mkQ (l 0).asIdeal) (Submodule.mkQ_surjective _)
    have hsurj := samuelDim_le_of_surjective (q := m) (Submodule.mkQ (l 0).asIdeal)
      (Submodule.mkQ_surjective _)
    rw [← hl_len]
    exact_mod_cast hlen.trans hsurj
  exact ⟨le_antisymm (hd_le_delta.trans hdelta_le_ht) hht_le_d,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    le_antisymm hd_le_delta (hdelta_le_ht.trans hht_le_d)⟩

end KrullDimensionTheorem

section Witnesses

private example :
    hilbertPoleOrder (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) = 0 ∧
      hilbertMultiplicity (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) = 1 ∧
      gradedHilbertPoly (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) = 0 := by
  have h : poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ) =
      (Polynomial.C (1 : ℤ) : PowerSeries ℤ) := by
    have h0 := poincareSeries_mvPolynomial ℚ 0
    rw [pow_zero, one_mul, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one,
      ENat.toNat_one, Int.ofNat_one] at h0
    exact h0
  have hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s *
      poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ) = (f : PowerSeries ℤ) :=
    ⟨0, Polynomial.C 1, by simpa only [pow_zero, one_mul] using h⟩
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator (d := 0) (g := Polynomial.C 1)
    (by simpa only [pow_zero, one_mul] using h) (Or.inl rfl)
  have hmult : (hilbertMultiplicity
      (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) : ℤ) = 1 := by
    rw [hilbertMultiplicity_cast_eq hrat (poincareSeries_coeff_nonneg ℚ _), hg, Polynomial.eval_C]
  exact ⟨hd, by exact_mod_cast hmult, gradedHilbertPoly_eq_zero_of_poleOrder_zero hd⟩

private example :
    hilbertPoleOrder (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) = 2 ∧
      hilbertMultiplicity (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) = 1 := by
  have h : (1 - PowerSeries.X) ^ 2 *
      poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) =
      (Polynomial.C (1 : ℤ) : PowerSeries ℤ) := by
    have h0 := poincareSeries_mvPolynomial ℚ 2
    rw [Module.length_eq_finrank, Module.finrank_self, Nat.cast_one,
      ENat.toNat_one, Int.ofNat_one] at h0
    exact h0
  have hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s *
      poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) = (f : PowerSeries ℤ) :=
    ⟨2, Polynomial.C 1, h⟩
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator h (by simp)
  have hmult : (hilbertMultiplicity
      (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) : ℤ) = 1 := by
    rw [hilbertMultiplicity_cast_eq hrat (poincareSeries_coeff_nonneg ℚ _), hg, Polynomial.eval_C]
  exact ⟨hd, by exact_mod_cast hmult⟩

private example :
    hilbertPoleOrder (poincareSeries ℚ (homogQuotPiece
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)
        (LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 3))))) = 0 ∧
      hilbertMultiplicity (poincareSeries ℚ (homogQuotPiece
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)
        (LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 3))))) = 3 := by
  let A := MvPolynomial (Fin 1) ℚ
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) ℚ
  let f : A := MvPolynomial.X 0 ^ 3
  let : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  have hf_hom : f ∈ 𝒜 3 := by
    dsimp only [𝒜]
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa only [f, one_mul] using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 1)).pow 3
  have hreg : IsSMulRegular A f := fun a b hab =>
    mul_left_cancel₀ (pow_ne_zero 3 (MvPolynomial.X_ne_zero (0 : Fin 1))) hab
  obtain ⟨_, hbez_d, hbez_e⟩ := hilbert_hypersurface_section_bezout 𝒜 𝒜
    (fun i => MvPolynomial.X i) (fun i => MvPolynomial.isHomogeneous_X ℚ i)
    MvPolynomial.adjoin_range_X (by omega) hf_hom hreg
  have hp : (1 - PowerSeries.X) * poincareSeries ℚ 𝒜 = (Polynomial.C (1 : ℤ) : PowerSeries ℤ) := by
    have hp0 := poincareSeries_mvPolynomial ℚ 1
    rw [pow_one, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one,
      ENat.toNat_one, Int.ofNat_one] at hp0
    exact hp0
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator (d := 1) (g := Polynomial.C 1)
    (by simpa only [pow_one] using hp) (by simp)
  have he : hilbertMultiplicity (poincareSeries ℚ 𝒜) = 1 := by
    have hcast : (hilbertMultiplicity (poincareSeries ℚ 𝒜) : ℤ) = 1 := by
      rw [hilbertMultiplicity_cast_eq ⟨1, Polynomial.C 1, by simpa only [pow_one] using hp⟩
        (poincareSeries_coeff_nonneg ℚ 𝒜), hg, Polynomial.eval_C]
    exact_mod_cast hcast
  exact ⟨hbez_d.trans (by rw [hd]), hbez_e.trans (by rw [he, mul_one])⟩

private example :
    (samuelDim ℚ ((IsLocalRing.maximalIdeal ℚ).stableFiltration (⊤ : Submodule ℚ ℚ)) : ℕ∞) = 0 ∧
      ringKrullDim ℚ = 0 := by
  obtain ⟨h1, h2, _⟩ := krull_chevalley_samuel_dimension_theorem ℚ
  have hht : (IsLocalRing.maximalIdeal ℚ).height = 0 := by
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.height_bot]
  exact ⟨h1.trans hht, h2.symm.trans (by rw [hht]; rfl)⟩

end Witnesses

end Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel
