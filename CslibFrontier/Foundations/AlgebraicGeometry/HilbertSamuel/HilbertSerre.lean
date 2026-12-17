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
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.GradedAlgebra.FiniteType
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Graded Poincaré Series, Homogeneous Quotients, and the Hilbert–Serre Theorem

Pure-algebraic development (`assert_not_exists Real`, `assert_not_exists Complex`) of graded
module lengths, formal Poincaré series in `ℤ⟦X⟧`, induced canonical `ℕ`-gradings on homogeneous
submodules and quotients, finite-length homogeneous pieces over Artinian base rings, and the
Hilbert–Serre rationality theorem.

## Main definitions

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedLength`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.poincareSeries`: degree-`n` `R`-length and
  formal Hilbert–Poincaré series `∑_{n ≥ 0} ℓ_R(ℳ n) X^n` in `ℤ⟦X⟧`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.homogSubmodulePiece`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.homogQuotPiece`: canonical `ℕ`-gradings induced
  on a homogeneous submodule and its quotient.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.decompositionHomogSubmodule`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.decompositionHomogQuot`: induced
  `DirectSum.Decomposition` instances on homogeneous submodules and quotients.

## Main results

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.finite_gradedPiece`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.length_gradedPiece_ne_top`: every homogeneous
  piece `ℳ n` of a finitely generated graded module over a finitely generated `ℕ`-graded
  `R`-algebra is finitely generated and has finite `R`-length when `R` is Artinian.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.poincareSeries_eq_add_of_homogSubmodule`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.poincareSeries_smul_exact_eq`: Poincaré series
  additivity for homogeneous submodules and multiplication by homogeneous elements.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbert_serre_poincareSeries`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbert_serre_of_finiteType`: the
  Hilbert–Serre theorem `(∏ i, (1 - X ^ k i)) * P(M, X) ∈ ℤ[X]`.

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

/-- A subsingleton homogeneous piece has `gradedLength` equal to `0`. -/
theorem gradedLength_eq_zero_of_subsingleton (R : Type*) {M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (ℳ : ℕ → Submodule R M) (n : ℕ) [Subsingleton (ℳ n)] :
    gradedLength R ℳ n = 0 := by
  simp only [gradedLength_eq, Module.length_eq_zero, ENat.toNat_zero]

/-- A subsingleton graded module has Poincaré series `0`. -/
theorem poincareSeries_eq_zero_of_subsingleton (R : Type*) {M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (ℳ : ℕ → Submodule R M) [Subsingleton M] :
    poincareSeries R ℳ = 0 := by
  ext n
  have : Subsingleton (ℳ n) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  simp only [poincareSeries_coeff, gradedLength_eq_zero_of_subsingleton, Nat.cast_zero, map_zero]

/-- An `R`-linear equivalence on homogeneous degree-`n` pieces preserves `gradedLength`. -/
theorem gradedLength_eq_of_linearEquiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {ℳ : ℕ → Submodule R M} {𝒩 : ℕ → Submodule R N} {n : ℕ}
    (e : ℳ n ≃ₗ[R] 𝒩 n) :
    gradedLength R ℳ n = gradedLength R 𝒩 n := by
  simp only [gradedLength_eq, e.length_eq]

/-- `gradedLength` is additive on short exact sequences of finite-length homogeneous pieces. -/
theorem gradedLength_eq_add_of_exact {R M' M M'' : Type*} [Ring R]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M'']
    {ℳ' : ℕ → Submodule R M'} {ℳ : ℕ → Submodule R M} {ℳ'' : ℕ → Submodule R M''} {n : ℕ}
    (f : ℳ' n →ₗ[R] ℳ n) (g : ℳ n →ₗ[R] ℳ'' n)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hfin' : Module.length R (ℳ' n) ≠ ⊤) (hfin'' : Module.length R (ℳ'' n) ≠ ⊤) :
    gradedLength R ℳ n = gradedLength R ℳ' n + gradedLength R ℳ'' n := by
  simp only [gradedLength_eq, Module.length_eq_add_of_exact f g hf hg hfg]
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

/-- Left multiplication by a homogeneous element `y ∈ 𝒜 d` has homogeneous image in `M`. -/
theorem isHomogeneous_range_lsmul {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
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
    simp only [gradedLength_eq, Module.length_eq_add_of_exact inclK g hinjK hsurj_g hex]
    exact ENat.toNat_add hfinK hfinR
  have h2 := gradedLength_eq_add_homogSubmodule_homogQuot ℳ Ry (d + n) hfin_dn
  dsimp only [K, Ry] at hlen h2
  omega

/-- Exact Hilbert–Serre step identity for homogeneous multiplication by `y ∈ 𝒜 d` (`0 < d`):
`(1 - X^d) * P(M, X) = P(M / yM, X) - X^d * P(ker(y • ·), X)`. -/
theorem poincareSeries_smul_exact_eq {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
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
end Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel
