/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.HilbertSerre
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Tactic.Ring

/-!
# Reduced Pole Order, Graded Hilbert Polynomial, Multiplicity, and Bézout Degree

Pure-algebraic development (`assert_not_exists Real`, `assert_not_exists Complex`) of canonical
reduced `(1 - X)^d` factorizations for Poincaré series, graded Hilbert polynomials and
multiplicities, exact-sequence additivity, and homogeneous hypersurface and complete-intersection
Bézout degree formulas.

## Main definitions

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertPoleOrder`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertNumerator`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertMultiplicity`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedHilbertPoly`: canonical pole order
  `d(M)` at `t = 1`, reduced numerator `g ∈ ℤ[X]`, graded multiplicity `e(M)`, and the `ℚ[X]`
  Hilbert polynomial for standard-graded modules.

## Main results

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.existsUnique_reduced_oneSub_factor`:
  existence and uniqueness of the reduced denominator order and numerator `(1 - X)^d * P = g`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedHilbertPoly_natDegree_and_leadingCoeff`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertPoly_graded_existsUnique`: unique
  Hilbert polynomial `H_M ∈ ℚ[X]` of degree `d - 1` and leading coefficient `e(M) / (d - 1)!`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.poincareSeries_eq_add_of_gradedExact`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedHilbertPoly_add_of_exact`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertMultiplicity_add_of_exact`:
  additivity of Poincaré series, Hilbert polynomials, dimension, and multiplicity on homogeneous
  short exact sequences.
* `HilbertSamuel.hilbert_hypersurface_section_bezout`,
  `HilbertSamuel.hilbert_complete_intersection_bezout`,
  `HilbertSamuel.poincareSeries_mvPolynomial`,
  `HilbertSamuel.length_eq_hilbertMultiplicity_of_poleOrder_zero`,
  `HilbertSamuel.bezout_mvPolynomial_complete_intersection`:
  Bézout-type multiplicity scaling `e(M / fM) = δ · e(M)` and complete-intersection degree
  `∏ δ_j`.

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

/-! ### 1. Canonical pole order, graded Hilbert polynomial, and multiplicity -/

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
  dsimp only [gradedHilbertPoly]
  rw [h, Polynomial.hilbertPoly_zero_right]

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

/-- A nonzero polynomial in `ℚ[X]` that is eventually nonnegative on `ℕ` has positive
leading coefficient. -/
theorem poly_eval_nonneg_leadingCoeff_pos {H : Polynomial ℚ} (hH : H ≠ 0)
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

/-- Two polynomials in `ℚ[X]` agreeing at all sufficiently large natural numbers are equal. -/
theorem poly_eq_of_eventually_eval_eq {H₁ H₂ : Polynomial ℚ}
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
  dsimp only [gradedHilbertPoly]
  simpa only [eq_intCast] using hcoeff.symm

/-- The degree-`k` coefficient of `Polynomial.hilbertPoly p (k + 1)` is `p(1) / k!`. -/
theorem coeff_hilbertPoly_sub_one (p : Polynomial ℚ) (k : ℕ) :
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

/-- A rational nonnegative Poincaré series of pole order at least `1` has positive numerator
value at `1`. -/
theorem hilbertNumerator_eval_one_pos_of_poleOrder_pos {P : PowerSeries ℤ}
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
    dsimp only [hilbertMultiplicity]
    simp only [h0.2, Polynomial.eval_zero, Int.natAbs_zero]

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

/-! ### 2. Exact-sequence additivity and Bézout degree for hypersurface sections -/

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
    rw [poincareSeries_coeff, map_zero, Nat.cast_eq_zero, gradedLength_eq] at hcoeff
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
      simp only [gradedLength_eq, eqv.length_eq]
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
          rw [gradedLength_eq] at hcoeff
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
    simp only [gradedLength_eq]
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
    dsimp only [hilbertMultiplicity]
    simp only [hg_base, Polynomial.eval_one, Int.natAbs_one]
  have hci := hilbert_complete_intersection_bezout (MvPolynomial.homogeneousSubmodule (Fin m) K)
    (MvPolynomial.homogeneousSubmodule (Fin m) K) x hx_hom hx_gen f δ hδ hf_hom hreg
  rw [hd_base, hm_eq, mul_one] at hci
  exact ⟨hci.1, by omega, hci.2.2⟩

end BezoutDegree
end Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel
