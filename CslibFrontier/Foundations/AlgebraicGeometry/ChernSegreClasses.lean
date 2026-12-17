/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Formal Chern and Segre Classes, Whitney Sum, Splitting Principle, and Characteristic Genera

Pure-algebraic development of formal Chern classes, Segre classes, the Whitney sum formula,
line-bundle tensor twists, Grothendieck's projective bundle polynomial relation, the formal
splitting principle, Hirzebruch multiplicative sequences, the Chern character, and the Todd class
over arbitrary commutative rings and `ℚ`-algebras, without importing `Real` or `Complex`.

## Main definitions

* `Cslib.AlgebraicGeometry.ChernSegre.totalChern`: normalized formal total Chern series
  `1 + ∑_{k ≥ 1} c_k X^k` in `PowerSeries R`.
* `Cslib.AlgebraicGeometry.ChernSegre.totalSegre`,
  `Cslib.AlgebraicGeometry.ChernSegre.segreClass`: the formal total Segre series
  `s_t = c_t⁻¹` and its `k`-th Segre class coefficient.
* `Cslib.AlgebraicGeometry.ChernSegre.extendChern`,
  `Cslib.AlgebraicGeometry.ChernSegre.whitneyChernTuple`: extension of rank-`r` Chern tuples
  `Fin r → R` to `ℕ → R` (with `0 ↦ 1` and `k > r ↦ 0`) and their Whitney sum convolution.
* `Cslib.AlgebraicGeometry.ChernSegre.twistChern`: formal Chern classes of a rank-`r` twist by a
  line bundle with first Chern class `l`.
* `Cslib.AlgebraicGeometry.ChernSegre.splitTotalChern`: total Chern polynomial
  `∏ i, (1 + x_i X)` of a split bundle with Chern roots `x : ι → R`.
* `Cslib.AlgebraicGeometry.ChernSegre.chernPolyOfSymm`: inverse of the elementary symmetric
  homomorphism, expressing any symmetric polynomial uniquely as a polynomial in Chern classes.
* `Cslib.AlgebraicGeometry.ChernSegre.mulGenus`,
  `Cslib.AlgebraicGeometry.ChernSegre.universalMulGenus`: Hirzebruch multiplicative sequences on
  Chern roots and their universal extensions to arbitrary rank-`r` Chern tuples.
* `Cslib.AlgebraicGeometry.ChernSegre.newtonPowerSum`,
  `Cslib.AlgebraicGeometry.ChernSegre.chernChar`,
  `Cslib.AlgebraicGeometry.ChernSegre.splitChernChar`: Newton power-sum classes extracted from
  `PowerSeries.logOf (totalChern c)`, the universal Chern character, and the exponential Chern
  character on split roots.
* `Cslib.AlgebraicGeometry.ChernSegre.toddDenom`,
  `Cslib.AlgebraicGeometry.ChernSegre.toddSeries`,
  `Cslib.AlgebraicGeometry.ChernSegre.totalTodd`,
  `Cslib.AlgebraicGeometry.ChernSegre.splitTodd`: the Todd characteristic series
  `X / (1 - exp(-X))`, its universal rank-`r` class, and its split-root evaluation.

## Main results

* `Cslib.AlgebraicGeometry.ChernSegre.totalChern_mul_totalSegre`,
  `segreClass_succ_eq`, `totalSegre_totalChern_segreClass`: inversion identity `c_t * s_t = 1`,
  Segre recursion, and Chern–Segre involution.
* `Cslib.AlgebraicGeometry.ChernSegre.totalSegre_mul`,
  `totalChern_dual`, `totalSegre_dual`: Whitney multiplicativity of Segre classes and dual
  bundle sign formulas `c_k(E^∨) = (-1)^k c_k(E)`, `s_k(E^∨) = (-1)^k s_k(E)`.
* `Cslib.AlgebraicGeometry.ChernSegre.coeff_splitTotalChern`,
  `segreClass_esymm_eq_hsymm`, `splitTotalChern_add_const`,
  `chernPoly_eval_neg_eq_zero`: identification of split Chern and Segre classes with elementary
  and signed complete homogeneous symmetric polynomials, split line-bundle twist formula, and
  Grothendieck's Chern polynomial relation at `-x_j`.
* `Cslib.AlgebraicGeometry.ChernSegre.splitting_principle`,
  `double_splitting_principle`, `totalChern_twist_whitney`: formal single- and double-bundle
  splitting principles via `MvPolynomial.esymmAlgHom` and universal Whitney compatibility of twists.
* `Cslib.AlgebraicGeometry.ChernSegre.universalMulGenus_esymm`,
  `universalMulGenus_whitney`: agreement of Hirzebruch's universal multiplicative genus with root
  products and general Whitney multiplicativity without splitting hypotheses.
* `Cslib.AlgebraicGeometry.ChernSegre.logOf_mul`,
  `newton_identity_chern`, `chernChar_whitney`, `chernChar_esymm`, `splitChernChar_prod`:
  logarithmic Whitney additivity, Newton's identities for Chern classes, Whitney additivity of
  `chernChar`, agreement with `splitChernChar`, and tensor product multiplicativity.
* `Cslib.AlgebraicGeometry.ChernSegre.toddSeries_mul_one_sub_exp_neg`, `totalTodd_whitney`,
  `totalTodd_dual`, `coeff_one_totalTodd`, `coeff_two_totalTodd`, `coeff_three_totalTodd`,
  `splitTodd_mul_alternating_exp_neg`: functional equation, universal Whitney multiplicativity and
  duality `td(E^∨) = exp(-c_1 X) td(E)` for the Todd class, explicit low-degree formulas, and the
  Borel–Serre / Hirzebruch alternating exterior identity.

## References

* W. Fulton, *Intersection Theory*, 2nd ed. [Fulton1998], formal Chern and Segre classes,
  Whitney sum formula, splitting principle, and projective bundle relation.
* F. Hirzebruch, *Topological Methods in Algebraic Geometry*, 3rd ed. [Hirzebruch1966],
  multiplicative sequences, Chern character, and Todd genus.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. [Macdonald1995],
  elementary/complete homogeneous symmetric functions and Newton's identities.
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

namespace Cslib.AlgebraicGeometry.ChernSegre

open scoped BigOperators
open Finset PowerSeries

/-! ### 1. Formal Total Chern and Segre Series -/

section ChernSegreSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Normalized formal total Chern series `1 + ∑_{k ≥ 1} c_k X^k` associated with a sequence
`c : ℕ → R`. -/
@[expose] def totalChern (c : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun k => if k = 0 then 1 else c k

@[simp]
theorem coeff_zero_totalChern (c : ℕ → R) : coeff 0 (totalChern c) = 1 := by
  simp [totalChern]

@[simp]
theorem constantCoeff_totalChern (c : ℕ → R) : constantCoeff (totalChern c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_totalChern]

@[simp]
theorem coeff_succ_totalChern (c : ℕ → R) (k : ℕ) :
    coeff (k + 1) (totalChern c) = c (k + 1) := by
  simp [totalChern]

theorem coeff_totalChern_of_pos (c : ℕ → R) {k : ℕ} (hk : 0 < k) :
    coeff k (totalChern c) = c k := by
  simp [totalChern, hk.ne']

theorem isUnit_totalChern (c : ℕ → R) : IsUnit (totalChern c) :=
  isUnit_iff_constantCoeff.mpr (by simp)

@[simp]
theorem totalChern_zero : totalChern (0 : ℕ → R) = 1 := by
  ext k
  cases k <;> simp

theorem totalChern_map (f : R →+* S) (c : ℕ → R) :
    (totalChern c).map f = totalChern (f ∘ c) := by
  ext k
  cases k <;> simp

/-- Formal total Segre series `s_t = c_t⁻¹` inverse to `totalChern c`. -/
@[expose] def totalSegre (c : ℕ → R) : PowerSeries R :=
  invOfUnit (totalChern c) 1

/-- The `k`-th formal Segre class `s_k` associated with `c : ℕ → R`. -/
@[expose] def segreClass (c : ℕ → R) (k : ℕ) : R :=
  coeff k (totalSegre c)

@[simp]
theorem totalChern_mul_totalSegre (c : ℕ → R) : totalChern c * totalSegre c = 1 :=
  mul_invOfUnit (totalChern c) 1 (by simp)

@[simp]
theorem totalSegre_mul_totalChern (c : ℕ → R) : totalSegre c * totalChern c = 1 :=
  invOfUnit_mul (totalChern c) 1 (by simp)

@[simp]
theorem constantCoeff_totalSegre (c : ℕ → R) : constantCoeff (totalSegre c) = 1 := by
  rw [totalSegre, constantCoeff_invOfUnit]
  simp

@[simp]
theorem segreClass_zero (c : ℕ → R) : segreClass c 0 = 1 := by
  rw [segreClass, coeff_zero_eq_constantCoeff_apply, constantCoeff_totalSegre]

theorem totalSegre_eq_totalChern (c : ℕ → R) :
    totalSegre c = totalChern (segreClass c) := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [segreClass]

theorem sum_totalChern_mul_segreClass (c : ℕ → R) {k : ℕ} (hk : 0 < k) :
    ∑ p ∈ antidiagonal k, coeff p.1 (totalChern c) * segreClass c p.2 = 0 := by
  have h := congrArg (coeff k) (totalChern_mul_totalSegre c)
  rw [coeff_mul, coeff_one, ite_eq_right hk.ne'] at h
  exact h

theorem segreClass_succ_eq (c : ℕ → R) (k : ℕ) :
    segreClass c (k + 1) = -∑ i ∈ range (k + 1), c (i + 1) * segreClass c (k - i) := by
  have h := sum_totalChern_mul_segreClass c (Nat.succ_pos k)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero, coeff_zero_totalChern, one_mul, coeff_succ_totalChern] at h
  have h' : ∑ i ∈ range (k + 1), c (i + 1) * segreClass c (k - i) + segreClass c (k + 1) = 0 := by
    simpa only [Nat.succ_sub_succ] using h
  exact eq_neg_of_add_eq_zero_right h'

@[simp]
theorem segreClass_one (c : ℕ → R) : segreClass c 1 = -c 1 := by
  simp [segreClass_succ_eq]

@[simp]
theorem segreClass_two (c : ℕ → R) : segreClass c 2 = c 1 ^ 2 - c 2 := by
  rw [segreClass_succ_eq, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.zero_add, Nat.sub_zero, Nat.sub_one, Nat.pred_succ, segreClass_one,
    segreClass_zero, mul_one]
  ring

theorem totalSegre_unique {c : ℕ → R} {s : PowerSeries R} (h : totalChern c * s = 1) :
    s = totalSegre c := by
  calc
    s = totalSegre c * totalChern c * s := by rw [totalSegre_mul_totalChern, one_mul]
    _ = totalSegre c * (totalChern c * s) := mul_assoc _ _ _
    _ = totalSegre c := by rw [h, mul_one]

@[simp]
theorem totalSegre_totalChern_segreClass (c : ℕ → R) :
    totalSegre (segreClass c) = totalChern c := by
  symm
  apply totalSegre_unique
  rw [← totalSegre_eq_totalChern, totalSegre_mul_totalChern]

theorem totalSegre_map (f : R →+* S) (c : ℕ → R) :
    (totalSegre c).map f = totalSegre (f ∘ c) := by
  refine totalSegre_unique (c := f ∘ c) ?_
  rw [← totalChern_map, ← map_mul, totalChern_mul_totalSegre, map_one]

theorem segreClass_map (f : R →+* S) (c : ℕ → R) (k : ℕ) :
    f (segreClass c k) = segreClass (f ∘ c) k := by
  rw [segreClass, ← coeff_map, totalSegre_map]
  rfl

end ChernSegreSeries

/-! ### 2. Whitney Sum, Dual Bundles, Rank-r Tuples, and Line-Bundle Twists -/

section WhitneyDualTwist

variable {R : Type*} [CommRing R]

theorem totalSegre_mul (c₁ c₂ : ℕ → R) :
    totalSegre (fun k => coeff k (totalChern c₁ * totalChern c₂)) =
      totalSegre c₁ * totalSegre c₂ := by
  symm
  refine totalSegre_unique (c := fun k => coeff k (totalChern c₁ * totalChern c₂)) ?_
  have hmul : totalChern (fun k => coeff k (totalChern c₁ * totalChern c₂)) =
      totalChern c₁ * totalChern c₂ := by
    ext k
    cases k <;> simp [coeff_zero_eq_constantCoeff_apply]
  rw [hmul]
  calc
    totalChern c₁ * totalChern c₂ * (totalSegre c₁ * totalSegre c₂) =
        (totalChern c₁ * totalSegre c₁) * (totalChern c₂ * totalSegre c₂) := by ring
    _ = 1 := by simp

theorem segreClass_mul (c₁ c₂ : ℕ → R) (k : ℕ) :
    segreClass (fun m => coeff m (totalChern c₁ * totalChern c₂)) k =
      ∑ p ∈ antidiagonal k, segreClass c₁ p.1 * segreClass c₂ p.2 := by
  rw [segreClass, totalSegre_mul, coeff_mul]
  rfl

theorem totalChern_eq_mul_totalSegre_of_mul {c c₁ c₂ : ℕ → R}
    (h : totalChern c = totalChern c₁ * totalChern c₂) :
    totalChern c₂ = totalChern c * totalSegre c₁ := by
  rw [h, mul_assoc, mul_comm (totalChern c₂), ← mul_assoc, totalChern_mul_totalSegre, one_mul]

theorem totalChern_dual (c : ℕ → R) :
    evalNegHom (totalChern c) = totalChern (fun k => (-1 : R) ^ k * c k) := by
  ext k
  cases k <;> simp [evalNegHom, coeff_rescale]

theorem totalSegre_dual (c : ℕ → R) :
    evalNegHom (totalSegre c) = totalSegre (fun k => (-1 : R) ^ k * c k) := by
  refine totalSegre_unique (c := fun k => (-1 : R) ^ k * c k) ?_
  rw [← totalChern_dual, ← map_mul, totalChern_mul_totalSegre, map_one]

theorem segreClass_dual (c : ℕ → R) (k : ℕ) :
    segreClass (fun m => (-1 : R) ^ m * c m) k = (-1 : R) ^ k * segreClass c k := by
  rw [segreClass, ← totalSegre_dual]
  simp [evalNegHom, coeff_rescale, segreClass]

/-- Extend a finite rank-`r` Chern tuple `c : Fin r → R` (`c_1, …, c_r`) to `ℕ → R` by setting
`0 ↦ 1`, `k ↦ c (k - 1)` for `1 ≤ k ≤ r`, and `k ↦ 0` for `r < k`. -/
@[expose] def extendChern {r : ℕ} (c : Fin r → R) (k : ℕ) : R :=
  if h : 1 ≤ k ∧ k ≤ r then c ⟨k - 1, by omega⟩ else if k = 0 then 1 else 0

@[simp]
theorem extendChern_zero {r : ℕ} (c : Fin r → R) : extendChern c 0 = 1 := by
  simp [extendChern]

@[simp]
theorem extendChern_succ {r : ℕ} (c : Fin r → R) (i : Fin r) :
    extendChern c (i.val + 1) = c i := by
  have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ r := ⟨Nat.succ_pos _, i.isLt⟩
  simp [extendChern, hi]

theorem extendChern_of_gt {r : ℕ} (c : Fin r → R) {k : ℕ} (hk : r < k) :
    extendChern c k = 0 := by
  have h1 : ¬(1 ≤ k ∧ k ≤ r) := by omega
  have h2 : k ≠ 0 := by omega
  simp [extendChern, h1, h2]

theorem extendChern_map {S : Type*} [CommRing S] (f : R →+* S) {r : ℕ} (c : Fin r → R) (k : ℕ) :
    f (extendChern c k) = extendChern (f ∘ c) k := by
  unfold extendChern
  split_ifs <;> simp

private theorem comp_extendChern_map {S : Type*} [CommRing S] (f : R →+* S) {r : ℕ}
    (c : Fin r → R) : f ∘ extendChern c = extendChern (f ∘ c) :=
  funext fun k => extendChern_map f c k

/-- Whitney sum of two finite-rank Chern tuples `c₁ : Fin r₁ → R` and `c₂ : Fin r₂ → R` as a
rank-`(r₁ + r₂)` Chern tuple. -/
@[expose] def whitneyChernTuple {r₁ r₂ : ℕ} (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) :
    Fin (r₁ + r₂) → R :=
  fun i => coeff (i.val + 1) (totalChern (extendChern c₁) * totalChern (extendChern c₂))

private theorem coeff_totalChern_extend_gt {r : ℕ} (c : Fin r → R) {k : ℕ} (hk : r < k) :
    coeff k (totalChern (extendChern c)) = 0 := by
  cases k with
  | zero => omega
  | succ k => simp [extendChern_of_gt c hk]

theorem totalChern_whitneyChernTuple {r₁ r₂ : ℕ} (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) :
    totalChern (extendChern (whitneyChernTuple c₁ c₂)) =
      totalChern (extendChern c₁) * totalChern (extendChern c₂) := by
  ext k
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    by_cases hk : k + 1 ≤ r₁ + r₂
    · simp [whitneyChernTuple, extendChern, hk]
    · rw [coeff_succ_totalChern, extendChern_of_gt _ (by omega), coeff_mul]
      refine Eq.symm (Finset.sum_eq_zero fun p hp => ?_)
      rw [mem_antidiagonal] at hp
      by_cases h1 : r₁ < p.1
      · rw [coeff_totalChern_extend_gt c₁ h1, zero_mul]
      · rw [coeff_totalChern_extend_gt c₂ (by omega), mul_zero]

theorem whitneyChernTuple_map {S : Type*} [CommRing S] (f : R →+* S) {r₁ r₂ : ℕ}
    (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) :
    f ∘ whitneyChernTuple c₁ c₂ = whitneyChernTuple (f ∘ c₁) (f ∘ c₂) := funext fun i => by
  simp [whitneyChernTuple, ← coeff_map, map_mul, totalChern_map, comp_extendChern_map]

/-- Formal `k`-th Chern class of the tensor product `E ⊗ L` of a rank-`r` bundle with Chern
classes `c : ℕ → R` and a line bundle with first Chern class `l : R`. The sum is restricted to
`i ≤ min r k` so higher dummy indices `i > r` do not enter through truncated subtraction. -/
@[expose] def twistChern (r : ℕ) (c : ℕ → R) (l : R) (k : ℕ) : R :=
  ∑ i ∈ range (min r k + 1),
    ((r - i).choose (k - i) : R) * (if i = 0 then 1 else c i) * l ^ (k - i)

@[simp]
theorem twistChern_zero (r : ℕ) (c : ℕ → R) (l : R) : twistChern r c l 0 = 1 := by
  simp [twistChern]

@[simp]
theorem twistChern_zero_rank (c : ℕ → R) (l : R) {k : ℕ} (hk : 0 < k) :
    twistChern 0 c l k = 0 := by
  simp [twistChern, Nat.choose_eq_zero_of_lt hk]

@[simp]
theorem twistChern_one {r : ℕ} (hr : 1 ≤ r) (c : ℕ → R) (l : R) :
    twistChern r c l 1 = c 1 + (r : R) * l := by
  rw [twistChern, Nat.min_eq_right hr, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

theorem twistChern_map {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ) (c : ℕ → R) (l : R)
    (k : ℕ) : f (twistChern r c l k) = twistChern r (f ∘ c) (f l) k := by
  unfold twistChern
  simp only [map_sum, map_mul, map_natCast, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem comp_twistChern_map {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ)
    (c : ℕ → R) (l : R) : f ∘ twistChern r c l = twistChern r (f ∘ c) (f l) :=
  funext fun k => twistChern_map f r c l k

end WhitneyDualTwist

/-! ### 3. Split Bundles, Chern Roots, Segre–`hsymm`, and Projective Bundle Relation -/

section SplitBundles

variable {R : Type*} [CommRing R]

/-- Formal total Chern polynomial `∏ i, (1 + x_i X)` of a split rank-`|ι|` bundle with Chern
roots `x : ι → R`. -/
@[expose] def splitTotalChern {ι : Type*} [Fintype ι] (x : ι → R) : PowerSeries R :=
  ∏ i : ι, (1 + C (x i) * X)

theorem coeff_splitTotalChern {ι : Type*} [Fintype ι] (x : ι → R) (k : ℕ) :
    coeff k (splitTotalChern x) = (Finset.univ.val.map x).esymm k := by
  classical
  rw [splitTotalChern, Finset.prod_one_add, map_sum, Finset.esymm_map_val]
  have hterm : ∀ t : Finset ι,
      coeff k (∏ i ∈ t, (C (x i) * X)) =
        if t.card = k then ∏ i ∈ t, x i else 0 := by
    intro t
    have hprod : (∏ i ∈ t, (C (x i) * X : PowerSeries R)) =
        C (∏ i ∈ t, x i) * X ^ t.card := by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
    rw [hprod, coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.powersetCard_eq_filter]

theorem splitTotalChern_eq_totalChern {ι : Type*} [Fintype ι] (x : ι → R) :
    splitTotalChern x = totalChern (fun k => (Finset.univ.val.map x).esymm k) := by
  ext k
  cases k <;> simp [coeff_splitTotalChern]

theorem splitTotalChern_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → R) (y : κ → R) :
    splitTotalChern (Sum.elim x y) = splitTotalChern x * splitTotalChern y := by
  simp [splitTotalChern, Fintype.prod_sum_type]

theorem splitTotalChern_neg {ι : Type*} [Fintype ι] (x : ι → R) :
    splitTotalChern (-x) = evalNegHom (splitTotalChern x) := by
  simp only [splitTotalChern, Pi.neg_apply, evalNegHom, map_prod, map_add, map_one, map_mul,
    rescale_X]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hC : rescale (-1 : R) (C (x i)) = C (x i) := by
    ext k
    cases k <;> simp [coeff_rescale]
  have hC1 : (C (-1 : R) : PowerSeries R) = -1 := by rw [map_neg, map_one]
  rw [hC, hC1, map_neg, neg_mul, neg_one_mul, mul_neg]

private theorem one_add_C_mul_X_mul_mk_neg_pow (a : R) :
    (1 + C a * X) * PowerSeries.mk (fun n => (-a) ^ n) = 1 := by
  have h := congrArg (rescale a) (mk_neg_one_pow_mul_one_add_eq_one R)
  rw [map_mul, map_one, rescale_mk, map_add, map_one, rescale_X, mul_comm] at h
  convert h using 2
  ext n
  rw [coeff_mk, coeff_mk, ← mul_pow, mul_neg_one]

theorem totalSegre_splitTotalChern {ι : Type*} [Fintype ι] (x : ι → R) :
    totalSegre (fun k => (Finset.univ.val.map x).esymm k) =
      ∏ i : ι, PowerSeries.mk fun n => (-x i) ^ n := by
  symm
  refine totalSegre_unique (c := fun k => (Finset.univ.val.map x).esymm k) ?_
  rw [← splitTotalChern_eq_totalChern, splitTotalChern, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => one_add_C_mul_X_mul_mk_neg_pow (x i)

private theorem prod_map_toMultiset_X (ι : Type*) [Fintype ι] (R : Type*) [CommRing R]
    (l : ι →₀ ℕ) :
    ((Finsupp.toMultiset l).map (MvPolynomial.X : ι → MvPolynomial ι R)).prod =
      ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι R) ^ l i := by
  classical
  have h : ((Finsupp.toMultiset l).map (MvPolynomial.X : ι → MvPolynomial ι R)).prod =
      l.prod (fun i e => (MvPolynomial.X i : MvPolynomial ι R) ^ e) := by
    induction l using Finsupp.induction with
    | zero => simp
    | single_add a n f _ _ ih =>
      rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih,
        Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul,
        Multiset.map_singleton, Multiset.prod_singleton,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      congr 1
      simp [pow_zero]
  rw [h, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]

theorem segreClass_esymm_eq_hsymm (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Type*)
    [CommRing R] (k : ℕ) :
    segreClass (fun m => MvPolynomial.esymm ι R m) k =
      (-1 : MvPolynomial ι R) ^ k * MvPolynomial.hsymm ι R k := by
  have hes : (fun m => (Finset.univ.val.map (MvPolynomial.X : ι → MvPolynomial ι R)).esymm m) =
      MvPolynomial.esymm ι R := (MvPolynomial.esymm_eq_multiset_esymm ι R).symm
  rw [segreClass, ← hes, totalSegre_splitTotalChern, coeff_prod]
  simp only [coeff_mk]
  rw [MvPolynomial.hsymm, Finset.mul_sum]
  refine Finset.sum_bij
    (fun l hl => (Sym.equivNatSum ι k).symm ⟨l, by
      simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hl).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun l₁ hl₁ l₂ hl₂ h => congrArg Subtype.val ((Sym.equivNatSum ι k).symm.injective h))
    (fun s _ => ⟨(Sym.equivNatSum ι k s : ι →₀ ℕ), Finset.mem_finsuppAntidiag.mpr
      ⟨by
        have hs := (Sym.equivNatSum ι k s).property
        rw [Finsupp.sum_fintype _ (fun _ => id) (fun _ => rfl)] at hs
        exact hs,
        fun _ _ => Finset.mem_univ _⟩, by simp⟩)
    (fun l hl => ?_)
  have hsum : ∑ i : ι, l i = k := (Finset.mem_finsuppAntidiag.mp hl).1
  have hneg : (∏ i : ι, (-MvPolynomial.X i : MvPolynomial ι R) ^ l i) =
      (-1 : MvPolynomial ι R) ^ k * ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι R) ^ l i := by
    have hfac : ∀ i : ι, (-MvPolynomial.X i : MvPolynomial ι R) ^ l i =
        (-1 : MvPolynomial ι R) ^ l i * (MvPolynomial.X i : MvPolynomial ι R) ^ l i :=
      fun i => by rw [← neg_one_mul, mul_pow]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have hsym : (((Sym.equivNatSum ι k).symm ⟨l, by
      simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hl).1⟩).val) =
      Finsupp.toMultiset l := rfl
  rw [hneg, hsym, prod_map_toMultiset_X]

private theorem coeff_one_add_C_mul_X_pow (a : R) (m j : ℕ) :
    coeff j ((1 + C a * X) ^ m) = (m.choose j : R) * a ^ j := by
  rw [add_pow, map_sum]
  have hterm : ∀ i ∈ range (m + 1),
      coeff j (1 ^ i * (C a * X) ^ (m - i) * ((m.choose i : R⟦X⟧))) =
        if m - i = j then (m.choose j : R) * a ^ j else 0 := by
    intro i hi
    have hi_le : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [one_pow, one_mul, mul_pow, ← map_pow, ← map_natCast C (m.choose i),
      mul_comm (C (a ^ (m - i)) * X ^ (m - i)), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
    by_cases hij : m - i = j
    · subst hij
      simp [Nat.choose_symm hi_le, mul_comm]
    · simp [show m - i ≠ j by omega, show j ≠ m - i by omega]
  rw [Finset.sum_congr rfl hterm]
  by_cases hjm : j ≤ m
  · rw [Finset.sum_eq_single (m - j)]
    · simp [show m - (m - j) = j by omega]
    · intro i hi hne
      rw [mem_range] at hi
      simp [show m - i ≠ j by omega]
    · intro hnin
      exfalso
      exact hnin (mem_range.mpr (by omega))
  · rw [Finset.sum_eq_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · intro i hi
      rw [mem_range] at hi
      simp [show m - i ≠ j by omega]

private theorem splitTotalChern_add_const_eq {ι : Type*} [Fintype ι] (x : ι → R) (l : R) :
    splitTotalChern (fun i => x i + l) =
      ∑ i ∈ range (Fintype.card ι + 1),
        C ((Finset.univ.val.map x).esymm i) * X ^ i * (1 + C l * X) ^ (Fintype.card ι - i) := by
  classical
  rw [splitTotalChern]
  have hsplit : (∏ i : ι, (1 + C (x i + l) * X)) =
      ∏ i : ι, (C (x i) * X + (1 + C l * X)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add]
    ring
  rw [hsplit, Finset.prod_add (s := (Finset.univ : Finset ι))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (Fintype.card ι + 1))
    (fun t _ => mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ t)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcard : ∀ t ∈ (Finset.univ : Finset ι).powerset.filter (fun t => t.card = i),
      (∏ a ∈ t, (C (x a) * X)) * (∏ _a ∈ Finset.univ \ t, (1 + C l * X)) =
        C (∏ a ∈ t, x a) * X ^ i * (1 + C l * X) ^ (Fintype.card ι - i) := by
    intro t ht
    have htc := (Finset.mem_filter.mp ht).2
    have hsc : (Finset.univ \ t).card = Fintype.card ι - i := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, htc]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, htc, Finset.prod_const, hsc]
  rw [Finset.sum_congr rfl hcard, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum,
    Finset.esymm_map_val, ← Finset.powersetCard_eq_filter]

theorem splitTotalChern_add_const {ι : Type*} [Fintype ι] (x : ι → R) (l : R) :
    splitTotalChern (fun i => x i + l) =
      totalChern (twistChern (Fintype.card ι) (fun k => (Finset.univ.val.map x).esymm k) l) := by
  have hprod := splitTotalChern_add_const_eq x l
  ext k
  cases k with
  | zero =>
    rw [hprod, map_sum, coeff_zero_totalChern]
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, constantCoeff_C,
      constantCoeff_X, map_add, map_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [zero_pow hi]
    · simp
  | succ k =>
    rw [hprod, map_sum, coeff_succ_totalChern, twistChern]
    have hlhs : ∀ i, coeff (k + 1)
        (C ((Finset.univ.val.map x).esymm i) * X ^ i * (1 + C l * X) ^ (Fintype.card ι - i)) =
        if i ≤ k + 1 then
          ((Fintype.card ι - i).choose (k + 1 - i) : R) *
            (if i = 0 then 1 else (Finset.univ.val.map x).esymm i) * l ^ (k + 1 - i)
        else 0 := by
      intro i
      rw [mul_right_comm _ (X ^ i), coeff_mul_X_pow']
      split_ifs with hk h0
      · subst h0; simp [coeff_one_add_C_mul_X_pow]
      · rw [coeff_C_mul, coeff_one_add_C_mul_X_pow]; ring
      · rfl
    simp_rw [hlhs]
    rw [← Finset.sum_subset (s₁ := range (min (Fintype.card ι) (k + 1) + 1))
      (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left _ _)))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k + 1 := (Nat.le_of_lt_succ (mem_range.mp hi)).trans (Nat.min_le_right _ _)
      simp [hik]
    · intro i hi hni
      rw [mem_range] at hi hni
      have hnk : ¬ i ≤ k + 1 := by omega
      simp [hnk]

/-- Grothendieck's projective bundle polynomial relation: evaluating the split rank-`r` Chern
polynomial `∑_{k=0}^r c_k ξ^{r-k}` at `ξ = -x_j` gives `0`. -/
theorem chernPoly_eval_neg_eq_zero {ι : Type*} [Fintype ι] (x : ι → R) (j : ι) :
    ∑ k ∈ range (Fintype.card ι + 1),
      (Finset.univ.val.map x).esymm k * (-x j) ^ (Fintype.card ι - k) = 0 := by
  classical
  have h0 : ∏ i : ι, (x i + (-x j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (add_neg_cancel (x j))
  rw [Finset.prod_add (s := (Finset.univ : Finset ι)),
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (Fintype.card ι + 1))
      (fun t _ => mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ t)))] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcard : ∀ t ∈ (Finset.univ : Finset ι).powerset.filter (fun t => t.card = k),
      (∏ a ∈ t, x a) * (∏ _a ∈ Finset.univ \ t, (-x j)) =
        (∏ a ∈ t, x a) * (-x j) ^ (Fintype.card ι - k) := by
    intro t ht
    have hsc : (Finset.univ \ t).card = Fintype.card ι - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ,
        (Finset.mem_filter.mp ht).2]
    rw [Finset.prod_const, hsc]
  rw [Finset.sum_congr rfl hcard, ← Finset.sum_mul, Finset.esymm_map_val,
    ← Finset.powersetCard_eq_filter]

end SplitBundles

/-! ### 4. Formal Splitting Principle and Universal Polynomial Transfer -/

section SplittingPrinciple

variable {R : Type*} [CommRing R]

/-- **Formal Splitting Principle:** Two universal Chern polynomials `P, Q ∈ R[c₁, …, cₙ]` that
become equal when `c_i` is specialized to the `i`-th elementary symmetric polynomial in `n` formal
Chern roots are identical in `R[c₁, …, cₙ]`. -/
theorem splitting_principle {n : ℕ} (P Q : MvPolynomial (Fin n) R)
    (h : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) R (i + 1)) P =
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) R (i + 1)) Q) :
    P = Q := by
  apply MvPolynomial.esymmAlgHom_fin_injective (m := n) (n := n) R le_rfl
  ext1
  simpa only [MvPolynomial.esymmAlgHom_apply] using h

/-- Unique Chern-class polynomial representing a symmetric polynomial in `n` Chern roots via
`MvPolynomial.esymmAlgEquiv`. -/
@[expose] def chernPolyOfSymm (n : ℕ) (R : Type*) [CommRing R]
    (F : MvPolynomial.symmetricSubalgebra (Fin n) R) : MvPolynomial (Fin n) R :=
  (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm F

@[simp]
theorem aeval_chernPolyOfSymm (n : ℕ) (R : Type*) [CommRing R]
    (F : MvPolynomial.symmetricSubalgebra (Fin n) R) :
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) R (i + 1))
      (chernPolyOfSymm n R F) = (F : MvPolynomial (Fin n) R) := by
  have h := AlgEquiv.apply_symm_apply
    (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)) F
  simpa only [chernPolyOfSymm, MvPolynomial.esymmAlgEquiv_apply,
    MvPolynomial.esymmAlgHom_apply] using congrArg Subtype.val h

theorem chernPolyOfSymm_unique {n : ℕ} {F : MvPolynomial.symmetricSubalgebra (Fin n) R}
    {P : MvPolynomial (Fin n) R}
    (hP : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) R (i + 1)) P =
      (F : MvPolynomial (Fin n) R)) :
    P = chernPolyOfSymm n R F :=
  splitting_principle P (chernPolyOfSymm n R F) (by rw [hP, aeval_chernPolyOfSymm])

private def doubleEsymmHom (r₁ r₂ : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin r₁ ⊕ Fin r₂) R →ₐ[R] MvPolynomial (Fin r₁ ⊕ Fin r₂) R :=
  MvPolynomial.aeval (Sum.elim
    (fun i : Fin r₁ => MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin r₁) R (i + 1)))
    (fun j : Fin r₂ => MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin r₂) R (j + 1))))

private theorem doubleEsymmHom_injective (r₁ r₂ : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (doubleEsymmHom r₁ r₂ R) := by
  let e := MvPolynomial.sumAlgEquiv R (Fin r₁) (Fin r₂)
  let φ₁ : MvPolynomial (Fin r₁) (MvPolynomial (Fin r₂) R) →ₐ[MvPolynomial (Fin r₂) R]
      MvPolynomial (Fin r₁) (MvPolynomial (Fin r₂) R) :=
    (Subalgebra.val _).comp (MvPolynomial.esymmAlgHom (Fin r₁) (MvPolynomial (Fin r₂) R) r₁)
  let φ₂ : MvPolynomial (Fin r₂) R →ₐ[R] MvPolynomial (Fin r₂) R :=
    (Subalgebra.val _).comp (MvPolynomial.esymmAlgHom (Fin r₂) R r₂)
  let ψ : MvPolynomial (Fin r₁ ⊕ Fin r₂) R →ₐ[R] MvPolynomial (Fin r₁ ⊕ Fin r₂) R :=
    e.symm.toAlgHom.comp ((MvPolynomial.mapAlgHom φ₂).comp ((φ₁.restrictScalars R).comp e.toAlgHom))
  have hψ_eq : ψ = doubleEsymmHom r₁ r₂ R := by
    apply MvPolynomial.algHom_ext
    rintro (i | j)
    · have hX : e (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X i := by simp [e]
      have hinl : e.symm (MvPolynomial.esymm (Fin r₁) (MvPolynomial (Fin r₂) R) (i + 1)) =
          MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin r₁) R (i + 1)) := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        change _ = (e.toAlgHom.comp (MvPolynomial.rename Sum.inl)) _
        rw [MvPolynomial.sumAlgEquiv_comp_rename_inl, MvPolynomial.mapAlgHom_apply,
          MvPolynomial.map_esymm]
      simpa [ψ, doubleEsymmHom, hX, MvPolynomial.esymmAlgHom_apply, MvPolynomial.map_esymm,
        φ₁, φ₂] using hinl
    · have hX : e (MvPolynomial.X (Sum.inr j)) = MvPolynomial.C (MvPolynomial.X j) := by simp [e]
      have hinr : e.symm (MvPolynomial.C (MvPolynomial.esymm (Fin r₂) R (j + 1))) =
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin r₂) R (j + 1)) := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        change _ = (e.toAlgHom.comp (MvPolynomial.rename Sum.inr)) _
        rw [MvPolynomial.sumAlgEquiv_comp_rename_inr]
        rfl
      simpa [ψ, doubleEsymmHom, hX, MvPolynomial.esymmAlgHom_apply, φ₁, φ₂] using hinr
  rw [← hψ_eq]
  have h1 : Function.Injective φ₁ :=
    Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_fin_injective _ le_rfl)
  have h2 : Function.Injective φ₂ :=
    Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_fin_injective R le_rfl)
  have hmap : Function.Injective (MvPolynomial.mapAlgHom (σ := Fin r₁) φ₂) :=
    MvPolynomial.map_injective (φ₂ : MvPolynomial (Fin r₂) R →+* MvPolynomial (Fin r₂) R) h2
  exact e.symm.injective.comp (hmap.comp (h1.comp e.injective))

/-- **Double-Bundle Splitting Principle:** A polynomial identity in two rank-`r₁`, `r₂` Chern
tuples `(c₁, c₂)` holds universally if it holds after splitting both bundles into formal Chern
roots `(x₁, …, x_{r₁})` and `(y₁, …, y_{r₂})`. -/
theorem double_splitting_principle {r₁ r₂ : ℕ} (P Q : MvPolynomial (Fin r₁ ⊕ Fin r₂) R)
    (h : MvPolynomial.aeval (Sum.elim
      (fun i : Fin r₁ => MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin r₁) R (i + 1)))
      (fun j : Fin r₂ => MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin r₂) R (j + 1)))) P =
      MvPolynomial.aeval (Sum.elim
        (fun i : Fin r₁ => MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin r₁) R (i + 1)))
        (fun j : Fin r₂ =>
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin r₂) R (j + 1)))) Q) :
    P = Q :=
  doubleEsymmHom_injective r₁ r₂ R h

private theorem doubleEsymmHom_inl (r₁ r₂ : ℕ) (R : Type*) [CommRing R] :
    (doubleEsymmHom r₁ r₂ R).toRingHom ∘ (fun i : Fin r₁ => MvPolynomial.X (Sum.inl i)) =
      fun i => (Finset.univ.val.map (fun a : Fin r₁ =>
        (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin r₁ ⊕ Fin r₂) R))).esymm (i.val + 1) :=
  funext fun i => by
    dsimp only [Function.comp_apply, doubleEsymmHom]
    change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl i)) = _
    rw [MvPolynomial.aeval_X, Sum.elim_inl, Finset.esymm_map_val]
    simp [MvPolynomial.esymm]

private theorem doubleEsymmHom_inr (r₁ r₂ : ℕ) (R : Type*) [CommRing R] :
    (doubleEsymmHom r₁ r₂ R).toRingHom ∘ (fun j : Fin r₂ => MvPolynomial.X (Sum.inr j)) =
      fun j => (Finset.univ.val.map (fun b : Fin r₂ =>
        (MvPolynomial.X (Sum.inr b) : MvPolynomial (Fin r₁ ⊕ Fin r₂) R))).esymm (j.val + 1) :=
  funext fun j => by
    dsimp only [Function.comp_apply, doubleEsymmHom]
    change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr j)) = _
    rw [MvPolynomial.aeval_X, Sum.elim_inr, Finset.esymm_map_val]
    simp [MvPolynomial.esymm]

private theorem extendChern_esymm_roots {r : ℕ} (x : Fin r → R) (k : ℕ) :
    extendChern (fun i : Fin r => (Finset.univ.val.map x).esymm (i.val + 1)) k =
      (Finset.univ.val.map x).esymm k := by
  unfold extendChern
  split_ifs with hk h0
  · dsimp only; congr 1; omega
  · subst h0; simp
  · have hlt : (Finset.univ.val.map x).card < k := by
      have hgt : r < k := by omega
      simpa using hgt
    exact (Multiset.esymm_of_card_lt hlt).symm

theorem totalChern_twist_whitney_esymm {r₁ r₂ : ℕ} (x : Fin r₁ → R) (y : Fin r₂ → R)
    (l : R) :
    totalChern (twistChern (r₁ + r₂) (extendChern (whitneyChernTuple
        (fun i : Fin r₁ => (Finset.univ.val.map x).esymm (i.val + 1))
        (fun j : Fin r₂ => (Finset.univ.val.map y).esymm (j.val + 1)))) l) =
      totalChern (twistChern r₁ (extendChern
          (fun i : Fin r₁ => (Finset.univ.val.map x).esymm (i.val + 1))) l) *
        totalChern (twistChern r₂ (extendChern
          (fun j : Fin r₂ => (Finset.univ.val.map y).esymm (j.val + 1))) l) := by
  have hx : extendChern (fun i : Fin r₁ => (Finset.univ.val.map x).esymm (i.val + 1)) =
      fun k => (Finset.univ.val.map x).esymm k := funext fun k => extendChern_esymm_roots x k
  have hy : extendChern (fun j : Fin r₂ => (Finset.univ.val.map y).esymm (j.val + 1)) =
      fun k => (Finset.univ.val.map y).esymm k := funext fun k => extendChern_esymm_roots y k
  have hxy : extendChern (whitneyChernTuple
      (fun i : Fin r₁ => (Finset.univ.val.map x).esymm (i.val + 1))
      (fun j : Fin r₂ => (Finset.univ.val.map y).esymm (j.val + 1))) =
      fun k => (Finset.univ.val.map (Sum.elim x y)).esymm k := by
    funext k
    rw [← coeff_splitTotalChern, splitTotalChern_sum, splitTotalChern_eq_totalChern,
      splitTotalChern_eq_totalChern, ← hx, ← hy, ← totalChern_whitneyChernTuple]
    cases k <;> simp
  rw [hx, hy, hxy]
  have h1 := splitTotalChern_add_const x l
  have h2 := splitTotalChern_add_const y l
  have h12 := splitTotalChern_add_const (Sum.elim x y) l
  simp only [Fintype.card_fin, Fintype.card_sum] at h1 h2 h12
  have hsum : (fun i : Fin r₁ ⊕ Fin r₂ => Sum.elim x y i + l) =
      Sum.elim (fun i => x i + l) (fun j => y j + l) := by
    funext x; rcases x with i | j <;> rfl
  rw [← h1, ← h2, ← h12, hsum, splitTotalChern_sum]

/-- Universal line-bundle twist compatibility with Whitney sum for arbitrary non-split rank-`r₁`,
`r₂` Chern tuples `c₁, c₂`. -/
theorem totalChern_twist_whitney {r₁ r₂ : ℕ} (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) (l : R) :
    totalChern (twistChern (r₁ + r₂) (extendChern (whitneyChernTuple c₁ c₂)) l) =
      totalChern (twistChern r₁ (extendChern c₁) l) *
        totalChern (twistChern r₂ (extendChern c₂) l) := by
  ext k
  let B := Polynomial R
  let S := MvPolynomial (Fin r₁ ⊕ Fin r₂) B
  let c₁U : Fin r₁ → S := fun i => MvPolynomial.X (Sum.inl i)
  let c₂U : Fin r₂ → S := fun j => MvPolynomial.X (Sum.inr j)
  let lU : S := MvPolynomial.C Polynomial.X
  let LHS : S := coeff k (totalChern (twistChern (r₁ + r₂)
    (extendChern (whitneyChernTuple c₁U c₂U)) lU))
  let RHS : S := coeff k (totalChern (twistChern r₁ (extendChern c₁U) lU) *
    totalChern (twistChern r₂ (extendChern c₂U) lU))
  suffices hU : LHS = RHS by
    let ev : S →+* R := MvPolynomial.eval₂Hom (Polynomial.aeval l).toRingHom (Sum.elim c₁ c₂)
    have hev₁ : ev ∘ c₁U = c₁ := funext fun i => by
      dsimp only [Function.comp_apply, ev, c₁U]
      rw [MvPolynomial.eval₂Hom_X', Sum.elim_inl]
    have hev₂ : ev ∘ c₂U = c₂ := funext fun j => by
      dsimp only [Function.comp_apply, ev, c₂U]
      rw [MvPolynomial.eval₂Hom_X', Sum.elim_inr]
    have hevl : ev lU = l := by
      dsimp only [ev, lU]
      rw [MvPolynomial.eval₂Hom_C]
      change Polynomial.aeval l Polynomial.X = l
      rw [Polynomial.aeval_X]
    have hwhit : ev ∘ whitneyChernTuple c₁U c₂U = whitneyChernTuple c₁ c₂ := by
      rw [whitneyChernTuple_map, hev₁, hev₂]
    have hlhs : ev LHS = coeff k (totalChern (twistChern (r₁ + r₂)
        (extendChern (whitneyChernTuple c₁ c₂)) l)) := by
      simp [LHS, ← coeff_map, totalChern_map, comp_twistChern_map, comp_extendChern_map,
        hwhit, hevl]
    have hrhs : ev RHS = coeff k (totalChern (twistChern r₁ (extendChern c₁) l) *
        totalChern (twistChern r₂ (extendChern c₂) l)) := by
      simp [RHS, ← coeff_map, map_mul, totalChern_map, comp_twistChern_map, comp_extendChern_map,
        hev₁, hev₂, hevl]
    rw [← hlhs, ← hrhs, hU]
  apply double_splitting_principle
  let ψ : S →+* S := (doubleEsymmHom r₁ r₂ B).toRingHom
  let x : Fin r₁ → S := fun i => MvPolynomial.X (Sum.inl i)
  let y : Fin r₂ → S := fun j => MvPolynomial.X (Sum.inr j)
  have hψ₁ : ψ ∘ c₁U = fun i => (Finset.univ.val.map x).esymm (i.val + 1) :=
    doubleEsymmHom_inl r₁ r₂ B
  have hψ₂ : ψ ∘ c₂U = fun j => (Finset.univ.val.map y).esymm (j.val + 1) :=
    doubleEsymmHom_inr r₁ r₂ B
  have hψw : ψ ∘ whitneyChernTuple c₁U c₂U = whitneyChernTuple
      (fun i => (Finset.univ.val.map x).esymm (i.val + 1))
      (fun j => (Finset.univ.val.map y).esymm (j.val + 1)) := by
    rw [whitneyChernTuple_map, hψ₁, hψ₂]
  have hψl : ψ lU = lU := AlgHom.commutes _ _
  have heq := congrArg (coeff k) (totalChern_twist_whitney_esymm x y lU)
  change ψ LHS = ψ RHS
  simp only [LHS, RHS, ← coeff_map, map_mul, totalChern_map, comp_twistChern_map,
    comp_extendChern_map, hψ₁, hψ₂, hψw, hψl]
  exact heq

end SplittingPrinciple

/-! ### 5. Hirzebruch Multiplicative Sequences -/

section MultiplicativeGenera

variable {R : Type*} [CommRing R]

/-- Hirzebruch multiplicative genus `∏ i, f(x_i X)` associated with a power series `f` and
Chern roots `x : ι → R`. -/
@[expose] def mulGenus (f : PowerSeries R) {ι : Type*} [Fintype ι] (x : ι → R) :
    PowerSeries R :=
  ∏ i : ι, rescale (x i) f

theorem mulGenus_sum (f : PowerSeries R) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → R) (y : κ → R) :
    mulGenus f (Sum.elim x y) = mulGenus f x * mulGenus f y := by
  simp [mulGenus, Fintype.prod_sum_type]

theorem mulGenus_map {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries R)
    {ι : Type*} [Fintype ι] (x : ι → R) :
    (mulGenus f x).map φ = mulGenus (f.map φ) (φ ∘ x) := by
  simp only [mulGenus, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply, rescale_map]

private theorem mulGenus_isSymmetric (f : PowerSeries R) (r k : ℕ) :
    (coeff k (mulGenus (f.map MvPolynomial.C)
      (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R))).IsSymmetric := by
  intro e
  change ((MvPolynomial.rename e : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R).toRingHom)
      _ = _
  rw [← coeff_map, mulGenus_map]
  have hC : (f.map (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)).map
      (MvPolynomial.rename e).toRingHom = f.map MvPolynomial.C := by
    ext n; simp
  rw [hC, mulGenus]
  have hprod : (∏ i : Fin r, rescale (MvPolynomial.rename e (MvPolynomial.X i))
      (f.map MvPolynomial.C)) =
      ∏ i : Fin r, rescale (MvPolynomial.X i) (f.map MvPolynomial.C) := by
    simp_rw [MvPolynomial.rename_X]
    exact Fintype.prod_equiv e _ (fun i => rescale (MvPolynomial.X i) (f.map MvPolynomial.C))
      (fun _ => rfl)
  change coeff k (∏ i : Fin r, rescale (MvPolynomial.rename e (MvPolynomial.X i))
    (f.map MvPolynomial.C)) = _
  rw [hprod, mulGenus]

private def universalMulGenusPoly (f : PowerSeries R) (r k : ℕ) : MvPolynomial (Fin r) R :=
  chernPolyOfSymm r R
    ⟨coeff k (mulGenus (f.map MvPolynomial.C) (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)),
      mulGenus_isSymmetric f r k⟩

/-- Universal Hirzebruch multiplicative genus evaluated on an arbitrary rank-`r` Chern tuple
`c : Fin r → R`, obtained by expressing each symmetric coefficient of `∏_{i < r} f(x_i X)` uniquely
as a polynomial in the elementary symmetric polynomials `c_1, …, c_r`. -/
def universalMulGenus (f : PowerSeries R) (r : ℕ) (c : Fin r → R) : PowerSeries R :=
  PowerSeries.mk fun k => MvPolynomial.aeval c (universalMulGenusPoly f r k)

theorem constantCoeff_universalMulGenus (f : PowerSeries R) (hf : constantCoeff f = 1)
    (r : ℕ) (c : Fin r → R) :
    constantCoeff (universalMulGenus f r c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, universalMulGenus, coeff_mk]
  have h0 : coeff 0 (mulGenus (f.map MvPolynomial.C)
      (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)) = 1 := by
    rw [mulGenus, coeff_zero_eq_constantCoeff_apply, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hf, map_one]
  have hP : universalMulGenusPoly f r 0 = 1 := by
    symm
    refine chernPolyOfSymm_unique ?_
    rw [map_one]
    exact h0.symm
  rw [hP, map_one]

theorem universalMulGenus_esymm (f : PowerSeries R) (r : ℕ) (x : Fin r → R) :
    universalMulGenus f r (fun i => (Finset.univ.val.map x).esymm (i.val + 1)) = mulGenus f x := by
  ext k
  rw [universalMulGenus, coeff_mk]
  have hcomp : MvPolynomial.aeval (fun i : Fin r => (Finset.univ.val.map x).esymm (i.val + 1))
      (universalMulGenusPoly f r k) =
      MvPolynomial.aeval x (MvPolynomial.aeval
        (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i.val + 1))
        (universalMulGenusPoly f r k)) := by
    have h := (MvPolynomial.comp_aeval_apply
      (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i.val + 1))
      (MvPolynomial.aeval x) (universalMulGenusPoly f r k)).symm
    have hfn : (MvPolynomial.aeval x ∘ fun i : Fin r => MvPolynomial.esymm (Fin r) R (i.val + 1)) =
        fun i : Fin r => (Finset.univ.val.map x).esymm (i.val + 1) := funext fun i => by
      dsimp only [Function.comp_apply]
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
    rw [← hfn]
    exact h
  rw [hcomp, universalMulGenusPoly, aeval_chernPolyOfSymm]
  change ((MvPolynomial.aeval x : MvPolynomial (Fin r) R →ₐ[R] R).toRingHom)
      (coeff k (mulGenus (f.map MvPolynomial.C) MvPolynomial.X)) =
    coeff k (mulGenus f x)
  rw [← coeff_map, mulGenus_map]
  have hC : (f.map MvPolynomial.C).map
      (MvPolynomial.aeval x : MvPolynomial (Fin r) R →ₐ[R] R).toRingHom = f := by
    ext n; simp
  have hx : (MvPolynomial.aeval x : MvPolynomial (Fin r) R →ₐ[R] R).toRingHom ∘ MvPolynomial.X =
      x := funext fun i => by
    change MvPolynomial.aeval x (MvPolynomial.X i) = x i
    rw [MvPolynomial.aeval_X]
  rw [hC, hx]

theorem universalMulGenus_map {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries R)
    (r : ℕ) (c : Fin r → R) :
    (universalMulGenus f r c).map φ = universalMulGenus (f.map φ) r (φ ∘ c) := by
  ext k
  rw [coeff_map, universalMulGenus, universalMulGenus, coeff_mk, coeff_mk]
  have hpoly : MvPolynomial.map φ (universalMulGenusPoly f r k) =
      universalMulGenusPoly (f.map φ) r k := by
    refine chernPolyOfSymm_unique ?_
    have hmap : MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) S (i.val + 1))
        (MvPolynomial.map φ (universalMulGenusPoly f r k)) =
        MvPolynomial.map φ (MvPolynomial.aeval
          (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i.val + 1))
          (universalMulGenusPoly f r k)) := by
      simp_rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq,
        ← MvPolynomial.map_esymm (Fin r) R _ φ]
      exact (MvPolynomial.map_eval₂ φ
        (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i.val + 1))
        (universalMulGenusPoly f r k)).symm
    rw [hmap, universalMulGenusPoly, aeval_chernPolyOfSymm]
    change (MvPolynomial.map φ) (coeff k (mulGenus (f.map MvPolynomial.C) MvPolynomial.X)) =
      coeff k (mulGenus ((f.map φ).map MvPolynomial.C) MvPolynomial.X)
    rw [← coeff_map, mulGenus_map]
    have hC : (f.map (MvPolynomial.C (σ := Fin r))).map (MvPolynomial.map φ) =
        (f.map φ).map (MvPolynomial.C (σ := Fin r)) := by
      ext n; simp
    have hX : (MvPolynomial.map φ : MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) S) ∘
        MvPolynomial.X = MvPolynomial.X := funext fun i => MvPolynomial.map_X φ i
    rw [hC, hX]
  rw [← hpoly]
  change φ (MvPolynomial.eval c (universalMulGenusPoly f r k)) =
    MvPolynomial.eval (φ ∘ c) (MvPolynomial.map φ (universalMulGenusPoly f r k))
  exact MvPolynomial.map_eval φ c (universalMulGenusPoly f r k)

/-- Universal Whitney multiplicativity of `universalMulGenus` for arbitrary non-split rank-`r₁`,
`r₂` Chern tuples `c₁, c₂`. -/
theorem universalMulGenus_whitney (f : PowerSeries R) {r₁ r₂ : ℕ}
    (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) :
    universalMulGenus f (r₁ + r₂) (whitneyChernTuple c₁ c₂) =
      universalMulGenus f r₁ c₁ * universalMulGenus f r₂ c₂ := by
  ext k
  let S := MvPolynomial (Fin r₁ ⊕ Fin r₂) R
  let fS : PowerSeries S := f.map MvPolynomial.C
  let c₁U : Fin r₁ → S := fun i => MvPolynomial.X (Sum.inl i)
  let c₂U : Fin r₂ → S := fun j => MvPolynomial.X (Sum.inr j)
  let LHS : S := coeff k (universalMulGenus fS (r₁ + r₂) (whitneyChernTuple c₁U c₂U))
  let RHS : S := coeff k (universalMulGenus fS r₁ c₁U * universalMulGenus fS r₂ c₂U)
  suffices hU : LHS = RHS by
    let ev : S →+* R := (MvPolynomial.aeval (Sum.elim c₁ c₂)).toRingHom
    have hevS : fS.map ev = f := PowerSeries.ext fun n => by
      exact (MvPolynomial.aeval_C _ (coeff n f)).trans (Algebra.algebraMap_self_apply _)
    have hev₁ : ev ∘ c₁U = c₁ := funext fun i =>
      (MvPolynomial.aeval_X (Sum.elim c₁ c₂) (Sum.inl i)).trans (Sum.elim_inl _ _ i)
    have hev₂ : ev ∘ c₂U = c₂ := funext fun j =>
      (MvPolynomial.aeval_X (Sum.elim c₁ c₂) (Sum.inr j)).trans (Sum.elim_inr _ _ j)
    have hevw : ev ∘ whitneyChernTuple c₁U c₂U = whitneyChernTuple c₁ c₂ := by
      rw [whitneyChernTuple_map, hev₁, hev₂]
    have hlhs : ev LHS = coeff k (universalMulGenus f (r₁ + r₂) (whitneyChernTuple c₁ c₂)) := by
      simp [LHS, ← coeff_map, universalMulGenus_map, hevS, hevw]
    have hrhs : ev RHS = coeff k (universalMulGenus f r₁ c₁ * universalMulGenus f r₂ c₂) := by
      simp [RHS, ← coeff_map, map_mul, universalMulGenus_map, hevS, hev₁, hev₂]
    rw [← hlhs, ← hrhs, hU]
  apply double_splitting_principle
  let ψ : S →+* S := (doubleEsymmHom r₁ r₂ R).toRingHom
  let x : Fin r₁ → S := fun i => MvPolynomial.X (Sum.inl i)
  let y : Fin r₂ → S := fun j => MvPolynomial.X (Sum.inr j)
  let z : Fin (r₁ + r₂) → S := Sum.elim x y ∘ finSumFinEquiv.symm
  have hψS : fS.map ψ = fS := PowerSeries.ext fun n => by
    simp only [coeff_map, fS]
    exact AlgHom.commutes (doubleEsymmHom r₁ r₂ R) (coeff n f)
  have hψ₁ : ψ ∘ c₁U = fun i => (Finset.univ.val.map x).esymm (i.val + 1) :=
    doubleEsymmHom_inl r₁ r₂ R
  have hψ₂ : ψ ∘ c₂U = fun j => (Finset.univ.val.map y).esymm (j.val + 1) :=
    doubleEsymmHom_inr r₁ r₂ R
  have hm_z : mulGenus fS z = mulGenus fS (Sum.elim x y) :=
    Fintype.prod_equiv finSumFinEquiv.symm _ _ fun _ => rfl
  have hψw : ψ ∘ whitneyChernTuple c₁U c₂U =
      fun m => (Finset.univ.val.map z).esymm (m.val + 1) := by
    rw [whitneyChernTuple_map, hψ₁, hψ₂]
    funext m
    have h1 : extendChern (fun i => (Finset.univ.val.map x).esymm (i.val + 1)) =
        fun t => (Finset.univ.val.map x).esymm t := funext (extendChern_esymm_roots x)
    have h2 : extendChern (fun j => (Finset.univ.val.map y).esymm (j.val + 1)) =
        fun t => (Finset.univ.val.map y).esymm t := funext (extendChern_esymm_roots y)
    have hsz : splitTotalChern z = splitTotalChern (Sum.elim x y) :=
      Fintype.prod_equiv finSumFinEquiv.symm _ _ fun _ => rfl
    rw [whitneyChernTuple, h1, h2, ← splitTotalChern_eq_totalChern x,
      ← splitTotalChern_eq_totalChern y, ← splitTotalChern_sum, ← hsz, coeff_splitTotalChern]
  change ψ LHS = ψ RHS
  simp only [LHS, RHS, ← coeff_map, map_mul, universalMulGenus_map, hψS, hψ₁, hψ₂, hψw,
    universalMulGenus_esymm, hm_z, ← mulGenus_sum]

end MultiplicativeGenera

/-! ### 6. Logarithmic Chern Series, Newton's Identities, and Chern Character -/

section ChernCharacter

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem derivative_logOf {f : PowerSeries A} (hf : constantCoeff f = 1) :
    d⁄dX (logOf f) * f = d⁄dX f := by
  have hsub : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have h1 : (1 : PowerSeries A).subst (f - 1) = 1 := by
    rw [← coe_substAlgHom hsub, map_one]
  have hf1 : f = (1 + X : PowerSeries A).subst (f - 1) := by
    rw [subst_add hsub, h1, subst_X hsub]
    ring
  have hderiv : d⁄dX (f - 1) = d⁄dX f := by simp
  rw [logOf_eq, derivative_subst hsub, hderiv, mul_assoc]
  nth_rw 3 [hf1]
  rw [mul_comm (d⁄dX f), ← mul_assoc, ← subst_mul hsub, derivative_log_mul_one_add_X, h1, one_mul]

theorem logOf_mul {f g : PowerSeries A} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f * g) = logOf f + logOf g := by
  have hdiv : HasUniqueDiv A := .of_module_rat A
  have hfg : constantCoeff (f * g) = 1 := by simp [hf, hg]
  have hunit : IsUnit (f * g) := isUnit_iff_constantCoeff.mpr (by rw [hfg]; exact isUnit_one)
  refine derivative.ext ?_ ?_
  · apply hunit.mul_left_inj.mp
    rw [derivative_logOf hfg, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add]
    calc
      f * d⁄dX g + g * d⁄dX f = d⁄dX f * g + f * d⁄dX g := by ring
      _ = (d⁄dX (logOf f) * f) * g + f * (d⁄dX (logOf g) * g) := by
        rw [derivative_logOf hf, derivative_logOf hg]
      _ = (d⁄dX (logOf f) + d⁄dX (logOf g)) * (f * g) := by ring
  · rw [map_add, constantCoeff_logOf hf, constantCoeff_logOf hg, constantCoeff_logOf hfg, add_zero]

/-- Degree-`k` Newton power-sum class extracted from `PowerSeries.logOf (totalChern c)`. -/
@[expose] def newtonPowerSum (c : ℕ → A) (k : ℕ) : A :=
  (-1 : A) ^ (k + 1) * (k : A) * coeff k (logOf (totalChern c))

@[simp]
theorem newtonPowerSum_zero (c : ℕ → A) : newtonPowerSum c 0 = 0 := by
  simp [newtonPowerSum]

theorem newtonPowerSum_mul (c₁ c₂ : ℕ → A) (k : ℕ) :
    newtonPowerSum (fun m => coeff m (totalChern c₁ * totalChern c₂)) k =
      newtonPowerSum c₁ k + newtonPowerSum c₂ k := by
  have hmul : totalChern (fun m => coeff m (totalChern c₁ * totalChern c₂)) =
      totalChern c₁ * totalChern c₂ := by
    ext m
    cases m <;> simp [coeff_zero_eq_constantCoeff_apply]
  rw [newtonPowerSum, newtonPowerSum, newtonPowerSum, hmul,
    logOf_mul (constantCoeff_totalChern c₁) (constantCoeff_totalChern c₂), map_add, mul_add]

theorem newtonPowerSum_esymm {ι : Type*} [Fintype ι] (x : ι → A) {k : ℕ} (hk : 0 < k) :
    newtonPowerSum (fun m => (Finset.univ.val.map x).esymm m) k = ∑ i : ι, x i ^ k := by
  rw [newtonPowerSum, ← splitTotalChern_eq_totalChern, splitTotalChern]
  have hlog : logOf (∏ i : ι, (1 + C (x i) * X)) = ∑ i : ι, rescale (x i) (log A) := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp [logOf_eq]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, logOf_mul, ih]
      · congr 1
        rw [logOf_eq, add_sub_cancel_left, rescale_eq_subst, Algebra.smul_def, algebraMap_eq]
      · simp
      · rw [map_prod]
        exact Finset.prod_eq_one fun i _ => by simp
  rw [hlog, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_rescale, coeff_log, ite_eq_right hk.ne', ← mul_assoc, mul_comm (_ * _) (x i ^ k),
    mul_assoc]
  have hnat : ((-1 : A) ^ (k + 1) * (k : A) * algebraMap ℚ A ((-1 : ℚ) ^ (k + 1) / k)) = 1 := by
    have hq : (-1 : ℚ) ^ (k + 1) * (k : ℚ) * ((-1 : ℚ) ^ (k + 1) / k) = 1 := by
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hsq : (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        (-1 : ℚ) ^ (k + 1) * (k : ℚ) * ((-1 : ℚ) ^ (k + 1) / k) =
            ((-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1)) * ((k : ℚ) / k) := by ring
        _ = 1 := by rw [hsq, div_self hk0, mul_one]
    have hlhs : ((-1 : A) ^ (k + 1) * (k : A) * algebraMap ℚ A ((-1 : ℚ) ^ (k + 1) / k)) =
        algebraMap ℚ A ((-1 : ℚ) ^ (k + 1) * (k : ℚ) * ((-1 : ℚ) ^ (k + 1) / k)) := by
      simp
    rw [hlhs, hq, map_one]
  rw [hnat, mul_one]

/-- **Newton's identity for formal Chern classes:**
`k · c_k = ∑_{i=1}^k (-1)^{i-1} p_i c_{k-i}` for all `k ≥ 1`. -/
theorem newton_identity_chern (c : ℕ → A) {k : ℕ} (hk : 0 < k) :
    (k : A) * coeff k (totalChern c) =
      ∑ i ∈ Ico 1 (k + 1), (-1 : A) ^ (i - 1) * newtonPowerSum c i *
        coeff (k - i) (totalChern c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hder := congrArg (coeff m) (derivative_logOf (constantCoeff_totalChern c))
  rw [coeff_mul, coeff_derivative, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hder
  dsimp only at hder
  rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right,
    mul_comm ((m : A) + 1) (coeff (m + 1) (totalChern c)), ← hder]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_derivative, add_comm j 1, show m + 1 - (1 + j) = m - j by omega, newtonPowerSum]
  have hpow : (-1 : A) ^ j * (-1 : A) ^ (j + 2) = 1 := by
    rw [← pow_add, show j + (j + 2) = 2 * (j + 1) by omega, pow_mul, neg_one_sq, one_pow]
  have hsign : (-1 : A) ^ (1 + j - 1) * ((-1 : A) ^ (1 + j + 1) * ((1 + j : ℕ) : A) *
      coeff (1 + j) (logOf (totalChern c))) =
      coeff (j + 1) (logOf (totalChern c)) * ((j : A) + 1) := by
    calc
      (-1 : A) ^ (1 + j - 1) * ((-1 : A) ^ (1 + j + 1) * ((1 + j : ℕ) : A) *
          coeff (1 + j) (logOf (totalChern c))) =
          ((-1 : A) ^ j * (-1 : A) ^ (j + 2)) * (coeff (j + 1) (logOf (totalChern c)) *
            ((j : A) + 1)) := by
        simp only [Nat.cast_add, Nat.cast_one, add_comm 1 j, Nat.add_sub_cancel]
        ring
      _ = coeff (j + 1) (logOf (totalChern c)) * ((j : A) + 1) := by rw [hpow, one_mul]
  rw [hsign]
  simp only [add_comm 1 j]

@[simp]
theorem newtonPowerSum_one (c : ℕ → A) : newtonPowerSum c 1 = c 1 := by
  have h := newton_identity_chern c Nat.one_pos
  rw [show Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at h
  simp only [Nat.cast_one, one_mul, coeff_succ_totalChern, tsub_self, pow_zero,
    coeff_zero_totalChern, mul_one] at h
  exact h.symm

@[simp]
theorem newtonPowerSum_two (c : ℕ → A) : newtonPowerSum c 2 = c 1 ^ 2 - 2 * c 2 := by
  have h := newton_identity_chern c (by decide : 0 < 2)
  rw [show Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at h
  simp only [Nat.cast_ofNat, coeff_succ_totalChern, tsub_self, pow_zero, one_mul,
    coeff_zero_totalChern, mul_one, newtonPowerSum_one] at h
  simp only [Nat.zero_add, Nat.reduceAdd, show (2 : ℕ) - 1 = 1 by rfl, pow_one, neg_one_mul] at h
  linear_combination h

/-- Universal Chern character `ch(r, c) = r + ∑_{k ≥ 1} (p_k / k!) X^k` of a rank-`r` bundle with
Chern classes `c : ℕ → A`. -/
@[expose] def chernChar (r : ℕ) (c : ℕ → A) : PowerSeries A :=
  PowerSeries.mk fun k =>
    if k = 0 then (r : A) else algebraMap ℚ A (1 / (Nat.factorial k : ℚ)) * newtonPowerSum c k

@[simp]
theorem coeff_zero_chernChar (r : ℕ) (c : ℕ → A) : coeff 0 (chernChar r c) = (r : A) := by
  simp [chernChar]

@[simp]
theorem coeff_succ_chernChar (r : ℕ) (c : ℕ → A) (k : ℕ) :
    coeff (k + 1) (chernChar r c) =
      algebraMap ℚ A (1 / (Nat.factorial (k + 1) : ℚ)) * newtonPowerSum c (k + 1) := by
  simp [chernChar]

theorem chernChar_whitney (r₁ r₂ : ℕ) (c₁ c₂ : ℕ → A) :
    chernChar (r₁ + r₂) (fun k => coeff k (totalChern c₁ * totalChern c₂)) =
      chernChar r₁ c₁ + chernChar r₂ c₂ := by
  ext k
  cases k with
  | zero =>
    rw [map_add, coeff_zero_chernChar, coeff_zero_chernChar, coeff_zero_chernChar, Nat.cast_add]
  | succ k =>
    rw [map_add, coeff_succ_chernChar, coeff_succ_chernChar, coeff_succ_chernChar,
      newtonPowerSum_mul, mul_add]

theorem coeff_one_chernChar (r : ℕ) (c : ℕ → A) : coeff 1 (chernChar r c) = c 1 := by
  change coeff (0 + 1) (chernChar r c) = c 1
  simp

theorem coeff_two_chernChar (r : ℕ) (c : ℕ → A) :
    coeff 2 (chernChar r c) = algebraMap ℚ A (1 / 2) * (c 1 ^ 2 - 2 * c 2) := by
  change coeff (1 + 1) (chernChar r c) = _
  rw [coeff_succ_chernChar, newtonPowerSum_two]
  congr 2

/-- Exponential Chern character `∑ i, exp(x_i X)` of a split bundle with Chern roots `x : ι → A`. -/
@[expose] def splitChernChar {ι : Type*} [Fintype ι] (x : ι → A) : PowerSeries A :=
  ∑ i : ι, rescale (x i) (exp A)

theorem coeff_splitChernChar {ι : Type*} [Fintype ι] (x : ι → A) (k : ℕ) :
    coeff k (splitChernChar x) =
      algebraMap ℚ A (1 / (Nat.factorial k : ℚ)) * ∑ i : ι, x i ^ k := by
  simp only [splitChernChar, map_sum, coeff_rescale, coeff_exp, ← Finset.sum_mul, mul_comm]

theorem splitChernChar_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → A) (y : κ → A) :
    splitChernChar (Sum.elim x y) = splitChernChar x + splitChernChar y := by
  simp [splitChernChar, Fintype.sum_sum_type]

theorem splitChernChar_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → A) (y : κ → A) :
    splitChernChar (fun p : ι × κ => x p.1 + y p.2) = splitChernChar x * splitChernChar y := by
  rw [splitChernChar, splitChernChar, splitChernChar, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (exp_mul_exp_eq_exp_add (x i) (y j)).symm

theorem splitChernChar_neg {ι : Type*} [Fintype ι] (x : ι → A) :
    splitChernChar (-x) = evalNegHom (splitChernChar x) := by
  simp only [splitChernChar, Pi.neg_apply, evalNegHom, map_sum, rescale_rescale, mul_neg_one]

theorem chernChar_esymm {ι : Type*} [Fintype ι] (x : ι → A) :
    chernChar (Fintype.card ι) (fun m => (Finset.univ.val.map x).esymm m) = splitChernChar x := by
  ext k
  cases k with
  | zero =>
    rw [coeff_zero_chernChar, coeff_splitChernChar]
    simp
  | succ k =>
    rw [coeff_succ_chernChar, coeff_splitChernChar, newtonPowerSum_esymm x (Nat.succ_pos k)]

end ChernCharacter

/-! ### 7. Todd Class and Borel–Serre Identity -/

section ToddClass

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Denominator series `(1 - exp(-X)) / X = ∑_{n ≥ 0} (-1)^n X^n / (n + 1)!`. -/
@[expose] def toddDenom (A : Type*) [CommRing A] [Algebra ℚ A] : PowerSeries A :=
  PowerSeries.mk fun n => (-1 : A) ^ n * algebraMap ℚ A (1 / (Nat.factorial (n + 1) : ℚ))

@[simp]
theorem coeff_toddDenom (n : ℕ) :
    coeff n (toddDenom A) =
      (-1 : A) ^ n * algebraMap ℚ A (1 / (Nat.factorial (n + 1) : ℚ)) := by
  simp [toddDenom]

@[simp]
theorem constantCoeff_toddDenom : constantCoeff (toddDenom A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_toddDenom]
  simp

private theorem coeff_zero_toddDenom : coeff 0 (toddDenom A) = 1 := by
  simp

private theorem coeff_one_toddDenom : coeff 1 (toddDenom A) = -algebraMap ℚ A (1 / 2) := by
  rw [coeff_toddDenom, pow_one, show (1 / (Nat.factorial (1 + 1) : ℚ)) = 1 / 2 by
    norm_num [Nat.factorial], neg_one_mul]

private theorem coeff_two_toddDenom : coeff 2 (toddDenom A) = algebraMap ℚ A (1 / 6) := by
  rw [coeff_toddDenom, neg_one_sq, one_mul, show (1 / (Nat.factorial (2 + 1) : ℚ)) = 1 / 6 by
    norm_num [Nat.factorial]]

private theorem coeff_three_toddDenom :
    coeff 3 (toddDenom A) = -algebraMap ℚ A (1 / 24) := by
  rw [coeff_toddDenom, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, neg_one_sq, one_mul,
    show (1 / (Nat.factorial (3 + 1) : ℚ)) = 1 / 24 by norm_num [Nat.factorial], neg_one_mul]

theorem X_mul_toddDenom : X * toddDenom A = 1 - evalNegHom (exp A) := by
  ext n
  cases n with
  | zero =>
    dsimp only [evalNegHom]
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_X, zero_mul, map_sub, map_one,
      ← coeff_zero_eq_constantCoeff_apply (rescale (-1) (exp A)), coeff_rescale, pow_zero, one_mul,
      coeff_exp]
    simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_toddDenom, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      zero_sub, evalNegHom, coeff_rescale, coeff_exp, pow_succ, mul_neg_one, neg_mul, neg_neg]

/-- The Todd characteristic power series `X / (1 - exp(-X))`. -/
@[expose] def toddSeries (A : Type*) [CommRing A] [Algebra ℚ A] : PowerSeries A :=
  invOfUnit (toddDenom A) 1

@[simp]
theorem toddSeries_mul_toddDenom : toddSeries A * toddDenom A = 1 :=
  invOfUnit_mul (toddDenom A) 1 (by simp)

@[simp]
theorem constantCoeff_toddSeries : constantCoeff (toddSeries A) = 1 := by
  rw [toddSeries, constantCoeff_invOfUnit]
  simp

theorem toddSeries_mul_one_sub_exp_neg :
    toddSeries A * (1 - evalNegHom (exp A)) = X := by
  rw [← X_mul_toddDenom, mul_comm X (toddDenom A), ← mul_assoc, toddSeries_mul_toddDenom, one_mul]

theorem evalNegHom_toddDenom :
    evalNegHom (toddDenom A) = toddDenom A * exp A := by
  have h1 : X * evalNegHom (toddDenom A) = exp A - 1 := by
    have h := congrArg evalNegHom (X_mul_toddDenom (A := A))
    rw [map_mul, evalNegHom_X, map_sub, map_one, evalNegHom, rescale_rescale, neg_one_mul,
      neg_neg, rescale_one, neg_mul] at h
    simp only [RingHom.id_apply] at h
    change -(X * evalNegHom (toddDenom A)) = 1 - exp A at h
    linear_combination -h
  have h2 : X * (toddDenom A * exp A) = exp A - 1 := by
    rw [← mul_assoc, X_mul_toddDenom, sub_mul, one_mul, mul_comm (evalNegHom (exp A)),
      exp_mul_exp_neg_eq_one]
  ext n
  have heq := congrArg (coeff (n + 1)) (h1.trans h2.symm)
  simpa only [coeff_succ_X_mul] using heq

theorem evalNegHom_toddSeries :
    evalNegHom (toddSeries A) = evalNegHom (exp A) * toddSeries A := by
  have hmul : evalNegHom (toddSeries A) * (toddDenom A * exp A) = 1 := by
    rw [← evalNegHom_toddDenom, ← map_mul, toddSeries_mul_toddDenom, map_one]
  have hid : (toddDenom A * exp A) * (toddSeries A * evalNegHom (exp A)) = 1 := by
    calc
      (toddDenom A * exp A) * (toddSeries A * evalNegHom (exp A)) =
          (toddDenom A * toddSeries A) * (exp A * evalNegHom (exp A)) := by ring
      _ = 1 := by
        rw [mul_comm (toddDenom A), toddSeries_mul_toddDenom, exp_mul_exp_neg_eq_one, mul_one]
  calc
    evalNegHom (toddSeries A) =
        evalNegHom (toddSeries A) * (toddDenom A * exp A) *
          (toddSeries A * evalNegHom (exp A)) := by
      rw [mul_assoc, hid, mul_one]
    _ = evalNegHom (exp A) * toddSeries A := by
      rw [hmul, one_mul, mul_comm]

@[simp]
theorem coeff_zero_toddSeries : coeff 0 (toddSeries A) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_toddSeries]

@[simp]
theorem coeff_one_toddSeries : coeff 1 (toddSeries A) = algebraMap ℚ A (1 / 2) := by
  have h := congrArg (coeff 1) (toddSeries_mul_toddDenom (A := A))
  rw [coeff_mul, show antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide),
    coeff_one, ite_eq_right one_ne_zero, coeff_zero_toddSeries, coeff_one_toddDenom (A := A),
    coeff_zero_toddDenom (A := A), one_mul] at h
  linear_combination h

@[simp]
theorem coeff_two_toddSeries : coeff 2 (toddSeries A) = algebraMap ℚ A (1 / 12) := by
  have h := congrArg (coeff 2) (toddSeries_mul_toddDenom (A := A))
  rw [coeff_mul, show antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), coeff_one, ite_eq_right (by decide),
    coeff_zero_toddSeries, coeff_one_toddSeries, coeff_two_toddDenom (A := A),
    coeff_one_toddDenom (A := A), coeff_zero_toddDenom (A := A)] at h
  have hq : algebraMap ℚ A (1 / 12) =
      algebraMap ℚ A (1 / 2) * algebraMap ℚ A (1 / 2) - algebraMap ℚ A (1 / 6) := by
    rw [← map_mul, ← map_sub]; congr 1; norm_num
  rw [hq]
  linear_combination h

@[simp]
theorem coeff_three_toddSeries : coeff 3 (toddSeries A) = 0 := by
  have h := congrArg (coeff 3) (toddSeries_mul_toddDenom (A := A))
  rw [coeff_mul, show antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    coeff_one, ite_eq_right (by decide), coeff_zero_toddSeries, coeff_one_toddSeries,
    coeff_two_toddSeries, coeff_three_toddDenom (A := A), coeff_two_toddDenom (A := A),
    coeff_one_toddDenom (A := A), coeff_zero_toddDenom (A := A)] at h
  dsimp only at h
  have hq : algebraMap ℚ A (1 / 24) =
      algebraMap ℚ A (1 / 2) * algebraMap ℚ A (1 / 6) -
        algebraMap ℚ A (1 / 12) * algebraMap ℚ A (1 / 2) := by
    rw [← map_mul, ← map_mul, ← map_sub]; congr 1; norm_num
  linear_combination h + hq

/-- Split Todd class `∏ i, td(x_i X)` for Chern roots `x : ι → A`. -/
@[expose] def splitTodd {ι : Type*} [Fintype ι] (x : ι → A) : PowerSeries A :=
  mulGenus (toddSeries A) x

/-- Universal Todd class `td(r, c)` of an arbitrary rank-`r` bundle with Chern tuple
`c : Fin r → A`. -/
def totalTodd (r : ℕ) (c : Fin r → A) : PowerSeries A :=
  universalMulGenus (toddSeries A) r c

theorem totalTodd_esymm (r : ℕ) (x : Fin r → A) :
    totalTodd r (fun i => (Finset.univ.val.map x).esymm (i.val + 1)) = splitTodd x :=
  universalMulGenus_esymm (toddSeries A) r x

theorem totalTodd_whitney {r₁ r₂ : ℕ} (c₁ : Fin r₁ → A) (c₂ : Fin r₂ → A) :
    totalTodd (r₁ + r₂) (whitneyChernTuple c₁ c₂) = totalTodd r₁ c₁ * totalTodd r₂ c₂ :=
  universalMulGenus_whitney (toddSeries A) c₁ c₂

theorem totalTodd_map {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →+* B) (r : ℕ)
    (c : Fin r → A) : (totalTodd r c).map φ = totalTodd r (φ ∘ c) := by
  have htodd : (toddSeries A).map φ = toddSeries B := by
    have hd : (toddDenom A).map φ = toddDenom B := by
      ext n
      simp [toddDenom, RingHom.map_rat_algebraMap]
    have hmap : (toddSeries A).map φ * toddDenom B = 1 := by
      rw [← hd, ← map_mul, toddSeries_mul_toddDenom, map_one]
    calc
      (toddSeries A).map φ = (toddSeries A).map φ * (toddDenom B * toddSeries B) := by
        rw [mul_comm (toddDenom B), toddSeries_mul_toddDenom, mul_one]
      _ = ((toddSeries A).map φ * toddDenom B) * toddSeries B := by ring
      _ = toddSeries B := by rw [hmap, one_mul]
  rw [totalTodd, universalMulGenus_map, htodd, totalTodd]

private theorem splitTodd_neg {ι : Type*} [Fintype ι] (x : ι → A) :
    evalNegHom (splitTodd x) = rescale (-∑ i : ι, x i) (exp A) * splitTodd x := by
  classical
  have h1 : evalNegHom (splitTodd x) =
      ∏ i : ι, (rescale (-x i) (exp A) * rescale (x i) (toddSeries A)) := by
    simp only [splitTodd, mulGenus, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [evalNegHom, rescale_rescale, mul_comm (x i), ← rescale_rescale]
    change rescale (x i) (evalNegHom (toddSeries A)) = _
    rw [evalNegHom_toddSeries, map_mul, evalNegHom, rescale_rescale, neg_one_mul]
  rw [h1, Finset.prod_mul_distrib]
  congr 1
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_add, ih, exp_mul_exp_eq_exp_add]

private theorem aeval_X_comp_eq {r : ℕ} {R : Type*} [CommRing R] (c : Fin r → R) :
    (MvPolynomial.aeval c : MvPolynomial (Fin r) R →ₐ[R] R).toRingHom ∘ MvPolynomial.X = c :=
  funext fun i => MvPolynomial.aeval_X c i

private theorem esymm_aeval_X (r : ℕ) (A : Type*) [CommRing A] :
    (MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) A (i + 1)) :
        MvPolynomial (Fin r) A →ₐ[A] MvPolynomial (Fin r) A).toRingHom ∘ MvPolynomial.X =
      fun i : Fin r => (Finset.univ.val.map
        (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A)).esymm (i.val + 1) :=
  funext fun i => by
    dsimp only [Function.comp_apply]
    exact (MvPolynomial.aeval_X _ i).trans
      (congrFun (MvPolynomial.esymm_eq_multiset_esymm (Fin r) A) (i.val + 1))

theorem totalTodd_dual (r : ℕ) (c : Fin r → A) :
    evalNegHom (totalTodd r c) = rescale (-extendChern c 1) (exp A) * totalTodd r c := by
  ext k
  let S := MvPolynomial (Fin r) A
  let cU : Fin r → S := MvPolynomial.X
  let LHS : S := coeff k (evalNegHom (totalTodd r cU))
  let RHS : S := coeff k (rescale (-extendChern cU 1) (exp S) * totalTodd r cU)
  suffices hU : LHS = RHS by
    let ev : S →+* A := (MvPolynomial.aeval c).toRingHom
    have hevc : ev ∘ cU = c := aeval_X_comp_eq c
    have heve : (exp S).map ev = exp A := map_exp ev
    have hlhs : ev LHS = coeff k (evalNegHom (totalTodd r c)) := by
      dsimp only [LHS]
      rw [← coeff_map, evalNegHom, ← rescale_map, map_neg, map_one, totalTodd_map, hevc]
      rfl
    have he1 : ev (extendChern cU 1) = extendChern c 1 := by
      rw [extendChern_map, hevc]
    have hrhs : ev RHS = coeff k (rescale (-extendChern c 1) (exp A) * totalTodd r c) := by
      simp [RHS, ← coeff_map, map_mul, ← rescale_map, heve, totalTodd_map, he1, hevc]
    rw [← hlhs, ← hrhs, hU]
  apply splitting_principle
  let ψ : S →+* S :=
    (MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) A (i + 1))).toRingHom
  let x : Fin r → S := MvPolynomial.X
  have hψc : ψ ∘ cU = fun i => (Finset.univ.val.map x).esymm (i.val + 1) := esymm_aeval_X r A
  have hψe : (exp S).map ψ = exp S := map_exp ψ
  have hx1 : extendChern (fun i : Fin r => (Finset.univ.val.map x).esymm (i.val + 1)) 1 =
      ∑ i : Fin r, x i := by
    rw [extendChern_esymm_roots x 1, Finset.esymm_map_val, Finset.powersetCard_one,
      Finset.sum_map, Function.Embedding.coeFn_mk]
    simp
  have hψ1 : ψ (extendChern cU 1) = ∑ i : Fin r, x i := by
    rw [extendChern_map, hψc, hx1]
  change ψ LHS = ψ RHS
  simp only [LHS, RHS, ← coeff_map, map_mul, evalNegHom, ← rescale_map, map_neg, map_one, hψe,
    totalTodd_map, hψ1, hψc, totalTodd_esymm]
  exact congrArg (coeff k) (splitTodd_neg x)

omit [Algebra ℚ A] in
private theorem multiset_esymm_cons (k : ℕ) (r : A) (m : Multiset A) :
    (r ::ₘ m).esymm (k + 1) = m.esymm (k + 1) + r * m.esymm k := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map]
  simp [Multiset.esymm, Multiset.sum_map_mul_left]

private theorem coeff_splitTodd_low {ι : Type*} (x : ι → A) (s : Finset ι) :
    let T := ∏ i ∈ s, rescale (x i) (toddSeries A)
    let e1 := (s.val.map x).esymm 1
    let e2 := (s.val.map x).esymm 2
    coeff 0 T = 1 ∧
    coeff 1 T = algebraMap ℚ A (1 / 2) * e1 ∧
    coeff 2 T = algebraMap ℚ A (1 / 12) * (e1 ^ 2 + e2) ∧
    coeff 3 T = algebraMap ℚ A (1 / 24) * (e1 * e2) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he1 := Multiset.esymm_of_card_lt (s := (0 : Multiset A)) (n := 1) (by simp)
    have he2 := Multiset.esymm_of_card_lt (s := (0 : Multiset A)) (n := 2) (by simp)
    refine ⟨by simp, by simp [he1], by simp [he1, he2], by simp [he1, he2]⟩
  | insert a s ha ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    have ha1 : ((insert a s).val.map x).esymm 1 = (s.val.map x).esymm 1 + x a := by
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, multiset_esymm_cons 0,
        Multiset.esymm_zero, mul_one]
    have ha2 : ((insert a s).val.map x).esymm 2 =
        (s.val.map x).esymm 2 + x a * (s.val.map x).esymm 1 := by
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, multiset_esymm_cons 1]
    rw [Finset.prod_insert ha, ha1, ha2]
    set F := rescale (x a) (toddSeries A)
    have hF0 : coeff 0 F = 1 := by simp [F, coeff_rescale]
    have hF1 : coeff 1 F = algebraMap ℚ A (1 / 2) * x a := by simp [F, coeff_rescale, mul_comm]
    have hF2 : coeff 2 F = algebraMap ℚ A (1 / 12) * x a ^ 2 := by simp [F, coeff_rescale, mul_comm]
    have hF3 : coeff 3 F = 0 := by simp [F, coeff_rescale]
    have q12 : algebraMap ℚ A (1 / 2) * algebraMap ℚ A (1 / 2) =
        algebraMap ℚ A (1 / 12) * 2 + algebraMap ℚ A (1 / 12) := by
      rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, ← map_mul, ← map_add]; congr 1; norm_num
    have q24 : algebraMap ℚ A (1 / 2) * algebraMap ℚ A (1 / 12) = algebraMap ℚ A (1 / 24) := by
      rw [← map_mul]; congr 1; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [coeff_zero_eq_constantCoeff_apply, map_mul]
      simp [← coeff_zero_eq_constantCoeff_apply, hF0]
    · rw [coeff_mul, show antidiagonal 1 = {(0, 1), (1, 0)} by decide,
        Finset.sum_pair (by decide), hF0, h1, hF1, h0]; ring
    · rw [coeff_mul, show antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), hF0, h2, hF1, h1, hF2, h0]
      linear_combination (x a * (s.val.map x).esymm 1) * q12
    · rw [coeff_mul, show antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), hF0, h3, hF1, h2, hF2, h1, hF3, h0]
      linear_combination (x a * (s.val.map x).esymm 1 ^ 2 + x a * (s.val.map x).esymm 2 +
        x a ^ 2 * (s.val.map x).esymm 1) * q24

@[simp]
theorem coeff_zero_splitTodd {ι : Type*} [Fintype ι] (x : ι → A) :
    coeff 0 (splitTodd x) = 1 :=
  (coeff_splitTodd_low x Finset.univ).1

@[simp]
theorem coeff_one_splitTodd {ι : Type*} [Fintype ι] (x : ι → A) :
    coeff 1 (splitTodd x) = algebraMap ℚ A (1 / 2) * (Finset.univ.val.map x).esymm 1 :=
  (coeff_splitTodd_low x Finset.univ).2.1

@[simp]
theorem coeff_two_splitTodd {ι : Type*} [Fintype ι] (x : ι → A) :
    coeff 2 (splitTodd x) = algebraMap ℚ A (1 / 12) *
      ((Finset.univ.val.map x).esymm 1 ^ 2 + (Finset.univ.val.map x).esymm 2) :=
  (coeff_splitTodd_low x Finset.univ).2.2.1

@[simp]
theorem coeff_three_splitTodd {ι : Type*} [Fintype ι] (x : ι → A) :
    coeff 3 (splitTodd x) = algebraMap ℚ A (1 / 24) *
      ((Finset.univ.val.map x).esymm 1 * (Finset.univ.val.map x).esymm 2) :=
  (coeff_splitTodd_low x Finset.univ).2.2.2

private theorem totalTodd_low_coeffs (r : ℕ) (c : Fin r → A) :
    coeff 0 (totalTodd r c) = 1 ∧
    coeff 1 (totalTodd r c) = algebraMap ℚ A (1 / 2) * extendChern c 1 ∧
    coeff 2 (totalTodd r c) = algebraMap ℚ A (1 / 12) * (extendChern c 1 ^ 2 + extendChern c 2) ∧
    coeff 3 (totalTodd r c) = algebraMap ℚ A (1 / 24) * (extendChern c 1 * extendChern c 2) := by
  let S := MvPolynomial (Fin r) A
  let cU : Fin r → S := MvPolynomial.X
  suffices hU : coeff 0 (totalTodd r cU) = 1 ∧
      coeff 1 (totalTodd r cU) = algebraMap ℚ S (1 / 2) * extendChern cU 1 ∧
      coeff 2 (totalTodd r cU) =
        algebraMap ℚ S (1 / 12) * (extendChern cU 1 ^ 2 + extendChern cU 2) ∧
      coeff 3 (totalTodd r cU) =
        algebraMap ℚ S (1 / 24) * (extendChern cU 1 * extendChern cU 2) by
    let ev : S →+* A := (MvPolynomial.aeval c).toRingHom
    have hevc : ev ∘ cU = c := aeval_X_comp_eq c
    have hproj : ∀ m : ℕ, ev (coeff m (totalTodd r cU)) = coeff m (totalTodd r c) := fun m => by
      rw [← coeff_map, totalTodd_map, hevc]
    refine ⟨by rw [← hproj 0, hU.1, map_one], ?_, ?_, ?_⟩
    · rw [← hproj 1, hU.2.1, map_mul, RingHom.map_rat_algebraMap, extendChern_map, hevc]
    · rw [← hproj 2, hU.2.2.1, map_mul, map_add, map_pow, RingHom.map_rat_algebraMap,
        extendChern_map, extendChern_map, hevc]
    · rw [← hproj 3, hU.2.2.2, map_mul, map_mul, RingHom.map_rat_algebraMap,
        extendChern_map, extendChern_map, hevc]
  let ψ : S →+* S :=
    (MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) A (i + 1))).toRingHom
  let x : Fin r → S := MvPolynomial.X
  have hψc : ψ ∘ cU = fun i => (Finset.univ.val.map x).esymm (i.val + 1) := esymm_aeval_X r A
  have hsplit : ∀ m : ℕ, ψ (coeff m (totalTodd r cU)) = coeff m (splitTodd x) := fun m => by
    rw [← coeff_map, totalTodd_map, hψc, totalTodd_esymm]
  have he : ∀ m : ℕ, ψ (extendChern cU m) = (Finset.univ.val.map x).esymm m := fun m => by
    rw [extendChern_map, hψc]; exact extendChern_esymm_roots x m
  refine ⟨splitting_principle _ _ ?_, splitting_principle _ _ ?_,
    splitting_principle _ _ ?_, splitting_principle _ _ ?_⟩
  · change ψ (coeff 0 (totalTodd r cU)) = ψ 1; rw [hsplit 0, coeff_zero_splitTodd, map_one]
  · change ψ (coeff 1 (totalTodd r cU)) = ψ (algebraMap ℚ S (1 / 2) * extendChern cU 1)
    rw [hsplit 1, coeff_one_splitTodd, map_mul, RingHom.map_rat_algebraMap, he 1]
  · change ψ (coeff 2 (totalTodd r cU)) =
        ψ (algebraMap ℚ S (1 / 12) * (extendChern cU 1 ^ 2 + extendChern cU 2))
    rw [hsplit 2, coeff_two_splitTodd, map_mul, map_add, map_pow, RingHom.map_rat_algebraMap,
      he 1, he 2]
  · change ψ (coeff 3 (totalTodd r cU)) =
        ψ (algebraMap ℚ S (1 / 24) * (extendChern cU 1 * extendChern cU 2))
    rw [hsplit 3, coeff_three_splitTodd, map_mul, map_mul, RingHom.map_rat_algebraMap, he 1, he 2]

@[simp]
theorem coeff_zero_totalTodd (r : ℕ) (c : Fin r → A) : coeff 0 (totalTodd r c) = 1 :=
  (totalTodd_low_coeffs r c).1

@[simp]
theorem coeff_one_totalTodd (r : ℕ) (c : Fin r → A) :
    coeff 1 (totalTodd r c) = algebraMap ℚ A (1 / 2) * extendChern c 1 :=
  (totalTodd_low_coeffs r c).2.1

@[simp]
theorem coeff_two_totalTodd (r : ℕ) (c : Fin r → A) :
    coeff 2 (totalTodd r c) =
      algebraMap ℚ A (1 / 12) * (extendChern c 1 ^ 2 + extendChern c 2) :=
  (totalTodd_low_coeffs r c).2.2.1

@[simp]
theorem coeff_three_totalTodd (r : ℕ) (c : Fin r → A) :
    coeff 3 (totalTodd r c) =
      algebraMap ℚ A (1 / 24) * (extendChern c 1 * extendChern c 2) :=
  (totalTodd_low_coeffs r c).2.2.2

/-- **Borel–Serre / Hirzebruch identity:** for a split rank-`r` bundle with Chern roots `x`,
`td(x) · ∏ i, (1 - exp(-x_i X)) = (∏ i, x_i) X^r`. -/
theorem splitTodd_mul_alternating_exp_neg {ι : Type*} [Fintype ι] (x : ι → A) :
    splitTodd x * (∏ i : ι, (1 - rescale (-x i) (exp A))) =
      C (∏ i : ι, x i) * X ^ Fintype.card ι := by
  rw [splitTodd, mulGenus, ← Finset.prod_mul_distrib]
  have hterm : ∀ i : ι, rescale (x i) (toddSeries A) * (1 - rescale (-x i) (exp A)) =
      C (x i) * X := by
    intro i
    have h := congrArg (rescale (x i)) (toddSeries_mul_one_sub_exp_neg (A := A))
    rw [map_mul, map_sub, map_one, evalNegHom, rescale_rescale, neg_one_mul, rescale_X] at h
    exact h
  simp_rw [hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Finset.card_univ]

theorem coeff_splitTodd_mul_alternating_exp_neg {ι : Type*} [Fintype ι] (x : ι → A) (k : ℕ) :
    coeff k (splitTodd x * (∏ i : ι, (1 - rescale (-x i) (exp A)))) =
      if k = Fintype.card ι then ∏ i : ι, x i else 0 := by
  rw [splitTodd_mul_alternating_exp_neg, coeff_C_mul_X_pow]

end ToddClass

/-! ### 8. Checked Inline Examples -/

section Examples

private example :
    segreClass (fun k : ℕ => if k = 1 then (3 : ℤ) else if k = 2 then 5 else 0) 1 = -3 ∧
    segreClass (fun k : ℕ => if k = 1 then (3 : ℤ) else if k = 2 then 5 else 0) 2 = 4 ∧
    segreClass (fun k : ℕ => if k = 1 then (3 : ℤ) else if k = 2 then 5 else 0) 3 = 3 := by
  have hc3 : (fun k : ℕ => if k = 1 then (3 : ℤ) else if k = 2 then 5 else 0) 3 = 0 := rfl
  refine ⟨by simp, by simp, ?_⟩
  rw [segreClass_succ_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.zero_add, Nat.sub_zero, Nat.sub_one, Nat.pred_succ, Nat.sub_self,
    segreClass_zero, mul_one, segreClass_one, segreClass_two, hc3]
  norm_num

private example :
    twistChern 0 (fun _ : ℕ => (99 : ℤ)) 7 1 = 0 ∧
    twistChern 2 (fun k : ℕ => if k = 1 then (3 : ℤ) else if k = 2 then 5 else 0) 2 1 = 7 := by
  refine ⟨twistChern_zero_rank _ _ (by decide), ?_⟩
  rw [twistChern_one (by decide)]
  norm_num

private example :
    let x : Fin 3 → ℤ := ![2, -1, 5]
    ∑ k ∈ range 4, (Finset.univ.val.map x).esymm k * (-x 1) ^ (3 - k) = 0 := by
  simpa using chernPoly_eval_neg_eq_zero (![2, -1, 5] : Fin 3 → ℤ) 1

private example :
    let c : Fin 2 → ℚ := ![3, 2]
    coeff 2 (totalTodd 2 c) = 11 / 12 ∧ coeff 3 (totalTodd 2 c) = 1 / 4 := by
  intro c
  have h1 : extendChern c 1 = 3 := by simp [extendChern, c]
  have h2 : extendChern c 2 = 2 := by simp [extendChern, c]
  simp only [coeff_two_totalTodd, coeff_three_totalTodd, h1, h2, Algebra.algebraMap_self,
    RingHom.id_apply]
  norm_num

private example :
    let c : Fin 1 → ℚ := ![5]
    coeff 2 (totalTodd 1 c) = 25 / 12 ∧ coeff 3 (totalTodd 1 c) = 0 := by
  intro c
  have h1 : extendChern c 1 = 5 := by simp [extendChern, c]
  have h2 : extendChern c 2 = 0 := extendChern_of_gt c (by decide)
  simp only [coeff_two_totalTodd, coeff_three_totalTodd, h1, h2, Algebra.algebraMap_self,
    RingHom.id_apply]
  norm_num

private example :
    coeff 2 (splitTodd (![2, 3] : Fin 2 → ℚ) *
      ∏ i : Fin 2, (1 - rescale (-(![2, 3] : Fin 2 → ℚ) i) (exp ℚ))) = 6 := by
  rw [coeff_splitTodd_mul_alternating_exp_neg]
  norm_num

end Examples

end Cslib.AlgebraicGeometry.ChernSegre

end
