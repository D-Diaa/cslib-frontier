/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/NumberTheory/SelbergSieve.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.SelbergSieve

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selberg's Upper-Bound Sieve

This module completes the upper-bound theorem of Selberg's $\Lambda^2$ sieve
([Selberg1947]; [IwaniecKowalski2004]; [MontgomeryVaughan2007]) on top of Mathlib's
`BoundingSieve` and `SelbergSieve` structures in `Mathlib.NumberTheory.SelbergSieve`.

Mathlib defines `BoundingSieve.lambdaSquared`, `BoundingSieve.selbergTerms`, and the diagonalized
main-term quadratic form `BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq`. Here we define the
truncated Selberg denominator `selbergSum s` and the optimal weights `selbergWeights s` supported on
divisors `d ∣ s.prodPrimes` with `d ≤ √s.level`, prove Selberg's weight bound
`|selbergWeights s d| ≤ 1`, evaluate the exact diagonalized main term `(selbergSum s)⁻¹`, and
derive the upper-bound sieve inequalities with both the quadratic `d₁.lcm d₂` remainder sum and
the `3 ^ d.primeFactors.card` divisor-sum remainder bound.

## Main definitions

* `Cslib.NumberTheory.SelbergSieve.selbergSum`: truncated Selberg denominator
  `∑ l ∈ s.prodPrimes.divisors with (l : ℝ) ≤ √s.level, s.selbergTerms l`.
* `Cslib.NumberTheory.SelbergSieve.selbergWeights`: optimal `Λ²` weights supported on
  `{d ∣ s.prodPrimes | (d : ℝ) ≤ √s.level}`.

## Main results

* `Cslib.NumberTheory.SelbergSieve.one_le_selbergSum`, `selbergSum_pos`: `1 ≤ selbergSum s`.
* `Cslib.NumberTheory.SelbergSieve.selbergWeights_one`, `abs_selbergWeights_le_one`: the optimal
  weights satisfy `selbergWeights s 1 = 1` and `|selbergWeights s d| ≤ 1` for all `d`.
* `Cslib.NumberTheory.SelbergSieve.mainSum_lambdaSquared_selbergWeights`: exact main-term
  evaluation `s.mainSum (lambdaSquared (selbergWeights s)) = (selbergSum s)⁻¹`.
* `Cslib.NumberTheory.SelbergSieve.errSum_lambdaSquared_selbergWeights_le_divisor_sum`:
  error bound by `∑ d ∣ s.prodPrimes with d ≤ s.level, 3 ^ ω(d) * |s.rem d|`.
* `Cslib.NumberTheory.SelbergSieve.siftedSum_le_selberg`,
  `Cslib.NumberTheory.SelbergSieve.siftedSum_le_totalMass_div_selbergSum_add_err`,
  `Cslib.NumberTheory.SelbergSieve.siftedSum_le_totalMass_div_selbergSum_add_mul_level`:
  Selberg's upper-bound sieve theorems.

## References

* [V. Brun, *La série $1/5 + 1/7 + \dots$*][Brun1919]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
* [A. Selberg, *On an elementary method in the theory of primes*][Selberg1947]
-/

public section

namespace Cslib.NumberTheory.SelbergSieve

open scoped ArithmeticFunction.Moebius
open ArithmeticFunction BoundingSieve Finset

/-- The truncated Selberg denominator `G(√y) = ∑_{l ∣ P, l ≤ √y} g(l)`. -/
@[expose] noncomputable def selbergSum (s : SelbergSieve) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (fun (l : ℕ) => (l : ℝ) ≤ √s.level), s.selbergTerms l

/-- `1 ≤ selbergSum s`, since `l = 1` lies in the truncated divisor sum with `selbergTerms 1 = 1`
and all remaining terms are positive. -/
theorem one_le_selbergSum (s : SelbergSieve) : 1 ≤ selbergSum s := by
  have h1_mem : 1 ∈ s.prodPrimes.divisors.filter (fun (l : ℕ) => (l : ℝ) ≤ √s.level) := by
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, by simpa using Real.one_le_sqrt.mpr s.one_le_level⟩
  have hnonneg : ∀ l ∈ s.prodPrimes.divisors.filter (fun (l : ℕ) => (l : ℝ) ≤ √s.level),
      0 ≤ s.selbergTerms l := fun l hl =>
    (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)).le
  calc (1 : ℝ) = s.selbergTerms 1 := s.selbergTerms_isMultiplicative.map_one.symm
    _ ≤ selbergSum s := single_le_sum hnonneg h1_mem

/-- `selbergSum s` is strictly positive. -/
theorem selbergSum_pos (s : SelbergSieve) : 0 < selbergSum s :=
  lt_of_lt_of_le zero_lt_one (one_le_selbergSum s)

/-- `selbergSum s` is nonzero. -/
theorem selbergSum_ne_zero (s : SelbergSieve) : selbergSum s ≠ 0 :=
  (selbergSum_pos s).ne'

/-- Optimal `Λ²` weights for `SelbergSieve`: for `d ∣ P` and `d ≤ √y`,
`λ_d = μ(d) * (∏_{p ∣ d} (1 - ν(p))⁻¹) * (∑_{k ∣ P/d, d*k ≤ √y} g(k)) / selbergSum s`,
and `0` otherwise. -/
noncomputable def selbergWeights (s : SelbergSieve) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes ∧ (d : ℝ) ≤ √s.level then
    ((μ d : ℝ) * (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
      ∑ k ∈ (s.prodPrimes / d).divisors.filter (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
        s.selbergTerms k) / selbergSum s
  else 0

/-- Equation lemma for `selbergWeights`. -/
theorem selbergWeights_apply (s : SelbergSieve) (d : ℕ) :
    selbergWeights s d =
      if d ∣ s.prodPrimes ∧ (d : ℝ) ≤ √s.level then
        ((μ d : ℝ) * (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
          ∑ k ∈ (s.prodPrimes / d).divisors.filter
              (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
            s.selbergTerms k) / selbergSum s
      else 0 := by
  unfold selbergWeights
  rfl

/-- `selbergWeights s d` vanishes when `¬ d ∣ s.prodPrimes`. -/
theorem selbergWeights_eq_zero_of_not_dvd (s : SelbergSieve) {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    selbergWeights s d = 0 := by
  rw [selbergWeights_apply, ite_eq_right]
  intro h
  exact absurd h.1 hd

/-- `selbergWeights s d` vanishes when `√s.level < d`. -/
theorem selbergWeights_eq_zero_of_gt (s : SelbergSieve) {d : ℕ} (hd : √s.level < d) :
    selbergWeights s d = 0 := by
  rw [selbergWeights_apply, ite_eq_right]
  intro h
  exact absurd h.2 (not_le_of_gt hd)

/-- `selbergWeights s 1 = 1`. -/
theorem selbergWeights_one (s : SelbergSieve) : selbergWeights s 1 = 1 := by
  have hcond : (1 : ℕ) ∣ s.prodPrimes ∧ ((1 : ℕ) : ℝ) ≤ √s.level :=
    ⟨one_dvd _, by simpa using Real.one_le_sqrt.mpr s.one_le_level⟩
  rw [selbergWeights_apply, ite_eq_left hcond, moebius_apply_one]
  simp only [Int.cast_one, Nat.primeFactors_one, prod_empty, mul_one, one_mul, Nat.div_one]
  exact div_self (selbergSum_ne_zero s)

private lemma mul_sum_selbergTerms_eq (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.selbergTerms d *
        ∑ k ∈ (s.prodPrimes / d).divisors.filter (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
          s.selbergTerms k =
      ∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
        if d ∣ m then s.selbergTerms m else 0 := by
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 hd)
  have hcop : ∀ k ∈ (s.prodPrimes / d).divisors, d.Coprime k := fun k hk =>
    (Nat.coprime_of_squarefree_mul
      ((Nat.mul_div_cancel' hd).symm ▸ s.prodPrimes_squarefree)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hk)
  rw [mul_sum, ← sum_filter]
  refine sum_nbij' (fun k => d * k) (fun m => m / d) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk_div, hk_le⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_of_dvd_div hd (Nat.dvd_of_mem_divisors hk_div), hP0⟩, hk_le⟩, dvd_mul_right d k⟩
  · intro m hm
    obtain ⟨hm_fil, hdm⟩ := mem_filter.mp hm
    obtain ⟨hm_div, hm_le⟩ := mem_filter.mp hm_fil
    have hmP : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hm_div
    have hdiv_dvd : m / d ∣ s.prodPrimes / d :=
      Nat.dvd_of_mul_dvd_mul_left hd_pos (by rwa [Nat.mul_div_cancel' hdm, Nat.mul_div_cancel' hd])
    have hdiv0 : s.prodPrimes / d ≠ 0 :=
      Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hd⟩
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv_dvd, hdiv0⟩, ?_⟩
    simpa [Nat.mul_div_cancel' hdm] using hm_le
  · intro k _
    exact Nat.mul_div_cancel_left k hd_pos
  · intro m hm
    exact Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intro k hk
    exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
      (hcop k (mem_filter.mp hk).1)).symm

private lemma nu_mul_selbergWeights_eq (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.nu d * selbergWeights s d =
      (μ d : ℝ) * (∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
        if d ∣ m then s.selbergTerms m else 0) / selbergSum s := by
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  by_cases hdz : (d : ℝ) ≤ √s.level
  · rw [selbergWeights_apply, ite_eq_left ⟨hd, hdz⟩, mul_div_assoc']
    congr 1
    have hmul : s.nu d * ((μ d : ℝ) * (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
          ∑ k ∈ (s.prodPrimes / d).divisors.filter
              (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
            s.selbergTerms k) =
        (μ d : ℝ) * (s.selbergTerms d *
          ∑ k ∈ (s.prodPrimes / d).divisors.filter
              (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
            s.selbergTerms k) := by
      rw [s.selbergTerms_apply d]
      ring
    rw [hmul, mul_sum_selbergTerms_eq s hd]
  · rw [selbergWeights_eq_zero_of_gt s (lt_of_not_ge hdz), mul_zero, eq_comm]
    have hzero : ∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
        (if d ∣ m then s.selbergTerms m else 0) = 0 := by
      refine sum_eq_zero fun m hm => ?_
      split_ifs with hdm
      · obtain ⟨hm_div, hm_le⟩ := mem_filter.mp hm
        have hm0 : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0
          (Nat.dvd_of_mem_divisors hm_div))
        have hdm_real : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm0 hdm
        exact absurd (hdm_real.trans hm_le) hdz
      · rfl
    rw [hzero, mul_zero, zero_div]

private lemma sum_dvd_moebius_eq_ite {m l : ℕ} (hm : Squarefree m) (hm0 : m ≠ 0) (hlm : l ∣ m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℝ) else 0) = if m = l then (μ l : ℝ) else 0 := by
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hlm
  have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
  have hml0 : m / l ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hl0, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hlm⟩
  have hcop : ∀ r ∈ (m / l).divisors, l.Coprime r := fun r hr =>
    (Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hlm).symm ▸ hm)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hr)
  rw [← sum_filter]
  have hbij : ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) =
      ∑ r ∈ (m / l).divisors, (μ (l * r) : ℝ) := by
    refine sum_nbij' (fun d => d / l) (fun r => l * r) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd_div, hld⟩ := mem_filter.mp hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd_div
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hl_pos
        (by rwa [Nat.mul_div_cancel' hld, Nat.mul_div_cancel' hlm]), hml0⟩
    · intro r hr
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_of_dvd_div hlm (Nat.dvd_of_mem_divisors hr), hm0⟩, dvd_mul_right l r⟩
    · intro d hd
      exact Nat.mul_div_cancel' (mem_filter.mp hd).2
    · intro r _
      exact Nat.mul_div_cancel_left r hl_pos
    · intro d hd
      rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]
  rw [hbij]
  have hsum_r : ∑ r ∈ (m / l).divisors, (μ (l * r) : ℝ) =
      (μ l : ℝ) * ∑ r ∈ (m / l).divisors, (μ r : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime (hcop r hr)]
  have hzeta : ∑ r ∈ (m / l).divisors, (μ r : ℝ) = if m / l = 1 then 1 else 0 := by
    have h1 := congrArg (fun (f : ArithmeticFunction ℤ) => (f (m / l) : ℝ)) moebius_mul_coe_zeta
    rw [coe_mul_zeta_apply, Int.cast_sum] at h1
    simpa [ArithmeticFunction.one_apply] using h1
  rw [hsum_r, hzeta]
  by_cases hml1 : m = l
  · subst hml1
    rw [Nat.div_self (Nat.pos_of_ne_zero hm0), ite_eq_left rfl, ite_eq_left rfl, mul_one]
  · have hne1 : m / l ≠ 1 := fun h => hml1 (by rw [← Nat.mul_div_cancel' hlm, h, mul_one])
    rw [ite_eq_right hne1, ite_eq_right hml1, mul_zero]

private lemma sum_selberg_inner_eq (s : SelbergSieve) {l : ℕ} :
    ∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
        s.selbergTerms m * ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      ∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
        if m = l then (μ l : ℝ) * s.selbergTerms l else 0 := by
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  refine sum_congr rfl fun m hm => ?_
  have hmP : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (mem_filter.mp hm).1
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hmP
  have hsub : ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      ∑ d ∈ m.divisors, if l ∣ d then (μ d : ℝ) else 0 := by
    rw [← sum_filter]
    have hfil : (s.prodPrimes.divisors.filter fun d => l ∣ d ∧ d ∣ m) =
        m.divisors.filter (l ∣ ·) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, ne_eq, hm0, not_false_eq_true, and_true, hP0]
      exact ⟨fun ⟨_, hld, hdm⟩ => ⟨hdm, hld⟩, fun ⟨hdm, hld⟩ => ⟨hdm.trans hmP, hld, hdm⟩⟩
    rw [hfil, sum_filter]
  rw [hsub]
  by_cases hlm : l ∣ m
  · rw [sum_dvd_moebius_eq_ite (s.squarefree_of_dvd_prodPrimes hmP) hm0 hlm]
    split_ifs with hml
    · subst hml; ring
    · rw [mul_zero]
  · have hne : m ≠ l := fun h => hlm (h ▸ dvd_rfl)
    have h0 : ∑ d ∈ m.divisors, (if l ∣ d then (μ d : ℝ) else 0) = 0 :=
      sum_eq_zero fun d hd => ite_eq_right fun hld =>
        hlm (hld.trans (Nat.dvd_of_mem_divisors hd))
    rw [h0, mul_zero, ite_eq_right hne]

private lemma linear_term_selbergWeights (s : SelbergSieve) {l : ℕ} (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s d else 0) =
      if (l : ℝ) ≤ √s.level then (μ l : ℝ) * s.selbergTerms l / selbergSum s else 0 := by
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  calc ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * selbergWeights s d else 0)
      = ∑ d ∈ s.prodPrimes.divisors,
          ∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
            (if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m else 0) / selbergSum s := by
        refine sum_congr rfl fun d hd => ?_
        by_cases hld : l ∣ d
        · rw [ite_eq_left hld, nu_mul_selbergWeights_eq s (Nat.dvd_of_mem_divisors hd),
            mul_sum, sum_div]
          refine sum_congr rfl fun m _ => ?_
          by_cases hdm : d ∣ m <;> simp [hld, hdm]
        · rw [ite_eq_right hld]
          exact (sum_eq_zero fun m _ => by simp [hld]).symm
    _ = (∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
          s.selbergTerms m * ∑ d ∈ s.prodPrimes.divisors,
            if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) / selbergSum s := by
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum, sum_div]
        refine sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
    _ = (∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
          if m = l then (μ l : ℝ) * s.selbergTerms l else 0) / selbergSum s := by
        rw [sum_selberg_inner_eq]
    _ = if (l : ℝ) ≤ √s.level then (μ l : ℝ) * s.selbergTerms l / selbergSum s else 0 := by
        by_cases hlz : (l : ℝ) ≤ √s.level
        · have hl_mem : l ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level) :=
            mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hl, hP0⟩, hlz⟩
          rw [ite_eq_left hlz]
          congr 1
          simpa [eq_comm] using sum_ite_eq_of_mem'
            (s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level)) l
            (fun _ => (μ l : ℝ) * s.selbergTerms l) hl_mem
        · rw [ite_eq_right hlz, sum_eq_zero, zero_div]
          intro m hm
          exact ite_eq_right fun hml => hlz (by rw [← hml]; exact (mem_filter.mp hm).2)

/-- The exact diagonalized main term for Selberg's optimal weights is `(selbergSum s)⁻¹`. -/
theorem mainSum_lambdaSquared_selbergWeights (s : SelbergSieve) :
    s.mainSum (lambdaSquared (selbergWeights s)) = (selbergSum s)⁻¹ := by
  rw [mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
          (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s d else 0) ^ 2
      = ∑ l ∈ s.prodPrimes.divisors.filter (fun (l : ℕ) => (l : ℝ) ≤ √s.level),
          s.selbergTerms l / (selbergSum s) ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl fun l hl => ?_
        have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
        rw [linear_term_selbergWeights s hlP]
        split_ifs
        · have hμ : ((μ l : ℝ)) ^ 2 = 1 := by
            exact_mod_cast moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hlP)
          have hg : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
          field_simp [hg, selbergSum_ne_zero s]
          rw [hμ]
        · simp
    _ = (selbergSum s)⁻¹ := by
        rw [← sum_div, ← selbergSum]
        have hS : selbergSum s ≠ 0 := selbergSum_ne_zero s
        field_simp [hS]

private lemma prod_one_sub_nu_inv_mul_sum_le (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
        ∑ k ∈ (s.prodPrimes / d).divisors.filter (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
          s.selbergTerms k ≤ selbergSum s := by
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hd
  have hcop_P : d.Coprime (s.prodPrimes / d) :=
    Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hd).symm ▸ s.prodPrimes_squarefree)
  have hprod_eq : ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ = ∑ m ∈ d.divisors, s.selbergTerms m := by
    have h1 := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
    rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hP0 hd, s.selbergTerms_apply d,
      mul_right_comm, mul_inv_cancel₀ (s.nu_ne_zero hd), one_mul] at h1
    exact h1.symm
  rw [hprod_eq, sum_mul_sum, ← sum_product']
  calc ∑ x ∈ d.divisors ×ˢ
          ((s.prodPrimes / d).divisors.filter (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level)),
          s.selbergTerms x.1 * s.selbergTerms x.2
      = ∑ x ∈ d.divisors ×ˢ
          ((s.prodPrimes / d).divisors.filter (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level)),
          s.selbergTerms (x.1 * x.2) := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨hm, hk⟩ := mem_product.mp hx
        have hmk : x.1.Coprime x.2 :=
          (hcop_P.coprime_dvd_left (Nat.dvd_of_mem_divisors hm)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors (mem_filter.mp hk).1)
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hmk).symm
    _ ≤ selbergSum s := by
        rw [selbergSum]
        refine sum_le_sum_of_injOn (fun x => x.1 * x.2) ?_ ?_ ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ heq
          dsimp only at heq
          obtain ⟨hm₁, hk₁⟩ := mem_product.mp hx₁
          obtain ⟨hm₂, hk₂⟩ := mem_product.mp hx₂
          have hm₁d : x₁.1 ∣ d := Nat.dvd_of_mem_divisors hm₁
          have hm₂d : x₂.1 ∣ d := Nat.dvd_of_mem_divisors hm₂
          have hk₁P : x₁.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (mem_filter.mp hk₁).1
          have hk₂P : x₂.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (mem_filter.mp hk₂).1
          have h12 : x₁.1 ∣ x₂.1 :=
            ((hcop_P.coprime_dvd_left hm₁d).coprime_dvd_right hk₂P).dvd_of_dvd_mul_right
              (heq ▸ dvd_mul_right x₁.1 x₁.2)
          have h21 : x₂.1 ∣ x₁.1 :=
            ((hcop_P.coprime_dvd_left hm₂d).coprime_dvd_right hk₁P).dvd_of_dvd_mul_right
              (heq.symm ▸ dvd_mul_right x₂.1 x₂.2)
          have hf : x₁.1 = x₂.1 := Nat.dvd_antisymm h12 h21
          have hx1_pos : 0 < x₁.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd0 hm₁d)
          exact Prod.ext hf (mul_left_cancel₀ hx1_pos.ne' (hf ▸ heq))
        · rw [image_subset_iff]
          intro x hx
          obtain ⟨hm, hk⟩ := mem_product.mp hx
          obtain ⟨hk_div, hk_le⟩ := mem_filter.mp hk
          have hm_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hm
          have hk_dvd : x.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors hk_div
          refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hP0⟩, ?_⟩
          · exact (mul_dvd_mul hm_dvd hk_dvd).trans (Nat.mul_div_cancel' hd).dvd
          · have hm_le_d : x.1 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hm_dvd
            exact (Nat.cast_le.mpr (Nat.mul_le_mul_right x.2 hm_le_d)).trans hk_le
        · intro _ _
          exact le_rfl
        · intro n hn _
          exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hn).1)).le

/-- Selberg's weight bound: `|selbergWeights s d| ≤ 1` for every `d : ℕ`. -/
theorem abs_selbergWeights_le_one (s : SelbergSieve) (d : ℕ) :
    |selbergWeights s d| ≤ 1 := by
  by_cases hcond : d ∣ s.prodPrimes ∧ (d : ℝ) ≤ √s.level
  · obtain ⟨hd, hdz⟩ := hcond
    let T := (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
      ∑ k ∈ (s.prodPrimes / d).divisors.filter
          (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
        s.selbergTerms k
    have hT_nonneg : 0 ≤ T := by
      refine mul_nonneg (prod_nonneg fun p hp => ?_) (sum_nonneg fun k hk =>
        (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors (mem_filter.mp hk).1).trans
          (Nat.div_dvd_of_dvd hd))).le)
      have hp_dvd : p ∣ s.prodPrimes := (Nat.dvd_of_mem_primeFactors hp).trans hd
      exact inv_nonneg.mpr (sub_nonneg.mpr (s.nu_lt_one_of_prime p
        (Nat.prime_of_mem_primeFactors hp) hp_dvd).le)
    have hT_le : T ≤ selbergSum s := prod_one_sub_nu_inv_mul_sum_le s hd
    have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    rw [selbergWeights_apply, ite_eq_left ⟨hd, hdz⟩, abs_div, mul_assoc, abs_mul,
      abs_of_nonneg (selbergSum_pos s).le, abs_of_nonneg hT_nonneg]
    calc |(μ d : ℝ)| * T / selbergSum s
        ≤ 1 * selbergSum s / selbergSum s :=
          div_le_div_of_nonneg_right (mul_le_mul hμ hT_le hT_nonneg zero_le_one)
            (selbergSum_pos s).le
      _ = 1 := by rw [one_mul, div_self (selbergSum_ne_zero s)]
  · rw [selbergWeights_apply, ite_eq_right hcond, abs_zero]
    exact zero_le_one

private lemma divisors_prime_mul {p m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0) (_hpm : ¬ p ∣ m) :
    (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
  ext d
  simp only [mem_union, mem_image, Nat.mem_divisors, mul_ne_zero_iff, hp.ne_zero, hm0,
    and_true, ne_eq, not_false_eq_true]
  constructor
  · intro hd
    by_cases hpd : p ∣ d
    · right
      exact ⟨d / p, Nat.dvd_of_mul_dvd_mul_left hp.pos (by rwa [Nat.mul_div_cancel' hpd]),
        Nat.mul_div_cancel' hpd⟩
    · left
      exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
  · rintro (hd | ⟨r, hr, rfl⟩)
    · exact hd.trans (dvd_mul_left m p)
    · exact mul_dvd_mul_left p hr

private lemma lcm_prime_mul_left {p d₁ d₂ : ℕ} (hp : p.Prime) (hd₁ : ¬ p ∣ d₁) (hd₂ : ¬ p ∣ d₂) :
    (p * d₁).lcm d₂ = p * d₁.lcm d₂ := by
  have hcop : Nat.Coprime p (d₁.lcm d₂) := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    rcases hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul d₁ d₂)) with h1 | h2
    · exact hd₁ h1
    · exact hd₂ h2
  refine Nat.dvd_antisymm ?_ ?_
  · exact Nat.lcm_dvd (mul_dvd_mul_left p (Nat.dvd_lcm_left d₁ d₂))
      ((Nat.dvd_lcm_right d₁ d₂).trans (dvd_mul_left _ p))
  · exact hcop.mul_dvd_of_dvd_of_dvd ((dvd_mul_right p d₁).trans (Nat.dvd_lcm_left _ _))
      (Nat.lcm_dvd ((dvd_mul_left d₁ p).trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _))

private lemma card_lcm_eq_three_pow_aux {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ d₁ ∈ (∏ p ∈ S, p).divisors, ∑ d₂ ∈ (∏ p ∈ S, p).divisors,
      (if ∏ p ∈ S, p = d₁.lcm d₂ then (1 : ℝ) else 0) = (3 : ℝ) ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    set m := ∏ q ∈ S, q
    have hm0 : m ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hS' q hq).ne_zero
    have hpm : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp <| Nat.Coprime.prod_right fun q hq =>
      hp.coprime_iff_not_dvd.mpr fun h =>
        hpS (((hS' q hq).dvd_iff_eq hp.ne_one).mp h ▸ hq)
    have hdiv_eq : ∏ q ∈ insert p S, q = p * m := prod_insert hpS
    have hdiv_mul := divisors_prime_mul hp hm0 hpm
    have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
      rw [disjoint_left]
      intro d hd him
      obtain ⟨r, _, rfl⟩ := mem_image.mp him
      exact hpm ((dvd_mul_right p r).trans (Nat.dvd_of_mem_divisors hd))
    have hinj : Function.Injective (fun r : ℕ => p * r) := fun _ _ h =>
      mul_left_cancel₀ hp.ne_zero h
    have hnd : ∀ r ∈ m.divisors, ¬ p ∣ r := fun r hr hpr =>
      hpm (hpr.trans (Nat.dvd_of_mem_divisors hr))
    have h00 : ∑ d₁ ∈ m.divisors, ∑ d₂ ∈ m.divisors,
        (if p * m = d₁.lcm d₂ then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun d₁ hd₁ => sum_eq_zero fun d₂ hd₂ => ite_eq_right fun heq => hpm <|
        Nat.dvd_trans (dvd_mul_right p m) (by
          rw [heq]
          exact Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd₁) (Nat.dvd_of_mem_divisors hd₂))
    have h10 : ∑ d₁ ∈ m.divisors, ∑ d₂ ∈ m.divisors,
        (if p * m = (p * d₁).lcm d₂ then (1 : ℝ) else 0) = (3 : ℝ) ^ S.card := by
      rw [← ih hS']
      refine sum_congr rfl fun d₁ hd₁ => sum_congr rfl fun d₂ hd₂ => ?_
      simp only [lcm_prime_mul_left hp (hnd d₁ hd₁) (hnd d₂ hd₂), mul_left_cancel_iff_of_pos hp.pos]
    have h01 : ∑ d₁ ∈ m.divisors, ∑ d₂ ∈ m.divisors,
        (if p * m = d₁.lcm (p * d₂) then (1 : ℝ) else 0) = (3 : ℝ) ^ S.card := by
      rw [← ih hS']
      refine sum_congr rfl fun d₁ hd₁ => sum_congr rfl fun d₂ hd₂ => ?_
      simp only [Nat.lcm_comm d₁ (p * d₂), lcm_prime_mul_left hp (hnd d₂ hd₂) (hnd d₁ hd₁),
        mul_left_cancel_iff_of_pos hp.pos, Nat.lcm_comm d₂ d₁]
    have h11 : ∑ d₁ ∈ m.divisors, ∑ d₂ ∈ m.divisors,
        (if p * m = (p * d₁).lcm (p * d₂) then (1 : ℝ) else 0) = (3 : ℝ) ^ S.card := by
      rw [← ih hS']
      refine sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => ?_
      simp only [Nat.lcm_mul_left, mul_left_cancel_iff_of_pos hp.pos]
    rw [hdiv_eq, hdiv_mul, sum_union hdisj, sum_image (fun _ _ _ _ h => hinj h)]
    simp_rw [sum_union hdisj, sum_image (fun _ _ _ _ h => hinj h), sum_add_distrib]
    rw [h00, h10, h01, h11, card_insert_of_notMem hpS]
    ring

private lemma card_lcm_eq_three_pow {d : ℕ} (hd : Squarefree d) :
    ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, (if d = d₁.lcm d₂ then (1 : ℝ) else 0) =
      (3 : ℝ) ^ d.primeFactors.card := by
  have hS : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have h := card_lcm_eq_three_pow_aux hS
  rwa [Nat.prod_primeFactors_of_squarefree hd] at h

private lemma abs_lambdaSquared_selbergWeights_le (s : SelbergSieve) (d : ℕ) :
    |lambdaSquared (selbergWeights s) d| ≤
      if (d : ℝ) ≤ s.level then
        ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, (if d = d₁.lcm d₂ then (1 : ℝ) else 0)
      else 0 := by
  rw [lambdaSquared]
  by_cases hd_le : (d : ℝ) ≤ s.level
  · rw [ite_eq_left hd_le]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d₁ _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d₂ _ => ?_)
    split_ifs with h
    · rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (abs_selbergWeights_le_one s d₁)
        (abs_selbergWeights_le_one s d₂) (abs_nonneg _) zero_le_one
    · rw [abs_zero]
  · rw [ite_eq_right hd_le]
    have hzero : ∀ d₁ ∈ d.divisors, ∀ d₂ ∈ d.divisors,
        (if d = d₁.lcm d₂ then selbergWeights s d₁ * selbergWeights s d₂ else 0) = 0 := by
      intro d₁ hd₁ d₂ hd₂
      split_ifs with hlcm
      · by_cases hd1z : (d₁ : ℝ) ≤ √s.level
        · by_cases hd2z : (d₂ : ℝ) ≤ √s.level
          · have hd1_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
            have hd2_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
            have hnat : d ≤ d₁ * d₂ :=
              hlcm ▸ Nat.le_of_dvd (Nat.mul_pos hd1_pos hd2_pos) (Nat.lcm_dvd_mul d₁ d₂)
            have hlcm_le : (d : ℝ) ≤ (d₁ : ℝ) * d₂ := by exact_mod_cast hnat
            have hsq : √s.level * √s.level = s.level :=
              Real.mul_self_sqrt (zero_le_one.trans s.one_le_level)
            exact absurd (hlcm_le.trans ((mul_le_mul hd1z hd2z (Nat.cast_nonneg _)
              (Real.sqrt_nonneg _)).trans_eq hsq)) hd_le
          · rw [selbergWeights_eq_zero_of_gt s (lt_of_not_ge hd2z), mul_zero]
        · rw [selbergWeights_eq_zero_of_gt s (lt_of_not_ge hd1z), zero_mul]
      · rfl
    rw [sum_eq_zero (fun d₁ hd₁ => sum_eq_zero (fun d₂ hd₂ => hzero d₁ hd₁ d₂ hd₂)), abs_zero]

/-- The error sum for Selberg's weights is bounded by the `3 ^ ω(d)`-weighted divisor sum up to
`s.level`. -/
theorem errSum_lambdaSquared_selbergWeights_le_divisor_sum (s : SelbergSieve) :
    s.errSum (lambdaSquared (selbergWeights s)) ≤
      ∑ d ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ s.level),
        (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
  rw [errSum, sum_filter]
  refine sum_le_sum fun d hd => ?_
  have hd_sq : Squarefree d := s.squarefree_of_mem_divisors_prodPrimes hd
  have hbd := abs_lambdaSquared_selbergWeights_le s d
  split_ifs with hd_le
  · rw [ite_eq_left hd_le, card_lcm_eq_three_pow hd_sq] at hbd
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  · rw [ite_eq_right hd_le] at hbd
    have h0 : |lambdaSquared (selbergWeights s) d| = 0 := le_antisymm hbd (abs_nonneg _)
    rw [h0, zero_mul]

/-- **Selberg's Upper-Bound Sieve (divisor-weighted remainder)**: for any `SelbergSieve` `s`,
`s.siftedSum ≤ s.totalMass / selbergSum s + ∑_{d ∣ P, d ≤ y} 3 ^ ω(d) * |s.rem d|`. -/
theorem siftedSum_le_selberg (s : SelbergSieve) :
    s.siftedSum ≤ s.totalMass / selbergSum s +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ s.level),
        (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
  have hupper := upperMoebius_lambdaSquared (selbergWeights s) (selbergWeights_one s)
  have hbase := s.siftedSum_le_mainSum_errSum_of_upperMoebius _ hupper
  rw [mainSum_lambdaSquared_selbergWeights, ← div_eq_mul_inv] at hbase
  exact hbase.trans (add_le_add_right (errSum_lambdaSquared_selbergWeights_le_divisor_sum s) _)

private lemma abs_lambdaSquared_selbergWeights_inner_le (s : SelbergSieve) {d : ℕ}
    (hd : d ∈ s.prodPrimes.divisors) (d₁ : ℕ) (hd₁ : d₁ ∈ d.divisors) :
    |∑ d₂ ∈ d.divisors, if d = d₁.lcm d₂ then selbergWeights s d₁ * selbergWeights s d₂ else 0| ≤
      if d₁ ∈ s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level) then
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level),
          (if d = d₁.lcm d₂ then (1 : ℝ) else 0)
      else 0 := by
  let D := s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level)
  have hsub : d.divisors ⊆ s.prodPrimes.divisors :=
    Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  split_ifs with hd1D
  · calc ∑ d₂ ∈ d.divisors,
            |if d = d₁.lcm d₂ then selbergWeights s d₁ * selbergWeights s d₂ else 0|
        ≤ ∑ d₂ ∈ d.divisors, if d₂ ∈ D then (if d = d₁.lcm d₂ then (1 : ℝ) else 0) else 0 := by
          refine sum_le_sum fun d₂ hd₂ => ?_
          split_ifs with hlcm hd2D
          · rw [abs_mul]
            simpa only [one_mul] using mul_le_mul (abs_selbergWeights_le_one s d₁)
              (abs_selbergWeights_le_one s d₂) (abs_nonneg _) zero_le_one
          · have h0 : selbergWeights s d₂ = 0 := selbergWeights_eq_zero_of_gt s
              (lt_of_not_ge fun hle => hd2D (mem_filter.mpr ⟨hsub hd₂, hle⟩))
            simp [h0]
          · simp
          · simp
      _ ≤ ∑ d₂ ∈ s.prodPrimes.divisors,
            if d₂ ∈ D then (if d = d₁.lcm d₂ then (1 : ℝ) else 0) else 0 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num
      _ = ∑ d₂ ∈ D, if d = d₁.lcm d₂ then (1 : ℝ) else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]
  · refine (sum_le_sum fun d₂ _ => ?_).trans_eq (sum_const_zero)
    split_ifs with hlcm
    · have h0 : selbergWeights s d₁ = 0 := selbergWeights_eq_zero_of_gt s
        (lt_of_not_ge fun hle => hd1D (mem_filter.mpr ⟨hsub hd₁, hle⟩))
      simp [h0]
    · simp

private lemma abs_lambdaSquared_selbergWeights_le_sum_cutoff (s : SelbergSieve) {d : ℕ}
    (hd : d ∈ s.prodPrimes.divisors) :
    |lambdaSquared (selbergWeights s) d| ≤
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level),
          if d = d₁.lcm d₂ then (1 : ℝ) else 0 := by
  let D := s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level)
  have hsub : d.divisors ⊆ s.prodPrimes.divisors :=
    Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd)
  rw [lambdaSquared]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d₁ ∈ d.divisors,
          |∑ d₂ ∈ d.divisors,
            if d = d₁.lcm d₂ then selbergWeights s d₁ * selbergWeights s d₂ else 0|
      ≤ ∑ d₁ ∈ d.divisors, (if d₁ ∈ D then ∑ d₂ ∈ D, if d = d₁.lcm d₂ then (1 : ℝ) else 0 else 0) :=
        sum_le_sum fun d₁ hd₁ => abs_lambdaSquared_selbergWeights_inner_le s hd d₁ hd₁
    _ ≤ ∑ d₁ ∈ s.prodPrimes.divisors,
          (if d₁ ∈ D then ∑ d₂ ∈ D, if d = d₁.lcm d₂ then (1 : ℝ) else 0 else 0) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
          split_ifs
          · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
          · exact le_rfl
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, if d = d₁.lcm d₂ then (1 : ℝ) else 0 := by
        rw [← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        rw [filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]

/-- Quadratic-sum remainder bound for Selberg's weights over divisors `d₁, d₂ ≤ √s.level`. -/
theorem errSum_lambdaSquared_selbergWeights_le (s : SelbergSieve) :
    s.errSum (lambdaSquared (selbergWeights s)) ≤
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level),
          |s.rem (d₁.lcm d₂)| := by
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  let D := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level)
  calc s.errSum (lambdaSquared (selbergWeights s))
      ≤ ∑ d ∈ s.prodPrimes.divisors,
          (∑ d₁ ∈ D, ∑ d₂ ∈ D, if d = d₁.lcm d₂ then (1 : ℝ) else 0) * |s.rem d| :=
        sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
          (abs_lambdaSquared_selbergWeights_le_sum_cutoff s hd) (abs_nonneg _)
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, |s.rem (d₁.lcm d₂)| := by
        simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
        rw [sum_comm]
        refine sum_congr rfl fun d₁ hd₁ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun d₂ hd₂ => ?_
        have hlcmP : d₁.lcm d₂ ∈ s.prodPrimes.divisors := Nat.mem_divisors.mpr
          ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1)
            (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1), hP0⟩
        exact sum_ite_eq_of_mem' s.prodPrimes.divisors (d₁.lcm d₂) (fun x => |s.rem x|) hlcmP

/-- **Selberg's Upper-Bound Sieve (quadratic remainder)**: for any `SelbergSieve` `s`,
`s.siftedSum ≤ s.totalMass / selbergSum s + ∑_{d₁, d₂ ∣ P, ≤ √y} |s.rem (d₁.lcm d₂)|`. -/
theorem siftedSum_le_totalMass_div_selbergSum_add_err (s : SelbergSieve) :
    s.siftedSum ≤ s.totalMass / selbergSum s +
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level),
          |s.rem (d₁.lcm d₂)| := by
  have hupper := upperMoebius_lambdaSquared (selbergWeights s) (selbergWeights_one s)
  have hbase := s.siftedSum_le_mainSum_errSum_of_upperMoebius _ hupper
  rw [mainSum_lambdaSquared_selbergWeights, ← div_eq_mul_inv] at hbase
  exact hbase.trans (add_le_add_right (errSum_lambdaSquared_selbergWeights_le s) _)

/-- Uniform-remainder specialization of Selberg's sieve: if `|s.rem d| ≤ R` for all `d ∣ P` with
`d ≤ s.level`, then `s.siftedSum ≤ s.totalMass / selbergSum s + R * s.level`. -/
theorem siftedSum_le_totalMass_div_selbergSum_add_mul_level (s : SelbergSieve) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ d, d ∣ s.prodPrimes → (d : ℝ) ≤ s.level → |s.rem d| ≤ R) :
    s.siftedSum ≤ s.totalMass / selbergSum s + R * s.level := by
  let D := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level)
  have hD_sub : D ⊆ Icc 1 ⌊√s.level⌋₊ := by
    intro d hd
    obtain ⟨hd_div, hd_le⟩ := mem_filter.mp hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero
      (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd_div))
    exact mem_Icc.mpr ⟨hd0, Nat.le_floor hd_le⟩
  have hD_card : (D.card : ℝ) ≤ √s.level := by
    calc (D.card : ℝ) ≤ ((Icc 1 ⌊√s.level⌋₊).card : ℝ) := Nat.cast_le.mpr (card_le_card hD_sub)
      _ = (⌊√s.level⌋₊ : ℝ) := by simp
      _ ≤ √s.level := Nat.floor_le (Real.sqrt_nonneg _)
  have herr : ∑ d₁ ∈ D, ∑ d₂ ∈ D, |s.rem (d₁.lcm d₂)| ≤ R * s.level := by
    have hterm : ∀ d₁ ∈ D, ∀ d₂ ∈ D, |s.rem (d₁.lcm d₂)| ≤ R := by
      intro d₁ hd₁ d₂ hd₂
      obtain ⟨hd1_div, hd1_le⟩ := mem_filter.mp hd₁
      obtain ⟨hd2_div, hd2_le⟩ := mem_filter.mp hd₂
      have hlcmP : d₁.lcm d₂ ∣ s.prodPrimes :=
        Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd1_div) (Nat.dvd_of_mem_divisors hd2_div)
      have hlcm_le : (d₁.lcm d₂ : ℝ) ≤ s.level := by
        have hd1_pos : 0 < d₁ := Nat.pos_of_ne_zero
          (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd1_div))
        have hd2_pos : 0 < d₂ := Nat.pos_of_ne_zero
          (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd2_div))
        have hnat : d₁.lcm d₂ ≤ d₁ * d₂ :=
          Nat.le_of_dvd (Nat.mul_pos hd1_pos hd2_pos) (Nat.lcm_dvd_mul d₁ d₂)
        have h1 : (d₁.lcm d₂ : ℝ) ≤ (d₁ : ℝ) * d₂ := by exact_mod_cast hnat
        calc (d₁.lcm d₂ : ℝ) ≤ (d₁ : ℝ) * d₂ := h1
          _ ≤ √s.level * √s.level :=
            mul_le_mul hd1_le hd2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
          _ = s.level := Real.mul_self_sqrt (zero_le_one.trans s.one_le_level)
      exact hR (d₁.lcm d₂) hlcmP hlcm_le
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, |s.rem (d₁.lcm d₂)|
        ≤ ∑ _ ∈ D, ∑ _ ∈ D, R :=
          sum_le_sum fun d₁ hd₁ => sum_le_sum fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
      _ = (D.card : ℝ) * (D.card : ℝ) * R := by simp [mul_assoc]
      _ ≤ √s.level * √s.level * R := by gcongr
      _ = R * s.level := by
          rw [Real.mul_self_sqrt (zero_le_one.trans s.one_le_level), mul_comm]
  exact (siftedSum_le_totalMass_div_selbergSum_add_err s).trans
    (add_le_add le_rfl herr)

end Cslib.NumberTheory.SelbergSieve
