/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/NumberTheory/SelbergSieve.lean`)

public import CslibFrontier.Foundations.NumberTheory.SelbergSieve.DenominatorBounds

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Brun–Titchmarsh Theorem via Selberg's Sieve

This module derives the explicit non-asymptotic and classical `(2 + ε)` asymptotic
Brun–Titchmarsh upper bounds for primes in arithmetic progressions and short intervals from
Selberg's $\Lambda^2$ sieve ([Selberg1947]; [IwaniecKowalski2004]; [MontgomeryVaughan2007]).

## Main results

* `Cslib.NumberTheory.SelbergSieve.card_primes_Ioc_mod_le_of_level`: for any modulus `q ≥ 1`,
  `a M N : ℕ`, and sieve level `y > 1`,
  `#{p ∈ (M, M + N] | p.Prime ∧ p % q = a % q} ≤ 2 * N / (φ(q) * log y) + y + √y + 1`.
* `Cslib.NumberTheory.SelbergSieve.card_primes_Ioc_mod_le_brunTitchmarsh`: for any `ε > 0`,
  there exists `X₀ ≥ 2` such that for all `q ≥ 1` and `N / q ≥ X₀`,
  `#{p ∈ (M, M + N] | p.Prime ∧ p % q = a % q} ≤ (2 + ε) * N / (φ(q) * log (N / q))`.
* `Cslib.NumberTheory.SelbergSieve.card_primes_Ioc_le_of_level`,
  `Cslib.NumberTheory.SelbergSieve.card_primes_Ioc_le_brunTitchmarsh`: short-interval (`q = 1`)
  specializations.

## References

* [V. Brun, *La série $1/5 + 1/7 + \dots$*][Brun1919]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
* [A. Selberg, *On an elementary method in the theory of primes*][Selberg1947]
-/

public section

namespace Cslib.NumberTheory.SelbergSieve

open scoped BigOperators
open ArithmeticFunction BoundingSieve Finset

private noncomputable def oneDivArith : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else (d : ℝ)⁻¹, rfl⟩

private lemma oneDivArith_apply {d : ℕ} (hd : d ≠ 0) : oneDivArith d = (d : ℝ)⁻¹ := by
  simp [oneDivArith, hd]

private lemma isMultiplicative_oneDivArith : oneDivArith.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [oneDivArith], fun {n m} hn hm _ => ?_⟩
  simp only [oneDivArith, coe_mk, mul_eq_zero, hn, hm, or_self, ↓reduceIte, Nat.cast_mul, mul_inv]

private lemma card_range_mod_bounds {N m r : ℕ} (hm : 0 < m) (hr : r < m) :
    N / m ≤ ((range N).filter (fun j => j % m = r)).card ∧
      ((range N).filter (fun j => j % m = r)).card ≤ N / m + 1 := by
  have hinj : Function.Injective (fun t => m * t + r) := fun t₁ t₂ h =>
    mul_left_cancel₀ hm.ne' (Nat.add_right_cancel h)
  constructor
  · have himg : (range (N / m)).image (fun t => m * t + r) ⊆
        (range N).filter (fun j => j % m = r) := by
      intro j hj
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
      have ht_lt := mem_range.mp ht
      have hmul_le : m * (t + 1) ≤ m * (N / m) := Nat.mul_le_mul_left m ht_lt
      have hdiv_le : m * (N / m) ≤ N := Nat.mul_div_le N m
      refine mem_filter.mpr ⟨mem_range.mpr (by linarith [mul_add m t 1]), ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    calc N / m = (range (N / m)).card := (card_range _).symm
      _ = ((range (N / m)).image (fun t => m * t + r)).card := (card_image_of_injective _ hinj).symm
      _ ≤ ((range N).filter (fun j => j % m = r)).card := card_le_card himg
  · have hsub : (range N).filter (fun j => j % m = r) ⊆
        (range (N / m + 1)).image (fun t => m * t + r) := by
      intro j hj
      obtain ⟨hj_lt, hj_mod⟩ := mem_filter.mp hj
      have hjN := mem_range.mp hj_lt
      have hlt : j / m < N / m + 1 := by
        by_contra hge
        have h1 : N < m * (N / m + 1) := Nat.lt_mul_div_succ N hm
        have h2 : m * (N / m + 1) ≤ m * (j / m) := Nat.mul_le_mul_left m (not_lt.mp hge)
        have h3 : m * (j / m) ≤ j := Nat.mul_div_le j m
        omega
      refine mem_image.mpr ⟨j / m, mem_range.mpr hlt, ?_⟩
      rw [← hj_mod, Nat.div_add_mod]
    calc ((range N).filter (fun j => j % m = r)).card
        ≤ ((range (N / m + 1)).image (fun t => m * t + r)).card := card_le_card hsub
      _ ≤ (range (N / m + 1)).card := card_image_le
      _ = N / m + 1 := card_range _

private lemma shift_modEq_iff {M m z j : ℕ} (hm : 0 < m) :
    M + 1 + j ≡ z [MOD m] ↔ j % m = ((m - (M + 1) % m) + z) % m := by
  have hmod_lt : (M + 1) % m < m := Nat.mod_lt (M + 1) hm
  have hsum : (M + 1) % m + (m - (M + 1) % m) = m := Nat.add_sub_cancel' hmod_lt.le
  have hzero : (M + 1) + (m - (M + 1) % m) ≡ 0 [MOD m] := by
    rw [Nat.ModEq, ← Nat.mod_add_mod, hsum, Nat.mod_self, Nat.zero_mod]
  constructor
  · intro h
    have h1 := h.add_left (m - (M + 1) % m)
    have h2 : (m - (M + 1) % m) + (M + 1 + j) = ((M + 1) + (m - (M + 1) % m)) + j := by ring
    have h3 : ((M + 1) + (m - (M + 1) % m)) + j ≡ 0 + j [MOD m] := hzero.add_right j
    rw [zero_add] at h3
    exact ((h3.symm.trans (h2 ▸ h1)) : j ≡ (m - (M + 1) % m) + z [MOD m])
  · intro h
    have h1 : j ≡ (m - (M + 1) % m) + z [MOD m] := h
    have h2 := h1.add_left (M + 1)
    have h3 : (M + 1) + ((m - (M + 1) % m) + z) = ((M + 1) + (m - (M + 1) % m)) + z := by ring
    have h4 : ((M + 1) + (m - (M + 1) % m)) + z ≡ 0 + z [MOD m] := hzero.add_right z
    rw [zero_add] at h4
    exact (h2.trans (h3 ▸ h4))

private lemma card_Ioc_mod_abs_sub_le (M N a d : ℕ) {q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hcop : q.Coprime d) :
    |(((Ioc M (M + N)).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ) -
        (1 / (d : ℝ)) * ((N : ℝ) / q)| ≤ 1 := by
  let m := q * d
  have hm : 0 < m := Nat.mul_pos hq hd
  let z := Nat.chineseRemainder hcop a 0
  let r₀ := ((m - (M + 1) % m) + z.val) % m
  have hr₀ : r₀ < m := Nat.mod_lt _ hm
  have hmem_iff : ∀ n : ℕ, (n % q = a % q ∧ d ∣ n) ↔ n ≡ z.val [MOD m] := fun n => by
    have hq_iff : n % q = a % q ↔ n ≡ z.val [MOD q] := by
      rw [Nat.ModEq, show z.val % q = a % q from z.property.1]
    have hd_iff : d ∣ n ↔ n ≡ z.val [MOD d] := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.ModEq, show z.val % d = 0 % d from z.property.2,
        Nat.zero_mod]
    rw [hq_iff, hd_iff]
    exact Nat.modEq_and_modEq_iff_modEq_mul hcop
  have hcard_eq : ((Ioc M (M + N)).filter (fun n => n % q = a % q ∧ d ∣ n)).card =
      ((range N).filter (fun j => j % m = r₀)).card := by
    refine card_nbij' (fun n => n - (M + 1)) (fun j => M + 1 + j) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn_ioc, hn_cond⟩ := mem_filter.mp hn
      obtain ⟨hnM, hnMN⟩ := mem_Ioc.mp hn_ioc
      have hmod := (hmem_iff n).mp hn_cond
      rw [show n = M + 1 + (n - (M + 1)) by omega] at hmod
      dsimp only
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), (shift_modEq_iff hm).mp hmod⟩
    · intro j hj
      obtain ⟨hj_lt, hj_mod⟩ := mem_filter.mp hj
      have hjN := mem_range.mp hj_lt
      dsimp only
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,
        (hmem_iff (M + 1 + j)).mpr ((shift_modEq_iff hm).mpr hj_mod)⟩
    · intro n hn
      have := (mem_Ioc.mp (mem_filter.mp hn).1).1
      dsimp only
      omega
    · intro j _
      dsimp only
      omega
  obtain ⟨hlo, hhi⟩ := card_range_mod_bounds hm hr₀
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo_real : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := by
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le N m : (N / m) * m ≤ N)
  have hhi_real : (N : ℝ) / m < ((N / m : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hm_pos]
    exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ N hm : N < (N / m + 1) * m)
  have hcard_lo : ((N / m : ℕ) : ℝ) ≤
      (((Ioc M (M + N)).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ) := by
    exact_mod_cast hcard_eq ▸ hlo
  have hcard_hi : (((Ioc M (M + N)).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ) ≤
      ((N / m : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcard_eq ▸ hhi
  have htarget : (1 / (d : ℝ)) * ((N : ℝ) / q) = (N : ℝ) / m := by
    dsimp only [m]
    push_cast
    ring
  rw [htarget, abs_sub_le_iff]
  constructor <;> linarith

/-- Remainder bound for counting integers in `(M, M + N]` congruent to `r` modulo `d ≥ 1`. -/
theorem card_Ioc_mod_eq_abs_sub_le (M N r : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  have h := card_Ioc_mod_abs_sub_le M N r 1 hd zero_lt_one (Nat.coprime_one_right d)
  simpa using h

private lemma prime_dvd_mod_card_le_one {q : ℕ} (hq : 1 ≤ q) (a M N : ℕ) :
    ((Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q ∧ p ∣ q)).card ≤ 1 := by
  let w := if a % q = 0 then q else a % q
  have hsub : (Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q ∧ p ∣ q) ⊆ {w} := by
    intro p hp
    obtain ⟨_, _, hmod, hdvd⟩ := mem_filter.mp hp
    have hp_le : p ≤ q := Nat.le_of_dvd hq hdvd
    rw [mem_singleton]
    rcases lt_or_eq_of_le hp_le with hlt | heq
    · have hp0 : p ≠ 0 := (mem_filter.mp hp).2.1.ne_zero
      have hlt_mod : p % q = p := Nat.mod_eq_of_lt hlt
      have hpa : a % q ≠ 0 := by rw [← hmod, hlt_mod]; exact hp0
      dsimp only [w]
      rw [ite_eq_right hpa]
      exact (hlt_mod.symm.trans hmod)
    · have ha0 : a % q = 0 := by rw [← hmod, heq, Nat.mod_self]
      simp [w, ha0, heq]
  exact (card_le_card hsub).trans (card_singleton w).le

private noncomputable def apSieve {q : ℕ} (_hq : 1 ≤ q) (a M N : ℕ) {y : ℝ} (hy : 1 < y) :
    SelbergSieve where
  support := (Ioc M (M + N)).filter (fun n => n % q = a % q)
  prodPrimes := ∏ p ∈ (Icc 1 ⌊√y⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ q), p
  prodPrimes_squarefree := squarefree_prod_primes fun _ hp => (mem_filter.mp hp).2.1
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (N : ℝ) / q
  nu := oneDivArith
  nu_mult := isMultiplicative_oneDivArith
  nu_pos_of_prime := fun p hp _ => by
    rw [oneDivArith_apply hp.ne_zero]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    rw [oneDivArith_apply hp.ne_zero]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  level := y
  one_le_level := hy.le

private lemma apSieve_rem_le {q : ℕ} (hq : 1 ≤ q) (a M N : ℕ) {y : ℝ} (hy : 1 < y)
    {d : ℕ} (hd : d ∣ (apSieve hq a M N hy).prodPrimes) :
    |(apSieve hq a M N hy).rem d| ≤ 1 := by
  let s := apSieve hq a M N hy
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hcop : q.Coprime d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set r := (q.gcd d).minFac
    have hr_prime : r.Prime := Nat.minFac_prime hne
    have hr_dvd_g : r ∣ q.gcd d := Nat.minFac_dvd _
    have hr_q : r ∣ q := hr_dvd_g.trans (Nat.gcd_dvd_left q d)
    have hr_P : r ∣ s.prodPrimes := (hr_dvd_g.trans (Nat.gcd_dvd_right q d)).trans hd
    dsimp only [s, apSieve] at hr_P
    have hr_mem := (prime_dvd_prod_iff_mem hr_prime fun _ h => (mem_filter.mp h).2.1).mp hr_P
    exact (mem_filter.mp hr_mem).2.2 hr_q
  have hmult : s.multSum d =
      (((Ioc M (M + N)).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ) := by
    dsimp only [s, apSieve, multSum]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  have hnu : s.nu d * s.totalMass = (1 / (d : ℝ)) * ((N : ℝ) / q) := by
    dsimp only [s, apSieve]
    rw [oneDivArith_apply hd0, one_div]
  rw [rem, hmult, hnu]
  exact card_Ioc_mod_abs_sub_le M N a d hq hd_pos hcop

private lemma card_primes_Ioc_mod_split {q : ℕ} (hq : 1 ≤ q) (a M N : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) ≤
      (apSieve hq a M N hy).siftedSum + √y + 1 := by
  let s := apSieve hq a M N hy
  let P_all := (Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)
  let P_small := Icc 1 ⌊√y⌋₊
  let P_div := (Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q ∧ p ∣ q)
  let P_sift := s.support.filter (s.prodPrimes.Coprime ·)
  have hsub : P_all ⊆ P_sift ∪ (P_small ∪ P_div) := by
    intro p hp
    obtain ⟨hp_ioc, hp_prime, hp_mod⟩ := mem_filter.mp hp
    by_cases hle : (p : ℝ) ≤ √y
    · exact mem_union_right _ (mem_union_left _
        (mem_Icc.mpr ⟨hp_prime.pos, Nat.le_floor hle⟩))
    · by_cases hdvdq : p ∣ q
      · exact mem_union_right _ (mem_union_right _
          (mem_filter.mpr ⟨hp_ioc, hp_prime, hp_mod, hdvdq⟩))
      · refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp_ioc, hp_mod⟩, ?_⟩)
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        set r := (s.prodPrimes.gcd p).minFac
        have hr_prime : r.Prime := Nat.minFac_prime hne
        have hr_dvd_g : r ∣ s.prodPrimes.gcd p := Nat.minFac_dvd _
        have hr_P : r ∣ s.prodPrimes := hr_dvd_g.trans (Nat.gcd_dvd_left _ _)
        have hr_p : r ∣ p := hr_dvd_g.trans (Nat.gcd_dvd_right _ _)
        have hr_eq : r = p := ((hp_prime.dvd_iff_eq hr_prime.ne_one).mp hr_p).symm
        dsimp only [s, apSieve] at hr_P
        have hr_mem := (prime_dvd_prod_iff_mem hr_prime fun _ h => (mem_filter.mp h).2.1).mp hr_P
        have hp_le : p ≤ ⌊√y⌋₊ := hr_eq ▸ (mem_Icc.mp (mem_filter.mp hr_mem).1).2
        have hp_real : (p : ℝ) ≤ √y :=
          (by exact_mod_cast hp_le : (p : ℝ) ≤ ⌊√y⌋₊).trans (Nat.floor_le (Real.sqrt_nonneg _))
        exact hle hp_real
  have hcard_nat : P_all.card ≤ P_sift.card + P_small.card + P_div.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by
      linarith [card_union_le P_small P_div]))
  have hsift_eq : s.siftedSum = (P_sift.card : ℝ) := by
    dsimp only [siftedSum, s, apSieve, P_sift]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hdiv_le : P_div.card ≤ 1 := prime_dvd_mod_card_le_one hq a M N
  have hsmall_le : (P_small.card : ℝ) ≤ √y := by
    dsimp only [P_small]
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  rw [hsift_eq]
  cast_linarith [hcard_nat, hdiv_le, hsmall_le]

/-- Explicit non-asymptotic Brun–Titchmarsh upper bound for primes in an arithmetic progression:
for any `q ≥ 1`, `a M N : ℕ`, and `y > 1`,
`#{p ∈ (M, M + N] | p.Prime ∧ p % q = a % q} ≤ 2 * N / (φ(q) * log y) + y + √y + 1`. -/
theorem card_primes_Ioc_mod_le_of_level {q : ℕ} (hq : 1 ≤ q) (a M N : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) ≤
      (2 : ℝ) * N / (q.totient * Real.log y) + y + √y + 1 := by
  let s := apSieve hq a M N hy
  have hs_le := siftedSum_le_totalMass_div_selbergSum_add_mul_level s (R := 1) zero_le_one
    fun d hd _ => apSieve_rem_le hq a M N hy hd
  have hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes :=
    fun p hp hle hnotq => by
      refine dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_floor hle⟩, hp, hnotq⟩)
  have hnu : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → (1 : ℝ) / p ≤ s.nu p := fun p hp _ => by
    dsimp only [s, apSieve]
    rw [oneDivArith_apply hp.ne_zero, one_div]
  have hG_le := selbergSum_one_div_coprime_ge_log s (by omega : q ≠ 0) hP hnu
  have hlog_pos : 0 < Real.log y := Real.log_pos hy
  have hlog_sqrt : Real.log √y = Real.log y / 2 := Real.log_sqrt (zero_le_one.trans hy.le)
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hden_pos : 0 < ((q.totient : ℝ) / q) * Real.log √s.level := by
    dsimp only [s, apSieve]; rw [hlog_sqrt]; positivity
  have hmain_le : s.totalMass / selbergSum s ≤ (2 : ℝ) * N / (q.totient * Real.log y) := by
    calc s.totalMass / selbergSum s
        ≤ s.totalMass / (((q.totient : ℝ) / q) * Real.log √s.level) :=
          div_le_div_of_nonneg_left (by dsimp only [s, apSieve]; positivity) hden_pos hG_le
      _ = (2 : ℝ) * N / (q.totient * Real.log y) := by
          dsimp only [s, apSieve]
          rw [hlog_sqrt]
          field_simp
  have hsplit := card_primes_Ioc_mod_split hq a M N hy
  dsimp only [s] at hs_le hmain_le
  have hs_le' : (apSieve hq a M N hy).siftedSum ≤
      (2 : ℝ) * N / (q.totient * Real.log y) + y := by
    have hs_mass : (apSieve hq a M N hy).totalMass = (N : ℝ) / q := rfl
    have hs_lvl : (apSieve hq a M N hy).level = y := rfl
    linarith [hs_le, hmain_le]
  linarith [hsplit, hs_le']

private lemma log_quartic_gt_two {X : ℝ} (hX_pos : 0 < X) (hw40 : 40 ≤ Real.log X) :
    2 < X / (Real.log X) ^ 4 := by
  set w := Real.log X
  have hw_pos : 0 < w := by linarith
  have hexp_taylor : w ^ 6 / 720 ≤ X := by
    have hsum := Real.sum_le_exp_of_nonneg hw_pos.le 7
    have h6 : w ^ 6 / ((Nat.factorial 6 : ℕ) : ℝ) ≤
        ∑ i ∈ range 7, w ^ i / (Nat.factorial i : ℝ) :=
      single_le_sum (f := fun i : ℕ => w ^ i / (Nat.factorial i : ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (by decide))
    have hfac : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num
    rw [Real.exp_log hX_pos] at hsum
    rw [hfac] at h6
    exact h6.trans hsum
  have hw4_pos : 0 < w ^ 4 := by positivity
  have h1 : w ^ 2 / 720 ≤ X / w ^ 4 := by
    calc w ^ 2 / 720 = (w ^ 6 / 720) / w ^ 4 := by field_simp
      _ ≤ X / w ^ 4 := div_le_div_of_nonneg_right hexp_taylor hw4_pos.le
  nlinarith

private lemma log_quartic_main_le {ε δ X : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ)
    (hδ_quart : δ ≤ 1 / 4) (hδ_eps : δ ≤ ε / (4 + ε)) (hX_pos : 0 < X)
    (hw40 : 40 ≤ Real.log X) (hw_sq : (16 / δ) ^ 2 ≤ Real.log X) :
    (2 : ℝ) / ((Real.log (X / (Real.log X) ^ 4)) / Real.log X) ≤ 2 + ε / 2 := by
  set w := Real.log X
  have hw_pos : 0 < w := by linarith
  have hy_pos : 0 < X / w ^ 4 := div_pos hX_pos (by positivity)
  have hlog_w_le : 4 * Real.log w ≤ δ * w := by
    have hsqrt_pos : 0 < √w := Real.sqrt_pos.mpr hw_pos
    have h1 : Real.log √w ≤ √w := (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    have h2 : Real.log w = 2 * Real.log √w := by rw [Real.log_sqrt hw_pos.le]; ring
    have h4 : 16 ≤ δ * √w := by linarith [(div_le_iff₀ hδ_pos).mp (Real.le_sqrt_of_sq_le hw_sq)]
    have h5 : 16 * √w ≤ δ * w := by
      calc 16 * √w ≤ (δ * √w) * √w := mul_le_mul_of_nonneg_right h4 hsqrt_pos.le
        _ = δ * (√w * √w) := by ring
        _ = δ * w := by rw [Real.mul_self_sqrt hw_pos.le]
    nlinarith
  have hlog_y_eq : Real.log (X / w ^ 4) = w - 4 * Real.log w := by
    rw [Real.log_div hX_pos.ne' (pow_ne_zero 4 hw_pos.ne'), Real.log_pow]
    ring
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hdiv_ge : 1 - δ ≤ Real.log (X / w ^ 4) / w := (le_div_iff₀ hw_pos).mpr (by linarith)
  have hfrac1 : (2 : ℝ) / (Real.log (X / w ^ 4) / w) ≤ 2 / (1 - δ) :=
    div_le_div_of_nonneg_left (by positivity) h1δ_pos hdiv_ge
  have hfrac2 : (2 : ℝ) / (1 - δ) ≤ 2 + ε / 2 := by
    rw [div_le_iff₀ h1δ_pos]
    have h4e : δ * (4 + ε) ≤ ε :=
      (le_div_iff₀ (show (0 : ℝ) < 4 + ε by linarith)).mp hδ_eps
    nlinarith
  exact hfrac1.trans hfrac2

private lemma log_quartic_choice_bounds {ε X : ℝ} (hε : 0 < ε) :
    let δ := min (1 / 4 : ℝ) (ε / (4 + ε))
    let L := max (40 : ℝ) (max ((16 / δ) ^ 2) (6 / ε + 1))
    Real.exp L ≤ X →
      1 < X / (Real.log X) ^ 4 ∧
        (2 : ℝ) / ((Real.log (X / (Real.log X) ^ 4)) / Real.log X) ≤ 2 + ε / 2 ∧
        X / (Real.log X) ^ 4 + √(X / (Real.log X) ^ 4) + 1 ≤
          (ε / 2) * (X / Real.log X) := by
  intro δ L hX
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (by linarith))
  have hδ_quart : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps : δ ≤ ε / (4 + ε) := min_le_right _ _
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos L) hX
  set w := Real.log X
  have hw_ge_L : L ≤ w := by simpa [w, Real.log_exp] using Real.log_le_log (Real.exp_pos L) hX
  have hw40 : 40 ≤ w := (le_max_left _ _).trans hw_ge_L
  have hw_pos : 0 < w := by linarith
  have hw_sq : (16 / δ) ^ 2 ≤ w := ((le_max_left _ _).trans (le_max_right _ _)).trans hw_ge_L
  have hw_eps : 6 / ε + 1 ≤ w := ((le_max_right _ _).trans (le_max_right _ _)).trans hw_ge_L
  have hy_gt_two : 2 < X / w ^ 4 := log_quartic_gt_two hX_pos hw40
  have hy1 : 1 < X / w ^ 4 := by linarith
  refine ⟨hy1, log_quartic_main_le hε hδ_pos hδ_quart hδ_eps hX_pos hw40 hw_sq, ?_⟩
  set y := X / w ^ 4
  have hsqrt_le : √y ≤ y := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hsum_le : y + √y + 1 ≤ 3 * y := by linarith
  have hw_cube : w ≤ w ^ 3 := by
    calc w = w * 1 := (mul_one w).symm
      _ ≤ w * (w * w) := by nlinarith
      _ = w ^ 3 := by ring
  have h3_le : 3 / w ^ 3 ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h6 : 6 ≤ w * ε := (div_le_iff₀ hε).mp (by linarith)
    nlinarith
  calc y + √y + 1 ≤ 3 * y := hsum_le
    _ = (3 / w ^ 3) * (X / w) := by dsimp only [y]; field_simp
    _ ≤ (ε / 2) * (X / w) := mul_le_mul_of_nonneg_right h3_le (by positivity)

/-- Classical `(2 + ε)` asymptotic Brun–Titchmarsh theorem for primes in arithmetic progressions:
for every `ε > 0`, there exists `X₀ ≥ 2` such that for all `q ≥ 1` and `N / q ≥ X₀`,
`#{p ∈ (M, M + N] | p.Prime ∧ p % q = a % q} ≤ (2 + ε) * N / (φ(q) * log (N / q))`. -/
theorem card_primes_Ioc_mod_le_brunTitchmarsh {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ {q : ℕ}, 1 ≤ q → ∀ (a M N : ℕ), X₀ ≤ (N : ℝ) / q →
      (((Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) ≤
        (2 + ε) * N / (q.totient * Real.log ((N : ℝ) / q)) := by
  let δ := min (1 / 4 : ℝ) (ε / (4 + ε))
  let L := max (40 : ℝ) (max ((16 / δ) ^ 2) (6 / ε + 1))
  refine ⟨Real.exp L, ?_, ?_⟩
  · have h40 : (40 : ℝ) ≤ L := le_max_left _ _
    linarith [Real.add_one_le_exp L]
  · intro q hq a M N hX_ge
    let X := (N : ℝ) / q
    obtain ⟨hy1, hmain_c, herr_c⟩ := log_quartic_choice_bounds hε hX_ge
    have h40 : (40 : ℝ) ≤ L := le_max_left _ _
    have hX2 : 2 ≤ X := by linarith [Real.add_one_le_exp L]
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have htot_le_q : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hlog_y_pos : 0 < Real.log (X / (Real.log X) ^ 4) := Real.log_pos hy1
    have hbase := card_primes_Ioc_mod_le_of_level hq a M N hy1
    have hmain_term : (2 : ℝ) * N / (q.totient * Real.log (X / (Real.log X) ^ 4)) ≤
        (2 + ε / 2) * (N / (q.totient * Real.log X)) := by
      calc (2 : ℝ) * N / (q.totient * Real.log (X / (Real.log X) ^ 4))
          = (2 / (Real.log (X / (Real.log X) ^ 4) / Real.log X)) *
              (N / (q.totient * Real.log X)) := by field_simp
        _ ≤ (2 + ε / 2) * (N / (q.totient * Real.log X)) :=
            mul_le_mul_of_nonneg_right hmain_c (by positivity)
    have hX_div_le : X / Real.log X ≤ (N : ℝ) / (q.totient * Real.log X) := by
      calc X / Real.log X = (N : ℝ) / ((q : ℝ) * Real.log X) := by dsimp only [X]; field_simp
        _ ≤ (N : ℝ) / (q.totient * Real.log X) := by
            gcongr
    have herr_term : X / (Real.log X) ^ 4 + √(X / (Real.log X) ^ 4) + 1 ≤
        (ε / 2) * (N / (q.totient * Real.log X)) :=
      herr_c.trans (mul_le_mul_of_nonneg_left hX_div_le (by positivity))
    calc (((Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
        ≤ (2 : ℝ) * N / (q.totient * Real.log (X / (Real.log X) ^ 4)) +
            (X / (Real.log X) ^ 4 + √(X / (Real.log X) ^ 4) + 1) := by
          dsimp only [X] at hbase ⊢
          linarith
      _ ≤ (2 + ε / 2) * (N / (q.totient * Real.log X)) +
            (ε / 2) * (N / (q.totient * Real.log X)) := add_le_add hmain_term herr_term
      _ = (2 + ε) * N / (q.totient * Real.log ((N : ℝ) / q)) := by dsimp only [X]; ring

/-- Explicit non-asymptotic short-interval Brun–Titchmarsh bound (`q = 1` specialization). -/
theorem card_primes_Ioc_le_of_level (M N : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤
      (2 : ℝ) * N / Real.log y + y + √y + 1 := by
  have h := card_primes_Ioc_mod_le_of_level (q := 1) le_rfl 0 M N hy
  simpa [Nat.mod_one] using h

/-- Classical `(2 + ε)` asymptotic short-interval Brun–Titchmarsh theorem (`q = 1`). -/
theorem card_primes_Ioc_le_brunTitchmarsh {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ (M N : ℕ), N₀ ≤ (N : ℝ) →
      (((Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤ (2 + ε) * N / Real.log N := by
  obtain ⟨X₀, hX0, hbt⟩ := card_primes_Ioc_mod_le_brunTitchmarsh hε
  refine ⟨X₀, hX0, fun M N hN => ?_⟩
  have h := hbt (q := 1) le_rfl 0 M N (by simpa using hN)
  simpa [Nat.mod_one] using h

end Cslib.NumberTheory.SelbergSieve
