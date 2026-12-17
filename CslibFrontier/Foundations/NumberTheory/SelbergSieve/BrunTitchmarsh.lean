/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.NumberTheory.SelbergSieve.DenominatorBounds
import CslibFrontier.Foundations.NumberTheory.SelbergSieve.ModCount
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit and Asymptotic `(2 + ε)` Brun–Titchmarsh Bounds via Selberg's Sieve

This module derives foundational step infrastructure for explicit non-asymptotic and `(2 + ε)`
asymptotic Brun–Titchmarsh upper bounds for primes in arithmetic progressions and short intervals
from Selberg's $\Lambda^2$ sieve ([Selberg1947]; [IwaniecKowalski2004]; [MontgomeryVaughan2007];
downstream consumers and `CslibFrontierResults/` registration tracked in `#17942`).

Here `card_primes_Ioc_mod_le_brunTitchmarsh` proves the asymptotic `(2 + ε)` bound with existential
threshold `X₀(ε) ≥ 2` for `N / q ≥ X₀` (weaker in constant and threshold than the sharp `ε = 0`
bound for all `N > q`, while holding unconditionally without requiring `Nat.Coprime a q`).

## Main results

* `Cslib.NumberTheory.SelbergSieve.card_primes_Ioc_mod_le_of_level`: for any modulus `q ≥ 1`,
  `a M N : ℕ`, and sieve level `y > 1`,
  `#{p ∈ (M, M + N] | p.Prime ∧ p % q = a % q} ≤ 2 * N / (φ(q) * log y) + y + √y`.
* `Cslib.NumberTheory.SelbergSieve.card_primes_Ioc_mod_le_brunTitchmarsh`: for any `ε > 0`,
  there exists `X₀ ≥ 2` such that for all `q ≥ 1`, `a M N : ℕ`, and `N / q ≥ X₀`,
  `#{p ∈ (M, M + N] | p.Prime ∧ p % q = a % q} ≤ (2 + ε) * N / (φ(q) * log (N / q))`.
* `Cslib.NumberTheory.SelbergSieve.card_primes_Ioc_le_brunTitchmarsh`: short-interval (`q = 1`)
  `(2 + ε)` asymptotic specialization.

## References

* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
* [A. Selberg, *On an elementary method in the theory of primes*][Selberg1947]
-/

public section

namespace Cslib.NumberTheory.SelbergSieve

open scoped BigOperators
open ArithmeticFunction BoundingSieve Finset

private lemma card_Ioc_mod_abs_sub_le (M N a d : ℕ) {q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hcop : q.Coprime d) :
    |(((Ioc M (M + N)).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ) -
        (1 / (d : ℝ)) * ((N : ℝ) / q)| ≤ 1 := by
  let z := Nat.chineseRemainder hcop a 0
  have hfil : (Ioc M (M + N)).filter (fun n => n % q = a % q ∧ d ∣ n) =
      (Ioc M (M + N)).filter (fun n => n % (q * d) = z.val % (q * d)) := by
    ext n
    simp only [mem_filter, Nat.dvd_iff_mod_eq_zero]
    refine and_congr_right fun _ => ?_
    have hq_iff : n % q = a % q ↔ n ≡ z.val [MOD q] := by
      rw [Nat.ModEq, z.property.1]
    have hd_iff : n % d = 0 ↔ n ≡ z.val [MOD d] := by
      rw [Nat.ModEq, z.property.2, Nat.zero_mod]
    rw [hq_iff, hd_iff]
    exact Nat.modEq_and_modEq_iff_modEq_mul hcop
  have h := card_Ioc_mod_eq_abs_sub_le M N z.val (Nat.mul_pos hq hd)
  rw [← hfil] at h
  rwa [show (1 / (d : ℝ)) * ((N : ℝ) / q) = (N : ℝ) / ((q * d : ℕ) : ℝ) by push_cast; ring]

private noncomputable def apSieve (q a M N : ℕ) {y : ℝ} (hy : 1 < y) : SelbergSieve where
  support := (Ioc M (M + N)).filter (fun n => n % q = a % q)
  prodPrimes := ∏ p ∈ (Icc 1 ⌊√y⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ q), p
  prodPrimes_squarefree := squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hne => Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hne)
    (fun _ hp => (mem_filter.mp hp).2.1.prime.squarefree)
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (N : ℝ) / q
  nu := ArithmeticFunction.prodPrimeFactors (fun p : ℕ => (p : ℝ)⁻¹)
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := fun p hp _ => by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  level := y
  one_le_level := hy.le

private lemma apSieve_nu_apply (q a M N : ℕ) {y : ℝ} (hy : 1 < y) {d : ℕ}
    (hd : d ∣ (apSieve q a M N hy).prodPrimes) :
    (apSieve q a M N hy).nu d = (d : ℝ)⁻¹ := by
  let s := apSieve q a M N hy
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
  dsimp only [s, apSieve]
  rw [ArithmeticFunction.prodPrimeFactors_apply hd0, prod_inv_distrib, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree ((apSieve q a M N hy).squarefree_of_dvd_prodPrimes hd)]

private lemma apSieve_rem_le {q : ℕ} (hq : 1 ≤ q) (a M N : ℕ) {y : ℝ} (hy : 1 < y)
    {d : ℕ} (hd : d ∣ (apSieve q a M N hy).prodPrimes) :
    |(apSieve q a M N hy).rem d| ≤ 1 := by
  let s := apSieve q a M N hy
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hcop_P : q.Coprime s.prodPrimes := by
    dsimp only [s, apSieve]
    exact Nat.Coprime.prod_right fun p hp =>
      ((mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm
  have hcop : q.Coprime d := hcop_P.coprime_dvd_right hd
  have hmult : s.multSum d =
      (((Ioc M (M + N)).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ) := by
    dsimp only [s, apSieve, multSum]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  rw [rem, hmult, apSieve_nu_apply q a M N hy hd, ← one_div]
  dsimp only [s, apSieve]
  exact card_Ioc_mod_abs_sub_le M N a d hq hd_pos hcop

private lemma card_primes_Ioc_mod_split (q a M N : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) ≤
      (apSieve q a M N hy).siftedSum + √y := by
  let s := apSieve q a M N hy
  let P_all := (Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)
  let P_small := Icc 1 ⌊√y⌋₊
  let P_sift := s.support.filter (s.prodPrimes.Coprime ·)
  have hsub : P_all ⊆ P_sift ∪ P_small := by
    intro p hp
    obtain ⟨hp_ioc, hp_prime, hp_mod⟩ := mem_filter.mp hp
    by_cases hle : (p : ℝ) ≤ √y
    · exact mem_union_right _ (mem_Icc.mpr ⟨hp_prime.pos, Nat.le_floor hle⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp_ioc, hp_mod⟩, ?_⟩)
      dsimp only [s, apSieve]
      exact Nat.Coprime.prod_left fun r hr => by
        have hr_fil := mem_filter.mp hr
        have hr_le : (r : ℝ) ≤ √y :=
          (by exact_mod_cast (mem_Icc.mp hr_fil.1).2 : (r : ℝ) ≤ ⌊√y⌋₊).trans
            (Nat.floor_le (Real.sqrt_nonneg _))
        exact hr_fil.2.1.coprime_iff_not_dvd.mpr fun hrp => hle <|
          ((Nat.prime_dvd_prime_iff_eq hr_fil.2.1 hp_prime).mp hrp) ▸ hr_le
  have hcard_nat : P_all.card ≤ P_sift.card + P_small.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hsift_eq : s.siftedSum = (P_sift.card : ℝ) := by
    dsimp only [siftedSum, s, apSieve, P_sift]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hsmall_le : (P_small.card : ℝ) ≤ √y := by
    dsimp only [P_small]
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  rw [hsift_eq]
  cast_linarith [hcard_nat, hsmall_le]

/-- Explicit non-asymptotic Brun–Titchmarsh upper bound for primes in an arithmetic progression:
for any `q ≥ 1`, `a M N : ℕ`, and `y > 1`,
`#{p ∈ (M, M + N] | p.Prime ∧ p % q = a % q} ≤ 2 * N / (φ(q) * log y) + y + √y`. -/
theorem card_primes_Ioc_mod_le_of_level {q : ℕ} (hq : 1 ≤ q) (a M N : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) ≤
      (2 : ℝ) * N / (q.totient * Real.log y) + y + √y := by
  let s := apSieve q a M N hy
  have hs_le := siftedSum_le_totalMass_div_selbergSum_add_mul_level s
    fun d hd _ => apSieve_rem_le hq a M N hy hd
  have hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes :=
    fun p hp hle hnotq =>
      dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_floor hle⟩, hp, hnotq⟩)
  have hnu : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes →
      (1 : ℝ) / p ≤ s.nu p := fun p _ _ _ hpP => by
    rw [apSieve_nu_apply q a M N hy hpP, one_div]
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
          dsimp only [s, apSieve]; rw [hlog_sqrt]; field_simp
  have hsplit := card_primes_Ioc_mod_split q a M N hy
  dsimp only [s] at hs_le hmain_le
  have hs_le' : (apSieve q a M N hy).siftedSum ≤
      (2 : ℝ) * N / (q.totient * Real.log y) + y := by
    have hs_lvl : (apSieve q a M N hy).level = y := rfl
    linarith [hs_le, hmain_le]
  linarith [hsplit, hs_le']

/-- Asymptotic `(2 + ε)` Brun–Titchmarsh upper bound for primes in arithmetic progressions:
for every `ε > 0`, there exists `X₀ ≥ 2` such that for all `q ≥ 1`, `a M N : ℕ`, and `N / q ≥ X₀`
(without requiring `Nat.Coprime a q`),
`#{p ∈ (M, M + N] | p.Prime ∧ p % q = a % q} ≤ (2 + ε) * N / (φ(q) * log (N / q))`. -/
theorem card_primes_Ioc_mod_le_brunTitchmarsh {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ {q : ℕ}, 1 ≤ q → ∀ (a M N : ℕ), X₀ ≤ (N : ℝ) / q →
      (((Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) ≤
        (2 + ε) * N / (q.totient * Real.log ((N : ℝ) / q)) := by
  let δ := min (1 / 4 : ℝ) (ε / (4 + ε))
  let L := max ((8 / δ) ^ 2) (4 / ε)
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (by linarith))
  have hδ_quart : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps : δ ≤ ε / (4 + ε) := min_le_right _ _
  have hL_ge : 1024 ≤ L := by
    have h32 : (32 : ℝ) ≤ 8 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
    exact (by nlinarith : (1024 : ℝ) ≤ (8 / δ) ^ 2).trans (le_max_left _ _)
  refine ⟨Real.exp L, by linarith [Real.add_one_le_exp L], fun {q} hq a M N hX_ge => ?_⟩
  let X := (N : ℝ) / q
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos L) hX_ge
  let w := Real.log X
  have hw_ge_L : L ≤ w := by simpa [w, Real.log_exp] using Real.log_le_log (Real.exp_pos L) hX_ge
  have hw_pos : 0 < w := by linarith
  have hw_sq : (8 / δ) ^ 2 ≤ w := (le_max_left _ _).trans hw_ge_L
  have hw_eps : 4 / ε ≤ w := (le_max_right _ _).trans hw_ge_L
  have hlog_w_le : 4 * Real.log w ≤ δ * w := by
    have h1 : Real.log √w ≤ √w := Real.log_le_self (Real.sqrt_nonneg w)
    have h2 : Real.log w = 2 * Real.log √w := by rw [Real.log_sqrt hw_pos.le]; ring
    have h4 : 8 ≤ δ * √w := by linarith [(div_le_iff₀ hδ_pos).mp (Real.le_sqrt_of_sq_le hw_sq)]
    have h5 : 8 * √w ≤ δ * w := by
      calc 8 * √w ≤ (δ * √w) * √w := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg w)
        _ = δ * (√w * √w) := by ring
        _ = δ * w := by rw [Real.mul_self_sqrt hw_pos.le]
    linarith
  let y := X / w ^ 4
  have hy_nonneg : 0 ≤ y := div_nonneg hX_pos.le (by positivity)
  have hlog_y_eq : Real.log y = w - 4 * Real.log w := by
    dsimp only [y]
    rw [Real.log_div hX_pos.ne' (pow_ne_zero 4 hw_pos.ne'), Real.log_pow]
    ring
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hlog_y_pos : 0 < Real.log y := by nlinarith
  have hy1 : 1 < y := (Real.log_pos_iff hy_nonneg).mp hlog_y_pos
  have hmain_c : (2 : ℝ) / (Real.log y / w) ≤ 2 + ε / 2 := by
    have hdiv_ge : 1 - δ ≤ Real.log y / w := (le_div_iff₀ hw_pos).mpr (by linarith)
    have hfrac2 : (2 : ℝ) / (1 - δ) ≤ 2 + ε / 2 := by
      rw [div_le_iff₀ h1δ_pos]
      have h4e : δ * (4 + ε) ≤ ε := (le_div_iff₀ (show (0 : ℝ) < 4 + ε by linarith)).mp hδ_eps
      nlinarith
    exact (div_le_div_of_nonneg_left (by positivity) h1δ_pos hdiv_ge).trans hfrac2
  have hsqrt_le : √y ≤ y := Real.sqrt_le_self_iff.mpr (Or.inr hy1.le)
  have herr_c : y + √y ≤ (ε / 2) * (X / w) := by
    have hw_cube : w ≤ w ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h2_le : 2 / w ^ 3 ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : 4 ≤ w * ε := (div_le_iff₀ hε).mp hw_eps
      nlinarith
    calc y + √y ≤ 2 * y := by linarith
      _ = (2 / w ^ 3) * (X / w) := by dsimp only [y]; field_simp
      _ ≤ (ε / 2) * (X / w) := mul_le_mul_of_nonneg_right h2_le (by positivity)
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have htot_le_q : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hbase := card_primes_Ioc_mod_le_of_level hq a M N hy1
  have hmain_term : (2 : ℝ) * N / (q.totient * Real.log y) ≤
      (2 + ε / 2) * (N / (q.totient * w)) := by
    calc (2 : ℝ) * N / (q.totient * Real.log y)
        = (2 / (Real.log y / w)) * (N / (q.totient * w)) := by field_simp
      _ ≤ (2 + ε / 2) * (N / (q.totient * w)) :=
          mul_le_mul_of_nonneg_right hmain_c (by positivity)
  have hX_div_le : X / w ≤ (N : ℝ) / (q.totient * w) := by
    calc X / w = (N : ℝ) / ((q : ℝ) * w) := by dsimp only [X]; field_simp
      _ ≤ (N : ℝ) / (q.totient * w) := by gcongr
  have herr_term : y + √y ≤ (ε / 2) * (N / (q.totient * w)) :=
    herr_c.trans (mul_le_mul_of_nonneg_left hX_div_le (by positivity))
  calc (((Ioc M (M + N)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ (2 : ℝ) * N / (q.totient * Real.log y) + (y + √y) := by
        dsimp only [X, w, y] at hbase ⊢; linarith
    _ ≤ (2 + ε / 2) * (N / (q.totient * w)) + (ε / 2) * (N / (q.totient * w)) :=
        add_le_add hmain_term herr_term
    _ = (2 + ε) * N / (q.totient * Real.log ((N : ℝ) / q)) := by dsimp only [X, w]; ring

/-- Short-interval (`q = 1`) `(2 + ε)` asymptotic Brun–Titchmarsh specialization: for every
`ε > 0`, there exists `N₀ ≥ 2` such that for all `M N : ℕ` with `N ≥ N₀`,
`#{p ∈ (M, M + N] | p.Prime} ≤ (2 + ε) * N / log N`. -/
theorem card_primes_Ioc_le_brunTitchmarsh {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ (M N : ℕ), N₀ ≤ (N : ℝ) →
      (((Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤ (2 + ε) * N / Real.log N := by
  obtain ⟨X₀, hX0, hbt⟩ := card_primes_Ioc_mod_le_brunTitchmarsh hε
  refine ⟨X₀, hX0, fun M N hN => ?_⟩
  have h := hbt (q := 1) le_rfl 0 M N (by simpa using hN)
  simpa [Nat.mod_one] using h

end Cslib.NumberTheory.SelbergSieve
