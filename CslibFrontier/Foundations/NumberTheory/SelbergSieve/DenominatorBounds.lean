/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.SelbergSieve.UpperBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for the Selberg Sieve Denominator

This module establishes foundational step infrastructure providing explicit non-asymptotic lower
bounds for the truncated Selberg denominator `selbergSum s = ∑_{d ∣ P, d ≤ √y} g(d)`
([Selberg1947]; [IwaniecKowalski2004]; [MontgomeryVaughan2007]; downstream consumers and
`CslibFrontierResults/` registration tracked in `#17942`).

Using pure `Finset` prime-power factorization:
* When `ν(p) ≥ 1 / p` for all primes `p ≤ √y` not dividing a modulus `q ≠ 0` (the 1-dimensional
  linear sieve setting for primes in arithmetic progressions and short intervals), we prove
  `harmonic ⌊√y⌋₊ ≤ (q / φ(q)) * selbergSum s` and `(φ(q) / q) * Real.log √y ≤ selbergSum s`.
* When `ν(p) ≥ 2 / p` for all odd primes `3 ≤ p ≤ √y` (the 2-dimensional sieve setting for twin
  primes), we prove `(1 / 64) * (Real.log y) ^ 2 ≤ selbergSum s`.

## Main results

* `Cslib.NumberTheory.SelbergSieve.selbergSum_one_div_coprime_ge_harmonic`
* `Cslib.NumberTheory.SelbergSieve.selbergSum_one_div_coprime_ge_log`
* `Cslib.NumberTheory.SelbergSieve.selbergSum_two_div_odd_ge_log_sq`

## References

* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
* [A. Selberg, *On an elementary method in the theory of primes*][Selberg1947]
-/

public section

namespace Cslib.NumberTheory.SelbergSieve

open scoped BigOperators
open Finset

private lemma sum_inv_primeFactors_subset_le (M : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors ⊆ S), (m : ℝ)⁻¹ ≤
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ := ⟨⟨fun n => (n : ℝ)⁻¹, by simp⟩, fun _ _ => by simp [mul_comm]⟩
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := fun {p} hp => by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    simpa [f, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)] using inv_lt_one_of_one_lt₀ hp1
  have hhas := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hf S).2
  rw [filter_true_of_mem hS] at hhas
  let A := (Icc 1 M).filter (fun m => m.primeFactors ⊆ S)
  have hA : ∀ m ∈ A, m ∈ Nat.factoredNumbers S := fun m hm =>
    Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
      ⟨by have := (mem_Icc.mp (mem_filter.mp hm).1).1; omega, (mem_filter.mp hm).2⟩
  let g : ↥A ↪ Nat.factoredNumbers S :=
    ⟨fun m => ⟨m.val, hA m.val m.property⟩,
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : Nat.factoredNumbers S → ℕ) h)⟩
  let A' : Finset (Nat.factoredNumbers S) := A.attach.map g
  calc ∑ m ∈ A, (m : ℝ)⁻¹
      = ∑ m ∈ A', f m := by
        dsimp only [A', g, f]
        rw [sum_map]
        exact (sum_attach A (fun m : ℕ => (m : ℝ)⁻¹)).symm
    _ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ :=
        sum_le_hasSum A' (fun m _ => by dsimp only [f]; exact inv_nonneg.mpr (Nat.cast_nonneg _))
          hhas

private lemma sum_inv_primeFactors_eq_le (M : ℕ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors = T), (m : ℝ)⁻¹ ≤
      ∏ p ∈ T, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) := by
  let d := ∏ p ∈ T, p
  have hdm {m : ℕ} (hm : m ∈ (Icc 1 M).filter (fun m => m.primeFactors = T)) : d ∣ m := by
    dsimp only [d]; rw [← (mem_filter.mp hm).2]; exact Nat.prod_primeFactors_dvd m
  have hle : ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors = T), (m : ℝ)⁻¹ ≤
      ∑ r ∈ (Icc 1 M).filter (fun r => r.primeFactors ⊆ T), (d : ℝ)⁻¹ * (r : ℝ)⁻¹ := by
    refine sum_le_sum_of_injOn (fun m => m / d) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro m₁ hm₁ m₂ hm₂ heq
      dsimp only at heq
      rw [← Nat.mul_div_cancel' (hdm hm₁), ← Nat.mul_div_cancel' (hdm hm₂), heq]
    · rw [image_subset_iff]
      intro m hm
      obtain ⟨hm_icc, hm_pf⟩ := mem_filter.mp hm
      obtain ⟨hm1, hmM⟩ := mem_Icc.mp hm_icc
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' (hdm hm)
      have hr0 : m / d ≠ 0 := fun h => by rw [h, mul_zero] at hmul; omega
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0,
        (Nat.div_le_self m d).trans hmM⟩, ?_⟩
      exact hm_pf ▸ Nat.primeFactors_mono (Nat.div_dvd_of_dvd (hdm hm)) (by omega)
    · intro m hm
      have hmul : (d : ℝ) * ((m / d : ℕ) : ℝ) = m := by exact_mod_cast Nat.mul_div_cancel' (hdm hm)
      rw [← mul_inv, hmul]
  calc ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors = T), (m : ℝ)⁻¹
      ≤ (d : ℝ)⁻¹ * ∑ r ∈ (Icc 1 M).filter (fun r => r.primeFactors ⊆ T), (r : ℝ)⁻¹ := by
        rwa [mul_sum]
    _ ≤ (d : ℝ)⁻¹ * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_inv_primeFactors_subset_le M hT)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ∏ p ∈ T, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) := by
        dsimp only [d]; rw [Nat.cast_prod, ← prod_inv_distrib, ← prod_mul_distrib]

private lemma selbergTerms_eq_prod (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.selbergTerms d = ∏ p ∈ d.primeFactors, s.selbergTerms p := by
  rw [s.selbergTerms_apply d, ← s.prod_primeFactors_nu hd, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [s.selbergTerms_apply p, (Nat.prime_of_mem_primeFactors hp).primeFactors, prod_singleton]

private lemma mul_one_sub_inv_le_selbergTerms (s : SelbergSieve) {p : ℕ} (hp : p.Prime)
    (hpP : p ∣ s.prodPrimes) {l : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ s.nu p) :
    l * (1 - l)⁻¹ ≤ s.selbergTerms p := by
  have hpos : 0 < 1 - s.nu p := sub_pos.mpr (s.nu_lt_one_of_prime p hp hpP)
  have hle_sub : 1 - s.nu p ≤ 1 - l := sub_le_sub_left hl 1
  rw [s.selbergTerms_apply p, hp.primeFactors, prod_singleton]
  exact mul_le_mul hl (inv_anti₀ hpos hle_sub)
    (inv_nonneg.mpr (hpos.le.trans hle_sub)) (hl0.trans hl)

private lemma prod_one_div_le_selbergTerms (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → p ∣ d → (1 : ℝ) / p ≤ s.nu p) :
    ∏ p ∈ d.primeFactors, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) ≤ s.selbergTerms d := by
  rw [selbergTerms_eq_prod s hd]
  refine prod_le_prod₀ (fun p hp => mul_nonneg (by positivity)
    (inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))))) fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  simpa only [one_div] using mul_one_sub_inv_le_selbergTerms s hp_prime (hpd.trans hd)
    (by positivity) (hnu p hp_prime hpd)

private lemma prod_one_sub_inv_eq_div_totient {q : ℕ} (hq0 : q ≠ 0) :
    ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = (q : ℝ) / q.totient := by
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa using hq
  have htot_ne : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)).ne'
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hprod_ne : ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := fun h => by
    rw [h, mul_zero] at htot; exact htot_ne htot
  rw [prod_inv_distrib, htot]
  field_simp

private lemma factor_coprime_split {n q : ℕ} (hn0 : n ≠ 0) :
    (∏ p ∈ n.primeFactors ∩ q.primeFactors, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors \ q.primeFactors, p ^ n.factorization p) = n := by
  rw [prod_inter_mul_prod_sdiff n.primeFactors q.primeFactors (fun p => p ^ n.factorization p),
    ← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hn0]

private lemma harmonic_eq_sum_Icc_real (M : ℕ) :
    (harmonic M : ℝ) = ∑ n ∈ Icc 1 M, (n : ℝ)⁻¹ := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  exact sum_congr rfl fun n _ => by simp

/-- Pure `Finset` harmonic lower bound on `selbergSum s` in the 1-dimensional coprime-to-`q`
sieve setting (`ν(p) ≥ 1 / p` for primes `p ≤ √y` not dividing `q`). -/
theorem selbergSum_one_div_coprime_ge_harmonic (s : SelbergSieve) {q : ℕ} (hq0 : q ≠ 0)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes →
      (1 : ℝ) / p ≤ s.nu p) :
    (harmonic ⌊√s.level⌋₊ : ℝ) ≤ ((q : ℝ) / q.totient) * selbergSum s := by
  classical
  let M := ⌊√s.level⌋₊
  let Q := q.primeFactors
  let D := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level ∧ d.Coprime q)
  let A := (Icc 1 M).filter (fun a => a.primeFactors ⊆ Q)
  let B := (Icc 1 M).filter (fun b => Disjoint b.primeFactors Q)
  let rad : ℕ → ℕ := fun b => ∏ p ∈ b.primeFactors, p
  have hpf_pow_sub {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
      (∏ p ∈ S, p ^ n.factorization p).primeFactors ⊆ S := fun r hr => by
    have hrp := Nat.prime_of_mem_primeFactors hr
    obtain ⟨p, hpS, hrp_pow⟩ :=
      (hrp.prime.dvd_finsetProd_iff (fun p => p ^ n.factorization p)).mp
        (Nat.dvd_of_mem_primeFactors hr)
    exact (Nat.prime_dvd_prime_iff_eq hrp (Nat.prime_of_mem_primeFactors (hS hpS))).mp
      (hrp.dvd_of_dvd_pow hrp_pow) ▸ hpS
  have hle : ∑ n ∈ Icc 1 M, (n : ℝ)⁻¹ ≤ (∑ a ∈ A, (a : ℝ)⁻¹) * ∑ b ∈ B, (b : ℝ)⁻¹ := by
    rw [sum_mul_sum, ← sum_product']
    refine sum_le_sum_of_injOn (fun n => (∏ p ∈ n.primeFactors ∩ Q, p ^ n.factorization p,
        ∏ p ∈ n.primeFactors \ Q, p ^ n.factorization p)) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro n₁ hn₁ n₂ hn₂ heq
      have hmul := congrArg (fun x : ℕ × ℕ => x.1 * x.2) heq
      dsimp only at hmul
      rwa [factor_coprime_split (Nat.ne_of_gt (mem_Icc.mp hn₁).1),
        factor_coprime_split (Nat.ne_of_gt (mem_Icc.mp hn₂).1)] at hmul
    · rw [image_subset_iff]
      intro n hn
      obtain ⟨hn1, hnM⟩ := mem_Icc.mp hn
      have hn0 : n ≠ 0 := Nat.ne_of_gt hn1
      have hab := factor_coprime_split (q := q) hn0
      obtain ⟨ha0, hb0⟩ := Nat.mul_ne_zero_iff.mp (hab ▸ hn0)
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0,
          (hab ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb0)).trans hnM⟩,
          (hpf_pow_sub inter_subset_left).trans inter_subset_right⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb0,
          (hab ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha0)).trans hnM⟩,
          disjoint_left.mpr fun p hp => (mem_sdiff.mp (hpf_pow_sub sdiff_subset hp)).2⟩⟩
    · intro n hn
      have hmul : ((∏ p ∈ n.primeFactors ∩ Q, p ^ n.factorization p : ℕ) : ℝ) *
          ((∏ p ∈ n.primeFactors \ Q, p ^ n.factorization p : ℕ) : ℝ) = n := by
        exact_mod_cast factor_coprime_split (Nat.ne_of_gt (mem_Icc.mp hn).1)
      dsimp only
      rw [← mul_inv, hmul]
  have hmaps : (B : Set ℕ).MapsTo rad D := fun b hb => by
    obtain ⟨hb_icc, hb_disj⟩ := mem_filter.mp hb
    obtain ⟨hb1, hbM⟩ := mem_Icc.mp hb_icc
    have hd_le_b : rad b ≤ b := Nat.le_of_dvd hb1 (Nat.prod_primeFactors_dvd b)
    have hd_real : (rad b : ℝ) ≤ √s.level :=
      (by exact_mod_cast hd_le_b.trans hbM : (rad b : ℝ) ≤ M).trans
        (Nat.floor_le (Real.sqrt_nonneg _))
    have hd_pf : (rad b).primeFactors = b.primeFactors := Nat.primeFactors_prod_primeFactors b
    have hd_cop : (rad b).Coprime q := Nat.coprime_of_dvd fun p hp hpd hpq =>
      disjoint_left.mp hb_disj (hd_pf ▸ Nat.mem_primeFactors.mpr
        ⟨hp, hpd, prod_ne_zero_iff.mpr fun _ hr => (Nat.prime_of_mem_primeFactors hr).ne_zero⟩)
        (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq0⟩)
    have hd_dvd_P : rad b ∣ s.prodPrimes := prod_primes_dvd s.prodPrimes
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) fun p hp => by
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hnotq : ¬ p ∣ q := fun h => disjoint_left.mp hb_disj hp
          (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hq0⟩)
        have hpd : p ≤ rad b := Nat.le_of_dvd (prod_pos fun _ hr =>
          (Nat.prime_of_mem_primeFactors hr).pos) (dvd_prod_of_mem id hp)
        exact hP p hp_prime ((by exact_mod_cast hpd : (p : ℝ) ≤ rad b).trans hd_real) hnotq
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_P, s.prodPrimes_ne_zero⟩, hd_real, hd_cop⟩
  have hB_le : ∑ b ∈ B, (b : ℝ)⁻¹ ≤ selbergSum s := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ d ∈ D, ∑ b ∈ B with rad b = d, (b : ℝ)⁻¹
        ≤ ∑ d ∈ D, s.selbergTerms d := sum_le_sum fun d hd => by
          obtain ⟨hd_div, hd_le, hd_cop⟩ := mem_filter.mp hd
          have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd_div
          have hsub : B.filter (fun b => rad b = d) ⊆
              (Icc 1 M).filter (fun b => b.primeFactors = d.primeFactors) := fun b hb => by
            obtain ⟨hbB, hrad⟩ := mem_filter.mp hb
            exact mem_filter.mpr ⟨(mem_filter.mp hbB).1,
              (Nat.primeFactors_prod_primeFactors b).symm.trans (hrad ▸ rfl)⟩
          have hsub_sum : ∑ b ∈ B with rad b = d, (b : ℝ)⁻¹ ≤
              ∑ b ∈ (Icc 1 M).filter (fun b => b.primeFactors = d.primeFactors), (b : ℝ)⁻¹ :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          refine hsub_sum.trans ((sum_inv_primeFactors_eq_le M
            fun _ hp => Nat.prime_of_mem_primeFactors hp).trans ?_)
          refine prod_one_div_le_selbergTerms s hdP fun p hp_prime hpd => ?_
          have hp_real : (p : ℝ) ≤ √s.level :=
            (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors hd_div) hpd :
              (p : ℝ) ≤ d).trans hd_le
          exact hnu p hp_prime hp_real
            (hp_prime.coprime_iff_not_dvd.mp (hd_cop.coprime_dvd_left hpd)) (hpd.trans hdP)
      _ ≤ selbergSum s := by
          rw [selbergSum]
          exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_filter.mpr
            ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩) fun d hd _ =>
            (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le
  have hA_le : ∑ a ∈ A, (a : ℝ)⁻¹ ≤ (q : ℝ) / q.totient := by
    rw [← prod_one_sub_inv_eq_div_totient hq0]
    exact sum_inv_primeFactors_subset_le M fun _ hp => Nat.prime_of_mem_primeFactors hp
  rw [harmonic_eq_sum_Icc_real M]
  exact hle.trans (mul_le_mul hA_le hB_le (sum_nonneg fun _ _ => by positivity) (by positivity))

/-- Logarithmic lower bound on `selbergSum s` in the 1-dimensional coprime-to-`q` sieve setting:
`(φ(q) / q) * Real.log √y ≤ selbergSum s`. -/
theorem selbergSum_one_div_coprime_ge_log (s : SelbergSieve) {q : ℕ} (hq0 : q ≠ 0)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes →
      (1 : ℝ) / p ≤ s.nu p) :
    ((q.totient : ℝ) / q) * Real.log √s.level ≤ selbergSum s := by
  have hharm := (log_le_harmonic_floor √s.level (Real.sqrt_nonneg _)).trans
    (selbergSum_one_div_coprime_ge_harmonic s hq0 hP hnu)
  have htot_pos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hmul := mul_le_mul_of_nonneg_left hharm (div_nonneg htot_pos.le hq_pos.le)
  calc ((q.totient : ℝ) / q) * Real.log √s.level
      ≤ ((q.totient : ℝ) / q) * (((q : ℝ) / q.totient) * selbergSum s) := hmul
    _ = selbergSum s := by field_simp

private lemma sum_pair_geom_ne_zero_le {p : ℕ} (hp3 : 3 ≤ p) (M : ℕ) :
    ∑ x ∈ (range (M + 1) ×ˢ range (M + 1)).filter (· ≠ (0, 0)), ((p : ℝ)⁻¹) ^ (x.1 + x.2) ≤
      (2 : ℝ) / ((p : ℝ) - 2) := by
  classical
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h0_mem : ((0, 0) : ℕ × ℕ) ∈ range (M + 1) ×ˢ range (M + 1) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.succ_pos M), mem_range.mpr (Nat.succ_pos M)⟩
  set S := ∑ i ∈ range (M + 1), ((p : ℝ)⁻¹) ^ i
  have hS_le : S ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    simpa [S, Nat.Ico_zero_eq_range, one_div] using
      geom_sum_Ico_le_of_lt_one (m := 0) (n := M + 1) (by positivity) hinv_lt
  have hsum_eq : ∑ x ∈ (range (M + 1) ×ˢ range (M + 1)).filter (· ≠ (0, 0)),
      ((p : ℝ)⁻¹) ^ (x.1 + x.2) = S ^ 2 - 1 := by
    rw [filter_ne' _ (0, 0), sum_erase_eq_sub h0_mem, zero_add, pow_zero]
    congr 1
    rw [sum_product]
    dsimp only
    simp_rw [pow_add]
    rw [sq, ← sum_mul_sum]
  have hsq_le : S ^ 2 - 1 ≤ ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 - 1 :=
    sub_le_sub_right (sq_le_sq' (by linarith [show 0 ≤ S from sum_nonneg fun _ _ => by positivity])
      hS_le) 1
  have hquad : ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 - 1 ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2_pos : 0 < (p : ℝ) - 2 := by linarith
    rw [show (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) by field_simp,
      div_pow, div_sub_one (pow_ne_zero 2 hp1_ne),
      div_le_div_iff₀ (sq_pos_of_ne_zero hp1_ne) hp2_pos]
    nlinarith
  exact hsum_eq.trans_le (hsq_le.trans hquad)

private lemma sum_inv_pair_primeFactors_eq_le (M : ℕ) {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) :
    ∑ x ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = T),
        (x.1 * x.2 : ℝ)⁻¹ ≤ ∏ p ∈ T, (2 : ℝ) / ((p : ℝ) - 2) := by
  classical
  let P_set := (range (M + 1) ×ˢ range (M + 1)).filter (· ≠ (0, 0))
  let X := ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = T)
  have hpart_prod : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → (a * b).primeFactors = T →
      a = ∏ p ∈ T, p ^ a.factorization p := fun {a b} ha0 hb0 hab => by
    have hsub : a.primeFactors ⊆ T :=
      hab ▸ Nat.primeFactors_mono (dvd_mul_right a b) (mul_ne_zero ha0 hb0)
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization ha0]
    exact prod_subset hsub fun p _ hp => by
      rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization a ▸ hp), pow_zero]
  have hle : ∑ x ∈ X, (x.1 * x.2 : ℝ)⁻¹ ≤
      ∑ f ∈ T.pi (fun _ => P_set),
        ∏ p ∈ T.attach, ((p.val : ℝ)⁻¹) ^ ((f p.val p.property).1 + (f p.val p.property).2) := by
    refine sum_le_sum_of_injOn (fun x p _ => (x.1.factorization p, x.2.factorization p))
      ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hx1_p, hx1_pf⟩ := mem_filter.mp hx₁
      obtain ⟨hx2_p, hx2_pf⟩ := mem_filter.mp hx₂
      have ha1 := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp hx1_p).1).1
      have hb1 := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp hx1_p).2).1
      have ha2 := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp hx2_p).1).1
      have hb2 := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp hx2_p).2).1
      have heq_p : ∀ p ∈ T, x₁.1.factorization p = x₂.1.factorization p ∧
          x₁.2.factorization p = x₂.2.factorization p := fun p hp =>
        Prod.ext_iff.mp (congrFun (congrFun heq p) hp)
      ext
      · rw [hpart_prod ha1 hb1 hx1_pf, hpart_prod ha2 hb2 hx2_pf]
        exact prod_congr rfl fun p hp => by rw [(heq_p p hp).1]
      · rw [hpart_prod hb1 ha1 (mul_comm x₁.1 x₁.2 ▸ hx1_pf),
          hpart_prod hb2 ha2 (mul_comm x₂.1 x₂.2 ▸ hx2_pf)]
        exact prod_congr rfl fun p hp => by rw [(heq_p p hp).2]
    · rw [image_subset_iff]
      intro x hx
      obtain ⟨hx_prod, hx_pf⟩ := mem_filter.mp hx
      obtain ⟨ha1, haM⟩ := mem_Icc.mp (mem_product.mp hx_prod).1
      obtain ⟨hb1, hbM⟩ := mem_Icc.mp (mem_product.mp hx_prod).2
      refine mem_pi.mpr fun p hp => mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (((Nat.factorization_lt p (Nat.ne_of_gt ha1)).trans_le haM).trans
           (Nat.lt_succ_self M)),
         mem_range.mpr (((Nat.factorization_lt p (Nat.ne_of_gt hb1)).trans_le hbM).trans
           (Nat.lt_succ_self M))⟩, fun h0 => ?_⟩
      have hpos := (hT p hp).1.factorization_pos_of_dvd
        (mul_ne_zero (Nat.ne_of_gt ha1) (Nat.ne_of_gt hb1))
        (Nat.dvd_of_mem_primeFactors (hx_pf ▸ hp))
      rw [Nat.factorization_mul (Nat.ne_of_gt ha1) (Nat.ne_of_gt hb1), FunLike.coe_add,
        Pi.add_apply, (Prod.mk.inj h0).1, (Prod.mk.inj h0).2] at hpos
      exact Nat.not_lt_zero 0 hpos
    · intro x hx
      obtain ⟨hx_prod, hx_pf⟩ := mem_filter.mp hx
      have ha0 := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp hx_prod).1).1
      have hb0 := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp hx_prod).2).1
      have hmul : x.1 * x.2 = ∏ p ∈ T, p ^ (x.1.factorization p + x.2.factorization p) := by
        conv_lhs =>
          rw [hpart_prod ha0 hb0 hx_pf, hpart_prod hb0 ha0 (mul_comm x.1 x.2 ▸ hx_pf)]
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun p _ => (pow_add p _ _).symm
      dsimp only
      rw [(by exact_mod_cast hmul : (x.1 : ℝ) * x.2 =
          ∏ p ∈ T, (p : ℝ) ^ (x.1.factorization p + x.2.factorization p)),
        ← prod_inv_distrib, ← prod_attach]
      exact le_of_eq (prod_congr rfl fun p _ => by rw [← inv_pow])
  refine hle.trans (le_of_eq_of_le
    (prod_sum T (fun _ => P_set) (fun p z => ((p : ℝ)⁻¹) ^ (z.1 + z.2))).symm ?_)
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
    (fun p hp => sum_pair_geom_ne_zero_le (hT p hp).2 M)

private lemma two_div_prod_le_selbergTerms (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes)
    (hodd : ∀ p ∈ d.primeFactors, 3 ≤ p)
    (hnu : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ d → (2 : ℝ) / p ≤ s.nu p) :
    ∏ p ∈ d.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) ≤ s.selbergTerms d := by
  rw [selbergTerms_eq_prod s hd]
  refine prod_le_prod₀ (fun p hp => by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hodd p hp
    exact div_nonneg (by positivity) (by linarith)) fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp3 := hodd p hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rw [show (2 : ℝ) / ((p : ℝ) - 2) = (2 : ℝ) / p * (1 - (2 : ℝ) / p)⁻¹ by
    have : (p : ℝ) ≠ 0 := by linarith
    have : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp]
  exact mul_one_sub_inv_le_selbergTerms s hp_prime (hpd.trans hd) (by positivity)
    (hnu p hp_prime hp3 hpd)

private lemma half_harmonic_le_sum_odd_inv (K : ℕ) :
    (harmonic K : ℝ) ≤ 2 * ∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹ := by
  have heven_le : ∑ k ∈ (Icc 1 K).filter (fun k => ¬ Odd k), (k : ℝ)⁻¹ ≤
      ∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹ := by
    refine sum_le_sum_of_injOn (fun k => k - 1) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (mem_Icc.mp (mem_filter.mp hk₁).1).1
      have h2 := (mem_Icc.mp (mem_filter.mp hk₂).1).1
      dsimp only at heq; omega
    · rw [image_subset_iff]
      intro k hk
      obtain ⟨hk_icc, hk_no⟩ := mem_filter.mp hk
      obtain ⟨hk1, hkK⟩ := mem_Icc.mp hk_icc
      have hk_mod : k % 2 = 0 := Nat.not_odd_iff.mp hk_no
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega)⟩
    · intro k hk
      have hk1 := (mem_Icc.mp (mem_filter.mp hk).1).1
      have hk_mod : k % 2 = 0 := Nat.not_odd_iff.mp (mem_filter.mp hk).2
      exact inv_anti₀ (by exact_mod_cast (by omega : 0 < k - 1)) (by exact_mod_cast Nat.sub_le k 1)
  rw [harmonic_eq_sum_Icc_real K,
    ← sum_filter_add_sum_filter_not (Icc 1 K) Odd (fun k : ℕ => (k : ℝ)⁻¹), two_mul]
  exact add_le_add le_rfl heven_le

/-- Pure `Finset` quadratic logarithmic lower bound on `selbergSum s` in the 2-dimensional odd-prime
sieve setting (`ν(p) ≥ 2 / p` for odd primes `3 ≤ p ≤ √y`):
`(1 / 64) * (Real.log y) ^ 2 ≤ selbergSum s`. -/
theorem selbergSum_two_div_odd_ge_log_sq (s : SelbergSieve)
    (hP : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ √s.level → p ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ √s.level → p ∣ s.prodPrimes →
      (2 : ℝ) / p ≤ s.nu p) :
    (1 / 64 : ℝ) * (Real.log s.level) ^ 2 ≤ selbergSum s := by
  classical
  let K := ⌊√(√s.level)⌋₊
  have hy_nonneg : 0 ≤ s.level := zero_le_one.trans s.one_le_level
  have hlog_eq : Real.log √(√s.level) = (1 / 4 : ℝ) * Real.log s.level := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hy_nonneg]; ring
  have hodd_sum : (1 / 8 : ℝ) * Real.log s.level ≤ ∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹ := by
    have hlog_h := (log_le_harmonic_floor √(√s.level) (Real.sqrt_nonneg _)).trans
      (half_harmonic_le_sum_odd_inv K)
    rw [hlog_eq] at hlog_h; linarith
  have hlog_nonneg : 0 ≤ (1 / 8 : ℝ) * Real.log s.level :=
    mul_nonneg (by positivity) (Real.log_nonneg s.one_le_level)
  have hsq : (1 / 64 : ℝ) * (Real.log s.level) ^ 2 ≤
      (∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹) ^ 2 := by
    rw [show (1 / 64 : ℝ) * (Real.log s.level) ^ 2 = ((1 / 8 : ℝ) * Real.log s.level) ^ 2 by ring]
    exact sq_le_sq' (by linarith) hodd_sum
  let O := (Icc 1 K).filter Odd
  let D := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level ∧
    ∀ p ∈ d.primeFactors, 3 ≤ p)
  let rad : ℕ × ℕ → ℕ := fun x => ∏ p ∈ (x.1 * x.2).primeFactors, p
  have hmaps : ((O ×ˢ O : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo rad D := fun x hx => by
    obtain ⟨ha, hb⟩ := mem_product.mp hx
    obtain ⟨ha1, haK⟩ := mem_Icc.mp (mem_filter.mp ha).1
    have ha_odd := (mem_filter.mp ha).2
    obtain ⟨hb1, hbK⟩ := mem_Icc.mp (mem_filter.mp hb).1
    have hb_odd := (mem_filter.mp hb).2
    have hK_le : (K : ℝ) ≤ √(√s.level) := Nat.floor_le (Real.sqrt_nonneg _)
    have hx_real : (x.1 * x.2 : ℝ) ≤ √s.level := by
      rw [← Real.mul_self_sqrt (Real.sqrt_nonneg _)]
      exact mul_le_mul ((by exact_mod_cast haK : (x.1 : ℝ) ≤ K).trans hK_le)
        ((by exact_mod_cast hbK : (x.2 : ℝ) ≤ K).trans hK_le) (Nat.cast_nonneg _)
        (Real.sqrt_nonneg _)
    have hd_real : (rad x : ℝ) ≤ √s.level :=
      (by exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos ha1 hb1)
        (Nat.prod_primeFactors_dvd (x.1 * x.2))) : (rad x : ℝ) ≤ x.1 * x.2).trans hx_real
    have hd_pf : (rad x).primeFactors = (x.1 * x.2).primeFactors :=
      Nat.primeFactors_prod_primeFactors (x.1 * x.2)
    have hodd_d : ∀ p ∈ (rad x).primeFactors, 3 ≤ p := fun p hp => by
      rw [hd_pf] at hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun hp2 => (hp_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).elim
        (fun h1 => absurd (even_iff_two_dvd.mpr (hp2 ▸ h1)) (Nat.not_even_iff_odd.mpr ha_odd))
        (fun h2 => absurd (even_iff_two_dvd.mpr (hp2 ▸ h2)) (Nat.not_even_iff_odd.mpr hb_odd))
      have := hp_prime.two_le; omega
    have hd_pos : 0 < rad x := prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
    have hd_dvd_P : rad x ∣ s.prodPrimes := prod_primes_dvd s.prodPrimes
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) fun p hp => by
        have hpd_mem : p ∈ (rad x).primeFactors := hd_pf.symm ▸ hp
        have hpd : p ≤ rad x := Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hpd_mem)
        exact hP p (Nat.prime_of_mem_primeFactors hp) (hodd_d p hpd_mem)
          ((by exact_mod_cast hpd : (p : ℝ) ≤ rad x).trans hd_real)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_P, s.prodPrimes_ne_zero⟩, hd_real, hodd_d⟩
  have hsq_eq : (∑ a ∈ O, (a : ℝ)⁻¹) ^ 2 = ∑ x ∈ O ×ˢ O, (x.1 * x.2 : ℝ)⁻¹ := by
    rw [sq, sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun x _ => (mul_inv (x.1 : ℝ) (x.2 : ℝ)).symm
  calc (1 / 64 : ℝ) * (Real.log s.level) ^ 2
      ≤ ∑ x ∈ O ×ˢ O, (x.1 * x.2 : ℝ)⁻¹ := hsq_eq ▸ hsq
    _ = ∑ d ∈ D, ∑ x ∈ (O ×ˢ O).filter (fun x => rad x = d), (x.1 * x.2 : ℝ)⁻¹ :=
        (sum_fiberwise_of_maps_to hmaps (fun x => (x.1 * x.2 : ℝ)⁻¹)).symm
    _ ≤ ∑ d ∈ D, s.selbergTerms d := sum_le_sum fun d hd => by
        obtain ⟨hd_div, hd_le, hd_odd⟩ := mem_filter.mp hd
        have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd_div
        have hsub : (O ×ˢ O).filter (fun x => rad x = d) ⊆
            ((Icc 1 K) ×ˢ (Icc 1 K)).filter (fun x => (x.1 * x.2).primeFactors = d.primeFactors) :=
          fun x hx => by
            obtain ⟨hxO, hrad⟩ := mem_filter.mp hx
            obtain ⟨ha, hb⟩ := mem_product.mp hxO
            exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1⟩,
              (Nat.primeFactors_prod_primeFactors (x.1 * x.2)).symm.trans (hrad ▸ rfl)⟩
        have hsub_sum : ∑ x ∈ (O ×ˢ O).filter (fun x => rad x = d), (x.1 * x.2 : ℝ)⁻¹ ≤
            ∑ x ∈ ((Icc 1 K) ×ˢ (Icc 1 K)).filter
              (fun x => (x.1 * x.2).primeFactors = d.primeFactors), (x.1 * x.2 : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        refine hsub_sum.trans ((sum_inv_pair_primeFactors_eq_le K
          fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hd_odd p hp⟩).trans ?_)
        refine two_div_prod_le_selbergTerms s hdP hd_odd fun p hp_prime hp3 hpd => ?_
        have hp_real : (p : ℝ) ≤ √s.level :=
          (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors hd_div) hpd :
            (p : ℝ) ≤ d).trans hd_le
        exact hnu p hp_prime hp3 hp_real (hpd.trans hdP)
    _ ≤ selbergSum s := by
        rw [selbergSum]
        exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_filter.mpr
          ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩) fun d hd _ =>
          (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le

end Cslib.NumberTheory.SelbergSieve
