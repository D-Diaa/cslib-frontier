/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/NumberTheory/SelbergSieve.lean`)

public import CslibFrontier.Foundations.NumberTheory.SelbergSieve.UpperBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for the Selberg Sieve Denominator

This module establishes explicit non-asymptotic lower bounds for the truncated Selberg
denominator `selbergSum s = ∑_{d ∣ P, d ≤ √y} g(d)` ([Selberg1947]; [IwaniecKowalski2004];
[MontgomeryVaughan2007]).

Using pure `Finset` prime-power factorization without infinite series:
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

* [V. Brun, *La série $1/5 + 1/7 + \dots$*][Brun1919]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
* [A. Selberg, *On an elementary method in the theory of primes*][Selberg1947]
-/

public section

namespace Cslib.NumberTheory.SelbergSieve

open scoped BigOperators
open Finset

private lemma dvd_of_primeFactors_subset {S : Finset ℕ} {P : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ P) : ∏ p ∈ S, p ∣ P := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    have hp := (hS p (mem_insert_self p S)).1
    have hp_dvd := (hS p (mem_insert_self p S)).2
    have hS' : ∀ q ∈ S, q.Prime ∧ q ∣ P := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hp.coprime_iff_not_dvd.mpr fun h =>
        hpS (((hS' q hq).1.dvd_iff_eq hp.ne_one).mp h ▸ hq)
    rw [prod_insert hpS]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd (ih hS')

private lemma primeFactors_prod_pow {S : Finset ℕ} (f : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hf : ∀ p ∈ S, 0 < f p) : (∏ p ∈ S, p ^ f p).primeFactors = S := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hk0 : f p ≠ 0 := (hf p (mem_insert_self p S)).ne'
    have hm0 : ∏ q ∈ S, q ^ f q ≠ 0 := prod_ne_zero_iff.mpr fun q hq =>
      pow_ne_zero _ (hS q (mem_insert_of_mem hq)).ne_zero
    rw [prod_insert hpS, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm0,
      Nat.primeFactors_pow p hk0, hp.primeFactors,
      ih (fun q hq => hS q (mem_insert_of_mem hq)) (fun q hq => hf q (mem_insert_of_mem hq))]
    ext q
    simp

private lemma sum_geom_inv_prime_le {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ k ∈ range (M + 1), ((p : ℝ)⁻¹) ^ k ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hsub_pos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hinv_lt
  rw [geom_sum_eq hinv_lt.ne]
  calc (((p : ℝ)⁻¹) ^ (M + 1) - 1) / ((p : ℝ)⁻¹ - 1)
      = (1 - ((p : ℝ)⁻¹) ^ (M + 1)) / (1 - (p : ℝ)⁻¹) := by
        rw [← neg_div_neg_eq]; simp only [neg_sub]
    _ ≤ 1 / (1 - (p : ℝ)⁻¹) :=
        div_le_div_of_nonneg_right (sub_le_self 1 (by positivity)) hsub_pos.le
    _ = (1 - (p : ℝ)⁻¹)⁻¹ := one_div _

private lemma ordCompl_mem_subset_filter {M p : ℕ} {S : Finset ℕ} (hp : p.Prime) {m : ℕ}
    (hm : m ∈ (Icc 1 M).filter (fun m => m.primeFactors ⊆ insert p S)) :
    (m.factorization p, m / p ^ m.factorization p) ∈
      range (M + 1) ×ˢ (Icc 1 M).filter (fun r => r.primeFactors ⊆ S) := by
  obtain ⟨hm_icc, hm_pf⟩ := mem_filter.mp hm
  obtain ⟨hm1, hmM⟩ := mem_Icc.mp hm_icc
  have hm0 : m ≠ 0 := by omega
  set k := m.factorization p
  set r := m / p ^ k
  have hmul : p ^ k * r = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have hk_lt : k < M + 1 := by
    have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
    have hpm : p ^ k ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
    omega
  have hr0 : r ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact hm0 hmul.symm
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  have hr_pf : r.primeFactors ⊆ S := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_r : q ∣ r := Nat.dvd_of_mem_primeFactors hq
    have hq_dvd_m : q ∣ m := hq_dvd_r.trans (hmul ▸ dvd_mul_left r (p ^ k))
    have hq_mem : q ∈ insert p S := hm_pf (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, hm0⟩)
    have hqp : q ≠ p := fun h => by subst h; exact Nat.not_dvd_ordCompl hp hm0 hq_dvd_r
    exact (mem_insert.mp hq_mem).resolve_left hqp
  exact mem_product.mpr ⟨mem_range.mpr hk_lt,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hr_pos, (Nat.div_le_self m (p ^ k)).trans hmM⟩, hr_pf⟩⟩

private lemma sum_inv_primeFactors_subset_insert_le {M p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (ih :
      ∑ r ∈ (Icc 1 M).filter (fun r => r.primeFactors ⊆ S), (r : ℝ)⁻¹ ≤
        ∏ q ∈ S, (1 - (q : ℝ)⁻¹)⁻¹) (hpS : p ∉ S) :
    ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors ⊆ insert p S), (m : ℝ)⁻¹ ≤
      ∏ q ∈ insert p S, (1 - (q : ℝ)⁻¹)⁻¹ := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hsub_nonneg : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1.le))
  let U := range (M + 1) ×ˢ (Icc 1 M).filter (fun r => r.primeFactors ⊆ S)
  have hle : ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors ⊆ insert p S), (m : ℝ)⁻¹ ≤
      ∑ x ∈ U, ((p : ℝ)⁻¹) ^ x.1 * (x.2 : ℝ)⁻¹ := by
    refine sum_le_sum_of_injOn (fun m => (m.factorization p, m / p ^ m.factorization p))
      ?_ (image_subset_iff.mpr fun _ hm => ordCompl_mem_subset_filter hp hm) ?_
      (fun _ _ _ => by positivity)
    · intro m₁ _ m₂ _ heq
      obtain ⟨hk, hr⟩ := Prod.ext_iff.mp heq
      dsimp only at hk hr
      have h1 : p ^ m₁.factorization p * (m₁ / p ^ m₁.factorization p) = m₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ p)
      have h2 : p ^ m₂.factorization p * (m₂ / p ^ m₂.factorization p) = m₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ p)
      calc m₁ = p ^ m₁.factorization p * (m₁ / p ^ m₁.factorization p) := h1.symm
        _ = p ^ m₂.factorization p * (m₂ / p ^ m₂.factorization p) := by rw [hr, hk]
        _ = m₂ := h2
    · intro m _
      have hmul : (p : ℝ) ^ m.factorization p * ((m / p ^ m.factorization p : ℕ) : ℝ) = m := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      dsimp only
      rw [inv_pow, ← mul_inv, hmul]
  calc ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors ⊆ insert p S), (m : ℝ)⁻¹
      ≤ ∑ x ∈ U, ((p : ℝ)⁻¹) ^ x.1 * (x.2 : ℝ)⁻¹ := hle
    _ = (∑ k ∈ range (M + 1), ((p : ℝ)⁻¹) ^ k) *
          ∑ r ∈ (Icc 1 M).filter (fun r => r.primeFactors ⊆ S), (r : ℝ)⁻¹ := by
        dsimp only [U]
        rw [sum_product]
        dsimp only
        rw [← sum_mul_sum]
    _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * ∏ q ∈ S, (1 - (q : ℝ)⁻¹)⁻¹ :=
        mul_le_mul (sum_geom_inv_prime_le hp M) ih
          (sum_nonneg fun _ _ => by positivity) hsub_nonneg
    _ = ∏ q ∈ insert p S, (1 - (q : ℝ)⁻¹)⁻¹ := by
        rw [prod_insert hpS]

private lemma sum_inv_primeFactors_subset_le (M : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors ⊆ S), (m : ℝ)⁻¹ ≤
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [prod_empty]
    have hsub : (Icc 1 M).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      rw [mem_singleton]
      obtain ⟨hm_icc, hm_pf⟩ := mem_filter.mp hm
      obtain ⟨hm1, _⟩ := mem_Icc.mp hm_icc
      by_contra hne
      have hmem : m.minFac ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd m, by omega⟩
      exact notMem_empty m.minFac (hm_pf hmem)
    calc ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors ⊆ ∅), (m : ℝ)⁻¹
        ≤ ∑ m ∈ ({1} : Finset ℕ), (m : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    exact sum_inv_primeFactors_subset_insert_le hp (ih hS') hpS

private lemma sum_inv_primeFactors_eq_le (M : ℕ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors = T), (m : ℝ)⁻¹ ≤
      ∏ p ∈ T, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) := by
  let d := ∏ p ∈ T, p
  have hle : ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors = T), (m : ℝ)⁻¹ ≤
      ∑ r ∈ (Icc 1 M).filter (fun r => r.primeFactors ⊆ T), (d : ℝ)⁻¹ * (r : ℝ)⁻¹ := by
    refine sum_le_sum_of_injOn (fun m => m / d) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro m₁ hm₁ m₂ hm₂ heq
      dsimp only at heq
      have hdm₁ : d ∣ m₁ := by
        dsimp only [d]
        rw [← (mem_filter.mp hm₁).2]
        exact Nat.prod_primeFactors_dvd m₁
      have hdm₂ : d ∣ m₂ := by
        dsimp only [d]
        rw [← (mem_filter.mp hm₂).2]
        exact Nat.prod_primeFactors_dvd m₂
      rw [← Nat.mul_div_cancel' hdm₁, ← Nat.mul_div_cancel' hdm₂, heq]
    · rw [image_subset_iff]
      intro m hm
      obtain ⟨hm_icc, hm_pf⟩ := mem_filter.mp hm
      obtain ⟨hm1, hmM⟩ := mem_Icc.mp hm_icc
      have hdm : d ∣ m := by
        dsimp only [d]
        rw [← hm_pf]
        exact Nat.prod_primeFactors_dvd m
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hr0 : m / d ≠ 0 := fun h => by
        rw [h, mul_zero] at hmul
        omega
      have hr_pos : 0 < m / d := Nat.pos_of_ne_zero hr0
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hr_pos, (Nat.div_le_self m d).trans hmM⟩, ?_⟩
      intro q hq
      rw [← hm_pf]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.dvd_of_mem_primeFactors hq).trans ⟨d, by rw [mul_comm, hmul]⟩, by omega⟩
    · intro m hm
      have hdm : d ∣ m := by
        dsimp only [d]
        rw [← (mem_filter.mp hm).2]
        exact Nat.prod_primeFactors_dvd m
      have hmul : (d : ℝ) * ((m / d : ℕ) : ℝ) = m := by exact_mod_cast Nat.mul_div_cancel' hdm
      rw [← mul_inv, hmul]
  calc ∑ m ∈ (Icc 1 M).filter (fun m => m.primeFactors = T), (m : ℝ)⁻¹
      ≤ (d : ℝ)⁻¹ * ∑ r ∈ (Icc 1 M).filter (fun r => r.primeFactors ⊆ T), (r : ℝ)⁻¹ := by
        rwa [mul_sum]
    _ ≤ (d : ℝ)⁻¹ * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_inv_primeFactors_subset_le M hT)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (∏ p ∈ T, (p : ℝ)⁻¹) * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ := by
        dsimp only [d]
        rw [Nat.cast_prod, ← prod_inv_distrib]
    _ = ∏ p ∈ T, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) := prod_mul_distrib.symm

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
    (hnu : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → (1 : ℝ) / p ≤ s.nu p) :
    ∏ p ∈ d.primeFactors, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) ≤ s.selbergTerms d := by
  rw [selbergTerms_eq_prod s hd]
  refine prod_le_prod₀ (fun p hp => mul_nonneg (by positivity)
    (inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))))) fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  simpa only [one_div] using
    mul_one_sub_inv_le_selbergTerms s hp_prime hp_dvd (by positivity) (hnu p hp_prime hp_dvd)

private lemma prod_one_sub_inv_eq_div_totient {q : ℕ} (hq0 : q ≠ 0) :
    ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = (q : ℝ) / q.totient := by
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa using hq
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have htot_ne : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)).ne'
  have hprod_ne : ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := fun h => by
    rw [h, mul_zero] at htot
    exact htot_ne htot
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
  refine sum_congr rfl fun n _ => by simp

private lemma mem_sigma_coprime_split (s : SelbergSieve) {q n : ℕ} (hq0 : q ≠ 0)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes)
    (hn : n ∈ Icc 1 ⌊√s.level⌋₊) :
    let d := ∏ p ∈ n.primeFactors \ q.primeFactors, p
    let a := ∏ p ∈ n.primeFactors ∩ q.primeFactors, p ^ n.factorization p
    let b := ∏ p ∈ n.primeFactors \ q.primeFactors, p ^ n.factorization p
    d ∈ s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level) ∧
      a ∈ (Icc 1 ⌊√s.level⌋₊).filter (fun x => x.primeFactors ⊆ q.primeFactors) ∧
      b ∈ (Icc 1 ⌊√s.level⌋₊).filter (fun x => x.primeFactors = d.primeFactors) := by
  classical
  obtain ⟨hn1, hnM⟩ := mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  set T := n.primeFactors \ q.primeFactors
  set d := ∏ p ∈ T, p
  set a := ∏ p ∈ n.primeFactors ∩ q.primeFactors, p ^ n.factorization p
  set b := ∏ p ∈ T, p ^ n.factorization p
  have hab : a * b = n := factor_coprime_split hn0
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hn0 hab.symm
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hn0 hab.symm
  have ha_le : a ≤ n := hab ▸ Nat.le_mul_of_pos_right a (by omega)
  have hb_le : b ≤ n := hab ▸ Nat.le_mul_of_pos_left b (by omega)
  have hd_dvd_b : d ∣ b := prod_dvd_prod_of_dvd _ _ fun p hp => by
    have hmem := sdiff_subset hp
    simpa only [pow_one] using pow_dvd_pow p <|
      (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hmem) hn0).mp
        (Nat.dvd_of_mem_primeFactors hmem)
  have hd_le_n : d ≤ n := (Nat.le_of_dvd (by omega) hd_dvd_b).trans hb_le
  have hd_real : (d : ℝ) ≤ √s.level :=
    (by exact_mod_cast hd_le_n.trans hnM : (d : ℝ) ≤ (⌊√s.level⌋₊ : ℝ)).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
  have hd_dvd_P : d ∣ s.prodPrimes := dvd_of_primeFactors_subset fun p hp => by
    have hp_prime := Nat.prime_of_mem_primeFactors (sdiff_subset hp)
    have hnotq : ¬ p ∣ q := fun hdvd => (mem_sdiff.mp hp).2
      (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hq0⟩)
    have hpd : p ≤ d := Nat.le_of_dvd (prod_pos fun _ h => (Nat.prime_of_mem_primeFactors
      (sdiff_subset h)).pos) (dvd_prod_of_mem id hp)
    have hp_real : (p : ℝ) ≤ √s.level :=
      (by exact_mod_cast hpd : (p : ℝ) ≤ d).trans hd_real
    exact ⟨hp_prime, hP p hp_prime hp_real hnotq⟩
  have ha_pf : a.primeFactors ⊆ q.primeFactors := by
    rw [primeFactors_prod_pow (S := n.primeFactors ∩ q.primeFactors) _
      (fun p hp => Nat.prime_of_mem_primeFactors (inter_subset_left hp))
      (fun p hp => (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors
        (inter_subset_left hp)) hn0).mp (Nat.dvd_of_mem_primeFactors (inter_subset_left hp)))]
    exact inter_subset_right
  have hb_pf : b.primeFactors = d.primeFactors := by
    have hb_eq := primeFactors_prod_pow (S := T) (fun p => n.factorization p)
      (fun p hp => Nat.prime_of_mem_primeFactors (sdiff_subset hp))
      (fun p hp => (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors
        (sdiff_subset hp)) hn0).mp (Nat.dvd_of_mem_primeFactors (sdiff_subset hp)))
    have hd_eq : d.primeFactors = T := by
      simpa only [pow_one] using primeFactors_prod_pow (S := T) (fun _ => 1)
        (fun p hp => Nat.prime_of_mem_primeFactors (sdiff_subset hp)) (fun _ _ => zero_lt_one)
    exact hb_eq.trans hd_eq.symm
  exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_P, s.prodPrimes_ne_zero⟩, hd_real⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ha_le.trans hnM⟩, ha_pf⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hb_le.trans hnM⟩, hb_pf⟩⟩

/-- Pure `Finset` harmonic lower bound on `selbergSum s` in the 1-dimensional coprime-to-`q`
sieve setting (`ν(p) ≥ 1 / p` for primes `p ≤ √y` not dividing `q`). -/
theorem selbergSum_one_div_coprime_ge_harmonic (s : SelbergSieve) {q : ℕ} (hq0 : q ≠ 0)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → (1 : ℝ) / p ≤ s.nu p) :
    (harmonic ⌊√s.level⌋₊ : ℝ) ≤ ((q : ℝ) / q.totient) * selbergSum s := by
  classical
  let M := ⌊√s.level⌋₊
  let Q := q.primeFactors
  let D := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level)
  let A := (Icc 1 M).filter (fun a => a.primeFactors ⊆ Q)
  let B := fun d : ℕ => (Icc 1 M).filter (fun b => b.primeFactors = d.primeFactors)
  let F := D.sigma fun d => A ×ˢ B d
  have hle : ∑ n ∈ Icc 1 M, (n : ℝ)⁻¹ ≤ ∑ x ∈ F, (x.2.1 : ℝ)⁻¹ * (x.2.2 : ℝ)⁻¹ := by
    refine sum_le_sum_of_injOn (fun n => ⟨∏ p ∈ n.primeFactors \ Q, p,
        (∏ p ∈ n.primeFactors ∩ Q, p ^ n.factorization p,
          ∏ p ∈ n.primeFactors \ Q, p ^ n.factorization p)⟩)
      ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro n₁ hn₁ n₂ hn₂ heq
      have h10 : n₁ ≠ 0 := by have := (mem_Icc.mp hn₁).1; omega
      have h20 : n₂ ≠ 0 := by have := (mem_Icc.mp hn₂).1; omega
      have hmul := congrArg (fun x : Σ _ : ℕ, ℕ × ℕ => x.2.1 * x.2.2) heq
      dsimp only at hmul
      rwa [factor_coprime_split h10, factor_coprime_split h20] at hmul
    · rw [image_subset_iff]
      intro n hn
      obtain ⟨hd, ha, hb⟩ := mem_sigma_coprime_split s hq0 hP hn
      exact mem_sigma.mpr ⟨hd, mem_product.mpr ⟨ha, hb⟩⟩
    · intro n hn
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      have hmul : ((∏ p ∈ n.primeFactors ∩ Q, p ^ n.factorization p : ℕ) : ℝ) *
          ((∏ p ∈ n.primeFactors \ Q, p ^ n.factorization p : ℕ) : ℝ) = n := by
        exact_mod_cast factor_coprime_split hn0
      dsimp only
      rw [← mul_inv, hmul]
  have hprod_nonneg : 0 ≤ ∏ p ∈ Q, (1 - (p : ℝ)⁻¹)⁻¹ := prod_nonneg fun p hp =>
    inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)))
  have hprod : ∑ x ∈ F, (x.2.1 : ℝ)⁻¹ * (x.2.2 : ℝ)⁻¹ ≤
      ((q : ℝ) / q.totient) * selbergSum s := by
    dsimp only [F]
    rw [sum_sigma]
    calc ∑ d ∈ D, ∑ x ∈ A ×ˢ B d, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹
        = ∑ d ∈ D, (∑ a ∈ A, (a : ℝ)⁻¹) * (∑ b ∈ B d, (b : ℝ)⁻¹) := by
          refine sum_congr rfl fun d _ => ?_
          rw [sum_product]
          dsimp only
          rw [← sum_mul_sum]
      _ ≤ ∑ d ∈ D, (∏ p ∈ Q, (1 - (p : ℝ)⁻¹)⁻¹) * s.selbergTerms d := by
          refine sum_le_sum fun d hd => mul_le_mul
            (sum_inv_primeFactors_subset_le M fun p hp => Nat.prime_of_mem_primeFactors hp)
            ((sum_inv_primeFactors_eq_le M fun p hp => Nat.prime_of_mem_primeFactors hp).trans
              (prod_one_div_le_selbergTerms s (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hnu))
            (sum_nonneg fun _ _ => by positivity) hprod_nonneg
      _ = ((q : ℝ) / q.totient) * selbergSum s := by
          rw [← mul_sum, prod_one_sub_inv_eq_div_totient hq0, selbergSum]
  rw [harmonic_eq_sum_Icc_real M]
  exact hle.trans hprod

/-- Logarithmic lower bound on `selbergSum s` in the 1-dimensional coprime-to-`q` sieve setting:
`(φ(q) / q) * Real.log √y ≤ selbergSum s`. -/
theorem selbergSum_one_div_coprime_ge_log (s : SelbergSieve) {q : ℕ} (hq0 : q ≠ 0)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → (1 : ℝ) / p ≤ s.nu p) :
    ((q.totient : ℝ) / q) * Real.log √s.level ≤ selbergSum s := by
  have hharm := (log_le_harmonic_floor √s.level (Real.sqrt_nonneg _)).trans
    (selbergSum_one_div_coprime_ge_harmonic s hq0 hP hnu)
  have htot_pos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hmul := mul_le_mul_of_nonneg_left hharm (div_nonneg htot_pos.le hq_pos.le)
  calc ((q.totient : ℝ) / q) * Real.log √s.level
      ≤ ((q.totient : ℝ) / q) * (((q : ℝ) / q.totient) * selbergSum s) := hmul
    _ = selbergSum s := by
        field_simp

private lemma sum_pair_geom_ne_zero_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (M : ℕ) :
    ∑ x ∈ (range (M + 1) ×ˢ range (M + 1)).filter (· ≠ (0, 0)), ((p : ℝ)⁻¹) ^ (x.1 + x.2) ≤
      (2 : ℝ) / ((p : ℝ) - 2) := by
  classical
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hsub1 : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hfil : (range (M + 1) ×ˢ range (M + 1)).filter (· ≠ (0, 0)) =
      (range (M + 1) ×ˢ range (M + 1)).erase (0, 0) := by
    ext x; simp [and_comm]
  have h0_mem : ((0, 0) : ℕ × ℕ) ∈ range (M + 1) ×ˢ range (M + 1) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.succ_pos M), mem_range.mpr (Nat.succ_pos M)⟩
  set S := ∑ i ∈ range (M + 1), ((p : ℝ)⁻¹) ^ i
  have hS_nonneg : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hS_le : S ≤ (1 - (p : ℝ)⁻¹)⁻¹ := sum_geom_inv_prime_le hp M
  have hsum_eq : ∑ x ∈ (range (M + 1) ×ˢ range (M + 1)).filter (· ≠ (0, 0)),
      ((p : ℝ)⁻¹) ^ (x.1 + x.2) = S ^ 2 - 1 := by
    rw [hfil, sum_erase_eq_sub h0_mem]
    simp only [zero_add, pow_zero]
    congr 1
    rw [sum_product]
    dsimp only
    simp_rw [pow_add]
    rw [sq, ← sum_mul_sum]
  have hsq_le : S ^ 2 - 1 ≤ ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 - 1 :=
    sub_le_sub_right (sq_le_sq' (by linarith) hS_le) 1
  have hquad : ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 - 1 ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2_pos : 0 < (p : ℝ) - 2 := by linarith
    have hinv_eq : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp
    rw [hinv_eq, div_pow, div_sub_one (pow_ne_zero 2 hp1_ne),
      div_le_div_iff₀ (sq_pos_of_ne_zero hp1_ne) hp2_pos]
    nlinarith
  exact hsum_eq.trans_le (hsq_le.trans hquad)

private lemma pair_ordCompl_primeFactors_eq {p : ℕ} {T : Finset ℕ} (hp : p.Prime) (hpT : p ∉ T)
    (hT' : ∀ q ∈ T, q.Prime ∧ 3 ≤ q) {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpf : (a * b).primeFactors = insert p T) :
    ((a / p ^ a.factorization p) * (b / p ^ b.factorization p)).primeFactors = T := by
  set i := a.factorization p
  set j := b.factorization p
  set a' := a / p ^ i
  set b' := b / p ^ j
  have ha_eq : p ^ i * a' = a := Nat.mul_div_cancel' (Nat.ordProj_dvd a p)
  have hb_eq : p ^ j * b' = b := Nat.mul_div_cancel' (Nat.ordProj_dvd b p)
  have ha'0 : a' ≠ 0 := fun h => by rw [h, mul_zero] at ha_eq; exact ha0 ha_eq.symm
  have hb'0 : b' ≠ 0 := fun h => by rw [h, mul_zero] at hb_eq; exact hb0 hb_eq.symm
  have hp_not_ab : ¬ p ∣ a' * b' := fun hdvd =>
    (hp.dvd_mul.mp hdvd).elim (Nat.not_dvd_ordCompl hp ha0) (Nat.not_dvd_ordCompl hp hb0)
  ext q
  rw [Nat.mem_primeFactors]
  refine ⟨fun ⟨hq, hqdvd, _⟩ => ?_, fun hqT => ?_⟩
  · have hq_in : q ∈ insert p T := by
      rw [← hpf]
      refine Nat.mem_primeFactors.mpr ⟨hq, hqdvd.trans ?_, mul_ne_zero ha0 hb0⟩
      calc a' * b' ∣ p ^ i * a' * (p ^ j * b') := mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)
        _ = a * b := by rw [ha_eq, hb_eq]
    exact (mem_insert.mp hq_in).resolve_left fun hqp => hp_not_ab (hqp ▸ hqdvd)
  · have hq_in : q ∈ (a * b).primeFactors := by rw [hpf]; exact mem_insert_of_mem hqT
    have hq_p := (hT' q hqT).1
    have hq_dvd : q ∣ p ^ (i + j) * (a' * b') := by
      have hmul : p ^ (i + j) * (a' * b') = a * b := by
        rw [pow_add, mul_mul_mul_comm, ha_eq, hb_eq]
      rw [hmul]
      exact Nat.dvd_of_mem_primeFactors hq_in
    have hqp : q ≠ p := fun h => hpT (h ▸ hqT)
    have hcop : q.Coprime (p ^ (i + j)) :=
      (hq_p.coprime_iff_not_dvd.mpr fun h =>
        hqp (((hp.dvd_iff_eq hq_p.ne_one).mp h).symm)).pow_right _
    exact ⟨hq_p, hcop.dvd_of_dvd_mul_left hq_dvd, mul_ne_zero ha'0 hb'0⟩

private lemma mem_product_pair_split {M p : ℕ} {T : Finset ℕ} (hp : p.Prime) (hpT : p ∉ T)
    (hT' : ∀ q ∈ T, q.Prime ∧ 3 ≤ q) {x : ℕ × ℕ}
    (hx : x ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = insert p T)) :
    ((x.1.factorization p, x.2.factorization p),
        (x.1 / p ^ x.1.factorization p, x.2 / p ^ x.2.factorization p)) ∈
      ((range (M + 1) ×ˢ range (M + 1)).filter (· ≠ (0, 0))) ×ˢ
        (((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun y => (y.1 * y.2).primeFactors = T)) := by
  obtain ⟨hx_prod, hx_pf⟩ := mem_filter.mp hx
  obtain ⟨ha, hb⟩ := mem_product.mp hx_prod
  obtain ⟨ha1, haM⟩ := mem_Icc.mp ha
  obtain ⟨hb1, hbM⟩ := mem_Icc.mp hb
  set i := x.1.factorization p
  set j := x.2.factorization p
  set a' := x.1 / p ^ i
  set b' := x.2 / p ^ j
  have ha_eq : p ^ i * a' = x.1 := Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)
  have hb_eq : p ^ j * b' = x.2 := Nat.mul_div_cancel' (Nat.ordProj_dvd x.2 p)
  have ha'0 : a' ≠ 0 := fun h => by rw [h, mul_zero] at ha_eq; omega
  have hb'0 : b' ≠ 0 := fun h => by rw [h, mul_zero] at hb_eq; omega
  have hi_lt : i < M + 1 := by
    have hk2 : i < 2 ^ i := Nat.lt_two_pow_self
    have h2p : 2 ^ i ≤ p ^ i := Nat.pow_le_pow_left hp.two_le i
    have hpa : p ^ i ≤ x.1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x.1 p)
    omega
  have hj_lt : j < M + 1 := by
    have hk2 : j < 2 ^ j := Nat.lt_two_pow_self
    have h2p : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
    have hpb : p ^ j ≤ x.2 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x.2 p)
    omega
  have hij_ne : (i, j) ≠ (0, 0) := by
    intro h0
    have hi0 : i = 0 := (Prod.ext_iff.mp h0).1
    have hj0 : j = 0 := (Prod.ext_iff.mp h0).2
    have hp_mem : p ∈ (x.1 * x.2).primeFactors := by rw [hx_pf]; exact mem_insert_self p T
    have hp_dvd : p ∣ x.1 * x.2 := Nat.dvd_of_mem_primeFactors hp_mem
    rcases hp.dvd_mul.mp hp_dvd with hp1 | hp2
    · have h1 := (Nat.Prime.dvd_iff_one_le_factorization hp (by omega)).mp hp1; omega
    · have h2 := (Nat.Prime.dvd_iff_one_le_factorization hp (by omega)).mp hp2; omega
  have hab_pf := pair_ordCompl_primeFactors_eq hp hpT hT' (by omega) (by omega) hx_pf
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr hi_lt, mem_range.mpr hj_lt⟩, hij_ne⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha'0,
        (Nat.div_le_self x.1 (p ^ i)).trans haM⟩,
      mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb'0, (Nat.div_le_self x.2 (p ^ j)).trans hbM⟩⟩, hab_pf⟩⟩

private lemma sum_inv_pair_primeFactors_insert_le {M p : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpT : p ∉ T) (hT' : ∀ q ∈ T, q.Prime ∧ 3 ≤ q)
    (ih : ∑ y ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun y => (y.1 * y.2).primeFactors = T),
        (y.1 * y.2 : ℝ)⁻¹ ≤ ∏ q ∈ T, (2 : ℝ) / ((q : ℝ) - 2)) :
    ∑ x ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = insert p T),
        (x.1 * x.2 : ℝ)⁻¹ ≤ ∏ q ∈ insert p T, (2 : ℝ) / ((q : ℝ) - 2) := by
  classical
  let P_set := (range (M + 1) ×ˢ range (M + 1)).filter (· ≠ (0, 0))
  let Y_set := ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun y => (y.1 * y.2).primeFactors = T)
  have hle : ∑ x ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter
        (fun x => (x.1 * x.2).primeFactors = insert p T), (x.1 * x.2 : ℝ)⁻¹ ≤
      ∑ z ∈ P_set ×ˢ Y_set, ((p : ℝ)⁻¹) ^ (z.1.1 + z.1.2) * (z.2.1 * z.2.2 : ℝ)⁻¹ := by
    refine sum_le_sum_of_injOn (fun x => ((x.1.factorization p, x.2.factorization p),
        (x.1 / p ^ x.1.factorization p, x.2 / p ^ x.2.factorization p)))
      ?_ (image_subset_iff.mpr fun _ hx => mem_product_pair_split hp hpT hT' hx)
      ?_ (fun _ _ _ => by positivity)
    · intro x₁ _ x₂ _ heq
      obtain ⟨hleft, hright⟩ := Prod.ext_iff.mp heq
      obtain ⟨hi, hj⟩ := Prod.ext_iff.mp hleft
      obtain ⟨ha, hb⟩ := Prod.ext_iff.mp hright
      dsimp only at hi hj ha hb
      have h11 : p ^ x₁.1.factorization p * (x₁.1 / p ^ x₁.1.factorization p) = x₁.1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd x₁.1 p)
      have h12 : p ^ x₁.2.factorization p * (x₁.2 / p ^ x₁.2.factorization p) = x₁.2 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd x₁.2 p)
      have h21 : p ^ x₂.1.factorization p * (x₂.1 / p ^ x₂.1.factorization p) = x₂.1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd x₂.1 p)
      have h22 : p ^ x₂.2.factorization p * (x₂.2 / p ^ x₂.2.factorization p) = x₂.2 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd x₂.2 p)
      ext
      · calc x₁.1 = p ^ x₁.1.factorization p * (x₁.1 / p ^ x₁.1.factorization p) := h11.symm
          _ = p ^ x₂.1.factorization p * (x₂.1 / p ^ x₂.1.factorization p) := by rw [ha, hi]
          _ = x₂.1 := h21
      · calc x₁.2 = p ^ x₁.2.factorization p * (x₁.2 / p ^ x₁.2.factorization p) := h12.symm
          _ = p ^ x₂.2.factorization p * (x₂.2 / p ^ x₂.2.factorization p) := by rw [hb, hj]
          _ = x₂.2 := h22
    · intro x _
      have ha_eq : (p : ℝ) ^ x.1.factorization p *
          ((x.1 / p ^ x.1.factorization p : ℕ) : ℝ) = x.1 := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)
      have hb_eq : (p : ℝ) ^ x.2.factorization p *
          ((x.2 / p ^ x.2.factorization p : ℕ) : ℝ) = x.2 := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.ordProj_dvd x.2 p)
      dsimp only
      rw [inv_pow, ← mul_inv, pow_add, show ((p : ℝ) ^ x.1.factorization p *
          (p : ℝ) ^ x.2.factorization p) * (((x.1 / p ^ x.1.factorization p : ℕ) : ℝ) *
          ((x.2 / p ^ x.2.factorization p : ℕ) : ℝ)) =
          ((p : ℝ) ^ x.1.factorization p * ((x.1 / p ^ x.1.factorization p : ℕ) : ℝ)) *
          ((p : ℝ) ^ x.2.factorization p * ((x.2 / p ^ x.2.factorization p : ℕ) : ℝ)) by ring,
        ha_eq, hb_eq]
  have hp2_nonneg : (0 : ℝ) ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    exact div_nonneg (by positivity) (by linarith)
  calc ∑ x ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = insert p T),
          (x.1 * x.2 : ℝ)⁻¹
      ≤ ∑ z ∈ P_set ×ˢ Y_set, ((p : ℝ)⁻¹) ^ (z.1.1 + z.1.2) * (z.2.1 * z.2.2 : ℝ)⁻¹ := hle
    _ = (∑ z₁ ∈ P_set, ((p : ℝ)⁻¹) ^ (z₁.1 + z₁.2)) * ∑ z₂ ∈ Y_set, (z₂.1 * z₂.2 : ℝ)⁻¹ := by
        dsimp only [P_set, Y_set]
        rw [sum_product]
        dsimp only
        rw [← sum_mul_sum]
    _ ≤ ((2 : ℝ) / ((p : ℝ) - 2)) * ∏ q ∈ T, (2 : ℝ) / ((q : ℝ) - 2) :=
        mul_le_mul (sum_pair_geom_ne_zero_le hp hp3 M) ih
          (sum_nonneg fun _ _ => by positivity) hp2_nonneg
    _ = ∏ q ∈ insert p T, (2 : ℝ) / ((q : ℝ) - 2) := by
        rw [prod_insert hpT]

private lemma sum_inv_pair_primeFactors_eq_le (M : ℕ) {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) :
    ∑ x ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = T),
        (x.1 * x.2 : ℝ)⁻¹ ≤ ∏ p ∈ T, (2 : ℝ) / ((p : ℝ) - 2) := by
  classical
  induction T using Finset.induction with
  | empty =>
    rw [prod_empty]
    have hsub : ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = ∅) ⊆
        {(1, 1)} := by
      intro x hx
      obtain ⟨hx_prod, hx_pf⟩ := mem_filter.mp hx
      obtain ⟨ha, hb⟩ := mem_product.mp hx_prod
      have ha1 := (mem_Icc.mp ha).1
      have hb1 := (mem_Icc.mp hb).1
      have hab1 : x.1 * x.2 = 1 := by
        by_contra hne
        have h2 : 2 ≤ x.1 * x.2 := by
          rcases Nat.eq_or_lt_of_le ha1 with ha_eq | ha_gt
          · rcases Nat.eq_or_lt_of_le hb1 with hb_eq | hb_gt
            · exact absurd (by rw [← ha_eq, ← hb_eq]) hne
            · rw [← ha_eq, one_mul]; omega
          · exact le_trans ha_gt (Nat.le_mul_of_pos_right x.1 (by omega))
        have hmem : (x.1 * x.2).minFac ∈ (x.1 * x.2).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
        rw [hx_pf] at hmem
        exact notMem_empty _ hmem
      rw [mem_singleton, Prod.ext_iff]
      exact ⟨Nat.eq_one_of_mul_eq_one_right hab1, Nat.eq_one_of_mul_eq_one_left hab1⟩
    calc ∑ x ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = ∅),
            (x.1 * x.2 : ℝ)⁻¹
        ≤ ∑ x ∈ ({(1, 1)} : Finset (ℕ × ℕ)), (x.1 * x.2 : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p T hpT ih =>
    have hp := (hT p (mem_insert_self p T)).1
    have hp3 := (hT p (mem_insert_self p T)).2
    have hT' : ∀ q ∈ T, q.Prime ∧ 3 ≤ q := fun q hq => hT q (mem_insert_of_mem hq)
    exact sum_inv_pair_primeFactors_insert_le hp hp3 hpT hT' (ih hT')

private lemma two_div_prod_le_selbergTerms (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes)
    (hodd : ∀ p ∈ d.primeFactors, 3 ≤ p)
    (hnu : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ s.prodPrimes → (2 : ℝ) / p ≤ s.nu p) :
    ∏ p ∈ d.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) ≤ s.selbergTerms d := by
  rw [selbergTerms_eq_prod s hd]
  refine prod_le_prod₀ (fun p hp => by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hodd p hp
    exact div_nonneg (by positivity) (by linarith)) fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp3 := hodd p hp
  have hp_dvd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have heq : (2 : ℝ) / p * (1 - (2 : ℝ) / p)⁻¹ = (2 : ℝ) / ((p : ℝ) - 2) := by
    have : (p : ℝ) ≠ 0 := by linarith
    have : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  rw [← heq]
  exact mul_one_sub_inv_le_selbergTerms s hp_prime hp_dvd (by positivity)
    (hnu p hp_prime hp3 hp_dvd)

private lemma half_harmonic_le_sum_odd_inv (K : ℕ) :
    (harmonic K : ℝ) ≤ 2 * ∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹ := by
  have heven_le : ∑ k ∈ (Icc 1 K).filter (fun k => ¬ Odd k), (k : ℝ)⁻¹ ≤
      ∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹ := by
    refine sum_le_sum_of_injOn (fun k => k - 1) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 := (mem_Icc.mp (mem_filter.mp hk₁).1).1
      have h2 := (mem_Icc.mp (mem_filter.mp hk₂).1).1
      omega
    · rw [image_subset_iff]
      intro k hk
      obtain ⟨hk_icc, hk_no⟩ := mem_filter.mp hk
      obtain ⟨hk1, hkK⟩ := mem_Icc.mp hk_icc
      have hk_mod : k % 2 = 0 := Nat.not_odd_iff.mp hk_no
      have hk2 : 2 ≤ k := by omega
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega)⟩
    · intro k hk
      have hk1 := (mem_Icc.mp (mem_filter.mp hk).1).1
      have hk_mod : k % 2 = 0 := Nat.not_odd_iff.mp (mem_filter.mp hk).2
      have hk2 : 2 ≤ k := by omega
      exact inv_anti₀ (by exact_mod_cast (by omega : 0 < k - 1)) (by exact_mod_cast Nat.sub_le k 1)
  have hpart : ∑ k ∈ Icc 1 K, (k : ℝ)⁻¹ =
      ∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹ +
        ∑ k ∈ (Icc 1 K).filter (fun k => ¬ Odd k), (k : ℝ)⁻¹ :=
    (sum_filter_add_sum_filter_not (Icc 1 K) Odd (fun k : ℕ => (k : ℝ)⁻¹)).symm
  rw [harmonic_eq_sum_Icc_real K, hpart, two_mul]
  exact add_le_add le_rfl heven_le

private lemma mem_sigma_odd_split (s : SelbergSieve)
    (hP : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ √s.level → p ∣ s.prodPrimes)
    {x : ℕ × ℕ} (hx : x ∈ (Icc 1 ⌊√(√s.level)⌋₊).filter Odd ×ˢ
      (Icc 1 ⌊√(√s.level)⌋₊).filter Odd) :
    (⟨∏ p ∈ (x.1 * x.2).primeFactors, p, x⟩ : Σ _ : ℕ, ℕ × ℕ) ∈
      (s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level ∧
          ∀ p ∈ d.primeFactors, 3 ≤ p)).sigma
        (fun d => ((Icc 1 ⌊√(√s.level)⌋₊) ×ˢ (Icc 1 ⌊√(√s.level)⌋₊)).filter
          (fun y => (y.1 * y.2).primeFactors = d.primeFactors)) := by
  classical
  let K := ⌊√(√s.level)⌋₊
  obtain ⟨ha, hb⟩ := mem_product.mp hx
  obtain ⟨ha_icc, ha_odd⟩ := mem_filter.mp ha
  obtain ⟨hb_icc, hb_odd⟩ := mem_filter.mp hb
  obtain ⟨ha1, haK⟩ := mem_Icc.mp ha_icc
  obtain ⟨hb1, hbK⟩ := mem_Icc.mp hb_icc
  set d := ∏ p ∈ (x.1 * x.2).primeFactors, p
  have hd_dvd : d ∣ x.1 * x.2 := Nat.prod_primeFactors_dvd (x.1 * x.2)
  have hK_le : (K : ℝ) ≤ √(√s.level) := Nat.floor_le (Real.sqrt_nonneg _)
  have hx_real : (x.1 * x.2 : ℝ) ≤ √s.level := calc
    (x.1 * x.2 : ℝ) = (x.1 : ℝ) * x.2 := rfl
    _ ≤ (K : ℝ) * K := mul_le_mul (by exact_mod_cast haK) (by exact_mod_cast hbK)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ ≤ √(√s.level) * √(√s.level) :=
        mul_le_mul hK_le hK_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    _ = √s.level := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hd_real : (d : ℝ) ≤ √s.level :=
    (by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hd_dvd :
      (d : ℝ) ≤ x.1 * x.2).trans hx_real
  have hd_eq_pf : d.primeFactors = (x.1 * x.2).primeFactors := by
    simpa only [pow_one] using primeFactors_prod_pow (S := (x.1 * x.2).primeFactors) (fun _ => 1)
      (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun _ _ => zero_lt_one)
  have hodd_d : ∀ p ∈ d.primeFactors, 3 ≤ p := fun p hp => by
    rw [hd_eq_pf] at hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ x.1 * x.2 := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun hp2 => by
      rcases hp_prime.dvd_mul.mp hp_dvd with h1 | h2
      · exact absurd (even_iff_two_dvd.mpr (hp2 ▸ h1)) (Nat.not_even_iff_odd.mpr ha_odd)
      · exact absurd (even_iff_two_dvd.mpr (hp2 ▸ h2)) (Nat.not_even_iff_odd.mpr hb_odd)
    have := hp_prime.two_le; omega
  have hd_pos : 0 < d := prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have hd_dvd_P : d ∣ s.prodPrimes := dvd_of_primeFactors_subset fun p hp => by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpd_mem : p ∈ d.primeFactors := hd_eq_pf.symm ▸ hp
    have hp3 := hodd_d p hpd_mem
    have hpd : p ≤ d := Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hpd_mem)
    have hp_real : (p : ℝ) ≤ √s.level := (by exact_mod_cast hpd : (p : ℝ) ≤ d).trans hd_real
    exact ⟨hp_prime, hP p hp_prime hp3 hp_real⟩
  exact mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_P, s.prodPrimes_ne_zero⟩,
      hd_real, hodd_d⟩, mem_filter.mpr ⟨mem_product.mpr ⟨ha_icc, hb_icc⟩, hd_eq_pf.symm⟩⟩

/-- Pure `Finset` quadratic logarithmic lower bound on `selbergSum s` in the 2-dimensional odd-prime
sieve setting (`ν(p) ≥ 2 / p` for odd primes `3 ≤ p ≤ √y`):
`(1 / 64) * (Real.log y) ^ 2 ≤ selbergSum s`. -/
theorem selbergSum_two_div_odd_ge_log_sq (s : SelbergSieve)
    (hP : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ √s.level → p ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ s.prodPrimes → (2 : ℝ) / p ≤ s.nu p) :
    (1 / 64 : ℝ) * (Real.log s.level) ^ 2 ≤ selbergSum s := by
  classical
  let K := ⌊√(√s.level)⌋₊
  have hy_nonneg : 0 ≤ s.level := zero_le_one.trans s.one_le_level
  have hlog_eq : Real.log √(√s.level) = (1 / 4 : ℝ) * Real.log s.level := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hy_nonneg]
    ring
  have hodd_sum : (1 / 8 : ℝ) * Real.log s.level ≤ ∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹ := by
    have hlog_h := (log_le_harmonic_floor √(√s.level) (Real.sqrt_nonneg _)).trans
      (half_harmonic_le_sum_odd_inv K)
    rw [hlog_eq] at hlog_h
    linarith
  have hlog_nonneg : 0 ≤ (1 / 8 : ℝ) * Real.log s.level :=
    mul_nonneg (by positivity) (Real.log_nonneg s.one_le_level)
  have hsq : (1 / 64 : ℝ) * (Real.log s.level) ^ 2 ≤
      (∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹) ^ 2 := by
    calc (1 / 64 : ℝ) * (Real.log s.level) ^ 2
        = ((1 / 8 : ℝ) * Real.log s.level) ^ 2 := by ring
      _ ≤ (∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹) ^ 2 :=
          sq_le_sq' (by linarith) hodd_sum
  let O := (Icc 1 K).filter Odd
  let D := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level ∧
    ∀ p ∈ d.primeFactors, 3 ≤ p)
  let F := D.sigma fun d => ((Icc 1 K) ×ˢ (Icc 1 K)).filter (fun x => (x.1 * x.2).primeFactors =
    d.primeFactors)
  have hinj_le : (∑ a ∈ O, (a : ℝ)⁻¹) ^ 2 ≤ ∑ z ∈ F, (z.2.1 * z.2.2 : ℝ)⁻¹ := by
    dsimp only [O]
    rw [sq, sum_mul_sum, ← sum_product']
    refine sum_le_sum_of_injOn (fun x => ⟨∏ p ∈ (x.1 * x.2).primeFactors, p, x⟩)
      (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
      (image_subset_iff.mpr fun _ hx => mem_sigma_odd_split s hP hx) ?_
      (fun _ _ _ => by positivity)
    intro x _
    dsimp only
    rw [mul_inv]
  have hF_le : ∑ z ∈ F, (z.2.1 * z.2.2 : ℝ)⁻¹ ≤ selbergSum s := by
    dsimp only [F]
    rw [sum_sigma]
    calc ∑ d ∈ D, ∑ x ∈ ((Icc 1 K) ×ˢ (Icc 1 K)).filter
            (fun x => (x.1 * x.2).primeFactors = d.primeFactors), (x.1 * x.2 : ℝ)⁻¹
        ≤ ∑ d ∈ D, s.selbergTerms d := sum_le_sum fun d hd => by
          obtain ⟨hd_div, _, hd_odd⟩ := mem_filter.mp hd
          exact (sum_inv_pair_primeFactors_eq_le K fun p hp =>
            ⟨Nat.prime_of_mem_primeFactors hp, hd_odd p hp⟩).trans
            (two_div_prod_le_selbergTerms s (Nat.dvd_of_mem_divisors hd_div) hd_odd hnu)
      _ ≤ selbergSum s := by
          rw [selbergSum]
          exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_filter.mpr
            ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩) fun d hd _ =>
            (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le
  exact hsq.trans (hinj_le.trans hF_le)

/-- A finite product of distinct primes is squarefree. -/
theorem squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hp_sq : Squarefree p := fun x hx => by
      rcases hp.eq_one_or_self_of_dvd x ((dvd_mul_left x x).trans hx) with rfl | hxp
      · exact isUnit_one
      · exfalso
        have hle : p * p ≤ p := Nat.le_of_dvd hp.pos (hxp ▸ hx)
        nlinarith [hp.two_le]
    have hcop : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hp.coprime_iff_not_dvd.mpr fun h =>
        hpS (((hS' q hq).dvd_iff_eq hp.ne_one).mp h ▸ hq)
    rw [prod_insert hpS, Nat.squarefree_mul_iff]
    exact ⟨hcop, hp_sq, ih hS'⟩

/-- A prime divides a finite product of primes if and only if it belongs to the `Finset`. -/
theorem prime_dvd_prod_iff_mem {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  classical
  induction S using Finset.induction with
  | empty => simp [hp.ne_one]
  | @insert r S hpS ih =>
    have hr := hS r (mem_insert_self r S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [prod_insert hpS, hp.dvd_mul, ih hS', mem_insert]
    exact or_congr (⟨fun h => ((hr.dvd_iff_eq hp.ne_one).mp h).symm, fun h => h ▸ dvd_rfl⟩)
      Iff.rfl

end Cslib.NumberTheory.SelbergSieve
