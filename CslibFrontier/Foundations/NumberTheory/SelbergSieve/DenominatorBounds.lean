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

import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for the Selberg Sieve Denominator

This module establishes foundational step infrastructure (after [Selberg1947],
[IwaniecKowalski2004], and [MontgomeryVaughan2007]; downstream consumers and
`CslibFrontierResults/` registration tracked in `#17942`) providing explicit non-asymptotic lower
bounds for the truncated Selberg denominator `selbergSum s = ∑_{d ∣ P, d ≤ √y} g(d)`.

Via prime-power factorization, Euler products, and harmonic lower bounds:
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

private lemma prod_mul_one_sub_inv_le_selbergTerms (s : SelbergSieve) {c : ℝ} (hc0 : 0 ≤ c)
    {d : ℕ} (hd : d ∣ s.prodPrimes) (hcd : ∀ p ∈ d.primeFactors, c < p)
    (hnu : ∀ p : ℕ, p.Prime → p ∣ d → c / p ≤ s.nu p) :
    ∏ p ∈ d.primeFactors, (c / (p : ℝ)) * (1 - c / (p : ℝ))⁻¹ ≤ s.selbergTerms d := by
  rw [selbergTerms_eq_prod s hd]
  refine prod_le_prod₀ (fun p hp => mul_nonneg (div_nonneg hc0 (Nat.cast_nonneg _))
    (inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).pos)).mpr (hcd p hp).le)))) fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  exact mul_one_sub_inv_le_selbergTerms s hp_prime (hpd.trans hd)
    (div_nonneg hc0 (Nat.cast_nonneg _)) (hnu p hp_prime hpd)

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
    ← Nat.prod_primeFactors_pow_factorization hn0]

private lemma harmonic_eq_sum_Icc_real (M : ℕ) :
    (harmonic M : ℝ) = ∑ n ∈ Icc 1 M, (n : ℝ)⁻¹ := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  exact sum_congr rfl fun n _ => by simp

private lemma primeFactors_prod_pow_subset {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors ⊆ S := fun r hr => by
  have hrp := Nat.prime_of_mem_primeFactors hr
  obtain ⟨p, hpS, hrp_pow⟩ :=
    (hrp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hr)
  exact (Nat.prime_dvd_prime_iff_eq hrp (Nat.prime_of_mem_primeFactors (hS hpS))).mp
    (hrp.dvd_of_dvd_pow hrp_pow) ▸ hpS

private lemma factor_coprime_split_mem {M n q : ℕ} (hq0 : q ≠ 0) (hn : n ∈ Icc 1 M) :
    (∏ p ∈ n.primeFactors ∩ q.primeFactors, p ^ n.factorization p,
      ∏ p ∈ n.primeFactors \ q.primeFactors, p ^ n.factorization p) ∈
      (Icc 1 M).filter (fun a => a.primeFactors ⊆ q.primeFactors) ×ˢ
        (Icc 1 M).filter (·.Coprime q) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
  have hab := factor_coprime_split (q := q) hn0
  obtain ⟨ha0, hb0⟩ := Nat.mul_ne_zero_iff.mp (hab ▸ hn0)
  have hb_cop := (Nat.disjoint_primeFactors hb0 hq0).mp <| disjoint_left.mpr fun p hp =>
    (mem_sdiff.mp (primeFactors_prod_pow_subset sdiff_subset hp)).2
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0,
      (hab ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb0)).trans (mem_Icc.mp hn).2⟩,
      (primeFactors_prod_pow_subset inter_subset_left).trans inter_subset_right⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb0,
      (hab ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha0)).trans (mem_Icc.mp hn).2⟩,
      hb_cop⟩⟩

private lemma harmonic_le_mul_sum_coprime_inv (M : ℕ) {q : ℕ} (hq0 : q ≠ 0) :
    (harmonic M : ℝ) ≤
      ((q : ℝ) / q.totient) * ∑ b ∈ (Icc 1 M).filter (·.Coprime q), (b : ℝ)⁻¹ := by
  classical
  let A := (Icc 1 M).filter (fun a => a.primeFactors ⊆ q.primeFactors)
  let B := (Icc 1 M).filter (·.Coprime q)
  have hle : ∑ n ∈ Icc 1 M, (n : ℝ)⁻¹ ≤ (∑ a ∈ A, (a : ℝ)⁻¹) * ∑ b ∈ B, (b : ℝ)⁻¹ := by
    rw [sum_mul_sum, ← sum_product']
    refine sum_le_sum_of_injOn (fun n => (∏ p ∈ n.primeFactors ∩ q.primeFactors,
        p ^ n.factorization p, ∏ p ∈ n.primeFactors \ q.primeFactors, p ^ n.factorization p))
      ?_ (image_subset_iff.mpr fun n hn => factor_coprime_split_mem hq0 hn) ?_
      (fun _ _ _ => by positivity)
    · intro n₁ hn₁ n₂ hn₂ heq
      have hmul := congrArg (fun x : ℕ × ℕ => x.1 * x.2) heq
      dsimp only at hmul
      rwa [factor_coprime_split (Nat.ne_of_gt (mem_Icc.mp hn₁).1),
        factor_coprime_split (Nat.ne_of_gt (mem_Icc.mp hn₂).1)] at hmul
    · intro n hn
      have hmul : ((∏ p ∈ n.primeFactors ∩ q.primeFactors, p ^ n.factorization p) *
          ∏ p ∈ n.primeFactors \ q.primeFactors, p ^ n.factorization p : ℝ) = n := by
        exact_mod_cast factor_coprime_split (Nat.ne_of_gt (mem_Icc.mp hn).1)
      dsimp only; rw [← mul_inv, hmul]
  have hA_le : ∑ a ∈ A, (a : ℝ)⁻¹ ≤ (q : ℝ) / q.totient :=
    (sum_inv_primeFactors_subset_le M fun _ hp => Nat.prime_of_mem_primeFactors hp).trans_eq
      (prod_one_sub_inv_eq_div_totient hq0)
  rw [harmonic_eq_sum_Icc_real M]
  exact hle.trans (mul_le_mul_of_nonneg_right hA_le (sum_nonneg fun _ _ => by positivity))

private lemma sum_rad_fiberwise_le_selbergSum (s : SelbergSieve) {α : Type*} (S : Finset α)
    (val : α → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hval_le : ∀ x ∈ S, ((∏ p ∈ (val x).primeFactors, p : ℕ) : ℝ) ≤ √s.level)
    (hP_mem : ∀ x ∈ S, ∀ p ∈ (val x).primeFactors, P p)
    (hP_dvd : ∀ p : ℕ, p.Prime → P p → (p : ℝ) ≤ √s.level → p ∣ s.prodPrimes)
    (hfiber : ∀ d ∈ s.prodPrimes.divisors.filter
        (fun (d : ℕ) => (d : ℝ) ≤ √s.level ∧ ∀ p ∈ d.primeFactors, P p),
      ∑ x ∈ S with (∏ p ∈ (val x).primeFactors, p) = d, ((val x : ℕ) : ℝ)⁻¹ ≤
        s.selbergTerms d) :
    ∑ x ∈ S, ((val x : ℕ) : ℝ)⁻¹ ≤ selbergSum s := by
  let D := s.prodPrimes.divisors.filter
    (fun (d : ℕ) => (d : ℝ) ≤ √s.level ∧ ∀ p ∈ d.primeFactors, P p)
  let rad : α → ℕ := fun x => ∏ p ∈ (val x).primeFactors, p
  have hmaps : (S : Set α).MapsTo rad D := fun x hx => by
    have hd_pf : (rad x).primeFactors = (val x).primeFactors :=
      Nat.primeFactors_prod_primeFactors (val x)
    have hd_pos : 0 < rad x := prod_pos fun _ hr => (Nat.prime_of_mem_primeFactors hr).pos
    have hd_dvd : rad x ∣ s.prodPrimes := prod_primes_dvd s.prodPrimes
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) fun p hp => by
        have hpd : p ≤ rad x := Nat.le_of_dvd hd_pos (dvd_prod_of_mem id hp)
        exact hP_dvd p (Nat.prime_of_mem_primeFactors hp) (hP_mem x hx p hp)
          ((by exact_mod_cast hpd : (p : ℝ) ≤ rad x).trans (hval_le x hx))
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, s.prodPrimes_ne_zero⟩,
      hval_le x hx, hd_pf ▸ hP_mem x hx⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum hfiber).trans ?_
  rw [selbergSum]
  exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_filter.mpr
    ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩) fun d hd _ =>
    (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le

/-- Harmonic lower bound on `selbergSum s` in the 1-dimensional coprime-to-`q` sieve setting
(`ν(p) ≥ 1 / p` for primes `p ≤ √y` not dividing `q`), a step after [Selberg1947] and
[IwaniecKowalski2004] (`#17942`). -/
theorem selbergSum_one_div_coprime_ge_harmonic (s : SelbergSieve) {q : ℕ} (hq0 : q ≠ 0)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ √s.level → ¬ p ∣ q → p ∣ s.prodPrimes →
      (1 : ℝ) / p ≤ s.nu p) :
    (harmonic ⌊√s.level⌋₊ : ℝ) ≤ ((q : ℝ) / q.totient) * selbergSum s := by
  classical
  let M := ⌊√s.level⌋₊
  let B := (Icc 1 M).filter (·.Coprime q)
  refine (harmonic_le_mul_sum_coprime_inv M hq0).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sum_rad_fiberwise_le_selbergSum s B id (fun p => ¬ p ∣ q)
    (fun b hb => by
      obtain ⟨hb1, hbM⟩ := mem_Icc.mp (mem_filter.mp hb).1
      have hle : ∏ p ∈ b.primeFactors, p ≤ b := Nat.le_of_dvd hb1 (Nat.prod_primeFactors_dvd b)
      exact (by exact_mod_cast hle.trans hbM : ((∏ p ∈ b.primeFactors, p : ℕ) : ℝ) ≤ M).trans
        (Nat.floor_le (Real.sqrt_nonneg _)))
    (fun b hb p hp => (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      ((mem_filter.mp hb).2.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)))
    (fun p hp hnotq hle => hP p hp hle hnotq) fun d hd => ?_
  obtain ⟨hd_div, hd_le, hd_notq⟩ := mem_filter.mp hd
  have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd_div
  have hsub : B.filter (fun b => ∏ p ∈ b.primeFactors, p = d) ⊆
      (Icc 1 M).filter (fun b => b.primeFactors = d.primeFactors) := fun b hb =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,
      (Nat.primeFactors_prod_primeFactors b).symm.trans ((mem_filter.mp hb).2 ▸ rfl)⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    ((sum_inv_primeFactors_eq_le M fun _ hp => Nat.prime_of_mem_primeFactors hp).trans ?_)
  refine prod_mul_one_sub_inv_le_selbergTerms s zero_le_one hdP
    (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
    (fun p hp hpd => hnu p hp ((by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors hd_div) hpd : (p : ℝ) ≤ d).trans
      hd_le) (hd_notq p (Nat.mem_primeFactors.mpr
      ⟨hp, hpd, (Nat.pos_of_mem_divisors hd_div).ne'⟩)) (hpd.trans hdP)) |>.trans_eq'
    (by simp only [one_div])

/-- Logarithmic lower bound on `selbergSum s` in the 1-dimensional coprime-to-`q` sieve setting
(`(φ(q) / q) * Real.log √y ≤ selbergSum s`), a step after [Selberg1947] and [IwaniecKowalski2004]
(`#17942`). -/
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

private lemma pair_gcd_dvd {T : Finset ℕ} (hd_sq : Squarefree (∏ p ∈ T, p))
    {a b : ℕ} (hab : (a * b).primeFactors = T) :
    (∏ p ∈ T, p).gcd a ∣ a ∧ (∏ p ∈ T, p) / (∏ p ∈ T, p).gcd a ∣ b ∧
      (∏ p ∈ T, p).gcd a * ((∏ p ∈ T, p) / (∏ p ∈ T, p).gcd a) = ∏ p ∈ T, p := by
  let d := ∏ p ∈ T, p
  have hda : d ∣ a * b := by dsimp only [d]; rw [← hab]; exact Nat.prod_primeFactors_dvd (a * b)
  have hdb : d / d.gcd a ∣ b := (Nat.coprime_div_gcd_of_squarefree hd_sq).dvd_of_dvd_mul_left
    ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)).trans hda)
  exact ⟨Nat.gcd_dvd_right d a, hdb, Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)⟩

private lemma pair_gcd_maps (M : ℕ) {T : Finset ℕ} (hd_sq : Squarefree (∏ p ∈ T, p)) :
    let d := ∏ p ∈ T, p
    let R := (Icc 1 M).filter (fun r => r.primeFactors ⊆ T)
    (((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = T)).image
      (fun x => (d.gcd x.1, (x.1 / d.gcd x.1, x.2 / (d / d.gcd x.1)))) ⊆
      d.divisors ×ˢ (R ×ˢ R) := by
  intro d R; rw [image_subset_iff]; intro x hx
  obtain ⟨hxp, hxpf⟩ := mem_filter.mp hx
  obtain ⟨ha1, haM⟩ := mem_Icc.mp (mem_product.mp hxp).1
  obtain ⟨hb1, hbM⟩ := mem_Icc.mp (mem_product.mp hxp).2
  obtain ⟨hxa, hxb, _⟩ := pair_gcd_dvd hd_sq hxpf
  have hda_pos : 0 < x.1 / d.gcd x.1 := Nat.div_pos (Nat.le_of_dvd ha1 hxa)
    (Nat.gcd_pos_of_pos_left _ hd_sq.ne_zero.bot_lt)
  have hdb_pos : 0 < x.2 / (d / d.gcd x.1) := Nat.div_pos (Nat.le_of_dvd hb1 hxb)
    (Nat.div_pos (Nat.le_of_dvd hd_sq.ne_zero.bot_lt (Nat.gcd_dvd_left d x.1))
      (Nat.gcd_pos_of_pos_left _ hd_sq.ne_zero.bot_lt))
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d x.1, hd_sq.ne_zero⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hda_pos, (Nat.div_le_self _ _).trans haM⟩,
        hxpf ▸ Nat.primeFactors_mono (dvd_trans (Nat.div_dvd_of_dvd hxa) (dvd_mul_right _ _))
          (by positivity)⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hdb_pos, (Nat.div_le_self _ _).trans hbM⟩,
        hxpf ▸ Nat.primeFactors_mono (dvd_trans (Nat.div_dvd_of_dvd hxb) (dvd_mul_left _ _))
          (by positivity)⟩⟩⟩

private lemma pair_gcd_sum_eq (D R : Finset ℕ) (d : ℕ) :
    ∑ z ∈ D ×ˢ (R ×ˢ R), (d : ℝ)⁻¹ * ((z.2.1 : ℝ)⁻¹ * (z.2.2 : ℝ)⁻¹) =
      ((D.card : ℝ) * (d : ℝ)⁻¹) * (∑ r ∈ R, (r : ℝ)⁻¹) ^ 2 := by
  rw [sum_product]
  dsimp only
  rw [sum_const, nsmul_eq_mul, sum_product]
  dsimp only
  simp_rw [← mul_sum]
  rw [← sum_mul, ← sq]
  ring

private lemma pair_gcd_inj_le (M : ℕ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    ∑ x ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = T),
        (x.1 * x.2 : ℝ)⁻¹ ≤
      (((∏ p ∈ T, p).divisors.card : ℝ) * ((∏ p ∈ T, p : ℕ) : ℝ)⁻¹) *
        (∑ r ∈ (Icc 1 M).filter (fun r => r.primeFactors ⊆ T), (r : ℝ)⁻¹) ^ 2 := by
  classical
  let d := ∏ p ∈ T, p
  let R := (Icc 1 M).filter (fun r => r.primeFactors ⊆ T)
  have hd_sq : Squarefree d := by
    have := Nat.squarefree_prod_primeFactors d
    rwa [Nat.primeFactors_prod hT] at this
  refine (sum_le_sum_of_injOn (fun x => (d.gcd x.1, (x.1 / d.gcd x.1, x.2 / (d / d.gcd x.1))))
    ?_ (pair_gcd_maps M hd_sq) ?_ (fun _ _ _ => by positivity)).trans_eq (pair_gcd_sum_eq _ R d)
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨h1a, h1b, _⟩ := pair_gcd_dvd hd_sq (mem_filter.mp hx₁).2
    obtain ⟨h2a, h2b, _⟩ := pair_gcd_dvd hd_sq (mem_filter.mp hx₂).2
    dsimp only [d] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hgcd, hr1, hr2⟩ := heq
    ext
    · rw [← Nat.mul_div_cancel' h1a, hr1, hgcd, Nat.mul_div_cancel' h2a]
    · rw [← Nat.mul_div_cancel' h1b, hr2, hgcd, Nat.mul_div_cancel' h2b]
  · intro x hx
    obtain ⟨hxa, hxb, hmul_d⟩ := pair_gcd_dvd hd_sq (mem_filter.mp hx).2
    have hmul : (d : ℝ) * (((x.1 / d.gcd x.1 : ℕ) : ℝ) * ((x.2 / (d / d.gcd x.1) : ℕ) : ℝ)) =
        x.1 * x.2 := by
      exact_mod_cast (show d * (x.1 / d.gcd x.1 * (x.2 / (d / d.gcd x.1))) = x.1 * x.2 by
        dsimp only [d]
        nth_rw 1 [← hmul_d]
        rw [mul_mul_mul_comm, Nat.mul_div_cancel' hxa, Nat.mul_div_cancel' hxb])
    dsimp only
    rw [← mul_inv, ← mul_inv, hmul]

private lemma two_div_sub_two_le {p : ℕ} (hp3 : 3 ≤ p) :
    (2 : ℝ) * (p : ℝ)⁻¹ * ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 ≤ (2 : ℝ) / p * (1 - (2 : ℝ) / p)⁻¹ := by
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hne : (p : ℝ) ≠ 0 ∧ (p : ℝ) - 1 ≠ 0 ∧ (p : ℝ) - 2 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  rw [show (2 : ℝ) * (p : ℝ)⁻¹ * ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 = 2 * p / (p - 1) ^ 2 by
      field_simp [hne.1, hne.2.1],
    show (2 : ℝ) / p * (1 - (2 : ℝ) / p)⁻¹ = 2 / (p - 2) by field_simp [hne.1, hne.2.2],
    div_le_div_iff₀ (sq_pos_of_ne_zero hne.2.1) (by linarith)]
  nlinarith

private lemma sum_inv_pair_primeFactors_eq_le (M : ℕ) {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) :
    ∑ x ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = T),
        (x.1 * x.2 : ℝ)⁻¹ ≤ ∏ p ∈ T, ((2 : ℝ) / p * (1 - (2 : ℝ) / p)⁻¹) := by
  let d := ∏ p ∈ T, p
  have hd_pf : d.primeFactors = T := Nat.primeFactors_prod fun p hp => (hT p hp).1
  have hd_sq : Squarefree d := by
    have := Nat.squarefree_prod_primeFactors d
    rwa [hd_pf] at this
  have hcard : d.divisors.card = 2 ^ T.card := by
    rw [Nat.card_divisors hd_sq.ne_zero, hd_pf, ← prod_const (b := 2)]
    exact prod_congr rfl fun p hp => by
      rw [Nat.factorization_eq_one_of_squarefree hd_sq (hT p hp).1
        (Nat.dvd_of_mem_primeFactors (hd_pf ▸ hp))]
  have hR_le := sum_inv_primeFactors_subset_le M fun p hp => (hT p hp).1
  calc ∑ x ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun x => (x.1 * x.2).primeFactors = T),
        (x.1 * x.2 : ℝ)⁻¹
      ≤ ((2 : ℝ) ^ T.card * (d : ℝ)⁻¹) * (∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹) ^ 2 := by
        refine (pair_gcd_inj_le M fun p hp => (hT p hp).1).trans ?_
        dsimp only [d]
        rw [hcard, Nat.cast_prod]; push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
          hR_le 2) (mul_nonneg (pow_nonneg zero_le_two _)
            (inv_nonneg.mpr (prod_nonneg fun _ _ => Nat.cast_nonneg _)))
    _ = ∏ p ∈ T, ((2 : ℝ) * (p : ℝ)⁻¹ * ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2) := by
        dsimp only [d]; rw [Nat.cast_prod, ← prod_const, ← prod_inv_distrib, ← prod_pow,
          ← prod_mul_distrib, ← prod_mul_distrib]
    _ ≤ ∏ p ∈ T, ((2 : ℝ) / p * (1 - (2 : ℝ) / p)⁻¹) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun p hp => two_div_sub_two_le (hT p hp).2

private lemma odd_prod_prime_ge_three {a b p : ℕ} (ha : Odd a) (hb : Odd b)
    (hp : p ∈ (a * b).primeFactors) : 3 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hne2 : p ≠ 2 := fun h2 => (hpp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).elim
    (fun h => absurd (even_iff_two_dvd.mpr (h2 ▸ h)) (Nat.not_even_iff_odd.mpr ha))
    (fun h => absurd (even_iff_two_dvd.mpr (h2 ▸ h)) (Nat.not_even_iff_odd.mpr hb))
  have := hpp.two_le; omega

private lemma odd_pair_rad_le {K : ℕ} {y : ℝ} {a b : ℕ}
    (ha : a ∈ Icc 1 K) (hb : b ∈ Icc 1 K) (hK : (K : ℝ) ≤ √(√y)) :
    ((∏ p ∈ (a * b).primeFactors, p : ℕ) : ℝ) ≤ √y := by
  have hle : ((∏ p ∈ (a * b).primeFactors, p : ℕ) : ℝ) ≤ (a : ℝ) * b := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1)
      (Nat.prod_primeFactors_dvd (a * b))
  exact hle.trans ((mul_le_mul ((by exact_mod_cast (mem_Icc.mp ha).2 : (a : ℝ) ≤ K).trans hK)
    ((by exact_mod_cast (mem_Icc.mp hb).2 : (b : ℝ) ≤ K).trans hK)
    (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Real.sqrt_nonneg _)))

private lemma odd_pair_sum_le_selbergSum (s : SelbergSieve)
    (hP : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ √s.level → p ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ √s.level → p ∣ s.prodPrimes →
      (2 : ℝ) / p ≤ s.nu p) :
    ∑ x ∈ ((Icc 1 ⌊√(√s.level)⌋₊).filter Odd) ×ˢ ((Icc 1 ⌊√(√s.level)⌋₊).filter Odd),
        ((x.1 * x.2 : ℕ) : ℝ)⁻¹ ≤ selbergSum s := by
  classical
  let K := ⌊√(√s.level)⌋₊
  let O := (Icc 1 K).filter Odd
  refine sum_rad_fiberwise_le_selbergSum s (O ×ˢ O) (fun x => x.1 * x.2) (3 ≤ ·)
    (fun x hx => odd_pair_rad_le (mem_filter.mp (mem_product.mp hx).1).1
      (mem_filter.mp (mem_product.mp hx).2).1 (Nat.floor_le (Real.sqrt_nonneg _)))
    (fun x hx _ hp => odd_prod_prime_ge_three (mem_filter.mp (mem_product.mp hx).1).2
      (mem_filter.mp (mem_product.mp hx).2).2 hp)
    (fun p hp hp3 hle => hP p hp hp3 hle) fun d hd => ?_
  obtain ⟨hd_div, hd_le, hd_odd⟩ := mem_filter.mp hd
  have hdP := Nat.dvd_of_mem_divisors hd_div
  have hsub : (O ×ˢ O).filter (fun x => ∏ p ∈ (x.1 * x.2).primeFactors, p = d) ⊆
      ((Icc 1 K) ×ˢ (Icc 1 K)).filter (fun x => (x.1 * x.2).primeFactors = d.primeFactors) :=
    fun x hx => mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).1,
       (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).1⟩,
      (Nat.primeFactors_prod_primeFactors (x.1 * x.2)).symm.trans ((mem_filter.mp hx).2 ▸ rfl)⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  simp only [Nat.cast_mul]
  refine (sum_inv_pair_primeFactors_eq_le K fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, hd_odd p hp⟩).trans ?_
  exact prod_mul_one_sub_inv_le_selbergTerms s (by positivity) hdP
    (fun p hp => by exact_mod_cast (by have := hd_odd p hp; omega : 2 < p))
    fun p hp hpd => hnu p hp (hd_odd p (Nat.mem_primeFactors.mpr
      ⟨hp, hpd, (Nat.pos_of_mem_divisors hd_div).ne'⟩))
      ((by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors hd_div) hpd :
        (p : ℝ) ≤ d).trans hd_le) (hpd.trans hdP)

/-- Quadratic logarithmic lower bound on `selbergSum s` in the 2-dimensional odd-prime sieve
setting (`ν(p) ≥ 2 / p` for odd primes `3 ≤ p ≤ √y`):
`(1 / 64) * (Real.log y) ^ 2 ≤ selbergSum s`, a step after [Selberg1947] and [IwaniecKowalski2004]
(`#17942`). -/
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
    have h2 : (harmonic K : ℝ) ≤ 2 * ∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹ := by
      simpa [Nat.totient_two, Nat.coprime_two_right] using
        harmonic_le_mul_sum_coprime_inv K (by norm_num : (2 : ℕ) ≠ 0)
    have hlog_h := (log_le_harmonic_floor √(√s.level) (Real.sqrt_nonneg _)).trans h2
    rw [hlog_eq] at hlog_h; linarith
  have hlog_nonneg : 0 ≤ (1 / 8 : ℝ) * Real.log s.level :=
    mul_nonneg (by positivity) (Real.log_nonneg s.one_le_level)
  have hsq : (1 / 64 : ℝ) * (Real.log s.level) ^ 2 ≤
      (∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹) ^ 2 := by
    rw [show (1 / 64 : ℝ) * (Real.log s.level) ^ 2 = ((1 / 8 : ℝ) * Real.log s.level) ^ 2 by ring]
    exact sq_le_sq' (by linarith) hodd_sum
  have hsq_eq : (∑ a ∈ (Icc 1 K).filter Odd, (a : ℝ)⁻¹) ^ 2 =
      ∑ x ∈ ((Icc 1 K).filter Odd) ×ˢ ((Icc 1 K).filter Odd), ((x.1 * x.2 : ℕ) : ℝ)⁻¹ := by
    rw [sq, sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun x _ => by rw [Nat.cast_mul, mul_inv]
  exact hsq.trans (hsq_eq ▸ odd_pair_sum_le_selbergSum s hP hnu)

end Cslib.NumberTheory.SelbergSieve
