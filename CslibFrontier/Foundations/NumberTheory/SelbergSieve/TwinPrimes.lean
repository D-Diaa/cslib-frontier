/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/NumberTheory/SelbergSieve.lean`)

public import CslibFrontier.Foundations.NumberTheory.SelbergSieve.BrunTitchmarsh
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Twin-Prime Upper Bounds and Brun's Theorem via Selberg's Sieve

This module applies the 2-dimensional Selberg upper-bound sieve to the sequence
`n * (n + 2)` for `n ∈ Ioc M (M + N)` ([Brun1919]; [Selberg1947]; [IwaniecKowalski2004];
[MontgomeryVaughan2007]):
* `Cslib.NumberTheory.SelbergSieve.card_twinPrimes_Ioc_le_of_level`: explicit sieve bound
  `#{p ∈ (M, M + N] | p.Prime ∧ (p + 2).Prime} ≤ 64 * N / (log y) ^ 2 + y ^ 2 + √y`.
* `Cslib.NumberTheory.SelbergSieve.card_twinPrimes_Ioc_le_const_div_log_sq`: setting
  `y = √(√N)` yields the uniform `1056 * N / (log N) ^ 2` bound for all `M : ℕ` and `N ≥ 16`.
* `Cslib.NumberTheory.SelbergSieve.summable_inv_twinPrimes`: **Brun's theorem**, proving that
  the sum of reciprocals of twin primes converges (`Summable`).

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

private noncomputable def twoDivCardArith : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else ((2 : ℝ) ^ d.primeFactors.card) / d, rfl⟩

private lemma twoDivCardArith_apply {d : ℕ} (hd : d ≠ 0) :
    twoDivCardArith d = ((2 : ℝ) ^ d.primeFactors.card) / d := by
  simp [twoDivCardArith, hd]

private lemma isMultiplicative_twoDivCardArith : twoDivCardArith.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [twoDivCardArith], fun {n m} hn hm hnm => ?_⟩
  have hmul0 : n * m ≠ 0 := mul_ne_zero hn hm
  rw [twoDivCardArith_apply hmul0, twoDivCardArith_apply hn, twoDivCardArith_apply hm,
    Nat.primeFactors_mul hn hm, card_union_of_disjoint hnm.disjoint_primeFactors, pow_add]
  push_cast
  ring

private lemma modEq_dvd_mul_add_two_iff {k r₁ r₂ : ℕ} (h : r₁ ≡ r₂ [MOD k]) :
    k ∣ r₁ * (r₁ + 2) ↔ k ∣ r₂ * (r₂ + 2) := by
  have hmul : r₁ * (r₁ + 2) ≡ r₂ * (r₂ + 2) [MOD k] := h.mul (h.add_right 2)
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [hmul]

private lemma card_sols_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((range p).filter (fun r => p ∣ r * (r + 2))).card = 2 := by
  have hsub : (range p).filter (fun r => p ∣ r * (r + 2)) = {0, p - 2} := by
    ext r
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hrp, hdvd⟩
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · left; exact Nat.eq_zero_of_dvd_of_lt h1 hrp
      · right
        obtain ⟨k, hk⟩ := h2
        have hk1 : k = 1 := by
          rcases lt_trichotomy k 1 with hk0 | rfl | hk2
          · have : k = 0 := by omega
            subst this; simp at hk
          · rfl
          · exfalso
            have : 2 * p ≤ p * k := by nlinarith
            omega
        subst hk1
        omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · exact ⟨by omega, dvd_mul_of_dvd_right (by rw [Nat.sub_add_cancel (by omega)]) _⟩
  have hne : (0 : ℕ) ≠ p - 2 := by omega
  rw [hsub, card_pair hne]

private lemma card_sols_mul_step {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm0 : m ≠ 0)
    (hcop : p.Coprime m) :
    ((range (p * m)).filter (fun r => p * m ∣ r * (r + 2))).card =
      2 * ((range m).filter (fun b => m ∣ b * (b + 2))).card := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hbij : ((range (p * m)).filter (fun r => p * m ∣ r * (r + 2))).card =
      (((range p).filter (fun a => p ∣ a * (a + 2))) ×ˢ
        ((range m).filter (fun b => m ∣ b * (b + 2)))).card := by
    refine card_nbij' (fun r => (r % p, r % m))
        (fun x => (Nat.chineseRemainder hcop x.1 x.2).val % (p * m)) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr_lt, hr_dvd⟩ := mem_filter.mp hr
      have hp_dvd : p ∣ (r % p) * (r % p + 2) :=
        (modEq_dvd_mul_add_two_iff (Nat.mod_modEq r p).symm).mp
          ((dvd_mul_right p m).trans hr_dvd)
      have hm_dvd : m ∣ (r % m) * (r % m + 2) :=
        (modEq_dvd_mul_add_two_iff (Nat.mod_modEq r m).symm).mp
          ((dvd_mul_left m p).trans hr_dvd)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hp.pos), hp_dvd⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hm_pos), hm_dvd⟩⟩
    · intro x hx
      obtain ⟨ha, hb⟩ := mem_product.mp hx
      obtain ⟨ha_lt, ha_dvd⟩ := mem_filter.mp ha
      obtain ⟨hb_lt, hb_dvd⟩ := mem_filter.mp hb
      let z := Nat.chineseRemainder hcop x.1 x.2
      have hzp : z.val % (p * m) ≡ x.1 [MOD p] := by
        rw [Nat.ModEq, Nat.mod_mod_of_dvd z.val (dvd_mul_right p m)]
        exact z.property.1
      have hzm : z.val % (p * m) ≡ x.2 [MOD m] := by
        rw [Nat.ModEq, Nat.mod_mod_of_dvd z.val (dvd_mul_left m p)]
        exact z.property.2
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp.pos hm_pos)), ?_⟩
      exact hcop.mul_dvd_of_dvd_of_dvd ((modEq_dvd_mul_add_two_iff hzp).mpr ha_dvd)
        ((modEq_dvd_mul_add_two_iff hzm).mpr hb_dvd)
    · intro r hr
      have hr_lt := mem_range.mp (mem_filter.mp hr).1
      dsimp only
      let z := Nat.chineseRemainder hcop (r % p) (r % m)
      have hz_mod : z.val ≡ r [MOD p * m] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨z.property.1.trans (Nat.mod_modEq r p), z.property.2.trans (Nat.mod_modEq r m)⟩
      rw [Nat.ModEq] at hz_mod
      rw [hz_mod, Nat.mod_eq_of_lt hr_lt]
    · intro x hx
      obtain ⟨ha, hb⟩ := mem_product.mp hx
      have ha_lt := mem_range.mp (mem_filter.mp ha).1
      have hb_lt := mem_range.mp (mem_filter.mp hb).1
      dsimp only
      let z := Nat.chineseRemainder hcop x.1 x.2
      ext
      · rw [Nat.mod_mod_of_dvd z.val (dvd_mul_right p m)]
        exact Eq.trans z.property.1 (Nat.mod_eq_of_lt ha_lt)
      · rw [Nat.mod_mod_of_dvd z.val (dvd_mul_left m p)]
        exact Eq.trans z.property.2 (Nat.mod_eq_of_lt hb_lt)
  rw [hbij, card_product, card_sols_prime hp hp3]

private lemma card_sols_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ((range (∏ p ∈ S, p)).filter (fun r => (∏ p ∈ S, p) ∣ r * (r + 2))).card = 2 ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    have hp := (hS p (mem_insert_self p S)).1
    have hp3 := (hS p (mem_insert_self p S)).2
    have hS' : ∀ q ∈ S, q.Prime ∧ 3 ≤ q := fun q hq => hS q (mem_insert_of_mem hq)
    set m := ∏ q ∈ S, q
    have hm0 : m ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hS' q hq).1.ne_zero
    have hcop : p.Coprime m := Nat.Coprime.prod_right fun q hq =>
      hp.coprime_iff_not_dvd.mpr fun h =>
        hpS (((hS' q hq).1.dvd_iff_eq hp.ne_one).mp h ▸ hq)
    rw [prod_insert hpS, card_sols_mul_step hp hp3 hm0 hcop, ih hS', card_insert_of_notMem hpS,
      pow_succ']

private lemma pow_two_card_le_prod {S : Finset ℕ} (hS : ∀ p ∈ S, 3 ≤ p) :
    2 ^ S.card ≤ ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    have hp2 : 2 ≤ p := by have := hS p (mem_insert_self p S); omega
    have ih' := ih fun q hq => hS q (mem_insert_of_mem hq)
    rw [card_insert_of_notMem hpS, pow_succ', prod_insert hpS]
    exact Nat.mul_le_mul hp2 ih'

private lemma strictMono_mul_add_two : StrictMono (fun n : ℕ => n * (n + 2)) := by
  intro a b hab
  nlinarith

private noncomputable def twinSieve (M N : ℕ) {y : ℝ} (hy : 1 < y) : SelbergSieve where
  support := (Ioc M (M + N)).image (fun n => n * (n + 2))
  prodPrimes := ∏ p ∈ (Icc 3 ⌊√y⌋₊).filter Nat.Prime, p
  prodPrimes_squarefree := squarefree_prod_primes fun _ hp => (mem_filter.mp hp).2
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := N
  nu := twoDivCardArith
  nu_mult := isMultiplicative_twoDivCardArith
  nu_pos_of_prime := fun p hp _ => by
    rw [twoDivCardArith_apply hp.ne_zero]
    exact div_pos (by positivity) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp hpP => by
    have hmem := (prime_dvd_prod_iff_mem hp fun _ h => (mem_filter.mp h).2).mp hpP
    have hp3 : 3 ≤ p := (mem_Icc.mp (mem_filter.mp hmem).1).1
    have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    rw [twoDivCardArith_apply hp.ne_zero, hp.primeFactors, card_singleton, pow_one,
      div_lt_one (by linarith)]
    linarith
  level := y
  one_le_level := hy.le

private lemma twinSieve_multSum_eq (M N : ℕ) {y : ℝ} (hy : 1 < y) (d : ℕ) :
    (twinSieve M N hy).multSum d =
      (((Ioc M (M + N)).filter (fun n => d ∣ n * (n + 2))).card : ℝ) := by
  dsimp only [multSum, twinSieve]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_image,
    card_image_of_injective _ strictMono_mul_add_two.injective]

private lemma card_Ioc_filter_dvd_mul_add_two (M N d : ℕ) (hd_pos : 0 < d) :
    ((Ioc M (M + N)).filter (fun n => d ∣ n * (n + 2))).card =
      ∑ r ∈ (range d).filter (fun r => d ∣ r * (r + 2)),
        ((Ioc M (M + N)).filter (fun n => n % d = r % d)).card := by
  rw [← card_biUnion]
  · congr 1
    ext n
    simp only [mem_filter, mem_biUnion, mem_range]
    constructor
    · rintro ⟨hn_ioc, hn_dvd⟩
      refine ⟨n % d, ⟨Nat.mod_lt n hd_pos, ?_⟩, hn_ioc, (Nat.mod_mod n d).symm⟩
      exact (modEq_dvd_mul_add_two_iff (Nat.mod_modEq n d).symm).mp hn_dvd
    · rintro ⟨r, ⟨_, hr_dvd⟩, hn_ioc, hn_mod⟩
      refine ⟨hn_ioc, ?_⟩
      exact (modEq_dvd_mul_add_two_iff (show n ≡ r [MOD d] from hn_mod)).mpr hr_dvd
  · intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro n hn₁ hn₂
    have hm₁ := (mem_filter.mp hn₁).2
    have hm₂ := (mem_filter.mp hn₂).2
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr₁).1)] at hm₁
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr₂).1)] at hm₂
    exact hne (hm₁.symm.trans hm₂)

private lemma twinSieve_rem_le (M N : ℕ) {y : ℝ} (hy : 1 < y) {d : ℕ}
    (hd : d ∣ (twinSieve M N hy).prodPrimes) (hdy : (d : ℝ) ≤ y) :
    |(twinSieve M N hy).rem d| ≤ y := by
  let s := twinSieve M N hy
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hd
  have hodd_d : ∀ p ∈ d.primeFactors, p.Prime ∧ 3 ≤ p := fun p hp => by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hd
    dsimp only [s, twinSieve] at hpP
    have hmem := (prime_dvd_prod_iff_mem hp_prime fun _ h => (mem_filter.mp h).2).mp hpP
    exact ⟨hp_prime, (mem_Icc.mp (mem_filter.mp hmem).1).1⟩
  have hprod_d : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
  let sols := (range d).filter (fun r => d ∣ r * (r + 2))
  have hsols_card : sols.card = 2 ^ d.primeFactors.card := by
    simpa [sols, hprod_d] using card_sols_prod_primes hodd_d
  have hpart := card_Ioc_filter_dvd_mul_add_two M N d hd_pos
  have herr_card : |(((Ioc M (M + N)).filter (fun n => d ∣ n * (n + 2))).card : ℝ) -
      ((2 : ℝ) ^ d.primeFactors.card / d) * N| ≤ (sols.card : ℝ) := by
    have hmean : ((2 : ℝ) ^ d.primeFactors.card / d) * N = ∑ _ ∈ sols, (N : ℝ) / d := by
      rw [sum_const, nsmul_eq_mul, hsols_card]
      push_cast
      ring
    rw [hpart, Nat.cast_sum, hmean, ← sum_sub_distrib]
    calc |∑ r ∈ sols, ((((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℝ) -
            (N : ℝ) / d)|
        ≤ ∑ r ∈ sols, |(((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℝ) -
            (N : ℝ) / d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ sols, (1 : ℝ) := sum_le_sum fun r _ => card_Ioc_mod_eq_abs_sub_le M N r hd_pos
      _ = (sols.card : ℝ) := by simp
  have h2_le_d : 2 ^ d.primeFactors.card ≤ d := by
    simpa only [hprod_d] using pow_two_card_le_prod fun p hp => (hodd_d p hp).2
  have hsols_le_y : (sols.card : ℝ) ≤ y := by
    calc (sols.card : ℝ) = (2 ^ d.primeFactors.card : ℕ) := by rw [hsols_card]
      _ ≤ (d : ℝ) := by exact_mod_cast h2_le_d
      _ ≤ y := hdy
  rw [rem, twinSieve_multSum_eq]
  have hnu : s.nu d * s.totalMass = ((2 : ℝ) ^ d.primeFactors.card / d) * N := by
    dsimp only [s, twinSieve]
    rw [twoDivCardArith_apply hd0]
  rw [hnu]
  exact herr_card.trans hsols_le_y

private lemma card_twinPrimes_Ioc_split (M N : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (twinSieve M N hy).siftedSum + √y := by
  let s := twinSieve M N hy
  let P_all := (Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)
  let P_small := Icc 1 ⌊√y⌋₊
  let P_big := P_all.filter (fun (p : ℕ) => √y < (p : ℝ))
  have hsub : P_all ⊆ P_small ∪ P_big := by
    intro p hp
    have hp_prime := (mem_filter.mp hp).2.1
    by_cases hle : (p : ℝ) ≤ √y
    · exact mem_union_left _ (mem_Icc.mpr ⟨hp_prime.pos, Nat.le_floor hle⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, lt_of_not_ge hle⟩)
  have hbig_le : (P_big.card : ℝ) ≤ s.siftedSum := by
    have himg : P_big.image (fun p => p * (p + 2)) ⊆ s.support.filter (s.prodPrimes.Coprime ·) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨hp_all, hp_gt⟩ := mem_filter.mp hp
      obtain ⟨hp_ioc, hp_prime, hp2_prime⟩ := mem_filter.mp hp_all
      refine mem_filter.mpr ⟨mem_image_of_mem _ hp_ioc, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set r := (s.prodPrimes.gcd (p * (p + 2))).minFac
      have hr_prime : r.Prime := Nat.minFac_prime hne
      have hr_dvd_g : r ∣ s.prodPrimes.gcd (p * (p + 2)) := Nat.minFac_dvd _
      have hr_P : r ∣ s.prodPrimes := hr_dvd_g.trans (Nat.gcd_dvd_left _ _)
      have hr_pp2 : r ∣ p * (p + 2) := hr_dvd_g.trans (Nat.gcd_dvd_right _ _)
      dsimp only [s, twinSieve] at hr_P
      have hr_mem := (prime_dvd_prod_iff_mem hr_prime fun _ h => (mem_filter.mp h).2).mp hr_P
      have hr_le : r ≤ ⌊√y⌋₊ := (mem_Icc.mp (mem_filter.mp hr_mem).1).2
      have hr_real : (r : ℝ) ≤ √y :=
        (by exact_mod_cast hr_le : (r : ℝ) ≤ ⌊√y⌋₊).trans (Nat.floor_le (Real.sqrt_nonneg _))
      rcases hr_prime.dvd_mul.mp hr_pp2 with hrp | hrp2
      · have hreq : r = p := ((hp_prime.dvd_iff_eq hr_prime.ne_one).mp hrp).symm
        linarith [hreq ▸ hr_real]
      · have hreq : r = p + 2 := ((hp2_prime.dvd_iff_eq hr_prime.ne_one).mp hrp2).symm
        have hr_gt : (p : ℝ) + 2 ≤ √y := by
          have : (r : ℝ) ≤ √y := hr_real
          cast_linarith [hreq]
        linarith
    have hsift_eq : s.siftedSum = ((s.support.filter (s.prodPrimes.Coprime ·)).card : ℝ) := by
      dsimp only [siftedSum, s, twinSieve]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hsift_eq, ← card_image_of_injective P_big strictMono_mul_add_two.injective]
    exact_mod_cast card_le_card himg
  have hsmall_le : (P_small.card : ℝ) ≤ √y := by
    dsimp only [P_small]
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have hcard_nat : P_all.card ≤ P_small.card + P_big.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hcard_real : (P_all.card : ℝ) ≤ (P_small.card : ℝ) + P_big.card := by
    exact_mod_cast hcard_nat
  linarith

/-- Explicit non-asymptotic twin-prime sieve bound: for all `M N : ℕ` and `y > 1`,
`#{p ∈ (M, M + N] | p.Prime ∧ (p + 2).Prime} ≤ 64 * N / (log y) ^ 2 + y ^ 2 + √y`. -/
theorem card_twinPrimes_Ioc_le_of_level (M N : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (64 : ℝ) * N / (Real.log y) ^ 2 + y ^ 2 + √y := by
  let s := twinSieve M N hy
  have hs_le := siftedSum_le_totalMass_div_selbergSum_add_mul_level s (R := y)
    (zero_le_one.trans hy.le) fun d hd hdy => twinSieve_rem_le M N hy hd hdy
  have hP : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ √s.level → p ∣ s.prodPrimes :=
    fun p hp hp3 hle =>
      dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3, Nat.le_floor hle⟩, hp⟩)
  have hnu : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ s.prodPrimes → (2 : ℝ) / p ≤ s.nu p :=
    fun p hp _ _ => by
      dsimp only [s, twinSieve]
      rw [twoDivCardArith_apply hp.ne_zero, hp.primeFactors, card_singleton, pow_one]
  have hG_le := selbergSum_two_div_odd_ge_log_sq s hP hnu
  have hlog_pos : 0 < Real.log y := Real.log_pos hy
  have hden_pos : 0 < (1 / 64 : ℝ) * (Real.log y) ^ 2 := by positivity
  have hmain_le : s.totalMass / selbergSum s ≤ (64 : ℝ) * N / (Real.log y) ^ 2 := by
    calc s.totalMass / selbergSum s
        ≤ (N : ℝ) / ((1 / 64 : ℝ) * (Real.log y) ^ 2) :=
          div_le_div_of_nonneg_left (by dsimp only [s, twinSieve]; positivity) hden_pos hG_le
      _ = (64 : ℝ) * N / (Real.log y) ^ 2 := by ring
  have hsplit := card_twinPrimes_Ioc_split M N hy
  dsimp only [s, twinSieve] at hs_le hmain_le hsplit
  have hprod_y : y * y = y ^ 2 := (sq y).symm
  linarith

/-- Uniform `O(N / (log N)^2)` twin-prime upper bound in intervals `(M, M + N]` for `N ≥ 16`:
`#{p ∈ (M, M + N] | p.Prime ∧ (p + 2).Prime} ≤ 1056 * N / (log N) ^ 2`. -/
theorem card_twinPrimes_Ioc_le_const_div_log_sq (M : ℕ) {N : ℕ} (hN : 16 ≤ N) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (1056 : ℝ) * N / (Real.log N) ^ 2 := by
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_nonneg : (0 : ℝ) ≤ N := by linarith
  set z := √N
  set y := √z
  have hz_ge4 : 4 ≤ z := Real.le_sqrt_of_sq_le (by linarith)
  have hy_ge2 : 2 ≤ y := Real.le_sqrt_of_sq_le (by linarith)
  have hy1 : 1 < y := by linarith
  have hlog_eq : Real.log N = 4 * Real.log y := by
    dsimp only [y, z]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hN_nonneg]
    ring
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog_le_4y : Real.log N ≤ 4 * y := by
    have hly := (Real.log_le_sub_one_of_pos (by linarith : 0 < y)).trans (by linarith : y - 1 ≤ y)
    linarith
  have hlog_sq_le : (Real.log N) ^ 2 ≤ 16 * z := by
    calc (Real.log N) ^ 2 ≤ (4 * y) ^ 2 := sq_le_sq' (by linarith) hlog_le_4y
      _ = 16 * (√z * √z) := by dsimp only [y]; ring
      _ = 16 * z := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hz_div : z ≤ 16 * N / (Real.log N) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    calc z * (Real.log N) ^ 2 ≤ z * (16 * z) :=
          mul_le_mul_of_nonneg_left hlog_sq_le (Real.sqrt_nonneg _)
      _ = 16 * (√N * √N) := by dsimp only [z]; ring
      _ = 16 * N := by rw [Real.mul_self_sqrt hN_nonneg]
  have hy2_eq : y ^ 2 = z := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy_le_z : y ≤ z := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hsqy_le : √y ≤ z :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩).trans hy_le_z
  have hbase := card_twinPrimes_Ioc_le_of_level M N hy1
  have hmain : (64 : ℝ) * N / (Real.log y) ^ 2 = 1024 * N / (Real.log N) ^ 2 := by
    have hly_eq : Real.log y = Real.log N / 4 := by linarith
    rw [hly_eq]
    ring
  rw [hmain, hy2_eq] at hbase
  calc (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ)
      ≤ 1024 * N / (Real.log N) ^ 2 + z + √y := hbase
    _ ≤ 1024 * N / (Real.log N) ^ 2 + 16 * N / (Real.log N) ^ 2 +
          16 * N / (Real.log N) ^ 2 := by linarith [hsqy_le, hz_div]
    _ = (1056 : ℝ) * N / (Real.log N) ^ 2 := by ring

private lemma dyadic_twinPrimes_shell_sum_le {k : ℕ} (hk : 4 ≤ k) :
    ∑ n ∈ Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
        (if n.Prime ∧ (n + 2).Prime then (n : ℝ)⁻¹ else 0) ≤
      ((1056 : ℝ) / (Real.log 2) ^ 2) * (1 / (k : ℝ) ^ 2) := by
  let a : ℕ := 2 ^ k
  let b : ℕ := 2 ^ (k + 1)
  have hk_pos : 0 < a := pow_pos (by norm_num) k
  have h16 : 16 ≤ a := by simpa [a] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
  have hsub : (Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime) ⊆
      (Ioc (a - 1) ((a - 1) + a)).filter (fun p => p.Prime ∧ (p + 2).Prime) := by
    intro p hp
    obtain ⟨hp_ico, hp_tw⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hp_ico
    have hpow : b = a + a := by dsimp only [a, b]; ring
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hp_tw⟩
  have hcard_le := card_twinPrimes_Ioc_le_const_div_log_sq (a - 1) h16
  have hcard_sub : (((Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (1056 : ℝ) * (a : ℝ) / (Real.log (a : ℝ)) ^ 2 := by
    have hnat : ((Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime)).card ≤
        ((Ioc (a - 1) ((a - 1) + a)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card :=
      card_le_card hsub
    exact (Nat.cast_le.mpr hnat).trans hcard_le
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hlog_eq : Real.log (a : ℝ) = k * Real.log 2 := by
    dsimp only [a]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc ∑ n ∈ Ico a b, (if n.Prime ∧ (n + 2).Prime then (n : ℝ)⁻¹ else 0)
      = ∑ n ∈ (Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime), (n : ℝ)⁻¹ := by
        rw [← sum_filter]
    _ ≤ ∑ _ ∈ (Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime), (a : ℝ)⁻¹ :=
        sum_le_sum fun n hn => by
          have hlo : (a : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1
          exact inv_anti₀ (by exact_mod_cast hk_pos) hlo
    _ = (((Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) * (a : ℝ)⁻¹ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((1056 : ℝ) * (a : ℝ) / (Real.log (a : ℝ)) ^ 2) * (a : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard_sub (by positivity)
    _ = ((1056 : ℝ) / (Real.log 2) ^ 2) * (1 / (k : ℝ) ^ 2) := by
        rw [hlog_eq]
        field_simp

/-- **Brun's theorem** ([Brun1919]): the sum of the reciprocals of twin primes converges. -/
theorem summable_inv_twinPrimes :
    Summable (fun p : {p : ℕ // p.Prime ∧ (p + 2).Prime} => (p.val : ℝ)⁻¹) := by
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n + 2).Prime then (n : ℝ)⁻¹ else 0
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by dsimp only [f]; split_ifs <;> positivity
  have hp2 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let C : ℝ := 16 + ((1056 : ℝ) / (Real.log 2) ^ 2) * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2
  have hf_sum : Summable f := by
    refine summable_of_sum_range_le (c := C) hf_nonneg fun m => ?_
    have hsplit : ∑ n ∈ range m, f n =
        ∑ n ∈ (range m).filter (· < 16), f n + ∑ n ∈ (range m).filter (fun n => ¬ n < 16), f n :=
      (sum_filter_add_sum_filter_not (range m) (· < 16) f).symm
    have hhead : ∑ n ∈ (range m).filter (· < 16), f n ≤ 16 := by
      have h1 : ∀ n, f n ≤ 1 := fun n => by
        dsimp only [f]
        split_ifs with h
        · exact inv_le_one_of_one_le₀ (by exact_mod_cast h.1.pos)
        · exact zero_le_one
      calc ∑ n ∈ (range m).filter (· < 16), f n
          ≤ ∑ n ∈ range 16, f n :=
            sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (mem_filter.mp hn).2)
              fun _ _ _ => hf_nonneg _
        _ ≤ ∑ _ ∈ range 16, (1 : ℝ) := sum_le_sum fun n _ => h1 n
        _ = 16 := by simp
    have htail_le : ∑ n ∈ (range m).filter (fun n => ¬ n < 16), f n ≤
        ∑ z ∈ (Ico 4 (m + 4)).sigma (fun k => Ico (2 ^ k : ℕ) (2 ^ (k + 1))), f z.2 := by
      refine sum_le_sum_of_injOn (fun n => ⟨Nat.log 2 n, n⟩)
        (fun _ _ _ _ h => (eq_of_heq (Sigma.mk.inj h).2)) ?_ (fun _ _ => le_rfl)
        (fun _ _ _ => hf_nonneg _)
      rw [image_subset_iff]
      intro n hn
      have hnm := mem_range.mp (mem_filter.mp hn).1
      have hn16 : 16 ≤ n := not_lt.mp (mem_filter.mp hn).2
      have hk4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by simpa using hn16)
      have hk_lt : Nat.log 2 n < m + 4 := Nat.log_lt_of_lt_pow (by omega) <|
        hnm.trans (lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      exact mem_sigma.mpr ⟨mem_Ico.mpr ⟨hk4, hk_lt⟩,
        mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two n⟩⟩
    have htail : ∑ z ∈ (Ico 4 (m + 4)).sigma (fun k => Ico (2 ^ k : ℕ) (2 ^ (k + 1))), f z.2 ≤
        ((1056 : ℝ) / (Real.log 2) ^ 2) * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [sum_sigma]
      calc ∑ k ∈ Ico 4 (m + 4), ∑ n ∈ Ico (2 ^ k : ℕ) (2 ^ (k + 1)), f n
          ≤ ∑ k ∈ Ico 4 (m + 4), ((1056 : ℝ) / (Real.log 2) ^ 2) * (1 / (k : ℝ) ^ 2) :=
            sum_le_sum fun k hk => dyadic_twinPrimes_shell_sum_le (mem_Ico.mp hk).1
        _ = ((1056 : ℝ) / (Real.log 2) ^ 2) * ∑ k ∈ Ico 4 (m + 4), (1 / (k : ℝ) ^ 2) :=
            (mul_sum _ _ _).symm
        _ ≤ ((1056 : ℝ) / (Real.log 2) ^ 2) * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (hp2.sum_le_tsum (Ico 4 (m + 4)) fun _ _ => by positivity) (by positivity)
    rw [hsplit]
    exact add_le_add hhead (htail_le.trans htail)
  have hsub_sum : Summable (f ∘ Subtype.val : {p : ℕ // p.Prime ∧ (p + 2).Prime} → ℝ) :=
    hf_sum.subtype _
  refine hsub_sum.congr fun p => ?_
  dsimp only [Function.comp_apply, f]
  exact ite_eq_left p.property

end Cslib.NumberTheory.SelbergSieve
