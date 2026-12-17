/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import CslibFrontier.Foundations.NumberTheory.SelbergSieve.DenominatorBounds
import CslibFrontier.Foundations.NumberTheory.SelbergSieve.ModCount
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.PSeries
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Twin-Prime Sieve Bounds and Lower-Member Reciprocal Summability

This module applies the 2-dimensional Selberg upper-bound sieve to the sequence `n * (n + 2)` for
`n ∈ Ioc M (M + N)` (foundational step infrastructure after [Brun1919], [Selberg1947],
[IwaniecKowalski2004], and [MontgomeryVaughan2007]; downstream consumers and `CslibFrontierResults/`
registration tracked in `#17942`).

## Main results

* `Cslib.NumberTheory.SelbergSieve.card_twinPrimes_Ioc_le_of_level`: explicit sieve bound
  `#{p ∈ (M, M + N] | p.Prime ∧ (p + 2).Prime} ≤ 64 * N / (log y) ^ 2 + y ^ 2 + √y`.
* `Cslib.NumberTheory.SelbergSieve.card_twinPrimes_Ioc_le_const_div_log_sq`: setting
  `y = √(√N)` yields the uniform `1056 * N / (log N) ^ 2` bound for all `M : ℕ` and `N ≥ 2`.
* `Cslib.NumberTheory.SelbergSieve.summable_inv_twinPrimes`: foundational step proving `Summable`
  for `(p : ℝ)⁻¹` over the lower member `p` of each twin-prime pair `(p, p + 2)` (covering both
  finite and infinite twin-prime sets, and implying convergence for upper members via
  `((p + 2 : ℕ) : ℝ)⁻¹ ≤ (p : ℝ)⁻¹`).

## References

* [V. Brun, *La série $1/5 + 1/7 + \dots$*][Brun1919]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
* [A. Selberg, *On an elementary method in the theory of primes*][Selberg1947]
-/

public section

namespace Cslib.NumberTheory.SelbergSieve

open scoped BigOperators Function
open ArithmeticFunction BoundingSieve Finset

private lemma card_sols_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ((range (∏ p ∈ S, p)).filter (fun r => (∏ p ∈ S, p) ∣ r * (r + 2))).card = 2 ^ S.card := by
  classical
  let P := ∏ p ∈ S, p
  have hP0 : P ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have : NeZero P := ⟨hP0⟩
  have hcop : Pairwise (Nat.Coprime on fun p : ↥S => p.val) := fun p q hpq =>
    (Nat.coprime_primes (hS p.val p.property).1 (hS q.val q.property).1).mpr
      (Subtype.coe_ne_coe.mpr hpq)
  let eP : ZMod P ≃+* Π p : ↥S, ZMod p.val :=
    (ZMod.ringEquivCongr (prod_coe_sort S id).symm).trans
      (ZMod.prodEquivPi (fun p : ↥S => p.val) hcop)
  let e₁ : {r // r ∈ (range P).filter (fun r => P ∣ r * (r + 2))} ≃
      {x : ZMod P // x * (x + 2) = 0} :=
    { toFun := fun r => ⟨(r.val : ZMod P), by
        have hr_dvd := (mem_filter.mp r.property).2
        simpa [Nat.cast_mul, Nat.cast_add] using (ZMod.natCast_eq_zero_iff _ P).mpr hr_dvd⟩
      invFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x.val), by
        refine (ZMod.natCast_eq_zero_iff _ P).mp ?_
        simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val] using x.property⟩⟩
      left_inv := fun r => Subtype.ext
        (ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp r.property).1))
      right_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.val) }
  let e₂ : {x : ZMod P // x * (x + 2) = 0} ≃
      Π p : ↥S, {y : ZMod p.val // y * (y + 2) = 0} :=
    { toFun := fun x p => ⟨eP x.val p, by
        have hx := congrFun (congrArg eP x.property) p
        simpa [map_mul, map_add, map_ofNat] using hx⟩
      invFun := fun y => ⟨eP.symm (fun p => (y p).val), eP.injective <| by
        ext p
        simpa [map_mul, map_add, map_ofNat] using (y p).property⟩
      left_inv := fun x => Subtype.ext (eP.symm_apply_apply x.val)
      right_inv := fun y => funext fun p => Subtype.ext (congrFun (eP.apply_symm_apply _) p) }
  have hcard_p : ∀ p : ↥S, Nat.card {y : ZMod p.val // y * (y + 2) = 0} = 2 := fun p => by
    have hp := (hS p.val p.property).1
    have hp3 := (hS p.val p.property).2
    have : NeZero p.val := ⟨hp.ne_zero⟩
    have hne : (0 : ZMod p.val) ≠ -2 := fun h => by
      have h2 : ((2 : ℕ) : ZMod p.val) = 0 := by simpa using (neg_eq_iff_add_eq_zero.mp h.symm)
      have hdvd := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p.val).mp h2)
      omega
    have heqv : {y : ZMod p.val // y * (y + 2) = 0} ≃ ({0, -2} : Finset (ZMod p.val)) :=
      { toFun := fun y => ⟨y.val, by
          have hy_dvd : p.val ∣ y.val.val * (y.val.val + 2) := (ZMod.natCast_eq_zero_iff _ _).mp
            (by simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val] using y.property)
          rcases hp.dvd_mul.mp hy_dvd with h0 | h2
          · have hy0 : y.val = 0 := by
              simpa [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ _).mpr h0
            simp [hy0]
          · have hy2 : y.val + 2 = 0 := by
              simpa [Nat.cast_add, ZMod.natCast_zmod_val] using
                (ZMod.natCast_eq_zero_iff _ _).mpr h2
            simp [eq_neg_of_add_eq_zero_left hy2]⟩
        invFun := fun y => ⟨y.val, by
          rcases mem_insert.mp y.property with h0 | h2
          · simp [h0]
          · simp [mem_singleton.mp h2]⟩
        left_inv := fun y => Subtype.ext rfl
        right_inv := fun y => Subtype.ext rfl }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe, card_pair hne]
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (e₁.trans e₂), Nat.card_pi]
  simp [hcard_p]

private lemma strictMono_mul_add_two : StrictMono (fun n : ℕ => n * (n + 2)) := by
  intro a b hab
  nlinarith

private noncomputable def twinSieve (M N : ℕ) {y : ℝ} (hy : 1 < y) : SelbergSieve where
  support := (Ioc M (M + N)).image (fun n => n * (n + 2))
  prodPrimes := ∏ p ∈ (Icc 3 ⌊√y⌋₊).filter Nat.Prime, p
  prodPrimes_squarefree := squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hne => Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne)
    (fun _ hp => (mem_filter.mp hp).2.prime.squarefree)
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := N
  nu := ArithmeticFunction.prodPrimeFactors (fun p : ℕ => (2 : ℝ) / p)
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := fun p hp _ => by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    exact div_pos (by positivity) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp hpP => by
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpP
    have hreq : r = p := ((Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hr).2).mp hpr).symm
    have hp3 : 3 ≤ p := hreq ▸ (mem_Icc.mp (mem_filter.mp hr).1).1
    have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton,
      div_lt_one (by linarith)]
    linarith
  level := y
  one_le_level := hy.le

private lemma twinSieve_nu_apply (M N : ℕ) {y : ℝ} (hy : 1 < y) {d : ℕ}
    (hd : d ∣ (twinSieve M N hy).prodPrimes) :
    (twinSieve M N hy).nu d = (2 : ℝ) ^ d.primeFactors.card / d := by
  let s := twinSieve M N hy
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
  dsimp only [s, twinSieve]
  rw [ArithmeticFunction.prodPrimeFactors_apply hd0, prod_div_distrib, prod_const,
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
      ((twinSieve M N hy).squarefree_of_dvd_prodPrimes hd)]

private lemma twinSieve_multSum_eq (M N : ℕ) {y : ℝ} (hy : 1 < y) (d : ℕ) :
    (twinSieve M N hy).multSum d =
      (((Ioc M (M + N)).filter (fun n => d ∣ n * (n + 2))).card : ℝ) := by
  dsimp only [multSum, twinSieve]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_image,
    card_image_of_injective _ strictMono_mul_add_two.injective]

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
    obtain ⟨r, hr, hpr⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hpP
    have hreq := (Nat.prime_dvd_prime_iff_eq hp_prime (mem_filter.mp hr).2).mp hpr
    exact ⟨hp_prime, hreq ▸ (mem_Icc.mp (mem_filter.mp hr).1).1⟩
  have hprod_d : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
  let sols := (range d).filter (fun r => d ∣ r * (r + 2))
  have hsols_card : sols.card = 2 ^ d.primeFactors.card := by
    simpa [sols, hprod_d] using card_sols_prod_primes hodd_d
  have hmod_dvd {a b : ℕ} (hab : a % d = b % d) : d ∣ a * (a + 2) ↔ d ∣ b * (b + 2) := by
    have hm : a * (a + 2) ≡ b * (b + 2) [MOD d] :=
      (show a ≡ b [MOD d] from hab).mul ((show a ≡ b [MOD d] from hab).add_right 2)
    simp only [Nat.dvd_iff_mod_eq_zero]
    rw [hm]
  have hmaps : (((Ioc M (M + N)).filter (fun n => d ∣ n * (n + 2)) : Finset ℕ) : Set ℕ).MapsTo
      (· % d) sols := fun n hn => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hd_pos),
        (hmod_dvd (Nat.mod_mod n d).symm).mp (mem_filter.mp hn).2⟩
  have hpart : ((Ioc M (M + N)).filter (fun n => d ∣ n * (n + 2))).card =
      ∑ r ∈ sols, ((Ioc M (M + N)).filter (fun n => n % d = r % d)).card := by
    rw [card_eq_sum_card_fiberwise hmaps]
    refine sum_congr rfl fun r hr => congrArg card (ext fun n => ?_)
    have hr_lt := mem_range.mp (mem_filter.mp hr).1
    have hr_dvd := (mem_filter.mp hr).2
    simp only [mem_filter, Nat.mod_eq_of_lt hr_lt]
    exact ⟨fun ⟨⟨hn, _⟩, hnr⟩ => ⟨hn, hnr⟩,
      fun ⟨hn, hnr⟩ => ⟨⟨hn, (hmod_dvd (hnr.trans (Nat.mod_eq_of_lt hr_lt).symm)).mpr hr_dvd⟩,
        hnr⟩⟩
  have herr_card : |(((Ioc M (M + N)).filter (fun n => d ∣ n * (n + 2))).card : ℝ) -
      ((2 : ℝ) ^ d.primeFactors.card / d) * N| ≤ (sols.card : ℝ) := by
    have hmean : ((2 : ℝ) ^ d.primeFactors.card / d) * N = ∑ _ ∈ sols, (N : ℝ) / d := by
      rw [sum_const, nsmul_eq_mul, hsols_card]; push_cast; ring
    rw [hpart, Nat.cast_sum, hmean, ← sum_sub_distrib]
    calc |∑ r ∈ sols, ((((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℝ) -
            (N : ℝ) / d)|
        ≤ ∑ r ∈ sols, |(((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℝ) -
            (N : ℝ) / d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ sols, (1 : ℝ) := sum_le_sum fun r _ => card_Ioc_mod_eq_abs_sub_le M N r hd_pos
      _ = (sols.card : ℝ) := by simp
  have hsols_le_y : (sols.card : ℝ) ≤ y := by
    have hle : sols.card ≤ d := (card_filter_le _ _).trans_eq (card_range d)
    exact (by exact_mod_cast hle : (sols.card : ℝ) ≤ d).trans hdy
  rw [rem, twinSieve_multSum_eq, twinSieve_nu_apply M N hy hd]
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
      dsimp only [s, twinSieve]
      refine Nat.Coprime.prod_left fun r hr => ?_
      have hr_prime := (mem_filter.mp hr).2
      have hr_real : (r : ℝ) ≤ √y :=
        (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hr).1).2 : (r : ℝ) ≤ ⌊√y⌋₊).trans
          (Nat.floor_le (Real.sqrt_nonneg _))
      have hcop1 : r.Coprime p := hr_prime.coprime_iff_not_dvd.mpr fun hrp => by
        have hreq := (Nat.prime_dvd_prime_iff_eq hr_prime hp_prime).mp hrp
        linarith [hreq ▸ hr_real]
      have hcop2 : r.Coprime (p + 2) := hr_prime.coprime_iff_not_dvd.mpr fun hrp2 => by
        have hreq := (Nat.prime_dvd_prime_iff_eq hr_prime hp2_prime).mp hrp2
        have hlt : (p : ℝ) + 2 ≤ √y := by cast_linarith [hreq, hr_real]
        linarith
      exact hcop1.mul_right hcop2
    have hsift_eq : s.siftedSum = ((s.support.filter (s.prodPrimes.Coprime ·)).card : ℝ) := by
      dsimp only [siftedSum, s, twinSieve]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [hsift_eq, ← card_image_of_injective P_big strictMono_mul_add_two.injective]
    exact_mod_cast card_le_card himg
  have hsmall_le : (P_small.card : ℝ) ≤ √y := by
    dsimp only [P_small]
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have hcard_nat : P_all.card ≤ P_small.card + P_big.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  cast_linarith [hcard_nat, hsmall_le, hbig_le]

/-- Explicit non-asymptotic twin-prime sieve bound: for all `M N : ℕ` and `y > 1`,
`#{p ∈ (M, M + N] | p.Prime ∧ (p + 2).Prime} ≤ 64 * N / (log y) ^ 2 + y ^ 2 + √y`. -/
theorem card_twinPrimes_Ioc_le_of_level (M N : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (64 : ℝ) * N / (Real.log y) ^ 2 + y ^ 2 + √y := by
  let s := twinSieve M N hy
  have hs_le := siftedSum_le_totalMass_div_selbergSum_add_mul_level s
    fun d hd hdy => twinSieve_rem_le M N hy hd hdy
  have hP : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ √s.level → p ∣ s.prodPrimes :=
    fun p hp hp3 hle =>
      dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3, Nat.le_floor hle⟩, hp⟩)
  have hnu : ∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ √s.level → p ∣ s.prodPrimes →
      (2 : ℝ) / p ≤ s.nu p := fun p hp _ _ hpP => by
    rw [twinSieve_nu_apply M N hy hpP, hp.primeFactors, card_singleton, pow_one]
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

/-- Uniform `O(N / (log N)^2)` twin-prime upper bound in intervals `(M, M + N]` for `N ≥ 2`:
`#{p ∈ (M, M + N] | p.Prime ∧ (p + 2).Prime} ≤ 1056 * N / (log N) ^ 2`. -/
theorem card_twinPrimes_Ioc_le_const_div_log_sq (M : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (1056 : ℝ) * N / (Real.log N) ^ 2 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_nonneg : (0 : ℝ) ≤ N := by linarith
  set z := √N
  set y := √z
  have hz_gt1 : 1 < z := Real.lt_sqrt_of_sq_lt (by linarith)
  have hy1 : 1 < y := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlog_eq : Real.log N = 4 * Real.log y := by
    dsimp only [y, z]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hN_nonneg]; ring
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog_le_4y : Real.log N ≤ 4 * y := by
    have hly := Real.log_le_self (Real.sqrt_nonneg z)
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
  have hy_le_z : y ≤ z := Real.sqrt_le_self_iff.mpr (Or.inr hz_gt1.le)
  have hsqy_le : √y ≤ z := (Real.sqrt_le_self_iff.mpr (Or.inr hy1.le)).trans hy_le_z
  have hbase := card_twinPrimes_Ioc_le_of_level M N hy1
  have hmain : (64 : ℝ) * N / (Real.log y) ^ 2 = 1024 * N / (Real.log N) ^ 2 := by
    have hly_eq : Real.log y = Real.log N / 4 := by linarith
    rw [hly_eq]; ring
  rw [hmain, hy2_eq] at hbase
  calc (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ)
      ≤ 1024 * N / (Real.log N) ^ 2 + z + √y := hbase
    _ ≤ 1024 * N / (Real.log N) ^ 2 + 16 * N / (Real.log N) ^ 2 +
          16 * N / (Real.log N) ^ 2 := by linarith [hsqy_le, hz_div]
    _ = (1056 : ℝ) * N / (Real.log N) ^ 2 := by ring

private lemma dyadic_twinPrimes_shell_sum_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
        (if n.Prime ∧ (n + 2).Prime then (n : ℝ)⁻¹ else 0) ≤
      ((1056 : ℝ) / (Real.log 2) ^ 2) * (1 / (k : ℝ) ^ 2) := by
  let a : ℕ := 2 ^ k
  let b : ℕ := 2 ^ (k + 1)
  have hk_pos : 0 < a := pow_pos (by norm_num) k
  have h2 : 2 ≤ a := by simpa [a] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
  have hsub : (Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime) ⊆
      (Ioc (a - 1) ((a - 1) + a)).filter (fun p => p.Prime ∧ (p + 2).Prime) := by
    intro p hp
    obtain ⟨hp_ico, hp_tw⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hp_ico
    have hpow : b = a + a := by dsimp only [a, b]; ring
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hp_tw⟩
  have hcard_sub : (((Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (1056 : ℝ) * (a : ℝ) / (Real.log (a : ℝ)) ^ 2 :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans (card_twinPrimes_Ioc_le_const_div_log_sq (a - 1) h2)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_eq : Real.log (a : ℝ) = k * Real.log 2 := by
    dsimp only [a]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc ∑ n ∈ Ico a b, (if n.Prime ∧ (n + 2).Prime then (n : ℝ)⁻¹ else 0)
      = ∑ n ∈ (Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime), (n : ℝ)⁻¹ := by
        rw [← sum_filter]
    _ ≤ ∑ _ ∈ (Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime), (a : ℝ)⁻¹ :=
        sum_le_sum fun n hn => inv_anti₀ (by exact_mod_cast hk_pos)
          (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1)
    _ = (((Ico a b).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) * (a : ℝ)⁻¹ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((1056 : ℝ) * (a : ℝ) / (Real.log (a : ℝ)) ^ 2) * (a : ℝ)⁻¹ := by gcongr
    _ = ((1056 : ℝ) / (Real.log 2) ^ 2) * (1 / (k : ℝ) ^ 2) := by
        rw [hlog_eq]; field_simp

/-- Reciprocals of lower members of twin-prime pairs `(p, p + 2)` are `Summable` (foundational
step after [Brun1919]; tracked in `#17942`). Indexes `p` with `p.Prime ∧ (p + 2).Prime` (covering
`3` and excluding upper-only members `7, 13, 19, …`; `Summable` covers both finite and infinite
twin-prime sets, and implies convergence for upper members since `((p + 2 : ℕ) : ℝ)⁻¹ ≤ (p : ℝ)⁻¹`).
-/
theorem summable_inv_twinPrimes :
    Summable (fun p : {p : ℕ // p.Prime ∧ (p + 2).Prime} => (p.val : ℝ)⁻¹) := by
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n + 2).Prime then (n : ℝ)⁻¹ else 0
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by dsimp only [f]; split_ifs <;> positivity
  have hp2 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let C : ℝ := ((1056 : ℝ) / (Real.log 2) ^ 2) * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2
  have hf_sum : Summable f := by
    refine summable_of_sum_range_le (c := C) hf_nonneg fun m => ?_
    let S := (range m).filter (2 ≤ ·)
    have hmaps : (S : Set ℕ).MapsTo (Nat.log 2) (Ico 1 (m + 1)) := fun n hn => by
      have hnm := mem_range.mp (mem_filter.mp hn).1
      have hn2 : 2 ≤ n := (mem_filter.mp hn).2
      exact mem_Ico.mpr ⟨Nat.le_log_of_pow_le one_lt_two (by simpa using hn2),
        Nat.log_lt_of_lt_pow (by omega)
          (hnm.trans (lt_of_lt_of_le Nat.lt_two_pow_self
            (Nat.pow_le_pow_right (by norm_num) (by omega))))⟩
    have hrange_eq : ∑ n ∈ range m, f n = ∑ n ∈ S, f n := by
      have hzero : ∑ n ∈ (range m).filter (fun n => ¬ 2 ≤ n), f n = 0 :=
        sum_eq_zero fun n hn => by
          have hn2 : n < 2 := not_le.mp (mem_filter.mp hn).2
          have hnp : ¬ n.Prime := by
            rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
          simp [f, hnp]
      rw [← sum_filter_add_sum_filter_not (range m) (2 ≤ ·) f, hzero, add_zero]
    rw [hrange_eq, ← sum_fiberwise_of_maps_to hmaps f]
    calc ∑ k ∈ Ico 1 (m + 1), ∑ n ∈ S with Nat.log 2 n = k, f n
        ≤ ∑ k ∈ Ico 1 (m + 1), ∑ n ∈ Ico (2 ^ k : ℕ) (2 ^ (k + 1)), f n :=
          sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg (fun n hn => by
            obtain ⟨hnS, hlog⟩ := mem_filter.mp hn
            have hn2 : 2 ≤ n := (mem_filter.mp hnS).2
            exact mem_Ico.mpr ⟨hlog ▸ Nat.pow_log_le_self 2 (by omega),
              hlog ▸ Nat.lt_pow_succ_log_self one_lt_two n⟩) fun _ _ _ => hf_nonneg _
      _ ≤ ∑ k ∈ Ico 1 (m + 1), ((1056 : ℝ) / (Real.log 2) ^ 2) * (1 / (k : ℝ) ^ 2) :=
          sum_le_sum fun k hk => dyadic_twinPrimes_shell_sum_le (mem_Ico.mp hk).1
      _ = ((1056 : ℝ) / (Real.log 2) ^ 2) * ∑ k ∈ Ico 1 (m + 1), (1 / (k : ℝ) ^ 2) :=
          (mul_sum _ _ _).symm
      _ ≤ C := by
          dsimp only [C]
          gcongr
          exact hp2.sum_le_tsum (Ico 1 (m + 1)) fun _ _ => by positivity
  refine (hf_sum.subtype _).congr fun p => ?_
  dsimp only [Function.comp_apply, f]
  exact ite_eq_left p.property

end Cslib.NumberTheory.SelbergSieve
