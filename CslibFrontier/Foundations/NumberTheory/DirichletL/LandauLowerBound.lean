/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import CslibFrontier.Foundations.NumberTheory.DirichletL.StripBounds
import CslibFrontier.Foundations.NumberTheory.DirichletL.ZeroFreeRegion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective Landau Lower Bound for `L(1, χ)` and the Landau–Page Corollary

This module establishes Landau's effective lower bound on `L(1, χ)` (and, combined with
`ZeroFreeRegion.two_primitive_quad_exceptional_zero_free`, the Landau–Page two-character bound)
via Taylor expansion at `c = 2` of the entire function
`G(z) = ((z - 1) * ζ(z) * L(z, χ) - L(1, χ)) / (z - 1)` together with positivity of the
Dirichlet convolution coefficients `(1 * χ)(n) ≥ 0` for real quadratic characters `χ`, Cauchy
coefficient estimates on the circle `|z - 2| = 3 / 2`, and negativity of `ζ(σ)` on `(0, 1)`.

## Main results

* `Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_real_im_eq_zero`: `(LFunction χ σ).im = 0`
  for every real `σ : ℝ` and nontrivial quadratic `χ`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_apply_one_re_pos`: `0 < (LFunction χ 1).re`
  for every nontrivial quadratic `χ`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_apply_one_re_ge_of_no_real_zero` and
  `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_one_ge_of_no_real_zero`: if
  `LFunction χ σ ≠ 0` on `(1 - β, 1)` (`0 < β`), then
  `(1 / 510 : ℝ) * min β (1 / Real.log N) ≤ (LFunction χ 1).re` and `≤ ‖LFunction χ 1‖`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_one_ge_of_no_exceptional_zero`:
  if `LFunction χ` has no real zero in `(1 - (1 / 3000000) / log N, 1)`, then
  `(1 / 1530000000 : ℝ) / Real.log N ≤ ‖LFunction χ 1‖`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.max_norm_LFunction_one_ge_of_isPrimitive`:
  **Landau–Page `L(1, χ)` lower bound** for two distinct nontrivial primitive quadratic
  characters `χ₁ mod q₁` and `χ₂ mod q₂`:
  `(1 / 3060000000 : ℝ) / Real.log (q₁ * q₂) ≤ max ‖LFunction χ₁ 1‖ ‖LFunction χ₂ 1‖`.
-/

public section

namespace Cslib.ForMathlib.NumberTheory.DirichletL

open Complex Metric DirichletCharacter
open scoped LSeries.notation Topology

private lemma one_lt_log_of_ne_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) : 1 < Real.log (N : ℝ) := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast three_le_of_dirichletCharacter_ne_one hχ
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) hexp
    _ ≤ Real.log N := Real.log_le_log (by norm_num) h3

section PositivityAndReality

/-- **Real values for nontrivial quadratic `L`-functions**: if `χ ≠ 1` and `χ ^ 2 = 1`, then
`LFunction χ σ` is real (`im = 0`) for every `σ : ℝ`. -/
theorem LFunction_real_im_eq_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) (σ : ℝ) :
    (LFunction χ (σ : ℂ)).im = 0 := by
  have h := LFunction_conj_eq hχ hχ2 (σ : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

private lemma rpow_five_halves_tail_le (K : ℕ) :
    ∑ n ∈ Finset.range K, ((n + 2 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 3 / 4 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp; norm_num
  have hzero : ((0 + 2 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 / 4 := by
    have hsq : (4 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) :=
      le_of_sq_le_sq hsq (Real.rpow_nonneg (by norm_num) _)
    rw [show ((-(5 / 2 : ℝ))) = -(5 / 2 : ℝ) by rfl, Real.rpow_neg (by norm_num)]
    exact (inv_anti₀ (by norm_num) h4).trans (by norm_num)
  have hsplit : ∑ n ∈ Finset.range K, ((n + 2 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) =
      ((0 + 2 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) +
        ∑ n ∈ Finset.range (K - 1), ((n + 3 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
    rw [Nat.succ_sub_one, Finset.sum_range_succ']
    simp [add_comm, add_assoc]
  have htel : ∑ n ∈ Finset.range (K - 1), ((n + 3 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 / 2 := by
    have hterm : ∀ n : ℕ, ((n + 3 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) ≤
        1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := fun n => by
      have hm1 : (1 : ℝ) ≤ (n + 3 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 3)
      have hm0 : (0 : ℝ) < (n + 3 : ℕ) := by positivity
      have hsq : ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤ ((n + 3 : ℕ) : ℝ) ^ (5 / 2 : ℝ) := by
        have hsqrt : (1 : ℝ) ≤ Real.sqrt ((n + 3 : ℕ) : ℝ) := Real.one_le_sqrt.mpr hm1
        have hpow : ((n + 3 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
            ((n + 3 : ℕ) : ℝ) * Real.sqrt ((n + 3 : ℕ) : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm0.le (by norm_num)]
          congr 1
          norm_num
        have hmul : ((n + 3 : ℕ) : ℝ) ^ (5 / 2 : ℝ) =
            ((n + 3 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * ((n + 3 : ℕ) : ℝ) := by
          rw [← Real.rpow_add_one' hm0.le (by norm_num)]
          congr 1
          norm_num
        have hle32 : (n : ℝ) + 2 ≤ ((n + 3 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
          rw [hpow]
          have hcast : ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 := by
            push_cast
            ring
          nlinarith
        rw [hmul]
        have hcast : ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 := by
          push_cast
          ring
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 3 by linarith]
      rw [Real.rpow_neg hm0.le]
      calc (((n + 3 : ℕ) : ℝ) ^ (5 / 2 : ℝ))⁻¹
          ≤ (((n : ℝ) + 2) * ((n : ℝ) + 3))⁻¹ := inv_anti₀ (by positivity) hsq
        _ = 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := by
            have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
            have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
            field_simp [h2, h3]
            ring
    have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.range (K - 1)) => hterm n
    have htele : ∑ n ∈ Finset.range (K - 1), (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) =
        1 / ((0 : ℝ) + 2) - 1 / (((K - 1 : ℕ) : ℝ) + 2) := by
      have hsub : ∀ n : ℕ, 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) =
          (fun k : ℕ => 1 / ((k : ℝ) + 2)) n - (fun k : ℕ => 1 / ((k : ℝ) + 2)) (n + 1) :=
        fun n => by
          push_cast
          ring
      simp_rw [hsub]
      simpa using Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 2)) (K - 1)
    rw [htele] at hsum
    have hnn : 0 ≤ 1 / (((K - 1 : ℕ) : ℝ) + 2) := by positivity
    linarith
  linarith

private lemma norm_LFunction_sub_one_le_of_re_ge_five_halves {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 5 / 2 ≤ s.re) :
    ‖LFunction χ s - 1‖ ≤ 3 / 4 := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs1
  have hsplit : LSeries ↗χ s = 1 + ∑' n : ℕ, LSeries.term ↗χ s (n + 2) := by
    unfold LSeries
    rw [← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
      LSeries.term_zero, zero_add, LSeries.term_of_ne_zero one_ne_zero]
    simp
  rw [hsplit, add_sub_cancel_left]
  have hbd : ∀ n : ℕ, ‖LSeries.term ↗χ s (n + 2)‖ ≤ ((n + 2 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) :=
    fun n => by
      have hpos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have hn1 : (1 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      rw [LSeries.term_of_ne_zero (by omega), norm_div, Complex.norm_natCast_cpow_of_pos
        (by omega), div_eq_mul_inv, ← Real.rpow_neg hpos.le]
      calc ‖χ ((n + 2 : ℕ) : ZMod N)‖ * ((n + 2 : ℕ) : ℝ) ^ (-s.re)
          ≤ 1 * ((n + 2 : ℕ) : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg hpos.le _)
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by
            rw [one_mul]
            exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsum_t : Summable (fun n : ℕ => LSeries.term ↗χ s (n + 2)) :=
    (hsum.comp_injective (add_left_injective 2))
  have hsr1 : Summable fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
    ((Real.summable_nat_rpow_inv (p := 5 / 2)).mpr (by norm_num)).congr fun n => by
      rw [inv_eq_one_div, one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]
  have hsr : Summable fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) :=
    hsr1.comp_injective (add_left_injective 2)
  calc ‖∑' n : ℕ, LSeries.term ↗χ s (n + 2)‖
      ≤ ∑' n : ℕ, ‖LSeries.term ↗χ s (n + 2)‖ := norm_tsum_le_tsum_norm hsum_t.norm
    _ ≤ ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := hsum_t.norm.tsum_le_tsum hbd hsr
    _ ≤ 3 / 4 := hsr.tsum_le_of_sum_range_le rpow_five_halves_tail_le

private lemma LFunction_real_re_pos_of_no_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {a : ℝ} (_ha1 : a ≤ 1)
    (hno : ∀ σ : ℝ, a ≤ σ → σ < 1 → LFunction χ σ ≠ 0) :
    ∀ σ : ℝ, a ≤ σ → σ ≤ 1 → 0 < (LFunction χ σ).re := by
  intro σ hσa hσ1
  have h3_pos : (1 / 4 : ℝ) ≤ (LFunction χ (3 : ℂ)).re := by
    have hbd := norm_LFunction_sub_one_le_of_re_ge_five_halves χ
      (show (5 / 2 : ℝ) ≤ (3 : ℂ).re by norm_num)
    have hre : |(LFunction χ (3 : ℂ)).re - 1| ≤ 3 / 4 :=
      (Complex.abs_re_le_norm (LFunction χ 3 - 1)).trans hbd
    linarith [(abs_le.mp hre).1]
  let f : ℝ → ℝ := fun x => (LFunction χ (x : ℂ)).re
  have hf_cont : ContinuousOn f (Set.Icc σ 3) :=
    (Complex.continuous_re.comp
      ((show Differentiable ℂ (LFunction χ) from
          fun z => differentiableAt_LFunction χ z (.inr hχ)).continuous.comp
        Complex.continuous_ofReal)).continuousOn
  have hne : f σ ≠ 0 := by
    intro h0
    have him : (LFunction χ (σ : ℂ)).im = 0 := LFunction_real_im_eq_zero hχ hχ2 σ
    have hz : LFunction χ (σ : ℂ) = 0 := Complex.ext h0 him
    rcases eq_or_lt_of_le hσ1 with rfl | hlt
    · exact DirichletCharacter.LFunction_apply_one_ne_zero hχ (by simpa using hz)
    · exact hno σ hσa hlt hz
  by_contra hle
  have hf_neg : f σ < 0 := lt_of_le_of_ne (not_lt.mp hle) hne
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (f σ) (f 3) := ⟨hf_neg.le, by dsimp [f]; linarith⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (by linarith : σ ≤ 3) hf_cont hzero_mem
  have him : (LFunction χ (c : ℂ)).im = 0 := LFunction_real_im_eq_zero hχ hχ2 c
  have hzc : LFunction χ (c : ℂ) = 0 := Complex.ext hfc him
  rcases lt_or_ge c 1 with hc_lt | hc_ge
  · exact hno c (by linarith [hc.1]) hc_lt hzc
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ)
      (by simpa using hc_ge) hzc

/-- **Positivity of `L(1, χ)` for real nontrivial quadratic characters**: if `χ ≠ 1` and
`χ ^ 2 = 1`, then `0 < (LFunction χ 1).re`. -/
theorem LFunction_apply_one_re_pos {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) : 0 < (LFunction χ 1).re := by
  have h := LFunction_real_re_pos_of_no_zero hχ hχ2 le_rfl
    (fun σ h1 hlt => (lt_irrefl (1 : ℝ) (h1.trans_lt hlt)).elim) 1 le_rfl le_rfl
  simpa using h

end PositivityAndReality

section ConvolutionPositivity

private def oneArith : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else 1, by simp⟩

private def charArith {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else χ (n : ZMod N), by simp⟩

private lemma oneArith_isMultiplicative : oneArith.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [oneArith], ?_⟩
  intro m n hm hn _
  simp [oneArith, hm, hn, mul_ne_zero hm hn]

private lemma charArith_isMultiplicative {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (charArith χ).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [charArith], ?_⟩
  intro m n hm hn _
  simp [charArith, hm, hn, mul_ne_zero hm hn, Nat.cast_mul, map_mul]

private def quadDivisorConv {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  oneArith * charArith χ

private lemma quadDivisorConv_primePow {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ2 : χ ^ 2 = 1) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    (quadDivisorConv χ (p ^ k)).im = 0 ∧ 0 ≤ (quadDivisorConv χ (p ^ k)).re := by
  have hmul_eq : quadDivisorConv χ (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), (χ (p : ZMod N)) ^ i := by
    rw [quadDivisorConv, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun a b => oneArith a * charArith χ b),
      Nat.sum_divisors_prime_pow (f := fun d => oneArith (p ^ k / d) * charArith χ d) hp]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : (p ^ k / p ^ i) ≠ 0 := by
      have : 0 < p ^ i := pow_pos hp.pos i
      exact (Nat.div_pos (Nat.pow_le_pow_right hp.pos hi_le) this).ne'
    simp [oneArith, charArith, h1, hp.ne_zero, Nat.cast_pow, map_pow]
  rw [hmul_eq]
  have hval : χ (p : ZMod N) = 0 ∨ χ (p : ZMod N) = 1 ∨ χ (p : ZMod N) = -1 := by
    by_cases hu : IsUnit (p : ZMod N)
    · have hsq : χ (p : ZMod N) ^ 2 = 1 := by
        have : (χ ^ 2) (p : ZMod N) = 1 := by
          rw [hχ2]
          exact MulChar.one_apply hu
        simpa [MulChar.pow_apply' χ two_ne_zero] using this
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · exact Or.inl (χ.map_nonunit hu)
  rcases hval with hv | hv | hv
  · rw [hv]
    have hsum : ∑ i ∈ Finset.range (k + 1), (0 : ℂ) ^ i = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        simp [hi0]
      · intro h
        simp at h
    rw [hsum]
    simp
  · rw [hv]
    refine ⟨by simp, ?_⟩
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.natCast_re, Nat.cast_nonneg]
  · rw [hv, geom_sum_eq (by norm_num : (-1 : ℂ) ≠ 1)]
    rcases Nat.even_or_odd (k + 1) with hk | hk
    · rw [hk.neg_one_pow]
      norm_num
    · rw [hk.neg_one_pow]
      norm_num

private lemma quadDivisorConv_im_zero_and_re_nonneg {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (n : ℕ) :
    (quadDivisorConv χ n).im = 0 ∧ 0 ≤ (quadDivisorConv χ n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [quadDivisorConv]
  · have hmult : (quadDivisorConv χ).IsMultiplicative :=
      oneArith_isMultiplicative.mul (charArith_isMultiplicative χ)
    rw [hmult.multiplicative_factorization (quadDivisorConv χ) hn]
    unfold Finsupp.prod
    refine Finset.prod_induction _ (fun x : ℂ => x.im = 0 ∧ 0 ≤ x.re)
      (fun x y hx hy => ?_) (by simp) fun p hp => ?_
    · refine ⟨?_, ?_⟩
      · rw [Complex.mul_im, hx.1, hy.1]
        ring
      · rw [Complex.mul_re, hx.1, hy.1]
        nlinarith [hx.2, hy.2]
    · exact quadDivisorConv_primePow hχ2 (Nat.prime_of_mem_primeFactors hp) (n.factorization p)

private lemma quadDivisorConv_one {N : ℕ} (χ : DirichletCharacter ℂ N) :
    quadDivisorConv χ 1 = 1 := by
  have hmult : (quadDivisorConv χ).IsMultiplicative :=
    oneArith_isMultiplicative.mul (charArith_isMultiplicative χ)
  exact hmult.map_one

private lemma abscissaOfAbsConv_quadDivisorConv_le {N : ℕ} (χ : DirichletCharacter ℂ N) :
    LSeries.abscissaOfAbsConv ↗(quadDivisorConv χ) ≤ 1 := by
  have hone : LSeries.abscissaOfAbsConv ↗oneArith ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx =>
      LSeriesSummable_of_bounded_of_one_lt_real (m := 1)
        (fun n => by by_cases hn : n = 0 <;> simp [oneArith, hn]) hx
  have hchar : LSeries.abscissaOfAbsConv ↗(charArith χ) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx =>
      LSeriesSummable_of_bounded_of_one_lt_real (m := 1) (fun n => by
        by_cases hn : n = 0
        · simp [charArith, hn]
        · simpa [charArith, hn] using χ.norm_le_one (n : ZMod N)) hx
  have hconv := (LSeries.abscissaOfAbsConv_convolution_le ↗oneArith ↗(charArith χ)).trans
    (max_le hone hchar)
  simpa only [quadDivisorConv, ArithmeticFunction.coe_mul] using hconv

private lemma LSeries_quadDivisorConv_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(quadDivisorConv χ) s = riemannZeta s * LFunction χ s := by
  have hs_one : LSeriesSummable ↗oneArith s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
      (fun n hn => by simp [oneArith, hn]) hs
  have hs_char : LSeriesSummable ↗(charArith χ) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
      (fun n hn => by simpa [charArith, hn] using χ.norm_le_one (n : ZMod N)) hs
  have hone_eq : LSeries ↗oneArith s = riemannZeta s := by
    rw [← DirichletCharacter.LFunction_modOne_eq (χ := 1),
      DirichletCharacter.LFunction_eq_LSeries 1 hs]
    refine LSeries_congr (fun {n} hn => ?_) s
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
    simp [oneArith, hn]
  have hchar_eq : LSeries ↗(charArith χ) s = LFunction χ s := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    refine LSeries_congr (fun {n} hn => ?_) s
    simp [charArith, hn]
  rw [quadDivisorConv, ArithmeticFunction.LSeries_mul' hs_one hs_char, hone_eq, hchar_eq]

private lemma quadDivisorConv_logMul_term {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ2 : χ ^ 2 = 1) (k n : ℕ) :
    (LSeries.term (LSeries.logMul^[k] ↗(quadDivisorConv χ)) 2 n).im = 0 ∧
      0 ≤ (LSeries.term (LSeries.logMul^[k] ↗(quadDivisorConv χ)) 2 n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlogPow : ∀ m : ℕ, LSeries.logMul^[m] ↗(quadDivisorConv χ) n =
        ((Real.log n ^ m : ℝ) : ℂ) * quadDivisorConv χ n := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', LSeries.logMul, ih, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log (Nat.cast_nonneg n), pow_succ']
        push_cast
        ring
    have hq := quadDivisorConv_im_zero_and_re_nonneg hχ2 n
    set qre : ℝ := (quadDivisorConv χ n).re
    have hq_eq : quadDivisorConv χ n = (qre : ℂ) := Complex.ext rfl hq.1
    have hn2 : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast
      ring
    have hterm_eq : LSeries.term (LSeries.logMul^[k] ↗(quadDivisorConv χ)) 2 n =
        ((Real.log n ^ k * qre / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [LSeries.term_of_ne_zero hn, hlogPow k, hq_eq, hn2, ← Complex.ofReal_mul,
        ← Complex.ofReal_div]
    rw [hterm_eq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, div_nonneg (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _) hq.2)
      (by positivity)⟩

private lemma re_iteratedDeriv_LSeries_quadDivisorConv {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (k : ℕ) :
    0 ≤ (-1 : ℝ) ^ k * (iteratedDeriv k (LSeries ↗(quadDivisorConv χ)) 2).re ∧
      (k = 0 → 1 ≤ (LSeries ↗(quadDivisorConv χ) 2).re) := by
  have hab : LSeries.abscissaOfAbsConv ↗(quadDivisorConv χ) < (2 : ℂ).re := by
    rw [Complex.re_ofNat]
    exact (abscissaOfAbsConv_quadDivisorConv_le χ).trans_lt
      (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
  have hder := LSeries_iteratedDeriv k hab
  have hab_k : LSeries.abscissaOfAbsConv (LSeries.logMul^[k] ↗(quadDivisorConv χ)) <
      (2 : ℂ).re := by
    rwa [LSeries.abscissaOfAbsConv_logPowMul]
  have hsum := LSeriesSummable_of_abscissaOfAbsConv_lt_re hab_k
  have hre_nn : 0 ≤ (LSeries (LSeries.logMul^[k] ↗(quadDivisorConv χ)) 2).re := by
    unfold LSeries
    rw [Complex.re_tsum hsum]
    exact tsum_nonneg fun n => (quadDivisorConv_logMul_term hχ2 k n).2
  refine ⟨?_, ?_⟩
  · rw [hder, Complex.mul_re, show ((-1 : ℂ) ^ k).re = (-1 : ℝ) ^ k by norm_cast,
      show ((-1 : ℂ) ^ k).im = 0 by norm_cast, zero_mul, sub_zero]
    have hsq1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    nlinarith [hsq1]
  · rintro rfl
    unfold LSeries
    rw [Complex.re_tsum (LSeriesSummable_of_abscissaOfAbsConv_lt_re hab)]
    have h1 : 1 ≤ (LSeries.term ↗(quadDivisorConv χ) 2 1).re := by
      simp [quadDivisorConv_one]
    have hsum0 := LSeriesSummable_of_abscissaOfAbsConv_lt_re hab
    have hle := (Complex.reCLM.summable hsum0).le_tsum 1 fun n _ => by
      rw [Complex.reCLM_apply]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hq := quadDivisorConv_im_zero_and_re_nonneg hχ2 n
        have hn2 : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
          rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
          push_cast
          ring
        rw [LSeries.term_of_ne_zero hn, hn2, div_eq_mul_inv, ← Complex.ofReal_inv,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_nonneg hq.2 (inv_nonneg.mpr (by positivity))
    exact h1.trans hle

end ConvolutionPositivity

section LandauTaylorBound

private lemma iteratedDeriv_sub_one_inv (k : ℕ) {z : ℂ} (hz : z ≠ 1) :
    iteratedDeriv k (fun w : ℂ => (w - 1)⁻¹) z =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * (z - 1) ^ (-(k + 1 : ℤ)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun w : ℂ => (w - 1)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ => (-1 : ℂ) ^ k * (k.factorial : ℂ) * (w - 1) ^ (-(k + 1 : ℤ)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨{w | w ≠ 1}, isOpen_ne.mem_nhds hz, fun w hw => ih hw⟩
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have hd : HasDerivAt
        (fun w : ℂ => (-1 : ℂ) ^ k * (k.factorial : ℂ) * (w - 1) ^ (-(k + 1 : ℤ)))
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) *
          ((-(k + 1 : ℤ) : ℂ) * (z - 1) ^ (-(k + 1 : ℤ) - 1))) z := by
      refine HasDerivAt.const_mul _ ?_
      convert (hasDerivAt_zpow (-(k + 1 : ℤ)) (z - 1) (Or.inl hsub1)).comp z
        ((hasDerivAt_id' z).sub_const 1) using 1
      · rfl
      · push_cast
        ring
    rw [hd.deriv, Nat.factorial_succ, pow_succ,
      show (-(k + 1 : ℤ) - 1) = -((k : ℤ) + 1 + 1) by omega]
    push_cast
    ring

private lemma norm_dslope_LFunction_prod_le_sphere {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    let F : ℂ → ℂ := fun w => DirichletCharacter.LFunctionTrivChar₁ 1 w * LFunction χ w
    ∀ z ∈ sphere (2 : ℂ) (3 / 2), ‖dslope F 1 z‖ ≤ 12168 * (N : ℝ) := by
  intro F z hz
  have hz_norm : ‖z - 2‖ = 3 / 2 := mem_sphere_iff_norm.mp hz
  have hre_abs : |z.re - 2| ≤ 3 / 2 := by
    calc |z.re - 2| = |(z - 2).re| := by simp
      _ ≤ ‖z - 2‖ := Complex.abs_re_le_norm (z - 2)
      _ = 3 / 2 := hz_norm
  have him_abs : |z.im| ≤ 3 / 2 := by
    calc |z.im| = |(z - 2).im| := by simp
      _ ≤ ‖z - 2‖ := Complex.abs_im_le_norm (z - 2)
      _ = 3 / 2 := hz_norm
  have hre_lo : 1 / 2 ≤ z.re := by linarith [(abs_le.mp hre_abs).1]
  have hz_le : ‖z‖ ≤ 7 / 2 := by
    have h := norm_add_le (z - 2) 2
    rw [sub_add_cancel, hz_norm, Complex.norm_ofNat] at h
    linarith
  have hz1_le : ‖z - 1‖ ≤ 5 / 2 := by
    have h := norm_add_le (z - 2) 1
    rw [show (z - 2) + 1 = z - 1 by ring, hz_norm, norm_one] at h
    linarith
  have hz1_ge : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
    calc (1 / 2 : ℝ) = 3 / 2 - 1 := by norm_num
      _ = ‖z - 2‖ - ‖(-1 : ℂ)‖ := by rw [hz_norm, norm_neg, norm_one]
      _ ≤ ‖(z - 2) - (-1 : ℂ)‖ := norm_sub_norm_le _ _
      _ = ‖z - 1‖ := by ring_nf
  have hz_ne1 : z ≠ 1 := fun h => by
    rw [h, sub_self, norm_zero] at hz1_ge
    linarith
  have htriv_bd : ‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ ≤ 21 := by
    have hre_pos : 0 < z.re := by linarith
    have h1 := norm_LFunctionTrivChar₁_le_of_re_pos 1 hre_pos
    have hdiv : ‖z‖ / z.re ≤ 7 := by
      calc ‖z‖ / z.re ≤ (7 / 2) / (1 / 2) := by gcongr
        _ = 7 := by norm_num
    nlinarith [norm_nonneg (z - 1)]
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast three_le_of_dirichletCharacter_ne_one hχ
  have hLχ_bd : ‖LFunction χ z‖ ≤ 288 * (N : ℝ) := by
    rcases le_or_gt z.re (5 / 2) with hre_hi | hre_gt
    · have hs := norm_LFunction_le_strip hχ (by linarith : 1 / 4 ≤ z.re) hre_hi
      have hX_le : Real.sqrt N * (|z.im| + 2) ≤ 4 * Real.sqrt N := by
        have hsqrt_nn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
        nlinarith [(abs_le.mp him_abs).2]
      have hX_ge : 1 ≤ Real.sqrt N * (|z.im| + 2) := by
        have : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
        nlinarith [abs_nonneg z.im]
      have hexp_le : max (1 - z.re) 0 ≤ 1 := by simp [max_le_iff]; linarith
      have hpow_le : (Real.sqrt N * (|z.im| + 2)) ^ max (1 - z.re) 0 ≤ 4 * Real.sqrt N :=
        (Real.rpow_le_rpow_of_exponent_le hX_ge hexp_le).trans (by
            rw [Real.rpow_one]
            exact hX_le)
      have hlog_le : Real.log ((N : ℝ) * (|z.im| + 2)) ≤ 4 * Real.sqrt N := by
        have harg : (N : ℝ) * (|z.im| + 2) ≤ (2 * Real.sqrt N) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          nlinarith [(abs_le.mp him_abs).2]
        have hpos_arg : 0 < (N : ℝ) * (|z.im| + 2) := by positivity
        calc Real.log ((N : ℝ) * (|z.im| + 2))
            ≤ Real.log ((2 * Real.sqrt N) ^ 2) := Real.log_le_log hpos_arg harg
          _ = 2 * Real.log (2 * Real.sqrt N) := by
            rw [Real.log_pow]
            norm_num
          _ ≤ 2 * (2 * Real.sqrt N - 1) :=
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) zero_le_two
          _ ≤ 4 * Real.sqrt N := by linarith
      have hsqrt_sq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
      have hmul_bd : (Real.sqrt N * (|z.im| + 2)) ^ max (1 - z.re) 0 *
          Real.log ((N : ℝ) * (|z.im| + 2)) ≤ 16 * (N : ℝ) := by
        calc _ ≤ (4 * Real.sqrt N) * (4 * Real.sqrt N) :=
              mul_le_mul hpow_le hlog_le (Real.log_nonneg (by nlinarith [abs_nonneg z.im]))
                (by positivity)
          _ = 16 * (Real.sqrt N * Real.sqrt N) := by ring
          _ = 16 * N := by rw [hsqrt_sq]
      nlinarith
    · have hbd := norm_LFunction_sub_one_le_of_re_ge_five_halves χ hre_gt.le
      have hnorm := norm_le_norm_add_norm_sub' (LFunction χ z) 1
      rw [norm_one] at hnorm
      linarith
  have hLχ1_bd : ‖LFunction χ 1‖ ≤ 36 * (N : ℝ) := by
    have hs := norm_LFunction_le_strip hχ (s := 1) (by norm_num) (by norm_num)
    simp only [Complex.one_re, Complex.one_im, abs_zero, zero_add, sub_self, max_self,
      Real.rpow_zero, mul_one] at hs
    have hlog : Real.log ((N : ℝ) * 2) ≤ 2 * N :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    nlinarith
  have hF1 : F 1 = LFunction χ 1 := by
    simp [F, DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
  rw [dslope_of_ne F hz_ne1, slope_def_field, hF1, norm_div]
  calc ‖F z - LFunction χ 1‖ / ‖z - 1‖
      ≤ (‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ * ‖LFunction χ z‖ + ‖LFunction χ 1‖) /
          (1 / 2) := by
        refine div_le_div₀ (by positivity) ?_ (by norm_num) hz1_ge
        exact (norm_sub_le _ _).trans (add_le_add (by simp [F]) le_rfl)
    _ ≤ (21 * (288 * N) + 36 * N) / (1 / 2) := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact add_le_add (mul_le_mul htriv_bd hLχ_bd (norm_nonneg _) (by norm_num)) hLχ1_bd
    _ = 12168 * N := by ring

private lemma landauLowerBound_tail_bound {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {M : ℝ} (hM_pos : 0 ≤ M) (hbd : ∀ z ∈ sphere (2 : ℂ) (3 / 2), ‖G z‖ ≤ M)
    {σ : ℝ} (hσ_lo : 3 / 4 ≤ σ) (hσ_hi : σ < 1) (K : ℕ) :
    let f : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k G 2 * ((σ : ℂ) - 2) ^ k
    ‖G σ - ∑ k ∈ Finset.range K, f k‖ ≤ 6 * M * (5 / 6 : ℝ) ^ K := by
  intro f
  have hCauchy : ∀ k : ℕ, ‖iteratedDeriv k G 2‖ ≤ k.factorial * M / (3 / 2 : ℝ) ^ k := fun k =>
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num)
      hG.diffContOnCl hbd
  have hterm_bd : ∀ k : ℕ, ‖f k‖ ≤ M * (5 / 6 : ℝ) ^ k := fun k => by
    have hsub : ‖((σ : ℂ) - 2) ^ k‖ ≤ (5 / 4 : ℝ) ^ k := by
      rw [norm_pow, show ((σ : ℂ) - 2) = ((σ - 2 : ℝ) : ℂ) by
          push_cast
          ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) k
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    calc ‖f k‖ = (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k G 2‖ * ‖((σ : ℂ) - 2) ^ k‖ := by
          simp [f, norm_inv]
      _ ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * M / (3 / 2 : ℝ) ^ k) * (5 / 4 : ℝ) ^ k := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hCauchy k) (by positivity))
            hsub (norm_nonneg _) (by positivity)
      _ = (k.factorial : ℝ)⁻¹ * k.factorial * (M * ((5 / 4 : ℝ) ^ k / (3 / 2 : ℝ) ^ k)) := by
          ring
      _ = M * ((5 / 4 : ℝ) ^ k / (3 / 2 : ℝ) ^ k) := by
          rw [inv_mul_cancel₀ hk_ne, one_mul]
      _ = M * ((5 / 4 : ℝ) / (3 / 2 : ℝ)) ^ k := by rw [← div_pow]
      _ = M * (5 / 6 : ℝ) ^ k := by norm_num
  have hhas : HasSum f (G σ) :=
    (Complex.hasSum_taylorSeries_of_entire hG 2 (σ : ℂ)).congr_fun fun k => by
      simp only [f, smul_eq_mul]; ring
  have htend : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f k) Filter.atTop (𝓝 (G σ)) :=
    hhas.tendsto_sum_nat
  have hev : ∀ᶠ N in Filter.atTop,
      ‖(∑ k ∈ Finset.range N, f k) - ∑ k ∈ Finset.range K, f k‖ ≤
        6 * M * (5 / 6 : ℝ) ^ K := by
    refine Filter.eventually_atTop.mpr ⟨K, fun N hNK => ?_⟩
    have hsub : (∑ k ∈ Finset.range N, f k) - ∑ k ∈ Finset.range K, f k =
        ∑ k ∈ Finset.Ico K N, f k := by
      rw [← Finset.sum_range_add_sum_Ico f hNK]
      ring
    rw [hsub]
    calc ‖∑ k ∈ Finset.Ico K N, f k‖ ≤ ∑ k ∈ Finset.Ico K N, ‖f k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico K N, M * (5 / 6 : ℝ) ^ k := Finset.sum_le_sum fun k _ => hterm_bd k
      _ = M * (5 / 6 : ℝ) ^ K * ∑ j ∈ Finset.range (N - K), (5 / 6 : ℝ) ^ j := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_add]
          ring
      _ ≤ M * (5 / 6 : ℝ) ^ K * 6 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (5 / 6 : ℝ) ≠ 1)]
          have hpow_nn : 0 ≤ (5 / 6 : ℝ) ^ (N - K) := by positivity
          calc ((5 / 6 : ℝ) ^ (N - K) - 1) / (5 / 6 - 1)
              = (1 - (5 / 6 : ℝ) ^ (N - K)) / (1 - 5 / 6) := by ring
            _ ≤ 1 / (1 - 5 / 6) := div_le_div_of_nonneg_right (by linarith) (by norm_num)
            _ = 6 := by norm_num
      _ = 6 * M * (5 / 6 : ℝ) ^ K := by ring
  exact le_of_tendsto (htend.sub tendsto_const_nhds).norm hev

private lemma re_taylor_term_dslope_LFunction_prod {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) (σ : ℝ) (k : ℕ) :
    let F : ℂ → ℂ := fun w => DirichletCharacter.LFunctionTrivChar₁ 1 w * LFunction χ w
    ((k.factorial : ℂ)⁻¹ * iteratedDeriv k (dslope F 1) 2 * ((σ : ℂ) - 2) ^ k).re =
      (k.factorial : ℝ)⁻¹ *
          ((-1 : ℝ) ^ k * (iteratedDeriv k (LSeries ↗(quadDivisorConv χ)) 2).re) *
        (2 - σ) ^ k - (LFunction χ 1).re * (2 - σ) ^ k := by
  intro F
  have hev : dslope F 1 =ᶠ[𝓝 (2 : ℂ)]
      (LSeries ↗(quadDivisorConv χ) - fun w : ℂ => LFunction χ 1 * (w - 1)⁻¹) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{w : ℂ | 1 < w.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num),
      fun w hw => by
        have hw1 : w ≠ 1 := ne_of_apply_ne Complex.re (by
          simp only [Complex.one_re]
          linarith [show (1 : ℝ) < w.re from hw])
        have hF1 : F 1 = LFunction χ 1 := by
          simp [F, DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
        dsimp only [F]
        rw [Pi.sub_apply, dslope_of_ne F hw1, slope_def_field, hF1]
        dsimp only [F]
        rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw1,
          DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hw1,
          Nat.primeFactors_one, Finset.prod_empty, one_mul, LSeries_quadDivisorConv_eq χ hw]
        field_simp [sub_ne_zero.mpr hw1]⟩
  have hab : LSeries.abscissaOfAbsConv ↗(quadDivisorConv χ) < (2 : ℂ).re := by
    rw [Complex.re_ofNat]
    exact (abscissaOfAbsConv_quadDivisorConv_le χ).trans_lt
      (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
  have ha_cd : ContDiffAt ℂ k (LSeries ↗(quadDivisorConv χ)) 2 :=
    ((LSeries_analyticOnNhd ↗(quadDivisorConv χ) 2 hab).contDiffAt).of_le le_top
  have hb_cd : ContDiffAt ℂ k (fun w : ℂ => LFunction χ 1 * (w - 1)⁻¹) 2 :=
    (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv
      (by norm_num))).contDiffAt.of_le le_top
  rw [hev.iteratedDeriv_eq, iteratedDeriv_sub ha_cd hb_cd, iteratedDeriv_const_mul_field,
    iteratedDeriv_sub_one_inv k (by norm_num)]
  have hpow2 : (2 - 1 : ℂ) ^ (-(k + 1 : ℤ)) = 1 := by norm_num
  have himL : (LFunction χ 1).im = 0 := by
    simpa using LFunction_real_im_eq_zero hχ hχ2 1
  have hσ2 : ((σ : ℂ) - 2) ^ k = (((-1 : ℝ) * (2 - σ) : ℝ) : ℂ) ^ k := by
    congr 1
    push_cast
    ring
  have him_a : (iteratedDeriv k (LSeries ↗(quadDivisorConv χ)) 2).im = 0 := by
    have hder := LSeries_iteratedDeriv k hab
    have hcon : (LSeries (LSeries.logMul^[k] ↗(quadDivisorConv χ)) 2).im = 0 := by
      have hab_k : LSeries.abscissaOfAbsConv (LSeries.logMul^[k] ↗(quadDivisorConv χ)) <
          (2 : ℂ).re := by rwa [LSeries.abscissaOfAbsConv_logPowMul]
      unfold LSeries
      rw [Complex.im_tsum (LSeriesSummable_of_abscissaOfAbsConv_lt_re hab_k)]
      have hterm_im : ∀ n : ℕ,
          (LSeries.term (LSeries.logMul^[k] ↗(quadDivisorConv χ)) 2 n).im = 0 :=
        fun n => (quadDivisorConv_logMul_term hχ2 k n).1
      simp only [hterm_im, tsum_zero]
    rw [hder, Complex.mul_im, show ((-1 : ℂ) ^ k).re = (-1 : ℝ) ^ k by norm_cast,
      show ((-1 : ℂ) ^ k).im = 0 by norm_cast, hcon, zero_mul, mul_zero, add_zero]
  set A : ℝ := (iteratedDeriv k (LSeries ↗(quadDivisorConv χ)) 2).re
  set B : ℝ := (LFunction χ 1).re
  have ha_eq : iteratedDeriv k (LSeries ↗(quadDivisorConv χ)) 2 = (A : ℂ) :=
    Complex.ext rfl him_a
  have hL_eq : LFunction χ 1 = (B : ℂ) := Complex.ext rfl himL
  have hz_eq : ((k.factorial : ℂ)⁻¹ *
        (iteratedDeriv k (LSeries ↗(quadDivisorConv χ)) 2 -
          LFunction χ 1 * ((-1 : ℂ) ^ k * (k.factorial : ℂ) * (2 - 1 : ℂ) ^ (-(k + 1 : ℤ)))) *
      ((σ : ℂ) - 2) ^ k) =
      (((k.factorial : ℝ)⁻¹ * (A - B * ((-1 : ℝ) ^ k * (k.factorial : ℝ))) *
        ((-1 : ℝ) * (2 - σ)) ^ k : ℝ) : ℂ) := by
    rw [ha_eq, hL_eq, hpow2, mul_one, hσ2]
    push_cast
    ring
  have hsq1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hk_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [hz_eq, Complex.ofReal_re, mul_pow, mul_sub, sub_mul]
  calc (k.factorial : ℝ)⁻¹ * A * ((-1 : ℝ) ^ k * (2 - σ) ^ k) -
        (k.factorial : ℝ)⁻¹ * (B * ((-1 : ℝ) ^ k * k.factorial)) * ((-1 : ℝ) ^ k * (2 - σ) ^ k)
      = (k.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ k * A) * (2 - σ) ^ k -
        B * ((k.factorial : ℝ)⁻¹ * k.factorial) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          (2 - σ) ^ k := by ring
    _ = (k.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ k * A) * (2 - σ) ^ k - B * (2 - σ) ^ k := by
        rw [inv_mul_cancel₀ hk_ne, mul_one, hsq1, mul_one]

private lemma re_dslope_LFunction_prod_le {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hL_pos : 0 < (LFunction χ σ).re) :
    let F : ℂ → ℂ := fun w => DirichletCharacter.LFunctionTrivChar₁ 1 w * LFunction χ w
    (dslope F 1 σ).re ≤ (LFunction χ 1).re / (1 - σ) := by
  intro F
  have hσ_ne1 : (σ : ℂ) ≠ 1 := ne_of_apply_ne Complex.re (by
    simp only [Complex.ofReal_re, Complex.one_re]
    linarith)
  have hF1 : F 1 = LFunction χ 1 := by
    simp [F, DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
  have hG_eq : dslope F 1 σ = riemannZeta σ * LFunction χ σ + LFunction χ 1 / (1 - (σ : ℂ)) := by
    rw [dslope_of_ne F hσ_ne1, slope_def_field, hF1]
    dsimp only [F]
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hσ_ne1,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hσ_ne1,
      Nat.primeFactors_one, Finset.prod_empty, one_mul]
    have h1 : (1 - (σ : ℂ)) = -((σ : ℂ) - 1) := by ring
    field_simp [sub_ne_zero.mpr hσ_ne1, h1]
    ring
  have hζ_neg : (riemannZeta (σ : ℂ)).re < 0 := riemannZeta_re_neg_of_mem_Ioo_zero_one hσ0 hσ1
  have hζ_im : (riemannZeta (σ : ℂ)).im = 0 := by
    have hc := riemannZeta_conj (σ : ℂ)
    rw [Complex.conj_ofReal] at hc
    exact Complex.conj_eq_iff_im.mp hc.symm
  have hL_im : (LFunction χ (σ : ℂ)).im = 0 := LFunction_real_im_eq_zero hχ hχ2 σ
  have hprod_neg : (riemannZeta (σ : ℂ) * LFunction χ (σ : ℂ)).re < 0 := by
    rw [Complex.mul_re, hζ_im, hL_im, mul_zero, sub_zero]
    exact mul_neg_of_neg_of_pos hζ_neg hL_pos
  have hdiv_re : (LFunction χ 1 / (1 - (σ : ℂ))).re = (LFunction χ 1).re / (1 - σ) := by
    rw [show (1 - (σ : ℂ)) = ((1 - σ : ℝ) : ℂ) by
        push_cast
        ring,
      div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]
  rw [hG_eq, Complex.add_re, hdiv_re]
  linarith

private lemma landauLowerBound_core {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {σ : ℝ} (hσ_lo : 3 / 4 ≤ σ) (hσ_hi : σ < 1)
    (hL_pos : 0 < (LFunction χ σ).re) {K : ℕ} (hK : 1 ≤ K) :
    1 - 6 * (12168 * (N : ℝ)) * (5 / 6 : ℝ) ^ K ≤
      (LFunction χ 1).re * (2 - σ) ^ K / (1 - σ) := by
  let F : ℂ → ℂ := fun w => DirichletCharacter.LFunctionTrivChar₁ 1 w * LFunction χ w
  let G : ℂ → ℂ := dslope F 1
  have hF_diff : Differentiable ℂ F := fun w =>
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1 w).mul
      (differentiableAt_LFunction χ w (.inr hχ))
  have hG_diff : Differentiable ℂ G := fun w =>
    (((hF_diff.differentiableOn.analyticOnNhd isOpen_univ w trivial).dslope 1)).differentiableAt
  have htail := landauLowerBound_tail_bound hG_diff (by positivity)
    (norm_dslope_LFunction_prod_le_sphere hχ) hσ_lo hσ_hi K
  let f : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k G 2 * ((σ : ℂ) - 2) ^ k
  have hre_tail : (∑ k ∈ Finset.range K, f k).re - 6 * (12168 * (N : ℝ)) * (5 / 6 : ℝ) ^ K ≤
      (G σ).re := by
    have h1 : (∑ k ∈ Finset.range K, f k).re - (G σ).re ≤ ‖G σ - ∑ k ∈ Finset.range K, f k‖ := by
      have : (∑ k ∈ Finset.range K, f k).re - (G σ).re =
          (-(G σ - ∑ k ∈ Finset.range K, f k)).re := by simp
      rw [this, ← norm_neg]
      exact (Complex.abs_re_le_norm _).trans' (le_abs_self _)
    linarith [htail]
  have hS_ge : 1 - (LFunction χ 1).re * ∑ k ∈ Finset.range K, (2 - σ) ^ k ≤
      (∑ k ∈ Finset.range K, f k).re := by
    rw [Complex.re_sum,
      Finset.sum_congr rfl fun k _ => re_taylor_term_dslope_LFunction_prod hχ hχ2 σ k,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hpos_sum : 1 ≤ ∑ k ∈ Finset.range K, (k.factorial : ℝ)⁻¹ *
        ((-1 : ℝ) ^ k * (iteratedDeriv k (LSeries ↗(quadDivisorConv χ)) 2).re) *
        (2 - σ) ^ k := by
      have h0_mem : 0 ∈ Finset.range K := Finset.mem_range.mpr hK
      have hnn : ∀ k ∈ Finset.range K, 0 ≤ (k.factorial : ℝ)⁻¹ *
          ((-1 : ℝ) ^ k * (iteratedDeriv k (LSeries ↗(quadDivisorConv χ)) 2).re) *
          (2 - σ) ^ k := fun k _ =>
        mul_nonneg (mul_nonneg (by positivity)
          (re_iteratedDeriv_LSeries_quadDivisorConv hχ2 k).1)
          (pow_nonneg (by linarith) k)
      have h0_ge : 1 ≤ ((0 : ℕ).factorial : ℝ)⁻¹ *
          ((-1 : ℝ) ^ 0 * (iteratedDeriv 0 (LSeries ↗(quadDivisorConv χ)) 2).re) *
          (2 - σ) ^ 0 := by
        simpa using (re_iteratedDeriv_LSeries_quadDivisorConv hχ2 0).2 rfl
      exact h0_ge.trans (Finset.single_le_sum hnn h0_mem)
    linarith
  have hG_lt : (G σ).re ≤ (LFunction χ 1).re / (1 - σ) :=
    re_dslope_LFunction_prod_le hχ hχ2 (by linarith) hσ_hi hL_pos
  have hgeom : (1 - σ)⁻¹ + ∑ k ∈ Finset.range K, (2 - σ) ^ k = (2 - σ) ^ K / (1 - σ) := by
    have h2σ_ne1 : 2 - σ ≠ 1 := by linarith
    rw [geom_sum_eq h2σ_ne1, show (2 - σ - 1 : ℝ) = 1 - σ by ring]
    field_simp [show 1 - σ ≠ 0 by linarith]
    ring
  have hcomb : 1 - 6 * (12168 * (N : ℝ)) * (5 / 6 : ℝ) ^ K ≤
      (LFunction χ 1).re * ((1 - σ)⁻¹ + ∑ k ∈ Finset.range K, (2 - σ) ^ k) := by
    rw [div_eq_mul_inv] at hG_lt
    linarith [hre_tail, hS_ge, hG_lt]
  rwa [hgeom, ← mul_div_assoc] at hcomb

end LandauTaylorBound

section MainLowerBounds

/-- **Landau's Effective Lower Bound on `L(1, χ).re`**: for any nontrivial real quadratic
character `χ : DirichletCharacter ℂ N` (`χ ≠ 1`, `χ ^ 2 = 1`), if `0 < β` and `LFunction χ σ ≠ 0`
for all `σ ∈ (1 - β, 1)`, then `(1 / 510 : ℝ) * min β (1 / Real.log N) ≤ (LFunction χ 1).re`. -/
theorem LFunction_apply_one_re_ge_of_no_real_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {β : ℝ} (hβ : 0 < β)
    (hno_zero : ∀ σ : ℝ, 1 - β < σ → σ < 1 → LFunction χ σ ≠ 0) :
    (1 / 510 : ℝ) * min β (1 / Real.log (N : ℝ)) ≤ (LFunction χ 1).re := by
  have hlogN : 1 < Real.log (N : ℝ) := one_lt_log_of_ne_one hχ
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast three_le_of_dirichletCharacter_ne_one hχ
  set K : ℕ := Nat.ceil (84 * Real.log (N : ℝ))
  have hK84 : (84 : ℝ) * Real.log (N : ℝ) ≤ K := Nat.le_ceil _
  have hK_ge : 84 ≤ K := by
    have : (84 : ℝ) ≤ K := (by linarith : (84 : ℝ) ≤ 84 * Real.log (N : ℝ)).trans hK84
    exact_mod_cast this
  have hK_le : (K : ℝ) ≤ 85 * Real.log (N : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 84 * Real.log (N : ℝ))
    linarith
  have hK_pow : 24 * (12168 * (N : ℝ)) ≤ (6 / 5 : ℝ) ^ K := by
    have hlog65 : (1 / 6 : ℝ) ≤ Real.log (6 / 5) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6)
      rw [show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hlog_bd : Real.log (24 * (12168 * (N : ℝ))) ≤ 13 * Real.log (N : ℝ) := by
      have hlog292 : Real.log 292032 ≤ 12 * Real.log (N : ℝ) := by
        have h1 := (Real.log_le_log (by norm_num) (by norm_num : (292032 : ℝ) ≤ 3 ^ 12)).trans_eq
          (Real.log_pow 3 12)
        have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hN3)
          (by norm_num : (0 : ℝ) ≤ 12)
        norm_cast at h1
        linarith
      rw [show (24 * (12168 * (N : ℝ)) : ℝ) = 292032 * N by ring,
        Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hmul_le : Real.log (24 * (12168 * (N : ℝ))) ≤ (K : ℝ) * Real.log (6 / 5) := by
      calc Real.log (24 * (12168 * (N : ℝ))) ≤ 13 * Real.log (N : ℝ) := hlog_bd
        _ ≤ 14 * Real.log (N : ℝ) := by linarith
        _ = (84 * Real.log (N : ℝ)) * (1 / 6) := by ring
        _ ≤ (K : ℝ) * Real.log (6 / 5) :=
            mul_le_mul hK84 hlog65 (by norm_num) (by positivity)
    calc 24 * (12168 * (N : ℝ)) = Real.exp (Real.log (24 * (12168 * (N : ℝ)))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((K : ℝ) * Real.log (6 / 5)) := Real.exp_le_exp.mpr hmul_le
      _ = (6 / 5 : ℝ) ^ K := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  have htail_half : 6 * (12168 * (N : ℝ)) * (5 / 6 : ℝ) ^ K ≤ 1 / 2 := by
    have h56 : (5 / 6 : ℝ) ^ K ≤ 1 / (24 * (12168 * (N : ℝ))) := by
      rw [show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num, inv_pow, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hK_pow
    calc 6 * (12168 * (N : ℝ)) * (5 / 6 : ℝ) ^ K
        ≤ 6 * (12168 * (N : ℝ)) * (1 / (24 * (12168 * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left h56 (by positivity)
      _ = 1 / 4 := by
          field_simp [show (N : ℝ) ≠ 0 by positivity]
          norm_num
      _ ≤ 1 / 2 := by norm_num
  set del : ℝ := min (β / 2) (1 / (K : ℝ))
  have hdel_pos : 0 < del := lt_min (by positivity) (by positivity)
  have hdel_le_K : del ≤ 1 / (K : ℝ) := min_le_right _ _
  have hdel_le_84 : del ≤ 1 / 84 := hdel_le_K.trans
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hK_ge))
  set σ : ℝ := 1 - del
  have hσ_lo : 3 / 4 ≤ σ := by dsimp [σ]; linarith
  have hσ_hi : σ < 1 := by dsimp [σ]; linarith
  have hdel_le_β : del ≤ β / 2 := min_le_left _ _
  have hL_pos : 0 < (LFunction χ σ).re := LFunction_real_re_pos_of_no_zero hχ hχ2 (a := σ)
    (by linarith : σ ≤ 1)
    (fun s hs_ge hs_lt => hno_zero s (by dsimp [σ] at hs_ge; linarith) hs_lt) σ le_rfl hσ_hi.le
  have hcore := landauLowerBound_core hχ hχ2 hσ_lo hσ_hi hL_pos (by omega : 1 ≤ K)
  have hpow_le : (2 - σ) ^ K ≤ 3 := by
    have h1d : 2 - σ = 1 + del := by dsimp [σ]; ring
    have hKdel : (K : ℝ) * del ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hdel_le_K (by positivity : (0 : ℝ) ≤ K)
      rw [mul_one_div_cancel (by positivity)] at h
      exact h
    calc (2 - σ) ^ K = (1 + del) ^ K := by rw [h1d]
      _ ≤ (Real.exp del) ^ K :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp del]) K
      _ = Real.exp ((K : ℝ) * del) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hKdel
      _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hL1_nn : 0 ≤ (LFunction χ 1).re := (LFunction_apply_one_re_pos hχ hχ2).le
  have hhalf_le : 1 / 2 ≤ (LFunction χ 1).re * 3 / del := by
    calc (1 / 2 : ℝ) ≤ 1 - 6 * (12168 * (N : ℝ)) * (5 / 6 : ℝ) ^ K := by linarith
      _ ≤ (LFunction χ 1).re * (2 - σ) ^ K / (1 - σ) := hcore
      _ = (LFunction χ 1).re * (2 - σ) ^ K / del := by
        dsimp [σ]
        ring_nf
      _ ≤ (LFunction χ 1).re * 3 / del :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hL1_nn) hdel_pos.le
  have hdel_le_L : del / 6 ≤ (LFunction χ 1).re := by
    rw [le_div_iff₀ hdel_pos] at hhalf_le
    linarith
  have hmin : (1 / 510 : ℝ) * min β (1 / Real.log (N : ℝ)) ≤ del / 6 := by
    have hmr : (1 / 510 : ℝ) * min β (1 / Real.log (N : ℝ)) * 6 ≤
        1 / (85 * Real.log (N : ℝ)) := by
      rw [show 1 / (85 * Real.log (N : ℝ)) =
          (1 / 510 : ℝ) * (1 / Real.log (N : ℝ)) * 6 by ring]
      linarith [min_le_right β (1 / Real.log (N : ℝ))]
    have hK_inv : (1 : ℝ) / (85 * Real.log (N : ℝ)) ≤ 1 / (K : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hK_le
    refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (le_min ?_ (hmr.trans hK_inv))
    linarith [min_le_left β (1 / Real.log (N : ℝ))]
  exact hmin.trans hdel_le_L

/-- **Norm form of Landau's Effective `L(1, χ)` Lower Bound**. -/
theorem norm_LFunction_one_ge_of_no_real_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {β : ℝ} (hβ : 0 < β)
    (hno_zero : ∀ σ : ℝ, 1 - β < σ → σ < 1 → LFunction χ σ ≠ 0) :
    (1 / 510 : ℝ) * min β (1 / Real.log (N : ℝ)) ≤ ‖LFunction χ 1‖ :=
  (LFunction_apply_one_re_ge_of_no_real_zero hχ hχ2 hβ hno_zero).trans
    ((Complex.abs_re_le_norm (LFunction χ 1)).trans' (le_abs_self _))

/-- **Effective `L(1, χ)` Lower Bound when no exceptional zero exists**: if `χ ≠ 1`, `χ ^ 2 = 1`,
and `LFunction χ σ ≠ 0` on `(1 - (1 / 3000000) / Real.log N, 1)`, then
`(1 / 1530000000 : ℝ) / Real.log N ≤ ‖LFunction χ 1‖`. -/
theorem norm_LFunction_one_ge_of_no_exceptional_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    (hno_zero : ∀ σ : ℝ, 1 - (1 / 3000000 : ℝ) / Real.log (N : ℝ) < σ → σ < 1 →
      LFunction χ σ ≠ 0) :
    (1 / 1530000000 : ℝ) / Real.log (N : ℝ) ≤ ‖LFunction χ 1‖ := by
  have hlogN : 1 < Real.log (N : ℝ) := one_lt_log_of_ne_one hχ
  set β : ℝ := (1 / 3000000 : ℝ) / Real.log (N : ℝ)
  have hβ : 0 < β := by positivity
  have hmin : min β (1 / Real.log (N : ℝ)) = β :=
    min_eq_left (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hbd := norm_LFunction_one_ge_of_no_real_zero hχ hχ2 hβ hno_zero
  rw [hmin] at hbd
  simpa only [β, show (1 / 510 : ℝ) * ((1 / 3000000 : ℝ) / Real.log (N : ℝ)) =
    (1 / 1530000000 : ℝ) / Real.log (N : ℝ) by ring] using hbd

/-- **Landau–Page Two-Primitive-Quadratic-Characters Lower Bound**: for any two distinct
nontrivial primitive quadratic characters `χ₁ mod q₁` and `χ₂ mod q₂`,
`(1 / 3060000000 : ℝ) / Real.log (q₁ * q₂) ≤ max ‖LFunction χ₁ 1‖ ‖LFunction χ₂ 1‖`. -/
theorem max_norm_LFunction_one_ge_of_isPrimitive {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive)
    (hq₁ : χ₁ ^ 2 = 1) (hq₂ : χ₂ ^ 2 = 1) (hne₁ : χ₁ ≠ 1) (hne₂ : χ₂ ≠ 1)
    (hdiff : (⟨q₁, χ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, χ₂⟩) :
    (1 / 3060000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) ≤
      max ‖LFunction χ₁ 1‖ ‖LFunction χ₂ 1‖ := by
  have hlog₁ : 1 < Real.log (q₁ : ℝ) := one_lt_log_of_ne_one hne₁
  have hlog₂ : 1 < Real.log (q₂ : ℝ) := one_lt_log_of_ne_one hne₂
  have hq₁_gt1 : (1 : ℝ) < q₁ := by
    exact_mod_cast (by
        have := three_le_of_dirichletCharacter_ne_one hne₁
        omega : 1 < q₁)
  have hq₂_gt1 : (1 : ℝ) < q₂ := by
    exact_mod_cast (by
        have := three_le_of_dirichletCharacter_ne_one hne₂
        omega : 1 < q₂)
  set c : ℝ := (1 / 3000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂)
  have hlog_prod : Real.log (q₁ : ℝ) < Real.log ((q₁ : ℝ) * q₂) ∧
      Real.log (q₂ : ℝ) < Real.log ((q₁ : ℝ) * q₂) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    exact ⟨lt_add_of_pos_right _ (Real.log_pos hq₂_gt1),
      lt_add_of_pos_left _ (Real.log_pos hq₁_gt1)⟩
  have hc_pos : 0 < c := div_pos (by norm_num) (by linarith [hlog_prod.1])
  by_cases h1 : ∀ σ : ℝ, 1 - c < σ → σ < 1 → LFunction χ₁ σ ≠ 0
  · have hmin : min c (1 / Real.log (q₁ : ℝ)) = c := min_eq_left (by
      calc c ≤ (1 / 3000000 : ℝ) / Real.log (q₁ : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog_prod.1.le
        _ ≤ 1 / Real.log (q₁ : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by linarith))
    have hbd := norm_LFunction_one_ge_of_no_real_zero hne₁ hq₁ hc_pos h1
    rw [hmin] at hbd
    have hle : (1 / 3060000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) ≤ (1 / 510 : ℝ) * c := by
      have hpos : 0 < Real.log ((q₁ : ℝ) * q₂) := by linarith [hlog_prod.1]
      rw [show (1 / 510 : ℝ) * c = (1 / 1530000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) by
        dsimp [c]; ring]
      exact div_le_div_of_nonneg_right (by norm_num) hpos.le
    exact (hle.trans hbd).trans (le_max_left _ _)
  · push Not at h1
    obtain ⟨β₁, hβ₁_gt, hβ₁_lt, hz₁⟩ := h1
    have h2 : ∀ σ : ℝ, 1 - c < σ → σ < 1 → LFunction χ₂ σ ≠ 0 := fun β₂ hβ₂_gt hβ₂_lt hz₂ => by
      have hcontra := two_primitive_quad_exceptional_zero_free hp₁ hp₂ hq₁ hq₂ hne₁ hne₂ hdiff
        hz₁ hz₂
      have : 1 - c ≤ min β₁ β₂ := le_min hβ₁_gt.le hβ₂_gt.le
      dsimp [c] at this
      linarith
    have hmin : min c (1 / Real.log (q₂ : ℝ)) = c := min_eq_left (by
      calc c ≤ (1 / 3000000 : ℝ) / Real.log (q₂ : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog_prod.2.le
        _ ≤ 1 / Real.log (q₂ : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by linarith))
    have hbd := norm_LFunction_one_ge_of_no_real_zero hne₂ hq₂ hc_pos h2
    rw [hmin] at hbd
    have hle : (1 / 3060000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) ≤ (1 / 510 : ℝ) * c := by
      have hpos : 0 < Real.log ((q₁ : ℝ) * q₂) := by linarith [hlog_prod.2]
      rw [show (1 / 510 : ℝ) * c = (1 / 1530000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) by
        dsimp [c]; ring]
      exact div_le_div_of_nonneg_right (by norm_num) hpos.le
    exact (hle.trans hbd).trans (le_max_right _ _)

end MainLowerBounds

/-! ### Non-vacuity check with `ZMod.χ₄` -/

private example :
    let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    χ₄ ≠ 1 ∧ χ₄ ^ 2 = 1 ∧ 0 < (LFunction χ₄ 1).re := by
  let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hne : χ₄ ≠ 1 := by
    intro h1
    have hval := congrArg (fun (f : DirichletCharacter ℂ 4) => f (3 : ZMod 4)) h1
    have hu : IsUnit (3 : ZMod 4) := by decide
    simp [χ₄, ZMod.χ₄, MulChar.one_apply hu] at hval
    norm_num at hval
  have hsq : χ₄ ^ 2 = 1 := by
    refine MulChar.ext fun a => ?_
    have ha_cases : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = 3 := by
      revert a
      decide
    simp only [MulChar.pow_apply' χ₄ two_ne_zero, MulChar.one_apply a.isUnit]
    rcases ha_cases with ha1 | ha3
    · rw [ha1]
      dsimp [χ₄]
      rw [MulChar.ringHomComp_apply]
      norm_num [show ZMod.χ₄ (1 : ZMod 4) = 1 by decide]
    · rw [ha3]
      dsimp [χ₄]
      rw [MulChar.ringHomComp_apply]
      norm_num [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]
  exact ⟨hne, hsq, LFunction_apply_one_re_pos hne hsq⟩

end Cslib.ForMathlib.NumberTheory.DirichletL
