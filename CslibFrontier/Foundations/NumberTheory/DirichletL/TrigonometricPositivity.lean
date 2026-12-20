/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trigonometric Positivity for Dirichlet `L`-Functions and Stechkin Complex-Pole Bounds

This module establishes the von Mangoldt Dirichlet series identity for the negative logarithmic
derivative `-deriv (LFunction χ) s / LFunction χ s` on `1 < s.re`, general nonnegative
cosine-polynomial positivity inequalities for both `-Re(L'/L(σ + i k t, χ ^ k))` and
`log ‖L(σ + i k t, χ ^ k)‖` (generalizing the classical `3-4-1` inequality and the unsmoothed
Dirichlet-series trigonometric positivity used in `[Kadiri2005LFunctions]`, §1, p. 2 and
§3.4, eq. (3.34), p. 6), and Stechkin's complex-pole positivity and difference inequalities
(`[Kadiri2012]`, §2.2, Lemma 2.1, eqs. (2.15)–(2.16), p. 8; `[Kadiri2005LFunctions]`, §1, p. 2).

## Main definitions

* `Cslib.ForMathlib.NumberTheory.DirichletL.stechkinDualRe`: Stechkin's shifted real part
  `(1 + Real.sqrt (1 + 4 * σ ^ 2)) / 2` (`[Kadiri2012]`, eq. (2.2), p. 4).
* `Cslib.ForMathlib.NumberTheory.DirichletL.stechkinPairedRe`: paired zero-term real part
  `((s - z)⁻¹ + (s - (1 - starRingEnd ℂ z))⁻¹).re` (`[Kadiri2012]`, p. 5).

## Main results

* `Cslib.ForMathlib.NumberTheory.DirichletL.neg_logDeriv_LFunction_eq_LSeries`:
  `-deriv (LFunction χ) s / LFunction χ s = LSeries (↗χ * ↗Λ) s` for `1 < s.re`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.re_sum_neg_logDeriv_LFunction_nonneg`:
  `0 ≤ ∑ k ∈ S, a k * (-deriv (LFunction (χ ^ k)) (σ + (k * t : ℝ) * I) / ...).re` whenever
  `∀ θ : ℝ, 0 ≤ ∑ k ∈ S, a k * Real.cos (k * θ)` and `1 < σ`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.sum_mul_log_norm_LFunction_nonneg` and
  `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_three_four_one`:
  general cosine-polynomial positivity for `log ‖LFunction (χ ^ k) ...‖` and the `3-4-1`
  inequality `1 ≤ ‖LFunction 1 σ‖ ^ 3 * ‖LFunction χ (σ + t * I)‖ ^ 4 * ‖LFunction (χ ^ 2) ...‖`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.re_sum_neg_logDeriv_LFunction_three_four_one`,
  `Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_one_add_char_nonneg`, and
  `Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_two_quad_nonneg`:
  the `3-4-1`, `(1 + χ)`, and `(1 + χ₁)(1 + χ₂)` logarithmic-derivative positivity inequalities.
* `Cslib.ForMathlib.NumberTheory.DirichletL.re_inv_sub_pos`,
  `Cslib.ForMathlib.NumberTheory.DirichletL.stechkin_single_pole_re_nonneg`,
  `Cslib.ForMathlib.NumberTheory.DirichletL.stechkin_paired_pole_re_nonneg`, and
  `Cslib.ForMathlib.NumberTheory.DirichletL.stechkin_conj_pole_re_nonneg`:
  Stechkin's complex-pole positivity and difference bounds (`[Kadiri2012]`, Lemma 2.1,
  eqs. (2.15)–(2.16), p. 8).
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.ForMathlib.NumberTheory.DirichletL

open Complex Finset
open ArithmeticFunction hiding log
open DirichletCharacter (LFunction)
open scoped BigOperators ComplexConjugate

/-! ### Logarithmic derivative and Dirichlet-series trigonometric positivity -/

section TrigonometricPositivity

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

/-- For `1 < s.re`, `-deriv (LFunction χ) s / LFunction χ s` equals the Dirichlet series of
`n ↦ χ (n : ZMod N) * Λ n`. -/
theorem neg_logDeriv_LFunction_eq_LSeries (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    -deriv (LFunction χ) s / LFunction χ s = LSeries (↗χ * ↗Λ) s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

omit [NeZero N] in
private lemma dirichletChar_pow_apply_of_isUnit (χ : DirichletCharacter ℂ N) {n : ℕ}
    (hn : IsUnit (n : ZMod N)) (k : ℕ) : (χ ^ k) (n : ZMod N) = χ (n : ZMod N) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [MulChar.one_apply hn]
  · simp [χ.pow_apply' hk]

omit [NeZero N] in
private lemma dirichletChar_pow_apply_of_not_isUnit (χ : DirichletCharacter ℂ N) {n : ℕ}
    (hn : ¬ IsUnit (n : ZMod N)) (k : ℕ) : (χ ^ k) (n : ZMod N) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [MulChar.map_nonunit _ hn]
  · simp [χ.pow_apply' hk, MulChar.map_nonunit _ hn, zero_pow hk]

omit [NeZero N] in
private lemma unit_char_mul_cpow_re_eq_cos (χ : DirichletCharacter ℂ N) {n : ℕ}
    (hn : IsUnit (n : ZMod N)) (hn_pos : 0 < n) {σ t : ℝ} (k : ℕ) :
    let w : ℂ := χ (n : ZMod N) * (n : ℂ) ^ (-(t : ℂ) * I)
    ((χ ^ k) (n : ZMod N) * (n : ℂ) ^ (-((σ : ℂ) + ((k * t : ℝ) : ℂ) * I))).re =
      (n : ℝ) ^ (-σ) * Real.cos (k * w.arg) := by
  intro w
  have hw_norm : ‖w‖ = 1 := by
    have h1 : ‖χ (n : ZMod N)‖ = 1 := by
      simpa only [IsUnit.unit_spec] using χ.unit_norm_eq_one hn.unit
    have h2 : ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn_pos)]
      simp
    simp only [w, norm_mul, h1, h2, mul_one]
  have hw_exp : Complex.exp ((w.arg : ℂ) * I) = w := by
    simpa only [hw_norm, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I w
  have hw_pow : w ^ k = Complex.exp (((k * w.arg : ℝ) : ℂ) * I) := by
    calc w ^ k
        = (Complex.exp ((w.arg : ℂ) * I)) ^ k := by rw [hw_exp]
      _ = Complex.exp ((k : ℂ) * ((w.arg : ℂ) * I)) := (Complex.exp_natCast_mul _ _).symm
      _ = Complex.exp (((k * w.arg : ℝ) : ℂ) * I) := by
        push_cast
        ring_nf
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hpow_split : (n : ℂ) ^ (-((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * I)) ^ k := by
    have hadd : -((σ : ℂ) + ((k * t : ℝ) : ℂ) * I) = (-σ : ℂ) + (k : ℂ) * (-(t : ℂ) * I) := by
      push_cast
      ring
    rw [hadd, Complex.cpow_add _ _ hn_ne, ← Complex.ofReal_natCast,
      Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg,
      ← Complex.cpow_nat_mul]
  have hprod : (χ ^ k) (n : ZMod N) * (n : ℂ) ^ (-((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (((k * w.arg : ℝ) : ℂ) * I) := by
    rw [dirichletChar_pow_apply_of_isUnit χ hn k, hpow_split, ← mul_assoc, mul_comm (χ _ ^ k),
      mul_assoc, ← mul_pow]
    change (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * w ^ k = _
    rw [hw_pow]
  rw [hprod, Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]

private lemma re_tsum_sum_cos_poly_nonneg {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (χ : DirichletCharacter ℂ N) {σ t : ℝ} {S : Finset ℕ} {a : ℕ → ℝ}
    (hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ S, a k * Real.cos (k * θ))
    (hsum : ∀ k ∈ S,
      Summable (fun n : ℕ => LSeries.term (fun m => (χ ^ k) (m : ZMod N) * (f m : ℂ))
        ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I) n)) :
    0 ≤ ∑ k ∈ S, a k *
      (∑' n : ℕ, LSeries.term (fun m => (χ ^ k) (m : ZMod N) * (f m : ℂ))
        ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I) n).re := by
  have hre_sum : ∀ k ∈ S,
      Summable (fun n : ℕ => a k * (LSeries.term (fun m => (χ ^ k) (m : ZMod N) * (f m : ℂ))
        ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I) n).re) :=
    fun k hk => (Complex.reCLM.summable (hsum k hk)).mul_left (a k)
  have hterm_eq : ∀ k ∈ S,
      a k * (∑' n : ℕ, LSeries.term (fun m => (χ ^ k) (m : ZMod N) * (f m : ℂ))
        ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I) n).re =
      ∑' n : ℕ, a k * (LSeries.term (fun m => (χ ^ k) (m : ZMod N) * (f m : ℂ))
        ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I) n).re := fun k hk => by
    rw [Complex.re_tsum (hsum k hk), tsum_mul_left]
  rw [Finset.sum_congr rfl hterm_eq, ← Summable.tsum_finsetSum hre_sum]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  by_cases hunit : IsUnit (n : ZMod N)
  · set w : ℂ := χ (n : ZMod N) * (n : ℂ) ^ (-(t : ℂ) * I)
    have hcoeff : ∀ k : ℕ,
        a k * (LSeries.term (fun m => (χ ^ k) (m : ZMod N) * (f m : ℂ))
          ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I) n).re =
        (f n * (n : ℝ) ^ (-σ)) * (a k * Real.cos (k * w.arg)) := by
      intro k
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
        show ((χ ^ k) (n : ZMod N) * (f n : ℂ)) *
          (n : ℂ) ^ (-((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)) =
          (f n : ℂ) * ((χ ^ k) (n : ZMod N) * (n : ℂ) ^ (-((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)))
          by ring,
        Complex.re_ofReal_mul, unit_char_mul_cpow_re_eq_cos χ hunit (Nat.pos_of_ne_zero hn) k]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hcoeff k), ← Finset.mul_sum]
    exact mul_nonneg (mul_nonneg (hf_nn n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (hP w.arg)
  · refine Finset.sum_nonneg fun k _ => ?_
    simp [LSeries.term_of_ne_zero hn, dirichletChar_pow_apply_of_not_isUnit χ hunit k]

omit [NeZero N] in
private lemma summable_term_char_mul_vonMangoldt_div_log (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    Summable (LSeries.term (fun m => χ (m : ZMod N) * ((Λ m / Real.log m : ℝ) : ℂ))
      ((σ : ℂ) + (t : ℂ) * I)) := by
  have hs : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
  have hvm := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n => 2 * ‖LSeries.term (↗χ * ↗Λ) ((σ : ℂ) + (t : ℂ) * I) n‖)
    (hvm.norm.mul_left 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn0 : n ≠ 0 := by omega
  have hlog1 : 1 / 2 ≤ Real.log n := by
    have := Real.log_two_gt_d9
    linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ n by exact_mod_cast hn)]
  rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, Pi.mul_apply, norm_div, norm_div,
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.log_nonneg (by
      exact_mod_cast (by omega : 1 ≤ n)))),
    abs_of_nonneg vonMangoldt_nonneg]
  have hdiv_le : Λ n / Real.log n ≤ 2 * Λ n := by
    have h1 : (Real.log n)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    rw [div_eq_mul_inv]
    nlinarith [vonMangoldt_nonneg (n := n)]
  have hmul : ‖χ (n : ZMod N)‖ * (Λ n / Real.log n) ≤ 2 * (‖χ (n : ZMod N)‖ * Λ n) := by
    calc ‖χ (n : ZMod N)‖ * (Λ n / Real.log n)
        ≤ ‖χ (n : ZMod N)‖ * (2 * Λ n) := mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
      _ = 2 * (‖χ (n : ZMod N)‖ * Λ n) := by ring
  calc ‖χ (n : ZMod N)‖ * (Λ n / Real.log n) / ‖(n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (2 * (‖χ (n : ZMod N)‖ * Λ n)) / ‖(n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ :=
        div_le_div_of_nonneg_right hmul (norm_nonneg _)
    _ = 2 * (‖χ (n : ZMod N)‖ * Λ n / ‖(n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖) := by ring

/-- **General Cosine-Polynomial Positivity for `-Re(L'/L)`** (`[Kadiri2005LFunctions]`, §1, p. 2
and §3.4, eq. (3.34), p. 6, unsmoothed): for `1 < σ`, `t : ℝ`, and any trigonometric cosine
polynomial `θ ↦ ∑ k ∈ S, a k * cos (k * θ)` that is everywhere nonnegative on `ℝ`,
`0 ≤ ∑ k ∈ S, a k * (-deriv (LFunction (χ ^ k)) (σ + k * t * I) / LFunction (χ ^ k) ...).re`. -/
theorem re_sum_neg_logDeriv_LFunction_nonneg (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) {S : Finset ℕ} {a : ℕ → ℝ}
    (hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ S, a k * Real.cos (k * θ)) :
    0 ≤ ∑ k ∈ S, a k *
      (-deriv (LFunction (χ ^ k)) ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I) /
        LFunction (χ ^ k) ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)).re := by
  have hpos := re_tsum_sum_cos_poly_nonneg (t := t) (fun n => vonMangoldt_nonneg (n := n)) χ hP
    (fun k _ => DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ k) (by simpa using hσ))
  refine le_trans hpos (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  have hre : 1 < ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I).re := by simpa using hσ
  rw [neg_logDeriv_LFunction_eq_LSeries (χ ^ k) hre]
  rfl

/-- **General Cosine-Polynomial Positivity for `log ‖L(s, χ)‖`**: for `1 < σ`, `t : ℝ`, and any
everywhere nonnegative cosine polynomial `θ ↦ ∑ k ∈ S, a k * cos (k * θ)`,
`0 ≤ ∑ k ∈ S, a k * Real.log ‖LFunction (χ ^ k) (σ + k * t * I)‖`. -/
theorem sum_mul_log_norm_LFunction_nonneg (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) {S : Finset ℕ} {a : ℕ → ℝ}
    (hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ S, a k * Real.cos (k * θ)) :
    0 ≤ ∑ k ∈ S, a k *
      Real.log ‖LFunction (χ ^ k) ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)‖ := by
  have hpos := re_tsum_sum_cos_poly_nonneg
    (fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact div_nonneg (vonMangoldt_nonneg (n := n))
          (Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero hn))))
    χ hP (fun k _ => summable_term_char_mul_vonMangoldt_div_log (χ ^ k) hσ (k * t))
  refine le_trans hpos (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  have hre : 1 < ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I).re := by simpa using hσ
  have hexp := DirichletCharacter.LSeries_eq_exp_LSeries (χ ^ k) hre
  rw [← DirichletCharacter.LFunction_eq_LSeries (χ ^ k) hre] at hexp
  have hnorm : ‖LFunction (χ ^ k) ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)‖ =
      Real.exp (LSeries (fun n => (χ ^ k) (n : ZMod N) * Λ n / Real.log n)
        ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)).re := by
    rw [← hexp, Complex.norm_exp]
  rw [hnorm, Real.log_exp]
  congr 2
  unfold LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · simp [LSeries.term_of_ne_zero hn, mul_div_assoc]

private lemma three_four_one_cos_nonneg (θ : ℝ) :
    0 ≤ (3 : ℝ) * Real.cos ((0 : ℕ) * θ) + 4 * Real.cos ((1 : ℕ) * θ) +
      1 * Real.cos ((2 : ℕ) * θ) := by
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (1 + Real.cos θ)]

/-- **Classical `3-4-1` Norm Inequality for `DirichletCharacter.LFunction`**: for `1 < σ` and
`t : ℝ`,
`1 ≤ ‖LFunction 1 σ‖ ^ 3 * ‖LFunction χ (σ + t * I)‖ ^ 4 * ‖LFunction (χ ^ 2) (σ + 2 * t * I)‖`. -/
theorem norm_LFunction_three_four_one (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖LFunction (1 : DirichletCharacter ℂ N) σ‖ ^ 3 *
      ‖LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
      ‖LFunction (χ ^ 2) ((σ : ℂ) + (2 * t : ℝ) * I)‖ := by
  let a : ℕ → ℝ := fun k => match k with | 0 => 3 | 1 => 4 | 2 => 1 | _ => 0
  have hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ ({0, 1, 2} : Finset ℕ), a k * Real.cos (k * θ) := fun θ => by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
      OfNat.zero_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, OfNat.one_ne_ofNat,
      a]
    linarith [three_four_one_cos_nonneg θ]
  have hlog := sum_mul_log_norm_LFunction_nonneg χ hσ t hP
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
    OfNat.zero_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, OfNat.one_ne_ofNat,
    pow_zero, pow_one, Nat.cast_zero, zero_mul, Complex.ofReal_zero, add_zero, Nat.cast_one,
    one_mul, Nat.cast_ofNat, a] at hlog
  have hnz0 : ‖LFunction (1 : DirichletCharacter ℂ N) σ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1
      (.inr (ne_of_apply_ne Complex.re (by simpa using hσ.ne'))) (by simpa using hσ.le))
  have hnz1 : ‖LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (.inr (ne_of_apply_ne Complex.re (by simpa using hσ.ne'))) (by simpa using hσ.le))
  have hnz2 : ‖LFunction (χ ^ 2) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ 2)
      (.inr (ne_of_apply_ne Complex.re (by simpa using hσ.ne'))) (by simpa using hσ.le))
  have hprod_pos : 0 < ‖LFunction (1 : DirichletCharacter ℂ N) σ‖ ^ 3 *
      ‖LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
      ‖LFunction (χ ^ 2) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖ := by
    positivity [norm_pos_iff.mpr hnz0, norm_pos_iff.mpr hnz1, norm_pos_iff.mpr hnz2]
  rw [← Real.log_nonneg_iff hprod_pos]
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero 3 hnz0) (pow_ne_zero 4 hnz1)) hnz2,
    Real.log_mul (pow_ne_zero 3 hnz0) (pow_ne_zero 4 hnz1),
    Real.log_pow, Real.log_pow]
  simp only [Nat.cast_ofNat]
  linarith

/-- **Classical `3-4-1` Inequality for `-Re(L'/L)`**: for `1 < σ` and `t : ℝ`,
`0 ≤ 3 * (-L'/L(σ, 1)).re + 4 * (-L'/L(σ + t*I, χ)).re + (-L'/L(σ + 2*t*I, χ^2)).re`. -/
theorem re_sum_neg_logDeriv_LFunction_three_four_one (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
          LFunction (1 : DirichletCharacter ℂ N) σ).re +
        4 * (-deriv (LFunction χ) ((σ : ℂ) + (t : ℂ) * I) /
          LFunction χ ((σ : ℂ) + (t : ℂ) * I)).re +
        (-deriv (LFunction (χ ^ 2)) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
          LFunction (χ ^ 2) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  let a : ℕ → ℝ := fun k => match k with | 0 => 3 | 1 => 4 | 2 => 1 | _ => 0
  have hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ ({0, 1, 2} : Finset ℕ), a k * Real.cos (k * θ) := fun θ => by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
      OfNat.zero_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, OfNat.one_ne_ofNat,
      a]
    linarith [three_four_one_cos_nonneg θ]
  have h := re_sum_neg_logDeriv_LFunction_nonneg χ hσ t hP
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
    OfNat.zero_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, OfNat.one_ne_ofNat,
    pow_zero, pow_one, Nat.cast_zero, zero_mul, Complex.ofReal_zero, add_zero, Nat.cast_one,
    one_mul, Nat.cast_ofNat, a] at h
  linarith

/-- **One-Plus-Character `(1 + χ)` Positivity for `-Re(L'/L)`**: for any `χ` and `1 < σ`,
`0 ≤ (-deriv (LFunction 1) σ / LFunction 1 σ).re + (-deriv (LFunction χ) σ / LFunction χ σ).re`. -/
theorem re_neg_logDeriv_LFunction_one_add_char_nonneg (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
          LFunction (1 : DirichletCharacter ℂ N) σ).re +
        (-deriv (LFunction χ) σ / LFunction χ σ).re := by
  let a : ℕ → ℝ := fun k => match k with | 0 => 1 | 1 => 1 | _ => 0
  have hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ ({0, 1} : Finset ℕ), a k * Real.cos (k * θ) := fun θ => by
    simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton, Nat.cast_zero, zero_mul, Real.cos_zero, Nat.cast_one, one_mul, a]
    linarith [Real.neg_one_le_cos θ]
  have h := re_sum_neg_logDeriv_LFunction_nonneg χ hσ 0 hP
  simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.sum_singleton, pow_zero, pow_one, zero_mul, Complex.ofReal_zero,
    add_zero, mul_zero, one_mul, a] at h
  exact h

/-- **Two-Character `(1 + χ₁)(1 + χ₂)` Positivity for `-Re(L'/L)`**: if `χ₁ ^ 2 = 1`,
`χ₂ ^ 2 = 1`, and `1 < σ`, then `0 ≤ (-L'/L(σ, 1)).re + (-L'/L(σ, χ₁)).re +
(-L'/L(σ, χ₂)).re + (-L'/L(σ, χ₁ * χ₂)).re`. -/
theorem re_neg_logDeriv_LFunction_two_quad_nonneg {χ₁ χ₂ : DirichletCharacter ℂ N}
    (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
          LFunction (1 : DirichletCharacter ℂ N) σ).re +
        (-deriv (LFunction χ₁) σ / LFunction χ₁ σ).re +
        (-deriv (LFunction χ₂) σ / LFunction χ₂ σ).re +
        (-deriv (LFunction (χ₁ * χ₂)) σ / LFunction (χ₁ * χ₂) σ).re := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  rw [neg_logDeriv_LFunction_eq_LSeries 1 hσc, neg_logDeriv_LFunction_eq_LSeries χ₁ hσc,
    neg_logDeriv_LFunction_eq_LSeries χ₂ hσc, neg_logDeriv_LFunction_eq_LSeries (χ₁ * χ₂) hσc]
  have hs0 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt
    (1 : DirichletCharacter ℂ N) hσc
  have hs1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hσc
  have hs2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hσc
  have hs12 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ₁ * χ₂) hσc
  unfold LSeries
  rw [Complex.re_tsum hs0, Complex.re_tsum hs1, Complex.re_tsum hs2, Complex.re_tsum hs12]
  have hre0 :
      Summable (fun n => (LSeries.term (↗(1 : DirichletCharacter ℂ N) * ↗Λ) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs0
  have hre1 : Summable (fun n => (LSeries.term (↗χ₁ * ↗Λ) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  have hre2 : Summable (fun n => (LSeries.term (↗χ₂ * ↗Λ) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs2
  have hre12 : Summable (fun n => (LSeries.term (↗(χ₁ * χ₂) * ↗Λ) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs12
  rw [← hre0.tsum_add hre1, ← (hre0.add hre1).tsum_add hre2,
    ← ((hre0.add hre1).add hre2).tsum_add hre12]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  by_cases hunit : IsUnit (n : ZMod N)
  · have hq1 : χ₁ (n : ZMod N) = 1 ∨ χ₁ (n : ZMod N) = -1 := by
      have hsq : χ₁ (n : ZMod N) ^ 2 = 1 := by
        rw [← χ₁.pow_apply' two_ne_zero, h1, MulChar.one_apply hunit]
      exact sq_eq_one_iff.mp hsq
    have hq2 : χ₂ (n : ZMod N) = 1 ∨ χ₂ (n : ZMod N) = -1 := by
      have hsq : χ₂ (n : ZMod N) ^ 2 = 1 := by
        rw [← χ₂.pow_apply' two_ne_zero, h2, MulChar.one_apply hunit]
      exact sq_eq_one_iff.mp hsq
    have hterm : ∀ ψ : DirichletCharacter ℂ N,
        (LSeries.term (↗ψ * ↗Λ) (σ : ℂ) n).re =
          (ψ (n : ZMod N)).re * (Λ n * (n : ℝ) ^ (-σ)) := fun ψ => by
      rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), mul_assoc, ← Complex.ofReal_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hterm 1, hterm χ₁, hterm χ₂, hterm (χ₁ * χ₂), MulChar.one_apply hunit, Complex.one_re,
      MulChar.mul_apply]
    have hmul_re : (χ₁ (n : ZMod N) * χ₂ (n : ZMod N)).re =
        (χ₁ (n : ZMod N)).re * (χ₂ (n : ZMod N)).re := by
      rcases hq1 with h | h <;> rcases hq2 with h' | h' <;> simp [h, h']
    rw [hmul_re]
    have hfac : (1 : ℝ) * (Λ n * (n : ℝ) ^ (-σ)) +
          (χ₁ (n : ZMod N)).re * (Λ n * (n : ℝ) ^ (-σ)) +
          (χ₂ (n : ZMod N)).re * (Λ n * (n : ℝ) ^ (-σ)) +
          (χ₁ (n : ZMod N)).re * (χ₂ (n : ZMod N)).re * (Λ n * (n : ℝ) ^ (-σ)) =
        (1 + (χ₁ (n : ZMod N)).re) * (1 + (χ₂ (n : ZMod N)).re) * (Λ n * (n : ℝ) ^ (-σ)) := by ring
    rw [hfac]
    have hp1 : 0 ≤ 1 + (χ₁ (n : ZMod N)).re := by rcases hq1 with h | h <;> simp [h]
    have hp2 : 0 ≤ 1 + (χ₂ (n : ZMod N)).re := by rcases hq2 with h | h <;> simp [h]
    exact mul_nonneg (mul_nonneg hp1 hp2)
      (mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  · simp [LSeries.term_of_ne_zero hn, MulChar.map_nonunit _ hunit]

end TrigonometricPositivity

/-! ### Stechkin Complex-Pole Positivity and Difference Lemmas -/

section Stechkin

/-- Elementary complex-pole positivity: `0 < ((s - ρ)⁻¹).re` when `ρ.re < s.re`. -/
theorem re_inv_sub_pos {s ρ : ℂ} (h : ρ.re < s.re) : 0 < ((s - ρ)⁻¹).re := by
  rw [Complex.inv_re, Complex.sub_re]
  have hnorm : 0 < Complex.normSq (s - ρ) := Complex.normSq_pos.mpr (by
    intro heq
    have := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.zero_re] at this
    linarith)
  exact div_pos (sub_pos.mpr h) hnorm

private lemma re_inv_sub_eq (a y : ℝ) :
    (((a : ℂ) + (y : ℂ) * I)⁻¹).re = a / (a ^ 2 + y ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add]
  ring

/-- **Stechkin Single-Pole Difference Positivity** (`[Kadiri2005LFunctions]`, §1, p. 2):
for `ρ.re < s.re`, `0 ≤ δ`, and `0 ≤ κ ≤ (s.re - ρ.re) / (s.re + δ - ρ.re)`,
`0 ≤ ((s - ρ)⁻¹).re - κ * ((s + δ - ρ)⁻¹).re`. -/
theorem stechkin_single_pole_re_nonneg {s ρ : ℂ} {δ κ : ℝ} (hsρ : ρ.re < s.re)
    (hδ : 0 ≤ δ) (hκ : κ ≤ (s.re - ρ.re) / (s.re + δ - ρ.re)) :
    0 ≤ ((s - ρ)⁻¹).re - κ * ((s + (δ : ℂ) - ρ)⁻¹).re := by
  set a : ℝ := s.re - ρ.re
  set b : ℝ := s.re + δ - ρ.re
  set y : ℝ := s.im - ρ.im
  have ha : 0 < a := sub_pos.mpr hsρ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : s - ρ = (a : ℂ) + (y : ℂ) * I := by
    refine Complex.ext ?_ ?_ <;> simp [a, y]
  have h2 : s + (δ : ℂ) - ρ = (b : ℂ) + (y : ℂ) * I := by
    refine Complex.ext ?_ ?_ <;> simp [b, y]
  rw [h1, h2, re_inv_sub_eq, re_inv_sub_eq]
  have hden1 : 0 < a ^ 2 + y ^ 2 := by positivity
  have hden2 : 0 < b ^ 2 + y ^ 2 := by positivity
  rw [sub_nonneg, ← mul_div_assoc, div_le_div_iff₀ hden2 hden1]
  have hκb : κ * b ≤ a := (le_div_iff₀ hb).mp hκ
  have hκa : κ * a ≤ b := by nlinarith
  nlinarith [sq_nonneg y, mul_pos ha hb]

/-- Stechkin's shifted real part `σ₁(σ) = (1 + Real.sqrt (1 + 4 * σ ^ 2)) / 2`
(`[Kadiri2012]`, eq. (2.2), p. 4). -/
@[expose] noncomputable def stechkinDualRe (σ : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * σ ^ 2)) / 2

/-- Paired zero-term real part `F(s, z) = Re(1 / (s - z) + 1 / (s - (1 - conj z)))`
(`[Kadiri2012]`, p. 5). -/
@[expose] noncomputable def stechkinPairedRe (s z : ℂ) : ℝ :=
  ((s - z)⁻¹ + (s - (1 - starRingEnd ℂ z))⁻¹).re

private lemma stechkin_c_bounds {σ : ℝ} (hσ : 1 < σ) :
    let c : ℝ := σ - 1 / 2
    let c₁ : ℝ := stechkinDualRe σ - 1 / 2
    let κ : ℝ := (Real.sqrt 5)⁻¹
    (1 / 2 : ℝ) < c ∧ c < c₁ ∧ c₁ ^ 2 = σ ^ 2 + 1 / 4 ∧
      κ * c₁ ≤ c ∧ 2 * κ * c₁ ≤ σ := by
  intro c c₁ κ
  have hc : 1 / 2 < c := by dsimp [c]; linarith
  have hc1_eq : c₁ = Real.sqrt (1 + 4 * σ ^ 2) / 2 := by
    dsimp [c₁, stechkinDualRe]
    ring
  have hc1_sq : c₁ ^ 2 = σ ^ 2 + 1 / 4 := by
    rw [hc1_eq, div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hc1_pos : 0 < c₁ := by
    rw [hc1_eq]
    positivity
  have hlt : c < c₁ := by
    have hsq_lt : c ^ 2 < c₁ ^ 2 := by
      rw [hc1_sq]
      dsimp [c]
      nlinarith
    nlinarith
  have hκ0 : 0 < κ := by positivity
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 ≤ c := by linarith
  have hκ_c1_le_c : κ * c₁ ≤ c := by
    have hmul : c₁ ≤ Real.sqrt 5 * c := by
      have hsq : c₁ ^ 2 ≤ (Real.sqrt 5 * c) ^ 2 := by
        rw [hc1_sq, mul_pow, h5]
        dsimp [c]
        nlinarith
      rw [← Real.sqrt_sq hc1_pos.le, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 5) hc_pos)]
      exact Real.sqrt_le_sqrt hsq
    rw [show κ * c₁ = c₁ / Real.sqrt 5 by dsimp [κ]; ring,
      div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), mul_comm c (Real.sqrt 5)]
    exact hmul
  have h2κ_c1_le_σ : 2 * κ * c₁ ≤ σ := by
    have hmul : 2 * c₁ ≤ Real.sqrt 5 * σ := by
      have hsq : (2 * c₁) ^ 2 ≤ (Real.sqrt 5 * σ) ^ 2 := by
        rw [mul_pow, hc1_sq, mul_pow, h5]
        nlinarith
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * c₁),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 5) (by linarith : 0 ≤ σ))]
      exact Real.sqrt_le_sqrt hsq
    rw [show 2 * κ * c₁ = (2 * c₁) / Real.sqrt 5 by dsimp [κ]; ring,
      div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), mul_comm σ (Real.sqrt 5)]
    exact hmul
  exact ⟨hc, hlt, hc1_sq, hκ_c1_le_c, h2κ_c1_le_σ⟩

private lemma stechkinPairedRe_eq {σ : ℝ} (hσ : 1 < σ) (t : ℝ) {z : ℂ}
    (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    let c : ℝ := σ - 1 / 2
    let u : ℝ := z.re - 1 / 2
    let y : ℝ := t - z.im
    let A : ℝ := c ^ 2 - u ^ 2
    let U : ℝ := 4 * u ^ 2
    stechkinPairedRe ((σ : ℂ) + (t : ℂ) * I) z =
      2 * c * (y ^ 2 + A) / ((y ^ 2 + A) ^ 2 + U * y ^ 2) := by
  intro c u y A U
  set a : ℝ := c - u
  set b : ℝ := c + u
  have ha : 0 < a := by dsimp [a, c, u]; linarith
  have hb : 0 < b := by dsimp [b, c, u]; linarith
  have ha0 : a ^ 2 + y ^ 2 ≠ 0 := by nlinarith [sq_nonneg y]
  have hb0 : b ^ 2 + y ^ 2 ≠ 0 := by nlinarith [sq_nonneg y]
  have hs1 : ((σ : ℂ) + (t : ℂ) * I) - z = (a : ℂ) + (y : ℂ) * I :=
    Complex.ext (by simp [a, c, u]) (by simp [y])
  have hs2 : ((σ : ℂ) + (t : ℂ) * I) - (1 - starRingEnd ℂ z) = (b : ℂ) + (y : ℂ) * I :=
    Complex.ext (by simp [b, c, u]; ring) (by simp [y])
  rw [stechkinPairedRe, Complex.add_re, hs1, hs2, re_inv_sub_eq, re_inv_sub_eq]
  have hden : (y ^ 2 + A) ^ 2 + U * y ^ 2 = (a ^ 2 + y ^ 2) * (b ^ 2 + y ^ 2) := by
    dsimp [a, b, A, U]
    ring
  have hnum : a * (b ^ 2 + y ^ 2) + b * (a ^ 2 + y ^ 2) = 2 * c * (y ^ 2 + A) := by
    dsimp [a, b, A]
    ring
  rw [hden, ← hnum]
  field_simp [ha0, hb0]

private lemma stechkin_paired_poly_ineq {c c₁ κ Y A B U : ℝ}
    (hc : 0 < c) (hκ_le : κ * c₁ ≤ c)
    (hY : 0 ≤ Y) (hA : 0 < A) (hB : A < B) (hU : 0 ≤ U) (hBA_U : 0 ≤ B + A - U) :
    (2 * κ * c₁ * (Y + B)) * ((Y + A) ^ 2 + U * Y) ≤
      (2 * c * (Y + A)) * ((Y + B) ^ 2 + U * Y) := by
  have hB0 : 0 < B := hA.trans hB
  have hc3 : 0 ≤ c - κ * c₁ := sub_nonneg.mpr hκ_le
  have hcB_A : 0 ≤ c * B - κ * c₁ * A := by
    calc c * B - κ * c₁ * A = (c - κ * c₁) * A + c * (B - A) := by ring
      _ ≥ 0 := add_nonneg (mul_nonneg hc3 hA.le) (mul_nonneg hc.le (sub_nonneg.mpr hB.le))
  have hc2 : 0 ≤ c * (A + 2 * B + U) - κ * c₁ * (B + 2 * A + U) := by
    calc c * (A + 2 * B + U) - κ * c₁ * (B + 2 * A + U)
        = (c - κ * c₁) * (B + 2 * A + U) + c * (B - A) := by ring
      _ ≥ 0 := add_nonneg (mul_nonneg hc3 (by positivity))
          (mul_nonneg hc.le (sub_nonneg.mpr hB.le))
  have hc1_coeff : 0 ≤ c * (2 * A * B + B ^ 2 + A * U) - κ * c₁ * (2 * A * B + A ^ 2 + B * U) := by
    calc c * (2 * A * B + B ^ 2 + A * U) - κ * c₁ * (2 * A * B + A ^ 2 + B * U)
        = (c - κ * c₁) * (2 * A * B + A ^ 2 + B * U) + c * ((B - A) * (B + A - U)) := by ring
      _ ≥ 0 := add_nonneg (mul_nonneg hc3 (by positivity))
          (mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr hB.le) hBA_U))
  have hc0 : 0 ≤ A * B * (c * B - κ * c₁ * A) := by positivity
  have hpoly : (2 * κ * c₁ * (Y + B)) * ((Y + A) ^ 2 + U * Y) +
      2 * ((c - κ * c₁) * Y ^ 3 + (c * (A + 2 * B + U) - κ * c₁ * (B + 2 * A + U)) * Y ^ 2 +
        (c * (2 * A * B + B ^ 2 + A * U) - κ * c₁ * (2 * A * B + A ^ 2 + B * U)) * Y +
        A * B * (c * B - κ * c₁ * A)) =
      (2 * c * (Y + A)) * ((Y + B) ^ 2 + U * Y) := by ring
  nlinarith [pow_nonneg hY 3, sq_nonneg Y]

/-- **Stechkin Paired-Pole Difference Positivity** (`[Kadiri2012]`, §2.2, Lemma 2.1, eq. (2.15),
p. 8): for `σ > 1`, `t : ℝ`, `z : ℂ` with `0 < z.re` and `z.re < 1`, setting
`s = σ + t * I`, `s₁ = stechkinDualRe σ + t * I`, and `κ = (Real.sqrt 5)⁻¹`, we have
`0 ≤ stechkinPairedRe s z - κ * stechkinPairedRe s₁ z`. -/
theorem stechkin_paired_pole_re_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) {z : ℂ}
    (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    0 ≤ stechkinPairedRe ((σ : ℂ) + (t : ℂ) * I) z -
      (Real.sqrt 5)⁻¹ * stechkinPairedRe ((stechkinDualRe σ : ℂ) + (t : ℂ) * I) z := by
  obtain ⟨hc, hc_lt, hc1_sq, hκ_le, _⟩ := stechkin_c_bounds hσ
  set c : ℝ := σ - 1 / 2
  set c₁ : ℝ := stechkinDualRe σ - 1 / 2
  set κ : ℝ := (Real.sqrt 5)⁻¹
  set u : ℝ := z.re - 1 / 2
  set Y : ℝ := (t - z.im) ^ 2
  set A : ℝ := c ^ 2 - u ^ 2
  set B : ℝ := c₁ ^ 2 - u ^ 2
  set U : ℝ := 4 * u ^ 2
  have hu_sq : u ^ 2 < 1 / 4 := by
    have h1 : |u| < 1 / 2 := abs_lt.mpr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    rw [← sq_abs u]
    nlinarith [abs_nonneg u]
  have hA : 0 < A := by dsimp [A]; nlinarith
  have hB : A < B := by dsimp [A, B]; nlinarith
  have hU : 0 ≤ U := by
    dsimp [U]
    positivity
  have hBA_U : 0 ≤ B + A - U := by
    dsimp [B, A, U]
    rw [hc1_sq]
    nlinarith
  have hden1 : 0 < (Y + A) ^ 2 + U * Y := by
    have hYA : 0 < Y + A := by linarith [sq_nonneg (t - z.im)]
    have hUY : 0 ≤ U * Y := mul_nonneg hU (sq_nonneg _)
    positivity
  have hden2 : 0 < (Y + B) ^ 2 + U * Y := by
    have hYB : 0 < Y + B := by linarith [sq_nonneg (t - z.im)]
    have hUY : 0 ≤ U * Y := mul_nonneg hU (sq_nonneg _)
    positivity
  have hdual_gt : 1 < stechkinDualRe σ := by dsimp [c₁] at hc_lt; linarith
  rw [stechkinPairedRe_eq hσ t hz0 hz1, stechkinPairedRe_eq hdual_gt t hz0 hz1]
  change 0 ≤ 2 * c * (Y + A) / ((Y + A) ^ 2 + U * Y) -
    κ * (2 * c₁ * (Y + B) / ((Y + B) ^ 2 + U * Y))
  rw [sub_nonneg, show κ * (2 * c₁ * (Y + B) / ((Y + B) ^ 2 + U * Y)) =
    (2 * κ * c₁ * (Y + B)) / ((Y + B) ^ 2 + U * Y) by ring,
    div_le_div_iff₀ hden2 hden1]
  exact stechkin_paired_poly_ineq (by linarith) hκ_le (sq_nonneg _) hA hB hU hBA_U

/-- **Stechkin On-Ordinate Conjugate-Pole Difference Positivity** (`[Kadiri2012]`, §2.2,
Lemma 2.1, eq. (2.16), p. 8): for `σ > 1`, `z : ℂ` with `1 / 2 ≤ z.re` and `z.re < 1`, setting
`s = σ + z.im * I`, `s₁ = stechkinDualRe σ + z.im * I`, and `κ = (Real.sqrt 5)⁻¹`, we have
`0 ≤ ((s - (1 - starRingEnd ℂ z))⁻¹).re - κ * stechkinPairedRe s₁ z`. -/
theorem stechkin_conj_pole_re_nonneg {σ : ℝ} (hσ : 1 < σ) {z : ℂ}
    (hz_lo : 1 / 2 ≤ z.re) (hz_hi : z.re < 1) :
    0 ≤ (((σ : ℂ) + (z.im : ℂ) * I - (1 - starRingEnd ℂ z))⁻¹).re -
      (Real.sqrt 5)⁻¹ * stechkinPairedRe ((stechkinDualRe σ : ℂ) + (z.im : ℂ) * I) z := by
  obtain ⟨hc, hc_lt, hc1_sq, _, h2κ_le⟩ := stechkin_c_bounds hσ
  set c : ℝ := σ - 1 / 2
  set c₁ : ℝ := stechkinDualRe σ - 1 / 2
  set κ : ℝ := (Real.sqrt 5)⁻¹
  set u : ℝ := z.re - 1 / 2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu_hi : u < 1 / 2 := by dsimp [u]; linarith
  have hc1_pos : 0 < c₁ := by linarith
  have hden1 : 0 < c + u := by linarith
  have hden2 : 0 < c₁ ^ 2 - u ^ 2 := by nlinarith
  have hs2 : ((σ : ℂ) + (z.im : ℂ) * I) - (1 - starRingEnd ℂ z) = ((c + u : ℝ) : ℂ) :=
    Complex.ext (by simp [c, u]; ring) (by simp)
  have hdual_gt : 1 < stechkinDualRe σ := by dsimp [c₁] at hc_lt; linarith
  rw [hs2, ← Complex.ofReal_inv, Complex.ofReal_re,
    stechkinPairedRe_eq hdual_gt z.im (by linarith) hz_hi]
  simp only [zero_add, mul_zero, add_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
  rw [inv_eq_one_div,
    show (2 * c₁ * (c₁ ^ 2 - u ^ 2) / (c₁ ^ 2 - u ^ 2) ^ 2) = 2 * c₁ / (c₁ ^ 2 - u ^ 2) by
      field_simp [hden2.ne']]
  rw [sub_nonneg, show κ * (2 * c₁ / (c₁ ^ 2 - u ^ 2)) = (2 * κ * c₁) / (c₁ ^ 2 - u ^ 2) by ring,
    div_le_div_iff₀ hden2 hden1, one_mul]
  have hkey : c₁ ^ 2 - u ^ 2 - 2 * κ * c₁ * (c + u) =
      (1 / 4 - u ^ 2) + 2 * κ * c₁ * (1 / 2 - u) + σ * (σ - 2 * κ * c₁) := by
    rw [hc1_sq]
    dsimp [c]
    ring
  have hκ0 : 0 ≤ κ := by
    dsimp [κ]
    positivity
  linarith [show 0 ≤ (1 / 4 - u ^ 2) by nlinarith,
    mul_nonneg (by positivity : 0 ≤ 2 * κ * c₁) (by linarith : 0 ≤ 1 / 2 - u),
    mul_nonneg (by linarith : 0 ≤ σ) (sub_nonneg.mpr h2κ_le)]

end Stechkin

/-! ### Non-vacuity check -/

private example :
    let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    0 ≤ 3 * (-deriv (LFunction (1 : DirichletCharacter ℂ 4)) 2 /
          LFunction (1 : DirichletCharacter ℂ 4) 2).re +
        4 * (-deriv (LFunction χ₄) ((2 : ℂ) + (1 : ℂ) * I) /
          LFunction χ₄ ((2 : ℂ) + (1 : ℂ) * I)).re +
        (-deriv (LFunction (χ₄ ^ 2)) ((2 : ℂ) + ((2 * 1 : ℝ) : ℂ) * I) /
          LFunction (χ₄ ^ 2) ((2 : ℂ) + ((2 * 1 : ℝ) : ℂ) * I)).re ∧
    0 ≤ stechkinPairedRe ((2 : ℂ) + (1 : ℂ) * I) ((3 / 4 : ℝ) + (1 / 2 : ℝ) * I) -
      (Real.sqrt 5)⁻¹ *
        stechkinPairedRe ((stechkinDualRe 2 : ℂ) + (1 : ℂ) * I)
          ((3 / 4 : ℝ) + (1 / 2 : ℝ) * I) := by
  refine ⟨re_sum_neg_logDeriv_LFunction_three_four_one _ (by norm_num) 1, ?_⟩
  exact stechkin_paired_pole_re_nonneg (by norm_num) 1 (by norm_num [Complex.add_re])
    (by norm_num [Complex.add_re])

end Cslib.ForMathlib.NumberTheory.DirichletL
