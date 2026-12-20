/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.HadamardLogDerivative
import CslibFrontier.Foundations.NumberTheory.ZetaZeroCounting

/-!
# Collected results: Hadamard log-derivative orbit cancellation and Riemann zeta zero counting
-/

register_result "zeta-zero-counting" where
  title := "Hadamard logarithmic derivative orbit cancellation and Riemann zeta zero counting"
  topic := "number theory"
  sources := [
    { paper := Kadiri2005,
      theorem := "§1 Eq. (1), §3.2 p. 13 (Re B = -∑ Re(1/ϱ)), and §4 Lemma 4.3 Eqs. (33)-(38)",
      locator := "arXiv:math/0401238v1, pp. 3, 13, 22-25; Acta Arith. 117(4) (2005), 303-339" },
    { paper := Hadamard1893,
      theorem := "Part III §37 (N(T) = O(T log T))",
      locator := "J. Math. Pures Appl. (4) 9 (1893), printed p. 214 (PDF p. 45)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.zetaUnitStripZeroCount_le,
    Cslib.ForMathlib.NumberTheory.zetaZeroCount_add_one_sub_cast_le,
    Cslib.ForMathlib.NumberTheory.zetaZeroCount_le_explicit,
    Cslib.ForMathlib.NumberTheory.zetaZeroCount_le,
    Cslib.ForMathlib.NumberTheory.tsum_inv_sq_im_sub_le
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.re_inv_orbit_nonneg_of_abs_im_ge,
    Cslib.ForMathlib.NumberTheory.re_inv_orbit_nonneg_of_re_mem,
    Cslib.ForMathlib.NumberTheory.re_completedRiemannZeta₀_zero_eq_tsum,
    Cslib.ForMathlib.NumberTheory.logDeriv_riemannZeta_eq_tsum,
    Cslib.ForMathlib.NumberTheory.neg_re_logDeriv_riemannZeta_eq_kadiri,
    Cslib.ForMathlib.NumberTheory.neg_re_logDeriv_riemannZeta_le_kadiri_of_one_lt_re,
    Cslib.ForMathlib.NumberTheory.summable_inv_sq_riemannZeta_zeros,
    Cslib.ForMathlib.NumberTheory.summable_re_inv_riemannZeta_zeros,
    Cslib.ForMathlib.NumberTheory.tsum_re_inv_sub_zeta_zeros_nonneg_of_one_lt_re,
    Cslib.ForMathlib.NumberTheory.norm_lfunctionTrivChar₁_le_on_strip,
    Cslib.ForMathlib.NumberTheory.zetaZeroCount_add_one_sub_le,
    Cslib.ForMathlib.NumberTheory.ncard_riemannZetaZeros_strip_le,
    Cslib.ForMathlib.NumberTheory.card_divisorZeroIndex₀_box_le
  ]
  review := .recorded
  reviewNote := "Source-checked against Kadiri2005 (arXiv:math/0401238v1, Acta Arith. 117(4), \
    2005, pp. 1, 3, 13, 22-25) and Hadamard1893 (J. Math. Pures Appl. (4) 9, 1893, Part III §37 \
    p. 214)."
  scope := "HadamardLogDerivative proves unconditional Hadamard-type logarithmic derivative \
    identities for completedZetaFactor and riemannZeta over DivisorZeroIndex₀ in the critical \
    strip {w : ℂ | 0 < w.re ∧ w.re < 1}, four-element orbit positivity for {α, star α, 1 - α, \
    1 - star α}, the cancellation identity (completedRiemannZeta₀ 0).re = ∑' ρ, (1 / ρ).re \
    eliminating Re B (Kadiri2005 p. 13), and Kadiri2005 Eq. (1) bounding Re(-ζ'(s)/ζ(s)) for \
    1 < s.re. ZetaZeroCounting proves a cubic strip bound on LFunctionTrivChar₁ 1 on \
    -1/2 ≤ s.re ≤ 9/2, unit-strip Jensen zero count zetaUnitStripZeroCount t ≤ 142 * log(|t|+2), \
    explicit crude zero-counting zetaZeroCount T ≤ 639 * T * log T for T ≥ 2 (matching the O(T \
    log T) order in Hadamard1893 §37 and Kadiri2005 Eq. (33) with a crude Jensen constant rather \
    than the sharp Riemann-von Mangoldt (T/2π) log(T/2π) - T/2π + O(log T) asymptotic), and \
    Kadiri2005 Lemma 4.3 showing ∑' |γ - t| ≥ 1, 1/(γ - t)^2 ≤ C * log(|t|+2) with an \
    existential constant C > 0 rather than Kadiri's numerically optimized constant."
