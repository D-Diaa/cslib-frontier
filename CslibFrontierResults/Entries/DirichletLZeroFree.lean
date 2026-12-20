/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DirichletL.TrigonometricPositivity
import CslibFrontier.Foundations.NumberTheory.DirichletL.StripBounds
import CslibFrontier.Foundations.NumberTheory.DirichletL.LandauLogDeriv
import CslibFrontier.Foundations.NumberTheory.DirichletL.ZeroFreeRegion
import CslibFrontier.Foundations.NumberTheory.DirichletL.LandauLowerBound

/-!
# Collected results: Dirichlet `L`-function zero-free regions and Landau `L(1, χ)` lower bounds
-/

register_result "dirichlet-l-trigonometric-stechkin" where
  title := "Cosine-polynomial positivity and Stechkin complex-pole inequalities for Dirichlet \
    L-functions"
  topic := "number theory"
  sources := [
    { paper := Kadiri2005LFunctions,
      theorem := "eqs. (3.3), (3.34)",
      locator := "§1, p. 2; §3.1, eq. (3.3), p. 4; §3.4, eq. (3.34), p. 6 \
        (arXiv:math/0510570v2)" },
    { paper := Kadiri2012,
      theorem := "Lemma 2.1",
      locator := "§2.1.1, eqs. (2.5)–(2.6), p. 5; §2.2, eq. (2.2), p. 4; Lemma 2.1, \
        eqs. (2.15)–(2.16), p. 8 (arXiv:1106.1868v1)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.DirichletL.re_sum_neg_logDeriv_LFunction_nonneg,
    Cslib.ForMathlib.NumberTheory.DirichletL.re_sum_neg_logDeriv_LFunction_three_four_one,
    Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_one_add_char_nonneg,
    Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_two_quad_nonneg,
    Cslib.ForMathlib.NumberTheory.DirichletL.stechkin_paired_pole_re_nonneg,
    Cslib.ForMathlib.NumberTheory.DirichletL.stechkin_conj_pole_re_nonneg
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.DirichletL.neg_logDeriv_LFunction_eq_LSeries,
    Cslib.ForMathlib.NumberTheory.DirichletL.sum_mul_log_norm_LFunction_nonneg,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_three_four_one,
    Cslib.ForMathlib.NumberTheory.DirichletL.re_inv_sub_pos,
    Cslib.ForMathlib.NumberTheory.DirichletL.stechkin_single_pole_re_nonneg
  ]
  review := .recorded
  reviewNote := "Kadiri2005LFunctions and Kadiri2012 theorem/locator strings checked firsthand \
    against rendered PNG pages of arXiv:math/0510570v2 and arXiv:1106.1868v1; formalization \
    specializes the unsmoothed κ = δ = 0, f ≡ 1 Dirichlet-character regime described on p. 2 of \
    Kadiri2005LFunctions alongside Stechkin's lemma from Kadiri2012."
  scope := "Proves von Mangoldt Dirichlet-series identities and trigonometric positivity for \
    -Re(L'/L) across arbitrary finite nonnegative cosine polynomials with real multipliers c_k ≥ 0 \
    and a_0 ≥ 0, specialized to the 3 + 4 cos θ + cos(2θ) polynomial, 1 + χ(n) pairs, and \
    two-quadratic-character (1 + χ₁)(1 + χ₂) sums, together with Stechkin's complex-pole \
    positivity and difference bounds for κ = (Real.sqrt 5)⁻¹."

register_result "dirichlet-l-strip-bounds" where
  title := "Euler–Maclaurin and Abel-summation critical-strip bounds for Hurwitz zeta and \
    Dirichlet L-functions"
  topic := "number theory"
  sources := [
    { paper := MontgomeryVaughan2007,
      theorem := unverified,
      locator := unverified },
    { paper := Davenport2000,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.DirichletL.hurwitzZeta_eq_eulerMaclaurin,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_hurwitzZeta_le_of_re_pos,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_le_strip,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_three_halves_ge,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunctionTrivChar₁_three_halves_ge
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_triv_le_of_re_pos,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunctionTrivChar₁_le_of_re_pos,
    Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_triv_le_riemannZeta,
    Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_eq_abelSummation,
    Cslib.ForMathlib.NumberTheory.DirichletL.three_le_of_dirichletCharacter_ne_one
  ]
  review := .recorded
  reviewNote := "Classical textbook sources Davenport2000 and MontgomeryVaughan2007 were not \
    inspected firsthand on disk; theorem numbers and locators remain unverified pending \
    independent source review."
  scope := "Establishes first-order Euler–Maclaurin continuation and explicit norm upper bounds \
    for hurwitzZeta and LFunctionTrivChar₁ on 0 < s.re, Abel-summation strip bounds \
    ‖LFunction χ s‖ ≤ 18 * (sqrt N * (|s.im| + 2)) ^ max (1 - s.re) 0 * log (N * (|s.im| + 2)) \
    for nontrivial characters χ ≠ 1 on 1 / 4 ≤ s.re ≤ 5 / 2, and explicit reference-line lower \
    bounds at s.re = 3 / 2."

register_result "landau-local-log-deriv" where
  title := "Landau local logarithmic-derivative upper bounds on analytic balls"
  topic := "number theory"
  sources := [
    { paper := Davenport2000,
      theorem := unverified,
      locator := unverified },
    { paper := MontgomeryVaughan2007,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_le_of_ball,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_neg_logDeriv_le_of_ball
  ]
  review := .recorded
  reviewNote := "Classical textbook sources Davenport2000 and MontgomeryVaughan2007 were not \
    inspected firsthand on disk; theorem numbers and locators remain unverified pending \
    independent source review."
  scope := "Proves Landau's local Borel–Carathéodory bounds for an analytic function g on \
    Metric.ball s₀ R with 0 < ‖g s₀‖ and bounded ‖g‖ ≤ M: isolating a finite zero multiset on a \
    closed concentric disk via Blaschke factor cancellation gives explicit upper bounds on \
    Re(-g' / g s₀) - Re(∑ ρ, (s₀ - ρ)⁻¹) and on ‖-g' / g s - ∑ ρ, (s - ρ)⁻¹‖ on concentric \
    inner balls."

register_result "dirichlet-l-zero-free-region" where
  title := "Explicit zero-free region and Landau–Page exceptional-zero uniqueness for Dirichlet \
    L-functions"
  topic := "number theory"
  sources := [
    { paper := Kadiri2005LFunctions,
      theorem := "Theorem 1.1; Theorem 2.2",
      locator := "§1, Theorem 1.1, eq. (1.1), p. 1; §2.2, Theorem 2.2, p. 3 \
        (arXiv:math/0510570v2)" },
    { paper := Davenport2000,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_triv_ne_zero_of_zeroFreeRegion,
    Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_ne_zero_of_zeroFreeRegion,
    Cslib.ForMathlib.NumberTheory.DirichletL.exceptional_zero_unique_and_simple,
    Cslib.ForMathlib.NumberTheory.DirichletL.two_primitive_quad_exceptional_zero_free,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_neg_logDeriv_LFunction_le
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_le_of_one_lt_re,
    Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunctionTrivChar₁_le_of_one_lt_re,
    Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_triv_le_of_one_lt_re,
    Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_triv_real_le,
    Cslib.ForMathlib.NumberTheory.DirichletL.riemannZeta_re_neg_of_mem_Ioo_zero_one,
    Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_conj_eq,
    Cslib.ForMathlib.NumberTheory.DirichletL.exists_unique_exceptional_zero_LFunction_prod,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_neg_logDeriv_LFunction_le_of_zeroFree
  ]
  review := .recorded
  reviewNote := "Kadiri2005LFunctions Theorem 1.1 and Theorem 2.2 locators checked firsthand \
    against rendered PNG pages of arXiv:math/0510570v2; Davenport2000 remains uninspected on \
    disk with unverified locators. Formalization proves an unconditional classical constant \
    1 / 1500000 across all N ≥ 1 rather than Kadiri's R = 5.60."
  scope := "Establishes an unconditional zero-free region with conservative explicit constant \
    1 - (1 / 1500000) / log (N * (|s.im| + 2)) ≤ s.re for trivial characters (s ≠ 1) and complex \
    or non-quadratic nontrivial characters, and for quadratic characters outside the real \
    exceptional window (1 - (1 / 1500000) / log (N * 2), 1); uniqueness and simplicity of any \
    real exceptional zero across all characters mod N in (1 - (1 / 1500000) / log N, 1); the \
    Landau–Page two-primitive-quadratic-characters theorem with constant 1 / 3000000 over \
    log (q₁ * q₂); and an explicit O((log (N * (|s.im| + 2))) ^ 2) bound on ‖-L'/L(s, χ)‖ away \
    from any exceptional zero. Uses conservative effective constants rather than Kadiri's sharp \
    constant R = 5.60."

register_result "landau-dirichlet-l-one-lower-bound" where
  title := "Landau effective lower bounds on L(1, χ) and the Landau–Page two-character bound"
  topic := "number theory"
  sources := [
    { paper := Davenport2000,
      theorem := unverified,
      locator := unverified },
    { paper := MontgomeryVaughan2007,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_apply_one_re_pos,
    Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_apply_one_re_ge_of_no_real_zero,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_one_ge_of_no_real_zero,
    Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_one_ge_of_no_exceptional_zero,
    Cslib.ForMathlib.NumberTheory.DirichletL.max_norm_LFunction_one_ge_of_isPrimitive
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_real_im_eq_zero
  ]
  review := .recorded
  reviewNote := "Classical textbook sources Davenport2000 and MontgomeryVaughan2007 were not \
    inspected firsthand on disk; theorem numbers and locators remain unverified pending \
    independent source review."
  scope := "For any nontrivial real quadratic Dirichlet character χ mod N (χ ≠ 1, χ ^ 2 = 1), \
    proves 0 < (LFunction χ 1).re and Landau's effective bound \
    (1 / 510) * min β (1 / Real.log N) ≤ (LFunction χ 1).re when LFunction χ σ ≠ 0 on \
    (1 - β, 1) (β > 0), together with (1 / 1530000000) / Real.log N ≤ ‖LFunction χ 1‖ when no \
    real zero lies in (1 - (1 / 3000000) / Real.log N, 1), and the Landau–Page two-character bound \
    (1 / 3060000000) / Real.log (q₁ * q₂) ≤ max ‖LFunction χ₁ 1‖ ‖LFunction χ₂ 1‖ for distinct \
    nontrivial primitive quadratic characters χ₁ mod q₁ and χ₂ mod q₂."
