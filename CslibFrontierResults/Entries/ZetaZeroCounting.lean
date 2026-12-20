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
      theorem := "§1 Eq. (1), §3.1 (Re B = -∑ Re(1/ϱ)), and the O(log t) asymptotic \
        consequence of §4.1.2 Lemma 4.3 (not the explicit bounds of Eqs. (33)-(38))",
      locator := "arXiv:math/0401238v1, §1 Eq. (1) p. 3, §3.1 p. 13, §4.1.2 Lemma 4.3 \
        pp. 23-25 (differs from Acta Arith. 117(4) (2005), 303-339, pp. 329-331)" },
    { paper := Hadamard1893,
      theorem := "Part III, §§36-37 (upper-bound order N(T) = O(T log T) only, from §36 \
        eqs. (51)-(52) and summary on p. 214; neither e/4 nor §37's lower bound)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), Part III, §§36-37, printed pp. 211-214 \
        (PDF pp. 42-45)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.zetaZeroCount_le_explicit,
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
    Cslib.ForMathlib.NumberTheory.tsum_re_inv_sub_zeta_zeros_nonneg_of_one_le_re,
    Cslib.ForMathlib.NumberTheory.norm_lfunctionTrivChar₁_le_on_strip,
    Cslib.ForMathlib.NumberTheory.zetaUnitStripZeroCount_le,
    Cslib.ForMathlib.NumberTheory.zetaZeroCount_add_one_sub_le,
    Cslib.ForMathlib.NumberTheory.zetaZeroCount_add_one_sub_cast_le,
    Cslib.ForMathlib.NumberTheory.ncard_riemannZetaZeros_strip_le,
    Cslib.ForMathlib.NumberTheory.card_divisorZeroIndex₀_box_le
  ]
  review := .recorded
  reviewNote := "Recorded locators for Kadiri2005 (arXiv:math/0401238v1, pp. 1, 3, 13, 23-25; \
    Acta Arith. 117(4), 2005, 303-339) and Hadamard1893 (NUMDAM scan JMPA_1893_4_9__171_0, \
    Part III §§36-37, printed pp. 211-214 / PDF pp. 42-45); awaits re-verification by an \
    outside-authoring-fleet reviewer after PR #19185 updates."
  scope := "HadamardLogDerivative proves unconditional Hadamard-type logarithmic derivative \
    identities for riemannZeta over DivisorZeroIndex₀ in {w : ℂ | 0 < w.re ∧ w.re < 1} by \
    reusing riemannXi (CompletedXi.lean and RiemannZetaHadamard.lean), supporting algebraic \
    four-element orbit positivity for {α, star α, 1 - α, 1 - star α} (not verbatim in \
    Kadiri2005), the cancellation identity (completedRiemannZeta₀ 0).re = ∑' ρ, (1 / ρ).re \
    eliminating Re B (Kadiri2005 §3.1 p. 13, with B = -completedRiemannZeta₀ 0), Kadiri2005 §1 \
    Eq. (1) for Re(-ζ'(s)/ζ(s)), and nonnegativity tsum_re_inv_sub_zeta_zeros_nonneg_of_one_le_re \
    for 1 ≤ s.re. ZetaZeroCounting proves a cubic strip bound on LFunctionTrivChar₁ 1 on \
    -1/2 ≤ s.re ≤ 9/2, supporting Jensen unit-strip bounds (zetaUnitStripZeroCount_le ≤ 142 * \
    log(|t|+2) and zetaZeroCount_add_one_sub_cast_le ≤ 284 * log T, not stated in Kadiri2005 \
    or Hadamard1893), crude explicit zero-counting zetaZeroCount T ≤ 639 * T * log T for T ≥ 2 \
    (matching only the O(T log T) upper-bound order in Hadamard1893 Part III §§36-37, neither \
    §36's e/4 constant nor §37's lower bound, and neither Kadiri2005 Eq. (33) nor Backlund's \
    sharp (T/2π) log(T/2π) - T/2π + O(log T) bounds), and the qualitative O(log(|t|+2)) \
    asymptotic consequence of Kadiri2005 §4.1.2 Lemma 4.3 (arXiv:math/0401238v1 p. 25, \
    ∑' |γ - t| ≥ 1, 1/(γ - t)^2 ≤ C * log(|t|+2) for all t : ℝ at cutoff t₀ = 1 with existential \
    constant C > 0, rather than Eqs. (36)-(38) or Acta Arith. 117(4) pp. 329-331)."
