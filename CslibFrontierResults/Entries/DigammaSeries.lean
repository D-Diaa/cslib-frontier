/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.DigammaSeries

/-!
# Collected results: partial-fraction series and vertical-strip bounds for the digamma function
-/

register_result "digamma-series-and-strip-bounds" where
  title := "Partial-fraction series and logarithmic vertical-strip bounds for the digamma function"
  topic := "special functions"
  sources := [
    { paper := DLMF,
      theorem := "§5.7(ii), Eq. (5.7.6); §5.11(i), Eq. (5.11.2) (leading-order strip bound)",
      locator := "Version 1.2.9 (2026-12-15), https://dlmf.nist.gov/5.7 and \
        https://dlmf.nist.gov/5.11" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.hasSum_digamma,
    Cslib.ForMathlib.Complex.digamma_eq_tsum,
    Cslib.ForMathlib.Complex.exists_norm_digamma_le_log
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.exists_norm_digamma_div_two_le_log,
    Cslib.ForMathlib.Complex.differentiableAt_digamma_of_re_pos,
    Cslib.ForMathlib.Complex.continuousAt_digamma_of_re_pos,
    Cslib.ForMathlib.Complex.differentiableOn_digamma_of_re_gt_norm_lt,
    Cslib.ForMathlib.Complex.continuousOn_digamma_of_re_ge_norm_le
  ]
  review := .recorded
  scope := "For any complex z avoiding the non-positive integers (∀ n : ℕ, z ≠ -(n : ℂ)), \
    hasSum_digamma and digamma_eq_tsum prove the exact partial-fraction series \
    Complex.digamma z = -Real.eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - \
    1 / ((n : ℂ) + z)) matching DLMF §5.7(ii) Eq. (5.7.6). On vertical strips a ≤ z.re ≤ b \
    with 0 < a, exists_norm_digamma_le_log (and its half-argument specialization \
    exists_norm_digamma_div_two_le_log) proves an explicit-constant bound \
    ‖Complex.digamma z‖ ≤ C * Real.log (|z.im| + 2), capturing the leading-order \
    O(log |Im z|) vertical-strip growth from DLMF §5.11(i) Eq. (5.11.2) rather than the full \
    sector Poincaré asymptotic expansion ψ(z) ~ ln z - 1/(2z) - ∑ B_{2k}/(2k z^{2k}). \
    Differentiability and continuity on {z : ℂ | 0 < z.re} and bounded substrips are also \
    recorded."
