/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.EntireZeroCounting

/-!
# Collected results: zero-counting bounds and convergence-exponent summability
-/

register_result "entire-zero-counting" where
  title := "Zero-counting bounds and convergence-exponent summability for finite-order entire \
    functions"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1893,
      theorem := "Part II, §§26–28 (root-modulus growth and convergent exponent of zeros)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), Part II, §§26–28, pp. 198–204 \
        (PDF pp. 29–35)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.logCounting_divisor_le_of_log_growth,
    Cslib.ForMathlib.Complex.massClosedBall₀_divisor_le_of_growth,
    Cslib.ForMathlib.Complex.tsum_dyadicShell_divisor_norm_inv_rpow_le_geometric_of_exp_growth,
    Cslib.ForMathlib.Complex.summable_norm_inv_rpow_of_exp_growth
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.massClosedBall₀_nonneg,
    Cslib.ForMathlib.Complex.massClosedBall₀_mono,
    Cslib.ForMathlib.Complex.finite_nonzero_support_norm_le,
    Cslib.ForMathlib.Complex.ncard_nonzero_support_norm_le_massClosedBall₀,
    Cslib.ForMathlib.Complex.summable_norm_inv_rpow_support_of_exp_growth,
    Cslib.ForMathlib.Complex.summable_norm_inv_pow_of_exp_growth
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet review by schoppmp (schoppmp-rev-18148) at commit \
    0a6d9f4f161a4dc38a5f87f640150c73b0ad6a5d on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18148#pullrequestreview-6412820509); \
    not human review. Checked all 13 public declarations for mathematical soundness and flagged \
    proof compression, Hadamard1893 locator reconciliation, and attribution tightening."
  scope := "For an entire function f : ℂ → ℂ with f ≠ 0 satisfying \
    ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ) (0 ≤ ρ, C : ℝ), formalizes O((1 + R) ^ ρ) bounds on \
    ValueDistribution.logCounting f 0 R and origin-excluded divisor mass massClosedBall₀ \
    (with cardinality and monotonicity bounds on nonzero zeros in closedBall 0 |R|), \
    dyadic-shell geometric decay, and Hadamard zero-exponent summability of both \
    multiplicity-weighted and support zero-power series for every real exponent τ > ρ and every \
    natural exponent n > ρ (such as n = ⌊ρ⌋₊ + 1). In Hadamard1893 Part II, §§26–28 (pp. \
    198–204 / PDF pp. 29–35), Hadamard establishes the root-modulus growth theorem (§27) and \
    convergence of ∑ ρ_p ^ (-(E + 1)) for integers E + 1 > λ (§28) via Taylor-coefficient \
    determinants; here the stronger real-exponent conclusion τ > ρ is proved internally via \
    Mathlib's ValueDistribution / Jensen machinery (supporting lemmas \
    jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff and \
    log_two_mul_massClosedBall₀_le_logCounting, not registered under Hadamard1893) and dyadic \
    shells on MeromorphicOn.divisor f Set.univ (adapted from PrimeNumberTheoremAnd) without \
    depending on Hadamard factorization."
