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
# Collected results: Jensen zero-counting and Hadamard–Borel zero-exponent summability
-/

register_result "entire-zero-counting" where
  title := "Jensen zero-counting bounds and Hadamard–Borel zero-exponent summability"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1893,
      theorem := "Part II, §§27–28 (root-modulus growth and convergent exponent of zeros)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), pp. 198–204 (PDF pp. 29–35)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff,
    Cslib.ForMathlib.Complex.log_two_mul_massClosedBall₀_le_logCounting,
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
  review := .recorded
  scope := "For an entire function f : ℂ → ℂ with f ≠ 0 satisfying \
    ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ) (0 ≤ ρ, C : ℝ), formalizes Jensen's identity for \
    ValueDistribution.logCounting f 0 R (R ≠ 0), bounds on the origin-excluded divisor mass \
    massClosedBall₀ and discrete support cardinality on nonzero zeros, dyadic-shell geometric \
    decay, and Hadamard–Borel summability of both multiplicity-weighted and support zero-power \
    series for every real exponent τ > ρ and every natural exponent n > ρ (such as \
    n = ⌊ρ⌋₊ + 1). Proven via Jensen's formula and dyadic shells on \
    MeromorphicOn.divisor f Set.univ (adapted from PrimeNumberTheoremAnd) rather than \
    Hadamard's Taylor-coefficient determinant proof, without depending on Hadamard \
    factorization."
