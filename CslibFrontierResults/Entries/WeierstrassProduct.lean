/-
Copyright (c) 2026 Matteo Cipollina, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.CanonicalProduct

/-!
# Collected results: Weierstrass canonical products
-/

register_result "weierstrass-canonical-product" where
  title := "Convergence, holomorphicity, and zero set of Weierstrass canonical products"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1893,
      theorem := "§1, eq. (1) (Weierstrass primary-factor canonical product of genus E)",
      locator := "§1, eq. (1), p. 171 (NUMDAM JMPA_1893_4_9__171_0, PDF p. 2)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.hasProdLocallyUniformlyOn_canonicalProduct,
    Cslib.ForMathlib.Complex.differentiable_canonicalProduct,
    Cslib.ForMathlib.Complex.canonicalProduct_eq_zero_iff,
    Cslib.ForMathlib.Complex.logDeriv_canonicalProduct_eq_tsum
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.analyticOnNhd_canonicalProduct,
    Cslib.ForMathlib.Complex.canonicalProduct_ne_zero,
    Cslib.ForMathlib.Complex.logDeriv_canonicalProduct_one_eq_tsum,
    Cslib.ForMathlib.Complex.weierstrassFactor_sub_one_pow_bound,
    Cslib.ForMathlib.Complex.analyticOrderAt_weierstrassFactor_div_self
  ]
  review := .recorded
  scope := "Defines Weierstrass elementary factors E_m(z) = (1 - z) exp (∑_{k=1}^m z^k / k) \
    (Cslib.ForMathlib.Complex.weierstrassFactor) and canonical products \
    ∏' n, E_m(z / a n) (Cslib.ForMathlib.Complex.canonicalProduct) for any sequence a : ℕ → ℂ \
    satisfying ∀ n, a n ≠ 0 and Summable (fun n => ‖a n‖⁻¹ ^ (m + 1)). Proves locally uniform \
    convergence on ℂ, compact uniform convergence, holomorphicity and analyticity on ℂ, exact \
    zero-set characterization {z | z ∈ Set.range a}, simple zeros of individual factors, and the \
    logarithmic derivative series ∑' n, (1 / (z - a n) + ∑ k ∈ range m, z ^ k / a n ^ (k + 1)) \
    away from Set.range a. Matches the classical Weierstrass primary-factor canonical product of \
    genus m (Q_n polynomial of degree m) in [Hadamard1893] §1 eq. (1) on p. 171 (PDF p. 2); \
    full finite-order Hadamard factorization (the exponential polynomial factor e^{G(x)}) is \
    deferred to a follow-up PR."
