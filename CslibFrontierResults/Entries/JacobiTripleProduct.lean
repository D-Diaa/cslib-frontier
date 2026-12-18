/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.JacobiTripleProduct

/-!
# Collected results: Jacobi triple product identity, theta products, and pentagonal theorem
-/

register_result "jacobi-triple-product" where
  title := "Jacobi's triple product identity, theta factorizations, and pentagonal theorem"
  topic := "number theory"
  sources := [
    { paper := Jacobi1829,
      theorem := "Theta product expansions (§63, eqs. (1.)–(2.)) and triple product identity (§64)",
      locator := "Aycock 2018 English trans. (SHA-256 58f3a203), §§63–64, pp. 202–208" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.jacobiTripleProduct_hasProd,
    Cslib.ForMathlib.NumberTheory.jacobiTripleProduct_tsum,
    Cslib.ForMathlib.NumberTheory.theta3_hasProd,
    Cslib.ForMathlib.NumberTheory.theta4_hasProd,
    Cslib.ForMathlib.NumberTheory.euler_pentagonal_hasProd,
    Cslib.ForMathlib.NumberTheory.euler_pentagonal_tsum
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.summable_pow_sq_mul_zpow,
    Cslib.ForMathlib.NumberTheory.theta3_ne_zero,
    Cslib.ForMathlib.NumberTheory.theta4_ne_zero,
    Cslib.ForMathlib.NumberTheory.jacobiTheta_eq_theta3,
    Cslib.ForMathlib.NumberTheory.jacobiTheta_I_mul_eq_theta3,
    Cslib.ForMathlib.NumberTheory.jacobiTheta_hasProd,
    Cslib.ForMathlib.NumberTheory.jacobiTheta₂_eq_tsum,
    Cslib.ForMathlib.NumberTheory.jacobiTheta₂_half_eq_theta4,
    Cslib.ForMathlib.NumberTheory.jacobiTheta₂_hasProd,
    Cslib.ForMathlib.NumberTheory.theta3_re_pos,
    Cslib.ForMathlib.NumberTheory.theta4_re_pos,
    Cslib.ForMathlib.NumberTheory.theta4_div_theta3_eq_prod,
    Cslib.ForMathlib.NumberTheory.strictMonoOn_theta3,
    Cslib.ForMathlib.NumberTheory.strictAntiOn_theta4,
    Cslib.ForMathlib.NumberTheory.strictAntiOn_theta4_div_theta3
  ]
  review := .recorded
  scope := "Holds for all complex nomes q with ‖q‖ < 1 and nonzero complex parameters z ≠ 0 \
    (and for Mathlib's jacobiTheta / jacobiTheta₂ with 0 < τ.im via q = exp (π * I * τ)). \
    Real positivity, theta4_div_theta3_eq_prod, and strict monotonicity / antitonicity of \
    theta3, theta4, and theta4 / theta3 are established on the full open interval Set.Ioo (-1) 1 \
    (containing Set.Ico 0 1). Euler's pentagonal number theorem is obtained as a corollary of \
    jacobiTripleProduct_hasProd by taking q ↦ x ^ 3 and z ↦ -x with x ^ 2 = q."
