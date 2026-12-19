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
# Collected results: Jacobi triple product identity and theta product factorizations
-/

register_result "jacobi-triple-product" where
  title := "Jacobi's triple product identity"
  topic := "number theory"
  sources := [
    { paper := Jacobi1829,
      theorem := "Triple product identity (§64; background Θ product §63, eq. (1.))",
      locator := "Aycock 2018 English trans. (SHA-256 58f3a203), §63, pp. 203–204; \
        §64, pp. 204–208" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.jacobiTripleProduct_hasProd,
    Cslib.ForMathlib.NumberTheory.jacobiTripleProduct_tsum
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.summable_pow_sq_mul_zpow,
    Cslib.ForMathlib.NumberTheory.theta3_hasProd,
    Cslib.ForMathlib.NumberTheory.theta4_hasProd,
    Cslib.ForMathlib.NumberTheory.theta3_ne_zero,
    Cslib.ForMathlib.NumberTheory.theta4_ne_zero,
    Cslib.ForMathlib.NumberTheory.jacobiTheta_eq_theta3,
    Cslib.ForMathlib.NumberTheory.jacobiTheta_hasProd,
    Cslib.ForMathlib.NumberTheory.jacobiTheta₂_eq_tsum,
    Cslib.ForMathlib.NumberTheory.jacobiTheta₂_half_eq_theta4,
    Cslib.ForMathlib.NumberTheory.jacobiTheta₂_hasProd
  ]
  review := .recorded
  scope := "Holds for all complex nomes q with ‖q‖ < 1 and nonzero complex parameters z ≠ 0 \
    (and for Mathlib's jacobiTheta / jacobiTheta₂ with 0 < τ.im via q = exp (π * I * τ)); \
    summable_pow_sq_mul_zpow holds for all z : ℂ (at z = 0 via Lean's 0 ^ k = 0 for k < 0). \
    In §64, Jacobi writes the folded Laurent series 1 + ∑_{k ≥ 1} q ^ (k ^ 2) * (z ^ k + z⁻¹ ^ k), \
    which agrees with the bilateral ℤ tsum ∑' k : ℤ, q ^ (k ^ 2) * z ^ k proved here. \
    As corollaries, theta3_hasProd and theta4_hasProd specialize z = 1 and z = -1 \
    (matching Θ(K) and Θ(0) from §63 eq. (1.) once §64 determines the denominator \
    ∏ (1 - q ^ (2n))), and jacobiTheta_hasProd / jacobiTheta₂_hasProd translate the product \
    factorizations to Mathlib's τ-parameterized jacobiTheta and jacobiTheta₂."
