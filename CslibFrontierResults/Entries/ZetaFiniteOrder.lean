/-
Copyright (c) 2026 Matteo Cipollina, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder

/-! # Collected results: Right-half-plane bounds and finite order for Riemann zeta -/

register_result "zeta-finite-order" where
  title := "Right-half-plane Euler–Maclaurin bound and finite order for Riemann zeta"
  topic := "number theory"
  sources := [
    { paper := Hadamard1893,
      theorem := "Part III, §§54–58 (citing §53)",
      locator := "J. Math. Pures Appl. (4e série) 9 (1893), pp. 210–215 \
        (PDF pp. 41–46; §53 on p. 209 / PDF p. 40)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.norm_riemannZeta_le_of_re_pos,
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_order_one,
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta_ne_zero_of_one_lt_re,
    Cslib.ForMathlib.NumberTheory.zeta_minus_pole_entire_growth
  ]
  review := .recorded
  scope := "norm_riemannZeta_le_of_re_pos bounds ‖riemannZeta s‖ ≤ 1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re \
    for all 0 < s.re and s ≠ 1 from the first-order Euler–Maclaurin continuation (N = 1). \
    completedRiemannZeta_ne_zero_of_one_lt_re deduces nonvanishing of completedRiemannZeta on \
    1 < s.re from riemannZeta_ne_zero_of_one_lt_re and Gammaℝ_ne_zero_of_re_pos. \
    completedRiemannZeta₀_order_one and zeta_minus_pole_entire_growth establish order ≤ 1 \
    exponential growth bounds ‖f z‖ ≤ exp (C * (1 + ‖z‖) ^ (1 + ε)) for every ε > 0 on \
    Mathlib's additive pole-removal completedRiemannZeta₀ and the entire pole-cleared \
    extension DirichletCharacter.LFunctionTrivChar₁ 1 of (s - 1) ζ(s), using the functional \
    equation, Euler–Maclaurin half-plane bounds, and right-half-plane Stirling estimates \
    rather than Hadamard's (1893, Part III, §§54–58) Taylor-coefficient bounds on \
    Riemann's ξ(x)."
