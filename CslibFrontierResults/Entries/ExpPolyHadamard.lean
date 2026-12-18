/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.ExpPoly
import CslibFrontier.Foundations.Analysis.Complex.ExpPolyGrowth

/-!
# Collected results: zero-free entire functions of finite polynomial growth are `exp (P)`
-/

register_result "exp-poly-polynomial-growth" where
  title := "Zero-free entire functions of polynomial growth equal exp (P) with degree bound"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1893,
      theorem := "§14, eqs. (17)–(18)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), pp. 187–188 (NUMDAM PDF pp. 18–19)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.zero_free_rpow_growth_is_exp_poly,
    Cslib.ForMathlib.Complex.natDegree_le_floor_of_re_eval_le
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.zero_free_polynomial_growth_is_exp_poly,
    Cslib.ForMathlib.Complex.exists_eq_polynomial_eval_of_re_le,
    Cslib.ForMathlib.Complex.natDegree_le_floor_of_growth_exp_eval,
    Cslib.ForMathlib.Complex.natDegree_le_floor_of_exp_eval_norm_bound
  ]
  review := .recorded
  scope := "Any zero-free entire function H : ℂ → ℂ satisfying \
    ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ) for ρ ≥ 0 equals Complex.exp (Polynomial.eval z P) for \
    a polynomial P : Polynomial ℂ with P.natDegree ≤ Nat.floor ρ \
    (zero_free_rpow_growth_is_exp_poly, with natural-exponent form \
    zero_free_polynomial_growth_is_exp_poly). Also proves the real-part polynomial theorem \
    exists_eq_polynomial_eval_of_re_le (eq. (17)) and real-exponent degree bounds \
    natDegree_le_floor_of_re_eval_le, natDegree_le_floor_of_growth_exp_eval, and \
    natDegree_le_floor_of_exp_eval_norm_bound via Borel–Carathéodory closed-ball estimates and \
    Mathlib's polynomial Liouville theorem. Covers the exp(P) and degree-bound step (Layer 1A) of \
    Hadamard factorization; canonical products and full Hadamard product assembly (§1 eq. (1), \
    Part II §52) are separate modules."
