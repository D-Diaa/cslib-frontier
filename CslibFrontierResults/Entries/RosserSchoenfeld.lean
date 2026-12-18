/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.RosserSchoenfeld

/-!
# Collected results: Rosser–Schoenfeld explicit dyadic prime-counting bounds
-/

register_result "rosser-schoenfeld-dyadic-prime-bounds" where
  title := "Rosser–Schoenfeld explicit dyadic prime-counting bounds"
  topic := "combinatorics"
  sources := [
    { paper := RosserSchoenfeld1962,
      theorem := "Theorem 2, Corollary 3, eqs. (3.8)–(3.9); Theorem 25, eq. (5.3)",
      locator := "Illinois J. Math. 6(1) (1962), Section 3 p. 69 (PDF p. 6) and Section 5 p. 77 \
        (PDF p. 14), DOI 10.1215/ijm/1255631807 (SHA-256 d0ab909c)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.three_fifths_div_log_lt_primeCounting_two_mul_sub,
    Cslib.ForMathlib.NumberTheory.primeCounting_two_mul_sub_pos,
    Cslib.ForMathlib.NumberTheory.primeCounting_two_mul_sub_lt_seven_fifths_div_log,
    Cslib.ForMathlib.NumberTheory.chebyshevPsi_le_chebyshev30
  ]
  review := .recorded
  reviewNote := "Primary PDF RosserSchoenfeld1962 (Project Euclid open access, SHA-256 d0ab909c, \
    journal p. 69 / PDF p. 6 and journal p. 77 / PDF p. 14) inspected by author/fix worker \
    confirming eqs. (3.8)–(3.9) and Theorem 25 eq. (5.3) (3 log x + 5)(log x + 1); awaits \
    independent outside-fleet six-point source check."
  scope := "Unconditional, elementary formalization of Rosser and Schoenfeld (1962) Theorem 2, \
    Corollary 3, eqs. (3.8)–(3.9) (p. 69 / PDF p. 6): `3 * x / (5 * log x) < π(⌊2x⌋) - π(⌊x⌋)` \
    for all real `x ≥ 41 / 2`, and `0 < π(⌊2x⌋) - π(⌊x⌋) < 7 * x / (5 * log x)` for all real \
    `x > 1` (the left inequality uses Bertrand's postulate `Nat.exists_prime_lt_and_le_two_mul`), \
    plus Chebyshev's 30-identity upper bound `chebyshevPsi_le_chebyshev30` on `Chebyshev.psi x` \
    for `x ≥ 1` with `A = 7/15 * log 2 + 3/10 * log 3 + 1/6 * log 5`: it proves \
    `ψ(x) ≤ 6/5 * A * x + 3/4 * (log x)^2 + 5/2 * log x + 3`, matching Theorem 25, eq. (5.3)'s \
    main term `1.2 a x` (p. 77 / PDF p. 14) with remainder coefficients `(3/4, 5/2, 3)` obtained \
    by rounding up conservatively from `(5/(4 log 6), 5/4 + 2/log 6, 5/16 log 6 + 2)` in our \
    6-adic 30-identity proof, strictly below eq. (5.3)'s `(3 log x + 5)(log x + 1) = \
    3 (log x)^2 + 8 log x + 5` (hence implying eq. (5.3)'s `<` inequality alongside Mathlib's \
    `Chebyshev.theta_le_psi`). Instead of Lehmer's tables and Riemann zeta-zero computations used \
    in the source paper, large `x` (`x ≥ 3200` for eq. (3.8), `x ≥ 1000` for eq. (3.9)) uses the \
    30-identity and smaller intervals use a kernel-verified prime-counting tree up to `6400`."
