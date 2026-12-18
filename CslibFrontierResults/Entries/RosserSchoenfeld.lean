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
    Cslib.ForMathlib.NumberTheory.chebyshevPsi_ge_chebyshev30,
    Cslib.ForMathlib.NumberTheory.chebyshevPsi_le_chebyshev30
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.exists_strictMono_odd_primes_in_dyadic_Icc,
    Cslib.ForMathlib.NumberTheory.exists_strictMono_odd_primes_in_dyadic_Icc_of_ceil_log_le
  ]
  review := .recorded
  scope := "Unconditional, elementary formalization of Rosser and Schoenfeld (1962) Theorem 2, \
    Corollary 3, eqs. (3.8)–(3.9) (p. 69 / PDF p. 6): `3 * x / (5 * log x) < π(⌊2x⌋) - π(⌊x⌋)` \
    for all real `x ≥ 41 / 2`, and `0 < π(⌊2x⌋) - π(⌊x⌋) < 7 * x / (5 * log x)` for all real \
    `x > 1`, plus Chebyshev's 30-identity bounds on `Chebyshev.psi x` for `x ≥ 1` \
    (cf. Theorem 25, eq. (5.3), p. 77 / PDF p. 14, with sharper remainder coefficients) and two \
    explicit strict-monotone odd-prime existence corollaries in `[R, 2 * R]` for CRT prime \
    buckets. Instead of Lehmer's tables and Riemann zeta-zero computations used in the source \
    paper, large `x` (`x ≥ 3200` for eq. (3.8), `x ≥ 1000` for eq. (3.9)) uses the 30-identity \
    and smaller intervals use a kernel-verified prime-counting tree up to `6400`."
