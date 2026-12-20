/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.RegulatorLowerBound

/-! # Collected results: Number-field regulator lower bounds in terms of the discriminant -/

open Cslib.ForMathlib.NumberTheory in
register_result "number-field-regulator-lower-bound" where
  title := "Number-field regulator lower bounds in terms of the discriminant"
  topic := "number theory"
  sources := [
    { paper := AkhtariVaaler2022,
      theorem := "Theorem 1.1 (eq. (1.6)), eq. (1.2), eqs. (1.3)–(1.4), and real quadratic bound",
      locator := "arXiv:2112.15268v2, Section 1, pp. 1–2 (using eqs. (3.2), (5.7), (5.13), \
        (5.15), (5.17), (6.1), and (6.14))" }
  ]
  theorems := [
    RegulatorLowerBound.akhtariVaaler_regulator_lower_bound,
    RegulatorLowerBound.silverman_regulator_lower_bound,
    RegulatorLowerBound.quadratic_totallyReal_regulator_ge,
    RegulatorLowerBound.rank_lt_of_not_isCMField
  ]
  corollaries := [
    RegulatorLowerBound.maxSubfieldUnitRank_lt_rank,
    RegulatorLowerBound.maxSubfieldUnitRank_eq_of_isCMField,
    RegulatorLowerBound.exists_units_prod_finrank_mul_absLogHeight₁_le,
    RegulatorLowerBound.absLogHeight₁_ge_discr_div,
    RegulatorLowerBound.log_abs_discr_tower_le,
    RegulatorLowerBound.absLogHeight₁_ge_voutier
  ]
  review := .recorded
  reviewNote := "Verified firsthand on 2026-12-20 UTC against the rendered 16-page arXiv \
    preprint AkhtariVaaler2022 (arXiv:2112.15268v2, Section 1 pp. 1–2 for eq. (1.2), Silverman \
    eqs. (1.3)–(1.4), Theorem 1.1 eq. (1.6), and the real quadratic bound; eqs. (3.2), (5.7), \
    (5.13), (5.15), (5.17), (6.1), and (6.14)); awaits independent non-author/human six-point \
    audit."
  scope := "Formalizes unconditionally: (1) Akhtari–Vaaler Theorem 1.1 (eq. (1.6)) for all \
    non-CM number fields K of degree d ≥ 3 with γ_d |discr K| > 1 (γ_d = d^(-d)), bounding \
    Reg(K) from below by ((2r)!/(r!)^3) (log log d / (2 log d))^(3 ρ(K)) \
    (log(γ_d |discr K|) / (4d))^(r - ρ(K)), where r = Units.rank K and \
    ρ(K) = maxSubfieldUnitRank K = max { Units.rank k' : k' ⊊ K } (eq. (1.2)); \
    (2) Silverman's inequality (eqs. (1.3)–(1.4)) strictly: \
    2^(-4 d^2) (log(γ_d |discr K|))^(r - ρ(K)) < Reg(K) with \
    γ_d = d^(-d^log₂(8d)) for all number fields of degree d ≥ 2 (CM and non-CM) with \
    γ_d |discr K| > 1; (3) the totally real quadratic bound (1/2) log(|discr K| / 4) ≤ Reg(K); \
    and (4) rank_lt_of_not_isCMField showing every strict subfield of a non-CM number field \
    has strictly smaller unit rank. Supporting modules formalize Voutier's algebraic-number \
    height lower bound absLogHeight₁_ge_voutier ((1/4)(log log d / log d)^3 ≤ d h(α) via \
    Cantor–Straus/Dobrowolski–Voutier interpolation and Chebyshev ψ bounds from \
    RosserSchoenfeld), the Arakelov height-discriminant tower bounds, and Minkowski's second \
    theorem on the Dirichlet log-space height seminorm unit ball of volume (2r)! / (r!)^3. \
    Akhtari–Vaaler Theorem 1.2 (eq. (1.8), which invokes Friedman's numerical regulator bound) \
    and direct inspection of the 1984 Silverman / 1996 Voutier journal PDFs are out of scope."
