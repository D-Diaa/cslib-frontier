/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.LogDerivAndNonvanishing

open Cslib.ForMathlib.NumberTheory.DedekindZeta

/-!
# Collected results: Dedekind zeta log-derivative, 3-4-1 positivity, and boundary non-vanishing
-/

register_result "dedekind-zeta-logderiv-and-nonvanishing" where
  title := "Dedekind zeta log-derivative, 3-4-1 positivity, and Re(s) = 1 non-vanishing"
  topic := "number theory"
  sources := [
    { paper := Landau1903,
      theorem :=
        "Part I § 1 eq. (9) & fn. *; Part II Intro fact 2, § 1 eq. (53), § 2",
      locator :=
        "Math. Ann. 56 (1903), pp. 648–649 (PDF pp. 5–6), pp. 666–668 (PDF pp. 23–25)" },
    { paper := Kadiri2012,
      theorem :=
        "Section 2, eqs. (2.3)–(2.4), and Section 2.1.1, eqs. (2.5)–(2.6) (with κ = 0)",
      locator :=
        "Int. J. Number Theory 8 (2012), 125–147 / arXiv:1106.1868v1, pp. 4–5" }
  ]
  theorems := [
    logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal,
    logDeriv_dedekindZeta_eq_neg_tsum_primePow,
    norm_logDeriv_dedekindZeta_le_re,
    re_neg_logDeriv_dedekindZeta_trigPoly_nonneg,
    re_neg_logDeriv_dedekindZeta_three_four_one_nonneg,
    norm_dedekindZeta_three_four_one,
    dedekindZeta_extension_ne_zero_of_re_eq_one
  ]
  corollaries := [
    tsum_vonMangoldtIdeal_dvd,
    dedekindZeta_eq_exp_tsum_neg_log,
    dedekindZeta_ne_zero_of_one_lt_re,
    sum_inertiaDeg_primesOver_le_finrank,
    norm_dedekindZeta_le_riemannZeta_pow,
    norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul
  ]
  review := .recorded
  reviewNote := "Primary source PDFs inspected visually page-by-page across cited sections: \
    Landau1903 GDZ scan (PPN235181684_0056/LOG_0045, 27 pages, SHA-256 \
    d893fa8837a60f9409293cc28372d6e255417ed82e23c5541fd736c2cd7b618d, Part I § 1 pp. 648–649 / \
    PDF pp. 5–6 and Part II pp. 665–668 / PDF pp. 22–25) and Kadiri2012 arXiv:1106.1868v1 PDF \
    (19 pages, dated March 26, 2022, SHA-256 \
    8c20f3fc7b27d080e97b1304bcf95f54cbf905fba59fbf1a3f0dc4d3e78d368, § 2 pp. 4–5 / PDF pp. 4–5); \
    journal bibliographic metadata for Kadiri2012 verified via Crossref DOI record. Awaits \
    outside-authoring-fleet source review."
  scope := "For any number field K and s : ℂ with 1 < s.re, \
    logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal and \
    logDeriv_dedekindZeta_eq_neg_tsum_primePow prove that \
    deriv (dedekindZeta K) s / dedekindZeta K s equals \
    -∑' I, vonMangoldtIdeal K I * (Ideal.absNorm I) ^ (-s) and \
    -∑' P k, Real.log (Ideal.absNorm P.asIdeal) * (Ideal.absNorm P.asIdeal) ^ (-(k + 1) * s) \
    (Landau1903 Part II § 2, p. 668, written over integral ideals rather than rational integers \
    L_K(n), and Kadiri2012 § 2 eq. (2.4) at κ = 0). norm_logDeriv_dedekindZeta_le_re proves \
    ‖ζ_K'(s)/ζ_K(s)‖ ≤ -(ζ_K'(s.re)/ζ_K(s.re)).re (Landau1903 Part II § 1 eq. (53), p. 667). \
    re_neg_logDeriv_dedekindZeta_trigPoly_nonneg and \
    re_neg_logDeriv_dedekindZeta_three_four_one_nonneg formalize Kadiri2012 § 2.1.1 eqs. \
    (2.5)–(2.6) (p. 5) specialized to κ = 0 (without the Stechkin/real-zero shift \
    κ ζ_K'/ζ_K(s_1) or explicit zero-free region constants). norm_dedekindZeta_three_four_one \
    gives the magnitude inequality 1 ≤ ‖ζ_K(σ)‖^3 * ‖ζ_K(σ + t*I)‖^4 * ‖ζ_K(σ + 2*t*I)‖ via \
    the Euler-product logarithm (number-field counterpart of Landau1903 Part I § 1 pp. 648–649). \
    dedekindZeta_extension_ne_zero_of_re_eq_one proves Z s ≠ 0 for s.re = 1, s ≠ 1 conditionally \
    for any extension Z agreeing with dedekindZeta K on 1 < s.re, complex differentiable on \
    {s.re = 1} \\ {1}, with a finite limit of (s - 1) * Z s along 𝓝[≠] 1 (matching analytic \
    continuation such as PR #18907's zetaContinuation). Standard derived corollaries \
    (tsum_vonMangoldtIdeal_dvd, dedekindZeta_eq_exp_tsum_neg_log, \
    dedekindZeta_ne_zero_of_one_lt_re, sum_inertiaDeg_primesOver_le_finrank, \
    norm_dedekindZeta_le_riemannZeta_pow, \
    norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul) are formalized directly from the \
    prime-splitting inertia identity rather than cited as verbatim numbered statements in \
    Landau1903 or Kadiri2012."
