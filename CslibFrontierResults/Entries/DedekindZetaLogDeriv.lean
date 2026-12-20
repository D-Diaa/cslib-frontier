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
# Collected results: Dedekind zeta log-derivative, domination, and 3-4-1 positivity
-/

register_result "dedekind-zeta-logderiv-and-nonvanishing" where
  title := "Dedekind zeta log-derivative, [K : ℚ] domination, and 3-4-1 positivity"
  topic := "number theory"
  sources := [
    { paper := Landau1903,
      theorem :=
        "Part I § 1 eq. (9); Part II § 1 eq. (53), § 2",
      locator :=
        "Math. Ann. 56 (1903), pp. 648–649 (PDF pp. 5–6), pp. 667–668 (PDF pp. 24–25)" },
    { paper := Kadiri2012,
      theorem :=
        "Section 2, eq. (2.4) (real-part identity), and Section 2.1.1, eqs. (2.5)–(2.6) \
        (with κ = 0, arbitrary σ > 1, arbitrary real t, and general nonnegative cosine \
        polynomials)",
      locator :=
        "Int. J. Number Theory 8 (2012), 125–147 / arXiv:1106.1868v1, pp. 4–5" }
  ]
  theorems := [
    logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal,
    logDeriv_dedekindZeta_eq_neg_tsum_primePow,
    norm_logDeriv_dedekindZeta_le_re,
    re_neg_logDeriv_dedekindZeta_trigPoly_nonneg,
    re_neg_logDeriv_dedekindZeta_three_four_one_nonneg,
    norm_dedekindZeta_three_four_one
  ]
  corollaries := [
    tsum_vonMangoldtIdeal_dvd,
    dedekindZeta_eq_exp_tsum_neg_log,
    dedekindZeta_ne_zero_of_one_lt_re,
    norm_dedekindZeta_le_riemannZeta_pow,
    norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul
  ]
  review := .recorded
  reviewNote := "Primary source PDFs inspected visually page-by-page across cited sections: \
    Landau1903 GDZ scan (PPN235181684_0056/LOG_0045, 27 pages, SHA-256 \
    d893fa8837a60f9409293cc28372d6e255417ed82e23c5541fd736c2cd7b618d, Part I § 1 pp. 648–649 / \
    PDF pp. 5–6 and Part II § 1–2 pp. 667–668 / PDF pp. 24–25) and Kadiri2012 arXiv:1106.1868v1 \
    PDF (19 pages, dated March 26, 2022, SHA-256 \
    8c20f3fc7b27d080e97b1304bcf95f54cbf905fba59fbf1a3f0dc4d3e78d368, § 2 pp. 4–5 / PDF pp. 4–5); \
    journal bibliographic metadata for Kadiri2012 verified via Crossref DOI record. Awaits \
    outside-authoring-fleet source review."
  scope := "For any number field K and s : ℂ with 1 < s.re, \
    logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal and \
    logDeriv_dedekindZeta_eq_neg_tsum_primePow prove the complex logarithmic-derivative Dirichlet \
    series identities deriv (dedekindZeta K) s / dedekindZeta K s = \
    -∑' I, vonMangoldtIdeal K I * (Ideal.absNorm I) ^ (-s) and \
    -∑' P k, Real.log (Ideal.absNorm P.asIdeal) * (Ideal.absNorm P.asIdeal) ^ (-(k + 1) * s) \
    (Landau1903 Part II § 2, p. 668, written over integral ideals rather than rational integers \
    L_K(n)). norm_logDeriv_dedekindZeta_le_re proves ‖ζ_K'(s)/ζ_K(s)‖ ≤ -(ζ_K'(s.re)/ζ_K(s.re)).re \
    (Landau1903 Part II § 1 eq. (53), p. 667). \
    re_neg_logDeriv_dedekindZeta_trigPoly_nonneg and \
    re_neg_logDeriv_dedekindZeta_three_four_one_nonneg formalize the real-part identity \
    Kadiri2012 § 2 eq. (2.4) (p. 4, the real-part consequence of Landau's complex series for \
    -Re(ζ_K'/ζ_K(s) - κ ζ_K'/ζ_K(s_1))) and trigonometric positivity § 2.1.1 eqs. (2.5)–(2.6) \
    (p. 5), with material differences from Kadiri2012: Kadiri fixes κ = 1/√5 (Stechkin shift), \
    assumes the standing range 1 < σ < 1.15, applies eqs. (2.5)–(2.6) at t = γ_0 (the ordinate of \
    a zero), and assumes all cosine coefficients a_k > 0, whereas Lean proves \
    re_neg_logDeriv_dedekindZeta_trigPoly_nonneg for κ = 0, all σ > 1, arbitrary real t : ℝ, and \
    arbitrary real coefficients a_k of either sign whose trigonometric polynomial \
    ∑ k, a_k cos(k θ) is nonnegative (for example, admitting 1 - cos θ). \
    norm_dedekindZeta_three_four_one gives the magnitude inequality \
    1 ≤ ‖ζ_K(σ)‖^3 * ‖ζ_K(σ + t*I)‖^4 * ‖ζ_K(σ + 2*t*I)‖ via the Euler-product logarithm \
    (number-field counterpart of Landau1903 Part I § 1 pp. 648–649). \
    The conditional boundary non-vanishing lemma dedekindZeta_extension_ne_zero_of_re_eq_one in \
    LogDerivAndNonvanishing.lean is excluded from registration because unconditional Re(s) = 1 \
    non-vanishing (Landau1903 Part II Introduction fact 2) awaits analytic continuation of \
    NumberField.dedekindZeta. Standard derived corollaries (tsum_vonMangoldtIdeal_dvd, \
    dedekindZeta_eq_exp_tsum_neg_log, dedekindZeta_ne_zero_of_one_lt_re, \
    norm_dedekindZeta_le_riemannZeta_pow, \
    norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul) are formalized directly from the \
    prime-splitting inertia identity rather than cited as verbatim numbered statements in \
    Landau1903 or Kadiri2012."
