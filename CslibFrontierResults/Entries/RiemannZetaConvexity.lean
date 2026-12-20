/-
Copyright (c) 2026 Preston Walker, PrimeNumberTheoremAnd contributors, Abdulrahman Diaa.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Preston Walker, PrimeNumberTheoremAnd contributors, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.StripPoissonExtension
import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofConvexity
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.RademacherBounds
import CslibFrontier.Foundations.NumberTheory.RiemannZetaConvexity

/-!
# Collected results: Rademacher strip convexity, Gamma ratios, and Riemann zeta convexity bounds
-/

register_result "strip-poisson-extension" where
  title := "Harmonic-holomorphic strip extension via the Poisson kernel"
  topic := "complex analysis"
  sources := [
    { paper := Rademacher1959,
      theorem := "§2, eqs. (2.4)–(2.7) (Poisson integral Dirichlet extension on the unit strip)",
      locator := "Math. Z. 72 (1959), pp. 192–194 (PDF pp. 2–4)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.exists_strip_harmonic_holomorphic_extension
  ]
  review := .recorded
  reviewNote := "Locators inspected visually against the GDZ PDF (14 pp., SHA-256 \
    4a665740901fa6534818e9428d5dc54748f95910969e9074a099bee1eb7ecad6, PDF pp. 2–4 = printed \
    pp. 192–194); awaits outside-authoring-fleet review."
  scope := "Constructs a continuous function h : ℂ → ℂ holomorphic on {0 < z.re ∧ z.re < 1} \
    whose real part equals f(t) on Re z = 0, vanishes on Re z = 1, and satisfies \
    |(h z).re| ≤ K * (1 + Real.log (1 + |z.im|)) on 0 ≤ z.re ≤ 1, assuming continuous bounded \
    derivative f' and |f t| ≤ C * (1 + Real.log (1 + |t|))."

register_result "phragmen-lindelof-convexity" where
  title := "Rademacher's Phragmen-Lindelof convexity theorem on vertical strips"
  topic := "complex analysis"
  sources := [
    { paper := Rademacher1959,
      theorem := "§§2–4, Theorems 1, 2, and 2a (eqs. (2.1)–(2.33), (3.1)–(3.4), (4.1)–(4.7))",
      locator := "Math. Z. 72 (1959), pp. 192–197 (PDF pp. 2–7)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.rademacher_strip_interpolant,
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow,
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth,
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_lt,
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_lt_of_quadratic_exp_growth
  ]
  review := .recorded
  reviewNote := "Locators inspected visually against the GDZ PDF (PDF pp. 2–7 = printed \
    pp. 192–197); awaits outside-authoring-fleet review."
  scope := "Formalizes Theorem 1 (analytic strip interpolant φ for γ ≤ δ with |φ(a+it)| = \
    |Q+a+it|^γ, |φ(b+it)| = |Q+b+it|^δ, |Q+s|^L(σ) ≤ |φ(s)|, and logarithmic exponent growth), \
    Theorem 2 (β ≤ α convexity bound for shifted power boundary bounds under Mathlib's \
    c < π / (b - a) double-exponential growth or quadratic-exponential growth), and Theorem 2a \
    (α < β with explicit factor M_Q^2 = (((Q + b) / (Q + a)) ^ (β - α)) ^ 2)."

register_result "gamma-ratio-rademacher-bounds" where
  title := "Rademacher's Gamma-ratio bounds on vertical strips"
  topic := "special functions"
  sources := [
    { paper := Rademacher1959,
      theorem := "§5, Lemmas 1–3, eqs. (5.1), (5.3), and (5.4)",
      locator := "Math. Z. 72 (1959), pp. 197–198 (PDF pp. 7–8)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le_of_half_le,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_le
  ]
  review := .recorded
  reviewNote := "Locators inspected visually against the GDZ PDF (PDF pp. 7–8 = printed \
    pp. 197–198); awaits outside-authoring-fleet review."
  scope := "Proves eq. (5.1) (Lemma 1, 0 ≤ Q), eq. (5.3) (Lemma 2, 1/2 ≤ Q), and eq. (5.4) \
    (Lemma 3, 0 ≤ Q) on -1/2 ≤ s.re ≤ 1/2 directly from norm_le_on_closed_strip_of_convex_rpow\
    _of_quadratic_exp_growth and Euler's reflection formula."

register_result "riemann-zeta-convexity" where
  title := "Rademacher convexity bounds on vertical strips for the Riemann zeta function"
  topic := "number theory"
  sources := [
    { paper := Rademacher1959,
      theorem := "§7, Theorem 4 (case K = ℚ), eqs. (7.1)–(7.4)",
      locator := "Math. Z. 72 (1959), pp. 199–200 (PDF pp. 9–10)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_sub_one_mul_riemannZeta_le_rademacher,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_rademacher,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_convex_log,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_of_strip_eps,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_lt_linear_im_on_strip,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_ratio_le_on_verticalLine
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_real_of_one_lt_re,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_eq_mul_gamma_ratio
  ]
  review := .recorded
  reviewNote := "Locators inspected visually against the GDZ PDF (PDF pp. 9–10 = printed \
    pp. 199–200); norm_riemannZeta_ratio_le_on_verticalLine adapts ZetaFixedLowerBound from \
    AlexKontorovich/PrimeNumberTheoremAnd (StrongPNT.lean, commit \
    471f10c8164d59ed782680c5cd5d884e632e43c9, Apache-2.0, Preston Walker); awaits \
    outside-authoring-fleet review."
  scope := "Specializes Rademacher (1959) §7 Theorem 4 to K = ℚ (n = 1, r₁ = 1, r₂ = 0, d = 1) on \
    -η ≤ s.re ≤ 1 + η for 0 < η ≤ 1 / 2. norm_sub_one_mul_riemannZeta_le_rademacher and \
    norm_riemannZeta_le_rademacher match the Theorem 4 exponent (1 + η - s.re) / 2 from eq. (7.4) \
    and retain the sharper pre-rounded factor \
    ((1 + η) / (1 - η)) ^ ((1 + η - s.re) / (1 + 2 * η)) \
    (which is ≤ 3 on the strip) prior to the final step to eq. (7.4). Also derives critical-strip \
    bounds norm_riemannZeta_le_convex_log (72 * log |t| * |t|^((1-σ)/2)), \
    norm_riemannZeta_le_of_strip_eps ((27/ε) * |t|^((1-σ)/2 + ε)), and \
    norm_riemannZeta_lt_linear_im_on_strip (‖ζ s‖ < |s.im| for 2^28 ≤ |s.im|), plus the \
    auxiliary functional-equation modulus identity norm_riemannZeta_eq_mul_gamma_ratio \
    (requiring Complex.Gamma (s / 2) ≠ 0, s ≠ 0, s.re < 1) and the vertical-line \
    Euler-product lower bound norm_riemannZeta_ratio_le_on_verticalLine (not in Rademacher 1959; \
    adapted from PrimeNumberTheoremAnd)."
