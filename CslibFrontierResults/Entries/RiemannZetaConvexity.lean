/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofConvexity
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.RademacherBounds
import CslibFrontier.Foundations.NumberTheory.RiemannZetaConvexity

/-!
# Collected results: Rademacher strip convexity, Gamma ratios, and Riemann zeta convexity bounds
-/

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
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_lt
  ]
  review := .recorded
  reviewNote := "Locators inspected visually against the GDZ PDF (PDF pp. 2–7 = printed \
    pp. 192–197); awaits outside-authoring-fleet review."
  scope := "Formalizes Theorem 1 (strip interpolant φ for γ ≤ δ with |φ(a+it)| = \
    |Q+a+it|^γ, |φ(b+it)| = |Q+b+it|^δ, |Q+s|^L(σ) ≤ |φ(s)|, and logarithmic exponent growth; \
    Rademacher §2 calls φ regular analytic on the closed strip a ≤ s.re ≤ b, whereas Lean's \
    DiffContOnCl proves analyticity on the open strip {s : ℂ | a < s.re ∧ s.re < b} and \
    continuity on the closed strip a ≤ s.re ≤ b), Theorem 2 (β ≤ α convexity bound under \
    Mathlib's c < π / (b - a) double-exponential growth or its narrower quadratic-exponential \
    growth wrapper), and Theorem 2a (α < β with explicit factor \
    M_Q^2 = (max (((Q + a) / (Q + b)) ^ α) (((Q + b) / (Q + a)) ^ β)) ^ 2, eq. (4.3)). \
    Uses the one-sided zero-right-boundary helper `exists_strip_harmonic_holomorphic_extension` \
    in StripPoissonExtension.lean (eqs. (2.4)–(2.7) and (2.51)–(2.53) specialized to zero on \
    Re z = 1 under continuous bounded derivative and logarithmic vertical growth on Re z = 0)."

register_result "gamma-ratio-rademacher-bounds" where
  title := "Rademacher's Gamma-ratio bounds on vertical strips"
  topic := "special functions"
  sources := [
    { paper := Rademacher1959,
      theorem := "§5, Lemmas 1–3, eqs. (5.1), (5.3), and (5.4) \
        (Lemma 2 display misprinted as (5.4) on p. 198)",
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
  scope := "Proves §5 Lemma 1 eq. (5.1) (norm_gamma_one_sub_div_two_le, 0 ≤ Q), Lemma 2 eq. \
    (5.3) (norm_gamma_one_sub_div_two_le_of_half_le, 1/2 ≤ Q; printed p. 198 mislabels the \
    display as (5.4) though its proof and remark call it (5.3)), and Lemma 3 eq. (5.4) \
    (norm_gamma_one_sub_div_le, 0 ≤ Q; also labeled (5.4) on p. 198) on -1/2 ≤ s.re ≤ 1/2. \
    Denominator-pole convention: throughout -1/2 ≤ s.re ≤ 1/2 (for 0 ≤ Q, resp. 1/2 ≤ Q), \
    the numerator arguments (Q + 1 - s) / 2 and Q + 1 - s have positive real part, so Lean's \
    x / 0 = 0 at a denominator pole (e.g. Q = 0, s = 0 in Lemmas 1/3; Q = 1/2, s = -1/2 in \
    Lemma 2, where both sides are 0) agrees with reciprocal-Gamma continuation 1 / Γ = 0."

register_result "riemann-zeta-convexity" where
  title := "Rademacher convexity bounds on vertical strips for the Riemann zeta function"
  topic := "number theory"
  sources := [
    { paper := Rademacher1959,
      theorem := "§7, Theorem 4 (case K = ℚ), eqs. (7.1)–(7.4)",
      locator := "Math. Z. 72 (1959), pp. 199–200 (PDF pp. 9–10)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_LFunctionTrivChar₁_le_rademacher,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_rademacher
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_sub_one_mul_riemannZeta_le_rademacher,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_convex_log,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_of_strip_eps
  ]
  review := .recorded
  reviewNote := "Locators inspected visually against the GDZ PDF (PDF pp. 9–10 = printed \
    pp. 199–200); awaits outside-authoring-fleet review."
  scope := "Specializes Rademacher (1959) §7 Theorem 4 to K = ℚ (n = 1, r₁ = 1, r₂ = 0, d = 1) \
    on -η ≤ s.re ≤ 1 + η for 0 < η ≤ 1 / 2. DirichletCharacter.LFunctionTrivChar₁ 1 is the \
    entire pole-removed function with value 1 at s = 1, whereas Lean's raw product \
    (s - 1) * riemannZeta s has value 0 at s = 1; hence norm_LFunctionTrivChar₁_le_rademacher \
    and norm_riemannZeta_le_rademacher (excluding the pole s ≠ 1) are the main theorems, while \
    norm_sub_one_mul_riemannZeta_le_rademacher is listed under corollaries alongside the \
    critical-strip estimates norm_riemannZeta_le_convex_log \
    (72 * log |t| * |t|^((1-σ)/2)) and norm_riemannZeta_le_of_strip_eps \
    ((27/ε) * |t|^((1-σ)/2 + ε)). Both main bounds match the Theorem 4 exponent \
    (1 + η - s.re) / 2 from eq. (7.4) and retain the sharper pre-rounded factor \
    ((1 + η) / (1 - η)) ^ ((1 + η - s.re) / (1 + 2 * η)) (which is ≤ 3 on the strip)."
