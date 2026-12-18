/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.SpecialFunctions.BesselIntegrals
import CslibFrontier.Foundations.Analysis.SpecialFunctions.BesselZeros

/-!
# Real Bessel Functions, Poisson Integral, Sonin Energy, First Zeros, and Interlacing
-/

register_result "bessel-integrals-sonin" where
  title := "Real Bessel functions, recurrences, differential equation, and Poisson integral"
  topic := "special functions"
  sources := [
    { paper := Sonin1880,
      theorem := "§I No. 1 eqs. (2)–(3), §II No. 9 eq. (40) & No. 26, §V eq. (85)",
      locator := "Math. Ann. 16 (1880), pp. 2, 11, 26–27, 66 (GDZ PDF PPN235181684_0016)" }
  ]
  theorems := [
    Cslib.ForMathlib.Bessel.besselODE,
    Cslib.ForMathlib.Bessel.besselJReal_poisson_integral
  ]
  corollaries := [
    Cslib.ForMathlib.Bessel.integral_sqrt_one_sub_sq_mul_cos
  ]
  review := .recorded
  scope := "Covers besselJReal ν x = (Complex.besselJ ν x).re for ν : ℝ (principal-branch real \
    part for x < 0, ν ∉ ℤ; real for all x : ℝ when ν : ℤ), three-term recurrence for all \
    ν x : ℝ, differential recurrences, Bessel's ODE on (0, ∞) (everywhere on ℝ for ν : ℤ), \
    and the Poisson integral representation for ν > -1/2 and a > 0 together with the ν = 1 \
    semicircle cosine integral. Split into a separate entry from bessel-zeros-sonin-hurwitz \
    because register_result requires theorems in one entry to share a single defining module."

register_result "bessel-zeros-sonin-hurwitz" where
  title := "Sonin energy monotonicity, first zeros, and interlacing for real Bessel functions"
  topic := "special functions"
  sources := [
    { paper := Sonin1880,
      theorem := "§I No. 1 eqs. (2)–(3), §II No. 9 eq. (40), §V eq. (85)",
      locator := "Math. Ann. 16 (1880), pp. 2, 11, 66 (GDZ PDF PPN235181684_0016)" },
    { paper := Hurwitz1889, theorem := "Eqs. (1)–(3) and p. 246 overview of real zeros",
      locator := "Math. Ann. 33 (1889), pp. 246–247 (GDZ PDF PPN235181684_0033)" }
  ]
  theorems := [
    Cslib.ForMathlib.Bessel.antitoneOn_soninEnergy,
    Cslib.ForMathlib.Bessel.firstBesselZero_spec,
    Cslib.ForMathlib.Bessel.firstBesselDerivZero_spec,
    Cslib.ForMathlib.Bessel.firstBesselZero_lt_succ
  ]
  corollaries := [
    Cslib.ForMathlib.Bessel.firstBesselDerivZero_zero_eq,
    Cslib.ForMathlib.Bessel.besselJReal_sq_add_deriv_sq_pos,
    Cslib.ForMathlib.Bessel.besselJReal_pos_of_Ioo_firstBesselZero,
    Cslib.ForMathlib.Bessel.strictMonoOn_besselJReal_firstBesselDerivZero,
    Cslib.ForMathlib.Bessel.firstBesselZero_zero_gt,
    Cslib.ForMathlib.Bessel.firstBesselZero_zero_lt,
    Cslib.ForMathlib.Bessel.firstBesselZero_one_gt,
    Cslib.ForMathlib.Bessel.firstBesselZero_one_lt,
    Cslib.ForMathlib.Bessel.firstBesselDerivZero_one_gt,
    Cslib.ForMathlib.Bessel.firstBesselDerivZero_one_lt
  ]
  review := .recorded
  scope := "Covers Sonin energy antitone monotonicity on (ν, ∞) for ν ≥ 0, non-simultaneous \
    vanishing, existence and positivity on (0, j_{ν,1}) with ν < j_{ν,1} for ν ≥ 0, first \
    derivative zero j'_{ν,1} with ν < j'_{ν,1} and J_ν'(j'_{ν,1}) = 0 for ν ≥ 0, \
    ν < j'_{ν,1} < j_{ν,1} for ν > 0, j_{ν,1} < j_{ν+1,1} for ν ≥ 0, j'_{0,1} = j_{1,1}, and \
    rational enclosures j_{0,1} ∈ (2.40, 2.41), j_{1,1} ∈ (3.83, 3.84), \
    j'_{1,1} ∈ (1.84, 1.85). Sonin-type energy monotonicity and Rolle/Sturm interlacing are \
    proved directly from Bessel's ODE and derivative recurrences. This formalization works \
    strictly on (0, ∞) for ν ≥ 0 and proves no exclusion of non-real complex zeros; Hurwitz \
    1889 §5 (pp. 256–257, reality of all complex roots for n > -2) is unformalized background."
