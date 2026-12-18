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

register_result "bessel-zeros-sonin-hurwitz" where
  title := "Real Bessel functions, Poisson integral, Sonin energy, first zeros, and interlacing"
  topic := "special functions"
  sources := [
    { paper := Sonin1880, theorem := "§I eqs. (2)–(3), §II eq. (40) & No. 26, §V overview",
      locator := "Math. Ann. 16 (1880), pp. 1–2, 27 (GDZ PDF PPN235181684_0016)" },
    { paper := Hurwitz1889, theorem := "Eqs. (1)–(3) and §5 reality of real-index roots",
      locator := "Math. Ann. 33 (1889), pp. 246–247, 256 (GDZ PDF PPN235181684_0033)" }
  ]
  theorems := [
    Cslib.ForMathlib.Bessel.antitoneOn_soninEnergy,
    Cslib.ForMathlib.Bessel.firstBesselZero_spec,
    Cslib.ForMathlib.Bessel.firstBesselDerivZero_spec,
    Cslib.ForMathlib.Bessel.firstBesselZero_lt_succ,
    Cslib.ForMathlib.Bessel.firstBesselDerivZero_zero_eq
  ]
  corollaries := [
    Cslib.ForMathlib.Bessel.besselODE,
    Cslib.ForMathlib.Bessel.besselJReal_poisson_integral,
    Cslib.ForMathlib.Bessel.integral_sqrt_one_sub_sq_mul_cos,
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
  scope := "Covers besselJReal ν x = (Complex.besselJ ν x).re for ν : ℝ (and all x : ℝ \
    for ν : ℤ), differential recurrences, Bessel's ODE on (0, ∞) (everywhere on ℝ for ν : ℤ), \
    the Poisson integral representation for ν > -1/2 and a > 0 together with the ν = 1 \
    semicircle cosine integral, Sonin energy antitone monotonicity on (ν, ∞) for ν ≥ 0, \
    existence and positivity on (0, j_{ν,1}) (including > ν for ν > 0), first derivative zero \
    j'_{ν,1} with ν < j'_{ν,1} < j_{ν,1} < j_{ν+1,1} (ν > 0) and j_{ν,1} < j_{ν+1,1} (ν ≥ 0), \
    j'_{0,1} = j_{1,1}, and rational enclosures j_{0,1} ∈ (2.40, 2.41), \
    j_{1,1} ∈ (3.83, 3.84), j'_{1,1} ∈ (1.84, 1.85). Sonin 1880 proves the recurrences and \
    Poisson integral; Sonin-type energy monotonicity and Rolle/Sturm interlacing are proved \
    directly from Bessel's ODE and derivative recurrences."
