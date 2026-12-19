/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.MeasureTheory.Integral.MinkowskiIntegral
import CslibFrontier.Foundations.Analysis.Fourier.BecknerTwoPoint

/-! # Beckner's complex two-point inequality and product kernel tensorization -/

register_result "beckner-product-kernel-tensorization" where
  title := "Minkowski integral inequality and product kernel operator tensorization"
  topic := "probability"
  sources := [
    { paper := Beckner1975,
      theorem := "Lemma 2",
      locator := "PNAS 72(2), Feb 1975, p. 639 (DOI: 10.1073/pnas.72.2.638)" }
  ]
  theorems := [
    Cslib.ForMathlib.MeasureTheory.lintegral_rpow_lintegral_le_lintegral_lintegral_rpow,
    Cslib.ForMathlib.MeasureTheory.lintegral_eLpNorm_rpow_le_lintegral_eLpNorm_rpow,
    Cslib.ForMathlib.MeasureTheory.eLpNorm_kernelOp_prod_le
  ]
  review := .recorded
  scope := "Proves Minkowski's integral inequality for ℝ≥0∞-valued functions (1 ≤ r) and the \
    iterated eLpNorm commutation bound (0 < p ≤ q) on s-finite spaces (with footnote † in \
    Beckner 1975 citing E. M. Stein 1970, p. 271 for Minkowski's integral inequality), and derives \
    Beckner's Lemma 2 product kernel estimate (eLpNorm_kernelOp_prod_le) over an RCLike scalar \
    field 𝕜 for a single AEStronglyMeasurable input f under joint kernel measurability (hK₁, hK₂), \
    single-factor L^p → L^q bounds on Integrable inputs (hT₁, hT₂), and explicit Fubini and \
    iterated integrability assumptions (hFubini, hInt₁, hInt₂), rather than a full \
    L^p(μ₁.prod μ₂) operator extension."

register_result "beckner-two-point" where
  title := "Beckner's complex two-point inequality"
  topic := "probability"
  sources := [
    { paper := Beckner1975,
      theorem := "Lemma 1 (eq. [9])",
      locator := "PNAS 72(2), Feb 1975, p. 639, eq. [9] (DOI: 10.1073/pnas.72.2.638)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.Fourier.norm_add_mul_I_sqrt_twoPoint_le,
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_twoPointOp_le
  ]
  review := .recorded
  scope := "Covers Beckner's complex two-point inequality on uniform Bool space \
    (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) for all 1 < p ≤ 2 with Hölder \
    conjugate q and ω = i √(p - 1), in both scalar form (norm_add_mul_I_sqrt_twoPoint_le) and \
    operator form (eLpNorm_twoPointOp_le), matching Beckner (1975) Lemma 1's complex-valued \
    and balanced binary domain."
