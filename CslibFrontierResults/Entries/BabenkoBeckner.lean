/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.BecknerTwoPoint
import CslibFrontier.Foundations.Analysis.Fourier.MehlerHermite
import CslibFrontier.Foundations.Analysis.Fourier.BabenkoBeckner

/-! # Babenko–Beckner sharp Hausdorff–Young inequality -/

register_result "beckner-two-point-tensorization" where
  title := "Complex two-point inequality and product kernel operator tensorization"
  topic := "probability"
  sources := [
    { paper := Beckner1975,
      theorem := "Lemma 1 (eq. [9]) and Lemma 2",
      locator := "PNAS 72(2), Feb 1975, p. 639 (DOI: 10.1073/pnas.72.2.638)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.Fourier.norm_add_mul_I_sqrt_twoPoint_le,
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_kernelOp_prod_le
  ]
  review := .recorded
  scope := "Covers Beckner's complex two-point inequality on balanced Bernoulli space for all \
    1 < p ≤ 2 with Hölder conjugate q (norm_add_mul_I_sqrt_twoPoint_le and eLpNorm_twoPointOp_le) \
    and the Lemma 2 product kernel estimate for 0 < p ≤ q (eLpNorm_kernelOp_prod_le) on \
    σ-finite product spaces for a single AEStronglyMeasurable input f under joint kernel \
    measurability (hK₁, hK₂), single-factor L^p → L^q bounds on Integrable inputs (hT₁, hT₂), \
    and explicit Fubini and iterated integrability assumptions (hFubini, hInt₁, hInt₂), rather \
    than a full L^p(μ₁.prod μ₂) operator extension. Restricted to two-factor binary tensor \
    products (iterated by induction on dimension elsewhere) and complex-valued functions."

register_result "beckner-mehler-hermite-contraction" where
  title := "Complex Mehler–Hermite L^p to L^{p'} contraction"
  topic := "probability"
  sources := [
    { paper := Beckner1975,
      theorem := "Theorem 2 (eqs. [7]–[8])",
      locator := "PNAS 72(2), Feb 1975, pp. 638–640, eqs. [7]–[8] \
        (DOI: 10.1073/pnas.72.2.638)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_mehlerOp_le,
    Cslib.ForMathlib.Analysis.Fourier.norm_mehlerCLM_le
  ]
  review := .recorded
  scope := "Proves Beckner's Theorem 2 Gaussian Mehler contraction for ω = i √(p - 1) from L^p \
    to L^q (p⁻¹ + q⁻¹ = 1) with respect to the standard Gaussian measure stdGaussian. The full \
    L^p operator version (norm_mehlerCLM_le and mehlerCLM_poly via continuous linear extension \
    mehlerCLM from dense polynomials) covers all 1 < p ≤ 2 (including the p = 2 L² contraction). \
    The pointwise integral lemmas mehlerCLM_eq_mehlerOp_of_memLp_two and eLpNorm_mehlerOp_le \
    are the restricted integral version, assuming 1 < p < 2 and MemLp f 2 stdGaussian (which \
    is strictly stronger than L^p for p < 2) so the complex Mehler kernel is L²-integrable. \
    Only the imaginary parameter ω = i √(p - 1) is covered: Nelson's real hypercontractive \
    parameters r ∈ [-1, 1] with |r| ≤ √((p-1)/(q-1)), other complex parameters ω ∈ ℂ (where \
    |ω| ≤ √((p-1)/(q-1)) alone does not suffice), and multi-dimensional Ornstein–Uhlenbeck \
    semigroups are not formalized."

register_result "babenko-beckner-sharp-hausdorff-young" where
  title := "Babenko–Beckner sharp Hausdorff–Young inequality"
  topic := "probability"
  sources := [
    { paper := Beckner1975,
      theorem := "Theorem 1 (eqs. [5]–[6])",
      locator := "PNAS 72(2), Feb 1975, pp. 638 and 640–641, eqs. [5]–[6] \
        (DOI: 10.1073/pnas.72.2.638)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_le_beckner,
    Cslib.ForMathlib.Analysis.Fourier.norm_becknerFourierNDCLM_le
  ]
  corollaries := [
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_real_le_beckner,
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_euclidean_le_beckner
  ]
  review := .recorded
  scope := "Covers all real exponents 1 < p ≤ 2 with Hölder conjugate q (p⁻¹ + q⁻¹ = 1) over \
    any finite-dimensional real inner product space V (via eLpNorm_fourier_le_beckner on \
    integrable functions and the Lp-bounded continuous linear extension becknerFourierNDCLM, \
    proved compatible with L¹ Fourier integrals, L² Plancherel transforms, and tempered \
    distributions), specialized to ℝ and EuclideanSpace ℝ (Fin n). Sharpness on the 1D Gaussian \
    exp(-π x²) and p = 2 Plancherel saturation are checked in private examples; uniqueness of \
    all Gaussian extremizers and Sobolev inequalities are not included."
