/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.MehlerHermite

/-! # Complex Mehler–Hermite L^p to L^{p'} contraction -/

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
    Cslib.ForMathlib.Analysis.Fourier.norm_mehlerCLM_le,
    Cslib.ForMathlib.Analysis.Fourier.mehlerCLM_poly
  ]
  review := .recorded
  scope := "Proves Beckner's Theorem 2 Gaussian Mehler contraction for ω = i √(p - 1) from L^p \
    to L^q (p⁻¹ + q⁻¹ = 1) with respect to the standard Gaussian measure gaussianReal 0 1. \
    The full L^p operator version (norm_mehlerCLM_le and mehlerCLM_poly via continuous linear \
    extension mehlerCLM from dense polynomials) covers all 1 < p ≤ 2 (including the p = 2 L² \
    contraction). The pointwise integral lemmas mehlerCLM_eq_mehlerOp_of_memLp_two and \
    eLpNorm_mehlerOp_le are the restricted integral version, assuming 1 < p < 2 and \
    MemLp f 2 (gaussianReal 0 1) (which is strictly stronger than L^p for p < 2) so the complex \
    Mehler kernel is L²-integrable. Only the imaginary parameter ω = i √(p - 1) is covered: \
    Nelson's real hypercontractive parameters r ∈ [-1, 1] with |r| ≤ √((p-1)/(q-1)), other \
    complex parameters ω ∈ ℂ (where |ω| ≤ √((p-1)/(q-1)) alone does not suffice), and \
    multi-dimensional Ornstein–Uhlenbeck semigroups are not formalized."
