/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.CartanBound
import CslibFrontier.Foundations.Analysis.Complex.CartanInverseFactorBound
import CslibFrontier.Foundations.Analysis.Complex.CartanProductBound

/-!
# Collected results: Cartan-style dyadic radial averaging and inverse Weierstrass-factor bounds
-/

register_result "cartan-radial-averaging-bound" where
  title := "Cartan-style dyadic radial averaging and Weierstrass inverse-factor bounds"
  topic := "complex analysis"
  sources := [
    { paper := Cartan1928,
      theorem := "after Chapitre II, §I, no 15, Théorème III and eq. (18) \
        (1D radial averaging variant; Théorème III itself not formalized)",
      locator := "Ann. Sci. Éc. Norm. Supér. (3) 45 (1928), Chapitre II, §I, nos 14–16, \
        pp. 272–278 (NUMDAM PDF pp. 19–25); Théorème III p. 273 (PDF p. 20), \
        eq. (18) p. 274 (PDF p. 21), Théorème III bis p. 277 (PDF p. 24)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.CartanBound.integral_φ_le_four_mul,
    Cslib.ForMathlib.Complex.CartanBound.exists_radius_Ioc_sum_mul_φ_div_le
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.CartanBound.integral_φ_zero_two,
    Cslib.ForMathlib.Complex.CartanBound.neg_φ_le_log_norm_one_sub,
    Cslib.ForMathlib.Complex.CartanBound.integral_sum_mul_φ_div_le,
    Cslib.ForMathlib.Complex.norm_inv_weierstrassFactor_le_exp_near,
    Cslib.ForMathlib.Complex.norm_inv_weierstrassFactor_le_exp_far,
    Cslib.ForMathlib.Complex.exp_le_norm_of_hasProd,
    Cslib.ForMathlib.Complex.hasProd_norm_inv_le_exp_of_pointwise_le_exp
  ]
  review := .recorded
  reviewNote := "Author-recorded provenance (no independent or human source review yet). \
    Inspected the Cartan1928 NUMDAM scan visually on 2026-12-18 UTC (Ann. Sci. Éc. Norm. \
    Supér. 3e série, tome 45, 1928, pp. 255–346, 93-page PDF, SHA-256 \
    0c0cb25e9cf34952ba81b23cf62540b1b62a63a4413bcfd55cb5d3a164eec9b0, PDF pp. 19–25 / \
    printed pp. 272–278): Chapitre II, §I, nos 14–16 give Théorème III (p. 273 / PDF p. 20), \
    eq. (18) (p. 274 / PDF p. 21), and Théorème III bis (p. 277 / PDF p. 24). Lean modules \
    adapted from AlexKontorovich/PrimeNumberTheoremAnd commit \
    471f10c8164d59ed782680c5cd5d884e632e43c9 (Apache-2.0; source modules CartanBound, \
    CartanInverseFactorBound, CartanProductBound, and one PosLog inequality), simplified via \
    Mathlib's intervalIntegrable_log' and integral_log to the explicit constant 4."
  scope := "Not Cartan's classical planar exclusion-disk theorem (Théorème III, p. 273, \
    enclosing {M | MP_1 ⋯ MP_n ≤ h^n} in at most n disks of total radius 2 e h). Formalizes \
    instead the elementary 1D dyadic radial averaging variant used in the Hadamard \
    factorization pipeline: for φ t = Real.posLog (1 / |1 - t|) (taking value 0 at t = 1 via \
    Lean's totalized 1/0 and log 0 conventions), proves ∫ t in (0 : ℝ)..2, φ t = 2, \
    ∫ t in A..(2 * A), φ t ≤ 4 * A for all 0 ≤ A, the weighted dyadic integral bound, and \
    existence of r ∈ Set.Ioc R (2 * R) outside any Lebesgue-null set bad with \
    ∑ i ∈ s, w i * φ (r / a i) ≤ 4 * ∑ i ∈ s, w i for 0 < R, w i ≥ 0, and a i > 0. \
    Accompanying corollaries prove -φ ‖w‖ ≤ Real.log ‖1 - w‖ for ‖w‖ ≠ 1, near- and \
    far-regime pointwise bounds on ‖(weierstrassFactor m z)⁻¹‖ (for ‖z‖ ≠ 1, m ≤ τ and for \
    ‖z‖ ≤ 1 / 2, τ ≤ m + 1 respectively, both with weierstrassFactor m z ≠ 0), and \
    exponential lower/inverse bounds for unconditional infinite products HasProd fac F \
    (requiring ∀ x, fac x ≠ 0 in the inverse bound to avoid 0⁻¹ = 0 junk values). Assembling \
    the full canonical-product majorant and Hadamard factorization remains in follow-up work."
