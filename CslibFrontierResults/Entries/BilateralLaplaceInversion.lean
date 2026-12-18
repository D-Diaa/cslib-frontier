/-
Copyright (c) 2026 Robby Sneiderman, PrimeNumberTheoremAnd, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.LaplaceTransform.DirichletSincKernel
import CslibFrontier.Foundations.Analysis.LaplaceTransform.BilateralInversion

/-!
# Collected results: Bilateral Laplace and Mellin vertical-line inversion
-/

register_result "dirichlet-sinc-kernel-inversion" where
  title := "Dirichlet sinc-kernel truncated Fourier inversion"
  topic := "complex analysis"
  sources := [
    { paper := Perron1908, theorem := "§5, eq. (35)",
      locator := "J. Reine Angew. Math. 134 (1908), p. 122 (GDZ PDF p. 29)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.fourierInvTrunc_tendsto_of_sinc_kernel,
    Cslib.ForMathlib.Analysis.sinc_kernel_tendsto_of_integrable_local_quotient
  ]
  review := .recorded
  scope := "For any complex Banach space E and integrable f : ℝ → E, \
    fourierInvTrunc_tendsto_of_sinc_kernel reduces convergence as T → ∞ of the symmetric \
    truncated inverse Fourier integral fourierInvTrunc (𝓕 f) x T (following Perron1908 eq. (35) \
    symmetric principal-value vertical truncation lim_{h → ∞} ∫_{-h}^{h}) to convergence of \
    the Dirichlet sinc-kernel convolution (one-way implication with target f x, obtained from \
    the exact finite-height identity fourierInvTrunc_fourier_eq_sinc_kernel for 0 ≤ T). \
    Under global integrability of f and local interval-integrability of \
    (f (x - u) - f x) / (π * u) on (-R, R) for some R > 0, \
    sinc_kernel_tendsto_of_integrable_local_quotient proves convergence of that Dirichlet sinc \
    convolution to f x via the classical Abelian sinc integral and the Riemann–Lebesgue lemma \
    (without assuming 𝓕 f ∈ L¹)."

register_result "bilateral-laplace-mellin-inversion" where
  title := "Bilateral Laplace and Mellin vertical-line inversion"
  topic := "complex analysis"
  sources := [
    { paper := Mellin1910, theorem := "§7 eqs. (42)–(43) and §8 Satz I'–II', eqs. (62)–(63)",
      locator := "Math. Ann. 68 (1910), p. 317 and pp. 321–323 (GDZ PDF pp. 14, 18–20)" },
    { paper := Perron1908, theorem := "§5, eqs. (34)–(38)",
      locator := "J. Reine Angew. Math. 134 (1908), pp. 122–124 (GDZ PDF pp. 29–31)" }
  ]
  theorems := [
    Cslib.ForMathlib.LaplaceTransform.laplaceIntegralCpowTrunc_tendsto_of_integrable_local_quotient,
    Cslib.ForMathlib.LaplaceTransform.laplaceInvLineTrunc_tendsto_laplaceTransformBilateral_eq
  ]
  corollaries := [
    Cslib.ForMathlib.LaplaceTransform.continuous_laplaceIntegral_verticalLine_add_of_integrable,
    Cslib.ForMathlib.LaplaceTransform.continuous_laplaceIntegral_verticalLine_of_integrable
  ]
  review := .recorded
  scope := "For scalar f : ℝ → ℂ, real line abscissa σ, and 0 < x, \
    laplaceIntegralCpowTrunc_tendsto_of_integrable_local_quotient proves that the symmetric \
    truncated Mellin-type integral (2π)⁻¹ ∫_{-T}^T laplaceIntegral f (σ + t*I) * x^(σ + t*I) dt \
    converges to f (Real.log x) under global integrability of y ↦ exp (-σ * y) * f y and local \
    interval-integrability of the normalized difference quotient around Real.log x on (-R, R) \
    (adapting Mellin1910 eqs. (42)–(43) and (62)–(63), with Mellin's spatial variable set to \
    exp (-y) = x⁻¹ so that the kernel becomes x^s, and symmetric Perron1908 eq. (35) \
    truncation, replacing analyticity/strip hypotheses by L¹ and local-quotient hypotheses). \
    laplaceInvLineTrunc_tendsto_laplaceTransformBilateral_eq provides the \
    vector-valued exponential-shift bridge to fourierInvTrunc, and the corollaries prove \
    continuity of laplaceIntegral f along vertical lines σ ± t * I under weighted L¹ \
    integrability alone (dropping the continuity assumption on the source function used in \
    PrimeNumberTheoremAnd; dominated convergence only needs a.e. strong measurability)."
