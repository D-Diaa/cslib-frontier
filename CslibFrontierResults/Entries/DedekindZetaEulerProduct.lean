/-
Copyright (c) 2026 The FLT Project, Imperial College London, Axiom Math, Abdulrahman Diaa.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealNormSeries
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.WeightedIdealEulerProducts

/-!
# Collected results: Dedekind zeta and weighted ideal Euler products
-/

register_result "dedekind-zeta-euler-product" where
  title := "Euler products for Dedekind zeta and bounded multiplicative ideal Dirichlet series"
  topic := "number theory"
  sources := [
    { paper := Landau1903,
      theorem := "Part II, Introduction, eqs. (46)–(48)",
      locator := "Math. Ann. 56 (1903), p. 665 (PDF p. 22)" },
    { paper := Hecke1917LFunctions,
      theorem := "Section 4, eqs. (12)–(13)",
      locator := "Nachr. Ges. Wiss. Göttingen (1917), p. 311 \
        (PDF p. 14; ideal characters on p. 303)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_idealEulerProduct_hasProd,
    Cslib.ForMathlib.NumberTheory.DedekindZeta.weightedIdealEulerProduct_hasProd
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_hasSum_nonzeroIdeals
  ]
  review := .recorded
  scope := "For any number field K and complex s with 1 < s.re, \
    dedekindZeta_idealEulerProduct_hasProd establishes HasProd over HeightOneSpectrum (𝓞 K) \
    of (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹ to NumberField.dedekindZeta K s \
    (Landau1903 eq. (48)), and dedekindZeta_hasSum_nonzeroIdeals establishes HasSum over \
    nonzero integral ideals {I : Ideal (𝓞 K) // I ≠ ⊥} (Landau1903 eq. (46)). \
    weightedIdealEulerProduct_hasProd generalizes Hecke1917LFunctions eqs. (12)–(13) from ray \
    class characters mod f to any ideal weight w : Ideal (𝓞 K) → ℂ satisfying w ⊤ = 1, \
    w (I * J) = w I * w J on nonzero ideals, and ‖w I‖ ≤ 1 on nonzero ideals, proving \
    HasProd over HeightOneSpectrum (𝓞 K) of \
    (1 - w P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹ \
    to ∑' I : Ideal (𝓞 K), w I * (Ideal.absNorm I : ℂ) ^ (-s)."
