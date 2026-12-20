/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DirichletL.LandauLowerBound

/-!
# Collected results: Landau's effective lower bound for `L(1, χ)`
-/

register_result "landau-dirichlet-l-one-lower-bound" where
  title := "Landau's effective lower bound for L(1, χ) and the Landau–Page corollary"
  topic := "number theory"
  sources := [
    { paper := Davenport2000,
      theorem := unverified,
      locator := unverified },
    { paper := MontgomeryVaughan2007,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_apply_one_re_ge_of_no_real_zero,
    Cslib.ForMathlib.NumberTheory.DirichletL.max_norm_LFunction_one_ge_of_isPrimitive
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_apply_one_re_pos
  ]
  review := .recorded
  reviewNote := "Recorded against classical textbook citations Davenport2000 and \
    MontgomeryVaughan2007; neither textbook PDF is on disk, so theorem identifiers and locators \
    remain unverified pending independent non-author primary-source review. Constants are \
    conservative explicit values, not the sharpest known."
  scope := "For a nontrivial quadratic Dirichlet character χ mod N (χ ≠ 1, χ ^ 2 = 1) and \
    0 < β, if LFunction χ σ ≠ 0 for every real σ in (1 - β, 1), then \
    (1 / 510) * min β (1 / log N) ≤ (LFunction χ 1).re. For two nontrivial primitive \
    quadratic characters χ₁ mod q₁ and χ₂ mod q₂ with (q₁, χ₁) ≠ (q₂, χ₂), combining this with \
    the Landau–Page zero-free statement two_primitive_quad_exceptional_zero_free gives \
    (1 / 1530000000) / log (q₁ * q₂) ≤ max ‖LFunction χ₁ 1‖ ‖LFunction χ₂ 1‖. The corollary \
    gives 0 < (LFunction χ 1).re for every nontrivial quadratic χ. Siegel's ineffective \
    bound L(1, χ) ≫_ε N ^ (-ε) is not formalized."
