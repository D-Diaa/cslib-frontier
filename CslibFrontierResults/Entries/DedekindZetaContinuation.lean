/-
Copyright (c) 2026 Axiom Math, The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.HolomorphicContinuation
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealClassConeSeries
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.MixedThetaMellin

open Cslib.ForMathlib.NumberTheory.DedekindZeta

/-!
# Collected results: Hecke meromorphic continuation of Dedekind zeta
-/

register_result "dedekind-zeta-continuation" where
  title := "Meromorphic continuation of the Dedekind zeta function of a number field"
  topic := "number theory"
  sources := [
    { paper := Hecke1917Zeta,
      theorem := "§§3–4 (pp. 84–89, meromorphic continuation of Dedekind zeta)",
      locator := "Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. 1917, pp. 84–89" }
  ]
  theorems := [
    zetaContinuation
  ]
  corollaries := [
    partialDedekindZeta_eq_normalized_fundamentalConeZeta,
    sum_partialDedekindZeta,
    classThetaPair_lambda_eq_of_mk0
  ]
  review := .recorded
  reviewNote := "Primary source Hecke1917Zeta (GDZ scan PPN252457811_1917/LOG_0010.pdf, \
    SHA-256 7b66c08d545ef02194e0843355baba2f6c012a6c8419461e8a37cf7f82c28f7e, printed \
    pp. 80–89 = PDF pp. 5–14) inspected page-by-page across §§2–4 pp. 84–89 (PDF pp. 9–14): \
    §3 p. 84 decomposes zeta into ideal-class partial series over principal ideals; pp. 85–87 \
    derive eqs. (4)–(5) radial-angular Mellin unfolding and Schlußformel (6) with poles at \
    s = 0, 1; §4 pp. 88–89 state arbitrary-degree n = r₁ + 2r₂ completion Z(s) = \
    s(1-s) A^s Γ(s)^{r₂} Γ(s/2)^{r₁} ζ_k(s) is entire. External agent review pending."
  scope := "For any number field K, zetaContinuation establishes existence of f : ℂ → ℂ \
    holomorphic on ({1}ᶜ : Set ℂ) agreeing with NumberField.dedekindZeta K s for 1 < s.re, \
    using Mathlib's WeakFEPair.Λ₀ and Complex.differentiableOn_dslope to cancel the simple pole \
    at s = 0 via zetaGammaReciprocal K. Unlike Hecke1917Zeta §§3–4 eq. (6) and p. 89, the \
    statement does not assert entirety of s(1-s) A^s Γ(s)^{r₂} Γ(s/2)^{r₁} f(s), the \
    s ↔ 1 - s functional equation of the completed zeta function, nonvanishing or simple-pole \
    residue at s = 1, or nonvanishing on Re(s) = 1."
