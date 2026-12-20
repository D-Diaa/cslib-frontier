/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.CompletedXi
import CslibFrontier.Foundations.NumberTheory.RiemannZetaHadamard

/-!
# Collected results: Hadamard factorization for completed Riemann zeta and xi
-/

register_result "riemann-zeta-hadamard" where
  title := "Genus-one Hadamard canonical-product factorization for riemannXi and \
    completedRiemannZeta₀"
  topic := "number theory"
  sources := [
    { paper := Hadamard1893,
      theorem := "Part III, §§34–38, eqs. (45)–(53) (citing Part II, §33; order-≤ 1 / \
        canonical-product factorization and inverse-square zero summability for ξ)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), Part III, §§34–38, pp. 210–215 \
        (PDF pp. 41–46; Part II §33 on p. 209 / PDF p. 40)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.riemannXi_hadamard_factorization,
    Cslib.ForMathlib.NumberTheory.summable_riemannXi_divisorZeroIndex₀_norm_inv_sq,
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_hadamard_factorization
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.riemannXi_entireOfOrderAtMost_one,
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_entireOfOrderAtMost_one,
    Cslib.ForMathlib.NumberTheory.logDeriv_riemannXi_eq_tsum,
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_zero_ne_zero,
    Cslib.ForMathlib.NumberTheory.riemannXi_eq_mul_completedRiemannZeta,
    Cslib.ForMathlib.NumberTheory.riemannXi_one_sub,
    Cslib.ForMathlib.NumberTheory.logDeriv_riemannXi_zero
  ]
  review := .recorded
  reviewNote := "Visually inspected rendered pages 40–46 of Hadamard1893 (NUMDAM scan \
    JMPA_1893_4_9__171_0, 46 pp., 2,163,207 bytes, SHA-256 \
    572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312): Part II §33 on printed \
    p. 209 (PDF p. 40), Part III §34 eqs. (45)–(46) on p. 210 (PDF p. 41), §35 eqs. (47)–(49) \
    on p. 211 (PDF p. 42), §36 eqs. (50)–(52) on pp. 211–213 (PDF pp. 42–44), §37 eq. (53) on \
    pp. 213–215 (PDF pp. 44–46), and §38 on p. 215 (PDF p. 46); awaits independent non-author \
    six-point source check against Hadamard §§34–38. Adapted from \
    AlexKontorovich/PrimeNumberTheoremAnd revision 471f10c8164d59ed782680c5cd5d884e632e43c9 \
    (Apache-2.0, Copyright 2026 Matteo Cipollina)."
  scope := "In Hadamard (1893) Part III §§34–38 (citing Part II §33 on p. 209 / PDF p. 40), \
    Riemann's entire function ξ(x) = 1 / 2 - (x ^ 2 + 1 / 4) * ∫_1^∞ Ψ(t) t ^ (-3 / 4) cos \
    ((x / 2) log t) dt (§34 eqs. (45)–(46), p. 210 / PDF p. 41) is analyzed in the variable \
    x ^ 2 via Taylor coefficient bounds (§§35–37 eqs. (47)–(53)), proving order ≤ 1 / 2 in x ^ 2 \
    (equivalently order ≤ 1 in s = 1 / 2 + I * x) and genus zero in x ^ 2 without an \
    exponential factor (§38, p. 215 / PDF p. 46). Here riemannXi s = (s * (s - 1) * \
    completedRiemannZeta₀ s + 1) / 2 (agreeing with Hadamard's ξ(x) on all of ℂ under \
    s = 1 / 2 + I * x, with s * (s - 1) * completedRiemannZeta s / 2 away from {0, 1} by \
    riemannXi_eq_mul_completedRiemannZeta, and satisfying riemannXi_one_sub : riemannXi (1 - s) = \
    riemannXi s) and completedRiemannZeta₀ are treated directly in the s-variable via \
    completedRiemannZeta₀_order_one (ZetaFiniteOrder.lean) and hadamard_factorization_of_order \
    (HadamardFactorization.lean) at ρ = 1 (genus ⌊1⌋₊ = 1): riemannXi_entireOfOrderAtMost_one \
    and completedRiemannZeta₀_entireOfOrderAtMost_one prove EntireOfOrderAtMost 1; \
    summable_riemannXi_divisorZeroIndex₀_norm_inv_sq proves Summable (fun p : DivisorZeroIndex₀ \
    riemannXi Set.univ => ‖p.val‖⁻¹ ^ 2); riemannXi_hadamard_factorization proves ∀ z : ℂ, \
    riemannXi z = (1 / 2 : ℂ) * Complex.exp (-completedRiemannZeta₀ 0 * z) * \
    divisorCanonicalProduct 1 riemannXi Set.univ z (using riemannXi_zero = 1 / 2 and \
    logDeriv_riemannXi_zero = -completedRiemannZeta₀ 0 rather than pairing symmetric zeros \
    ρ, 1 - ρ in x ^ 2 to cancel the linear exponential factor); \
    completedRiemannZeta₀_hadamard_factorization is the companion genus-1 canonical-product \
    factorization ∀ z : ℂ, completedRiemannZeta₀ z = completedRiemannZeta₀ 0 * Complex.exp \
    (logDeriv completedRiemannZeta₀ 0 * z) * divisorCanonicalProduct 1 completedRiemannZeta₀ \
    Set.univ z for Mathlib's additive pole-removal Λ₀ (using completedRiemannZeta₀_zero_ne_zero, \
    not separately in Hadamard §§34–38); and logDeriv_riemannXi_eq_tsum derives logDeriv \
    riemannXi z = -completedRiemannZeta₀ 0 + ∑' p : DivisorZeroIndex₀ riemannXi Set.univ, \
    (1 / (z - p.val) + 1 / p.val) for all z with riemannXi z ≠ 0."
