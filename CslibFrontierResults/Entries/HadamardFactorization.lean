/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.HadamardGrowth
import CslibFrontier.Foundations.Analysis.Complex.HadamardFactorization

/-!
# Collected results: finite-order Hadamard factorization
-/

register_result "hadamard-factorization" where
  title := "Hadamard factorization theorem for finite-order entire functions"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1893,
      theorem := "§1 eq. (1), §14 eq. (18), and Part II §§28–32 (finite-order canonical-product \
        factorization with genus ⌊ρ⌋ and polynomial exponent degree at most ⌊ρ⌋)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), §1 eq. (1) p. 171 (PDF p. 2), §14 eq. (18) \
        pp. 187–188 (PDF pp. 18–19), Part II §28 eq. (35) pp. 202–204 (PDF pp. 33–35), and \
        Part II §32 pp. 208–209 (PDF pp. 39–40)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.hadamard_factorization_of_order
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.hadamard_factorization_of_growth,
    Cslib.ForMathlib.Complex.hadamard_factorization_of_order_reindex,
    Cslib.ForMathlib.Complex.hadamard_factorization_of_order_sequence,
    Cslib.ForMathlib.Complex.hadamard_factorization_of_order_centered,
    Cslib.ForMathlib.Complex.hadamard_factorization_of_order_centered_reindex,
    Cslib.ForMathlib.Complex.hadamard_factorization_of_order_centered_sequence
  ]
  review := .recorded
  reviewNote := "Locators inspected directly on 2026-12-19 against Hadamard1893 (NUMDAM scan \
    JMPA_1893_4_9__171_0, 46 pp., 2,163,207 bytes, SHA-256 \
    572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312): §1 eq. (1) p. 171 (PDF \
    p. 2), §14 eq. (18) pp. 187–188 (PDF pp. 18–19), Part II §28 eq. (35) pp. 202–204 (PDF pp. \
    33–35), and Part II §32 pp. 208–209 (PDF pp. 39–40). Independent source check and review \
    pending. Adapted from AlexKontorovich/PrimeNumberTheoremAnd revision \
    471f10c8164d59ed782680c5cd5d884e632e43c9 (Apache-2.0, Copyright 2026 Matteo Cipollina)."
  scope := "For any nontrivial entire function f : ℂ → ℂ (∃ z, f z ≠ 0) satisfying \
    EntireOfOrderAtMost ρ f with 0 ≤ ρ (meaning Differentiable ℂ f and for every ε > 0 there \
    exists C > 0 with ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) for all z : ℂ), \
    hadamard_factorization_of_order establishes the existence of a polynomial P : Polynomial ℂ \
    with P.degree ≤ Nat.floor ρ such that f z = Complex.exp (P.eval z) * z ^ analyticOrderNatAt \
    f 0 * divisorCanonicalProduct (Nat.floor ρ) f Set.univ z for all z : ℂ. This uses the \
    midpoint exponent τ ∈ (ρ, ⌊ρ⌋₊ + 1) with Nat.floor τ = Nat.floor ρ and genus m = Nat.floor \
    ρ (note that unlike Hadamard's §28 integer-order caveat for coefficient decay, \
    EntireOfOrderAtMost uses the ε-family bound so genus ⌊ρ⌋ suffices even at integer ρ, e.g. \
    Complex.exp of order 1 has genus 1; the unordered product over DivisorZeroIndex₀ f Set.univ \
    is unconditional and replaces Hadamard's root-gap circle bound in §§29–31 by 1D dyadic \
    radial Cartan averaging in HadamardGrowth). Growth-bound form hadamard_factorization_of_growth \
    takes a fixed exponential radial-power bound ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ); \
    hadamard_factorization_of_order and _reindex (ι ≃ DivisorZeroIndex₀) cover both finite and \
    countably infinite zero sets, as do _centered and _centered_reindex around arbitrary c : ℂ, \
    whereas _sequence and _centered_sequence take e : ℕ ≃ DivisorZeroIndex₀ and therefore \
    assume countably infinitely many nonzero zeros (counted with multiplicity)."
