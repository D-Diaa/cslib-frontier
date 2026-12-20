/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.StarkSiegelZero

/-! # Collected results: Stark (1974) Lemmas 1 and 2 -/

register_result "stark-siegel-zero" where
  title := "Stark (1974) Hadamard log-derivative formula and effective Siegel-zero bound"
  topic := "number theory"
  sources := [
    { paper := Stark1974,
      theorem := "Section 2, Lemma 1 (Eq. (5)) and Lemma 2 (Eqs. (6)–(7))",
      locator := "Invent. Math. 23 (1974), pp. 136–139 (PDF pp. 2–5)" }
  ]
  theorems := [
    Cslib.NumberTheory.StarkSiegelZero.stark_lemma_one,
    Cslib.NumberTheory.StarkSiegelZero.stark_lemma_two
  ]
  corollaries := [
    Cslib.NumberTheory.StarkSiegelZero.stark_exceptional_zero_is_real
  ]
  review := .recorded
  reviewNote := "Stark (1974) Section 2, Lemma 1 (pp. 136–137, Eq. (5)) and Lemma 2 (pp. 137–139, \
    Eqs. (6)–(7)) inspected visually against rendered PNGs of Stark1974.pdf pp. 1–7 (18-page \
    published PDF, SHA-256 ae8d3fdf71206fb5fb63d8d5bab5903da0f80dc2514efb8e7d593391ad74851b; \
    rendered PNGs SHA-256 1fd42716934d9c83c3e4fea0306037063da51131b09ec470fa7999e1451cc12d .. \
    76921382773b7f4005de9ac58f179e40521d5d0ad9d790affbb8745c6b1e3c52); awaits outside-fleet \
    independent source check."
  scope := "Formalizes Lemma 1 (Eq. (5), pp. 136–137) and Lemma 2 (Eqs. (6)–(7), pp. 137–139) of \
    [Stark1974] for completed entire functions g(s) = α^(s/2) Γ(s/2)^a Γ((s+1)/2)^b Γ(s)^c f(s) \
    (a, b, c : ℕ, α > 0) of order at most 1 satisfying g(1 - s) = g(s), positivity of f on \
    (1, ∞), and zeros of g in 0 < Re ρ < 1 (bundled in CompletedLData). In Lemma 1, grouping \
    each zero p.val with conj p.val and halving yields (1/2) ∑' p, (1/(s - p.val) + \
    1/(s - conj p.val)) = (1/2) log α + (a/2) ψ(s/2) + (b/2) ψ((s+1)/2) + c ψ(s) + (f'/f)(s), \
    eliminating the Hadamard linear term via g(1 - s) = g(s) and real-axis symmetry. In Lemma 2, \
    stark_lemma_two proves the strict inequality (starkConst c₁ c₂)⁻¹ * starkZeroFactor D.f d * \
    (D.f σ₀).re < (D.f 1).re with σ₀ = 1 + (4 log d)⁻¹ (from which Eq. (6)'s ≥ follows by .le), \
    explicit starkConst c₁ c₂ = exp (21/8 + c₁/2 - (c₂/8) * (Γ'(1/2)/Γ(1/2))) (Eq. (7)), and \
    starkZeroFactor D.f d = (1 - β₀) / (σ₀ - β₀) when D.f vanishes at β₀ in starkZeroRegion d \
    (or 1 otherwise), allowing 0 ≤ c₁ (matching Stark's Lemma 4 use c₁ = 0) and 1 < σ ≤ 5/4 in \
    (i) (avoiding the pole at σ = 1). Multiplicity-at-most-one in starkZeroRegion d is expressed \
    via subsingleton zero set and deriv D.f s ≠ 0; stark_exceptional_zero_is_real proves any \
    such zero is real in (0, 1). Non-vacuity is discharged unconditionally by the Riemann \
    s(s - 1)ζ(s) specialization (riemannCompletedLData, stark_lemma_one_riemannXi, \
    exists_stark_lemma_two_riemannXi for all d ≥ d₀ ≥ 3) and an inline simple-exceptional-zero \
    witness."
