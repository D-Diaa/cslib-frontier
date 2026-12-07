/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.FactorizationNorm
public import CslibFrontier.Computability.Communication.GapHamming
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex-Analytic Lower Bounds for Completions of Gap Hamming

This module builds directly on the canonical `GapHammingRel` relation
(`CslibFrontier/Computability/Communication/GapHamming.lean`), the canonical `γ₂`
factorization norm (`CslibFrontier/Computability/Communication/Grothendieck.lean` and
`CslibFrontier/Computability/Communication/FactorizationNorm.lean`), and `Matrix.traceNorm`
(`CslibFrontier/Foundations/LinearAlgebra/Matrix/PolarDecomposition.lean`).

This module gives an original clean-room formalization inspired by the public ECCC abstract of
Kaave Hosseini [Hosseini2026GapHamming] (ECCC TR26-344; internal paper theorem/lemma numbers were
not verified against the PDF):

1. **Complex-analytic Jensen–Taylor lower bound (`exp_le_l1Coeff_of_X_add_one_pow_dvd`):**
   Every degree-`≤ n` univariate complex polynomial `P(w) = ∑_{j ≤ n} c_j w^j` with `1 ≤ ‖P(0)‖`
   and a root of multiplicity at least `m` at `w = -1` satisfies
   `exp (m ^ 2 / (π * e ^ 2 * n)) ≤ ∑_{j ≤ n} ‖c_j‖`.
   The proof bounds `‖P(e^{i θ})‖ ≤ e^{-m} · B` on the arc `|θ - π| ≤ m / (e ^ 2 * n)` via
   iterated differentiation + FTC Taylor remainder, and integrates `log ‖P(e^{i θ})‖` against
   Mathlib's Jensen formula (`AnalyticOnNhd.circleAverage_log_norm`).
2. **Hypercube group symmetrization & Walsh–Hadamard trace-norm inequality:**
   Averaging any real matrix `M : Matrix (BitString n) (BitString n) ℝ` over all XOR shifts and
   coordinate permutations (`BitString n × Equiv.Perm (Fin n)`) produces a radial XOR-invariant
   matrix `M_sym x y = f (x + y)` with `‖M_sym‖_tr ≤ ‖M‖_tr`, whose Walsh–Hadamard eigenbasis
   gives `2 ^ n * ∑_S |f̂(S)| ≤ ‖M_sym‖_tr ≤ ‖M‖_tr`.
3. **Exponential normalized trace norm & `γ₂` lower bounds for arbitrary real Gap Hamming
   completions:**
   For every real matrix `M` equal to `a` on `hammingDist x y ≤ t₁` and `b ≠ a` on
   `t₂ ≤ hammingDist x y` — with **completely unrestricted real entries on the gap**
   `t₁ < hammingDist x y < t₂` — the radial Bernstein–Fourier polynomial
   `F(w) = ∑_j C(n, j) α_j w^j = ∑_k C(n, k) g(k) ((1 - w) / 2)^k ((1 + w) / 2)^{n - k}` forces
   either `F(w) + 1` or `1 - F(-w)` to have value `≥ 1` at `0` and a root of multiplicity at least
   `m = min (t₁ + 1) (n - t₂ + 1)` at `-1`, yielding
   `(|a - b| / 2) * (exp (m ^ 2 / (π * e ^ 2 * n)) - 1) - |a + b| / 2 ≤ ‖M‖_tr / 2 ^ n ≤ γ₂(M)`.
   For canonical `GapHammingRel n g` at any linear gap `g ≤ n / 4` (including `g = √n` for
   `n ≥ 16`), this yields `2 ^ (Ω(n)) ≤ ‖M‖_tr / 2 ^ n ≤ γ₂(M)` for every real `±1` or `{0, 1}`
   completion.
4. **Deterministic communication complexity and bounded-entry matrix rank corollaries:**
   - Pairing `γ₂(signMatrix ℝ p.run) ≤ √(2 ^ p.depth)` with the `2 ^ (n / 400)` lower bound yields
     `n ≤ 200 * p.depth` for every deterministic protocol solving `GapHammingRel n g` even at
     linear gap `g ≤ n / 4` (where `R_{1/3}(GHD_{n, n/4}) = O(1)`).
   - Pairing `‖M‖_tr ^ 2 ≤ M.rank * ∑_{x, y} M x y ^ 2` (`traceNorm_sq_le_rank_mul_sum_sq`) with
     the trace-norm bound yields `2 ^ (n / 200) ≤ K ^ 2 * M.rank` for every `K`-bounded real
     completion `M` (and `2 ^ (n / 200) ≤ (signMatrix ℝ f).rank` for every total Boolean completion
     `f`) of `GapHammingRel n g` (`g ≤ n / 4`).
5. **Approximate factorization norm `γ₂^α` lower bound (`gamma2Approx_ge_of_gapHammingRel`):**
   Applying hypercube symmetrization, the real Bernstein–Fourier identity, Hoeffding's binomial
   tail inequality (`Cslib.sum_filter_le_sub_choose_mul_pow_le` /
   `Cslib.sum_filter_le_mul_sub_choose_mul_pow_le`), and the mean value theorem on `[-w₀, w₀]`
   proves `1 / (4 g / n + 2 √(2 log (4 α) / n)) ≤ γ₂^α(signMatrix ℝ f)` for every total Boolean
   completion `f` of `GapHammingRel n g` whenever `2 g / n + √(2 log (4 α) / n) ≤ 1 / 2`,
   specializing to `√n / 10 ≤ γ₂^3(signMatrix ℝ f)` at `g = √n` (`n ≥ 100`).

## Main definitions

* `Cslib.Communication.IsGapHammingCompletion`: general `(t₁, t₂, a, b)` real completion of Gap
  Hamming with unrestricted real values on the gap `t₁ < hammingDist x y < t₂`.

## Main results

* `Cslib.Communication.exp_le_l1Coeff_of_X_add_one_pow_dvd`: complex-analytic Jensen–Taylor
  coefficient-`ℓ₁` lower bound for degree-`≤ n` polynomials vanishing to order `m` at `-1`.
* `Cslib.Communication.traceNorm_div_two_pow_ge_of_isGapHammingCompletion`: parametric normalized
  trace-norm lower bound for every real `(t₁, t₂, a, b)` completion of Gap Hamming.
* `Cslib.Communication.gamma2Norm_ge_of_isGapHammingCompletion`: parametric `γ₂` factorization-norm
  lower bound for every real `(t₁, t₂, a, b)` completion of Gap Hamming.
* `Cslib.Communication.two_rpow_le_traceNorm_div_of_gapHamming_pmOne` and
  `Cslib.Communication.two_rpow_le_gamma2Norm_of_gapHamming_pmOne`: explicit `2 ^ (n / 400)`
  exponential lower bounds for every real `±1` completion of `GapHammingRel n g` (`g ≤ n / 4`).
* `Cslib.Communication.two_rpow_le_traceNorm_div_of_gapHamming_zeroOne` and
  `Cslib.Communication.two_rpow_le_gamma2Norm_of_gapHamming_zeroOne`: explicit `2 ^ (n / 500)`
  exponential lower bounds for every real `{0, 1}` completion of `GapHammingRel n g` (`g ≤ n / 4`).
* `Cslib.Communication.two_rpow_le_traceNorm_div_signMatrix_of_gapHammingRel`,
  `Cslib.Communication.two_rpow_le_gamma2Norm_signMatrix_of_gapHammingRel`,
  `Cslib.Communication.two_rpow_le_traceNorm_div_communicationMatrix_of_gapHammingRel`,
  `Cslib.Communication.two_rpow_le_gamma2Norm_communicationMatrix_of_gapHammingRel`: direct bridges
  for total Boolean completions `f` of `GapHammingRel n g`.
* `Cslib.Communication.Protocol.depth_ge_of_solves_gapHammingRel`: `n ≤ 200 * p.depth`
  deterministic communication lower bound for `GapHammingRel n g` (`g ≤ n / 4`).
* `Cslib.Communication.traceNorm_sq_le_rank_mul_sum_sq`,
  `Cslib.Communication.two_rpow_le_mul_rank_of_gapHamming_pmOne_bounded`,
  `Cslib.Communication.two_rpow_le_rank_signMatrix_of_gapHammingRel`: `2 ^ (n / 200)` matrix rank
  lower bounds for bounded-entry real and total Boolean completions of `GapHammingRel n g`.
* `Cslib.Communication.gamma2Approx_ge_of_gapHammingRel` and
  `Cslib.Communication.sqrt_div_ten_le_gamma2Approx_three_of_gapHammingRel`: approximate
  factorization-norm `γ₂^α` lower bounds for total Boolean completions of `GapHammingRel n g`.

## References

* [K. Hosseini, *Complex-Analytic Lower Bounds for Completions of Gap
  Hamming*][Hosseini2026GapHamming], ECCC TR26-344 (Nov. 2026)
* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString MeasureTheory Filter
open scoped BigOperators MatrixOrder ComplexOrder

/-! ### Section 1: Complex-analytic Jensen–Taylor bound for polynomials vanishing at `-1` -/

section ComplexPolynomialLowerBound

private theorem norm_le_of_iteratedDeriv_eq_zero :
    ∀ (m : ℕ) {g : ℝ → ℂ} {x₀ C : ℝ},
      ContDiff ℝ ⊤ g →
      (∀ k < m, iteratedDeriv k g x₀ = 0) →
      0 ≤ C →
      (∀ t : ℝ, ‖iteratedDeriv m g t‖ ≤ C) →
      ∀ x : ℝ, ‖g x‖ ≤ C * |x - x₀| ^ m / (m.factorial : ℝ)
  | 0, g, x₀, C, _, _, _, hC, x => by
      simpa only [iteratedDeriv_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one] using hC x
  | m + 1, g, x₀, C, hsmooth, hzero, hC0, hC, x => by
      have hg'smooth : ContDiff ℝ ⊤ (deriv g) :=
        ContDiff.deriv' (hsmooth.of_le le_top)
      have hg'zero : ∀ k < m, iteratedDeriv k (deriv g) x₀ = 0 := fun k hk => by
        rw [← iteratedDeriv_succ']
        exact hzero (k + 1) (Nat.succ_lt_succ hk)
      have hg'bd : ∀ t : ℝ, ‖iteratedDeriv m (deriv g) t‖ ≤ C := fun t => by
        rw [← iteratedDeriv_succ']
        exact hC t
      have hih : ∀ t : ℝ, ‖deriv g t‖ ≤ C * |t - x₀| ^ m / (m.factorial : ℝ) :=
        norm_le_of_iteratedDeriv_eq_zero m hg'smooth hg'zero hC0 hg'bd
      have hg0 : g x₀ = 0 := by
        simpa only [iteratedDeriv_zero] using hzero 0 (Nat.succ_pos m)
      have hdiff : ∀ t : ℝ, HasDerivAt g (deriv g t) t := fun t =>
        (hsmooth.differentiable (by simp) t).hasDerivAt
      have hint_g' : ∀ a b : ℝ, IntervalIntegrable (deriv g) volume a b := fun a b =>
        (hg'smooth.continuous).intervalIntegrable a b
      have hfact : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rcases le_total x₀ x with hle | hle
      · have hftc : ∫ t in x₀..x, deriv g t = g x := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdiff t) (hint_g' x₀ x),
            hg0, sub_zero]
        have hcont1 : Continuous (fun t : ℝ => C * (t - x₀) ^ m / (m.factorial : ℝ)) := by
          fun_prop
        have hpoly_int :
            ∫ t in x₀..x, C * (t - x₀) ^ m / (m.factorial : ℝ) =
              C * (x - x₀) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          have hderiv : ∀ t : ℝ,
              HasDerivAt (fun s : ℝ => C * (s - x₀) ^ (m + 1) / ((m + 1).factorial : ℝ))
                (C * (t - x₀) ^ m / (m.factorial : ℝ)) t := fun t => by
            have h1 : HasDerivAt (fun s : ℝ => (s - x₀) ^ (m + 1))
                (((m + 1 : ℕ) : ℝ) * (t - x₀) ^ m) t := by
              simpa only [mul_one, Nat.add_sub_cancel] using
                ((hasDerivAt_id' t).sub_const x₀).fun_pow (m + 1)
            have h2 := (h1.const_mul C).div_const ((m + 1).factorial : ℝ)
            convert h2 using 1
            rw [hfact]
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            field_simp [hm1, hmf]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
            (hcont1.intervalIntegrable x₀ x)]
          simp only [sub_self, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_div, sub_zero]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hle
          (Filter.Eventually.of_forall fun t ht => by
            have ht0 : 0 ≤ t - x₀ := sub_nonneg.mpr (le_of_lt ht.1)
            simpa only [abs_of_nonneg ht0] using hih t)
          (hcont1.intervalIntegrable x₀ x)
        rw [hftc, hpoly_int] at hnorm
        rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
      · have hftc : ∫ t in x..x₀, deriv g t = -g x := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdiff t) (hint_g' x x₀),
            hg0, zero_sub]
        have hcont2 : Continuous (fun t : ℝ => C * (x₀ - t) ^ m / (m.factorial : ℝ)) := by
          fun_prop
        have hpoly_int :
            ∫ t in x..x₀, C * (x₀ - t) ^ m / (m.factorial : ℝ) =
              C * (x₀ - x) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          have hderiv : ∀ t : ℝ,
              HasDerivAt (fun s : ℝ => -(C * (x₀ - s) ^ (m + 1) / ((m + 1).factorial : ℝ)))
                (C * (x₀ - t) ^ m / (m.factorial : ℝ)) t := fun t => by
            have h1 : HasDerivAt (fun s : ℝ => (x₀ - s) ^ (m + 1))
                (((m + 1 : ℕ) : ℝ) * (x₀ - t) ^ m * (-1)) t := by
              have hsub : HasDerivAt (fun s : ℝ => x₀ - s) (-1) t := by
                simpa only [zero_sub] using (hasDerivAt_const t x₀).fun_sub (hasDerivAt_id' t)
              simpa only [Nat.add_sub_cancel] using hsub.fun_pow (m + 1)
            have h2 := ((h1.const_mul C).div_const ((m + 1).factorial : ℝ)).neg
            convert h2 using 1
            rw [hfact]
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            field_simp [hm1, hmf]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
            (hcont2.intervalIntegrable x x₀)]
          simp only [sub_self, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_div, neg_zero,
            zero_sub, neg_neg]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hle
          (Filter.Eventually.of_forall fun t ht => by
            have ht0 : t - x₀ ≤ 0 := sub_nonpos.mpr ht.2
            have habs : |t - x₀| = x₀ - t := by rw [abs_of_nonpos ht0]; ring
            simpa only [habs] using hih t)
          (hcont2.intervalIntegrable x x₀)
        rw [hftc, norm_neg, hpoly_int] at hnorm
        have habs : |x - x₀| = x₀ - x := by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        rwa [habs]

private theorem contDiff_exp_ofReal_mul_I (c : ℂ) :
    ContDiff ℝ ⊤ (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) := by
  have h1 : ContDiff ℝ ⊤ (fun θ : ℝ => c * (θ : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact (Complex.contDiff_exp (𝕜 := ℂ) (n := ⊤)).restrict_scalars ℝ |>.comp h1

private theorem hasDerivAt_exp_mul_ofReal (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
    simpa only [mul_one] using h0.const_mul c
  simpa only [mul_comm] using h1.cexp

private theorem iteratedDeriv_exp_mul_ofReal (c : ℂ) :
    ∀ (m : ℕ) (θ : ℝ),
      iteratedDeriv m (fun t : ℝ => Complex.exp (c * (t : ℂ))) θ =
        c ^ m * Complex.exp (c * (θ : ℂ))
  | 0, θ => by simp
  | m + 1, θ => by
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun t : ℝ => Complex.exp (c * (t : ℂ))) =
          fun t : ℝ => c * Complex.exp (c * (t : ℂ)) :=
        funext fun t => (hasDerivAt_exp_mul_ofReal c t).deriv
      rw [hderiv, iteratedDeriv_const_mul c ((contDiff_exp_ofReal_mul_I c).contDiffAt.of_le le_top),
        iteratedDeriv_exp_mul_ofReal c m θ]
      ring

private theorem iteratedDeriv_mul_exp_add_one_pow_eq_zero :
    ∀ (k : ℕ) {r : ℕ} {h : ℝ → ℂ},
      k < r →
      ContDiff ℝ ⊤ h →
      iteratedDeriv k (fun θ : ℝ => (Complex.exp ((θ : ℂ) * Complex.I) + 1) ^ r * h θ) Real.pi = 0
  | 0, r, h, hr, _ => by
      simp only [iteratedDeriv_zero, Complex.exp_pi_mul_I, neg_add_cancel,
        zero_pow (by omega : r ≠ 0), zero_mul]
  | k + 1, r, h, hr, hsmooth => by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [iteratedDeriv_succ']
      have hexp_eq : (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) =
          fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)) :=
        funext fun θ => by ring_nf
      have hderiv_eq :
          deriv (fun θ : ℝ => (Complex.exp ((θ : ℂ) * Complex.I) + 1) ^ (r' + 1) * h θ) =
            fun θ : ℝ =>
              (Complex.exp ((θ : ℂ) * Complex.I) + 1) ^ r' *
                (((r' + 1 : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) * h θ +
                  (Complex.exp ((θ : ℂ) * Complex.I) + 1) * deriv h θ) := by
        funext θ
        have hd1 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) + 1)
            (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
          have := (hasDerivAt_exp_mul_ofReal Complex.I θ).add_const (1 : ℂ)
          simpa only [mul_comm Complex.I] using this
        have hd_pow : HasDerivAt (fun t : ℝ => (Complex.exp ((t : ℂ) * Complex.I) + 1) ^ (r' + 1))
            (((r' + 1 : ℕ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) + 1) ^ r' *
              (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
          simpa only [Nat.add_sub_cancel] using hd1.fun_pow (r' + 1)
        have hdh : HasDerivAt h (deriv h θ) θ :=
          (hsmooth.differentiable (by simp) θ).hasDerivAt
        have hprod := hd_pow.fun_mul hdh
        rw [hprod.deriv]
        push_cast
        ring
      rw [hderiv_eq]
      have hexp_sm : ContDiff ℝ ⊤ (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [hexp_eq]; exact contDiff_exp_ofReal_mul_I Complex.I
      have hh'_sm : ContDiff ℝ ⊤ (fun θ : ℝ =>
          (((r' + 1 : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) * h θ +
            (Complex.exp ((θ : ℂ) * Complex.I) + 1) * deriv h θ)) :=
        ((contDiff_const.mul hexp_sm).mul hsmooth).add
          ((hexp_sm.add contDiff_const).mul (ContDiff.deriv' (hsmooth.of_le le_top)))
      exact iteratedDeriv_mul_exp_add_one_pow_eq_zero k (by omega) hh'_sm

private theorem contDiff_poly_eval_exp (Q : Polynomial ℂ) :
    ContDiff ℝ ⊤ (fun θ : ℝ => Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) := by
  have hexp_sm : ContDiff ℝ ⊤ (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by
    have heq : (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) =
        fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)) :=
      funext fun θ => by ring_nf
    rw [heq]; exact contDiff_exp_ofReal_mul_I Complex.I
  have hsum : (fun θ : ℝ => Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) =
      fun θ : ℝ => ∑ j ∈ range (Q.natDegree + 1),
        Q.coeff j * (Complex.exp ((θ : ℂ) * Complex.I)) ^ j := by
    funext θ
    rw [Polynomial.eval_eq_sum_range]
  rw [hsum]
  exact ContDiff.sum fun j _ => contDiff_const.mul (hexp_sm.pow j)

/-- **Complex-analytic Jensen–Taylor coefficient-`ℓ₁` lower bound**: if a complex polynomial
`P(w) = ∑_{j ≤ n} c_j w^j` of degree at most `n ≥ 1` satisfies `1 ≤ ‖P(0)‖`,
`∑_{j ≤ n} ‖c_j‖ ≤ B`, and `(X + 1) ^ m ∣ P` (`1 ≤ m ≤ n`), then
`exp (m ^ 2 / (π * e ^ 2 * n)) ≤ B`. -/
theorem exp_le_l1Coeff_of_X_add_one_pow_dvd {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {c : ℕ → ℂ} {B : ℝ}
    (P : Polynomial ℂ)
    (hP_eq : P = ∑ j ∈ range (n + 1), Polynomial.C (c j) * Polynomial.X ^ j)
    (hP0 : 1 ≤ ‖P.eval 0‖)
    (hB : ∑ j ∈ range (n + 1), ‖c j‖ ≤ B)
    (hdvd : (Polynomial.X + 1) ^ m ∣ P) :
    Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) ≤ B := by
  have hB1 : 1 ≤ B := by
    have hc0 : P.eval 0 = c 0 := by
      rw [hP_eq, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [zero_pow hj]
      · intro h; exact absurd (mem_range.mpr (Nat.succ_pos n)) h
    have hle : ‖c 0‖ ≤ ∑ j ∈ range (n + 1), ‖c j‖ :=
      single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.succ_pos n))
    rw [← hc0] at hle
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hP0_ne : P.eval 0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hP0)
  have hP_ne : P ≠ 0 := fun h0 => hP0_ne (by rw [h0, Polynomial.eval_zero])
  -- Step 1: Smoothness, vanishing of derivatives `< m` at `π`, and `m`-th derivative bound.
  let g : ℝ → ℂ := fun θ => P.eval (Complex.exp ((θ : ℂ) * Complex.I))
  have hg_smooth : ContDiff ℝ ⊤ g := contDiff_poly_eval_exp P
  have hg_zero : ∀ k < m, iteratedDeriv k g Real.pi = 0 := fun k hk => by
    obtain ⟨Q, hQ⟩ := hdvd
    have hg_fac : g = fun θ : ℝ =>
        (Complex.exp ((θ : ℂ) * Complex.I) + 1) ^ m *
          Q.eval (Complex.exp ((θ : ℂ) * Complex.I)) := by
      funext θ
      simp only [g, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
    rw [hg_fac]
    exact iteratedDeriv_mul_exp_add_one_pow_eq_zero k hk (contDiff_poly_eval_exp Q)
  have hg_deriv_le : ∀ θ : ℝ, ‖iteratedDeriv m g θ‖ ≤ (n : ℝ) ^ m * B := fun θ => by
    have hg_sum : g = fun t : ℝ => ∑ j ∈ range (n + 1),
        c j * Complex.exp (((j : ℂ) * Complex.I) * (t : ℂ)) := by
      funext t
      simp only [g, hP_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← Complex.exp_natCast_mul]
      refine sum_congr rfl fun j _ => ?_
      congr 2; ring
    have hcd : ∀ j ∈ range (n + 1), ContDiffAt ℝ m
        (fun t : ℝ => c j * Complex.exp (((j : ℂ) * Complex.I) * (t : ℂ))) θ := fun j _ =>
      (contDiff_const.mul (contDiff_exp_ofReal_mul_I ((j : ℂ) * Complex.I))).contDiffAt.of_le
        le_top
    rw [hg_sum, iteratedDeriv_fun_sum hcd]
    calc ‖∑ j ∈ range (n + 1), iteratedDeriv m
            (fun t : ℝ => c j * Complex.exp (((j : ℂ) * Complex.I) * (t : ℂ))) θ‖
        ≤ ∑ j ∈ range (n + 1), ‖iteratedDeriv m
            (fun t : ℝ => c j * Complex.exp (((j : ℂ) * Complex.I) * (t : ℂ))) θ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ range (n + 1), ‖c j‖ * (n : ℝ) ^ m := by
          refine sum_le_sum fun j hj => ?_
          rw [iteratedDeriv_const_mul (c j)
            ((contDiff_exp_ofReal_mul_I ((j : ℂ) * Complex.I)).contDiffAt.of_le le_top),
            iteratedDeriv_exp_mul_ofReal]
          have hnorm_exp : ‖Complex.exp (((j : ℂ) * Complex.I) * (θ : ℂ))‖ = 1 := by
            have harg : ((j : ℂ) * Complex.I) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I,
            mul_one, hnorm_exp, mul_one]
          have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg j) hjn m) (norm_nonneg _)
      _ = (∑ j ∈ range (n + 1), ‖c j‖) * (n : ℝ) ^ m := (sum_mul _ _ _).symm
      _ ≤ B * (n : ℝ) ^ m := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (n : ℝ) ^ m * B := mul_comm _ _
  have hg_global_le : ∀ θ : ℝ, ‖g θ‖ ≤ B := fun θ => by
    have h0 : g θ = ∑ j ∈ range (n + 1),
        c j * Complex.exp (((j : ℂ) * Complex.I) * (θ : ℂ)) := by
      simp only [g, hP_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← Complex.exp_natCast_mul]
      refine sum_congr rfl fun j _ => ?_
      congr 2; ring
    rw [h0]
    calc ‖∑ j ∈ range (n + 1), c j * Complex.exp (((j : ℂ) * Complex.I) * (θ : ℂ))‖
        ≤ ∑ j ∈ range (n + 1), ‖c j * Complex.exp (((j : ℂ) * Complex.I) * (θ : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ range (n + 1), ‖c j‖ := sum_congr rfl fun j _ => by
          have harg : ((j : ℂ) * Complex.I) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ B := hB
  -- Step 2: Arc bound on `[π - δ, π + δ]` with `δ = m / (e ^ 2 * n)`.
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  set δ : ℝ := (m : ℝ) / (Real.exp 1 ^ 2 * (n : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_pi : δ < Real.pi := by
    have hmn_r : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have he2 : (4 : ℝ) < Real.exp 1 ^ 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      nlinarith
    have hδ1 : δ ≤ 1 := by
      dsimp only [δ]
      rw [div_le_one (by positivity)]
      nlinarith
    linarith [Real.pi_gt_three]
  have hg_arc_le : ∀ θ ∈ Set.Icc (Real.pi - δ) (Real.pi + δ),
      ‖g θ‖ ≤ Real.exp (-(m : ℝ)) * B := fun θ hθ => by
    have hdist : |θ - Real.pi| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have htaylor := norm_le_of_iteratedDeriv_eq_zero m hg_smooth hg_zero
      (by positivity : 0 ≤ (n : ℝ) ^ m * B) hg_deriv_le θ
    have hfac : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
      Real.pow_div_factorial_le_exp (x := (m : ℝ)) (Nat.cast_nonneg m) m
    have hpow : (n : ℝ) ^ m * |θ - Real.pi| ^ m / (m.factorial : ℝ) ≤ Real.exp (-(m : ℝ)) := by
      have h1 : (n : ℝ) ^ m * |θ - Real.pi| ^ m ≤ (n : ℝ) ^ m * δ ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdist m) (by positivity)
      have h2 : (n : ℝ) ^ m * δ ^ m = ((m : ℝ) / Real.exp 1 ^ 2) ^ m := by
        rw [← mul_pow]
        congr 1
        dsimp only [δ]
        field_simp [hn_pos.ne', he_pos.ne']
      have h3 : ((m : ℝ) / Real.exp 1 ^ 2) ^ m / (m.factorial : ℝ) =
          (Real.exp 1 ^ 2)⁻¹ ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
        rw [div_pow, inv_pow]; ring
      have h4 : (Real.exp 1 ^ 2)⁻¹ ^ m * Real.exp (m : ℝ) = Real.exp (-(m : ℝ)) := by
        rw [inv_pow, ← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add]
        congr 1
        push_cast
        ring
      calc (n : ℝ) ^ m * |θ - Real.pi| ^ m / (m.factorial : ℝ)
          ≤ (n : ℝ) ^ m * δ ^ m / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = (Real.exp 1 ^ 2)⁻¹ ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by rw [h2, h3]
        _ ≤ (Real.exp 1 ^ 2)⁻¹ ^ m * Real.exp (m : ℝ) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = Real.exp (-(m : ℝ)) := h4
    calc ‖g θ‖ ≤ (n : ℝ) ^ m * B * |θ - Real.pi| ^ m / (m.factorial : ℝ) := htaylor
      _ = ((n : ℝ) ^ m * |θ - Real.pi| ^ m / (m.factorial : ℝ)) * B := by ring
      _ ≤ Real.exp (-(m : ℝ)) * B := mul_le_mul_of_nonneg_right hpow hB_pos.le
  -- Step 3: Jensen's formula on the closed unit disk `|z| ≤ 1`.
  have h_an : AnalyticOnNhd ℂ (fun z : ℂ => P.eval z) (Metric.closedBall (0 : ℂ) |(1 : ℝ)|) :=
    (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hjensen := h_an.circleAverage_log_norm hP0_ne
  have hdiv_nonneg :
      0 ≤ ∑ᶠ u : ℂ,
        (MeromorphicOn.divisor (fun z : ℂ => P.eval z)
            (Metric.closedBall (0 : ℂ) |(1 : ℝ)|) u : ℝ) *
          Real.log ((1 : ℝ) * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|
    · by_cases hu0 : u = 0
      · subst hu0
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply h_an hu,
          (h_an 0 (by simp)).analyticOrderAt_eq_zero.mpr hP0_ne]
        simp
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg h_an u) ?_
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hu_le : ‖u‖ ≤ 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right, abs_one] using hu
        have hinv : 1 ≤ (1 : ℝ) * ‖(0 : ℂ) - u‖⁻¹ := by
          rw [one_mul, zero_sub, norm_neg]
          exact one_le_inv₀ hu_pos |>.mpr hu_le
        exact Real.log_nonneg hinv
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      simp
  have havg_nonneg : 0 ≤ Real.circleAverage (fun z : ℂ => Real.log ‖P.eval z‖) 0 1 := by
    rw [hjensen]
    exact add_nonneg hdiv_nonneg (Real.log_nonneg hP0)
  have hint_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖g θ‖ := by
    rw [Real.circleAverage_def, smul_eq_mul] at havg_nonneg
    have hmap : ∀ θ : ℝ, P.eval (circleMap (0 : ℂ) 1 θ) = g θ := fun θ => by
      simp [g, circleMap]
    simp_rw [hmap] at havg_nonneg
    have h2pi : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    exact nonneg_of_mul_nonneg_right havg_nonneg h2pi
  -- Step 4: Integrate the pointwise a.e. upper bound `log B - m · 1_{[π - δ, π + δ]}`.
  have hint_log : IntervalIntegrable (fun θ : ℝ => Real.log ‖g θ‖) volume 0 (2 * Real.pi) := by
    have hc := (h_an.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    simpa only [CircleIntegrable, circleMap, zero_add, Complex.ofReal_one, one_mul] using hc
  let φ : ℝ → ℝ := fun θ =>
    Real.log B - Set.indicator (Set.Icc (Real.pi - δ) (Real.pi + δ)) (fun _ => (m : ℝ)) θ
  have hint_ind : IntervalIntegrable
      (Set.indicator (Set.Icc (Real.pi - δ) (Real.pi + δ)) (fun _ => (m : ℝ)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) |>.indicator measurableSet_Icc)
  have hint_φ : IntervalIntegrable φ volume 0 (2 * Real.pi) :=
    intervalIntegrable_const.sub hint_ind
  have hae_le : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))), Real.log ‖g θ‖ ≤ φ θ := by
    let Z : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | g θ = 0}
    have hZ_fin : Z.Finite := by
      let Z₁ : Set ℝ := {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | g θ = 0}
      have hinj : Set.InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
          (Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
        intro θ₁ h₁ θ₂ h₂ heq
        rw [Complex.exp_eq_exp_iff_exists_int] at heq
        obtain ⟨k, hk⟩ := heq
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have hdiff : ((θ₁ - θ₂ : ℝ) : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℝ) := by
          apply mul_right_cancel₀ hI
          push_cast
          linear_combination hk
        have hreal : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := Complex.ofReal_injective hdiff
        have hk0 : k = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          have h2 : |θ₁ - θ₂| < 2 * Real.pi := by
            rw [abs_lt]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
          have h3 : 2 * Real.pi ≤ |θ₁ - θ₂| := by
            rw [hreal, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          linarith
        subst hk0
        simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hreal
        exact hreal
      have hZ₁_fin : Z₁.Finite :=
        Set.Finite.of_finite_image
          ((P.roots.toFinset.finite_toSet).subset fun z hz => by
            rcases hz with ⟨θ, hθ, rfl⟩
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
            exact hθ.2)
          (hinj.mono fun _ h => h.1)
      refine (hZ₁_fin.union (Set.finite_singleton (0 : ℝ))).subset fun θ hθ => ?_
      rcases eq_or_lt_of_le hθ.1.1 with rfl | hpos
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨hpos, hθ.1.2⟩, hθ.2⟩
    have hae_ne : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))), g θ ≠ 0 := by
      rw [ae_iff]
      have hsub : {θ | ¬ g θ ≠ 0} ∩ Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ Z := fun θ hθ =>
        ⟨hθ.2, not_not.mp hθ.1⟩
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null hsub (hZ_fin.measure_zero volume)
    filter_upwards [hae_ne] with θ hne
    have hpos : 0 < ‖g θ‖ := norm_pos_iff.mpr hne
    dsimp only [φ]
    by_cases hθ : θ ∈ Set.Icc (Real.pi - δ) (Real.pi + δ)
    · rw [Set.indicator_of_mem hθ]
      calc Real.log ‖g θ‖ ≤ Real.log (Real.exp (-(m : ℝ)) * B) :=
            Real.log_le_log hpos (hg_arc_le θ hθ)
        _ = Real.log (Real.exp (-(m : ℝ))) + Real.log B :=
            Real.log_mul (Real.exp_pos _).ne' hB_pos.ne'
        _ = Real.log B - (m : ℝ) := by rw [Real.log_exp]; ring
    · rw [Set.indicator_of_notMem hθ, sub_zero]
      exact Real.log_le_log hpos (hg_global_le θ)
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖g θ‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ :=
    intervalIntegral.integral_mono_ae_restrict (by positivity) hint_log hint_φ hae_le
  have hφ_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ =
      2 * Real.pi * Real.log B - 2 * δ * (m : ℝ) := by
    have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ =
        (∫ _ in (0 : ℝ)..(2 * Real.pi), Real.log B) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Set.indicator (Set.Icc (Real.pi - δ) (Real.pi + δ)) (fun _ => (m : ℝ)) θ :=
      intervalIntegral.integral_sub intervalIntegrable_const hint_ind
    have hind_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Set.indicator (Set.Icc (Real.pi - δ) (Real.pi + δ)) (fun _ => (m : ℝ)) θ =
        2 * δ * (m : ℝ) := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.setIntegral_const, smul_eq_mul]
      have hsub_icc : Set.Icc (Real.pi - δ) (Real.pi + δ) ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) :=
        fun t ht => ⟨by linarith [ht.1, hδ_lt_pi], by linarith [ht.2, hδ_lt_pi]⟩
      rw [Measure.real_def, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr hsub_icc, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ (Real.pi + δ) - (Real.pi - δ))]
      ring
    rw [hsub, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hind_eq]
  have hlog_ge : (m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) ≤ Real.log B := by
    have h1 : 2 * δ * (m : ℝ) ≤ 2 * Real.pi * Real.log B := by linarith
    have h2 : δ * (m : ℝ) / Real.pi ≤ Real.log B := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith
    have heq : δ * (m : ℝ) / Real.pi = (m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) := by
      dsimp only [δ]
      field_simp [Real.pi_pos.ne', he_pos.ne', hn_pos.ne']
    rwa [heq] at h2
  calc Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)))
      ≤ Real.exp (Real.log B) := Real.exp_le_exp.mpr hlog_ge
    _ = B := Real.exp_log hB_pos

end ComplexPolynomialLowerBound

/-! ### Section 2: Hypercube symmetrization and Walsh–Hadamard trace-norm inequality -/

section HypercubeSymmetrization

variable {n : ℕ}

/-- Permute and XOR-shift a bitstring: `(z, π) · x := fun i => (x + z) (π i)`. -/
private def cubeAction (z : BitString n) (π : Equiv.Perm (Fin n)) (x : BitString n) :
    BitString n :=
  fun i => (x + z) (π i)

private def cubeActionEquiv (z : BitString n) (π : Equiv.Perm (Fin n)) :
    BitString n ≃ BitString n where
  toFun := cubeAction z π
  invFun := fun y i => y (π.symm i) + z i
  left_inv x := funext fun i => by
    simp only [cubeAction, Equiv.apply_symm_apply, Pi.add_apply, Bool.add_eq_xor]
    cases x i <;> cases z i <;> rfl
  right_inv y := funext fun i => by
    simp only [cubeAction, Pi.add_apply, Equiv.symm_apply_apply, Bool.add_eq_xor]
    cases y i <;> cases z (π i) <;> rfl

private theorem hammingDist_cubeAction (z : BitString n) (π : Equiv.Perm (Fin n))
    (x y : BitString n) :
    hammingDist (cubeAction z π x) (cubeAction z π y) = hammingDist x y := by
  simp only [hammingDist]
  refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter] at hi ⊢
    refine ⟨mem_univ _, fun heq => hi.2 ?_⟩
    simp only [cubeAction, Pi.add_apply, heq]
  · intro _ _ _ _ h; exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    rw [mem_filter] at hj ⊢
    refine ⟨mem_univ _, fun heq => hj.2 ?_⟩
    simp only [cubeAction, Pi.add_apply, Equiv.apply_symm_apply, Bool.add_eq_xor] at heq
    cases h1 : x j <;> cases h2 : y j <;> cases h3 : z j <;> simp_all

private theorem hammingDist_eq_hammingDist_add_zero (x y : BitString n) :
    hammingDist x y = hammingDist (x + y) 0 := by
  simp only [hammingDist]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.zero_apply, Bool.zero_eq_false,
    Bool.add_eq_xor]
  cases x i <;> cases y i <;> decide

private theorem exists_cubeAction_eq_of_hammingDist_eq {x₁ y₁ x₂ y₂ : BitString n}
    (h : hammingDist x₁ y₁ = hammingDist x₂ y₂) :
    ∃ (z : BitString n) (π : Equiv.Perm (Fin n)),
      cubeAction z π x₁ = x₂ ∧ cubeAction z π y₁ = y₂ := by
  let S₁ : Finset (Fin n) := univ.filter fun i => x₁ i ≠ y₁ i
  let S₂ : Finset (Fin n) := univ.filter fun i => x₂ i ≠ y₂ i
  have hcard : S₁.card = S₂.card := h
  let eS : S₂ ≃ S₁ := (Fintype.equivOfCardEq (by simp [Fintype.card_coe, hcard])).symm
  let eC : (S₂ᶜ : Finset (Fin n)) ≃ (S₁ᶜ : Finset (Fin n)) :=
    (Fintype.equivOfCardEq (by simp [Fintype.card_coe]; omega)).symm
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i => if hi : i ∈ S₂ then (eS ⟨i, hi⟩).val else (eC ⟨i, mem_compl.mpr hi⟩).val
      invFun := fun j =>
        if hj : j ∈ S₁ then (eS.symm ⟨j, hj⟩).val else (eC.symm ⟨j, mem_compl.mpr hj⟩).val
      left_inv := fun i => by
        by_cases hi : i ∈ S₂
        · have h1 : (eS ⟨i, hi⟩).val ∈ S₁ := (eS ⟨i, hi⟩).property
          simp only [hi, ↓reduceDIte, h1, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have h1 : (eC ⟨i, mem_compl.mpr hi⟩).val ∉ S₁ := mem_compl.mp (eC ⟨i,
            mem_compl.mpr hi⟩).property
          simp only [hi, ↓reduceDIte, h1, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun j => by
        by_cases hj : j ∈ S₁
        · have h1 : (eS.symm ⟨j, hj⟩).val ∈ S₂ := (eS.symm ⟨j, hj⟩).property
          simp only [hj, ↓reduceDIte, h1, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have h1 : (eC.symm ⟨j, mem_compl.mpr hj⟩).val ∉ S₂ :=
            mem_compl.mp (eC.symm ⟨j, mem_compl.mpr hj⟩).property
          simp only [hj, ↓reduceDIte, h1, Subtype.coe_eta, Equiv.apply_symm_apply] }
  let z : BitString n := fun j => x₁ j + x₂ (π.symm j)
  refine ⟨z, π, ?_, ?_⟩
  · funext i
    simp only [cubeAction, z, Pi.add_apply, Equiv.symm_apply_apply, Bool.add_eq_xor]
    cases x₁ (π i) <;> cases x₂ i <;> rfl
  · funext i
    simp only [cubeAction, z, Pi.add_apply, Equiv.symm_apply_apply, Bool.add_eq_xor]
    by_cases hi : i ∈ S₂
    · have h1 : π i ∈ S₁ := by simp only [π, Equiv.coe_fn_mk, hi, ↓reduceDIte]; exact (eS ⟨i,
        hi⟩).property
      have hne1 : x₁ (π i) ≠ y₁ (π i) := (mem_filter.mp h1).2
      have hne2 : x₂ i ≠ y₂ i := (mem_filter.mp hi).2
      cases hx1 : x₁ (π i) <;> cases hy1 : y₁ (π i) <;> cases hx2 : x₂ i <;> cases hy2 : y₂ i <;>
        simp_all
    · have h1 : π i ∉ S₁ := by
        simp only [π, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact mem_compl.mp (eC ⟨i, mem_compl.mpr hi⟩).property
      have heq1 : x₁ (π i) = y₁ (π i) :=
        not_ne_iff.mp fun hc => h1 (mem_filter.mpr ⟨mem_univ _, hc⟩)
      have heq2 : x₂ i = y₂ i := not_ne_iff.mp fun hc => hi (mem_filter.mpr ⟨mem_univ _, hc⟩)
      cases hx1 : x₁ (π i) <;> cases hy1 : y₁ (π i) <;> cases hx2 : x₂ i <;> cases hy2 : y₂ i <;>
        simp_all

/-- Group-averaged hypercube symmetrization of a real matrix `M` over all XOR shifts and
coordinate permutations. -/
private noncomputable def symmetrizeMatrix (M : Matrix (BitString n) (BitString n) ℝ) :
    Matrix (BitString n) (BitString n) ℝ :=
  ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ •
    ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
      M.submatrix (cubeAction z π) (cubeAction z π)

private theorem symmetrizeMatrix_eq_of_hammingDist_eq (M : Matrix (BitString n) (BitString n) ℝ)
    {x₁ y₁ x₂ y₂ : BitString n} (h : hammingDist x₁ y₁ = hammingDist x₂ y₂) :
    symmetrizeMatrix M x₁ y₁ = symmetrizeMatrix M x₂ y₂ := by
  obtain ⟨z₀, π₀, hx, hy⟩ := exists_cubeAction_eq_of_hammingDist_eq h
  simp only [symmetrizeMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
    smul_eq_mul]
  congr 1
  have hcomp : ∀ (z : BitString n) (π : Equiv.Perm (Fin n)) (u : BitString n),
      cubeAction z π (cubeAction z₀ π₀ u) =
        cubeAction (z₀ + fun j => z (π₀.symm j)) (π₀ * π) u := fun z π u => by
    funext i
    simp only [cubeAction, Pi.add_apply, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.symm_apply_apply, Bool.add_eq_xor]
    cases u (π₀ (π i)) <;> cases z₀ (π₀ (π i)) <;> cases z (π i) <;> rfl
  rw [← hx, ← hy]
  simp_rw [hcomp]
  let e : (BitString n × Equiv.Perm (Fin n)) ≃ (BitString n × Equiv.Perm (Fin n)) :=
    { toFun := fun p => (z₀ + fun j => p.1 (π₀.symm j), π₀ * p.2)
      invFun := fun q => (fun i => (q.1 + z₀) (π₀ i), π₀⁻¹ * q.2)
      left_inv := fun ⟨z, π⟩ => Prod.ext
        (funext fun i => by
          simp only [Pi.add_apply, Equiv.symm_apply_apply, Bool.add_eq_xor]
          cases z₀ (π₀ i) <;> cases z i <;> rfl)
        (by simp)
      right_inv := fun ⟨z, π⟩ => Prod.ext
        (funext fun j => by
          simp only [Pi.add_apply, Equiv.apply_symm_apply, Bool.add_eq_xor]
          cases z₀ j <;> cases z j <;> rfl)
        (by simp) }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private theorem traceNorm_sum_le {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

private theorem traceNorm_submatrix_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (e : ι ≃ ι) :
    (A.submatrix e e).traceNorm = A.traceNorm := by
  let P : Matrix ι ι ℂ := Matrix.of fun i j => if j = e i then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul, eq_comm]
    · intro k _ hk
      have hne : i ≠ e k := fun h => hk (by simp [h])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub : A.submatrix e e = P * A * Pᴴ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (e j)]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (e i)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsub, Matrix.traceNorm_isometry_conj hP]

private theorem traceNorm_symmetrizeMatrix_le (M : Matrix (BitString n) (BitString n) ℝ) :
    ((symmetrizeMatrix M).map Complex.ofReal).traceNorm ≤ (M.map Complex.ofReal).traceNorm := by
  have hmap : (symmetrizeMatrix M).map Complex.ofReal =
      ((((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
          (M.map Complex.ofReal).submatrix (cubeAction z π) (cubeAction z π) := by
    ext x y
    simp [symmetrizeMatrix, Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.submatrix_apply]
  rw [hmap, Matrix.traceNorm_smul]
  have hpos : (0 : ℝ) < (2 ^ n * n.factorial : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))
  have hnorm_c : ‖((((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)‖ =
      ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  rw [hnorm_c]
  have hsum : (∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
      (M.map Complex.ofReal).submatrix (cubeAction z π) (cubeAction z π)).traceNorm ≤
      ((2 ^ n * n.factorial : ℕ) : ℝ) * (M.map Complex.ofReal).traceNorm := by
    calc (∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
            (M.map Complex.ofReal).submatrix (cubeAction z π) (cubeAction z π)).traceNorm
        ≤ ∑ z : BitString n, (∑ π : Equiv.Perm (Fin n),
            (M.map Complex.ofReal).submatrix (cubeAction z π) (cubeAction z π)).traceNorm :=
          traceNorm_sum_le _ _
      _ ≤ ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
            ((M.map Complex.ofReal).submatrix (cubeAction z π) (cubeAction z π)).traceNorm :=
          sum_le_sum fun _ _ => traceNorm_sum_le _ _
      _ = ∑ _z : BitString n, ∑ _π : Equiv.Perm (Fin n), (M.map Complex.ofReal).traceNorm :=
          sum_congr rfl fun z _ => sum_congr rfl fun π _ =>
            traceNorm_submatrix_equiv (M.map Complex.ofReal) (cubeActionEquiv z π)
      _ = ((2 ^ n * n.factorial : ℕ) : ℝ) * (M.map Complex.ofReal).traceNorm := by
          simp [Fintype.card_perm, Fintype.card_fin, Fintype.card_bool]
          ring
  calc ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * _
      ≤ ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ *
          (((2 ^ n * n.factorial : ℕ) : ℝ) * (M.map Complex.ofReal).traceNorm) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = (M.map Complex.ofReal).traceNorm := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **Walsh–Hadamard trace-norm formula for XOR-invariant matrices**: if `A x y = f (x + y)`, then
`2 ^ n * ∑ S, |fourierCoeff f S| ≤ (A.map Complex.ofReal).traceNorm`. -/
private theorem two_pow_mul_sum_abs_fourierCoeff_le_traceNorm
    (f : BitString n → ℝ) :
    (2 : ℝ) ^ n * ∑ S : Finset (Fin n), |fourierCoeff f S| ≤
      ((Matrix.of fun x y : BitString n => f (x + y)).map Complex.ofReal).traceNorm := by
  let sgn : Finset (Fin n) → ℂ := fun S => if 0 ≤ fourierCoeff f S then 1 else -1
  let V : Matrix (BitString n) (BitString n) ℂ :=
    Matrix.of fun x y => ((2 ^ n : ℂ)⁻¹) * ∑ S : Finset (Fin n), sgn S * chi ℂ S x * chi ℂ S y
  have hchi_cast : ∀ (S : Finset (Fin n)) (x : BitString n),
      ((chi ℝ S x : ℝ) : ℂ) = chi ℂ S x := fun S x => by
    simp only [chi, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  have hchi_conj : ∀ (S : Finset (Fin n)) (x : BitString n),
      starRingEnd ℂ (chi ℂ S x) = chi ℂ S x := fun S x => by
    rw [← hchi_cast S x, Complex.conj_ofReal]
  have hsgn_conj : ∀ S, starRingEnd ℂ (sgn S) = sgn S := fun S => by
    dsimp only [sgn]; split_ifs <;> simp
  have hsgn_sq : ∀ S, sgn S * sgn S = 1 := fun S => by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hV_herm : V.IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply, Complex.star_def,
      map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [hsgn_conj, hchi_conj, hchi_conj]
    ring
  have hV_sq : V * V = 1 := by
    ext x z
    simp only [Matrix.mul_apply, V, Matrix.of_apply, Matrix.one_apply]
    have hexp :
        ∑ y : BitString n,
          ((2 ^ n : ℂ)⁻¹ * ∑ S : Finset (Fin n), sgn S * chi ℂ S x * chi ℂ S y) *
          ((2 ^ n : ℂ)⁻¹ * ∑ T : Finset (Fin n), sgn T * chi ℂ T y * chi ℂ T z) =
        ((2 ^ n : ℂ)⁻¹ * (2 ^ n : ℂ)⁻¹) *
          ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
            (sgn S * sgn T * chi ℂ S x * chi ℂ T z) *
              ∑ y : BitString n, chi ℂ S y * chi ℂ T y := by
      trans ∑ y : BitString n, ((2 ^ n : ℂ)⁻¹ * (2 ^ n : ℂ)⁻¹) *
          ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
            (sgn S * sgn T * chi ℂ S x * chi ℂ T z) * (chi ℂ S y * chi ℂ T y)
      · refine sum_congr rfl fun y _ => ?_
        rw [show ((2 ^ n : ℂ)⁻¹ * ∑ S, sgn S * chi ℂ S x * chi ℂ S y) *
              ((2 ^ n : ℂ)⁻¹ * ∑ T, sgn T * chi ℂ T y * chi ℂ T z) =
            ((2 ^ n : ℂ)⁻¹ * (2 ^ n : ℂ)⁻¹) *
              ((∑ S, sgn S * chi ℂ S x * chi ℂ S y) *
                (∑ T, sgn T * chi ℂ T y * chi ℂ T z)) by ring]
        congr 1
        rw [sum_mul]
        refine sum_congr rfl fun S _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun T _ => ?_
        ring
      · rw [← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [mul_sum]
    rw [hexp]
    have horth : ∀ S T : Finset (Fin n),
        ∑ y : BitString n, chi ℂ S y * chi ℂ T y = if S = T then (2 : ℂ) ^ n else 0 := fun S T => by
      have hR := expect_chi_mul_chi S T
      rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at hR
      have h2n : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
      have hsumR : ∑ y : BitString n, chi ℝ S y * chi ℝ T y =
          if S = T then (2 : ℝ) ^ n else 0 := by
        split_ifs at hR ⊢ with hST
        · exact (div_eq_one_iff_eq h2n).mp (by simpa using hR)
        · exact (div_eq_zero_iff.mp (by simpa using hR)).resolve_right h2n
      have hcast := congrArg Complex.ofReal hsumR
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, hchi_cast, apply_ite Complex.ofReal,
        Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] at hcast
      exact hcast
    simp only [horth, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    have hsum_chi : ∑ S : Finset (Fin n), chi ℂ S x * chi ℂ S z =
        if x = z then (2 : ℂ) ^ n else 0 := by
      have hR := sum_chi_mul_chi x z
      rw [Fintype.card_fin] at hR
      have hcast := congrArg Complex.ofReal hR
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, hchi_cast, apply_ite Complex.ofReal,
        Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] at hcast
      exact hcast
    have hsimp :
        ∑ S : Finset (Fin n), sgn S * sgn S * chi ℂ S x * chi ℂ S z * (2 : ℂ) ^ n =
        (2 : ℂ) ^ n * ∑ S : Finset (Fin n), chi ℂ S x * chi ℂ S z := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [hsgn_sq S, one_mul]; ring
    rw [hsimp, hsum_chi]
    have h2nc : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    split_ifs with hxz
    · field_simp [h2nc]
    · simp
  have hV_unit : V ∈ unitaryGroup (BitString n) ℂ :=
    hV_herm.mem_unitaryGroup_of_mul_self hV_sq
  have hbound := Matrix.re_trace_conjTranspose_mul_le_traceNorm
    ((Matrix.of fun x y : BitString n => f (x + y)).map Complex.ofReal) V hV_unit
  -- Compute `(Vᴴ * A).trace = 2 ^ n * ∑ S, |f̂(S)|`.
  have htrace : (Vᴴ * (Matrix.of fun x y : BitString n => f (x + y)).map Complex.ofReal).trace =
      (((2 : ℝ) ^ n * ∑ S : Finset (Fin n), |fourierCoeff f S| : ℝ) : ℂ) := by
    rw [hV_herm.eq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, V, Matrix.of_apply, Matrix.map_apply]
    have hcomm : ∀ x y : BitString n, f (y + x) = f (x + y) := fun x y => by rw [add_comm]
    simp_rw [hcomm]
    have hstep1 :
        ∑ x : BitString n, ∑ y : BitString n,
          ((2 ^ n : ℂ)⁻¹ * ∑ S : Finset (Fin n), sgn S * chi ℂ S x * chi ℂ S y) *
            (f (x + y) : ℂ) =
        (2 ^ n : ℂ)⁻¹ * ∑ S : Finset (Fin n), sgn S *
          ∑ x : BitString n, ∑ y : BitString n,
            (f (x + y) : ℂ) * (chi ℂ S x * chi ℂ S y) := by
      trans ∑ x : BitString n, ∑ y : BitString n,
          (2 ^ n : ℂ)⁻¹ * ∑ S : Finset (Fin n),
            sgn S * ((f (x + y) : ℂ) * (chi ℂ S x * chi ℂ S y))
      · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun S _ => by ring
      · simp_rw [← mul_sum]
        congr 1
        conv_lhs =>
          arg 2
          ext x
          rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        simp_rw [← mul_sum]
    rw [hstep1]
    have hinner : ∀ S : Finset (Fin n),
        ∑ x : BitString n, ∑ y : BitString n, (f (x + y) : ℂ) * (chi ℂ S x * chi ℂ S y) =
          (2 : ℂ) ^ n * ((2 : ℂ) ^ n * (fourierCoeff f S : ℂ)) := fun S => by
      have hxy : ∀ x : BitString n,
          ∑ y : BitString n, (f (x + y) : ℂ) * (chi ℂ S x * chi ℂ S y) =
            ∑ w : BitString n, (f w : ℂ) * chi ℂ S w := fun x => by
        refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
        simp only [Equiv.coe_addLeft, chi_add]
      simp_rw [hxy, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      have hfS := fourierCoeff_eq_sum f S
      rw [Fintype.card_fin] at hfS
      have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      have hsumR : ∑ w : BitString n, f w * chi ℝ S w = (2 : ℝ) ^ n * fourierCoeff f S := by
        rw [hfS, mul_div_cancel₀ _ h2n]
      have hcast := congrArg Complex.ofReal hsumR
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, hchi_cast, Complex.ofReal_pow,
        Complex.ofReal_ofNat] at hcast
      exact hcast
    simp_rw [hinner]
    have h2nc : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    push_cast
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    have hsgn_abs : sgn S * (fourierCoeff f S : ℂ) = ((|fourierCoeff f S| : ℝ) : ℂ) := by
      dsimp only [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), Complex.ofReal_neg]
    calc (2 ^ n : ℂ)⁻¹ * (sgn S * ((2 : ℂ) ^ n * ((2 : ℂ) ^ n * (fourierCoeff f S : ℂ))))
        = ((2 ^ n : ℂ)⁻¹ * (2 : ℂ) ^ n) * ((2 : ℂ) ^ n * (sgn S * (fourierCoeff f S : ℂ))) := by
          ring
      _ = (2 : ℂ) ^ n * ((|fourierCoeff f S| : ℝ) : ℂ) := by
          rw [inv_mul_cancel₀ h2nc, one_mul, hsgn_abs]
  rw [htrace, Complex.ofReal_re] at hbound
  exact hbound

end HypercubeSymmetrization

/-! ### Section 3: Radial Bernstein–Fourier polynomial and Gap Hamming completions -/

section GapHammingCompletions

/-- A real matrix `M : Matrix (BitString n) (BitString n) ℝ` is a `(t₁, t₂, a, b)`-completion of
Gap Hamming if `M x y = a` whenever `hammingDist x y ≤ t₁` and `M x y = b` whenever
`t₂ ≤ hammingDist x y`, with completely unrestricted real entries on the gap
`t₁ < hammingDist x y < t₂`. -/
@[expose] def IsGapHammingCompletion {n : ℕ} (t₁ t₂ : ℕ) (a b : ℝ)
    (M : Matrix (BitString n) (BitString n) ℝ) : Prop :=
  (∀ x y : BitString n, hammingDist x y ≤ t₁ → M x y = a) ∧
  (∀ x y : BitString n, t₂ ≤ hammingDist x y → M x y = b)

/-- Indicator bitstring of weight `k ≤ n`: `true` on the first `k` coordinates. -/
private def prefixBitString (n k : ℕ) : BitString n :=
  fun i => decide (i.val < k)

private theorem hammingDist_prefixBitString_zero {n k : ℕ} (hk : k ≤ n) :
    hammingDist (prefixBitString n k) 0 = k := by
  simp only [hammingDist, prefixBitString, Pi.zero_apply, Bool.zero_eq_false, ne_eq,
    decide_eq_false_iff_not, not_not]
  have hbij : (univ.filter fun i : Fin n => i.val < k).card = (range k).card :=
    Finset.card_bij (fun i _ => i.val)
      (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun a ha => ⟨⟨a, (mem_range.mp ha).trans_le hk⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp ha⟩, rfl⟩)
  rw [hbij, card_range]

private theorem card_bitString_hammingDist_zero {n k : ℕ} (_hk : k ≤ n) :
    (univ.filter fun x : BitString n => hammingDist x 0 = k).card = n.choose k := by
  have heq : (univ.filter fun x : BitString n => hammingDist x 0 = k).card =
      ((univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ => univ.filter fun i => x i = true) ?_ ?_ ?_
    · intro x hx
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      have hhd := (mem_filter.mp hx).2
      simpa only [hammingDist, Pi.zero_apply, Bool.zero_eq_false, Bool.ne_false_iff] using hhd
    · intro x₁ _ x₂ _ h
      funext i
      have hi : (i ∈ univ.filter fun j => x₁ j = true) ↔ (i ∈ univ.filter fun j => x₂ j = true) :=
        by rw [h]
      simp only [mem_filter, mem_univ, true_and] at hi
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · intro S hS
      refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have hScard := (mem_powersetCard.mp hS).2
        simp only [hammingDist, Pi.zero_apply, Bool.zero_eq_false, ne_eq,
          decide_eq_false_iff_not, not_not]
        simpa only [filter_mem_eq_inter, univ_inter] using hScard
      · ext i
        simp
  rw [heq, card_powersetCard, card_univ, Fintype.card_fin]

/-- Exact Bernstein–Fourier identity for a permutation-invariant function `f : BitString n → ℝ`:
`∑_S f̂(S) w^|S| = ∑_{k ≤ n} C(n, k) g(k) ((1 - w) / 2)^k ((1 + w) / 2)^{n - k}`. -/
private theorem sum_fourierCoeff_pow_eq_bernstein {n : ℕ} (f : BitString n → ℝ)
    (hf_sym : ∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → f x = f y)
    (w : ℂ) :
    ∑ S : Finset (Fin n), (fourierCoeff f S : ℂ) * w ^ S.card =
      ∑ k ∈ range (n + 1),
        ((n.choose k : ℂ) * (f (prefixBitString n k) : ℂ)) *
          ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) := by
  have hchi_cast : ∀ (S : Finset (Fin n)) (x : BitString n),
      ((chi ℝ S x : ℝ) : ℂ) = chi ℂ S x := fun S x => by
    simp only [chi, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  -- Expand `∑_S f̂(S) w^|S|` by swapping sums over `S` and `x`.
  have hstep1 :
      ∑ S : Finset (Fin n), (fourierCoeff f S : ℂ) * w ^ S.card =
      ∑ x : BitString n, (f x : ℂ) *
        ∏ i : Fin n, ((1 + (-1 : ℂ) ^ (x i).toNat * w) / 2) := by
    have hcoeff : ∀ S : Finset (Fin n),
        (fourierCoeff f S : ℂ) = (2 ^ n : ℂ)⁻¹ * ∑ x : BitString n, (f x : ℂ) * chi ℂ S x :=
      fun S => by
        rw [fourierCoeff_eq_sum, Fintype.card_fin, div_eq_inv_mul]
        push_cast
        simp_rw [hchi_cast]
    simp_rw [hcoeff]
    have hprod_id : ∀ x : BitString n,
        ∏ i : Fin n, ((1 + (-1 : ℂ) ^ (x i).toNat * w) / 2) =
          (2 ^ n : ℂ)⁻¹ * ∑ S : Finset (Fin n), chi ℂ S x * w ^ S.card := fun x => by
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_eq_inv_mul]
      congr 1
      have hcomm : ∏ i : Fin n, (1 + (-1 : ℂ) ^ (x i).toNat * w) =
          ∏ i : Fin n, ((-1 : ℂ) ^ (x i).toNat * w + 1) :=
        prod_congr rfl fun i _ => add_comm _ _
      rw [hcomm, prod_add]
      refine sum_congr rfl fun S _ => ?_
      simp only [prod_const_one, mul_one, prod_mul_distrib, prod_const, chi]
    simp_rw [hprod_id]
    trans ∑ S : Finset (Fin n), ∑ x : BitString n,
        (2 ^ n : ℂ)⁻¹ * ((f x : ℂ) * chi ℂ S x * w ^ S.card)
    · refine sum_congr rfl fun S _ => ?_
      rw [mul_assoc, sum_mul, mul_sum]
    · rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun S _ => by ring
  rw [hstep1]
  -- Group `x : BitString n` by its Hamming weight `k = hammingDist x 0 ∈ range (n + 1)`.
  have hmaps : ∀ x ∈ (univ : Finset (BitString n)), hammingDist x 0 ∈ range (n + 1) := fun x _ =>
    mem_range.mpr (Nat.lt_succ_of_le (by
      have := hammingDist_le_card_fintype (x := x) (y := (0 : BitString n))
      simpa only [Fintype.card_fin] using this))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hterm : ∀ x ∈ univ.filter (fun x : BitString n => hammingDist x 0 = k),
      (f x : ℂ) * ∏ i : Fin n, ((1 + (-1 : ℂ) ^ (x i).toNat * w) / 2) =
        (f (prefixBitString n k) : ℂ) * ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) := by
    intro x hx
    have hkx : hammingDist x 0 = k := (mem_filter.mp hx).2
    have hfx : f x = f (prefixBitString n k) :=
      hf_sym x (prefixBitString n k) (hkx.trans (hammingDist_prefixBitString_zero hkn).symm)
    rw [hfx, mul_assoc]
    congr 1
    let T : Finset (Fin n) := univ.filter fun i => x i = true
    have hTcard : T.card = k := by
      simpa only [T, hammingDist, Pi.zero_apply, Bool.zero_eq_false, Bool.ne_false_iff] using hkx
    have hTCcard : Tᶜ.card = n - k := by
      have h := card_add_card_compl T
      rw [hTcard, Fintype.card_fin] at h
      omega
    rw [← prod_mul_prod_compl T]
    have h1 : ∏ i ∈ T, ((1 + (-1 : ℂ) ^ (x i).toNat * w) / 2) = ((1 - w) / 2) ^ k := by
      trans ∏ _i ∈ T, ((1 - w) / 2)
      · refine prod_congr rfl fun i hi => ?_
        have hxi : x i = true := (mem_filter.mp hi).2
        simp [hxi, sub_eq_add_neg]
      · rw [prod_const, hTcard]
    have h2 : ∏ i ∈ Tᶜ, ((1 + (-1 : ℂ) ^ (x i).toNat * w) / 2) = ((1 + w) / 2) ^ (n - k) := by
      trans ∏ _i ∈ Tᶜ, ((1 + w) / 2)
      · refine prod_congr rfl fun i hi => ?_
        have hxi : x i = false := by
          cases h : x i
          · rfl
          · exact absurd (mem_filter.mpr ⟨mem_univ i, h⟩) (mem_compl.mp hi)
        simp [hxi]
      · rw [prod_const, hTCcard]
    rw [h1, h2]
  rw [sum_congr rfl hterm, sum_const, card_bitString_hammingDist_zero hkn, nsmul_eq_mul]
  ring

/-- Core exponential Fourier-`ℓ₁` lower bound for any symmetric function `f : BitString n → ℝ`
taking value `1` on weights `≤ t₁` and `-1` on weights `≥ t₂` (`1 ≤ n`, `t₂ ≤ n`). -/
private theorem exp_sub_one_le_sum_abs_fourierCoeff_of_radial {n t₁ t₂ : ℕ}
    (hn : 1 ≤ n) (ht₂ : t₂ ≤ n)
    (f : BitString n → ℝ)
    (hf_sym : ∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → f x = f y)
    (h1 : ∀ x : BitString n, hammingDist x 0 ≤ t₁ → f x = 1)
    (h2 : ∀ x : BitString n, t₂ ≤ hammingDist x 0 → f x = -1) :
    let m := min (t₁ + 1) (n - t₂ + 1)
    Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1 ≤
      ∑ S : Finset (Fin n), |fourierCoeff f S| := by
  intro m
  set L : ℝ := ∑ S : Finset (Fin n), |fourierCoeff f S|
  -- Define the radial polynomial `F(w) = ∑_{j ≤ n} (∑_{|S|=j} f̂(S)) w^j`.
  let coeffF : ℕ → ℂ := fun j =>
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard j, (fourierCoeff f S : ℂ)
  let F : Polynomial ℂ := ∑ j ∈ range (n + 1), Polynomial.C (coeffF j) * Polynomial.X ^ j
  have hF_eval : ∀ w : ℂ, F.eval w =
      ∑ k ∈ range (n + 1),
        ((n.choose k : ℂ) * (f (prefixBitString n k) : ℂ)) *
          ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) := fun w => by
    rw [← sum_fourierCoeff_pow_eq_bernstein f hf_sym w]
    simp only [F, coeffF, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (Fin n))))
      (g := fun S : Finset (Fin n) => S.card) (t := range (n + 1)) (fun S _ =>
        mem_range.mpr (Nat.lt_succ_of_le (by
          simpa only [card_univ, Fintype.card_fin] using card_le_univ S)))]
    refine sum_congr rfl fun j _ => ?_
    have hset : univ.filter (fun S : Finset (Fin n) => S.card = j) =
        (univ : Finset (Fin n)).powersetCard j := by
      ext S; simp [mem_powersetCard]
    rw [hset]
    refine sum_congr rfl fun S hS => ?_
    rw [(mem_powersetCard.mp hS).2]
  have hF_poly_eq : F = ∑ k ∈ range (n + 1),
      Polynomial.C ((n.choose k : ℂ) * (f (prefixBitString n k) : ℂ)) *
        (Polynomial.C (2⁻¹ : ℂ) * (1 - Polynomial.X)) ^ k *
        (Polynomial.C (2⁻¹ : ℂ) * (1 + Polynomial.X)) ^ (n - k) := by
    apply Polynomial.funext
    intro w
    rw [hF_eval w]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X]
    refine sum_congr rfl fun k _ => by ring
  have hbinom_poly : (1 : Polynomial ℂ) = ∑ k ∈ range (n + 1),
      Polynomial.C (n.choose k : ℂ) *
        (Polynomial.C (2⁻¹ : ℂ) * (1 - Polynomial.X)) ^ k *
        (Polynomial.C (2⁻¹ : ℂ) * (1 + Polynomial.X)) ^ (n - k) := by
    apply Polynomial.funext
    intro w
    simp only [Polynomial.eval_one, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X]
    have h := add_pow ((1 - w) / 2) ((1 + w) / 2) n
    have hsum1 : (1 - w) / 2 + (1 + w) / 2 = (1 : ℂ) := by ring
    rw [hsum1, one_pow] at h
    conv_lhs => rw [h]
    refine sum_congr rfl fun k _ => by ring
  have hcoeff_sum_le : ∑ j ∈ range (n + 1), ‖coeffF j‖ ≤ L := by
    calc ∑ j ∈ range (n + 1), ‖coeffF j‖
        ≤ ∑ j ∈ range (n + 1),
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard j, ‖(fourierCoeff f S : ℂ)‖ :=
          sum_le_sum fun j _ => norm_sum_le _ _
      _ = ∑ j ∈ range (n + 1),
            ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = j), |fourierCoeff f S| := by
          refine sum_congr rfl fun j _ => ?_
          have hset : (univ : Finset (Fin n)).powersetCard j =
              univ.filter (fun S : Finset (Fin n) => S.card = j) := by
            ext S; simp [mem_powersetCard]
          rw [hset]
          exact sum_congr rfl fun S _ => Complex.norm_real _
      _ = L := Finset.sum_fiberwise_of_maps_to (fun S _ =>
          mem_range.mpr (Nat.lt_succ_of_le (by
            simpa only [card_univ, Fintype.card_fin] using card_le_univ S))) _
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hmn : m ≤ n := by
    -- If `t₁ ≥ n`, then `f = 1` everywhere, contradicting `t₂ ≤ n` (`f = -1` at weight `t₂`).
    by_cases ht₁n : t₁ < n
    · dsimp only [m]; omega
    · have hcontra : (1 : ℝ) = -1 := by
        have h1' := h1 (prefixBitString n t₂) (by
          rw [hammingDist_prefixBitString_zero ht₂]; omega)
        have h2' := h2 (prefixBitString n t₂) (by
          rw [hammingDist_prefixBitString_zero ht₂])
        linarith
      norm_num at hcontra
  have hF0_eq : F.eval 0 = (fourierCoeff f ∅ : ℂ) := by
    simp only [F, coeffF, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single 0]
    · simp [powersetCard_zero]
    · intro j _ hj; simp [zero_pow hj]
    · intro h; exact absurd (mem_range.mpr (Nat.succ_pos n)) h
  -- Split on the sign of `fourierCoeff f ∅`: pick `P = F + 1` or `P = 1 - F(-X)`.
  by_cases hsign : 0 ≤ fourierCoeff f ∅
  · let cP : ℕ → ℂ := fun j => if j = 0 then coeffF 0 + 1 else coeffF j
    let P : Polynomial ℂ := ∑ j ∈ range (n + 1), Polynomial.C (cP j) * Polynomial.X ^ j
    have hP_eq : P = F + 1 := by
      dsimp only [P, F]
      have h1 : (1 : Polynomial ℂ) = ∑ j ∈ range (n + 1), if j = 0 then 1 else 0 := by
        rw [Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h => absurd (mem_range.mpr (Nat.succ_pos n)) h]
      conv_rhs => rw [h1, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [cP]
      split_ifs with hj
      · subst hj; simp [map_add]
      · simp
    have hP0 : 1 ≤ ‖P.eval 0‖ := by
      rw [hP_eq, Polynomial.eval_add, Polynomial.eval_one, hF0_eq]
      rw [show (fourierCoeff f ∅ : ℂ) + 1 = ((fourierCoeff f ∅ + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hPB : ∑ j ∈ range (n + 1), ‖cP j‖ ≤ L + 1 := by
      calc ∑ j ∈ range (n + 1), ‖cP j‖
          ≤ ∑ j ∈ range (n + 1), (‖coeffF j‖ + if j = 0 then (1 : ℝ) else 0) := by
            refine sum_le_sum fun j _ => ?_
            dsimp only [cP]
            split_ifs with hj
            · subst hj; simpa only [norm_one] using norm_add_le (coeffF 0) 1
            · simp
        _ = (∑ j ∈ range (n + 1), ‖coeffF j‖) + 1 := by
            rw [sum_add_distrib, Finset.sum_ite_eq',
              ite_eq_left_iff.mpr fun h => absurd (mem_range.mpr (Nat.succ_pos n)) h]
        _ ≤ L + 1 := by linarith
    have hPdvd : (Polynomial.X + 1) ^ m ∣ P := by
      rw [hP_eq, hF_poly_eq]
      have hsum_eq :
          (∑ k ∈ range (n + 1),
              Polynomial.C ((n.choose k : ℂ) * (f (prefixBitString n k) : ℂ)) *
                (Polynomial.C (2⁻¹ : ℂ) * (1 - Polynomial.X)) ^ k *
                (Polynomial.C (2⁻¹ : ℂ) * (1 + Polynomial.X)) ^ (n - k)) + 1 =
          ∑ k ∈ range (n + 1),
            Polynomial.C ((n.choose k : ℂ) * ((f (prefixBitString n k) + 1 : ℝ) : ℂ)) *
              (Polynomial.C (2⁻¹ : ℂ) * (1 - Polynomial.X)) ^ k *
              (Polynomial.C (2⁻¹ : ℂ) * (1 + Polynomial.X)) ^ (n - k) := by
        conv_lhs => arg 2; rw [hbinom_poly]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        push_cast
        simp only [map_add, map_mul, map_one]
        ring
      rw [hsum_eq]
      refine Finset.dvd_sum fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      by_cases hkt : t₂ ≤ k
      · have hfval : f (prefixBitString n k) = -1 :=
          h2 _ (by rw [hammingDist_prefixBitString_zero hkn]; exact hkt)
        rw [hfval]
        simp
      · have hmk : m ≤ n - k := by dsimp only [m]; omega
        have hfac : (Polynomial.X + 1) ^ m ∣
            (Polynomial.C (2⁻¹ : ℂ) * (1 + Polynomial.X)) ^ (n - k) := by
          refine ⟨Polynomial.C (2⁻¹ : ℂ) ^ (n - k) * (Polynomial.X + 1) ^ (n - k - m), ?_⟩
          rw [mul_pow, add_comm (1 : Polynomial ℂ)]
          calc Polynomial.C (2⁻¹ : ℂ) ^ (n - k) * (Polynomial.X + 1) ^ (n - k)
              = Polynomial.C (2⁻¹ : ℂ) ^ (n - k) *
                  ((Polynomial.X + 1) ^ m * (Polynomial.X + 1) ^ (n - k - m)) := by
                rw [← pow_add, Nat.add_sub_of_le hmk]
            _ = (Polynomial.X + 1) ^ m *
                  (Polynomial.C (2⁻¹ : ℂ) ^ (n - k) * (Polynomial.X + 1) ^ (n - k - m)) := by ring
        exact dvd_mul_of_dvd_right hfac _
    have hexp := exp_le_l1Coeff_of_X_add_one_pow_dvd hn hm1 hmn P rfl hP0 hPB hPdvd
    linarith
  · have hneg : fourierCoeff f ∅ < 0 := lt_of_not_ge hsign
    let cP : ℕ → ℂ := fun j =>
      if j = 0 then 1 - coeffF 0 else -((-1 : ℂ) ^ j * coeffF j)
    let P : Polynomial ℂ := ∑ j ∈ range (n + 1), Polynomial.C (cP j) * Polynomial.X ^ j
    have hP_eval : ∀ w : ℂ, P.eval w = 1 - F.eval (-w) := fun w => by
      simp only [P, F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h1 : (1 : ℂ) = ∑ j ∈ range (n + 1), if j = 0 then (1 : ℂ) else 0 := by
        rw [Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h => absurd (mem_range.mpr (Nat.succ_pos n)) h]
      conv_rhs => rw [h1, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [cP]
      split_ifs with hj
      · subst hj; simp
      · rw [neg_eq_neg_one_mul w, mul_pow]; ring
    have hP0 : 1 ≤ ‖P.eval 0‖ := by
      rw [hP_eval 0, neg_zero, hF0_eq]
      rw [show (1 : ℂ) - (fourierCoeff f ∅ : ℂ) = ((1 - fourierCoeff f ∅ : ℝ) : ℂ) by
          push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hPB : ∑ j ∈ range (n + 1), ‖cP j‖ ≤ L + 1 := by
      calc ∑ j ∈ range (n + 1), ‖cP j‖
          ≤ ∑ j ∈ range (n + 1), (‖coeffF j‖ + if j = 0 then (1 : ℝ) else 0) := by
            refine sum_le_sum fun j _ => ?_
            dsimp only [cP]
            split_ifs with hj
            · subst hj
              calc ‖1 - coeffF 0‖ ≤ ‖(1 : ℂ)‖ + ‖coeffF 0‖ := norm_sub_le _ _
                _ = ‖coeffF 0‖ + 1 := by rw [norm_one, add_comm]
            · rw [norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, add_zero]
        _ = (∑ j ∈ range (n + 1), ‖coeffF j‖) + 1 := by
            rw [sum_add_distrib, Finset.sum_ite_eq',
              ite_eq_left_iff.mpr fun h => absurd (mem_range.mpr (Nat.succ_pos n)) h]
        _ ≤ L + 1 := by linarith
    have hPdvd : (Polynomial.X + 1) ^ m ∣ P := by
      have hP_bern : P = ∑ k ∈ range (n + 1),
          Polynomial.C ((n.choose k : ℂ) * ((1 - f (prefixBitString n k) : ℝ) : ℂ)) *
            (Polynomial.C (2⁻¹ : ℂ) * (1 + Polynomial.X)) ^ k *
            (Polynomial.C (2⁻¹ : ℂ) * (1 - Polynomial.X)) ^ (n - k) := by
        apply Polynomial.funext
        intro w
        rw [hP_eval w, hF_eval (-w)]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_X, sub_neg_eq_add]
        have h1w : (1 : ℂ) = ∑ k ∈ range (n + 1),
            (n.choose k : ℂ) * ((1 + w) / 2) ^ k * ((1 - w) / 2) ^ (n - k) := by
          have h := add_pow ((1 + w) / 2) ((1 - w) / 2) n
          have hsum1 : (1 + w) / 2 + (1 - w) / 2 = (1 : ℂ) := by ring
          rw [hsum1, one_pow] at h
          conv_lhs => rw [h]
          refine sum_congr rfl fun k _ => by ring
        conv_lhs => arg 1; rw [h1w]
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [hP_bern]
      refine Finset.dvd_sum fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      by_cases hkt : k ≤ t₁
      · have hfval : f (prefixBitString n k) = 1 :=
          h1 _ (by rw [hammingDist_prefixBitString_zero hkn]; exact hkt)
        rw [hfval]
        simp
      · have hmk : m ≤ k := by dsimp only [m]; omega
        have hfac : (Polynomial.X + 1) ^ m ∣
            (Polynomial.C (2⁻¹ : ℂ) * (1 + Polynomial.X)) ^ k := by
          refine ⟨Polynomial.C (2⁻¹ : ℂ) ^ k * (Polynomial.X + 1) ^ (k - m), ?_⟩
          rw [mul_pow, add_comm (1 : Polynomial ℂ)]
          calc Polynomial.C (2⁻¹ : ℂ) ^ k * (Polynomial.X + 1) ^ k
              = Polynomial.C (2⁻¹ : ℂ) ^ k *
                  ((Polynomial.X + 1) ^ m * (Polynomial.X + 1) ^ (k - m)) := by
                rw [← pow_add, Nat.add_sub_of_le hmk]
            _ = (Polynomial.X + 1) ^ m *
                  (Polynomial.C (2⁻¹ : ℂ) ^ k * (Polynomial.X + 1) ^ (k - m)) := by ring
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hfac _) _
    have hexp := exp_le_l1Coeff_of_X_add_one_pow_dvd hn hm1 hmn P rfl hP0 hPB hPdvd
    linarith

private theorem traceNorm_allOnes_eq (n : ℕ) :
    ((Matrix.of fun _ _ : BitString n => (1 : ℝ)).map Complex.ofReal).traceNorm = (2 : ℝ) ^ n := by
  let J : Matrix (BitString n) (BitString n) ℂ := Matrix.of fun _ _ => (1 : ℂ)
  have hJ_eq : (Matrix.of fun _ _ : BitString n => (1 : ℝ)).map Complex.ofReal = J := by
    ext x y; simp [J]
  rw [hJ_eq]
  have hJ_herm : J.IsHermitian := by ext x y; simp [J]
  have hJ_psd : J.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hJ_herm, fun v => ?_⟩
    have hmul : star v ⬝ᵥ (J *ᵥ v) =
        starRingEnd ℂ (∑ y : BitString n, v y) * (∑ y : BitString n, v y) := by
      simp only [dotProduct, Matrix.mulVec, J, Matrix.of_apply, one_mul, map_sum, sum_mul,
        mul_sum, Pi.star_apply, Complex.star_def]
      exact sum_comm
    rw [hmul]
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (∑ y : BitString n, v y).re, sq_nonneg (∑ y : BitString n, v y).im]
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  have hsqrt : CFC.sqrt (Jᴴ * J) = J := by
    apply CFC.sqrt_unique _ hJ_psd.nonneg
    rw [hJ_herm.eq]
  unfold Matrix.traceNorm
  rw [hsqrt, Matrix.trace]
  simp only [Matrix.diag_apply, J, Matrix.of_apply, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  norm_cast

/-- **Normalized trace-norm lower bound for arbitrary `±1` real completions of Gap Hamming**
(clean-room formalization inspired by [Hosseini2026GapHamming]): for every `n ≥ 1`, `t₂ ≤ n`,
and every real matrix `M` equal to `1` on `hammingDist x y ≤ t₁` and `-1` on
`t₂ ≤ hammingDist x y` (with completely arbitrary real values on the gap), setting
`m := min (t₁ + 1) (n - t₂ + 1)`:
`exp (m ^ 2 / (π * e ^ 2 * n)) - 1 ≤ ‖M‖_tr / 2 ^ n`. -/
theorem traceNorm_div_two_pow_ge_of_isGapHammingCompletion_pmOne {n t₁ t₂ : ℕ}
    (hn : 1 ≤ n) (ht₂ : t₂ ≤ n)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM : IsGapHammingCompletion t₁ t₂ 1 (-1) M) :
    let m := min (t₁ + 1) (n - t₂ + 1)
    Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1 ≤
      (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
  intro m
  let Msym := symmetrizeMatrix M
  let f : BitString n → ℝ := fun w => Msym w 0
  have hf_sym : ∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → f x = f y :=
    fun x y h => symmetrizeMatrix_eq_of_hammingDist_eq M h
  have hMsym_eq : Msym = Matrix.of fun x y : BitString n => f (x + y) := by
    ext x y
    exact symmetrizeMatrix_eq_of_hammingDist_eq M (hammingDist_eq_hammingDist_add_zero x y)
  have hpos : (0 : ℝ) < (2 ^ n * n.factorial : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))
  have hf1 : ∀ w : BitString n, hammingDist w 0 ≤ t₁ → f w = 1 := fun w hw => by
    simp only [f, Msym, symmetrizeMatrix, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    have hterm : ∀ (z : BitString n) (π : Equiv.Perm (Fin n)),
        M (cubeAction z π w) (cubeAction z π 0) = 1 := fun z π =>
      hM.1 _ _ (by rwa [hammingDist_cubeAction])
    simp_rw [hterm, sum_const, card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_mul, inv_mul_cancel₀ hpos.ne']
  have hf2 : ∀ w : BitString n, t₂ ≤ hammingDist w 0 → f w = -1 := fun w hw => by
    simp only [f, Msym, symmetrizeMatrix, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    have hterm : ∀ (z : BitString n) (π : Equiv.Perm (Fin n)),
        M (cubeAction z π w) (cubeAction z π 0) = -1 := fun z π =>
      hM.2 _ _ (by rwa [hammingDist_cubeAction])
    simp_rw [hterm, sum_const, card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one]
    rw [← Nat.cast_mul, inv_mul_cancel₀ hpos.ne']
  have hfourier := exp_sub_one_le_sum_abs_fourierCoeff_of_radial hn ht₂ f hf_sym hf1 hf2
  have htr_sym := two_pow_mul_sum_abs_fourierCoeff_le_traceNorm f
  rw [← hMsym_eq] at htr_sym
  have htr_le := htr_sym.trans (traceNorm_symmetrizeMatrix_le M)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [le_div_iff₀ h2n_pos]
  calc (Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1) * (2 : ℝ) ^ n
      ≤ (∑ S : Finset (Fin n), |fourierCoeff f S|) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hfourier h2n_pos.le
    _ = (2 : ℝ) ^ n * ∑ S : Finset (Fin n), |fourierCoeff f S| := mul_comm _ _
    _ ≤ (M.map Complex.ofReal).traceNorm := htr_le

/-- **Parametric normalized trace-norm lower bound for arbitrary `(t₁, t₂, a, b)` real completions
of Gap Hamming** (`a ≠ b`): for every `n ≥ 1`, `t₂ ≤ n`, and every real matrix `M` satisfying
`IsGapHammingCompletion t₁ t₂ a b M`, with `m := min (t₁ + 1) (n - t₂ + 1)`:
`(|a - b| / 2) * (exp (m ^ 2 / (π * e ^ 2 * n)) - 1) - |a + b| / 2 ≤ ‖M‖_tr / 2 ^ n`. -/
theorem traceNorm_div_two_pow_ge_of_isGapHammingCompletion {n t₁ t₂ : ℕ}
    (hn : 1 ≤ n) (ht₂ : t₂ ≤ n) {a b : ℝ} (hab : a ≠ b)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM : IsGapHammingCompletion t₁ t₂ a b M) :
    let m := min (t₁ + 1) (n - t₂ + 1)
    (|a - b| / 2) * (Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1) -
        |a + b| / 2 ≤
      (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
  intro m
  set μ : ℝ := (a + b) / 2
  set Δ : ℝ := (a - b) / 2
  have hΔ_ne : Δ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ_ne
  let J : Matrix (BitString n) (BitString n) ℝ := Matrix.of fun _ _ => 1
  let M' : Matrix (BitString n) (BitString n) ℝ := Δ⁻¹ • (M - μ • J)
  have hM' : IsGapHammingCompletion t₁ t₂ 1 (-1) M' := by
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · simp only [M', J, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
        hM.1 x y hxy, mul_one, μ, Δ]
      have h1 : a - (a + b) / 2 = (a - b) / 2 := by ring
      rw [h1, inv_mul_cancel₀ hΔ_ne]
    · simp only [M', J, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
        hM.2 x y hxy, mul_one, μ, Δ]
      have h1 : b - (a + b) / 2 = -((a - b) / 2) := by ring
      rw [h1, mul_neg, inv_mul_cancel₀ hΔ_ne]
  have hbound := traceNorm_div_two_pow_ge_of_isGapHammingCompletion_pmOne hn ht₂ hM'
  have hM'_tr : (M'.map Complex.ofReal).traceNorm ≤
      |Δ|⁻¹ * ((M.map Complex.ofReal).traceNorm + |μ| * (2 : ℝ) ^ n) := by
    have hmap : M'.map Complex.ofReal =
        ((Δ⁻¹ : ℝ) : ℂ) • (M.map Complex.ofReal + ((-μ : ℝ) : ℂ) • (J.map Complex.ofReal)) := by
      ext x y
      simp only [M', J, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.of_apply, smul_eq_mul]
      push_cast; ring
    rw [hmap, Matrix.traceNorm_smul]
    have h1 : ‖((Δ⁻¹ : ℝ) : ℂ)‖ = |Δ|⁻¹ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_inv]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg Δ))
    calc (M.map Complex.ofReal + ((-μ : ℝ) : ℂ) • (J.map Complex.ofReal)).traceNorm
        ≤ (M.map Complex.ofReal).traceNorm +
            (((-μ : ℝ) : ℂ) • (J.map Complex.ofReal)).traceNorm := Matrix.traceNorm_add_le _ _
      _ = (M.map Complex.ofReal).traceNorm + |μ| * (2 : ℝ) ^ n := by
          rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            traceNorm_allOnes_eq]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv_le : (M'.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n ≤
      |Δ|⁻¹ * ((M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n + |μ|) := by
    rw [div_le_iff₀ h2n_pos]
    calc (M'.map Complex.ofReal).traceNorm
        ≤ |Δ|⁻¹ * ((M.map Complex.ofReal).traceNorm + |μ| * (2 : ℝ) ^ n) := hM'_tr
      _ = |Δ|⁻¹ * ((M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n + |μ|) * (2 : ℝ) ^ n := by
          field_simp [h2n_pos.ne']
  have hcomb : Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1 ≤
      |Δ|⁻¹ * ((M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n + |μ|) :=
    hbound.trans hdiv_le
  have hmul := mul_le_mul_of_nonneg_left hcomb hΔ_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', one_mul] at hmul
  have hΔ_eq : |Δ| = |a - b| / 2 := by
    dsimp only [Δ]; rw [abs_div, abs_of_pos (two_pos (α := ℝ))]
  have hμ_eq : |μ| = |a + b| / 2 := by
    dsimp only [μ]; rw [abs_div, abs_of_pos (two_pos (α := ℝ))]
  rw [hΔ_eq, hμ_eq] at hmul
  linarith

private theorem traceNorm_div_two_pow_le_gamma2Norm {n : ℕ}
    (M : Matrix (BitString n) (BitString n) ℝ) :
    (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n ≤ gamma2Norm M := by
  have hγ := traceNorm_le_gamma2Norm_mul_sqrt_card M
  have hcard : Real.sqrt ((Fintype.card (BitString n) : ℝ) * (Fintype.card (BitString n) : ℝ)) =
      (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Real.sqrt_mul_self (by positivity)]
    push_cast; rfl
  rw [hcard] at hγ
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr hγ

private theorem div_375_le_sq_div_pi_exp_sq {n : ℕ} {x : ℝ} (hn : 1 ≤ n)
    (hx : (n : ℝ) / 4 ≤ x) :
    (n : ℝ) / 375 ≤ x ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he_tight : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_tight : Real.exp 1 ^ 2 < 7.4 := by nlinarith [Real.exp_pos 1]
  have hden_tight : 16 * Real.pi * Real.exp 1 ^ 2 < 375 := by nlinarith [Real.pi_pos]
  have hsq : ((n : ℝ) / 4) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  have hrewrite : (n : ℝ) / (16 * Real.pi * Real.exp 1 ^ 2) =
      ((n : ℝ) / 4) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) := by
    field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hn_pos.ne']
    ring
  calc (n : ℝ) / 375
      ≤ (n : ℝ) / (16 * Real.pi * Real.exp 1 ^ 2) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) hden_tight.le
    _ = ((n : ℝ) / 4) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) := hrewrite
    _ ≤ x ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) :=
        div_le_div_of_nonneg_right hsq (by positivity)

/-- **Factorization norm `γ₂` lower bound for arbitrary `(t₁, t₂, a, b)` real completions of Gap
Hamming**: immediate from `traceNorm_div_two_pow_ge_of_isGapHammingCompletion` and
`traceNorm_le_gamma2Norm_mul_sqrt_card`. -/
theorem gamma2Norm_ge_of_isGapHammingCompletion {n t₁ t₂ : ℕ}
    (hn : 1 ≤ n) (ht₂ : t₂ ≤ n) {a b : ℝ} (hab : a ≠ b)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM : IsGapHammingCompletion t₁ t₂ a b M) :
    let m := min (t₁ + 1) (n - t₂ + 1)
    (|a - b| / 2) * (Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1) -
        |a + b| / 2 ≤
      gamma2Norm M :=
  (traceNorm_div_two_pow_ge_of_isGapHammingCompletion hn ht₂ hab hM).trans
    (traceNorm_div_two_pow_le_gamma2Norm M)

/-- Normalized trace-norm lower bound for canonical `GapHammingRel n g` `±1` real completions
(`a = -1, b = 1`, matching `signMatrix ℝ f`). -/
theorem traceNorm_div_two_pow_ge_of_gapHammingRel_pmOne {n : ℕ} {g : ℝ}
    (hn : 1 ≤ n) (hg0 : 0 ≤ g) (hgn : g < (n : ℝ) / 2)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = -1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 1) :
    Real.exp (((n : ℝ) / 2 - g) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1 ≤
      (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
  let t₁ : ℕ := ⌊(n : ℝ) / 2 - g⌋₊
  let t₂ : ℕ := ⌈(n : ℝ) / 2 + g⌉₊
  have ht₂_le : t₂ ≤ n := Nat.ceil_le.mpr (by linarith)
  have hcomp : IsGapHammingCompletion t₁ t₂ (-1) 1 M :=
    ⟨fun x y h => hM1 x y ((Nat.cast_le.mpr h).trans (Nat.floor_le (by linarith))),
     fun x y h => hM2 x y ((Nat.le_ceil _).trans (Nat.cast_le.mpr h))⟩
  have h := traceNorm_div_two_pow_ge_of_isGapHammingCompletion hn ht₂_le (by norm_num) hcomp
  have hm_ge : (n : ℝ) / 2 - g ≤ (min (t₁ + 1) (n - t₂ + 1) : ℕ) := by
    rw [Nat.cast_min, le_min_iff]
    constructor
    · push_cast; exact (Nat.lt_floor_add_one _).le
    · have hceil_lt : (t₂ : ℝ) < (n : ℝ) / 2 + g + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      rw [Nat.cast_add, Nat.cast_sub ht₂_le, Nat.cast_one]
      linarith
  have hpow_le : ((n : ℝ) / 2 - g) ^ 2 ≤ ((min (t₁ + 1) (n - t₂ + 1) : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hm_ge 2
  have hexp_le :
      Real.exp (((n : ℝ) / 2 - g) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) ≤
      Real.exp (((min (t₁ + 1) (n - t₂ + 1) : ℕ) : ℝ) ^ 2 /
        (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hpow_le (by positivity))
  have hnorm1 : |(-1 : ℝ) - 1| / 2 = 1 := by norm_num
  have hnorm2 : |(-1 : ℝ) + 1| / 2 = 0 := by norm_num
  dsimp only at h
  rw [hnorm1, hnorm2, one_mul, sub_zero] at h
  linarith

private theorem two_pow_mul_rpow_le_exp_gap {n k : ℕ} {D t : ℝ} (hn1 : 1 ≤ n) (hD : 0 < D)
    (ht : (n : ℝ) / 4 ≤ t) (hgap : (n : ℝ) / D * 0.7 + (k : ℝ) * 0.7 ≤ (n : ℝ) / 375) :
    (2 : ℝ) ^ k * (2 : ℝ) ^ ((n : ℝ) / D) ≤
      Real.exp (t ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) := by
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hexp_gap : (n : ℝ) / D * Real.log 2 + (k : ℝ) * Real.log 2 ≤
      t ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) := by
    have h375 := div_375_le_sq_div_pi_exp_sq hn1 ht
    have hm1 := mul_le_mul_of_nonneg_left hlog2_lt.le (by positivity : (0 : ℝ) ≤ (n : ℝ) / D)
    have hm2 := mul_le_mul_of_nonneg_left hlog2_lt.le (Nat.cast_nonneg k)
    linarith
  calc (2 : ℝ) ^ k * (2 : ℝ) ^ ((n : ℝ) / D)
      = Real.exp ((k : ℝ) * Real.log 2) * Real.exp ((n : ℝ) / D * Real.log 2) := by
          rw [← Real.log_pow, Real.exp_log (by positivity), Real.rpow_def_of_pos two_pos,
            mul_comm (Real.log 2)]
    _ = Real.exp ((n : ℝ) / D * Real.log 2 + (k : ℝ) * Real.log 2) := by
          rw [← Real.exp_add, add_comm]
    _ ≤ _ := Real.exp_le_exp.mpr hexp_gap

/-- Explicit `2 ^ (n / 400)` exponential normalized trace-norm lower bound for every real `±1`
completion of `GapHammingRel n g` at any linear gap `0 ≤ g ≤ n / 4` (`n ≥ 1000`). -/
theorem two_rpow_le_traceNorm_div_of_gapHamming_pmOne {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = -1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 1) :
    (2 : ℝ) ^ ((n : ℝ) / 400) ≤ (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (1000 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hbase := traceNorm_div_two_pow_ge_of_gapHammingRel_pmOne hn1 hg0 (by linarith) hM1 hM2
  have h2pow_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) / 400) := Real.one_le_rpow one_le_two (by positivity)
  have hdouble := two_pow_mul_rpow_le_exp_gap (k := 1) (D := 400) (t := (n : ℝ) / 2 - g) hn1
    (by norm_num) (by linarith) (by push_cast; linarith)
  rw [pow_one] at hdouble
  linarith

/-- Explicit `2 ^ (n / 400)` exponential `γ₂` factorization-norm lower bound for every real `±1`
completion of `GapHammingRel n g` at any linear gap `0 ≤ g ≤ n / 4` (`n ≥ 1000`). -/
theorem two_rpow_le_gamma2Norm_of_gapHamming_pmOne {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = -1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 1) :
    (2 : ℝ) ^ ((n : ℝ) / 400) ≤ gamma2Norm M :=
  (two_rpow_le_traceNorm_div_of_gapHamming_pmOne hn hg0 hg hM1 hM2).trans
    (traceNorm_div_two_pow_le_gamma2Norm M)

/-- Explicit `2 ^ (n / 500)` exponential normalized trace-norm lower bound for every real `{0, 1}`
completion of `GapHammingRel n g` at any linear gap `0 ≤ g ≤ n / 4` (`n ≥ 1500`). -/
theorem two_rpow_le_traceNorm_div_of_gapHamming_zeroOne {n : ℕ} {g : ℝ}
    (hn : 1500 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = 1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 0) :
    (2 : ℝ) ^ ((n : ℝ) / 500) ≤ (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (1500 : ℝ) ≤ n := Nat.cast_le.mpr hn
  let t₁ : ℕ := ⌊(n : ℝ) / 2 - g⌋₊
  let t₂ : ℕ := ⌈(n : ℝ) / 2 + g⌉₊
  have ht₂_le : t₂ ≤ n := Nat.ceil_le.mpr (by linarith)
  have hcomp : IsGapHammingCompletion t₁ t₂ 1 0 M :=
    ⟨fun x y h => hM1 x y ((Nat.cast_le.mpr h).trans (Nat.floor_le (by linarith))),
     fun x y h => hM2 x y ((Nat.le_ceil _).trans (Nat.cast_le.mpr h))⟩
  have h := traceNorm_div_two_pow_ge_of_isGapHammingCompletion hn1 ht₂_le (by norm_num) hcomp
  have hnorm1 : |(1 : ℝ) - 0| / 2 = 1 / 2 := by norm_num
  have hnorm2 : |(1 : ℝ) + 0| / 2 = 1 / 2 := by norm_num
  rw [hnorm1, hnorm2] at h
  have hm_ge : (n : ℝ) / 4 ≤ (min (t₁ + 1) (n - t₂ + 1) : ℕ) := by
    rw [Nat.cast_min, le_min_iff]
    constructor
    · push_cast; linarith [Nat.lt_floor_add_one ((n : ℝ) / 2 - g)]
    · have hceil_lt : (t₂ : ℝ) < (n : ℝ) / 2 + g + 1 := Nat.ceil_lt_add_one (by linarith)
      rw [Nat.cast_add, Nat.cast_sub ht₂_le, Nat.cast_one]
      linarith
  have h2pow_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) / 500) := Real.one_le_rpow one_le_two (by positivity)
  have hquad := two_pow_mul_rpow_le_exp_gap (k := 2) (D := 500) hn1 (by norm_num) hm_ge
    (by push_cast; linarith)
  have h2sq : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
  rw [h2sq] at hquad
  dsimp only at h
  linarith

/-- Explicit `2 ^ (n / 500)` exponential `γ₂` factorization-norm lower bound for every real `{0, 1}`
completion of `GapHammingRel n g` at any linear gap `0 ≤ g ≤ n / 4` (`n ≥ 1500`). -/
theorem two_rpow_le_gamma2Norm_of_gapHamming_zeroOne {n : ℕ} {g : ℝ}
    (hn : 1500 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = 1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 0) :
    (2 : ℝ) ^ ((n : ℝ) / 500) ≤ gamma2Norm M :=
  (two_rpow_le_traceNorm_div_of_gapHamming_zeroOne hn hg0 hg hM1 hM2).trans
    (traceNorm_div_two_pow_le_gamma2Norm M)

end GapHammingCompletions

/-! ### Section 4: Canonical `GapHammingRel`, deterministic CC, and matrix rank corollaries -/

section GapHammingCorollaries

/-- Direct `2 ^ (n / 400)` normalized trace-norm lower bound for the sign matrix of every total
Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1000`). -/
theorem two_rpow_le_traceNorm_div_signMatrix_of_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    (2 : ℝ) ^ ((n : ℝ) / 400) ≤
      ((signMatrix ℝ f).map Complex.ofReal).traceNorm / (2 : ℝ) ^ n :=
  two_rpow_le_traceNorm_div_of_gapHamming_pmOne hn hg0 hg
    (fun x y h => by simp [signMatrix_apply, (hf x y).1 h])
    (fun x y h => by simp [signMatrix_apply, (hf x y).2 h])

/-- Direct `2 ^ (n / 400)` factorization-norm `γ₂` lower bound for the sign matrix of every total
Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1000`). -/
theorem two_rpow_le_gamma2Norm_signMatrix_of_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    (2 : ℝ) ^ ((n : ℝ) / 400) ≤ gamma2Norm (signMatrix ℝ f) :=
  two_rpow_le_gamma2Norm_of_gapHamming_pmOne hn hg0 hg
    (fun x y h => by simp [signMatrix_apply, (hf x y).1 h])
    (fun x y h => by simp [signMatrix_apply, (hf x y).2 h])

/-- Direct `2 ^ (n / 500)` normalized trace-norm lower bound for the `{0, 1}` communication matrix
of every total Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1500`). -/
theorem two_rpow_le_traceNorm_div_communicationMatrix_of_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1500 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    (2 : ℝ) ^ ((n : ℝ) / 500) ≤
      ((communicationMatrix ℝ f).map Complex.ofReal).traceNorm / (2 : ℝ) ^ n :=
  two_rpow_le_traceNorm_div_of_gapHamming_zeroOne hn hg0 hg
    (fun x y h => by simp [communicationMatrix_apply, (hf x y).1 h])
    (fun x y h => by simp [communicationMatrix_apply, (hf x y).2 h])

/-- Direct `2 ^ (n / 500)` factorization-norm `γ₂` lower bound for the `{0, 1}` communication matrix
of every total Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1500`). -/
theorem two_rpow_le_gamma2Norm_communicationMatrix_of_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1500 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    (2 : ℝ) ^ ((n : ℝ) / 500) ≤ gamma2Norm (communicationMatrix ℝ f) :=
  two_rpow_le_gamma2Norm_of_gapHamming_zeroOne hn hg0 hg
    (fun x y h => by simp [communicationMatrix_apply, (hf x y).1 h])
    (fun x y h => by simp [communicationMatrix_apply, (hf x y).2 h])

/-- **Linear deterministic communication complexity lower bound for linear-gap Hamming**: every
deterministic protocol `p` solving `GapHammingRel n g` at any gap `0 ≤ g ≤ n / 4` (`n ≥ 1000`)
requires `n ≤ 200 * p.depth` bits of communication (in contrast to `R_{1/3}(GHD_{n, n/4}) = O(1)`).
-/
theorem Protocol.depth_ge_of_solves_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    (p : Protocol (BitString n) (BitString n) Bool)
    (hp : ∀ x y, GapHammingRel n g x y (p.run x y)) :
    n ≤ 200 * p.depth := by
  have hlb := two_rpow_le_gamma2Norm_signMatrix_of_gapHammingRel hn hg0 hg hp
  have hub : gamma2Norm (signMatrix ℝ p.run) ≤ (2 : ℝ) ^ ((p.depth : ℝ) / 2) := by
    have h1 := gamma2Norm_le (Protocol.hasFactorNorm_sqrt_two_pow_depth p)
    have h2 : Real.sqrt ((2 : ℝ) ^ p.depth) = (2 : ℝ) ^ ((p.depth : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rwa [h2] at h1
  have hrpow : (2 : ℝ) ^ ((n : ℝ) / 400) ≤ (2 : ℝ) ^ ((p.depth : ℝ) / 2) := hlb.trans hub
  have hexp : (n : ℝ) / 400 ≤ (p.depth : ℝ) / 2 :=
    (Real.rpow_le_rpow_left_iff one_lt_two).mp hrpow
  have hnat : (n : ℝ) ≤ ((200 * p.depth : ℕ) : ℝ) := by
    push_cast; linarith
  exact Nat.cast_le.mp hnat

/-- **Cauchy–Schwarz trace-norm–rank–Frobenius inequality**: for any real square matrix
`M : Matrix α α ℝ`, `‖M‖_tr ^ 2 ≤ M.rank * ∑ x, ∑ y, M x y ^ 2`. -/
theorem traceNorm_sq_le_rank_mul_sum_sq {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) :
    ((M.map Complex.ofReal).traceNorm) ^ 2 ≤
      (M.rank : ℝ) * ∑ x : α, ∑ y : α, M x y ^ 2 := by
  let A : Matrix α α ℂ := M.map Complex.ofReal
  let H : Matrix α α ℂ := CFC.sqrt (Aᴴ * A)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  have hH_rank : H.rank = M.rank := by
    obtain ⟨U, hU, hUA⟩ := A.exists_unitary_polar
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    have hHA : H = Uᴴ * A := by
      rw [← hUA, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have hrankA : H.rank = A.rank := le_antisymm
      (hHA ▸ Matrix.rank_mul_le_right Uᴴ A)
      (hUA ▸ Matrix.rank_mul_le_right U H)
    have hmap : A.rank = M.rank := Matrix.rank_map_of_field Complex.ofRealHom M
    exact hrankA.trans hmap
  let ev : α → ℝ := hH_herm.eigenvalues
  have htr_eq : A.traceNorm = ∑ i : α, ev i := by
    unfold Matrix.traceNorm
    change H.trace.re = ∑ i : α, ev i
    rw [hH_herm.trace_eq_sum_eigenvalues, Complex.re_sum]
    refine sum_congr rfl fun i _ => Complex.ofReal_re (ev i)
  have hHH_eq : H * H = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hsq_eq : ∑ i : α, ev i ^ 2 = ∑ x : α, ∑ y : α, M x y ^ 2 := by
    have h1 : (H * H).trace.re = ∑ i : α, ev i ^ 2 := by
      let U := hH_herm.eigenvectorUnitary
      let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ ev)
      have hspec : H = (Unitary.conjStarAlgAut ℂ (Matrix α α ℂ) U) D := hH_herm.spectral_theorem
      have hsq : H * H = (Unitary.conjStarAlgAut ℂ (Matrix α α ℂ) U) (D * D) := by
        rw [hspec, map_mul]
      rw [hsq, Unitary.conjStarAlgAut_apply]
      have htr :
          ((U : Matrix α α ℂ) * (D * D) * star (U : Matrix α α ℂ)).trace = (D * D).trace := by
        rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
      rw [htr]
      have hDD : D * D = Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) := by
        simp only [D, Matrix.diagonal_mul_diagonal, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal]
        congr 1; funext i; push_cast; ring
      rw [hDD, Matrix.trace_diagonal, Complex.re_sum]
      exact sum_congr rfl fun i _ => Complex.ofReal_re (ev i ^ 2)
    have h2 : (Aᴴ * A).trace.re = ∑ x : α, ∑ y : α, M x y ^ 2 := by
      rw [Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A,
        Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Complex.re_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
    rw [← h1, hHH_eq, h2]
  let S : Finset α := univ.filter fun i => ev i ≠ 0
  have hS_sum : ∑ i : α, ev i = ∑ i ∈ S, ev i := by
    symm
    refine Finset.sum_subset (subset_univ S) fun i _ hi => ?_
    simp only [S, mem_filter, mem_univ, true_and, not_not] at hi
    exact hi
  have hS_card : S.card = M.rank := by
    rw [← hH_rank, hH_herm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hcs : (∑ i ∈ S, ev i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ev i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsub : ∑ i ∈ S, ev i ^ 2 ≤ ∑ i : α, ev i ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg (ev i)
  calc (A.traceNorm) ^ 2
      = (∑ i ∈ S, ev i) ^ 2 := by rw [htr_eq, hS_sum]
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, ev i ^ 2 := hcs
    _ ≤ (S.card : ℝ) * ∑ i : α, ev i ^ 2 :=
        mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    _ = (M.rank : ℝ) * ∑ x : α, ∑ y : α, M x y ^ 2 := by rw [hS_card, hsq_eq]

/-- **Exponential matrix-rank lower bound for bounded-entry real completions of Gap Hamming**:
if `M` is any real completion equal to `-1` on `hammingDist x y ≤ n / 2 - g` and `1` on
`n / 2 + g ≤ hammingDist x y` (`0 ≤ g ≤ n / 4`, `n ≥ 1000`) whose entries satisfy `|M x y| ≤ K`
everywhere, then `2 ^ (n / 200) ≤ K ^ 2 * M.rank`. -/
theorem two_rpow_le_mul_rank_of_gapHamming_pmOne_bounded {n : ℕ} {g K : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = -1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 1)
    (hbd : ∀ x y, |M x y| ≤ K) :
    (2 : ℝ) ^ ((n : ℝ) / 200) ≤ K ^ 2 * (M.rank : ℝ) := by
  have htr := two_rpow_le_traceNorm_div_of_gapHamming_pmOne hn hg0 hg hM1 hM2
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have htr_mul : (2 : ℝ) ^ ((n : ℝ) / 400) * (2 : ℝ) ^ n ≤ (M.map Complex.ofReal).traceNorm :=
    (le_div_iff₀ h2n_pos).mp htr
  have hsq : ((2 : ℝ) ^ ((n : ℝ) / 400) * (2 : ℝ) ^ n) ^ 2 ≤
      ((M.map Complex.ofReal).traceNorm) ^ 2 :=
    pow_le_pow_left₀ (by positivity) htr_mul 2
  have hfro : ∑ x : BitString n, ∑ y : BitString n, M x y ^ 2 ≤ K ^ 2 * ((2 : ℝ) ^ n) ^ 2 := by
    calc ∑ x : BitString n, ∑ y : BitString n, M x y ^ 2
        ≤ ∑ _x : BitString n, ∑ _y : BitString n, K ^ 2 := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          rw [← sq_abs (M x y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd x y) 2
      _ = K ^ 2 * ((2 : ℝ) ^ n) ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
  have hcomb : ((2 : ℝ) ^ ((n : ℝ) / 400) * (2 : ℝ) ^ n) ^ 2 ≤
      (K ^ 2 * (M.rank : ℝ)) * ((2 : ℝ) ^ n) ^ 2 := by
    calc ((2 : ℝ) ^ ((n : ℝ) / 400) * (2 : ℝ) ^ n) ^ 2
        ≤ ((M.map Complex.ofReal).traceNorm) ^ 2 := hsq
      _ ≤ (M.rank : ℝ) * ∑ x : BitString n, ∑ y : BitString n, M x y ^ 2 :=
          traceNorm_sq_le_rank_mul_sum_sq M
      _ ≤ (M.rank : ℝ) * (K ^ 2 * ((2 : ℝ) ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_left hfro (Nat.cast_nonneg _)
      _ = (K ^ 2 * (M.rank : ℝ)) * ((2 : ℝ) ^ n) ^ 2 := by ring
  have hlhs : ((2 : ℝ) ^ ((n : ℝ) / 400) * (2 : ℝ) ^ n) ^ 2 =
      (2 : ℝ) ^ ((n : ℝ) / 200) * ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 400)) 2, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  rw [hlhs] at hcomb
  exact le_of_mul_le_mul_right hcomb (by positivity)

/-- **Exponential real matrix-rank lower bound for every total Boolean completion of Gap Hamming**:
every total Boolean completion `f` of `GapHammingRel n g` (`0 ≤ g ≤ n / 4`, `n ≥ 1000`) satisfies
`2 ^ (n / 200) ≤ (signMatrix ℝ f).rank`. -/
theorem two_rpow_le_rank_signMatrix_of_gapHammingRel {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    (2 : ℝ) ^ ((n : ℝ) / 200) ≤ ((signMatrix ℝ f).rank : ℝ) := by
  have h := two_rpow_le_mul_rank_of_gapHamming_pmOne_bounded hn hg0 hg
    (M := signMatrix ℝ f) (K := 1)
    (fun x y h => by simp [signMatrix_apply, (hf x y).1 h])
    (fun x y h => by simp [signMatrix_apply, (hf x y).2 h])
    (fun x y => by simp only [signMatrix_apply]; split_ifs <;> norm_num)
  simpa only [one_pow, one_mul] using h

end GapHammingCorollaries

/-! ### Section 5: Approximate factorization norm `γ₂^α` lower bound for Gap Hamming completions -/

section GapHammingApproxNorm

private theorem symmetrizeMatrix_le_of_forall_le {n : ℕ}
    {M : Matrix (BitString n) (BitString n) ℝ} {c : ℝ} {x y : BitString n}
    (h : ∀ x' y', hammingDist x' y' = hammingDist x y → M x' y' ≤ c) :
    symmetrizeMatrix M x y ≤ c := by
  simp only [symmetrizeMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
    smul_eq_mul]
  have hpos : (0 : ℝ) < (2 ^ n * n.factorial : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))
  have hsum : ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
      M (cubeAction z π x) (cubeAction z π y) ≤
      ((2 ^ n * n.factorial : ℕ) : ℝ) * c := by
    calc ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n), M (cubeAction z π x) (cubeAction z π y)
        ≤ ∑ _z : BitString n, ∑ _π : Equiv.Perm (Fin n), c :=
          sum_le_sum fun z _ => sum_le_sum fun π _ => h _ _ (hammingDist_cubeAction z π x y)
      _ = ((2 ^ n * n.factorial : ℕ) : ℝ) * c := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
  calc ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * _
      ≤ ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * (((2 ^ n * n.factorial : ℕ) : ℝ) * c) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = c := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private theorem le_symmetrizeMatrix_of_forall_le {n : ℕ}
    {M : Matrix (BitString n) (BitString n) ℝ} {c : ℝ} {x y : BitString n}
    (h : ∀ x' y', hammingDist x' y' = hammingDist x y → c ≤ M x' y') :
    c ≤ symmetrizeMatrix M x y := by
  simp only [symmetrizeMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
    smul_eq_mul]
  have hpos : (0 : ℝ) < (2 ^ n * n.factorial : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))
  have hsum : ((2 ^ n * n.factorial : ℕ) : ℝ) * c ≤
      ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
        M (cubeAction z π x) (cubeAction z π y) := by
    calc ((2 ^ n * n.factorial : ℕ) : ℝ) * c
        = ∑ _z : BitString n, ∑ _π : Equiv.Perm (Fin n), c := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
      _ ≤ ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n), M (cubeAction z π x) (cubeAction z π y) :=
          sum_le_sum fun z _ => sum_le_sum fun π _ => h _ _ (hammingDist_cubeAction z π x y)
  calc c = ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * (((2 ^ n * n.factorial : ℕ) : ℝ) * c) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * _ :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)

private theorem binom_expect_le_neg_half {n : ℕ} {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα : 1 ≤ α) {g : ℕ → ℝ} {bad : Finset ℕ} (hbad_sub : bad ⊆ range (n + 1))
    (hbad_le : ∑ k ∈ bad, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ (4 * α)⁻¹)
    (hg_all : ∀ k ∈ range (n + 1), g k ≤ α)
    (hg_good : ∀ k ∈ range (n + 1), k ∉ bad → g k ≤ -1) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * g k ≤ -(1 / 2) := by
  let wK : ℕ → ℝ := fun k => (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
  have hwK_nonneg : ∀ k, 0 ≤ wK k := fun k => by
    dsimp only [wK]
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hwK_sum : ∑ k ∈ range (n + 1), wK k = 1 := by
    have hb := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hb
    rw [hb]
    refine sum_congr rfl fun k _ => by dsimp only [wK]; ring
  have hpt : ∀ k ∈ range (n + 1),
      wK k * g k ≤ -wK k + if k ∈ bad then (α + 1) * wK k else 0 := fun k hk => by
    by_cases hkb : k ∈ bad
    · simp only [hkb, ↓reduceIte]
      have h1 := hg_all k hk
      nlinarith [hwK_nonneg k]
    · simp only [hkb, ↓reduceIte, add_zero]
      have h1 := hg_good k hk hkb
      nlinarith [hwK_nonneg k]
  have hfilt : (range (n + 1)).filter (fun k => k ∈ bad) = bad := by
    ext k; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hk => hbad_sub hk
  calc ∑ k ∈ range (n + 1), wK k * g k
      ≤ ∑ k ∈ range (n + 1), (-wK k + if k ∈ bad then (α + 1) * wK k else 0) := sum_le_sum hpt
    _ = -(∑ k ∈ range (n + 1), wK k) + (α + 1) * ∑ k ∈ bad, wK k := by
        rw [sum_add_distrib, sum_neg_distrib, ← sum_filter, hfilt, ← mul_sum]
    _ ≤ -1 + (α + 1) * (4 * α)⁻¹ := by
        rw [hwK_sum]
        linarith [mul_le_mul_of_nonneg_left hbad_le (by linarith : 0 ≤ α + 1)]
    _ ≤ -(1 / 2) := by
        have hαpos : 0 < 4 * α := by linarith
        have h1 : (α + 1) * (4 * α)⁻¹ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hαpos (by norm_num)]
          linarith
        linarith

/-- **Approximate factorization norm `γ₂^α` lower bound for total Boolean completions of
`GapHammingRel n g`**: for every `n ≥ 1`, `g ≥ 0`, `α ≥ 1`, and every total Boolean function
`f : BitString n → BitString n → Bool` completing `GapHammingRel n g`, whenever
`2 * g / n + √(2 * log (4 * α) / n) ≤ 1 / 2`:
`1 / (4 * g / n + 2 * √(2 * log (4 * α) / n)) ≤ γ₂^α(signMatrix ℝ f)`. -/
theorem gamma2Approx_ge_of_gapHammingRel {n : ℕ} {g α : ℝ}
    (hn : 1 ≤ n) (hg0 : 0 ≤ g) (hα : 1 ≤ α)
    (hw_half : 2 * g / (n : ℝ) + Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) ≤ 1 / 2)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    1 / (4 * g / (n : ℝ) + 2 * Real.sqrt (2 * Real.log (4 * α) / (n : ℝ))) ≤
      gamma2Approx α (signMatrix ℝ f) := by
  have hsq : ∀ x y, signMatrix ℝ f x y ^ 2 = 1 := fun x y => by
    simp only [signMatrix_apply]; split_ifs <;> norm_num
  refine le_gamma2Approx (exists_isGamma2Approx_of_sq_eq_one hα hsq) fun B ⟨M, hM, hbd⟩ => ?_
  -- Symmetrize `M` to a radial XOR-invariant matrix `Msym x y = h (x + y)`.
  let Msym := symmetrizeMatrix M
  let h : BitString n → ℝ := fun w => Msym w 0
  have hh_sym : ∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → h x = h y :=
    fun x y hxy => symmetrizeMatrix_eq_of_hammingDist_eq M hxy
  have hMsym_eq : Msym = Matrix.of fun x y : BitString n => h (x + y) := by
    ext x y
    exact symmetrizeMatrix_eq_of_hammingDist_eq M (hammingDist_eq_hammingDist_add_zero x y)
  -- Entrywise bounds on `M` transfer to `h`.
  have hM_le_neg1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y ≤ -1 := fun x y hd => by
    have h1 := (hbd x y).1
    rw [signMatrix_apply, (hf x y).1 hd] at h1
    simp only [↓reduceIte, neg_one_mul] at h1
    linarith
  have hM_ge_one : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → 1 ≤ M x y := fun x y hd => by
    have h1 := (hbd x y).1
    rw [signMatrix_apply, (hf x y).2 hd] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h1
    exact h1
  have hM_abs : ∀ x y, |M x y| ≤ α := fun x y => by
    have h1 := hbd x y
    rw [signMatrix_apply] at h1
    cases hfxy : f x y
    · rw [hfxy] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h1
      exact abs_le.mpr ⟨by linarith, h1.2⟩
    · rw [hfxy] at h1
      simp only [↓reduceIte, neg_one_mul] at h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh_le_neg1 : ∀ w, (hammingDist w 0 : ℝ) ≤ (n : ℝ) / 2 - g → h w ≤ -1 := fun w hw =>
    symmetrizeMatrix_le_of_forall_le fun x' y' hd => hM_le_neg1 x' y' (by rwa [hd])
  have hh_ge_one : ∀ w, (n : ℝ) / 2 + g ≤ (hammingDist w 0 : ℝ) → 1 ≤ h w := fun w hw =>
    le_symmetrizeMatrix_of_forall_le fun x' y' hd => hM_ge_one x' y' (by rwa [hd])
  have hh_le_α : ∀ w, h w ≤ α := fun w =>
    symmetrizeMatrix_le_of_forall_le fun x' y' _ => (abs_le.mp (hM_abs x' y')).2
  have hh_ge_neg_α : ∀ w, -α ≤ h w := fun w =>
    le_symmetrizeMatrix_of_forall_le fun x' y' _ => (abs_le.mp (hM_abs x' y')).1
  -- Fourier `ℓ₁` norm is bounded by `B`.
  have hL_le_B : ∑ S : Finset (Fin n), |fourierCoeff h S| ≤ B := by
    have htr1 := two_pow_mul_sum_abs_fourierCoeff_le_traceNorm h
    rw [← hMsym_eq] at htr1
    have htr2 := htr1.trans (traceNorm_symmetrizeMatrix_le M)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdiv : ∑ S : Finset (Fin n), |fourierCoeff h S| ≤
        (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
      rw [le_div_iff₀ h2n_pos, mul_comm]
      exact htr2
    exact hdiv.trans ((traceNorm_div_two_pow_le_gamma2Norm M).trans (gamma2Norm_le hM))
  -- Radial polynomial `F(w) = ∑_{j ≤ n} c_j w^j` and its real Bernstein representation.
  let c : ℕ → ℝ := fun j => ∑ S ∈ (univ : Finset (Fin n)).powersetCard j, fourierCoeff h S
  let F : ℝ → ℝ := fun w => ∑ j ∈ range (n + 1), c j * w ^ j
  have hF_bern : ∀ w : ℝ, F w =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) *
          h (prefixBitString n k) := fun w => by
    have hC := sum_fourierCoeff_pow_eq_bernstein h hh_sym (w : ℂ)
    have hre := congrArg Complex.re hC
    have hLHS : (∑ S : Finset (Fin n), (fourierCoeff h S : ℂ) * (w : ℂ) ^ S.card).re = F w := by
      rw [Complex.re_sum]
      have hterm : ∀ S : Finset (Fin n),
          ((fourierCoeff h S : ℂ) * (w : ℂ) ^ S.card).re = fourierCoeff h S * w ^ S.card :=
        fun S => by rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (Fin n))))
        (g := fun S : Finset (Fin n) => S.card) (t := range (n + 1)) (fun S _ =>
          mem_range.mpr (Nat.lt_succ_of_le (by
            simpa only [card_univ, Fintype.card_fin] using card_le_univ S)))]
      refine sum_congr rfl fun j _ => ?_
      have hset : univ.filter (fun S : Finset (Fin n) => S.card = j) =
          (univ : Finset (Fin n)).powersetCard j := by
        ext S; simp [mem_powersetCard]
      rw [hset, sum_mul]
      refine sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
    have hRHS :
        (∑ k ∈ range (n + 1),
          ((n.choose k : ℂ) * (h (prefixBitString n k) : ℂ)) *
            ((1 - (w : ℂ)) / 2) ^ k * ((1 + (w : ℂ)) / 2) ^ (n - k)).re =
        ∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) *
            h (prefixBitString n k) := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun k _ => ?_
      have hcast : ((n.choose k : ℂ) * (h (prefixBitString n k) : ℂ)) *
          ((1 - (w : ℂ)) / 2) ^ k * ((1 + (w : ℂ)) / 2) ^ (n - k) =
          (((n.choose k : ℝ) * ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) *
            h (prefixBitString n k) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [hLHS, hRHS] at hre
    exact hre
  -- Choose `w₀ := 2 g / n + √(2 log (4 α) / n)` and tail radius `t := √(n log (4 α) / 2)`.
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (4 * α) := Real.log_pos (by linarith)
  set w₀ : ℝ := 2 * g / (n : ℝ) + Real.sqrt (2 * Real.log (4 * α) / (n : ℝ))
  have hw₀_pos : 0 < w₀ := by
    have h1 : 0 ≤ 2 * g / (n : ℝ) := by positivity
    have h2 : 0 < Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    linarith
  set t : ℝ := Real.sqrt ((n : ℝ) * Real.log (4 * α) / 2)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_eq : (n : ℝ) * w₀ / 2 - g = t := by
    have h1 : (n : ℝ) * Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) / 2 = t := by
      have h2 : (n : ℝ) / 2 = Real.sqrt (((n : ℝ) / 2) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      rw [show (n : ℝ) * Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) / 2 =
          ((n : ℝ) / 2) * Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) by ring, h2,
        ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hn_pos.ne']
    dsimp only [w₀]
    rw [mul_add, add_div, show (n : ℝ) * (2 * g / (n : ℝ)) / 2 = g by
      field_simp [hn_pos.ne']]
    linarith
  have hexp_t : Real.exp (-2 * t ^ 2 / (n : ℝ)) = (4 * α)⁻¹ := by
    have htsq : t ^ 2 = (n : ℝ) * Real.log (4 * α) / 2 := Real.sq_sqrt (by positivity)
    rw [htsq]
    have harg : -2 * ((n : ℝ) * Real.log (4 * α) / 2) / (n : ℝ) = -Real.log (4 * α) := by
      field_simp [hn_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log (by linarith)]
  -- Upper bound `F w₀ ≤ -1 / 2` via upper-tail Hoeffding on `Bin(n, (1 - w₀) / 2)`.
  have hFw₀ : F w₀ ≤ -(1 / 2) := by
    set p : ℝ := (1 - w₀) / 2
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith
    have hp1 : p ≤ 1 := by dsimp only [p]; linarith
    have h1mp : 1 - p = (1 + w₀) / 2 := by dsimp only [p]; ring
    have hF_rew : F w₀ = ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * h (prefixBitString n k) := by
      rw [hF_bern w₀]; exact sum_congr rfl fun k _ => by rw [← h1mp]
    rw [hF_rew]
    refine binom_expect_le_neg_half hp0 hp1 hα (filter_subset _ _)
      (by rw [← hexp_t]; exact Cslib.sum_filter_le_sub_choose_mul_pow_le n hp0 hp1 ht_nonneg)
      (fun k _ => hh_le_α _) fun k hk hkb => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hnot : ¬ t ≤ (k : ℝ) - (n : ℝ) * p := fun hc => hkb (mem_filter.mpr ⟨hk, hc⟩)
    have hkle : (k : ℝ) ≤ (n : ℝ) / 2 - g := by
      have hnp : (n : ℝ) * p = (n : ℝ) / 2 - (n : ℝ) * w₀ / 2 := by dsimp only [p]; ring
      linarith
    exact hh_le_neg1 _ (by rw [hammingDist_prefixBitString_zero hkn]; exact hkle)
  -- Lower bound `1 / 2 ≤ F (-w₀)` via lower-tail Hoeffding on `Bin(n, (1 + w₀) / 2)`.
  have hFnegw₀ : 1 / 2 ≤ F (-w₀) := by
    set p : ℝ := (1 + w₀) / 2
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith
    have hp1 : p ≤ 1 := by dsimp only [p]; linarith
    have hneg : -F (-w₀) ≤ -(1 / 2) := by
      have hF_rew : -F (-w₀) = ∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (-h (prefixBitString n k)) := by
        rw [hF_bern (-w₀), ← sum_neg_distrib]
        refine sum_congr rfl fun k _ => ?_
        have h1 : (1 - -w₀) / 2 = p := by dsimp only [p]; ring
        have h2 : (1 + -w₀) / 2 = 1 - p := by dsimp only [p]; ring
        rw [h1, h2]; ring
      rw [hF_rew]
      refine binom_expect_le_neg_half hp0 hp1 hα (filter_subset _ _)
        (by rw [← hexp_t]; exact Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n hp0 hp1 ht_nonneg)
        (fun k _ => by linarith [hh_ge_neg_α (prefixBitString n k)]) fun k hk hkb => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hnot : ¬ t ≤ (n : ℝ) * p - (k : ℝ) := fun hc => hkb (mem_filter.mpr ⟨hk, hc⟩)
      have hkge : (n : ℝ) / 2 + g ≤ (k : ℝ) := by
        have hnp : (n : ℝ) * p = (n : ℝ) / 2 + (n : ℝ) * w₀ / 2 := by dsimp only [p]; ring
        linarith
      linarith [hh_ge_one _ (by rw [hammingDist_prefixBitString_zero hkn]; exact hkge)]
    linarith
  -- Apply the Mean Value Theorem to `F` on `[-w₀, w₀] ⊆ [-1/2, 1/2]`.
  have hF_deriv : ∀ w : ℝ, HasDerivAt F
      (∑ j ∈ range (n + 1), c j * ((j : ℝ) * w ^ (j - 1))) w := fun w => by
    have hterm : ∀ j ∈ range (n + 1),
        HasDerivAt (fun s : ℝ => c j * s ^ j) (c j * ((j : ℝ) * w ^ (j - 1))) w := fun j _ => by
      have hp : HasDerivAt (fun s : ℝ => s ^ j) ((j : ℝ) * w ^ (j - 1)) w := by
        simpa only [mul_one] using (hasDerivAt_id' w).fun_pow j
      exact hp.const_mul (c j)
    simpa only [F] using HasDerivAt.fun_sum hterm
  have hF_diff : Differentiable ℝ F := fun w => (hF_deriv w).differentiableAt
  obtain ⟨w₁, hw₁, hslope⟩ := exists_deriv_eq_slope F (by linarith : -w₀ < w₀)
    hF_diff.continuous.continuousOn hF_diff.differentiableOn
  have hw₁_abs : |w₁| ≤ 1 / 2 := by
    rw [abs_le]
    exact ⟨by linarith [hw₁.1, hw_half], by linarith [hw₁.2, hw_half]⟩
  have hderiv_lb : 1 / (2 * w₀) ≤ |deriv F w₁| := by
    rw [hslope]
    have hden : w₀ - -w₀ = 2 * w₀ := by ring
    rw [hden, abs_div, abs_of_pos (by linarith : 0 < 2 * w₀)]
    have hnum : 1 ≤ |F w₀ - F (-w₀)| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact div_le_div_of_nonneg_right hnum (by linarith)
  have hderiv_ub : |deriv F w₁| ≤ ∑ j ∈ range (n + 1), |c j| := by
    rw [(hF_deriv w₁).deriv]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    cases j with
    | zero => simp
    | succ k =>
        rw [Nat.add_sub_cancel, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)), abs_pow]
        have hfac : ((k + 1 : ℕ) : ℝ) * |w₁| ^ k ≤ 1 :=
          calc ((k + 1 : ℕ) : ℝ) * |w₁| ^ k
              ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
                mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt k.lt_two_pow_self)
                  (pow_le_pow_left₀ (abs_nonneg _) hw₁_abs k) (by positivity) (by positivity)
            _ = (2 * (1 / 2 : ℝ)) ^ k := (mul_pow _ _ _).symm
            _ = 1 := by norm_num
        exact mul_le_of_le_one_right (abs_nonneg _) hfac
  have hc_sum_le : ∑ j ∈ range (n + 1), |c j| ≤ ∑ S : Finset (Fin n), |fourierCoeff h S| := by
    calc ∑ j ∈ range (n + 1), |c j|
        ≤ ∑ j ∈ range (n + 1),
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard j, |fourierCoeff h S| :=
          sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ range (n + 1),
            ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = j), |fourierCoeff h S| := by
          refine sum_congr rfl fun j _ => ?_
          have hset : (univ : Finset (Fin n)).powersetCard j =
              univ.filter (fun S : Finset (Fin n) => S.card = j) := by
            ext S; simp [mem_powersetCard]
          rw [hset]
      _ = ∑ S : Finset (Fin n), |fourierCoeff h S| :=
          Finset.sum_fiberwise_of_maps_to (fun S _ =>
            mem_range.mpr (Nat.lt_succ_of_le (by
              simpa only [card_univ, Fintype.card_fin] using card_le_univ S))) _
  have h2w₀ : 2 * w₀ = 4 * g / (n : ℝ) + 2 * Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) := by
    dsimp only [w₀]; ring
  rw [← h2w₀]
  exact hderiv_lb.trans (hderiv_ub.trans (hc_sum_le.trans hL_le_B))

/-- **Concrete `Ω(√n)` lower bound on `γ₂^3` for Gap Hamming at gap `g = √n`**: for every
`n ≥ 100` and every total Boolean completion `f` of `GapHammingRel n (Real.sqrt n)`,
`√n / 10 ≤ γ₂^3(signMatrix ℝ f)`. -/
theorem sqrt_div_ten_le_gamma2Approx_three_of_gapHammingRel {n : ℕ} (hn : 100 ≤ n)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n (Real.sqrt n) x y (f x y)) :
    Real.sqrt (n : ℝ) / 10 ≤ gamma2Approx 3 (signMatrix ℝ f) := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (100 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hsqn_ge : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hlog12 : Real.log (4 * (3 : ℝ)) < 2.8 := by
    have h12 : (4 * 3 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    calc Real.log (4 * (3 : ℝ)) ≤ Real.log ((2 : ℝ) ^ 4) := Real.log_le_log (by norm_num) h12
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ < 2.8 := by linarith
  have hterm1 : 2 * Real.sqrt (n : ℝ) / (n : ℝ) = 2 / Real.sqrt (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    field_simp [hsqn_pos.ne', (by linarith : (n : ℝ) ≠ 0)]
    linarith [hsq]
  have hterm2 : Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) ≤ 2.5 / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div (by positivity)]
    refine div_le_div_of_nonneg_right ?_ hsqn_pos.le
    rw [show (2.5 : ℝ) = Real.sqrt (2.5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hw_le : 2 * Real.sqrt (n : ℝ) / (n : ℝ) +
      Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) ≤ 4.5 / Real.sqrt (n : ℝ) := by
    rw [hterm1]
    have : 2 / Real.sqrt (n : ℝ) + 2.5 / Real.sqrt (n : ℝ) = 4.5 / Real.sqrt (n : ℝ) := by ring
    linarith
  have hw_half : 2 * Real.sqrt (n : ℝ) / (n : ℝ) +
      Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) ≤ 1 / 2 := by
    have h1 : 4.5 / Real.sqrt (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hsqn_pos (by norm_num)]
      linarith
    exact hw_le.trans h1
  have hmain := gamma2Approx_ge_of_gapHammingRel hn1 (Real.sqrt_nonneg _)
    (by norm_num : (1 : ℝ) ≤ 3) hw_half hf
  have hden_le : 4 * Real.sqrt (n : ℝ) / (n : ℝ) +
      2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) ≤ 10 / Real.sqrt (n : ℝ) := by
    have h1 : 4 * Real.sqrt (n : ℝ) / (n : ℝ) +
        2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) =
        2 * (2 * Real.sqrt (n : ℝ) / (n : ℝ) +
          Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ))) := by ring
    rw [h1]
    have h2 : 2 * (4.5 / Real.sqrt (n : ℝ)) ≤ 10 / Real.sqrt (n : ℝ) := by
      rw [show 2 * (4.5 / Real.sqrt (n : ℝ)) = 9 / Real.sqrt (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hsqn_pos.le
    linarith
  have hden_pos : 0 < 4 * Real.sqrt (n : ℝ) / (n : ℝ) +
      2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) := by
    have hlog_pos : 0 < Real.log (4 * (3 : ℝ)) := Real.log_pos (by norm_num)
    have h1 : 0 ≤ 4 * Real.sqrt (n : ℝ) / (n : ℝ) := by positivity
    have h2 : 0 < 2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) := by positivity
    linarith
  calc Real.sqrt (n : ℝ) / 10
      = 1 / (10 / Real.sqrt (n : ℝ)) := by field_simp [hsqn_pos.ne']
    _ ≤ 1 / (4 * Real.sqrt (n : ℝ) / (n : ℝ) +
          2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ))) :=
        one_div_le_one_div_of_le hden_pos hden_le
    _ ≤ gamma2Approx 3 (signMatrix ℝ f) := hmain

end GapHammingApproxNorm

end Cslib.Communication
