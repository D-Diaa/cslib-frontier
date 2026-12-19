/-
Copyright (c) 2024 Alex Kontorovich, Terence Tao,
  2026 PrimeNumberTheoremAnd Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich, Terence Tao, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Sobolev
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier decay bounds for Sobolev and differentiable functions

This module establishes Fourier-transform and whole-line oscillatory-integral decay bounds from
integrable derivatives and `W^{2,1}(ℝ, ℂ)` regularity (`W21`), supporting downstream analytic
number theory developments.

Ported and adapted from `PrimeNumberTheoremAnd.Fourier` in
[AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
(Apache-2.0, commit `471f10c8164d59ed782680c5cd5d884e632e43c9`). Local adaptations place public
declarations under `Cslib.ForMathlib.Analysis`, prune trivial Mathlib and `simp` wrappers,
generalize `norm_fourier_le_integral_deriv_div` to arbitrary complex normed spaces, derive the
`0 < T` oscillatory decay bound from the `T ≠ 0` case, and add the explicit quadratic-decay
bound `norm_fourier_le_const_div_one_add_sq` for `W21` via Mathlib's
`Real.one_add_sq_mul_norm_fourier_le`. These whole-line `L¹`-derivative bounds are disjoint from
the finite-interval van der Corput and Kusmin–Landau bounds in
`CslibFrontier/Foundations/Analysis/OscillatoryIntegral.lean`.

## Main results

* `Cslib.ForMathlib.Analysis.fourierIntegral_self_add_deriv_deriv`: for `f : W21` and `u : ℝ`,
  `(1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u = 𝓕 (fun x => f x - (4 * π ^ 2)⁻¹ * deriv^[2] f x) u`.
* `Cslib.ForMathlib.Analysis.norm_fourier_le_const_div_one_add_sq`: explicit quadratic Fourier
  decay `‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ / (1 + u ^ 2)` for `f : W21`.
* `Cslib.ForMathlib.Analysis.norm_fourier_le_integral_deriv_div`: first-order decay
  `‖𝓕 g w‖ ≤ (∫ x, ‖deriv g x‖) / (2 * π * |w|)` for differentiable `g` with `g, deriv g ∈ L¹`
  and `w ≠ 0`.
* `Cslib.ForMathlib.Analysis.norm_oscillatory_integral_le_integral_deriv_div_abs`,
  `Cslib.ForMathlib.Analysis.norm_oscillatory_integral_le_integral_deriv_div`: whole-line
  oscillatory-integral bounds `‖∫ y, g y * Complex.exp (T * I * y)‖ ≤ (∫ x, ‖deriv g x‖) / |T|`
  (for `T ≠ 0`) and `/ T` (for `0 < T`).
-/

public section

namespace Cslib.ForMathlib.Analysis

open FourierTransform Real Complex MeasureTheory
open scoped FourierTransform

/-- For `f : W21` and `u : ℝ`, multiplying `𝓕 f u` by `1 + u ^ 2` yields the Fourier transform
of `x ↦ f x - (4 * π ^ 2)⁻¹ * deriv^[2] f x`. -/
theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + (u : ℂ) ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun x : ℝ => (f x - (1 / (4 * (π : ℂ) ^ 2)) * deriv^[2] f x : ℂ)) u := by
  have h1 : 𝓕 (deriv (f : ℝ → ℂ)) u = (2 * π * I * u) * 𝓕 (f : ℝ → ℂ) u := by
    simpa [smul_eq_mul] using
      congrFun (Real.fourier_deriv f.integrable_fun f.differentiable f.integrable_deriv) u
  have h2 : 𝓕 (deriv (deriv (f : ℝ → ℂ))) u =
      (2 * π * I * u) * 𝓕 (deriv (f : ℝ → ℂ)) u := by
    simpa [smul_eq_mul] using
      congrFun
        (Real.fourier_deriv f.integrable_deriv f.deriv.differentiable f.integrable_deriv_deriv) u
  have h_sub :
      𝓕 (fun x : ℝ => (f x - (1 / (4 * (π : ℂ) ^ 2)) * deriv^[2] f x : ℂ)) u =
        𝓕 (f : ℝ → ℂ) u - (1 / (4 * (π : ℂ) ^ 2)) * 𝓕 (deriv (deriv (f : ℝ → ℂ))) u := by
    have h_int1 : Integrable (fun x : ℝ => 𝐞 (-inner ℝ x u) • f x) :=
      (Real.fourierIntegral_convergent_iff u).2 f.integrable_fun
    have h_int2 : Integrable
        (fun x : ℝ => 𝐞 (-inner ℝ x u) • ((1 / (4 * (π : ℂ) ^ 2)) * deriv (deriv f) x)) :=
      (Real.fourierIntegral_convergent_iff u).2 (f.integrable_deriv_deriv.const_mul _)
    simp only [Real.fourier_eq, Function.iterate_succ, Function.iterate_zero_apply,
      Function.comp_apply, smul_sub]
    rw [integral_sub h_int1 h_int2, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [h_sub, h2, h1]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  rw [Complex.I_sq]
  ring

/-- Explicit quadratic Fourier decay for `W21`: `‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ / (1 + u ^ 2)`. -/
theorem norm_fourier_le_const_div_one_add_sq (f : W21) (u : ℝ) :
    ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ / (1 + u ^ 2) := by
  have h := Real.one_add_sq_mul_norm_fourier_le f.smooth f.integrable u
  have h2 : (fun v => ‖iteratedDeriv 2 (f : ℝ → ℂ) v‖) = fun v => ‖deriv (deriv f) v‖ := by
    ext v
    simp [iteratedDeriv_succ]
  rw [h2] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h.trans_eq rfl

/-- Fourier-transform decay from an integrable derivative: for differentiable `g : ℝ → E` with
both `g` and `deriv g` integrable, `‖𝓕 g w‖ ≤ (∫ x, ‖deriv g x‖ ∂volume) / ((2 * π) * |w|)`
whenever `w ≠ 0`. -/
theorem norm_fourier_le_integral_deriv_div
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℝ → E) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {w : ℝ} (hw : w ≠ 0) :
    ‖𝓕 g w‖ ≤ (∫ x, ‖deriv g x‖ ∂volume) / ((2 * Real.pi) * |w|) := by
  have hmul : 𝓕 (deriv g) w = (2 * Real.pi * Complex.I * (w : ℂ)) • 𝓕 g w := by
    simpa [mul_assoc] using congrFun (Real.fourier_deriv hg hdiff hg') w
  have h_fourier : ‖𝓕 (deriv g) w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume :=
    Real.norm_fourier_le_integral_norm (deriv g) w
  have hleft : ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ =
      ‖(2 * Real.pi * Complex.I * (w : ℂ)) • 𝓕 g w‖ := by
    rw [norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have hmain : ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    rw [hleft, ← hmul]
    exact h_fourier
  exact (le_div_iff₀ (by positivity)).mpr
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmain)

/-- Oscillatory-integral decay bound for `T ≠ 0`:
`‖∫ y, g y * Complex.exp (T * I * y) ∂volume‖ ≤ (∫ x, ‖deriv g x‖ ∂volume) / |T|`. -/
theorem norm_oscillatory_integral_le_integral_deriv_div_abs
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : T ≠ 0) :
    ‖∫ y, g y * Complex.exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / |T| := by
  have hw : -T / (2 * Real.pi) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hT) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq : (∫ y, g y * Complex.exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
      𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm (g y)]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = |T| := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    field_simp [Real.pi_ne_zero]
  rw [hden]

/-- Oscillatory-integral decay bound for `0 < T`:
`‖∫ y, g y * Complex.exp (T * I * y) ∂volume‖ ≤ (∫ x, ‖deriv g x‖ ∂volume) / T`. -/
theorem norm_oscillatory_integral_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : 0 < T) :
    ‖∫ y, g y * Complex.exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / T := by
  simpa [abs_of_pos hT] using
    norm_oscillatory_integral_le_integral_deriv_div_abs g hg hdiff hg' hT.ne'

private example :
    ∃ f : W21, f 0 = 1 ∧
      (∀ u : ℝ, ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ / (1 + u ^ 2)) ∧
      ‖∫ y, f y * Complex.exp ((2 : ℝ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
        (∫ x, ‖deriv f x‖ ∂volume) / 2 := by
  let φ : ℝ → ℂ := fun x => (Real.exp (-x ^ 2) : ℂ)
  have hcd : ContDiff ℝ 2 φ :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).neg.exp)
  have hd1 : ∀ x : ℝ, deriv φ x = ((-2 * x * Real.exp (-x ^ 2) : ℝ) : ℂ) := fun x => by
    have h := ((((hasDerivAt_pow 2 x).neg).exp).ofReal_comp).deriv
    simpa [φ, mul_comm, mul_left_comm, mul_assoc] using h
  have hd2 : ∀ x : ℝ, deriv (deriv φ) x =
      (((-2 + 4 * x ^ 2) * Real.exp (-x ^ 2) : ℝ) : ℂ) := fun x => by
    rw [show deriv φ = fun y : ℝ => ((-2 * y * Real.exp (-y ^ 2) : ℝ) : ℂ) from funext hd1]
    have hx : HasDerivAt (fun y : ℝ => -2 * y * Real.exp (-y ^ 2))
        ((-2 + 4 * x ^ 2) * Real.exp (-x ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2))
          ((-2 * x) * Real.exp (-x ^ 2)) x := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 x).neg).exp
      convert h1.mul h2 using 1
      ring
    simpa using hx.ofReal_comp.deriv
  have h0r : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).congr
      (Filter.Eventually.of_forall fun x => by simp only [neg_one_mul])
  have hint0 : Integrable φ := Complex.ofRealCLM.integrable_comp h0r
  have hint1 : Integrable (deriv φ) := by
    have h1r : Integrable (fun x : ℝ => -2 * x * Real.exp (-x ^ 2)) := by
      refine ((integrable_mul_exp_neg_mul_sq one_pos).const_mul (-2)).congr ?_
      exact Filter.Eventually.of_forall fun x => by simp only [neg_one_mul, mul_assoc]
    exact (Complex.ofRealCLM.integrable_comp h1r).congr
      (Filter.Eventually.of_forall fun x => (hd1 x).symm)
  have hint2 : Integrable (deriv (deriv φ)) := by
    have hbd : Integrable (fun x : ℝ => 10 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
      (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul 10
    refine hbd.mono' ((hcd.iterate_deriv' 0 2).continuous).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [hd2 x, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_sq : x ^ 2 ≤ 2 * Real.exp (x ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (x ^ 2 / 2)]
    have habs : |-2 + 4 * x ^ 2| ≤ 2 + 4 * x ^ 2 :=
      (abs_add_le (-2 : ℝ) (4 * x ^ 2)).trans (by simp [abs_of_nonneg (sq_nonneg x)])
    have h1_le : (1 : ℝ) ≤ Real.exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
    calc |-2 + 4 * x ^ 2| * Real.exp (-x ^ 2)
        ≤ (2 + 4 * x ^ 2) * Real.exp (-x ^ 2) :=
          mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ ≤ (10 * Real.exp (x ^ 2 / 2)) * Real.exp (-x ^ 2) := by
          gcongr
          linarith
      _ = 10 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
  let f : W21 := ⟨φ, hcd, fun k hk => by
    match k with
    | 0 => simpa using hint0
    | 1 => simpa [iteratedDeriv_one] using hint1
    | 2 => simpa [iteratedDeriv_succ] using hint2⟩
  refine ⟨f, by simp [f, φ], norm_fourier_le_const_div_one_add_sq f, ?_⟩
  exact norm_oscillatory_integral_le_integral_deriv_div f f.integrable_fun f.differentiable
    f.integrable_deriv (by norm_num)

end Cslib.ForMathlib.Analysis
