/-
Copyright (c) 2026 Robby Sneiderman, PrimeNumberTheoremAnd, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.LaplaceTransform.DirichletSincKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bilateral Laplace and Mellin Vertical-Line Inversion

This module defines the bilateral Laplace transform (`laplaceTransformBilateral`, `laplaceIntegral`)
and its symmetric truncated vertical-line inversion integrals (`laplaceInvLineTrunc` and the
Mellin-variable `x^s` form `laplaceIntegralCpowTrunc`), proves vertical-line continuity under
weighted `L¹` integrability (`continuous_laplaceIntegral_verticalLine_of_integrable`,
`continuous_laplaceIntegral_verticalLine_add_of_integrable`), reduces Bromwich vertical-line
inversion to truncated Fourier inversion
(`laplaceInvLineTrunc_tendsto_laplaceTransformBilateral_eq`), and deduces Mellin-variable
vertical-line inversion (`laplaceIntegralCpowTrunc_tendsto_of_integrable_local_quotient`).

Adapted from `LaplaceInversion.lean` in
`AlexKontorovich/PrimeNumberTheoremAnd` (commit `471f10c8164d59ed782680c5cd5d884e632e43c9`),
strengthening the vertical-line continuity statements by dropping the continuity hypothesis on
the source function: dominated convergence in `t` only needs a.e. strong measurability in `y`,
which follows from weighted `L¹` integrability, while continuity in `t` comes from the kernel
`t ↦ Complex.exp (-(t * I * y))`.

## Main definitions

* `Cslib.ForMathlib.LaplaceTransform.laplaceTransformBilateral`: vector-valued bilateral Laplace
  transform `∫ x, exp (-s * x) • f x`.
* `Cslib.ForMathlib.LaplaceTransform.laplaceIntegral`: scalar multiplication-form bilateral
  (two-sided) Laplace integral `∫ y, f y * exp (-s * y)`, equal to `laplaceTransformBilateral` on
  `E = ℂ` (`laplaceIntegral_eq_laplaceTransformBilateral`).
* `Cslib.ForMathlib.LaplaceTransform.laplaceInvLineTrunc`: symmetric truncated Bromwich integral
  `(2π)⁻¹ • ∫ t in (-T)..T, exp ((σ + t * I) * x) • F (σ + t * I)`.
* `Cslib.ForMathlib.LaplaceTransform.laplaceIntegralCpowTrunc`: symmetric truncated Mellin-type
  inversion integral `(2π)⁻¹ * ∫ t in (-T)..T, laplaceIntegral f (σ + t * I) * x ^ (σ + t * I)`.

## Main results

* `laplaceIntegral_eq_laplaceTransformBilateral`, `laplaceTransformBilateral_eq_fourier`,
  `laplaceInvLineTrunc_laplaceTransformBilateral_eq_fourierInvTrunc`, and
  `laplaceIntegralCpowTrunc_eq_laplaceInvLineTrunc`: exact bridges relating `laplaceIntegral` to
  `laplaceTransformBilateral` and the bilateral Laplace transform and its truncated vertical-line
  inversion integrals to the Fourier transform and `fourierInvTrunc`.
* `Cslib.ForMathlib.LaplaceTransform.continuous_laplaceIntegral_verticalLine_add_of_integrable`,
  `Cslib.ForMathlib.LaplaceTransform.continuous_laplaceIntegral_verticalLine_of_integrable`:
  continuity of `laplaceIntegral f` along vertical lines `σ + t * I` and `σ - t * I` when
  `y ↦ exp (-σ * y) * f y` is integrable.
* `Cslib.ForMathlib.LaplaceTransform.laplaceInvLineTrunc_tendsto_laplaceTransformBilateral_eq`:
  vertical-line bilateral Laplace inversion bridge reducing convergence of `laplaceInvLineTrunc`
  to truncated Fourier inversion `fourierInvTrunc` of the exponentially weighted source.
* `Cslib.ForMathlib.LaplaceTransform.laplaceIntegralCpowTrunc_tendsto_of_integrable_local_quotient`:
  principal-value Mellin vertical-line inversion (`laplaceIntegralCpowTrunc f σ x T → f (log x)`)
  for `0 < x` under weighted `L¹` integrability and local quotient integrability on `(-R, R)`.

## References

* [Mellin1910], §7 eqs. (42)–(43), p. 317 (GDZ PDF p. 14), and §8 Satz I'–II', eqs. (62)–(63),
  pp. 321–323 (GDZ PDF pp. 18–20), for the Mellin transform and vertical-line inversion via
  `Φ(t) = (2π i)⁻¹ ∫_{a-i∞}^{a+i∞} F(z) t^{-z} dz` under the change of variables `t = e^{-y}`
  (`x = t⁻¹`, `f (log x)`).
* [Perron1908], §5, eqs. (34)–(38), pp. 122–124 (GDZ PDF pp. 29–31), for the symmetric
  principal-value vertical-line convention `lim_{h → ∞} ∫_{a-ih}^{a+ih}`.
-/

public section

namespace Cslib.ForMathlib.LaplaceTransform

open Real Complex MeasureTheory Filter FourierTransform
open Cslib.ForMathlib.Analysis
open scoped FourierTransform Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The bilateral Laplace transform on a vertical complex line,
`∫ x : ℝ, Complex.exp (-s * (x : ℂ)) • f x`. -/
@[expose] def laplaceTransformBilateral (f : ℝ → E) (s : ℂ) : E :=
  ∫ x : ℝ, Complex.exp (-s * (x : ℂ)) • f x

/-- Complex-valued bilateral (two-sided) Laplace integral, written in multiplication form; kept
for compatibility with `PrimeNumberTheoremAnd` and equal to `laplaceTransformBilateral` on `ℂ`
(`laplaceIntegral_eq_laplaceTransformBilateral`). -/
@[expose] def laplaceIntegral (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ y : ℝ, f y * Complex.exp (-s * (y : ℂ))

/-- Symmetric truncated inverse bilateral Laplace integral along the vertical line
`re s = sigma`. -/
@[expose] def laplaceInvLineTrunc (sigma : ℝ) (F : ℂ → E) (x T : ℝ) : E :=
  (1 / (2 * π) : ℝ) •
    ∫ t in (-T)..T, Complex.exp (((sigma : ℂ) + (t : ℂ) * I) * (x : ℂ)) •
      F ((sigma : ℂ) + (t : ℂ) * I)

/-- The truncated inverse bilateral Laplace integral in the multiplication
`x ^ s` form used by Mellin inversion and Perron-type contour arguments. -/
@[expose] def laplaceIntegralCpowTrunc (f : ℝ → ℂ) (sigma x T : ℝ) : ℂ :=
  (1 / (2 * (π : ℂ))) *
    ∫ t in (-T)..T, laplaceIntegral f ((sigma : ℂ) + (t : ℂ) * I) *
      (x : ℂ) ^ ((sigma : ℂ) + (t : ℂ) * I)

/-- The multiplication-form `laplaceIntegral` agrees with `laplaceTransformBilateral` on `ℂ`. -/
theorem laplaceIntegral_eq_laplaceTransformBilateral (f : ℝ → ℂ) (s : ℂ) :
    laplaceIntegral f s = laplaceTransformBilateral f s := by
  unfold laplaceIntegral laplaceTransformBilateral
  congr with y
  rw [smul_eq_mul, mul_comm]

/-- Continuity of the bilateral Laplace integral along the `sigma + t * I` vertical line,
under integrability of the exponentially weighted source on that line. -/
theorem continuous_laplaceIntegral_verticalLine_add_of_integrable
    {f : ℝ → ℂ} {sigma : ℝ}
    (hf_int : Integrable (fun y : ℝ => Complex.exp (-((sigma : ℂ) * (y : ℂ))) * f y)) :
    Continuous (fun t : ℝ => laplaceIntegral f ((sigma : ℂ) + (t : ℂ) * I)) := by
  rw [continuous_iff_continuousAt]
  intro t0
  let g : ℝ → ℂ := fun y => Complex.exp (-((sigma : ℂ) * (y : ℂ))) * f y
  let F : ℝ → ℝ → ℂ := fun t y => Complex.exp (-((t : ℂ) * I * (y : ℂ))) * g y
  have hF_eq : ∀ t y : ℝ, F t y = f y * Complex.exp (-(((sigma : ℂ) + (t : ℂ) * I) * (y : ℂ))) := by
    intro t y
    dsimp [F, g]
    rw [← mul_assoc, mul_comm _ (f y), mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hF_meas : ∀ᶠ t in 𝓝 t0, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t =>
      ((by fun_prop : Continuous fun y : ℝ => Complex.exp (-((t : ℂ) * I * (y : ℂ))))
        |>.aestronglyMeasurable).mul hf_int.aestronglyMeasurable
  have h_bound : ∀ᶠ t in 𝓝 t0, ∀ᵐ y ∂volume, ‖F t y‖ ≤ ‖g y‖ :=
    Eventually.of_forall fun t => Eventually.of_forall fun y => by
      dsimp [F]
      rw [norm_mul, show -((t : ℂ) * I * (y : ℂ)) = (((-(t * y) : ℝ) : ℂ) * I) by
        push_cast
        ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h_lim : ∀ᵐ y ∂volume, Tendsto (fun t => F t y) (𝓝 t0) (𝓝 (F t0 y)) :=
    Eventually.of_forall fun y => (by fun_prop : Continuous fun t : ℝ => F t y).continuousAt
  have h_tendsto := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (fun y => ‖g y‖) hF_meas h_bound hf_int.norm h_lim
  unfold ContinuousAt laplaceIntegral
  simpa only [hF_eq, neg_mul] using h_tendsto

/-- Continuity of the bilateral Laplace integral along the `sigma - t * I` vertical line,
under integrability of the exponentially weighted source on that line. -/
theorem continuous_laplaceIntegral_verticalLine_of_integrable
    {f : ℝ → ℂ} {sigma : ℝ}
    (hf_int : Integrable (fun y : ℝ => Complex.exp (-((sigma : ℂ) * (y : ℂ))) * f y)) :
    Continuous (fun t : ℝ => laplaceIntegral f ((sigma : ℂ) - (t : ℂ) * I)) := by
  have hcomp : Continuous (fun t : ℝ => laplaceIntegral f ((sigma : ℂ) + ((-t : ℝ) : ℂ) * I)) :=
    (continuous_laplaceIntegral_verticalLine_add_of_integrable hf_int).comp continuous_neg
  refine hcomp.congr fun t => ?_
  congr 2
  push_cast
  ring

/-- The bilateral Laplace transform at `s` is the Fourier transform of the exponentially weighted
source `x ↦ exp (-(re s) * x) • f x` at frequency `im s / (2π)`. -/
theorem laplaceTransformBilateral_eq_fourier (f : ℝ → E) (s : ℂ) :
    laplaceTransformBilateral f s =
      𝓕 (fun x : ℝ => Complex.exp (-(s.re : ℂ) * (x : ℂ)) • f x) (s.im / (2 * π)) := by
  calc
    laplaceTransformBilateral f s
        = ∫ x : ℝ, Complex.exp (-(s.im : ℂ) * (x : ℂ) * I) •
            (Complex.exp (-(s.re : ℂ) * (x : ℂ)) • f x) := by
          unfold laplaceTransformBilateral
          congr with x
          conv_lhs => rw [← re_add_im s]
          rw [neg_add, add_mul, Complex.exp_add, mul_comm, ← smul_eq_mul, smul_assoc]
          norm_cast
          push_cast
          ring_nf
    _ = 𝓕 (fun x : ℝ => Complex.exp (-(s.re : ℂ) * (x : ℂ)) • f x) (s.im / (2 * π)) := by
          rw [Real.fourier_eq']
          congr with x
          congr 1
          have h2pi : (2 * (π : ℝ) : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
          rw [Real.inner_apply]
          push_cast
          field_simp [h2pi]

/-- Exact finite-height bridge: the truncated vertical-line inversion integral of
`laplaceTransformBilateral f` equals `exp (sigma * x) • fourierInvTrunc (𝓕 g) x T` for
`g y = exp (-sigma * y) • f y`. -/
theorem laplaceInvLineTrunc_laplaceTransformBilateral_eq_fourierInvTrunc
    (sigma : ℝ) (f : ℝ → E) (x T : ℝ) :
    laplaceInvLineTrunc sigma (laplaceTransformBilateral f) x T =
      Complex.exp ((sigma : ℂ) * (x : ℂ)) •
        fourierInvTrunc
          (𝓕 (fun y : ℝ => Complex.exp (-((sigma : ℂ) * (y : ℂ))) • f y)) x T := by
  let g : ℝ → E := fun y => Complex.exp (-((sigma : ℂ) * (y : ℂ))) • f y
  unfold laplaceInvLineTrunc fourierInvTrunc
  simp_rw [laplaceTransformBilateral_eq_fourier]
  simp only [one_div, mul_inv_rev, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
    I_im, mul_one, sub_self, add_zero, neg_mul, add_im, mul_im, zero_add]
  have hsplit :
      (∫ t in (-T)..T, Complex.exp (((sigma : ℂ) + (t : ℂ) * I) * (x : ℂ)) • 𝓕 g (t / (2 * π))) =
        Complex.exp ((sigma : ℂ) * (x : ℂ)) •
          ∫ t in (-T)..T, Complex.exp (((t * x : ℝ) : ℂ) * I) • 𝓕 g (t / (2 * π)) := by
    rw [← intervalIntegral.integral_smul]
    congr with t
    rw [← smul_assoc]
    congr 1
    rw [smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [hsplit, SMulCommClass.smul_comm (M := ℝ) (N := ℂ) (α := E)]

/-- Exponential-shift bridge reducing symmetric vertical-line bilateral Laplace inversion
(`laplaceInvLineTrunc`) to truncated Fourier inversion (`fourierInvTrunc`) of
`y ↦ exp (-σ * y) • f y`.
This step assumes convergence of `fourierInvTrunc`; see
`laplaceIntegralCpowTrunc_tendsto_of_integrable_local_quotient` for an unconditional
principal-value inversion theorem from weighted `L¹` and local quotient integrability. -/
theorem laplaceInvLineTrunc_tendsto_laplaceTransformBilateral_eq
    (sigma : ℝ) (f : ℝ → E) {x : ℝ}
    (hlim : Tendsto
      (fun T : ℝ =>
        fourierInvTrunc
          (𝓕 (fun y : ℝ => Complex.exp (-((sigma : ℂ) * (y : ℂ))) • f y)) x T)
      atTop
      (𝓝 (Complex.exp (-((sigma : ℂ) * (x : ℂ))) • f x))) :
    Tendsto
      (fun T : ℝ => laplaceInvLineTrunc sigma (laplaceTransformBilateral f) x T)
      atTop (𝓝 (f x)) := by
  let g : ℝ → E := fun y => Complex.exp (-((sigma : ℂ) * (y : ℂ))) • f y
  have hscaled : Tendsto
      (fun T : ℝ => Complex.exp ((sigma : ℂ) * (x : ℂ)) • fourierInvTrunc (𝓕 g) x T)
      atTop (𝓝 (Complex.exp ((sigma : ℂ) * (x : ℂ)) • g x)) :=
    (by simpa [g] using hlim :
      Tendsto (fun T : ℝ => fourierInvTrunc (𝓕 g) x T) atTop (𝓝 (g x))).const_smul
      (Complex.exp ((sigma : ℂ) * (x : ℂ)))
  have htarget : Complex.exp ((sigma : ℂ) * (x : ℂ)) • g x = f x := by
    simp [g, ← smul_assoc, ← Complex.exp_add]
  rw [htarget] at hscaled
  refine hscaled.congr' (Eventually.of_forall fun T => ?_)
  exact (laplaceInvLineTrunc_laplaceTransformBilateral_eq_fourierInvTrunc sigma f x T).symm

/-- For `0 < x`, the Mellin-variable `x ^ s` truncation `laplaceIntegralCpowTrunc` is the
vertical-line truncation `laplaceInvLineTrunc` evaluated at `Real.log x`. -/
theorem laplaceIntegralCpowTrunc_eq_laplaceInvLineTrunc
    (sigma : ℝ) (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x) (T : ℝ) :
    laplaceIntegralCpowTrunc f sigma x T =
      laplaceInvLineTrunc sigma (laplaceTransformBilateral f) (Real.log x) T := by
  unfold laplaceIntegralCpowTrunc laplaceInvLineTrunc
  simp_rw [laplaceIntegral_eq_laplaceTransformBilateral, smul_eq_mul]
  rw [RCLike.real_smul_eq_coe_mul]
  congr 1
  · push_cast
    field_simp [Real.pi_ne_zero]
    rfl
  · refine intervalIntegral.integral_congr fun t _ => ?_
    have hcpow : Complex.exp (((sigma : ℂ) + (t : ℂ) * I) * (Real.log x : ℂ)) =
        (x : ℂ) ^ ((sigma : ℂ) + (t : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]
      congr 1
      ring
    rw [← hcpow]
    ring

/-- Principal-value Mellin vertical-line inversion
(`laplaceIntegralCpowTrunc f sigma x T → f (log x)`) for `0 < x`, under global integrability of
`y ↦ exp (-σ * y) * f y` and local quotient integrability around `log x` on `(-R, R)`. -/
theorem laplaceIntegralCpowTrunc_tendsto_of_integrable_local_quotient
    (sigma : ℝ) (f : ℝ → ℂ) {x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (hg : Integrable (fun y : ℝ => Complex.exp (-((sigma : ℂ) * (y : ℂ))) * f y))
    (hq : IntervalIntegrable
      (fun u : ℝ =>
        if u = 0 then 0 else
          (1 / (π * u) : ℂ) •
            (Complex.exp (-((sigma : ℂ) * ((Real.log x - u : ℝ) : ℂ))) *
                f (Real.log x - u) -
              Complex.exp (-((sigma : ℂ) * (Real.log x : ℂ))) * f (Real.log x)))
      volume (-R) R) :
    Tendsto (fun T : ℝ => laplaceIntegralCpowTrunc f sigma x T)
      atTop (𝓝 (f (Real.log x))) := by
  let g : ℝ → ℂ := fun y => Complex.exp (-((sigma : ℂ) * (y : ℂ))) * f y
  have hsinc := sinc_kernel_tendsto_of_integrable_local_quotient (E := ℂ) hg hR hq
  have hf := fourierInvTrunc_tendsto_of_sinc_kernel (E := ℂ) hg hsinc
  have hline := laplaceInvLineTrunc_tendsto_laplaceTransformBilateral_eq (E := ℂ) sigma f
    (x := Real.log x) (by simpa [g, smul_eq_mul] using hf)
  refine hline.congr' (Eventually.of_forall fun T => ?_)
  exact (laplaceIntegralCpowTrunc_eq_laplaceInvLineTrunc sigma f hx T).symm

-- Non-vacuity check for vertical-line continuity and Mellin inversion on `(1 + y^2)⁻¹`.
private example :
    Continuous (fun t : ℝ => laplaceIntegral (fun y : ℝ => (((1 + y ^ 2)⁻¹ : ℝ) : ℂ))
      ((0 : ℝ) - (t : ℂ) * I)) ∧
      Tendsto
        (fun T : ℝ => laplaceIntegralCpowTrunc (fun y : ℝ => (((1 + y ^ 2)⁻¹ : ℝ) : ℂ)) 0 1 T)
        atTop (𝓝 ((((1 + (Real.log 1) ^ 2)⁻¹ : ℝ) : ℂ))) := by
  have hg : Integrable (fun y : ℝ => Complex.exp (-((0 : ℝ) * (y : ℂ))) *
      (((1 + y ^ 2)⁻¹ : ℝ) : ℂ)) := by
    have hfR : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) := by
      simpa [add_comm] using integrable_inv_one_add_sq
    simpa using Complex.ofRealCLM.integrable_comp hfR
  have hcont_q : Continuous fun u : ℝ => ((-u / (π * (1 + u ^ 2)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_neg.div (continuous_const.mul (by fun_prop))
        fun u => mul_ne_zero Real.pi_ne_zero (by positivity))
  have hq : IntervalIntegrable
      (fun u : ℝ => if u = 0 then (0 : ℂ) else (1 / (π * u) : ℂ) •
        (Complex.exp (-((0 : ℝ) * ((Real.log 1 - u : ℝ) : ℂ))) *
            (((1 + (Real.log 1 - u) ^ 2)⁻¹ : ℝ) : ℂ) -
          Complex.exp (-((0 : ℝ) * (Real.log 1 : ℂ))) * (((1 + (Real.log 1) ^ 2)⁻¹ : ℝ) : ℂ)))
      volume (-1 : ℝ) 1 := by
    refine (hcont_q.intervalIntegrable (-1) 1).congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 by simp [ae_iff, measure_singleton]] with u hu
    rw [ite_eq_right hu, smul_eq_mul, Real.log_one]
    simp only [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, zero_sub]
    push_cast
    field_simp [Real.pi_ne_zero, hu, show (1 + u ^ 2 : ℂ) ≠ 0 by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + u ^ 2).ne']
    ring
  exact ⟨continuous_laplaceIntegral_verticalLine_of_integrable hg,
    laplaceIntegralCpowTrunc_tendsto_of_integrable_local_quotient 0 _ zero_lt_one zero_lt_one hg hq⟩

end

end Cslib.ForMathlib.LaplaceTransform
