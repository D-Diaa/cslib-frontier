/-
Copyright (c) 2026 Robby Sneiderman, PrimeNumberTheoremAnd, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Truncated Fourier Inversion and the Dirichlet Sinc Kernel

This module provides the symmetric truncated inverse Fourier transform (`fourierInvTrunc`), the
Abelian evaluation of the classical Dirichlet integral (`tendsto_intervalIntegral_real_sinc_atTop`),
and principal-value Fourier inversion via the Dirichlet sinc kernel
(`fourierInvTrunc_tendsto_of_sinc_kernel`, `sinc_kernel_tendsto_of_integrable_local_quotient`) for
`L¹` functions satisfying a local quotient integrability (Dini-type) condition at the target
point—without requiring `𝓕 f ∈ L¹`.

Adapted from `LaplaceInversion.lean` in
`AlexKontorovich/PrimeNumberTheoremAnd` (commit `471f10c8164d59ed782680c5cd5d884e632e43c9`).

## Main definitions

* `Cslib.ForMathlib.Analysis.fourierInvTrunc`: symmetric truncated inverse Fourier integral
  `(1 / (2 * π)) • ∫ t in (-T)..T, exp (t * x * I) • F (t / (2 * π))`.

## Main results

* `Cslib.ForMathlib.Analysis.integral_Ioi_exp_neg_mul_sin`,
  `Cslib.ForMathlib.Analysis.integral_Ioi_exp_neg_mul_sinc_eq_arctan_inv`:
  `∫ x in Ioi 0, exp (-a * x) * Real.sin x = 1 / (a ^ 2 + 1)` and
  `∫ x in Ioi 0, exp (-a * x) * Real.sinc x = Real.arctan a⁻¹` for `0 < a`.
* `Cslib.ForMathlib.Analysis.norm_intervalIntegral_exp_neg_mul_sinc_le`: the uniform tail bound
  `‖∫ x in R..B, exp (-a * x) * Real.sinc x‖ ≤ 2 * R⁻¹` for `0 ≤ a` and `0 < R ≤ B`.
* `Cslib.ForMathlib.Analysis.tendsto_intervalIntegral_real_sinc_atTop`:
  `∫ x in 0..A, Real.sinc x → π / 2` as `A → ∞`.
* `Cslib.ForMathlib.Analysis.fourierInvTrunc_fourier_eq_sinc_kernel`,
  `Cslib.ForMathlib.Analysis.fourierInvTrunc_tendsto_of_sinc_kernel`: the exact finite-height
  identity between `fourierInvTrunc (𝓕 f) x T` (`f ∈ L¹`, `0 ≤ T`) and the Dirichlet sinc-kernel
  convolution, and the resulting reduction of convergence to that convolution.
* `Cslib.ForMathlib.Analysis.tendsto_integral_sin_mul_smul_atTop`,
  `Cslib.ForMathlib.Analysis.tendsto_intervalIntegral_sin_div_kernel_atTop`,
  `Cslib.ForMathlib.Analysis.tendsto_integral_sin_div_kernel_sub_intervalIntegral`: the
  Riemann–Lebesgue lemma in sine form, asymptotic unit mass of the Dirichlet kernel on `(-R, R)`,
  and the Riemann localization principle for the kernel tail outside `(-R, R]`.
* `Cslib.ForMathlib.Analysis.sinc_kernel_tendsto_of_integrable_local_quotient`: pointwise
  principal-value convergence of the Dirichlet sinc kernel under global integrability and local
  integrability of `(f (x - u) - f x) / (π * u)` on `(-R, R)`.

## References

* [Perron1908], §5, eq. (35), p. 122 (GDZ PDF p. 29), for symmetric principal-value vertical-line
  truncation `lim_{h → ∞} ∫_{-h}^{h}`.
-/

public section

namespace Cslib.ForMathlib.Analysis

open Real Complex Set MeasureTheory Filter FourierTransform
open scoped FourierTransform Topology

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The symmetric truncated inverse Fourier integral at height `T`,
`(2π)⁻¹ • ∫ t in (-T)..T, exp (t * x * I) • F (t / (2π))`. -/
@[expose] def fourierInvTrunc (F : ℝ → E) (x T : ℝ) : E :=
  (1 / (2 * π) : ℝ) •
    ∫ t in (-T)..T, Complex.exp (((t * x : ℝ) : ℂ) * I) • F (t / (2 * π))

private theorem integrable_truncated_fourier_kernel_prod
    {f : ℝ → E} (hf : Integrable f) (x T : ℝ) :
    Integrable
      (fun z : ℝ × ℝ => Complex.exp (((z.1 * (x - z.2) : ℝ) : ℂ) * I) • f z.2)
      ((volume.restrict (Set.Ioc (-T) T)).prod volume) := by
  have hprod := (MeasureTheory.integrable_const (1 : ℂ) :
      Integrable (fun _ : ℝ => (1 : ℂ)) (volume.restrict (Set.Ioc (-T) T))).smul_prod hf
  refine hprod.mono ?_ ?_
  · exact ((by fun_prop : Continuous
        (fun z : ℝ × ℝ => Complex.exp (((z.1 * (x - z.2) : ℝ) : ℂ) * I))).aestronglyMeasurable).smul
      hf.aestronglyMeasurable.comp_snd
  · filter_upwards with z
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp

private theorem integral_exp_mul_I_scaled_sinc (a T : ℝ) :
    ∫ t in (-T)..T, Complex.exp (((t * a : ℝ) : ℂ) * I) =
      (2 * T * Real.sinc (T * a) : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.sinc_zero]
    ring
  have h := intervalIntegral.integral_comp_mul_right
    (fun t : ℝ => Complex.exp ((t : ℂ) * I)) ha (a := -T) (b := T)
  simp only [neg_mul] at h
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [h, integral_exp_mul_I_eq_sinc, Complex.real_smul]
  push_cast
  field_simp

/-- Exact finite-height identity: for `f ∈ L¹` and `0 ≤ T`, the truncated inverse Fourier
integral of `𝓕 f` equals the Dirichlet sinc-kernel convolution
`(2π)⁻¹ • ∫ y, (2 * T * sinc (T * (x - y))) • f y`. -/
theorem fourierInvTrunc_fourier_eq_sinc_kernel
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) (x : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    fourierInvTrunc (𝓕 f) x T =
      (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y := by
  have hle : -T ≤ T := by linarith
  have hswap_inner : ∀ t : ℝ,
      Complex.exp (((t * x : ℝ) : ℂ) * I) • 𝓕 f (t / (2 * π)) =
        ∫ y : ℝ, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y := by
    intro t
    rw [Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_smul]
    congr with y
    rw [← smul_assoc, smul_eq_mul, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  calc
    fourierInvTrunc (𝓕 f) x T
        = (1 / (2 * π) : ℝ) •
            ∫ t in (-T)..T, ∫ y : ℝ, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y := by
          unfold fourierInvTrunc
          congr 1
          exact intervalIntegral.integral_congr fun t _ => hswap_inner t
    _ = (1 / (2 * π) : ℝ) •
          ∫ y : ℝ, ∫ t in (-T)..T, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y := by
        congr 1
        rw [intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_integral_swap (integrable_truncated_fourier_kernel_prod hf x T)]
        congr with y
        exact (intervalIntegral.integral_of_le hle).symm
    _ = (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y := by
        congr 1
        congr with y
        rw [intervalIntegral.integral_smul_const, integral_exp_mul_I_scaled_sinc]

/-- Reduces convergence of the truncated Fourier inversion integral `fourierInvTrunc (𝓕 f) x T`
for `f ∈ L¹` to convergence of the Dirichlet sinc-kernel convolution (via the exact finite-height
identity `fourierInvTrunc_fourier_eq_sinc_kernel`). -/
theorem fourierInvTrunc_tendsto_of_sinc_kernel
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x : ℝ}
    (hdir : Tendsto
      (fun T : ℝ =>
        (1 / (2 * π) : ℝ) •
          ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y)
      atTop (𝓝 (f x))) :
    Tendsto (fun T : ℝ => fourierInvTrunc (𝓕 f) x T) atTop (𝓝 (f x)) :=
  hdir.congr' <| (eventually_ge_atTop 0).mono fun _ hT =>
    (fourierInvTrunc_fourier_eq_sinc_kernel hf x hT).symm

private theorem integral_Ioi_exp_neg_mul_const (a x : ℝ) (hx : 0 < x) :
    ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x) = Real.exp (-a * x) / x := by
  have h := integral_exp_mul_Ioi (a := -x) (by linarith : -x < 0) a
  calc
    ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x)
        = ∫ u : ℝ in Set.Ioi a, Real.exp ((-x) * u) := by
          congr with u
          ring_nf
    _ = Real.exp (-a * x) / x := by
          rw [h]
          field_simp [hx.ne']

/-- The Laplace transform of `sin` on `Ioi 0`:
`∫ x in Ioi 0, Real.exp (-a * x) * Real.sin x = 1 / (a ^ 2 + 1)` for `0 < a`. -/
theorem integral_Ioi_exp_neg_mul_sin (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sin x = 1 / (a ^ 2 + 1) := by
  let z : ℂ := (-(a : ℂ)) + Complex.I
  have hzre : z.re < 0 := by simp [z, ha]
  have hint := integrableOn_exp_mul_complex_Ioi (a := z) hzre 0
  have hpoint : (fun x : ℝ => Real.exp (-a * x) * Real.sin x) =
      fun x : ℝ => (Complex.exp (z * x)).im := by
    funext x
    simp [z, Complex.exp_im, mul_add, mul_comm]
  rw [hpoint, show (∫ x : ℝ in Set.Ioi 0, (Complex.exp (z * x)).im) =
      (∫ x : ℝ in Set.Ioi 0, Complex.exp (z * x)).im by simpa using integral_im hint,
    integral_exp_mul_complex_Ioi (a := z) hzre 0]
  simp [z, Complex.div_im, Complex.normSq]
  ring

private theorem integrable_exp_neg_mul_sin_prod_Ioi (a : ℝ) (ha : 0 < a) :
    Integrable
      (Function.uncurry (fun x u : ℝ => Real.exp (-u * x) * Real.sin x))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi a))) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let ν := volume.restrict (Set.Ioi a)
  have h_exp : ∀ x : ℝ, 0 < x → Integrable (fun u : ℝ => Real.exp (-u * x)) ν := fun x hx => by
    change IntegrableOn (fun u : ℝ => Real.exp (-u * x)) (Set.Ioi a)
    simpa [mul_comm] using integrableOn_exp_mul_Ioi (a := -x) (neg_lt_zero.mpr hx) a
  have hsm : AEStronglyMeasurable
      (Function.uncurry (fun x u : ℝ => Real.exp (-u * x) * Real.sin x)) (μ.prod ν) := by
    fun_prop
  rw [integrable_prod_iff hsm]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (h_exp x hx).mul_const (Real.sin x)
  · have h_exp_a : Integrable (fun x : ℝ => Real.exp (-a * x)) μ := by
      change IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0)
      simpa [mul_comm] using exp_neg_integrableOn_Ioi (0 : ℝ) (b := a) ha
    refine h_exp_a.mono hsm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    calc
      ‖∫ y : ℝ, ‖Real.exp (-y * x) * Real.sin x‖ ∂ν‖
          = ∫ y : ℝ, ‖Real.exp (-y * x) * Real.sin x‖ ∂ν := by
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      _ ≤ ∫ y : ℝ, Real.exp (-y * x) * x ∂ν := by
          refine integral_mono_ae ((h_exp x hx).mul_const (Real.sin x)).norm
            ((h_exp x hx).mul_const x) (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [abs_of_pos hx] using Real.abs_sin_le_abs (x := x)) (Real.exp_pos _).le
      _ = Real.exp (-a * x) := by
          rw [integral_mul_const, integral_Ioi_exp_neg_mul_const a x hx]
          field_simp [hx.ne']
      _ = ‖Real.exp (-a * x)‖ := by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Laplace-regularized one-sided sinc integral:
`∫ x in Ioi 0, Real.exp (-a * x) * Real.sinc x = Real.arctan a⁻¹` for `0 < a`. -/
theorem integral_Ioi_exp_neg_mul_sinc_eq_arctan_inv (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sinc x = Real.arctan a⁻¹ := by
  have hswap : (∫ x : ℝ in Set.Ioi 0, ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x) * Real.sin x) =
      ∫ u : ℝ in Set.Ioi a, ∫ x : ℝ in Set.Ioi 0, Real.exp (-u * x) * Real.sin x := by
    simpa [Function.uncurry] using integral_integral_swap (integrable_exp_neg_mul_sin_prod_Ioi a ha)
  calc
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sinc x
        = ∫ x : ℝ in Set.Ioi 0, ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x) * Real.sin x := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [integral_mul_const, integral_Ioi_exp_neg_mul_const a x hx,
            Real.sinc_of_ne_zero hx.ne']
          field_simp [hx.ne']
    _ = ∫ u : ℝ in Set.Ioi a, ∫ x : ℝ in Set.Ioi 0, Real.exp (-u * x) * Real.sin x := hswap
    _ = ∫ u : ℝ in Set.Ioi a, (1 / (u ^ 2 + 1) : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact integral_Ioi_exp_neg_mul_sin u (lt_trans ha hu)
    _ = Real.arctan a⁻¹ := by
          rw [show (fun u : ℝ => (1 / (u ^ 2 + 1) : ℝ)) = fun u => (1 + u ^ 2)⁻¹ by
            funext u
            simp [one_div, add_comm],
            integral_Ioi_inv_one_add_sq]
          exact (Real.arctan_inv_of_pos ha).symm

private theorem integrableOn_exp_neg_mul_sinc (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-a * x) * Real.sinc x) (Set.Ioi 0) := by
  have h_exp : Integrable (fun x : ℝ => Real.exp (-a * x)) (volume.restrict (Set.Ioi 0)) := by
    change IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0)
    simpa [mul_comm] using exp_neg_integrableOn_Ioi (0 : ℝ) (b := a) ha
  refine h_exp.mono (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one x)

/-- Uniform tail bound for the damped Dirichlet integral:
`‖∫ x in R..B, Real.exp (-a * x) * Real.sinc x‖ ≤ 2 * R⁻¹` for `0 ≤ a` and `0 < R ≤ B`
(integration by parts against the decreasing weight `u x = Real.exp (-a * x) * x⁻¹`). -/
theorem norm_intervalIntegral_exp_neg_mul_sinc_le
    {a R B : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hRB : R ≤ B) :
    ‖∫ x in R..B, Real.exp (-a * x) * Real.sinc x‖ ≤ 2 * R⁻¹ := by
  have hpos : ∀ x ∈ Set.uIcc R B, 0 < x := fun x hx => hR.trans_le (Set.uIcc_of_le hRB ▸ hx).1
  let u : ℝ → ℝ := fun x => Real.exp (-a * x) * x⁻¹
  let g : ℝ → ℝ := fun x => a * Real.exp (-a * x) * x⁻¹ + Real.exp (-a * x) * (x ^ 2)⁻¹
  have hu : ∀ x ∈ Set.uIcc R B, HasDerivAt u (-g x) x := fun x hx => by
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-a * y)) (-a * Real.exp (-a * x)) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul a).neg).exp
    convert hexp.mul (hasDerivAt_inv (hpos x hx).ne') using 1
    simp only [g]
    ring
  have hg : IntervalIntegrable g volume R B := by
    refine ContinuousOn.intervalIntegrable fun x hx => ContinuousAt.continuousWithinAt ?_
    have hx0 := (hpos x hx).ne'
    fun_prop (disch := positivity)
  have hgnn : ∀ x, 0 < x → 0 ≤ g x := fun x hx => by positivity
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
    (fun x _ => by simpa using (Real.hasDerivAt_cos x).neg) hg.neg
    (Real.continuous_sin.intervalIntegrable R B)
  have hFTC : ∫ x in R..B, g x = u R - u B := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -u)
      (fun x hx => by simpa using (hu x hx).neg) hg, Pi.neg_apply, Pi.neg_apply]
    ring
  have hJ : ‖∫ x in R..B, -g x * -Real.cos x‖ ≤ u R - u B := by
    rw [← hFTC]
    refine intervalIntegral.norm_integral_le_of_norm_le hRB
      (Eventually.of_forall fun x hx => ?_) hg
    rw [neg_mul_neg, norm_mul, Real.norm_of_nonneg (hgnn x (hR.trans hx.1)), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (hgnn x (hR.trans hx.1)) (Real.abs_cos_le_one x)
  have hb : ∀ x, 0 < x → ‖u x * -Real.cos x‖ ≤ u x := fun x hx => by
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one x)
  have huR : u R ≤ R⁻¹ :=
    mul_le_of_le_one_left (inv_nonneg.2 hR.le) (Real.exp_le_one_iff.2 (by nlinarith))
  have hsinc : ∫ x in R..B, Real.exp (-a * x) * Real.sinc x = ∫ x in R..B, u x * Real.sin x :=
    intervalIntegral.integral_congr fun x hx => by
      simp only [u]
      rw [Real.sinc_of_ne_zero (hpos x hx).ne']
      ring
  rw [hsinc, hIBP]
  calc _ ≤ ‖u B * -Real.cos B - u R * -Real.cos R‖ + ‖∫ x in R..B, -g x * -Real.cos x‖ :=
        norm_sub_le _ _
    _ ≤ (u B + u R) + (u R - u B) :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (hb B (hR.trans_le hRB)) (hb R hR))) hJ
    _ ≤ 2 * R⁻¹ := by linarith

private theorem norm_integral_Ioi_exp_neg_mul_sinc_tail_le
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ‖∫ x : ℝ in Set.Ioi R, Real.exp (-a * x) * Real.sinc x‖ ≤ 2 * R⁻¹ := by
  have hint := (integrableOn_exp_neg_mul_sinc a ha).mono_set (Set.Ioi_subset_Ioi hR.le)
  refine le_of_tendsto ((continuous_norm.tendsto _).comp
    (intervalIntegral_tendsto_integral_Ioi (a := R) (b := fun B : ℝ => B) hint tendsto_id)) ?_
  filter_upwards [eventually_ge_atTop R] with B hRB
  exact norm_intervalIntegral_exp_neg_mul_sinc_le ha.le hR hRB

/-- The classical one-sided Dirichlet sinc integral converges to `π / 2`:
`∫ x in 0..A, Real.sinc x → π / 2` as `A → ∞`. -/
theorem tendsto_intervalIntegral_real_sinc_atTop :
    Tendsto (fun A : ℝ => ∫ x in (0 : ℝ)..A, Real.sinc x) atTop (𝓝 (π / 2 : ℝ)) := by
  have hkey : ∀ A : ℝ, 0 < A → ‖(∫ x in (0 : ℝ)..A, Real.sinc x) - π / 2‖ ≤ 2 * A⁻¹ := by
    intro A hA
    have hcont : Continuous fun a : ℝ => ∫ x in (0 : ℝ)..A, Real.exp (-a * x) * Real.sinc x :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun a x => Real.exp (-a * x) * Real.sinc x) (by fun_prop) 0 A
    have hlim : Tendsto (fun a : ℝ => (∫ x in (0 : ℝ)..A, Real.exp (-a * x) * Real.sinc x) -
        Real.arctan a⁻¹) (𝓝[>] 0) (𝓝 ((∫ x in (0 : ℝ)..A, Real.sinc x) - π / 2)) := by
      refine Tendsto.sub ?_
        ((Real.tendsto_arctan_atTop.comp tendsto_inv_nhdsGT_zero).mono_right nhdsWithin_le_nhds)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hg0 := integrableOn_exp_neg_mul_sinc a ha
    rw [← integral_Ioi_exp_neg_mul_sinc_eq_arctan_inv a ha,
      ← intervalIntegral.integral_interval_add_Ioi hg0 (hg0.mono_set (Set.Ioi_subset_Ioi hA.le)),
      sub_add_cancel_left, norm_neg]
    exact norm_integral_Ioi_exp_neg_mul_sinc_tail_le ha hA
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono hkey) ?_
  simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)

private theorem ae_ne_zero_real : ∀ᵐ u : ℝ, u ≠ 0 := by
  simp [ae_iff, measure_singleton]

private theorem sin_div_kernel_eq (T : ℝ) {u : ℝ} (hu : u ≠ 0) :
    (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) =
      (((T / π) * Real.sinc (T * u) : ℝ) : ℂ) := by
  rw [ite_eq_right hu]
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  rw [Real.sinc_of_ne_zero (mul_ne_zero hT hu)]
  push_cast
  field_simp

private theorem normalized_sinc_kernel_eq_sin_div_ae (f : ℝ → E) (x T : ℝ) :
    (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y =
      ∫ u : ℝ, (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • f (x - u) := by
  have hsub := integral_sub_left_eq_self
    (fun u : ℝ => (2 * T * Real.sinc (T * u) : ℂ) • f (x - u)) volume x
  simp only [sub_sub_cancel] at hsub
  rw [hsub, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with u hu
  rw [sin_div_kernel_eq T hu, ← smul_assoc, Complex.real_smul]
  congr 1
  push_cast
  field_simp

private theorem integrable_exp_mul_I_smul {f : ℝ → E} (hf : Integrable f) (c : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (((c * v : ℝ) : ℂ) * I) • f v) := by
  refine hf.mono
    ((by fun_prop : Continuous
      (fun v : ℝ => Complex.exp (((c * v : ℝ) : ℂ) * I))).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem tendsto_integral_exp_mul_I_smul_atTop
    (f : ℝ → E) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun T : ℝ => ∫ v : ℝ, Complex.exp (((c * T * v : ℝ) : ℂ) * I) • f v)
      atTop (𝓝 0) := by
  have hcocomp : Tendsto (fun T : ℝ => -(c * T) / (2 * π)) atTop (Filter.cocompact ℝ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ) ?_
    have hmul : Tendsto (fun T : ℝ => (|c| / (2 * π)) * T) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (div_pos (abs_pos.mpr hc) (by positivity))).2 tendsto_id
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < (2 * π : ℝ)), abs_of_nonneg hT]
    ring
  refine ((Real.zero_at_infty_fourier f).comp hcocomp).congr'
    (Eventually.of_forall fun T => ?_)
  dsimp only [Function.comp_def]
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun v =>
    congrArg (· • f v) (congrArg Complex.exp ?_))
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Riemann–Lebesgue lemma in sine form: `∫ v, Real.sin (T * v) • f v → 0` as `T → ∞` for
`f ∈ L¹`. -/
theorem tendsto_integral_sin_mul_smul_atTop {f : ℝ → E} (hf : Integrable f) :
    Tendsto (fun T : ℝ => ∫ v : ℝ, (Real.sin (T * v) : ℂ) • f v) atTop (𝓝 0) := by
  have h := ((tendsto_integral_exp_mul_I_smul_atTop f (c := -1) (by norm_num)).sub
    (tendsto_integral_exp_mul_I_smul_atTop f (c := 1) one_ne_zero)).const_smul ((2 : ℂ)⁻¹ * I)
  rw [sub_zero, smul_zero] at h
  refine h.congr' (Eventually.of_forall fun T => ?_)
  dsimp only
  rw [← integral_sub (integrable_exp_mul_I_smul hf (-1 * T)) (integrable_exp_mul_I_smul hf (1 * T)),
    ← integral_smul]
  congr with v
  rw [← sub_smul, ← smul_assoc, smul_eq_mul, Complex.ofReal_sin, Complex.sin]
  congr 1
  push_cast
  ring_nf

/-- The Dirichlet kernel `u ↦ sin (T * u) / (π * u)` has asymptotically unit mass on every
symmetric interval: `∫ u in (-R)..R, sin (T * u) / (π * u) → 1` as `T → ∞`, for `0 < R`. -/
theorem tendsto_intervalIntegral_sin_div_kernel_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun T : ℝ =>
        ∫ u in (-R)..R, if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
  have hTR : Tendsto (fun T : ℝ => T * R) atTop atTop := tendsto_id.atTop_mul_const hR
  have hlim := ((tendsto_intervalIntegral_real_sinc_atTop.comp hTR).const_mul (2 / π)).ofReal
  rw [show (2 / π) * (π / 2) = (1 : ℝ) by field_simp, Complex.ofReal_one] at hlim
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
  dsimp only [Function.comp_apply]
  have hneg : ∫ v in 0..(T * R), Real.sinc v = ∫ v in (-(T * R))..0, Real.sinc v := by
    simpa [Real.sinc_neg] using intervalIntegral.integral_comp_neg (f := Real.sinc) (a := 0)
      (b := T * R)
  have hscale := intervalIntegral.smul_integral_comp_mul_left Real.sinc (a := -R) (b := R) T
  rw [smul_eq_mul, mul_neg, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (Real.continuous_sinc.intervalIntegrable _ _) (Real.continuous_sinc.intervalIntegrable _ _),
    ← hneg] at hscale
  rw [intervalIntegral.integral_congr_ae (g := fun u => (((T / π) * Real.sinc (T * u) : ℝ) : ℂ))
      (by filter_upwards [ae_ne_zero_real] with u hu _ using sin_div_kernel_eq T hu),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  congr 1
  rw [show T / π * ∫ u in (-R)..R, Real.sinc (T * u) =
    (T * ∫ u in (-R)..R, Real.sinc (T * u)) / π by ring, hscale]
  ring

private theorem tendsto_intervalIntegral_sin_div_kernel_error
    {f : ℝ → E} {x R : ℝ} (hR : 0 < R)
    (hq : IntervalIntegrable
      (fun u : ℝ => if u = 0 then 0 else (1 / (π * u) : ℂ) • (f (x - u) - f x))
      volume (-R) R) :
    Tendsto
      (fun T : ℝ =>
        ∫ u in (-R)..R,
          (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • (f (x - u) - f x))
      atTop (𝓝 0) := by
  let q : ℝ → E := fun u => if u = 0 then 0 else (1 / (π * u) : ℂ) • (f (x - u) - f x)
  have hle : -R ≤ R := by linarith
  have hqIoc : IntegrableOn q (Set.Ioc (-R) R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hq
  refine (tendsto_integral_sin_mul_smul_atTop (E := E)
    (hqIoc.integrable_indicator measurableSet_Ioc)).congr' (Eventually.of_forall fun T => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
  congr with u
  by_cases hu : u ∈ Set.Ioc (-R) R
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
    by_cases hu0 : u = 0 <;> simp [q, hu0, ← smul_assoc, div_eq_mul_inv, mul_comm]
  · simp [Set.indicator_of_notMem hu]

/-- Riemann localization principle for the Dirichlet kernel: for `f ∈ L¹` and `0 < R`, the part
of `∫ u, (sin (T * u) / (π * u)) • f (x - u)` outside `(-R, R]` tends to `0` as `T → ∞`. -/
theorem tendsto_integral_sin_div_kernel_sub_intervalIntegral
    {f : ℝ → E} (hf : Integrable f) (x : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun T : ℝ =>
        (∫ u : ℝ, (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • f (x - u)) -
          ∫ u in (-R)..R,
            (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • f (x - u))
      atTop (𝓝 0) := by
  have hfx : Integrable (fun u : ℝ => f (x - u)) := hf.comp_sub_left x
  have h0 : ∀ u ∈ (Set.Ioc (-R) R)ᶜ, u ≠ 0 := fun u hu h0 => hu (by simp [h0, hR.le, hR])
  let w : ℝ → ℂ := fun u => if u = 0 then 0 else (1 / (π * u) : ℂ)
  have hw : ∀ u ∈ (Set.Ioc (-R) R)ᶜ, ‖w u‖ ≤ (π * R)⁻¹ := fun u hu => by
    have hRu : R ≤ |u| := by
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with h | h
      · exact (by linarith : R ≤ -u).trans (neg_le_abs u)
      · exact h.le.trans (le_abs_self u)
    simp only [w, ite_eq_right (h0 u hu), norm_mul, Complex.norm_real,
      norm_inv, Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hRu Real.pi_pos.le)
  have hqTail : Integrable ((Set.Ioc (-R) R)ᶜ.indicator fun u => w u • f (x - u)) :=
    IntegrableOn.integrable_indicator (hfx.integrableOn.bdd_smul _
      (Measurable.ite measurableSet_eq measurable_const (by fun_prop)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc.compl hw)) measurableSet_Ioc.compl
  refine (tendsto_integral_sin_mul_smul_atTop hqTail).congr' (Eventually.of_forall fun T => ?_)
  dsimp only
  have hk : Integrable fun u : ℝ =>
      (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • f (x - u) := by
    refine (hfx.bdd_smul (|T| / π) (by fun_prop : Continuous fun u : ℝ =>
      (((T / π) * Real.sinc (T * u) : ℝ) : ℂ)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)).congr ?_
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos Real.pi_pos]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)
    · filter_upwards [ae_ne_zero_real] with u hu
      simp only [sin_div_kernel_eq T hu]
      rfl
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_add_compl measurableSet_Ioc hk,
    add_sub_cancel_left, ← integral_indicator measurableSet_Ioc.compl]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ (Set.Ioc (-R) R)ᶜ
  · simp [Set.indicator_of_mem hu, w, h0 u hu, ← smul_assoc, div_eq_mul_inv, mul_comm]
  · simp [Set.indicator_of_notMem hu]

/-- Principal-value convergence of the Dirichlet sinc kernel at `x` under global integrability
of `f` and local integrability of `(f (x - u) - f x) / (π * u)` on `(-R, R)`. -/
theorem sinc_kernel_tendsto_of_integrable_local_quotient
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x R : ℝ} (hR : 0 < R)
    (hq : IntervalIntegrable
      (fun u : ℝ => if u = 0 then 0 else (1 / (π * u) : ℂ) • (f (x - u) - f x))
      volume (-R) R) :
    Tendsto
      (fun T : ℝ => (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y)
      atTop (𝓝 (f x)) := by
  have hsum := (((tendsto_intervalIntegral_sin_div_kernel_atTop hR).smul_const (f x)).add
    (tendsto_intervalIntegral_sin_div_kernel_error hR hq)).add
    (tendsto_integral_sin_div_kernel_sub_intervalIntegral hf x hR)
  rw [one_smul, add_zero, add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun T => ?_)
  dsimp only
  have hK : IntervalIntegrable
      (fun u : ℝ => if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) volume (-R) R :=
    ((by fun_prop : Continuous fun u : ℝ => (((T / π) * Real.sinc (T * u) : ℝ) : ℂ))
      |>.intervalIntegrable _ _).congr_ae (ae_restrict_of_ae (by
        filter_upwards [ae_ne_zero_real] with u hu using (sin_div_kernel_eq T hu).symm))
  have herrT : IntervalIntegrable (fun u : ℝ =>
      (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • (f (x - u) - f x))
      volume (-R) R := by
    refine (hq.continuousOn_smul (Continuous.continuousOn (by fun_prop) :
      ContinuousOn (fun u : ℝ => (Real.sin (T * u) : ℂ)) (Set.uIcc (-R) R))).congr fun u _ => ?_
    by_cases hu : u = 0 <;> simp [hu, ← smul_assoc, div_eq_mul_inv, mul_comm]
  rw [normalized_sinc_kernel_eq_sin_div_ae, ← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_add ⟨hK.1.smul_const (f x), hK.2.smul_const (f x)⟩ herrT]
  simp only [← smul_add, add_sub_cancel]

end

-- Non-vacuity check for `sinc_kernel_tendsto_of_integrable_local_quotient` on `(1 + y^2)⁻¹`.
private example :
    Filter.Tendsto
      (fun T : ℝ =>
        (1 / (2 * π) : ℝ) •
          ∫ y : ℝ, (2 * T * Real.sinc (T * (0 - y)) : ℂ) • (((1 + y ^ 2)⁻¹ : ℝ) : ℂ))
      Filter.atTop (nhds (((1 + (0 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
  have hfR : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) := by
    simpa [add_comm] using integrable_inv_one_add_sq
  have hf : Integrable (fun y : ℝ => (((1 + y ^ 2)⁻¹ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hfR
  have hcont_q : Continuous fun u : ℝ => ((-u / (π * (1 + u ^ 2)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_neg.div (continuous_const.mul (by fun_prop))
        fun u => mul_ne_zero Real.pi_ne_zero (by positivity))
  have hq : IntervalIntegrable
      (fun u : ℝ => if u = 0 then (0 : ℂ) else
        (1 / (π * u) : ℂ) • ((((1 + (0 - u) ^ 2)⁻¹ : ℝ) : ℂ) - (((1 + (0 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)))
      volume (-1 : ℝ) 1 := by
    refine (hcont_q.intervalIntegrable (-1) 1).congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 by simp [ae_iff, measure_singleton]] with u hu
    rw [ite_eq_right hu, smul_eq_mul]
    push_cast
    field_simp [Real.pi_ne_zero, hu, show (1 + u ^ 2 : ℂ) ≠ 0 by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + u ^ 2).ne']
    ring
  exact sinc_kernel_tendsto_of_integrable_local_quotient hf zero_lt_one hq

end

end Cslib.ForMathlib.Analysis
