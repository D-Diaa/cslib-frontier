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

* `Cslib.ForMathlib.Analysis.integral_Ioi_exp_neg_mul_sinc_eq_arctan_inv`:
  `∫ x in Ioi 0, exp (-a * x) * Real.sinc x = Real.arctan a⁻¹` for `0 < a`.
* `Cslib.ForMathlib.Analysis.tendsto_intervalIntegral_real_sinc_atTop`:
  `∫ x in 0..A, Real.sinc x → π / 2` as `A → ∞`.
* `Cslib.ForMathlib.Analysis.fourierInvTrunc_tendsto_of_sinc_kernel`: reduces convergence of
  `fourierInvTrunc (𝓕 f) x T` for `f ∈ L¹` to convergence of the Dirichlet sinc kernel.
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
  by_cases hT : T = 0
  · subst hT
    simp
  by_cases ha : a = 0
  · subst ha
    simp [Real.sinc_zero]
    ring
  have hc : ((a : ℂ) * I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) Complex.I_ne_zero
  have hcongr : (∫ t in (-T)..T, Complex.exp (((t * a : ℝ) : ℂ) * I)) =
      ∫ t in (-T)..T, Complex.exp (((a : ℂ) * I) * t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast
    ring_nf
  rw [hcongr, integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero hT ha)]
  have harg : ((a : ℂ) * I) * (T : ℂ) = ((T * a : ℝ) : ℂ) * I := by push_cast; ring
  have hneg : ((a : ℂ) * I) * ((-T : ℝ) : ℂ) = (((-(T * a) : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [harg, hneg]
  simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_neg]
  push_cast
  field_simp [ha, hT, Complex.I_ne_zero]
  ring

/-- Reduces convergence of the truncated Fourier inversion integral `fourierInvTrunc (𝓕 f) x T`
for `f ∈ L¹` to convergence of the Dirichlet sinc-kernel convolution. -/
theorem fourierInvTrunc_tendsto_of_sinc_kernel
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x : ℝ}
    (hdir : Filter.Tendsto
      (fun T : ℝ =>
        (1 / (2 * π) : ℝ) •
          ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y)
      Filter.atTop (nhds (f x))) :
    Filter.Tendsto (fun T : ℝ => fourierInvTrunc (𝓕 f) x T)
      Filter.atTop (nhds (f x)) := by
  refine hdir.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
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
  symm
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

private theorem integral_Ioi_exp_neg_mul_const (a x : ℝ) (hx : 0 < x) :
    ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x) = Real.exp (-a * x) / x := by
  have h := integral_exp_mul_Ioi (a := -x) (by linarith : -x < 0) a
  calc
    ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x)
        = ∫ u : ℝ in Set.Ioi a, Real.exp ((-x) * u) := by
          congr with u; ring_nf
    _ = Real.exp (-a * x) / x := by rw [h]; field_simp [hx.ne']

private theorem integral_Ioi_exp_neg_mul_sin (a : ℝ) (ha : 0 < a) :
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
  have hsm : AEStronglyMeasurable
      (Function.uncurry (fun x u : ℝ => Real.exp (-u * x) * Real.sin x)) (μ.prod ν) := by
    fun_prop
  rw [integrable_prod_iff hsm]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h_exp : Integrable (fun u : ℝ => Real.exp (-u * x)) ν := by
      change IntegrableOn (fun u : ℝ => Real.exp (-u * x)) (Set.Ioi a)
      simpa [mul_comm] using integrableOn_exp_mul_Ioi (a := -x) (neg_lt_zero.mpr hx) a
    exact h_exp.mul_const (Real.sin x)
  · have h_exp_a : Integrable (fun x : ℝ => Real.exp (-a * x)) μ := by
      change IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0)
      simpa [mul_comm] using exp_neg_integrableOn_Ioi (0 : ℝ) (b := a) ha
    refine h_exp_a.mono hsm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h_exp_x : Integrable (fun y : ℝ => Real.exp (-y * x)) ν := by
      change IntegrableOn (fun y : ℝ => Real.exp (-y * x)) (Set.Ioi a)
      simpa [mul_comm] using integrableOn_exp_mul_Ioi (a := -x) (neg_lt_zero.mpr hx) a
    have h_lhs : Integrable (fun y : ℝ => ‖Real.exp (-y * x) * Real.sin x‖) ν :=
      (h_exp_x.mul_const (Real.sin x)).norm
    calc
      ‖∫ y : ℝ, ‖Real.exp (-y * x) * Real.sin x‖ ∂ν‖
          = ∫ y : ℝ, ‖Real.exp (-y * x) * Real.sin x‖ ∂ν := by
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      _ ≤ ∫ y : ℝ, Real.exp (-y * x) * x ∂ν := by
          refine integral_mono_ae h_lhs (h_exp_x.mul_const x)
            (Filter.Eventually.of_forall fun y => ?_)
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
            funext u; simp [one_div, add_comm],
            integral_Ioi_inv_one_add_sq]
          exact (Real.arctan_inv_of_pos ha).symm

private theorem integrableOn_exp_neg_mul_sinc (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-a * x) * Real.sinc x) (Set.Ioi 0) := by
  have h_exp : Integrable (fun x : ℝ => Real.exp (-a * x)) (volume.restrict (Set.Ioi 0)) := by
    change IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0)
    simpa [mul_comm] using exp_neg_integrableOn_Ioi (0 : ℝ) (b := a) ha
  refine h_exp.mono (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one x)

private theorem norm_intervalIntegral_exp_neg_mul_sinc_tail_le
    {a R B : ℝ} (ha : 0 ≤ a) (hR : 1 ≤ R) (hRB : R ≤ B) :
    ‖∫ x in R..B, Real.exp (-a * x) * Real.sinc x‖ ≤ 4 * R⁻¹ := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hpos_Icc : ∀ x ∈ Set.Icc R B, 0 < x := fun x hx => hR_pos.trans_le hx.1
  have hpos : ∀ x ∈ Set.uIcc R B, 0 < x := fun x hx => hpos_Icc x (Set.uIcc_of_le hRB ▸ hx)
  have hexp_d : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => Real.exp (-a * y)) (-a * Real.exp (-a * x)) x := fun x => by
    simpa [mul_comm] using (((hasDerivAt_id x).const_mul a).neg).exp
  have hcont_g : ContinuousOn
      (fun x : ℝ => a * Real.exp (-a * x) * x⁻¹ + Real.exp (-a * x) * (x ^ 2)⁻¹)
      (Set.Icc R B) :=
    ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul
      (continuousOn_id.inv₀ fun x hx => (hpos_Icc x hx).ne')).add
      ((Continuous.continuousOn (by fun_prop)).mul ((continuousOn_pow 2).inv₀ fun x hx =>
        pow_ne_zero 2 (hpos_Icc x hx).ne'))
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => by
      change HasDerivAt (fun y : ℝ => Real.exp (-a * y) * y⁻¹)
        (-(a * Real.exp (-a * x) * x⁻¹ + Real.exp (-a * x) * (x ^ 2)⁻¹)) x
      convert (hexp_d x).mul (hasDerivAt_inv (hpos x hx).ne') using 1
      ring)
    (fun x _ => by simpa using (Real.hasDerivAt_cos x).neg)
    (hcont_g.neg.intervalIntegrable_of_Icc hRB) (Real.continuous_sin.intervalIntegrable R B)
  have hrepr : ∫ x in R..B, Real.exp (-a * x) * Real.sinc x =
      (-Real.exp (-a * B) * B⁻¹ * Real.cos B + Real.exp (-a * R) * R⁻¹ * Real.cos R) -
        ∫ x in R..B, (a * Real.exp (-a * x) * x⁻¹ + Real.exp (-a * x) * (x ^ 2)⁻¹) *
          Real.cos x := by
    have hsinc : ∫ x in R..B, Real.exp (-a * x) * Real.sinc x =
        ∫ x in R..B, Real.exp (-a * x) * x⁻¹ * Real.sin x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Real.sinc_of_ne_zero (hpos x hx).ne']; ring
    rw [hsinc, hIBP]
    simp only [Pi.neg_apply, neg_mul, mul_neg, neg_neg]
    ring
  have hexp_le : ∀ {x : ℝ}, 0 < x → Real.exp (-a * x) ≤ 1 := fun hx =>
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm : ∀ {x : ℝ}, R ≤ x → ‖Real.exp (-a * x) * x⁻¹ * Real.cos x‖ ≤ R⁻¹ := fun {x} hx => by
    have hxp : 0 < x := hR_pos.trans_le hx
    have hinv : x⁻¹ ≤ R⁻¹ := by simpa [one_div] using one_div_le_one_div_of_le hR_pos hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (inv_pos.mpr hxp)]
    calc Real.exp (-a * x) * x⁻¹ * |Real.cos x|
        ≤ 1 * R⁻¹ * 1 := by
          gcongr
          · exact hexp_le hxp
          · exact Real.abs_cos_le_one x
      _ = R⁻¹ := by ring
  have hboundary :
      ‖-Real.exp (-a * B) * B⁻¹ * Real.cos B + Real.exp (-a * R) * R⁻¹ * Real.cos R‖ ≤
        2 * R⁻¹ :=
    (norm_add_le _ _).trans (by
      simpa [neg_mul, norm_neg, two_mul] using add_le_add (hterm hRB) (hterm le_rfl))
  have hdom_int : IntervalIntegrable
      (fun x : ℝ => R⁻¹ * (a * Real.exp (-a * x)) + (x ^ 2)⁻¹) volume R B :=
    ((Continuous.intervalIntegrable (by fun_prop) R B).const_mul _).add <|
      ContinuousOn.intervalIntegrable_of_Icc hRB
        ((continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (hpos_Icc x hx).ne')
  have hJ : ‖∫ x in R..B, (a * Real.exp (-a * x) * x⁻¹ + Real.exp (-a * x) * (x ^ 2)⁻¹) *
      Real.cos x‖ ≤ 2 * R⁻¹ := by
    have hdom_val := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -(R⁻¹ * Real.exp (-a * x) + x⁻¹)) (fun x hx => by
        convert (((hexp_d x).const_mul R⁻¹).add (hasDerivAt_inv (hpos x hx).ne')).neg using 1
        ring) hdom_int
    have hmono := intervalIntegral.integral_mono_on hRB
      ((hcont_g.mul Real.continuous_cos.continuousOn).norm.intervalIntegrable_of_Icc hRB)
      hdom_int fun x hx => by
        have hxp := hpos_Icc x hx
        have hinv : x⁻¹ ≤ R⁻¹ := by simpa [one_div] using one_div_le_one_div_of_le hR_pos hx.1
        have hnn : 0 ≤ a * Real.exp (-a * x) * x⁻¹ + Real.exp (-a * x) * (x ^ 2)⁻¹ := by positivity
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg hnn]
        have hcos := mul_le_of_le_one_right hnn (Real.abs_cos_le_one x)
        have h1 : a * Real.exp (-a * x) * x⁻¹ ≤ R⁻¹ * (a * Real.exp (-a * x)) :=
          (mul_le_mul_of_nonneg_left hinv (mul_nonneg ha (Real.exp_pos _).le)).trans_eq (by ring)
        have h2 : Real.exp (-a * x) * (x ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ := by
          simpa using mul_le_mul_of_nonneg_right (hexp_le hxp) (by positivity : 0 ≤ (x ^ 2)⁻¹)
        linarith
    have hA : R⁻¹ * (Real.exp (-a * R) - Real.exp (-a * B)) ≤ R⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left ((sub_le_self _ (Real.exp_pos _).le).trans (hexp_le hR_pos))
        (inv_pos.mpr hR_pos).le
    exact (intervalIntegral.norm_integral_le_integral_norm hRB).trans
      (hmono.trans (by rw [hdom_val]; linarith [inv_pos.mpr (hR_pos.trans_le hRB)]))
  rw [hrepr]
  exact (norm_sub_le _ _).trans (by linarith)

private theorem norm_integral_Ioi_exp_neg_mul_sinc_tail_le
    {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) :
    ‖∫ x : ℝ in Set.Ioi R, Real.exp (-a * x) * Real.sinc x‖ ≤ 4 * R⁻¹ := by
  have hint := (integrableOn_exp_neg_mul_sinc a ha).mono_set
    (Set.Ioi_subset_Ioi (zero_lt_one.trans_le hR).le)
  have htend := intervalIntegral_tendsto_integral_Ioi
    (a := R) (b := fun B : ℝ => B) hint Filter.tendsto_id
  have hnorm := (continuous_norm.tendsto _).comp htend
  have hbound : ∀ᶠ B : ℝ in Filter.atTop,
      ‖∫ x in R..B, Real.exp (-a * x) * Real.sinc x‖ ≤ 4 * R⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop R] with B hRB
    exact norm_intervalIntegral_exp_neg_mul_sinc_tail_le ha.le hR hRB
  exact le_of_tendsto hnorm hbound

private theorem tendsto_integral_Ioi_exp_neg_mul_sinc_of_tendsto_interval
    {L : ℝ}
    (hL : Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, Real.sinc x) Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun a : ℝ => ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sinc x)
      (𝓝[>] (0 : ℝ)) (nhds L) := by
  rw [Metric.tendsto_nhds] at hL ⊢
  intro ε hε
  let η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  have htail_lim : Filter.Tendsto (fun R : ℝ => 4 * R⁻¹) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
      Filter.Tendsto (fun R : ℝ => 4 * R⁻¹) Filter.atTop (nhds (4 * 0)))
  rcases Filter.eventually_atTop.1 ((hL η hη).and
    ((htail_lim.eventually (gt_mem_nhds hη)).and (Filter.eventually_ge_atTop 1))) with ⟨R, hR⟩
  have htail_small : 4 * R⁻¹ < η := (hR R le_rfl).2.1
  have hR_one : 1 ≤ R := (hR R le_rfl).2.2
  have hcont : Continuous fun a : ℝ => ∫ x in (0 : ℝ)..R, Real.exp (-a * x) * Real.sinc x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun a x => Real.exp (-a * x) * Real.sinc x) (by fun_prop) 0 R
  have hfin_lim : Filter.Tendsto
      (fun a : ℝ => ∫ x in (0 : ℝ)..R, Real.exp (-a * x) * Real.sinc x)
      (𝓝[>] (0 : ℝ)) (nhds (∫ x in (0 : ℝ)..R, Real.sinc x)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [Metric.tendsto_nhds.mp hfin_lim η hη, self_mem_nhdsWithin] with a hfin ha
  have hg0 := integrableOn_exp_neg_mul_sinc a ha
  have hgR := hg0.mono_set (Set.Ioi_subset_Ioi (zero_lt_one.trans_le hR_one).le)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hg0 hgR
  have htail_norm : |∫ x : ℝ in Set.Ioi R, Real.exp (-a * x) * Real.sinc x| < η :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using
      norm_integral_Ioi_exp_neg_mul_sinc_tail_le ha hR_one) htail_small
  have hFR' : |(∫ x in (0 : ℝ)..R, Real.sinc x) - L| < η := by
    simpa [Real.dist_eq] using (hR R le_rfl).1
  have hfin' : |(∫ x in (0 : ℝ)..R, Real.exp (-a * x) * Real.sinc x) -
      ∫ x in (0 : ℝ)..R, Real.sinc x| < η := by
    simpa [Real.dist_eq] using hfin
  have hdiff : |(∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sinc x) - L| ≤
      |(∫ x in (0 : ℝ)..R, Real.exp (-a * x) * Real.sinc x) - ∫ x in (0 : ℝ)..R, Real.sinc x| +
        |∫ x : ℝ in Set.Ioi R, Real.exp (-a * x) * Real.sinc x| +
        |(∫ x in (0 : ℝ)..R, Real.sinc x) - L| := by
    rw [← hsplit]
    have heq : (∫ x in (0 : ℝ)..R, Real.exp (-a * x) * Real.sinc x) +
        (∫ x : ℝ in Set.Ioi R, Real.exp (-a * x) * Real.sinc x) - L =
        ((∫ x in (0 : ℝ)..R, Real.exp (-a * x) * Real.sinc x) - ∫ x in (0 : ℝ)..R, Real.sinc x) +
          (∫ x : ℝ in Set.Ioi R, Real.exp (-a * x) * Real.sinc x) +
          ((∫ x in (0 : ℝ)..R, Real.sinc x) - L) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [Real.dist_eq]
  linarith [show 4 * η = ε by dsimp [η]; ring]

/-- The classical one-sided Dirichlet sinc integral converges to `π / 2`:
`∫ x in 0..A, Real.sinc x → π / 2` as `A → ∞`. -/
theorem tendsto_intervalIntegral_real_sinc_atTop :
    Filter.Tendsto (fun A : ℝ => ∫ x in (0 : ℝ)..A, Real.sinc x)
      Filter.atTop (nhds (π / 2 : ℝ)) := by
  have hcauchy : CauchySeq (fun A : ℝ => ∫ x in (0 : ℝ)..A, Real.sinc x) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have hlim : Filter.Tendsto (fun M : ℝ => 4 * M⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
        Filter.Tendsto (fun M : ℝ => 4 * M⁻¹) Filter.atTop (nhds (4 * 0)))
    rcases Filter.eventually_atTop.1
        ((hlim.eventually (gt_mem_nhds hε)).and (Filter.eventually_ge_atTop 1)) with ⟨M, hM⟩
    refine ⟨M, fun A hA B hB => ?_⟩
    have hM_small : 4 * M⁻¹ < ε := (hM M le_rfl).1
    have hM_one : 1 ≤ M := (hM M le_rfl).2
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_one
    have bound_pair : ∀ {X Y : ℝ}, M ≤ X → X ≤ Y →
        ‖(∫ x in (0 : ℝ)..Y, Real.sinc x) - ∫ x in (0 : ℝ)..X, Real.sinc x‖ < ε := by
      intro X Y hMX hXY
      have hsub := intervalIntegral.integral_interval_sub_left
        (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 Y)
        (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 X)
      have htail : ‖∫ x in X..Y, Real.sinc x‖ ≤ 4 * X⁻¹ := by
        simpa using norm_intervalIntegral_exp_neg_mul_sinc_tail_le
          (a := 0) (le_refl 0) (hM_one.trans hMX) hXY
      have hinv : X⁻¹ ≤ M⁻¹ := by simpa [one_div] using one_div_le_one_div_of_le hM_pos hMX
      rw [hsub]
      exact lt_of_le_of_lt (htail.trans (mul_le_mul_of_nonneg_left hinv (by norm_num))) hM_small
    rcases le_total A B with hAB | hBA
    · rw [dist_comm, Real.dist_eq, ← Real.norm_eq_abs]
      exact bound_pair hA hAB
    · rw [Real.dist_eq, ← Real.norm_eq_abs]
      exact bound_pair hB hBA
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨L, hL⟩
  have hAbelL := tendsto_integral_Ioi_exp_neg_mul_sinc_of_tendsto_interval hL
  have hAbelPi : Filter.Tendsto
      (fun a : ℝ => ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sinc x)
      (𝓝[>] (0 : ℝ)) (𝓝 (π / 2 : ℝ)) := by
    have harctan : Filter.Tendsto (fun a : ℝ => Real.arctan a⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (π / 2 : ℝ)) :=
      (Real.tendsto_arctan_atTop.comp tendsto_inv_nhdsGT_zero).mono_right nhdsWithin_le_nhds
    refine harctan.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (integral_Ioi_exp_neg_mul_sinc_eq_arctan_inv a ha).symm
  simpa [tendsto_nhds_unique hAbelL hAbelPi] using hL

private theorem normalized_sinc_kernel_eq_sin_div_ae (f : ℝ → E) (x T : ℝ) :
    (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y =
      ∫ u : ℝ, (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • f (x - u) := by
  have hsub : (∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y) =
      ∫ u : ℝ, (2 * T * Real.sinc (T * u) : ℂ) • f (x - u) := by
    simpa [sub_sub_cancel] using
      integral_sub_left_eq_self (fun u : ℝ => (2 * T * Real.sinc (T * u) : ℂ) • f (x - u))
        volume x
  rw [hsub, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 by simp [ae_iff, measure_singleton]] with u hu
  rw [ite_eq_right hu, ← smul_assoc, RCLike.real_smul_eq_coe_mul]
  by_cases hT : T = 0
  · subst hT; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hT hu)]
    congr 1; push_cast; field_simp [Real.pi_ne_zero, hT, hu]; ring_nf; rfl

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
    Filter.Tendsto
      (fun T : ℝ => ∫ v : ℝ, Complex.exp (((c * T * v : ℝ) : ℂ) * I) • f v)
      Filter.atTop (nhds 0) := by
  have hcocomp : Filter.Tendsto (fun T : ℝ => -(c * T) / (2 * π))
      Filter.atTop (Filter.cocompact ℝ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ) ?_
    have hmul : Filter.Tendsto (fun T : ℝ => (|c| / (2 * π)) * T) Filter.atTop Filter.atTop :=
      (Filter.tendsto_const_mul_atTop_of_pos (div_pos (abs_pos.mpr hc) (by positivity))).2
        Filter.tendsto_id
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < (2 * π : ℝ)), abs_of_nonneg hT]
    ring
  refine ((Real.zero_at_infty_fourier f).comp hcocomp).congr'
    (Filter.Eventually.of_forall fun T => ?_)
  dsimp only [Function.comp_def]
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v =>
    congrArg (· • f v) (congrArg Complex.exp ?_))
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem tendsto_integral_sin_mul_smul_atTop {f : ℝ → E} (hf : Integrable f) :
    Filter.Tendsto (fun T : ℝ => ∫ v : ℝ, (Real.sin (T * v) : ℂ) • f v)
      Filter.atTop (nhds 0) := by
  let c : ℂ := (2 : ℂ)⁻¹ * I
  have hexp_neg : ∀ T v : ℝ,
      Complex.exp (((-1 * T * v : ℝ) : ℂ) * I) = Complex.exp (-(((T * v : ℝ) : ℂ) * I)) :=
    fun T v => congrArg Complex.exp (by push_cast; ring)
  have hexp_pos : ∀ T v : ℝ,
      Complex.exp (((1 * T * v : ℝ) : ℂ) * I) = Complex.exp (((T * v : ℝ) : ℂ) * I) :=
    fun T v => by simp
  have hneg : Filter.Tendsto
      (fun T : ℝ => ∫ v : ℝ, Complex.exp (-(((T * v : ℝ) : ℂ) * I)) • f v)
      Filter.atTop (nhds 0) :=
    (tendsto_integral_exp_mul_I_smul_atTop (E := E) f (c := -1) (by norm_num)).congr'
      (Filter.Eventually.of_forall fun T => by simp only [hexp_neg])
  have hpos : Filter.Tendsto
      (fun T : ℝ => ∫ v : ℝ, Complex.exp (((T * v : ℝ) : ℂ) * I) • f v)
      Filter.atTop (nhds 0) :=
    (tendsto_integral_exp_mul_I_smul_atTop (E := E) f (c := 1) (by norm_num)).congr'
      (Filter.Eventually.of_forall fun T => by simp only [hexp_pos])
  have hscaled : Filter.Tendsto
      (fun T : ℝ => c • ((∫ v : ℝ, Complex.exp (-(((T * v : ℝ) : ℂ) * I)) • f v) -
        ∫ v : ℝ, Complex.exp (((T * v : ℝ) : ℂ) * I) • f v))
      Filter.atTop (nhds 0) := by
    simpa [c] using (hneg.sub hpos).const_smul c
  refine hscaled.congr' ?_
  filter_upwards with T
  have hneg_int : Integrable (fun v : ℝ => Complex.exp (-(((T * v : ℝ) : ℂ) * I)) • f v) := by
    simpa [neg_mul] using integrable_exp_mul_I_smul (E := E) hf (-T)
  have hpos_int : Integrable (fun v : ℝ => Complex.exp (((T * v : ℝ) : ℂ) * I) • f v) :=
    integrable_exp_mul_I_smul (E := E) hf T
  rw [← integral_sub hneg_int hpos_int, ← integral_smul]
  congr with v
  rw [← sub_smul, ← smul_assoc]
  congr 1
  dsimp [c]
  rw [show (Real.sin (T * v) : ℂ) = Complex.sin ((T * v : ℝ) : ℂ) by simp]
  field_simp
  simpa [mul_comm, mul_left_comm, mul_assoc] using (Complex.two_sin ((T * v : ℝ) : ℂ)).symm

private theorem tendsto_intervalIntegral_sin_div_kernel_scalar_mass {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto
      (fun T : ℝ =>
        ∫ u in (-R)..R, if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ))
      Filter.atTop (nhds (1 : ℂ)) := by
  have hTR : Filter.Tendsto (fun T : ℝ => T * R) Filter.atTop Filter.atTop := by
    simpa [mul_comm] using (Filter.tendsto_const_mul_atTop_of_pos hR).2 Filter.tendsto_id
  have hlim : Filter.Tendsto (fun T : ℝ => (((2 / π : ℝ) * ∫ v in 0..(T * R), Real.sinc v : ℝ) : ℂ))
      Filter.atTop (nhds (1 : ℂ)) := by
    have hreal : Filter.Tendsto (fun T : ℝ => (2 / π) * ∫ v in 0..(T * R), Real.sinc v)
        Filter.atTop (nhds ((2 / π) * (π / 2))) :=
      (tendsto_intervalIntegral_real_sinc_atTop.comp hTR).const_mul (2 / π)
    rw [show (2 / π) * (π / 2) = 1 by field_simp [Real.pi_ne_zero]] at hreal
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hreal
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  have hae : (∫ u in (-R)..R, if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) =
      (((T / π : ℝ) * ∫ u in (-R)..R, Real.sinc (T * u) : ℝ) : ℂ) := by
    have hcongr : (∫ u in (-R)..R, if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) =
        ∫ u in (-R)..R, (((T / π : ℝ) * Real.sinc (T * u) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 by simp [ae_iff, measure_singleton]] with u hu _
      rw [ite_eq_right hu, Real.sinc_of_ne_zero (mul_ne_zero hT.ne' hu)]
      push_cast; field_simp [Real.pi_ne_zero, hT.ne', hu]
    rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  rw [hae]
  congr 1
  have hscale : T * ∫ u in (-R)..R, Real.sinc (T * u) =
      ∫ v in (-(T * R))..(T * R), Real.sinc v := by
    have h := intervalIntegral.smul_integral_comp_mul_left Real.sinc (a := -R) (b := R) T
    rw [smul_eq_mul, mul_neg] at h
    exact h
  have heven : ∫ v in (-(T * R))..(T * R), Real.sinc v = 2 * ∫ v in 0..(T * R), Real.sinc v := by
    have hneg : ∫ v in (-(T * R))..0, Real.sinc v = ∫ v in 0..(T * R), Real.sinc v := by
      have h := intervalIntegral.integral_comp_neg (f := Real.sinc) (a := 0) (b := T * R)
      rw [neg_zero] at h
      rw [← h]
      exact intervalIntegral.integral_congr fun v _ => Real.sinc_neg v
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable _ 0) (Real.continuous_sinc.intervalIntegrable 0 _),
      hneg]
    ring
  calc
    (2 / π) * ∫ v in 0..(T * R), Real.sinc v
        = (1 / π) * ∫ v in (-(T * R))..(T * R), Real.sinc v := by rw [heven]; ring
    _ = (1 / π) * (T * ∫ u in (-R)..R, Real.sinc (T * u)) := by rw [hscale]
    _ = (T / π) * ∫ u in (-R)..R, Real.sinc (T * u) := by ring

private theorem tendsto_intervalIntegral_sin_div_kernel_error
    {f : ℝ → E} {x R : ℝ} (hR : 0 < R)
    (hq : IntervalIntegrable
      (fun u : ℝ => if u = 0 then 0 else (1 / (π * u) : ℂ) • (f (x - u) - f x))
      volume (-R) R) :
    Filter.Tendsto
      (fun T : ℝ =>
        ∫ u in (-R)..R,
          (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • (f (x - u) - f x))
      Filter.atTop (nhds 0) := by
  let q : ℝ → E := fun u => if u = 0 then 0 else (1 / (π * u) : ℂ) • (f (x - u) - f x)
  have hle : -R ≤ R := by linarith
  have hqIoc : IntegrableOn q (Set.Ioc (-R) R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hq
  refine (tendsto_integral_sin_mul_smul_atTop (E := E)
    (hqIoc.integrable_indicator measurableSet_Ioc)).congr' ?_
  filter_upwards with T
  have hcongr : (∫ u in (-R)..R, (Real.sin (T * u) : ℂ) • q u) =
      ∫ u in (-R)..R,
        (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • (f (x - u) - f x) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    by_cases hu : u = 0 <;> simp [q, hu, ← smul_assoc, div_eq_mul_inv, mul_comm]
  rw [← hcongr, intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
  congr with u
  by_cases hu : u ∈ Set.Ioc (-R) R
  · simp [Set.indicator_of_mem hu]
  · simp [Set.indicator_of_notMem hu]

private theorem tendsto_sin_div_kernel_tail_of_integrable
    {f : ℝ → E} (hf : Integrable f) {x R : ℝ} (hR : 0 < R) :
    Filter.Tendsto
      (fun T : ℝ =>
        (∫ u : ℝ, (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • f (x - u)) -
          ∫ u in (-R)..R,
            (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • f (x - u))
      Filter.atTop (nhds 0) := by
  have hfx : Integrable (fun u : ℝ => f (x - u)) := hf.comp_sub_left x
  let qTail : ℝ → E := (Set.Ioc (-R) R)ᶜ.indicator
    (fun u : ℝ => (if u = 0 then (0 : ℂ) else (1 / (π * u) : ℂ)) • f (x - u))
  have hC_nonneg : 0 ≤ (1 / (π * R) : ℝ) := div_nonneg zero_le_one (mul_pos Real.pi_pos hR).le
  have hqTail : Integrable qTail := by
    have hscalar_meas : Measurable (fun u : ℝ => if u = 0 then (0 : ℂ) else (1 / (π * u) : ℂ)) :=
      Measurable.ite measurableSet_eq measurable_const (by fun_prop)
    refine (hfx.smul ((1 / (π * R) : ℝ) : ℂ)).mono
      ((hscalar_meas.aestronglyMeasurable.smul hfx.aestronglyMeasurable).indicator
        measurableSet_Ioc.compl) (Filter.Eventually.of_forall fun u => ?_)
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC_nonneg]
    dsimp [qTail]
    by_cases huSet : u ∈ (Set.Ioc (-R) R)ᶜ
    · rw [Set.indicator_of_mem huSet, ite_eq_right
        (fun h0 => huSet (by simp [h0, hR.le, show -R < 0 by linarith])), norm_smul]
      have hR_abs : R ≤ |u| := by
        rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at huSet
        rcases huSet with h | h <;>
          [exact (by linarith : R ≤ -u).trans (neg_le_abs u); exact h.le.trans (le_abs_self u)]
      have hsc : ‖(1 / (π * u) : ℂ)‖ ≤ 1 / (π * R) := by
        rw [show (1 / (π * u) : ℂ) = ((1 / (π * u) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, one_div, one_div, abs_inv, abs_mul,
          abs_of_pos Real.pi_pos]
        simpa [mul_comm] using inv_anti₀ (mul_pos Real.pi_pos hR)
          (mul_le_mul_of_nonneg_left hR_abs Real.pi_pos.le)
      exact mul_le_mul hsc le_rfl (norm_nonneg _) hC_nonneg
    · rw [Set.indicator_of_notMem huSet, norm_zero]
      exact mul_nonneg hC_nonneg (norm_nonneg _)
  refine (tendsto_integral_sin_mul_smul_atTop (E := E) hqTail).congr' ?_
  filter_upwards with T
  let k : ℝ → E := fun u =>
    (if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) • f (x - u)
  have hk : Integrable k := by
    have hk_meas : Measurable (fun u : ℝ =>
        if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)) :=
      Measurable.ite measurableSet_eq measurable_const (by fun_prop)
    refine (hfx.smul ((|T| / π : ℝ) : ℂ)).mono
      (hk_meas.aestronglyMeasurable.smul hfx.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Pi.smul_apply, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (abs_nonneg T) Real.pi_pos.le)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hu : u = 0
    · rw [ite_eq_left hu, norm_zero]; positivity
    · rw [ite_eq_right hu, show (Real.sin (T * u) / (π * u) : ℂ) =
          ((Real.sin (T * u) / (π * u) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos]
      have hsin : |Real.sin (T * u)| ≤ |T| * |u| := by
        simpa [abs_mul] using Real.abs_sin_le_abs (x := T * u)
      exact (div_le_div_of_nonneg_right hsin (mul_nonneg Real.pi_pos.le (abs_nonneg u))).trans_eq
        (by field_simp [abs_pos.mpr hu, Real.pi_ne_zero])
  have hsub : (∫ u : ℝ, k u) - ∫ u in (-R)..R, k u = ∫ u : ℝ, (Set.Ioc (-R) R)ᶜ.indicator k u := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← integral_add_compl (s := Set.Ioc (-R) R) measurableSet_Ioc hk,
      integral_indicator measurableSet_Ioc.compl]
    abel
  rw [hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  by_cases huSet : u ∈ (Set.Ioc (-R) R)ᶜ
  · have hu_ne : u ≠ 0 := fun h0 => huSet (by simp [h0, hR.le, show -R < 0 by linarith])
    simp [k, qTail, Set.indicator_of_mem huSet, hu_ne, ← smul_assoc, div_eq_mul_inv, mul_comm]
  · simp [k, qTail, Set.indicator_of_notMem huSet]

/-- Principal-value convergence of the Dirichlet sinc kernel at `x` under global integrability
of `f` and local integrability of `(f (x - u) - f x) / (π * u)` on `(-R, R)`. -/
theorem sinc_kernel_tendsto_of_integrable_local_quotient
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x R : ℝ} (hR : 0 < R)
    (hq : IntervalIntegrable
      (fun u : ℝ => if u = 0 then 0 else (1 / (π * u) : ℂ) • (f (x - u) - f x))
      volume (-R) R) :
    Filter.Tendsto
      (fun T : ℝ => (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y)
      Filter.atTop (nhds (f x)) := by
  let K : ℝ → ℝ → ℂ := fun T u => if u = 0 then (0 : ℂ) else (Real.sin (T * u) / (π * u) : ℂ)
  have hmass : Filter.Tendsto (fun T : ℝ => (∫ u in (-R)..R, K T u) • f x)
      Filter.atTop (nhds (f x)) := by
    have h := (tendsto_intervalIntegral_sin_div_kernel_scalar_mass hR).smul_const (f x)
    simpa only [one_smul] using h
  have herr := tendsto_intervalIntegral_sin_div_kernel_error hR hq
  have htail := tendsto_sin_div_kernel_tail_of_integrable hf (x := x) hR
  have hwhole : Filter.Tendsto (fun T : ℝ => ∫ u : ℝ, K T u • f (x - u))
      Filter.atTop (nhds (f x)) := by
    have hsum : Filter.Tendsto (fun T : ℝ =>
        ((∫ u in (-R)..R, K T u) • f x + ∫ u in (-R)..R, K T u • (f (x - u) - f x)) +
          ((∫ u : ℝ, K T u • f (x - u)) - ∫ u in (-R)..R, K T u • f (x - u)))
        Filter.atTop (nhds (f x)) := by
      simpa only [add_zero] using (hmass.add herr).add htail
    refine hsum.congr' (Filter.Eventually.of_forall fun T => ?_)
    have hK : IntervalIntegrable (K T) volume (-R) R := by
      have hg : Continuous (fun u : ℝ => ((T / π : ℝ) * Real.sinc (T * u) : ℂ)) := by fun_prop
      refine (hg.intervalIntegrable (-R) R).congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by simp [ae_iff, measure_singleton]] with u hu
      by_cases hT : T = 0
      · simp [K, hT, hu]
      · simp only [K, ite_eq_right hu, Real.sinc_of_ne_zero (mul_ne_zero hT hu)]
        push_cast
        field_simp [Real.pi_ne_zero, hT, hu]
    have hconst : IntervalIntegrable (fun u : ℝ => K T u • f x) volume (-R) R :=
      ⟨hK.1.smul_const (f x), hK.2.smul_const (f x)⟩
    have herrT : IntervalIntegrable (fun u : ℝ => K T u • (f (x - u) - f x)) volume (-R) R := by
      have hsinC : ContinuousOn (fun u : ℝ => (Real.sin (T * u) : ℂ)) (Set.uIcc (-R) R) :=
        Continuous.continuousOn (by fun_prop)
      refine (hq.continuousOn_smul hsinC).congr fun u _ => ?_
      by_cases hu : u = 0 <;> simp [K, hu, ← smul_assoc, div_eq_mul_inv, mul_comm]
    have hsplit : (∫ u in (-R)..R, K T u • f (x - u)) =
        (∫ u in (-R)..R, K T u) • f x + ∫ u in (-R)..R, K T u • (f (x - u) - f x) := by
      calc
        (∫ u in (-R)..R, K T u • f (x - u))
            = ∫ u in (-R)..R, (K T u • f x + K T u • (f (x - u) - f x)) :=
              intervalIntegral.integral_congr fun u _ => by rw [← smul_add]; congr 1; abel
        _ = (∫ u in (-R)..R, K T u • f x) + ∫ u in (-R)..R, K T u • (f (x - u) - f x) :=
              intervalIntegral.integral_add hconst herrT
        _ = (∫ u in (-R)..R, K T u) • f x + ∫ u in (-R)..R, K T u • (f (x - u) - f x) := by
              rw [intervalIntegral.integral_smul_const]
    rw [← hsplit]; abel
  refine hwhole.congr' (Filter.Eventually.of_forall fun T => ?_)
  exact (normalized_sinc_kernel_eq_sin_div_ae f x T).symm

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
    push_cast; field_simp [Real.pi_ne_zero, hu, show (1 + u ^ 2 : ℂ) ≠ 0 by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + u ^ 2).ne']
    ring
  exact sinc_kernel_tendsto_of_integrable_local_quotient hf zero_lt_one hq

end

end Cslib.ForMathlib.Analysis
