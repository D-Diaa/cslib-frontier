/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.BecknerTwoPoint
public import CslibFrontier.Foundations.Analysis.Fourier.MehlerHermite
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Babenko-Beckner Sharp Hausdorff-Young Inequality

This module proves Beckner's sharp Hausdorff-Young inequality ([Beckner1975], Theorem 1,
eqs. `[3]`-`[4]`) in 1D and `n` dimensions, together with its `L^p -> L^q` continuous linear
extension and compatibility with Mathlib's `L^1` and `L^2` Fourier transforms.

## Main definitions

* `Cslib.ForMathlib.Analysis.Fourier.becknerConst`: the sharp Babenko-Beckner constant
  `((p ^ (1 / p)) / (q ^ (1 / q))) ^ (1 / 2)`.
* `Cslib.ForMathlib.Analysis.Fourier.fourierPiOp`: the `n`-dimensional Fourier integral operator on
  `Fin n -> ℝ`.
* `Cslib.ForMathlib.Analysis.Fourier.becknerFourierNDCLM`: the continuous linear extension of the
  Fourier transform from Schwartz functions to `L^p(V) ->L[ℂ] L^q(V)` on any finite-dimensional
  real inner product space `V` for `1 < p ≤ 2`.
* `Cslib.ForMathlib.Analysis.Fourier.becknerFourierCLM`: the 1D specialization of
  `becknerFourierNDCLM` to `ℝ`.

## Main statements

* `Cslib.ForMathlib.Analysis.Fourier.becknerConst_eq` and `becknerConst_two`: characterization and
  normalization (`becknerConst 2 = 1`) of the sharp constant.
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_real_le_beckner`: 1D Babenko-Beckner
  inequality `‖𝓕 f‖_{L^q(ℝ)} ≤ becknerConst p * ‖f‖_{L^p(ℝ)}` for integrable functions.
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_euclidean_le_beckner` and
  `eLpNorm_fourier_le_beckner`: `n`-dimensional Babenko-Beckner inequality on
  `EuclideanSpace ℝ (Fin n)` and any finite-dimensional real inner product space `V`, proved by
  product kernel tensorization (`eLpNorm_kernelOp_prod_le`).
* `Cslib.ForMathlib.Analysis.Fourier.norm_becknerFourierNDCLM_le` and
  `norm_becknerFourierCLM_le`: operator norm bounds `‖becknerFourierNDCLM V‖ ≤ becknerConst p ^ d`.
* `Cslib.ForMathlib.Analysis.Fourier.becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_one`
  and `becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two`: a.e. agreement of
  `becknerFourierNDCLM` with `Real.Lp.fourierTransform` on `L^1 ∩ L^p` and
  `MeasureTheory.Lp.fourierTransformₗᵢ` on `L^2 ∩ L^p`.

## References

* William Beckner, *Inequalities in Fourier Analysis*, Proc. Nat. Acad. Sci. USA 72(2), 1975,
  pp. 638-641 (`[Beckner1975]`).
-/

open MeasureTheory Filter Complex
open scoped Topology FourierTransform NNReal ENNReal Polynomial SchwartzMap

namespace Cslib.ForMathlib.Analysis.Fourier

public section

section BecknerConst

/-- The 1D Babenko-Beckner sharp Hausdorff-Young constant `((p ^ (1/p)) / (q ^ (1/q))) ^ (1/2)`
expressed as a function of `p` (with `q = p / (p - 1)`). -/
noncomputable def becknerConst (p : ℝ) : ℝ :=
  let q := p / (p - 1)
  (p ^ (1 / p) / q ^ (1 / q)) ^ (1 / 2 : ℝ)

/-- Expression of `becknerConst p` in terms of a Hölder conjugate pair `(p, q)`. -/
theorem becknerConst_eq {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    becknerConst p = (p ^ (1 / p) / q ^ (1 / q)) ^ (1 / 2 : ℝ) := by
  have hp1 : 1 < p := hpq.lt
  have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hp0 : p ≠ 0 := by linarith
  have hp_sub : p - 1 ≠ 0 := by linarith
  have hq_eq : p / (p - 1) = q := by
    have h1 : q⁻¹ = (p - 1) / p := by
      field_simp [hp0] at hinv ⊢
      linarith
    calc p / (p - 1) = ((p - 1) / p)⁻¹ := by field_simp [hp0, hp_sub]
    _ = (q⁻¹)⁻¹ := by rw [h1]
    _ = q := inv_inv q
  simp only [becknerConst, hq_eq]

/-- At `p = 2`, the Babenko-Beckner constant equals `1` (Plancherel's theorem). -/
theorem becknerConst_two : becknerConst 2 = 1 := by
  rw [becknerConst_eq Real.HolderConjugate.two_two]
  norm_num

/-- `becknerConst p` is nonnegative for every `p`. -/
theorem becknerConst_nonneg (p : ℝ) : 0 ≤ becknerConst p := by
  unfold becknerConst
  dsimp only
  set x : ℝ := p ^ (1 / p) / (p / (p - 1)) ^ (1 / (p / (p - 1)))
  rcases le_or_gt 0 x with hx | hx
  · exact Real.rpow_nonneg hx _
  · rw [Real.rpow_def_of_neg hx, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
      Real.cos_pi_div_two, mul_zero]

/-- `becknerConst p` is strictly positive for `1 < p`. -/
theorem becknerConst_pos {p : ℝ} (hp1 : 1 < p) : 0 < becknerConst p := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  unfold becknerConst
  exact Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hq _)) _

end BecknerConst

section OneDimBabenkoBeckner

private lemma continuous_fourier_of_integrable {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} (hf : Integrable f volume) : Continuous (𝓕 f) := by
  have h1 : MemLp f 1 volume := memLp_one_iff_integrable.2 hf
  rw [← Real.fourierTransform_toLp h1]
  exact (Real.Lp.fourierTransform (h1.toLp f)).continuous

private lemma memLp_of_integrable_norm_rpow {r : ℝ} (hr0 : 0 < r) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun x : ℝ => ‖f x‖ ^ r) volume) :
    MemLp f (ENNReal.ofReal r) volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hr0).ne',
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hr0).ne'
      ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hr0.le]
  have h_eq : (fun x : ℝ => ‖f x‖ₑ ^ r) = fun x : ℝ => ‖‖f x‖ ^ r‖ₑ := by
    ext x
    rw [← ofReal_norm (f x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  have hfin := hf_int.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  simpa only [h_eq] using hfin

private lemma integrand_mehler_exp_eq {p : ℝ} (hp1 : 1 < p) (ξ y : ℝ) :
    let x : ℝ := -(2 * Real.pi * p / √(p - 1)) * ξ
    ((-(y ^ 2) / 2 : ℝ) : ℂ) +
        (-((I * ((√(p - 1) : ℝ) : ℂ)) ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) -
            2 * (I * ((√(p - 1) : ℝ) : ℂ)) * (x : ℂ) * (y : ℂ)) /
          (2 * (1 - (I * ((√(p - 1) : ℝ) : ℂ)) ^ 2))) =
      (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ) + (↑(-2 * Real.pi * y * ξ) * I) +
        ((-(y ^ 2) / (2 * p) : ℝ) : ℂ) := by
  intro x
  have hp0 : 0 < p := by linarith
  have hsub : 0 < p - 1 := by linarith
  have hsqrt_ne : √(p - 1) ≠ 0 := (Real.sqrt_pos.2 hsub).ne'
  have hsq : (√(p - 1) : ℂ) ^ 2 = ((p - 1 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hsub.le
  have hω2 : (I * ((√(p - 1) : ℝ) : ℂ)) ^ 2 = -((p - 1 : ℝ) : ℂ) := by
    calc (I * ((√(p - 1) : ℝ) : ℂ)) ^ 2 = I ^ 2 * ((√(p - 1) : ℝ) : ℂ) ^ 2 := by ring
    _ = -((p - 1 : ℝ) : ℂ) := by rw [I_sq, hsq]; ring
  have h1ω2 : 1 - (I * ((√(p - 1) : ℝ) : ℂ)) ^ 2 = (p : ℂ) := by rw [hω2]; push_cast; ring
  have hx_mul : √(p - 1) * x = -2 * Real.pi * ξ * p := by
    dsimp only [x]; field_simp [hsqrt_ne]
  have hx_c : ((√(p - 1) : ℂ) * (x : ℂ)) = ((-2 * Real.pi * ξ * p : ℝ) : ℂ) := by
    exact_mod_cast hx_mul
  have hcp : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp0.ne'
  rw [h1ω2, hω2]
  have h_mid : 2 * (I * ((√(p - 1) : ℝ) : ℂ)) * (x : ℂ) * (y : ℂ) =
      2 * I * ((-2 * Real.pi * ξ * p : ℝ) : ℂ) * (y : ℂ) := by
    rw [← hx_c]; ring
  rw [h_mid]
  push_cast
  field_simp [hcp]
  ring

private lemma integrand_mehler_eq_fourier {p : ℝ} (hp1 : 1 < p) (P : ℂ[X]) (ξ y : ℝ) :
    let x : ℝ := -(2 * Real.pi * p / √(p - 1)) * ξ
    let g : ℝ → ℂ := fun z : ℝ => P.eval (z : ℂ) * ↑(Real.exp (-z ^ 2 / (2 * p)))
    ProbabilityTheory.gaussianPDFReal 0 1 y •
        (mehlerKernel (I * ↑(√(p - 1))) x y * P.eval (y : ℂ)) =
      (((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) : ℝ) *
          Complex.exp (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ)) *
        (Complex.exp (↑(-2 * Real.pi * y * ξ) * I) * g y) := by
  intro x g
  have hp0 : 0 < p := by linarith
  have hsub : 0 < p - 1 := by linarith
  have hsq : (√(p - 1) : ℂ) ^ 2 = ((p - 1 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hsub.le
  have h1ω2 : 1 - (I * ((√(p - 1) : ℝ) : ℂ)) ^ 2 = (p : ℂ) := by
    rw [mul_pow, I_sq, hsq]; push_cast; ring
  have hpow : (1 - (I * ((√(p - 1) : ℝ) : ℂ)) ^ 2) ^ (-(1 / 2 : ℂ)) =
      ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [h1ω2, show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hp0.le]
  have hconst : ((√(2 * Real.pi))⁻¹ * p ^ (-(1 / 2 : ℝ)) : ℝ) =
      (p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.mul_rpow (by positivity) hp0.le, mul_comm (2 * Real.pi) p]
  have hconst_c : (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) * ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hconst
  have hexp_sum := integrand_mehler_exp_eq hp1 ξ y
  dsimp only at hexp_sum
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  rw [NNReal.coe_one, sub_zero, mul_one, mul_one, real_smul, mehlerKernel_apply, hpow]
  calc
    (((√(2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) : ℝ) : ℂ) *
        (((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-((I * ↑(√(p - 1))) ^ 2 * (↑x ^ 2 + ↑y ^ 2) -
              2 * (I * ↑(√(p - 1))) * ↑x * ↑y) / (2 * (1 - (I * ↑(√(p - 1))) ^ 2))) *
          P.eval (y : ℂ))
      = (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) * ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (Complex.exp ((-(y ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (-((I * ↑(√(p - 1))) ^ 2 * (↑x ^ 2 + ↑y ^ 2) -
                2 * (I * ↑(√(p - 1))) * ↑x * ↑y) / (2 * (1 - (I * ↑(√(p - 1))) ^ 2)))) *
          P.eval (y : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]; ring
    _ = (((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ) *
            Complex.exp (↑(-2 * Real.pi * y * ξ) * I) *
            Complex.exp ((-(y ^ 2) / (2 * p) : ℝ) : ℂ)) * P.eval (y : ℂ) := by
        rw [hconst_c, ← Complex.exp_add, hexp_sum, Complex.exp_add, Complex.exp_add]
    _ = (((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) : ℝ) *
          Complex.exp (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (↑(-2 * Real.pi * y * ξ) * I) * g y) := by
        dsimp only [g]
        rw [Complex.ofReal_exp]
        ring

private lemma fourier_poly_gaussian_eq_mehlerOp {p : ℝ} (hp1 : 1 < p) (P : ℂ[X]) (ξ : ℝ) :
    let x : ℝ := -(2 * Real.pi * p / √(p - 1)) * ξ
    let g : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)) x =
      ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) : ℝ) *
        Complex.exp (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ) * 𝓕 g ξ := by
  intro x g
  rw [mehlerOp_apply, stdGaussian_eq,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h_eq : (fun y : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 y •
      (mehlerKernel (I * ↑(√(p - 1))) x y * P.eval (y : ℂ))) =
      fun y : ℝ => (((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) : ℝ) *
        Complex.exp (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ)) *
        (Complex.exp (↑(-2 * Real.pi * y * ξ) * I) * g y) :=
    funext (integrand_mehler_eq_fourier hp1 P ξ)
  rw [h_eq, integral_const_mul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]

private lemma integrable_norm_rpow_poly_gaussian {p r : ℝ} (hp0 : 0 < p) (hr0 : 0 < r)
    (P : ℂ[X]) :
    Integrable (fun y : ℝ =>
      ‖P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))‖ ^ r) volume := by
  let a : ℝ := √(p / r)
  have ha0 : 0 < a := Real.sqrt_pos.2 (div_pos hp0 hr0)
  let Q : ℂ[X] := P.comp (Polynomial.C (a : ℂ) * Polynomial.X)
  have hQ_int : Integrable (fun z : ℝ => ‖Q.eval (z : ℂ)‖ ^ r) stdGaussian := by
    simpa [ENNReal.toReal_ofReal hr0.le] using
      (memLp_poly_stdGaussian Q hr0).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
  rw [stdGaussian_eq, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ProbabilityTheory.gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul'
      (by simp only [ProbabilityTheory.gaussianPDFReal_def]; fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hQ_int
  have h_eq : (fun z : ℝ =>
      ‖P.eval ((a * z : ℝ) : ℂ) * ↑(Real.exp (-(a * z) ^ 2 / (2 * p)))‖ ^ r) =
      fun z : ℝ => √(2 * Real.pi * 1) *
        ((ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 z)).toReal •
          ‖Q.eval (z : ℂ)‖ ^ r) := by
    ext z
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z),
      ProbabilityTheory.gaussianPDFReal_def]
    dsimp only [Q]
    rw [NNReal.coe_one, sub_zero, smul_eq_mul, Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le,
      ← Real.exp_mul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have ha2 : a ^ 2 = p / r := Real.sq_sqrt (div_pos hp0 hr0).le
    have hexp : -(a * z) ^ 2 / (2 * p) * r = -(z ^ 2) / (2 * 1) := by
      rw [mul_pow, ha2]
      field_simp [hp0.ne', hr0.ne']
    rw [hexp, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    push_cast
    rw [mul_comm]
  have h_comp : Integrable (fun z : ℝ =>
      ‖P.eval ((a * z : ℝ) : ℂ) * ↑(Real.exp (-(a * z) ^ 2 / (2 * p)))‖ ^ r) volume := by
    rw [h_eq]
    exact hQ_int.const_mul _
  exact (integrable_comp_mul_left_iff (fun y : ℝ =>
    ‖P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))‖ ^ r) ha0.ne').1 h_comp

private lemma memLp_poly_gaussian_volume {p r : ℝ} (hp0 : 0 < p) (hr0 : 0 < r) (P : ℂ[X]) :
    MemLp (fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p))))
      (ENNReal.ofReal r) volume := by
  have hmeas : Measurable (fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) := by
    fun_prop
  exact memLp_of_integrable_norm_rpow hr0 hmeas.aestronglyMeasurable
    (integrable_norm_rpow_poly_gaussian hp0 hr0 P)

private lemma eLpNorm_poly_gaussian_eq_stdGaussian {p : ℝ} (hp0 : 0 < p) (P : ℂ[X]) :
    eLpNorm (fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p))))
        (ENNReal.ofReal p) volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / (2 * p))) *
        eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) stdGaussian := by
  let g : ℝ → ℂ := fun y => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
  have hg_mem : MemLp g (ENNReal.ofReal p) volume := memLp_poly_gaussian_volume hp0 hp0 P
  have hP_mem : MemLp (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) stdGaussian :=
    memLp_poly_stdGaussian P hp0
  rw [hg_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
    hP_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hint_eq : ∫ y : ℝ, ‖g y‖ ^ p =
      √(2 * Real.pi) * ∫ y : ℝ, ‖P.eval (y : ℂ)‖ ^ p ∂stdGaussian := by
    rw [stdGaussian_eq, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_const_mul]
    congr 1; ext y
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only [g]
    rw [NNReal.coe_one, sub_zero, mul_one, mul_one, smul_eq_mul,
      show √(2 * Real.pi) * ((√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * ‖P.eval (y : ℂ)‖ ^ p) =
        Real.exp (-y ^ 2 / 2) * ‖P.eval (y : ℂ)‖ ^ p by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]]
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    have hexp : -y ^ 2 / (2 * p) * p = -(y ^ 2) / 2 := by
      field_simp [hp0.ne']
    rw [hexp, mul_comm (Real.exp _)]
  rw [hint_eq, Real.mul_rpow (Real.sqrt_nonneg _) (integral_nonneg fun _ => by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num [div_eq_mul_inv, mul_comm]

private lemma rpow_scale_eq_becknerConst {p q : ℝ} (hp1 : 1 < p)
    (hpq : Real.HolderConjugate p q) :
    ((2 * Real.pi) ^ (1 / 2 : ℝ) * (p * (2 * Real.pi)) ^ (q / 2 : ℝ) *
        (√(p - 1) / (2 * Real.pi * p))) ^ q⁻¹ * (2 * Real.pi) ^ (-(1 / (2 * p))) =
      becknerConst p := by
  have hp0 : 0 < p := by linarith
  have hsub : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have h_pq : p - 1 = p / q := by
    field_simp [hp0.ne', hq0.ne'] at hinv ⊢
    linarith
  have h_2pi : 0 < 2 * Real.pi := by positivity
  have h_inner : (p * (2 * Real.pi)) ^ (q / 2 : ℝ) =
      p ^ (q / 2 : ℝ) * (2 * Real.pi) ^ (q / 2 : ℝ) :=
    Real.mul_rpow hp0.le h_2pi.le
  have h_num : ((2 * Real.pi) ^ (1 / 2 : ℝ) * (p * (2 * Real.pi)) ^ (q / 2 : ℝ)) ^ q⁻¹ =
      (2 * Real.pi) ^ (1 / 2 * q⁻¹) * (p ^ (q / 2 * q⁻¹) * (2 * Real.pi) ^ (q / 2 * q⁻¹)) := by
    have h1 : ((2 * Real.pi) ^ (1 / 2 : ℝ)) ^ q⁻¹ = (2 * Real.pi) ^ (1 / 2 * q⁻¹) :=
      (Real.rpow_mul h_2pi.le _ _).symm
    have h2 : ((p * (2 * Real.pi)) ^ (q / 2 : ℝ)) ^ q⁻¹ =
        p ^ (q / 2 * q⁻¹) * (2 * Real.pi) ^ (q / 2 * q⁻¹) := by
      rw [← Real.rpow_mul (by positivity), Real.mul_rpow hp0.le h_2pi.le]
    rw [Real.mul_rpow (by positivity) (by positivity), h1, h2]
  have h_denom : (√(p - 1) / (2 * Real.pi * p)) ^ q⁻¹ =
      (p - 1) ^ (1 / 2 * q⁻¹) * ((2 * Real.pi) ^ (-q⁻¹) * p ^ (-q⁻¹)) := by
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
      Real.mul_rpow h_2pi.le hp0.le, div_eq_mul_inv _ ((2 * Real.pi) ^ q⁻¹ * p ^ q⁻¹),
      mul_inv, ← Real.rpow_neg h_2pi.le, ← Real.rpow_neg hp0.le, ← Real.rpow_mul hsub.le]
  rw [Real.mul_rpow (by positivity) (by positivity), h_num, h_denom]
  have hpi_exp :
      (2 * Real.pi) ^ (1 / 2 * q⁻¹) * (2 * Real.pi) ^ (q / 2 * q⁻¹) *
          (2 * Real.pi) ^ (-q⁻¹) * (2 * Real.pi) ^ (-(1 / (2 * p))) = 1 := by
    rw [← Real.rpow_add h_2pi, ← Real.rpow_add h_2pi, ← Real.rpow_add h_2pi]
    have hexp : 1 / 2 * q⁻¹ + q / 2 * q⁻¹ + -q⁻¹ + -(1 / (2 * p)) = 0 := by
      field_simp [hp0.ne', hq0.ne'] at hinv ⊢
      linarith
    rw [hexp, Real.rpow_zero]
  have hp_exp :
      p ^ (q / 2 * q⁻¹) * p ^ (-q⁻¹) * (p - 1) ^ (1 / 2 * q⁻¹) =
        (p ^ (1 / p) / q ^ (1 / q)) ^ (1 / 2 : ℝ) := by
    rw [h_pq, Real.div_rpow hp0.le hq0.le, ← Real.rpow_add hp0]
    have h_mul :
        p ^ (q / 2 * q⁻¹ + -q⁻¹) * (p ^ (1 / 2 * q⁻¹) / q ^ (1 / 2 * q⁻¹)) =
          p ^ (q / 2 * q⁻¹ + -q⁻¹) * p ^ (1 / 2 * q⁻¹) / q ^ (1 / 2 * q⁻¹) := by ring
    rw [h_mul, ← Real.rpow_add hp0]
    have hp_e : q / 2 * q⁻¹ + -q⁻¹ + 1 / 2 * q⁻¹ = 1 / p * (1 / 2) := by
      field_simp [hp0.ne', hq0.ne'] at hinv ⊢
      linarith
    have hq_e : 1 / 2 * q⁻¹ = 1 / q * (1 / 2) := by ring
    rw [hp_e, hq_e, Real.div_rpow (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hq0.le _),
      ← Real.rpow_mul hp0.le, ← Real.rpow_mul hq0.le]
  calc
    (2 * Real.pi) ^ (1 / 2 * q⁻¹) * (p ^ (q / 2 * q⁻¹) * (2 * Real.pi) ^ (q / 2 * q⁻¹)) *
          ((p - 1) ^ (1 / 2 * q⁻¹) * ((2 * Real.pi) ^ (-q⁻¹) * p ^ (-q⁻¹))) *
          (2 * Real.pi) ^ (-(1 / (2 * p)))
      = ((2 * Real.pi) ^ (1 / 2 * q⁻¹) * (2 * Real.pi) ^ (q / 2 * q⁻¹) *
            (2 * Real.pi) ^ (-q⁻¹) * (2 * Real.pi) ^ (-(1 / (2 * p)))) *
          (p ^ (q / 2 * q⁻¹) * p ^ (-q⁻¹) * (p - 1) ^ (1 / 2 * q⁻¹)) := by ring
    _ = 1 * (p ^ (1 / p) / q ^ (1 / q)) ^ (1 / 2 : ℝ) := by rw [hpi_exp, hp_exp]
    _ = becknerConst p := by rw [one_mul, becknerConst_eq hpq]

private lemma norm_mehlerOp_poly_rpow_eq {p q : ℝ} (hp1 : 1 < p)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) (ξ : ℝ) :
    let c₁ : ℝ := 2 * Real.pi * p / √(p - 1)
    let g : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    ‖mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)) (-c₁ * ξ)‖ ^ q *
        ProbabilityTheory.gaussianPDFReal 0 1 (-c₁ * ξ) =
      ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        ‖𝓕 g ξ‖ ^ q := by
  intro c₁ g
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  have hF := fourier_poly_gaussian_eq_mehlerOp hp1 P ξ
  change mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)) (-c₁ * ξ) = _ at hF
  rw [hF, ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  rw [NNReal.coe_one, sub_zero, mul_one, mul_one,
    Complex.norm_mul, Complex.norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp]
  simp only [Complex.ofReal_re]
  rw [Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  have h_sqrt : (√(2 * Real.pi))⁻¹ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  have h_exp0 : (p - 1) / (2 * p) * (-c₁ * ξ) ^ 2 * q + -((-c₁ * ξ) ^ 2) / 2 = 0 := by
    have hinv := hpq.inv_add_inv_eq_one
    have hqp : (p - 1) / p * q = 1 := by
      field_simp [hp0.ne', hq0.ne'] at hinv ⊢
      linarith
    calc (p - 1) / (2 * p) * (-c₁ * ξ) ^ 2 * q + -((-c₁ * ξ) ^ 2) / 2
      _ = ((p - 1) / p * q - 1) * ((-c₁ * ξ) ^ 2 / 2) := by ring
      _ = 0 := by rw [hqp, sub_self, zero_mul]
  dsimp only [g]
  calc
    ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q *
          Real.exp ((p - 1) / (2 * p) * (-c₁ * ξ) ^ 2 * q) * ‖𝓕 g ξ‖ ^ q *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-((-c₁ * ξ) ^ 2) / 2))
      = ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * (√(2 * Real.pi))⁻¹ *
          (Real.exp ((p - 1) / (2 * p) * (-c₁ * ξ) ^ 2 * q) *
            Real.exp (-((-c₁ * ξ) ^ 2) / 2)) * ‖𝓕 g ξ‖ ^ q := by ring
    _ = ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
          Real.exp 0 * ‖𝓕 g ξ‖ ^ q := by rw [← Real.exp_add, h_exp0, h_sqrt]
    _ = ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
          ‖𝓕 g ξ‖ ^ q := by rw [Real.exp_zero, mul_one]

private lemma integrable_fourier_poly_gaussian_rpow {p q : ℝ} (hp1 : 1 < p)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    let g : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    Integrable (fun ξ : ℝ => ‖𝓕 g ξ‖ ^ q) volume := by
  intro g
  have hp0 : 0 < p := by linarith
  have hsub : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  let c₁ : ℝ := 2 * Real.pi * p / √(p - 1)
  have hc₁ : 0 < c₁ := by positivity
  let M : ℝ → ℂ := mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ))
  have hL_int : Integrable (fun x : ℝ => ‖M x‖ ^ q) stdGaussian := by
    simpa [ENNReal.toReal_ofReal hq0.le] using
      (memLp_mehlerOp_poly hp1 hpq P).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
  rw [stdGaussian_eq, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ProbabilityTheory.gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul'
      (by simp only [ProbabilityTheory.gaussianPDFReal_def]; fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hL_int
  have h_comp := (integrable_comp_mul_left_iff
    (fun x : ℝ => (ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x)).toReal •
      ‖M x‖ ^ q) (neg_ne_zero.2 hc₁.ne')).2 hL_int
  have h_eq' : (fun ξ : ℝ =>
      (ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 (-c₁ * ξ))).toReal •
        ‖M (-c₁ * ξ)‖ ^ q) =
      fun ξ : ℝ => ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        ‖𝓕 g ξ‖ ^ q := by
    ext ξ
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _),
      smul_eq_mul, mul_comm]
    exact norm_mehlerOp_poly_rpow_eq hp1 hpq P ξ
  rw [h_eq'] at h_comp
  let C : ℝ := ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < C := by positivity
  have h_simp : (fun ξ : ℝ => C⁻¹ * (C * ‖𝓕 g ξ‖ ^ q)) = fun ξ : ℝ => ‖𝓕 g ξ‖ ^ q := by
    ext ξ; field_simp [hc_pos.ne']
  rw [← h_simp]
  exact h_comp.const_mul C⁻¹

private lemma integral_mehlerOp_poly_scale {p q : ℝ} (hp1 : 1 < p)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    let g : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    let M : ℝ → ℂ := mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ))
    ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ q =
      ((2 * Real.pi) ^ (1 / 2 : ℝ) * (p * (2 * Real.pi)) ^ (q / 2 : ℝ) *
        (√(p - 1) / (2 * Real.pi * p))) * ∫ x : ℝ, ‖M x‖ ^ q ∂stdGaussian := by
  intro g M
  have hp0 : 0 < p := by linarith
  have hsub : 0 < p - 1 := by linarith
  let c₁ : ℝ := 2 * Real.pi * p / √(p - 1)
  have hc₁ : 0 < c₁ := by positivity
  have h_pt := norm_mehlerOp_poly_rpow_eq hp1 hpq P
  have h_int_M : ∫ x : ℝ, ‖M x‖ ^ q ∂stdGaussian =
      c₁ * ∫ ξ : ℝ, ‖M (-c₁ * ξ)‖ ^ q * ProbabilityTheory.gaussianPDFReal 0 1 (-c₁ * ξ) := by
    rw [stdGaussian_eq, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hcomp := Measure.integral_comp_mul_left
      (fun x : ℝ => ‖M x‖ ^ q * ProbabilityTheory.gaussianPDFReal 0 1 x) (-c₁)
    rw [abs_inv, abs_neg, abs_of_pos hc₁, smul_eq_mul] at hcomp
    have hc1_simp : (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x • ‖M x‖ ^ q) =
        fun x : ℝ => ‖M x‖ ^ q * ProbabilityTheory.gaussianPDFReal 0 1 x := by
      ext x; rw [smul_eq_mul, mul_comm]
    rw [hc1_simp]
    calc ∫ x : ℝ, ‖M x‖ ^ q * ProbabilityTheory.gaussianPDFReal 0 1 x
      _ = c₁ * (c₁⁻¹ * ∫ x : ℝ, ‖M x‖ ^ q * ProbabilityTheory.gaussianPDFReal 0 1 x) := by
          field_simp [hc₁.ne']
      _ = c₁ * ∫ ξ : ℝ, ‖M (-c₁ * ξ)‖ ^ q * ProbabilityTheory.gaussianPDFReal 0 1 (-c₁ * ξ) := by
          rw [← hcomp]
  have h1 : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  have h2 : (p * (2 * Real.pi)) ^ (q / 2 : ℝ) * ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q = 1 := by
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    have : q / 2 + -(1 / 2 : ℝ) * q = 0 := by ring
    rw [this, Real.rpow_zero]
  have h3 : (√(p - 1) / (2 * Real.pi * p)) * c₁ = 1 := by
    dsimp only [c₁]
    field_simp [hsub.ne', (Real.sqrt_pos.2 hsub).ne', hp0.ne', Real.pi_ne_zero]
  have h_pt' : (fun ξ : ℝ => ‖M (-c₁ * ξ)‖ ^ q * ProbabilityTheory.gaussianPDFReal 0 1 (-c₁ * ξ)) =
      fun ξ : ℝ => ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        ‖𝓕 g ξ‖ ^ q := funext h_pt
  rw [h_pt', integral_const_mul] at h_int_M
  let C : ℝ := (2 * Real.pi) ^ (1 / 2 : ℝ) * (p * (2 * Real.pi)) ^ (q / 2 : ℝ) *
    (√(p - 1) / (2 * Real.pi * p))
  let D : ℝ := ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hconst_inv : C * (c₁ * D) = 1 := by
    calc C * (c₁ * D) =
        ((2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ))) *
          ((p * (2 * Real.pi)) ^ (q / 2 : ℝ) * ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q) *
          ((√(p - 1) / (2 * Real.pi * p)) * c₁) := by dsimp only [C, D]; ring
    _ = 1 := by rw [h1, h2, h3, one_mul, one_mul]
  calc ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ q
    _ = 1 * ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ q := (one_mul _).symm
    _ = (C * (c₁ * D)) * ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ q := by rw [hconst_inv]
    _ = C * (c₁ * (D * ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ q)) := by ring
    _ = C * ∫ x : ℝ, ‖M x‖ ^ q ∂stdGaussian := by rw [← h_int_M]

private lemma eLpNorm_fourier_poly_gaussian_eq {p q : ℝ} (hp1 : 1 < p)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    let g : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    eLpNorm (𝓕 g) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (((2 * Real.pi) ^ (1 / 2 : ℝ) * (p * (2 * Real.pi)) ^ (q / 2 : ℝ) *
          (√(p - 1) / (2 * Real.pi * p))) ^ q⁻¹) *
        eLpNorm (mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)))
          (ENNReal.ofReal q) stdGaussian := by
  intro g
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  have hM_mem := memLp_mehlerOp_poly hp1 hpq P
  have hF_meas : Measurable (𝓕 g) := by
    have hg_int : Integrable g volume :=
      memLp_one_iff_integrable.1 (by
        dsimp only [g]
        simpa only [ENNReal.ofReal_one] using memLp_poly_gaussian_volume hp0 one_pos P)
    exact (continuous_fourier_of_integrable hg_int).measurable
  have hF_mem : MemLp (𝓕 g) (ENNReal.ofReal q) volume :=
    memLp_of_integrable_norm_rpow hq0 hF_meas.aestronglyMeasurable
      (integrable_fourier_poly_gaussian_rpow hp1 hpq P)
  rw [hF_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top,
    hM_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [integral_mehlerOp_poly_scale hp1 hpq P,
    Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity)]

private lemma eLpNorm_fourier_poly_gaussian_le {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    let g : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    eLpNorm (𝓕 g) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p) * eLpNorm g (ENNReal.ofReal p) volume := by
  intro g
  have hp0 : 0 < p := by linarith
  let cL : ℝ := ((2 * Real.pi) ^ (1 / 2 : ℝ) * (p * (2 * Real.pi)) ^ (q / 2 : ℝ) *
    (√(p - 1) / (2 * Real.pi * p))) ^ q⁻¹
  rw [eLpNorm_fourier_poly_gaussian_eq hp1 hpq P]
  calc
    ENNReal.ofReal cL *
        eLpNorm (mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)))
          (ENNReal.ofReal q) stdGaussian
      ≤ ENNReal.ofReal cL *
          eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) stdGaussian := by
        gcongr
        exact eLpNorm_mehlerOp_poly_le hp1 hp2 hpq P
    _ = ENNReal.ofReal cL *
          (ENNReal.ofReal ((2 * Real.pi) ^ (-(1 / (2 * p)))) *
            eLpNorm g (ENNReal.ofReal p) volume) := by
        rw [eLpNorm_poly_gaussian_eq_stdGaussian hp0 P,
          ← mul_assoc (ENNReal.ofReal ((2 * Real.pi) ^ (-(1 / (2 * p))))),
          ← ENNReal.ofReal_mul (by positivity)]
        have hcanc : ((2 * Real.pi) ^ (-(1 / (2 * p)))) * ((2 * Real.pi) ^ (1 / (2 * p))) = 1 := by
          rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
        rw [hcanc, ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (cL * (2 * Real.pi) ^ (-(1 / (2 * p)))) *
          eLpNorm g (ENNReal.ofReal p) volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (becknerConst p) * eLpNorm g (ENNReal.ofReal p) volume := by
        rw [rpow_scale_eq_becknerConst hp1 hpq]

private lemma pt_sub_poly_gaussian_le {p r : ℝ} (hp0 : 0 < p) (hr1 : 1 ≤ r)
    (g : ℝ → ℂ) (P_tilde : ℂ[X]) (z : ℝ) :
    let a : ℝ := √p
    let P : ℂ[X] := P_tilde.comp (Polynomial.C ((a⁻¹ : ℝ) : ℂ) * Polynomial.X)
    let φ : ℝ → ℂ := fun y => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    let h_tilde : ℝ → ℂ := fun w => g (a * w) * ↑(Real.exp (w ^ 2 / 2))
    ‖g (a * z) - φ (a * z)‖ ^ r ≤
      ‖h_tilde z - P_tilde.eval (z : ℂ)‖ ^ r * Real.exp (-z ^ 2 / 2) := by
  intro a P φ h_tilde
  have ha0 : 0 < a := Real.sqrt_pos.2 hp0
  have ha2 : a ^ 2 = p := Real.sq_sqrt hp0.le
  have hP_eval : P.eval ((a * z : ℝ) : ℂ) = P_tilde.eval (z : ℂ) := by
    dsimp only [P]
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul]
  have h_exp : -(a * z) ^ 2 / (2 * p) = -(z ^ 2 / 2) := by
    rw [mul_pow, ha2]
    field_simp [hp0.ne']
  have h_id : g (a * z) - φ (a * z) =
      (h_tilde z - P_tilde.eval (z : ℂ)) * ↑(Real.exp (-(z ^ 2 / 2))) := by
    dsimp only [φ, h_tilde]
    rw [hP_eval, h_exp, sub_mul, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one, mul_one]
  rw [h_id, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.exp_le_exp]
  have hmul : -(z ^ 2 / 2) * r = -(r * (z ^ 2 / 2)) := by ring
  rw [hmul]
  nlinarith [sq_nonneg z]

private lemma integrable_stdGaussian_mul_exp {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    {u : ℝ → ℂ} (hu : MemLp u 2 stdGaussian) :
    Integrable (fun z : ℝ => ‖u z‖ ^ r * Real.exp (-z ^ 2 / 2)) volume ∧
      ∫ z : ℝ, ‖u z‖ ^ r * Real.exp (-z ^ 2 / 2) =
        √(2 * Real.pi) * ∫ z : ℝ, ‖u z‖ ^ r ∂stdGaussian := by
  have hr0 : 0 < r := by linarith
  have hu_r : MemLp u (ENNReal.ofReal r) stdGaussian :=
    hu.mono_exponent ((ENNReal.ofReal_le_ofReal hr2).trans_eq (ENNReal.ofReal_ofNat 2))
  have hu_int : Integrable (fun z : ℝ => ‖u z‖ ^ r) stdGaussian := by
    simpa [ENNReal.toReal_ofReal hr0.le] using
      hu_r.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
  have h_eq_pdf : (fun z : ℝ => ‖u z‖ ^ r * Real.exp (-z ^ 2 / 2)) =
      fun z : ℝ => √(2 * Real.pi * 1) *
        ((ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 z)).toReal • ‖u z‖ ^ r) := by
    ext z
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z),
      ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    rw [NNReal.coe_one, sub_zero, mul_one, mul_one, smul_eq_mul,
      show √(2 * Real.pi) * ((√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) * ‖u z‖ ^ r) =
        Real.exp (-z ^ 2 / 2) * ‖u z‖ ^ r by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul],
      mul_comm]
  constructor
  · have h_smul := hu_int
    rw [stdGaussian_eq, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ProbabilityTheory.gaussianPDF_def,
      integrable_withDensity_iff_integrable_smul'
        (by simp only [ProbabilityTheory.gaussianPDFReal_def]; fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h_smul
    rw [h_eq_pdf]
    exact h_smul.const_mul _
  · rw [stdGaussian_eq, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_const_mul]
    congr 1; ext z
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    rw [NNReal.coe_one, sub_zero, mul_one, mul_one, smul_eq_mul,
      show √(2 * Real.pi) * ((√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) * ‖u z‖ ^ r) =
        Real.exp (-z ^ 2 / 2) * ‖u z‖ ^ r by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul],
      mul_comm]

private lemma integral_sub_poly_gaussian_le {p r : ℝ} (hp0 : 0 < p) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (g : ℝ → ℂ) (hg_meas : Measurable g) (P_tilde : ℂ[X])
    (h_mem2 : MemLp (fun z : ℝ => g (√p * z) * ↑(Real.exp (z ^ 2 / 2)) -
      P_tilde.eval (z : ℂ)) 2 stdGaussian) :
    let a : ℝ := √p
    let P : ℂ[X] := P_tilde.comp (Polynomial.C ((a⁻¹ : ℝ) : ℂ) * Polynomial.X)
    let φ : ℝ → ℂ := fun y => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    let h_tilde : ℝ → ℂ := fun z => g (a * z) * ↑(Real.exp (z ^ 2 / 2))
    Integrable (fun y : ℝ => ‖g y - φ y‖ ^ r) volume ∧
      ∫ y : ℝ, ‖g y - φ y‖ ^ r ≤
        √(2 * Real.pi * p) *
          ∫ z : ℝ, ‖h_tilde z - P_tilde.eval (z : ℂ)‖ ^ r ∂stdGaussian := by
  intro a P φ h_tilde
  have ha0 : 0 < a := Real.sqrt_pos.2 hp0
  obtain ⟨h_dom, h_dom_eq⟩ := integrable_stdGaussian_mul_exp hr1 hr2 h_mem2
  have h_pt := pt_sub_poly_gaussian_le hp0 hr1 g P_tilde
  have h_int_comp : Integrable (fun z : ℝ => ‖g (a * z) - φ (a * z)‖ ^ r) volume := by
    refine h_dom.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (((hg_meas.comp (measurable_const_mul a)).sub
        ((by dsimp only [φ]; fun_prop : Measurable φ).comp (measurable_const_mul a))).norm.pow_const
        r).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact h_pt z
  have h_int_vol : Integrable (fun y : ℝ => ‖g y - φ y‖ ^ r) volume :=
    (integrable_comp_mul_left_iff (fun y : ℝ => ‖g y - φ y‖ ^ r) ha0.ne').1 h_int_comp
  refine ⟨h_int_vol, ?_⟩
  have hcomp := Measure.integral_comp_mul_left (fun y : ℝ => ‖g y - φ y‖ ^ r) a
  rw [abs_inv, abs_of_pos ha0, smul_eq_mul] at hcomp
  have h1 : ∫ y : ℝ, ‖g y - φ y‖ ^ r = a * ∫ z : ℝ, ‖g (a * z) - φ (a * z)‖ ^ r := by
    calc ∫ y : ℝ, ‖g y - φ y‖ ^ r
      _ = a * (a⁻¹ * ∫ y : ℝ, ‖g y - φ y‖ ^ r) := by field_simp [ha0.ne']
      _ = a * ∫ z : ℝ, ‖g (a * z) - φ (a * z)‖ ^ r := by rw [← hcomp]
  have h_sqrt : a * √(2 * Real.pi) = √(2 * Real.pi * p) := by
    dsimp only [a]; rw [← Real.sqrt_mul hp0.le (2 * Real.pi), mul_comm p (2 * Real.pi)]
  calc ∫ y : ℝ, ‖g y - φ y‖ ^ r
    _ = a * ∫ z : ℝ, ‖g (a * z) - φ (a * z)‖ ^ r := h1
    _ ≤ a * ∫ z : ℝ, ‖h_tilde z - P_tilde.eval (z : ℂ)‖ ^ r * Real.exp (-z ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (integral_mono h_int_comp h_dom h_pt) ha0.le
    _ = (a * √(2 * Real.pi)) *
          ∫ z : ℝ, ‖h_tilde z - P_tilde.eval (z : ℂ)‖ ^ r ∂stdGaussian := by
        rw [h_dom_eq]; ring
    _ = √(2 * Real.pi * p) *
          ∫ z : ℝ, ‖h_tilde z - P_tilde.eval (z : ℂ)‖ ^ r ∂stdGaussian := by
        rw [h_sqrt]

private lemma eLpNorm_sub_poly_gaussian_le {p r : ℝ} (hp0 : 0 < p) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (g : ℝ → ℂ) (hg_meas : Measurable g) (P_tilde : ℂ[X]) :
    let a : ℝ := √p
    let P : ℂ[X] := P_tilde.comp (Polynomial.C ((a⁻¹ : ℝ) : ℂ) * Polynomial.X)
    let φ : ℝ → ℂ := fun y => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    let h_tilde : ℝ → ℂ := fun z => g (a * z) * ↑(Real.exp (z ^ 2 / 2))
    eLpNorm (g - φ) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal ((√(2 * Real.pi * p)) ^ r⁻¹) *
        eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian := by
  intro a P φ h_tilde
  have hr0 : 0 < r := by linarith
  have hdiff_meas : Measurable (g - φ) := hg_meas.sub (by dsimp only [φ]; fun_prop)
  by_cases h_inf : eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian = ∞
  · rw [h_inf]
    have hc_ne : ENNReal.ofReal ((√(2 * Real.pi * p)) ^ r⁻¹) ≠ 0 := by positivity
    rw [ENNReal.mul_top hc_ne]
    exact le_top
  · have h_mem2 : MemLp (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian := by
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
      exact lt_top_iff_ne_top.2 h_inf
    obtain ⟨h_int_vol, h_int_le⟩ :=
      integral_sub_poly_gaussian_le hp0 hr1 hr2 g hg_meas P_tilde h_mem2
    have h_mem_vol : MemLp (g - φ) (ENNReal.ofReal r) volume :=
      memLp_of_integrable_norm_rpow hr0 hdiff_meas.aestronglyMeasurable h_int_vol
    have h_memr := h_mem2.mono_exponent
      ((ENNReal.ofReal_le_ofReal hr2).trans_eq (ENNReal.ofReal_ofNat 2))
    rw [h_mem_vol.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hr0).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le]
    calc
      ENNReal.ofReal ((∫ y : ℝ, ‖g y - φ y‖ ^ r) ^ r⁻¹)
        ≤ ENNReal.ofReal ((√(2 * Real.pi * p) *
            ∫ z : ℝ, ‖h_tilde z - P_tilde.eval (z : ℂ)‖ ^ r ∂stdGaussian) ^ r⁻¹) := by
          gcongr
      _ = ENNReal.ofReal ((√(2 * Real.pi * p)) ^ r⁻¹) *
            eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ))
              (ENNReal.ofReal r) stdGaussian := by
          rw [Real.mul_rpow (Real.sqrt_nonneg _) (integral_nonneg fun _ => by positivity),
            ENNReal.ofReal_mul (by positivity),
            h_memr.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hr0).ne'
              ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le]; rfl
      _ ≤ ENNReal.ofReal ((√(2 * Real.pi * p)) ^ r⁻¹) *
            eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian := by
          gcongr
          exact eLpNorm_le_eLpNorm_of_exponent_le
            ((ENNReal.ofReal_le_ofReal hr2).trans_eq (ENNReal.ofReal_ofNat 2))

private lemma memLp_scale_inv_gaussian_of_bdd_supp {p R : ℝ} (hp0 : 0 < p) (hR : 0 < R)
    (g : ℝ → ℂ) (hg_meas : Measurable g) (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ R)
    (hg_supp : ∀ y : ℝ, R < |y| → g y = 0) :
    MemLp (fun z : ℝ => g (√p * z) * ↑(Real.exp (z ^ 2 / 2))) 2 stdGaussian := by
  let a : ℝ := √p
  have ha0 : 0 < a := Real.sqrt_pos.2 hp0
  let B : ℝ := R * Real.exp ((R / a) ^ 2 / 2)
  refine MemLp.of_bound
    ((hg_meas.comp (measurable_const_mul a)).mul (by fun_prop)).aestronglyMeasurable B
    (Eventually.of_forall fun z => ?_)
  by_cases hz : |a * z| ≤ R
  · have hz' : |z| ≤ R / a := by
      rw [abs_mul, abs_of_pos ha0] at hz
      exact (le_div_iff₀' ha0).2 hz
    have hsq : z ^ 2 ≤ (R / a) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz' 2
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (hg_bd _) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hR.le
  · have h0 : g (a * z) = 0 := hg_supp (a * z) (lt_of_not_ge hz)
    rw [show √p = a from rfl, h0, zero_mul, norm_zero]
    positivity

private lemma exists_poly_gaussian_approx_of_bdd_supp {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) (g : ℝ → ℂ) (hg_meas : Measurable g)
    (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ R) (hg_supp : ∀ y : ℝ, R < |y| → g y = 0) :
    ∃ P : ℂ[X],
      let φ : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
      eLpNorm (g - φ) 1 volume < ENNReal.ofReal ε ∧
        eLpNorm (g - φ) (ENNReal.ofReal p) volume < ENNReal.ofReal ε := by
  have hp0 : 0 < p := by linarith
  let a : ℝ := √p
  let h_tilde : ℝ → ℂ := fun z => g (a * z) * ↑(Real.exp (z ^ 2 / 2))
  have hB_mem : MemLp h_tilde 2 stdGaussian :=
    memLp_scale_inv_gaussian_of_bdd_supp hp0 hR g hg_meas hg_bd hg_supp
  let c1 : ℝ := (√(2 * Real.pi * p)) ^ (1 : ℝ)⁻¹
  let cp : ℝ := (√(2 * Real.pi * p)) ^ p⁻¹
  let Cmax : ℝ := max c1 cp
  have hc1 : 0 < c1 := Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by positivity)) _
  have hCmax : 0 < Cmax := lt_of_lt_of_le hc1 (le_max_left _ _)
  let δ : ℝ := ε / (2 * Cmax)
  have hδ : 0 < δ := by positivity
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  obtain ⟨P_tilde, hP_tilde⟩ := exists_polyToLpLM_dist_lt (p := 2) (by norm_num) le_rfl
    ((hB_mem.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)).toLp h_tilde) δ hδ
  have hP_eLp : eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian <
      ENNReal.ofReal δ := by
    have hae : ⇑((hB_mem.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)).toLp h_tilde -
        polyToLpLM 2 (by norm_num) P_tilde) =ᵐ[stdGaussian]
        h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ) := by
      filter_upwards [Lp.coeFn_sub _ (polyToLpLM 2 (by norm_num) P_tilde),
        MemLp.coeFn_toLp (hB_mem.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)),
        coeFn_polyToLpLM (p := 2) (by norm_num) P_tilde] with z h1 h2 h3
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3]
    rw [Lp.norm_def] at hP_tilde
    have hP_eLp' : eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ))
        (ENNReal.ofReal 2) stdGaussian < ENNReal.ofReal δ := by
      rw [← eLpNorm_congr_ae hae]
      exact (ENNReal.lt_ofReal_iff_toReal_lt (Lp.eLpNorm_lt_top _).ne).2 hP_tilde
    rwa [ENNReal.ofReal_ofNat 2] at hP_eLp'
  refine ⟨P_tilde.comp (Polynomial.C ((a⁻¹ : ℝ) : ℂ) * Polynomial.X), ?_, ?_⟩
  · have h1 := eLpNorm_sub_poly_gaussian_le hp0 le_rfl (by norm_num : (1 : ℝ) ≤ 2)
      g hg_meas P_tilde
    rw [ENNReal.ofReal_one] at h1
    calc eLpNorm _ 1 volume
      _ ≤ ENNReal.ofReal c1 *
            eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian := h1
      _ ≤ ENNReal.ofReal Cmax *
            eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian := by
          gcongr; exact le_max_left _ _
      _ < ENNReal.ofReal Cmax * ENNReal.ofReal δ :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hCmax).ne' ENNReal.ofReal_ne_top hP_eLp
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul hCmax.le]
          congr 1; dsimp only [δ]; field_simp [hCmax.ne']
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)
  · have hp_e := eLpNorm_sub_poly_gaussian_le hp0 hp1.le hp2 g hg_meas P_tilde
    calc eLpNorm _ (ENNReal.ofReal p) volume
      _ ≤ ENNReal.ofReal cp *
            eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian := hp_e
      _ ≤ ENNReal.ofReal Cmax *
            eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian := by
          gcongr; exact le_max_right _ _
      _ < ENNReal.ofReal Cmax * ENNReal.ofReal δ :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hCmax).ne' ENNReal.ofReal_ne_top hP_eLp
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul hCmax.le]
          congr 1; dsimp only [δ]; field_simp [hCmax.ne']
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)

private lemma tendsto_trunc_pt (f : ℝ → ℂ) (y : ℝ) :
    let fn : ℕ → ℝ → ℂ := fun n z => if |z| ≤ (n + 1 : ℝ) ∧ ‖f z‖ ≤ (n + 1 : ℝ) then f z else 0
    Tendsto (fun n : ℕ => f y - fn n y) atTop (𝓝 0) ∧ ∀ n : ℕ, ‖f y - fn n y‖ ≤ ‖f y‖ := by
  intro fn
  refine ⟨?_, fun n => by dsimp only [fn]; split_ifs <;> simp⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max |y| ‖f y‖)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
  have hy1 : |y| ≤ (n + 1 : ℝ) :=
    (le_max_left _ _).trans (hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hn))
  have hy2 : ‖f y‖ ≤ (n + 1 : ℝ) :=
    (le_max_right _ _).trans (hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hn))
  simp [fn, hy1, hy2]

private lemma tendsto_eLpNorm_trunc {p : ℝ} (hp1 : 1 < p) {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf1 : Integrable f volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    let fn : ℕ → ℝ → ℂ := fun n y => if |y| ≤ (n + 1 : ℝ) ∧ ‖f y‖ ≤ (n + 1 : ℝ) then f y else 0
    Tendsto (fun n => eLpNorm (f - fn n) 1 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (f - fn n) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  intro fn
  have hp0 : 0 < p := by linarith
  have hfn_meas (n : ℕ) : Measurable (fn n) := by
    have hs : MeasurableSet {y : ℝ | |y| ≤ (n + 1 : ℝ) ∧ ‖f y‖ ≤ (n + 1 : ℝ)} :=
      (measurableSet_le continuous_abs.measurable measurable_const).inter
        (measurableSet_le hf_meas.norm measurable_const)
    exact hf_meas.ite hs measurable_const
  have hpt (y : ℝ) := (tendsto_trunc_pt f y).1
  have hbd (n : ℕ) (y : ℝ) : ‖f y - fn n y‖ ≤ ‖f y‖ := (tendsto_trunc_pt f y).2 n
  have h1 : Tendsto (fun n => ∫ y : ℝ, ‖f y - fn n y‖) atTop (𝓝 0) :=
    (tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
      (fun n => (hf_meas.sub (hfn_meas n)).norm.aestronglyMeasurable) hf1.norm
      (fun n => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd n y)
      (Eventually.of_forall fun y => by simpa using (hpt y).norm)).trans (by simp)
  have hp_int : Integrable (fun y : ℝ => ‖f y‖ ^ p) volume := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hfp.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  have hp_t : Tendsto (fun n => ∫ y : ℝ, ‖f y - fn n y‖ ^ p) atTop (𝓝 0) :=
    (tendsto_integral_of_dominated_convergence (fun y => ‖f y‖ ^ p)
      (fun n => ((hf_meas.sub (hfn_meas n)).norm.pow_const p).aestronglyMeasurable) hp_int
      (fun n => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hbd n y) hp0.le)
      (Eventually.of_forall fun y => by
        simpa [Real.zero_rpow hp0.ne'] using (hpt y).norm.rpow_const (Or.inr hp0.le))).trans
      (by simp)
  refine ⟨?_, ?_⟩
  · have hEq1 : (fun n => eLpNorm (f - fn n) 1 volume) =
        fun n => ENNReal.ofReal (∫ y : ℝ, ‖f y - fn n y‖) := by
      ext n
      have hmem1 : MemLp (f - fn n) 1 volume := memLp_one_iff_integrable.2
        (hf1.mono (hf_meas.sub (hfn_meas n)).aestronglyMeasurable (Eventually.of_forall (hbd n)))
      simpa using hmem1.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
    rw [hEq1, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  · have hEqp : (fun n => eLpNorm (f - fn n) (ENNReal.ofReal p) volume) =
        fun n => ENNReal.ofReal ((∫ y : ℝ, ‖f y - fn n y‖ ^ p) ^ p⁻¹) := by
      ext n
      have hmemp : MemLp (f - fn n) (ENNReal.ofReal p) volume :=
        hfp.mono (hf_meas.sub (hfn_meas n)).aestronglyMeasurable (Eventually.of_forall (hbd n))
      rw [hmemp.eLpNorm_eq_integral_rpow_norm
          (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le]
      rfl
    rw [hEqp, ← ENNReal.ofReal_zero]
    have hpt_rpow : Tendsto (fun n => (∫ y : ℝ, ‖f y - fn n y‖ ^ p) ^ p⁻¹) atTop (𝓝 0) := by
      simpa [Real.zero_rpow (inv_pos.2 hp0).ne'] using
        hp_t.rpow_const (Or.inr (inv_pos.2 hp0).le)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpt_rpow

private lemma exists_poly_gaussian_approx_trunc {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {f₀ : ℝ → ℂ} (hf0_meas : Measurable f₀) (n : ℕ) :
    let fn : ℝ → ℂ := fun y => if |y| ≤ (n + 1 : ℝ) ∧ ‖f₀ y‖ ≤ (n + 1 : ℝ) then f₀ y else 0
    ∃ P : ℂ[X],
      let φ : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
      eLpNorm (fn - φ) 1 volume < ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ∧
        eLpNorm (fn - φ) (ENNReal.ofReal p) volume < ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
  intro fn
  have hfn_meas : Measurable fn := by
    have hs : MeasurableSet {y : ℝ | |y| ≤ (n + 1 : ℝ) ∧ ‖f₀ y‖ ≤ (n + 1 : ℝ)} :=
      (measurableSet_le continuous_abs.measurable measurable_const).inter
        (measurableSet_le hf0_meas.norm measurable_const)
    exact hf0_meas.ite hs measurable_const
  simpa only [one_div] using
    exists_poly_gaussian_approx_of_bdd_supp hp1 hp2 (n + 1 : ℝ) (1 / (n + 1 : ℝ))
      (by positivity) (by positivity) fn hfn_meas
      (fun y => by
        dsimp only [fn]; split_ifs with h
        · exact h.2
        · simp only [norm_zero]; positivity)
      (fun y hy => by
        dsimp only [fn]; rw [ite_eq_right_iff]
        exact fun h => absurd h.1 (not_le_of_gt hy))

private lemma exists_poly_gaussian_approx_one_and_p {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {f : ℝ → ℂ} (hf1 : Integrable f volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    ∃ P : ℕ → ℂ[X],
      Tendsto (fun n =>
        eLpNorm (f - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) 1 volume)
        atTop (𝓝 0) ∧
      Tendsto (fun n =>
        eLpNorm (f - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p))))
          (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let f₀ : ℝ → ℂ := hf1.aestronglyMeasurable.mk f
  have hf_ae : f =ᵐ[volume] f₀ := hf1.aestronglyMeasurable.ae_eq_mk
  have hf0_meas : Measurable f₀ := hf1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf0_1 : Integrable f₀ volume := hf1.congr hf_ae
  have hf0_p : MemLp f₀ (ENNReal.ofReal p) volume := hfp.ae_eq hf_ae
  let fn : ℕ → ℝ → ℂ := fun n y => if |y| ≤ (n + 1 : ℝ) ∧ ‖f₀ y‖ ≤ (n + 1 : ℝ) then f₀ y else 0
  choose P hP using exists_poly_gaussian_approx_trunc hp1 hp2 hf0_meas
  obtain ⟨ht1, htp⟩ := tendsto_eLpNorm_trunc hp1 hf0_meas hf0_1 hf0_p
  have h_eps : Tendsto (fun n : ℕ => ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    have h_inv : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_inv
  refine ⟨P, ?_, ?_⟩
  · have hEq (n : ℕ) :
        eLpNorm (f - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) 1 volume =
          eLpNorm (f₀ - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p))))
            1 volume :=
      eLpNorm_congr_ae (hf_ae.mono fun y hy => by simp [hy])
    simp_rw [hEq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht1.add h_eps) (Eventually.of_forall fun _ => zero_le)
      (Eventually.of_forall fun n => ?_)
    rw [show (f₀ - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) =
        (f₀ - fn n) + (fn n - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) by
      ext y; simp]
    exact (eLpNorm_add_le le_rfl).trans (add_le_add le_rfl (hP n).1.le)
  · have hEq (n : ℕ) :
        eLpNorm (f - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p))))
            (ENNReal.ofReal p) volume =
          eLpNorm (f₀ - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p))))
            (ENNReal.ofReal p) volume :=
      eLpNorm_congr_ae (hf_ae.mono fun y hy => by simp [hy])
    simp_rw [hEq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using htp.add h_eps) (Eventually.of_forall fun _ => zero_le)
      (Eventually.of_forall fun n => ?_)
    rw [show (f₀ - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) =
        (f₀ - fn n) + (fn n - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) by
      ext y; simp]
    exact (eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal hp1.le)).trans (add_le_add le_rfl (hP n).2.le)

private lemma integrable_fourier_integrand (f : ℝ → ℂ) (hf : Integrable f volume) (ξ : ℝ) :
    Integrable (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * y * ξ) * I) * f y) volume := by
  refine hf.norm.mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (by fun_prop)).mul continuous_const)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · rw [Complex.norm_mul, show (↑(-2 * Real.pi * y * ξ) * I : ℂ) =
        (((-2 * Real.pi * y * ξ : ℝ) : ℂ) * I) by rfl,
      Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma fourier_sub_apply {g h : ℝ → ℂ} (hg : Integrable g volume)
    (hh : Integrable h volume) (ξ : ℝ) :
    𝓕 g ξ - 𝓕 h ξ = 𝓕 (g - h) ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  rw [← integral_sub (integrable_fourier_integrand g hg ξ) (integrable_fourier_integrand h hh ξ)]
  congr 1; ext y; simp [mul_sub]

private lemma tendsto_fourier_of_tendsto_L1 {p : ℝ} (hp0 : 0 < p) {f : ℝ → ℂ}
    (hf : Integrable f volume) (P : ℕ → ℂ[X])
    (ht1 : Tendsto (fun n =>
      eLpNorm (f - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) 1 volume)
      atTop (𝓝 0)) (ξ : ℝ) :
    Tendsto (fun n =>
      𝓕 (fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) ξ)
      atTop (𝓝 (𝓕 f ξ)) := by
  let φ : ℕ → ℝ → ℂ := fun (n : ℕ) (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
  have hφ1 (n : ℕ) : Integrable (φ n) volume :=
    memLp_one_iff_integrable.1 (by
      dsimp only [φ]
      simpa only [ENNReal.ofReal_one] using memLp_poly_gaussian_volume hp0 one_pos (P n))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht1_r : Tendsto (fun n => (eLpNorm (f - φ n) 1 volume).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht1_r
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun n => ?_)
  change ‖𝓕 (φ n) ξ - 𝓕 f ξ‖ ≤ (eLpNorm (f - φ n) 1 volume).toReal
  rw [fourier_sub_apply (hφ1 n) hf ξ]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  have hmem1 : MemLp (f - φ n) 1 volume := memLp_one_iff_integrable.2 (hf.sub (hφ1 n))
  have h_eq : ∫ y : ℝ, ‖(φ n - f) y‖ = ∫ y : ℝ, ‖(f - φ n) y‖ := by
    congr 1; ext y; simp [norm_sub_rev]
  rw [h_eq, show (eLpNorm (f - φ n) 1 volume).toReal = ∫ y : ℝ, ‖(f - φ n) y‖ from by
    rw [hmem1.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
    simp [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]]

private lemma tendsto_eLpNorm_of_sub_tendsto {p : ℝ} (hp1 : 1 ≤ p) {f : ℝ → ℂ} (φ : ℕ → ℝ → ℂ)
    (htp : Tendsto (fun n => eLpNorm (f - φ n) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (φ n) (ENNReal.ofReal p) volume) atTop
      (𝓝 (eLpNorm f (ENNReal.ofReal p) volume)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n =>
      eLpNorm f (ENNReal.ofReal p) volume - eLpNorm (f - φ n) (ENNReal.ofReal p) volume)
    (h := fun n =>
      eLpNorm f (ENNReal.ofReal p) volume + eLpNorm (f - φ n) (ENNReal.ofReal p) volume)
    ?_ ?_ (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds htp (Or.inr ENNReal.zero_ne_top)
  · simpa using tendsto_const_nhds.add htp
  · have htri : eLpNorm f (ENNReal.ofReal p) volume ≤
        eLpNorm (f - φ n) (ENNReal.ofReal p) volume +
          eLpNorm (φ n) (ENNReal.ofReal p) volume := by
      conv_lhs => rw [show f = (f - φ n) + φ n by ext y; simp]
      exact eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1)
    exact tsub_le_iff_right.2 (by rwa [add_comm] at htri)
  · conv_lhs => rw [show φ n = f + -(f - φ n) by ext y; simp]
    exact (eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal hp1)).trans_eq (by rw [eLpNorm_neg])

/-- **Babenko-Beckner Sharp Hausdorff-Young Inequality (1D)** ([Beckner1975], Theorem 1,
eqs. `[3]`-`[4]`): for `1 < p ≤ 2` with Hölder conjugate `q` and integrable `f : ℝ → ℂ`,
`‖𝓕 f‖_{L^q(ℝ)} ≤ ((p^(1/p)) / (q^(1/q)))^(1/2) * ‖f‖_{L^p(ℝ)}`. -/
theorem eLpNorm_fourier_real_le_beckner {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) {f : ℝ → ℂ} (hf : Integrable f volume) :
    eLpNorm (𝓕 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  by_cases h_inf : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · rw [h_inf, ENNReal.mul_top (ENNReal.ofReal_pos.2 (becknerConst_pos hp1)).ne']
    exact le_top
  · have hfp : MemLp f (ENNReal.ofReal p) volume :=
      (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hp0).ne').2 (lt_top_iff_ne_top.2 h_inf)
    obtain ⟨P, ht1, htp⟩ := exists_poly_gaussian_approx_one_and_p hp1 hp2 hf hfp
    let φ : ℕ → ℝ → ℂ := fun (n : ℕ) (y : ℝ) =>
      (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    have hφ1 (n : ℕ) : Integrable (φ n) volume :=
      memLp_one_iff_integrable.1 (by
        dsimp only [φ]
        simpa only [ENNReal.ofReal_one] using memLp_poly_gaussian_volume hp0 one_pos (P n))
    have hq_pos : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
    have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    have h_eLp_lim := tendsto_eLpNorm_of_sub_tendsto hp1.le φ htp
    have h_pt_enorm (ξ : ℝ) :
        Tendsto (fun n => ‖𝓕 (φ n) ξ‖ₑ ^ q) atTop (𝓝 (‖𝓕 f ξ‖ₑ ^ q)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp
        (continuous_eNorm.continuousAt.tendsto.comp
          (tendsto_fourier_of_tendsto_L1 hp0 hf P ht1 ξ))
    have h_fatou : ∫⁻ ξ : ℝ, ‖𝓕 f ξ‖ₑ ^ q ∂volume ≤
        (ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume) ^ q := by
      calc ∫⁻ ξ : ℝ, ‖𝓕 f ξ‖ₑ ^ q ∂volume
        _ = ∫⁻ ξ : ℝ, Filter.liminf (fun n => ‖𝓕 (φ n) ξ‖ₑ ^ q) atTop ∂volume := by
            simp_rw [fun ξ => (h_pt_enorm ξ).liminf_eq]
        _ ≤ Filter.liminf (fun n => ∫⁻ ξ : ℝ, ‖𝓕 (φ n) ξ‖ₑ ^ q ∂volume) atTop :=
            lintegral_liminf_le' fun n =>
              ((continuous_fourier_of_integrable (hφ1 n)).measurable.eNorm.pow_const
                q).aemeasurable
        _ ≤ Filter.liminf (fun n =>
              (ENNReal.ofReal (becknerConst p) * eLpNorm (φ n) (ENNReal.ofReal p) volume) ^ q)
              atTop := by
            refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_)
            have h_lhs : (eLpNorm (𝓕 (φ n)) (ENNReal.ofReal q) volume) ^ q =
                ∫⁻ ξ : ℝ, ‖𝓕 (φ n) ξ‖ₑ ^ q ∂volume := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_pos hq_top
                  (continuous_fourier_of_integrable (hφ1 n)).aestronglyMeasurable,
                ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
                ENNReal.rpow_one]
            rw [← h_lhs]
            exact ENNReal.rpow_le_rpow (eLpNorm_fourier_poly_gaussian_le hp1 hp2 hpq (P n)) hq0.le
        _ = (ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume) ^ q :=
            Tendsto.liminf_eq ((ENNReal.continuous_rpow_const.tendsto _).comp
              (ENNReal.Tendsto.const_mul h_eLp_lim (Or.inr ENNReal.ofReal_ne_top)))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_pos hq_top
        (continuous_fourier_of_integrable hf).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    calc (∫⁻ ξ : ℝ, ‖𝓕 f ξ‖ₑ ^ q ∂volume) ^ (1 / q)
      _ ≤ ((ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume) ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow h_fatou (by positivity)
      _ = ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end OneDimBabenkoBeckner

section HigherDimBabenkoBeckner

/-- The `n`-dimensional Fourier integral operator on `Fin n → ℝ`. -/
noncomputable def fourierPiOp (n : ℕ) (f : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  kernelOp volume
    (fun η x : Fin n → ℝ => ∏ i : Fin n, Complex.exp (↑(-2 * Real.pi * x i * η i) * I)) f ξ

private lemma eLpNorm_fourierPiOp_zero {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (f : (Fin 0 → ℝ) → ℂ) :
    eLpNorm (fourierPiOp 0 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ 0) * eLpNorm f (ENNReal.ofReal p) volume := by
  rw [pow_zero, ENNReal.ofReal_one, one_mul]
  have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
    rw [volume_pi, Measure.pi_of_empty]
    congr 1; exact Subsingleton.elim _ _
  have h_dirac_ne : (Measure.dirac (0 : Fin 0 → ℝ)) ≠ 0 := by
    intro h
    have := congrArg (fun μ : Measure (Fin 0 → ℝ) => μ Set.univ) h
    simp at this
  have h_op (ξ : Fin 0 → ℝ) : fourierPiOp 0 f ξ = f 0 := by
    simp only [fourierPiOp, kernelOp_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul, hvol,
      integral_dirac]
  have h_f : f = fun _ : Fin 0 → ℝ => f 0 := funext fun x => by rw [Subsingleton.elim x 0]
  have h_lhs : fourierPiOp 0 f = fun _ : Fin 0 → ℝ => f 0 := funext h_op
  rw [h_lhs]
  conv_rhs => rw [h_f]
  have hdirac_p : eLpNorm (fun _ : Fin 0 → ℝ => f 0) (ENNReal.ofReal p) volume = ‖f 0‖ₑ := by
    rw [hvol, eLpNorm_const (f 0) (ENNReal.ofReal_pos.2 hp0).ne' h_dirac_ne,
      measure_univ, ENNReal.one_rpow, mul_one]
  have hdirac_q : eLpNorm (fun _ : Fin 0 → ℝ => f 0) (ENNReal.ofReal q) volume = ‖f 0‖ₑ := by
    rw [hvol, eLpNorm_const (f 0) (ENNReal.ofReal_pos.2 hq0).ne' h_dirac_ne,
      measure_univ, ENNReal.one_rpow, mul_one]
  rw [hdirac_p, hdirac_q]

private lemma integrable_fourier_prod {n : ℕ}
    {g : ℝ × (Fin n → ℝ) → ℂ} (hg : Integrable g (volume.prod volume)) :
    let K₁ : ℝ → ℝ → ℂ := fun ξ₁ y₁ => Complex.exp (↑(-2 * Real.pi * y₁ * ξ₁) * I)
    let K₂ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ :=
      fun ξ₂ y₂ => ∏ j : Fin n, Complex.exp (↑(-2 * Real.pi * y₂ j * ξ₂ j) * I)
    (∀ᵐ η : ℝ × (Fin n → ℝ) ∂volume.prod volume,
      Integrable (fun z : ℝ × (Fin n → ℝ) => K₁ η.1 z.1 * K₂ η.2 z.2 * g z) (volume.prod volume)) ∧
    (∀ᵐ ξ₂ : Fin n → ℝ ∂volume,
      Integrable (fun y₁ : ℝ => kernelOp volume K₂ (fun y₂ => g (y₁, y₂)) ξ₂) volume) ∧
    (∀ᵐ y₁ : ℝ ∂volume, Integrable (fun y₂ : Fin n → ℝ => g (y₁, y₂)) volume) := by
  intro K₁ K₂
  have hK₁_norm (ξ₁ y₁ : ℝ) : ‖K₁ ξ₁ y₁‖ = 1 := by
    dsimp only [K₁]
    rw [show (↑(-2 * Real.pi * y₁ * ξ₁) * I : ℂ) = (((-2 * Real.pi * y₁ * ξ₁ : ℝ) : ℂ) * I) by rfl,
      Complex.norm_exp_ofReal_mul_I]
  have hK₂_norm (ξ₂ y₂ : Fin n → ℝ) : ‖K₂ ξ₂ y₂‖ = 1 := by
    dsimp only [K₂]
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => by
      rw [show (↑(-2 * Real.pi * y₂ j * ξ₂ j) * I : ℂ) =
          (((-2 * Real.pi * y₂ j * ξ₂ j : ℝ) : ℂ) * I) by rfl,
        Complex.norm_exp_ofReal_mul_I]
  refine ⟨Eventually.of_forall fun η => ?_, ?_, hg.prod_right_ae⟩
  · refine hg.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((by fun_prop : Continuous fun z : ℝ × (Fin n → ℝ) =>
        K₁ η.1 z.1 * K₂ η.2 z.2).aestronglyMeasurable).mul hg.aestronglyMeasurable
    · rw [Complex.norm_mul, Complex.norm_mul, hK₁_norm, hK₂_norm, one_mul, one_mul]
  · refine Eventually.of_forall fun ξ₂ => ?_
    have hint_norm : Integrable (fun y₁ : ℝ => ∫ y₂ : Fin n → ℝ, ‖g (y₁, y₂)‖) volume :=
      hg.norm.integral_prod_left
    have hmeas_k : AEStronglyMeasurable
        (fun y₁ : ℝ => kernelOp volume K₂ (fun y₂ => g (y₁, y₂)) ξ₂) volume := by
      simp_rw [kernelOp_apply]
      refine AEStronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × (Fin n → ℝ) => K₂ ξ₂ p.2 * g p) ?_
      exact ((by fun_prop : Continuous fun p : ℝ × (Fin n → ℝ) =>
        K₂ ξ₂ p.2).aestronglyMeasurable).mul hg.aestronglyMeasurable
    refine hint_norm.mono' hmeas_k ?_
    filter_upwards [hg.prod_right_ae] with y₁ _
    rw [kernelOp_apply]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1; ext y₂
    rw [Complex.norm_mul, hK₂_norm, one_mul]

private lemma fourierPiOp_succ_comp_piFinSuccAbove (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℂ) :
    let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let K₁ : ℝ → ℝ → ℂ := fun ξ₁ y₁ => Complex.exp (↑(-2 * Real.pi * y₁ * ξ₁) * I)
    let K₂ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ :=
      fun ξ₂ y₂ => ∏ j : Fin n, Complex.exp (↑(-2 * Real.pi * y₂ j * ξ₂ j) * I)
    (fourierPiOp (n + 1) f) ∘ e₀.symm =
      kernelOp (volume.prod volume) (fun y x => K₁ y.1 x.1 * K₂ y.2 x.2) (f ∘ e₀.symm) := by
  intro e₀ K₁ K₂
  have hmp : MeasurePreserving e₀ volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  ext ⟨ξ₁, ξ₂⟩
  simp only [Function.comp_apply, fourierPiOp, kernelOp_apply]
  rw [← Measure.volume_eq_prod, ← hmp.symm.integral_comp']
  congr 1; ext ⟨y₁, y₂⟩
  have hy0 : e₀.symm (y₁, y₂) 0 = y₁ := by
    simp [e₀]
  have hy_s (j : Fin n) : e₀.symm (y₁, y₂) j.succ = y₂ j := by
    simp [e₀]
  have hξ0 : e₀.symm (ξ₁, ξ₂) 0 = ξ₁ := by
    simp [e₀]
  have hξ_s (j : Fin n) : e₀.symm (ξ₁, ξ₂) j.succ = ξ₂ j := by
    simp [e₀]
  rw [Fin.prod_univ_succ]
  dsimp only [K₁, K₂]
  rw [hy0, hξ0]
  congr 1

private lemma eLpNorm_fourierPiOp_succ {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (n : ℕ)
    (ih : ∀ f : (Fin n → ℝ) → ℂ, Integrable f volume →
      eLpNorm (fourierPiOp n f) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (becknerConst p ^ n) * eLpNorm f (ENNReal.ofReal p) volume)
    (f : (Fin (n + 1) → ℝ) → ℂ) (hf : Integrable f volume) :
    eLpNorm (fourierPiOp (n + 1) f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ (n + 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp_le_q : p ≤ q := hp2.trans (by
    have hinv := hpq.inv_add_inv_eq_one
    have hq0 : 0 < q := by linarith [hpq.symm.lt]
    by_contra hlt
    push Not at hlt
    have hp_inv : 1 / 2 ≤ p⁻¹ := by rw [one_div]; exact inv_anti₀ hp0 hp2
    have hq_inv : 1 / 2 < q⁻¹ := by rw [one_div]; exact inv_strictAnti₀ hq0 hlt
    linarith)
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e₀ volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let K₁ : ℝ → ℝ → ℂ := fun ξ₁ y₁ => Complex.exp (↑(-2 * Real.pi * y₁ * ξ₁) * I)
  let K₂ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ :=
    fun ξ₂ y₂ => ∏ j : Fin n, Complex.exp (↑(-2 * Real.pi * y₂ j * ξ₂ j) * I)
  have hf_comp : Integrable (f ∘ e₀.symm) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hmp.symm.integrable_comp_of_integrable hf
  obtain ⟨hFubini, hInt₁, hInt₂⟩ := integrable_fourier_prod hf_comp
  have hprod := eLpNorm_kernelOp_prod_le hp0 hp_le_q
    (C₁ := ENNReal.ofReal (becknerConst p)) (C₂ := ENNReal.ofReal (becknerConst p ^ n))
    (by fun_prop : Continuous (Function.uncurry K₁)).aestronglyMeasurable
    (by fun_prop : Continuous (Function.uncurry K₂)).aestronglyMeasurable
    (fun g₁ hg₁ => by
      have hEq : kernelOp volume K₁ g₁ = 𝓕 g₁ := by
        ext ξ₁; simp [kernelOp_apply, K₁, Real.fourier_real_eq_integral_exp_smul]
      rw [hEq]
      exact eLpNorm_fourier_real_le_beckner hp1 hp2 hpq hg₁)
    (fun g₂ hg₂ => by
      change eLpNorm (fourierPiOp n g₂) (ENNReal.ofReal q) volume ≤ _
      exact ih g₂ hg₂)
    hf_comp.aestronglyMeasurable hFubini hInt₁ hInt₂
  have h_op_comp := fourierPiOp_succ_comp_piFinSuccAbove n f
  have h_lhs_meas : AEStronglyMeasurable (fourierPiOp (n + 1) f) volume := by
    rw [← hmp.symm.aestronglyMeasurable_comp_iff e₀.symm.measurableEmbedding, h_op_comp]
    change AEStronglyMeasurable (fun x =>
      kernelOp (volume.prod volume) (fun (y x : ℝ × (Fin n → ℝ)) => K₁ y.1 x.1 * K₂ y.2 x.2)
        (f ∘ e₀.symm) x) _
    simp_rw [kernelOp_apply]
    exact AEStronglyMeasurable.integral_prod_right'
      (f := fun p : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) =>
        K₁ p.1.1 p.2.1 * K₂ p.1.2 p.2.2 * (f ∘ e₀.symm) p.2)
      ((by fun_prop : Continuous fun p : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) =>
        K₁ p.1.1 p.2.1 * K₂ p.1.2 p.2.2).aestronglyMeasurable.mul
        (hf_comp.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd :
            QuasiMeasurePreserving Prod.snd
              ((volume.prod volume).prod (volume.prod volume)) (volume.prod volume))))
  rw [← eLpNorm_comp_measurePreserving h_lhs_meas hmp.symm, h_op_comp,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp.symm]
  rw [← Measure.volume_eq_prod] at hprod
  refine hprod.trans_eq ?_
  rw [← ENNReal.ofReal_mul (becknerConst_nonneg p), pow_succ']

/-- **Babenko-Beckner Inequality on `Fin n → ℝ`** ([Beckner1975], Theorem 1): proved by induction
on `n` via `eLpNorm_kernelOp_prod_le` (Beckner's Lemma 2). -/
theorem eLpNorm_fourierPiOp_le {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (n : ℕ) (f : (Fin n → ℝ) → ℂ) (hf : Integrable f volume) :
    eLpNorm (fourierPiOp n f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ n) * eLpNorm f (ENNReal.ofReal p) volume := by
  induction n with
  | zero => exact eLpNorm_fourierPiOp_zero (by linarith) (by linarith [hpq.symm.lt]) f
  | succ n ih => exact eLpNorm_fourierPiOp_succ hp1 hp2 hpq n ih f hf

private lemma fourier_euclidean_eq_fourierPiOp (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (w : EuclideanSpace ℝ (Fin n)) :
    𝓕 f w = fourierPiOp n (f ∘ WithLp.toLp 2) (WithLp.ofLp w) := by
  have hmp_to : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [Real.fourier_eq', fourierPiOp, kernelOp_apply,
    ← hmp_to.integral_comp' (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (g := fun y : EuclideanSpace ℝ (Fin n) =>
        Complex.exp (↑(-2 * Real.pi * inner ℝ y w) * I) • f y)]
  congr 1; ext y
  have hy : (MeasurableEquiv.toLp 2 (Fin n → ℝ)) y = WithLp.toLp 2 y := rfl
  rw [hy, smul_eq_mul, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsum : (↑(-2 * Real.pi * ∑ i : Fin n, w.ofLp i * y i) * I : ℂ) =
      ∑ i : Fin n, (↑(-2 * Real.pi * y i * w.ofLp i) * I : ℂ) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Complex.exp_sum]
  rfl

/-- **Babenko-Beckner Sharp Hausdorff-Young Inequality on `EuclideanSpace ℝ (Fin n)`**
([Beckner1975], Theorem 1). -/
theorem eLpNorm_fourier_euclidean_le_beckner {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : Integrable f volume) :
    eLpNorm (𝓕 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ n) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hmp_to := PiLp.volume_preserving_toLp (Fin n)
  have hmp_of := PiLp.volume_preserving_ofLp (Fin n)
  have hf_pi : Integrable (f ∘ WithLp.toLp 2) volume :=
    hmp_to.integrable_comp_of_integrable hf
  have hF_eq : 𝓕 f = (fourierPiOp n (f ∘ WithLp.toLp 2)) ∘ WithLp.ofLp :=
    funext (fourier_euclidean_eq_fourierPiOp n f)
  have hF_pi_meas : AEStronglyMeasurable (fourierPiOp n (f ∘ WithLp.toLp 2)) volume := by
    have : 𝓕 f ∘ WithLp.toLp 2 = fourierPiOp n (f ∘ WithLp.toLp 2) := by
      ext ξ; simp [hF_eq]
    rw [← this]
    exact ((continuous_fourier_of_integrable hf).measurable.comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable).aestronglyMeasurable
  rw [hF_eq, eLpNorm_comp_measurePreserving hF_pi_meas hmp_of,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp_to]
  exact eLpNorm_fourierPiOp_le hp1 hp2 hpq n _ hf_pi

/-- **Babenko-Beckner Sharp Hausdorff-Young Inequality on `V`** ([Beckner1975], Theorem 1):
for any finite-dimensional real inner product space `V`, `1 < p ≤ 2` with Hölder conjugate `q`,
and integrable `f : V → ℂ`,
`‖𝓕 f‖_{L^q(V)} ≤ (((p^(1/p)) / (q^(1/q)))^(1/2))^(finrank ℝ V) * ‖f‖_{L^p(V)}`. -/
theorem eLpNorm_fourier_le_beckner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp1 : 1 < p)
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q) (f : V → ℂ) (hf : Integrable f volume) :
    eLpNorm (𝓕 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ V) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  let b := stdOrthonormalBasis ℝ V
  let A : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃ₗᵢ[ℝ] V := b.repr.symm
  have hmpA : MeasurePreserving A volume volume := A.measurePreserving
  have hmpB : MeasurePreserving A.symm volume volume := A.symm.measurePreserving
  have hfA : Integrable (f ∘ A) volume := hmpA.integrable_comp_of_integrable hf
  have hF_eq : 𝓕 f = (𝓕 (f ∘ A)) ∘ A.symm := by
    ext w
    rw [Function.comp_apply, Real.fourier_comp_linearIsometry A f (A.symm w),
      A.apply_symm_apply]
  have hFA_meas : AEStronglyMeasurable (𝓕 (f ∘ A)) volume :=
    (continuous_fourier_of_integrable hfA).aestronglyMeasurable
  rw [hF_eq, eLpNorm_comp_measurePreserving hFA_meas hmpB,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmpA]
  exact eLpNorm_fourier_euclidean_le_beckner hp1 hp2 hpq (Module.finrank ℝ V) (f ∘ A) hfA

end HigherDimBabenkoBeckner

section LpExtension

private lemma denseRange_toLpCLM_complex (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    DenseRange
      ⇑((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap) := by
  have h_eq : (⇑((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap)) =
      ⇑(SchwartzMap.toLpCLM ℝ ℂ (ENNReal.ofReal p) (volume : Measure V)) := by
    ext1 ψ
    exact (SchwartzMap.toLpCLM_apply (f := ψ)).trans
      (SchwartzMap.toLpCLM_apply (f := ψ)).symm
  rw [h_eq]
  exact SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top

private noncomputable def schwartzFourierLpLM (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] :
    𝓢(V, ℂ) →ₗ[ℂ] Lp ℂ (ENNReal.ofReal q) (volume : Measure V) :=
  ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) (volume : Measure V)).comp
    (FourierTransform.fourierCLM ℂ 𝓢(V, ℂ))).toLinearMap

private lemma schwartzFourierLpLM_apply (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (ψ : 𝓢(V, ℂ)) :
    schwartzFourierLpLM V q ψ = (𝓕 ψ).toLp (ENNReal.ofReal q) volume := by
  rw [schwartzFourierLpLM, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    FourierTransform.fourierCLM_apply, SchwartzMap.toLpCLM_apply]

/-- Continuous linear extension of the Fourier transform `L^p(V) →L[ℂ] L^q(V)` on any
finite-dimensional real inner product space `V` for `1 < p ≤ 2` and Hölder conjugate `q`. -/
noncomputable def becknerFourierNDCLM (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (_hp1 : 1 < p)
    (_hp2 : p ≤ 2) (_hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℂ (ENNReal.ofReal p) (volume : Measure V) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume : Measure V) :=
  (schwartzFourierLpLM V q).extendOfNorm
    (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap

/-- 1D specialization of `becknerFourierNDCLM` to `ℝ`. -/
noncomputable abbrev becknerFourierCLM {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume : Measure ℝ) :=
  becknerFourierNDCLM ℝ hp1 hp2 hpq

private lemma schwartzFourierLpLM_norm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (ψ : 𝓢(V, ℂ)) :
    ‖schwartzFourierLpLM V q ψ‖ ≤
      becknerConst p ^ Module.finrank ℝ V *
        ‖(SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap ψ‖ := by
  have hC0 : 0 ≤ becknerConst p ^ Module.finrank ℝ V := pow_nonneg (becknerConst_nonneg p) _
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  rw [schwartzFourierLpLM_apply]
  change ‖(𝓕 ψ : 𝓢(V, ℂ)).toLp (ENNReal.ofReal q) (volume : Measure V)‖ ≤
    becknerConst p ^ Module.finrank ℝ V * ‖ψ.toLp (ENNReal.ofReal p) (volume : Measure V)‖
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, SchwartzMap.fourier_coe]
  have hbd := eLpNorm_fourier_le_beckner hp1 hp2 hpq (ψ : V → ℂ) ψ.integrable
  have hlt : ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ V) *
      eLpNorm (ψ : V → ℂ) (ENNReal.ofReal p) volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ψ.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.2 (by linarith)).ne' volume).eLpNorm_lt_top.ne
  have htoReal := ENNReal.toReal_mono hlt hbd
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htoReal

/-- Operator norm bound for `becknerFourierNDCLM`:
`‖becknerFourierNDCLM V‖ ≤ becknerConst p ^ finrank ℝ V`. -/
theorem norm_becknerFourierNDCLM_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp1 : 1 < p)
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ‖becknerFourierNDCLM V hp1 hp2 hpq‖ ≤ becknerConst p ^ Module.finrank ℝ V := by
  unfold becknerFourierNDCLM
  exact (schwartzFourierLpLM V q).opNorm_extendOfNorm_le
    (e := (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap)
    (denseRange_toLpCLM_complex V) (pow_nonneg (becknerConst_nonneg p) _)
    (schwartzFourierLpLM_norm_le hp1 hp2 hpq)

/-- Operator norm bound for 1D `becknerFourierCLM`: `‖becknerFourierCLM‖ ≤ becknerConst p`. -/
theorem norm_becknerFourierCLM_le {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ‖becknerFourierCLM hp1 hp2 hpq‖ ≤ becknerConst p := by
  simpa using norm_becknerFourierNDCLM_le ℝ hp1 hp2 hpq

/-- `becknerFourierNDCLM` maps the `L^p` class of a Schwartz function `ψ` to `(𝓕 ψ).toLp`. -/
theorem becknerFourierNDCLM_schwartz (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp1 : 1 < p)
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (ψ : 𝓢(V, ℂ)) :
    becknerFourierNDCLM V hp1 hp2 hpq (ψ.toLp (ENNReal.ofReal p) volume) =
      (𝓕 ψ).toLp (ENNReal.ofReal q) volume := by
  have heq : becknerFourierNDCLM V hp1 hp2 hpq
      ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap ψ) =
      schwartzFourierLpLM V q ψ := by
    unfold becknerFourierNDCLM
    exact (schwartzFourierLpLM V q).extendOfNorm_eq
      (e := (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap)
      (denseRange_toLpCLM_complex V)
      ⟨becknerConst p ^ Module.finrank ℝ V, schwartzFourierLpLM_norm_le hp1 hp2 hpq⟩ ψ
  have h_toLp : (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap ψ =
      ψ.toLp (ENNReal.ofReal p) volume := rfl
  rw [h_toLp, schwartzFourierLpLM_apply] at heq
  exact heq

/-- `eLpNorm` form of `norm_becknerFourierNDCLM_le`. -/
theorem eLpNorm_becknerFourierNDCLM_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp1 : 1 < p)
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure V)) :
    eLpNorm (becknerFourierNDCLM V hp1 hp2 hpq f : V → ℂ) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ V) *
        eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume := by
  have hnorm : ‖becknerFourierNDCLM V hp1 hp2 hpq f‖ ≤
      becknerConst p ^ Module.finrank ℝ V * ‖f‖ :=
    (becknerFourierNDCLM V hp1 hp2 hpq).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right (norm_becknerFourierNDCLM_le V hp1 hp2 hpq) (norm_nonneg f))
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  have htoReal : (eLpNorm (becknerFourierNDCLM V hp1 hp2 hpq f : V → ℂ)
      (ENNReal.ofReal q) volume).toReal ≤
      (ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ V) *
        eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume).toReal := by
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (becknerConst_nonneg p) _)]
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_lt_top _).ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top _).ne)).1 htoReal

/-- 1D `eLpNorm` bound for `becknerFourierCLM`. -/
theorem eLpNorm_becknerFourierCLM_le {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ)) :
    eLpNorm (becknerFourierCLM hp1 hp2 hpq f : ℝ → ℂ) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p) * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume := by
  simpa using eLpNorm_becknerFourierNDCLM_le ℝ hp1 hp2 hpq f

/-- `becknerFourierNDCLM` agrees with the tempered-distribution Fourier transform on `L^p(V)`. -/
theorem toTemperedDistribution_becknerFourierNDCLM (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure V)) :
    Lp.toTemperedDistribution (becknerFourierNDCLM V hp1 hp2 hpq f) =
      𝓕 (Lp.toTemperedDistribution f) := by
  let L₁ : Lp ℂ (ENNReal.ofReal p) (volume : Measure V) → 𝓢'(V, ℂ) :=
    fun g => Lp.toTemperedDistribution (becknerFourierNDCLM V hp1 hp2 hpq g)
  let L₂ : Lp ℂ (ENNReal.ofReal p) (volume : Measure V) → 𝓢'(V, ℂ) :=
    fun g => 𝓕 (Lp.toTemperedDistribution g)
  have hL₁ : Continuous L₁ :=
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure V) (ENNReal.ofReal q)).continuous.comp
      (becknerFourierNDCLM V hp1 hp2 hpq).continuous
  have hL₂ : Continuous L₂ :=
    (ContinuousFourier.continuous_fourier (E := 𝓢'(V, ℂ))).comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure V) (ENNReal.ofReal p)).continuous
  have h_eq : L₁ = L₂ :=
    (denseRange_toLpCLM_complex V).equalizer hL₁ hL₂ (funext fun ψ => by
      dsimp only [L₁, L₂, Function.comp_apply]
      have h_arg :
          ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap) ψ =
            ψ.toLp (ENNReal.ofReal p) volume := rfl
      rw [h_arg, becknerFourierNDCLM_schwartz V hp1 hp2 hpq ψ,
        Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
        TemperedDistribution.fourier_toTemperedDistributionCLM_eq])
  exact congrFun h_eq f

private lemma ae_eq_of_forall_schwartz_integral_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f g : V → ℂ} (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume)
    (hInt_f : ∀ ψ : 𝓢(V, ℂ), Integrable (fun x : V => ψ x • f x) volume)
    (hInt_g : ∀ ψ : 𝓢(V, ℂ), Integrable (fun x : V => ψ x • g x) volume)
    (hEq : ∀ ψ : 𝓢(V, ℂ), ∫ x : V, ψ x • f x = ∫ x : V, ψ x • g x) :
    f =ᵐ[volume] g := by
  have hdiff : f - g =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf_loc.sub hg_loc) fun φ hφ hsupp => ?_
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
    have hsupp_c : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hsupp.comp_left rfl
    let ψ : 𝓢(V, ℂ) := hsupp_c.toSchwartzMap hcd
    have h_sub : (fun x : V => φ x • (f - g) x) =
        fun x : V => ψ x • f x - ψ x • g x := by
      ext x; simp [ψ, Pi.sub_apply, real_smul, smul_eq_mul, mul_sub]
    rw [h_sub, integral_sub (hInt_f ψ) (hInt_g ψ), hEq ψ, sub_self]
  exact hdiff.mono fun x hx => sub_eq_zero.1 hx

private lemma fourier_integral_pairing_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f₁ : Lp ℂ 1 (volume : Measure V)) (ψ : 𝓢(V, ℂ)) :
    ∫ ξ : V, ψ ξ • (Real.Lp.fourierTransform f₁ : V → ℂ) ξ =
      ∫ x : V, (𝓕 ψ x) • (f₁ : V → ℂ) x := by
  have h1_int : Integrable (f₁ : V → ℂ) volume := memLp_one_iff_integrable.1 (Lp.memLp f₁)
  have h_psi : Integrable (ψ : V → ℂ) (volume : Measure V) := ψ.integrable
  have h_fub : Integrable (Function.uncurry fun ξ x : V =>
      Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * I) * (ψ ξ * (f₁ : V → ℂ) x))
      (volume.prod volume) := by
    refine (h_psi.mul_prod h1_int).norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_inner.comp (continuous_snd.prodMk continuous_fst)))).mul
        continuous_const)).aestronglyMeasurable.mul
        ((ψ.continuous.comp continuous_fst).aestronglyMeasurable.mul
          (h1_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    · dsimp only [Function.uncurry]
      rw [Complex.norm_mul, show (↑(-2 * Real.pi * inner ℝ p.2 p.1) * I : ℂ) =
          (((-2 * Real.pi * inner ℝ p.2 p.1 : ℝ) : ℂ) * I) by rfl,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_mul]
  calc ∫ ξ : V, ψ ξ • (Real.Lp.fourierTransform f₁ : V → ℂ) ξ
    _ = ∫ ξ : V, ∫ x : V,
          Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * I) * (ψ ξ * (f₁ : V → ℂ) x) := by
        congr 1; ext ξ
        rw [Real.Lp.fourierTransform_apply, Real.fourier_eq']
        simp_rw [smul_eq_mul]
        rw [← integral_const_mul]
        congr 1; ext x; ring
    _ = ∫ x : V, ∫ ξ : V,
          Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * I) * (ψ ξ * (f₁ : V → ℂ) x) :=
        integral_integral_swap h_fub
    _ = ∫ x : V, (𝓕 ψ x) • (f₁ : V → ℂ) x := by
        congr 1; ext x
        rw [SchwartzMap.fourier_coe, Real.fourier_eq']
        simp_rw [smul_eq_mul]
        rw [← integral_mul_const]
        congr 1; ext ξ
        rw [real_inner_comm]
        ring

private lemma holderTriple_ofReal {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : Real.HolderConjugate p q) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
    ← ENNReal.ofReal_add (inv_pos.2 hp0).le (inv_pos.2 hq0).le,
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

/-- Compatibility of `becknerFourierNDCLM` with Mathlib's `L^1` Fourier transform on `L^1 ∩ L^p`. -/
theorem becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_one (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f₁ : Lp ℂ 1 (volume : Measure V)) (fp : Lp ℂ (ENNReal.ofReal p) (volume : Measure V))
    (h_ae : (f₁ : V → ℂ) =ᵐ[volume] (fp : V → ℂ)) :
    (becknerFourierNDCLM V hp1 hp2 hpq fp : V → ℂ) =ᵐ[volume]
      (Real.Lp.fourierTransform f₁ : V → ℂ) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt] : 1 ≤ q)
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
    holderTriple_ofReal hp0 hq0 hpq
  have hF_loc : LocallyIntegrable (Real.Lp.fourierTransform f₁ : V → ℂ) volume :=
    (Real.Lp.fourierTransform f₁).continuous.locallyIntegrable
  have hB_loc : LocallyIntegrable (becknerFourierNDCLM V hp1 hp2 hpq fp : V → ℂ) volume :=
    (Lp.memLp _).locallyIntegrable hq1
  have hInt_B (ψ : 𝓢(V, ℂ)) :
      Integrable (fun x : V => ψ x • (becknerFourierNDCLM V hp1 hp2 hpq fp : V → ℂ) x) volume :=
    (ψ.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.2 hp0).ne' volume).integrable_mul (Lp.memLp _)
  have hInt_F (ψ : 𝓢(V, ℂ)) :
      Integrable (fun x : V => ψ x • (Real.Lp.fourierTransform f₁ : V → ℂ) x) volume :=
    ψ.integrable.mul_bdd (Real.Lp.fourierTransform f₁).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.Lp.fourierTransform f₁).norm_coe_le_norm x)
  refine ae_eq_of_forall_schwartz_integral_eq hB_loc hF_loc hInt_B hInt_F fun ψ => ?_
  have hL : ∫ x : V, ψ x • (becknerFourierNDCLM V hp1 hp2 hpq fp : V → ℂ) x =
      (Lp.toTemperedDistribution fp) (𝓕 ψ) := by
    rw [← Lp.toTemperedDistribution_apply, toTemperedDistribution_becknerFourierNDCLM,
      TemperedDistribution.fourier_apply]
  have hR : ∫ ξ : V, ψ ξ • (Real.Lp.fourierTransform f₁ : V → ℂ) ξ =
      (Lp.toTemperedDistribution fp) (𝓕 ψ) := by
    rw [fourier_integral_pairing_eq f₁ ψ, ← Lp.toTemperedDistribution_apply f₁ (𝓕 ψ)]
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (h_ae.mono fun x hx => by simp [hx])
  exact hL.trans hR.symm

/-- Compatibility of `becknerFourierNDCLM` with Mathlib's `L^2` unitary Fourier transform
`MeasureTheory.Lp.fourierTransformₗᵢ` on `L^2 ∩ L^p`. -/
theorem becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f₂ : Lp ℂ 2 (volume : Measure V)) (fp : Lp ℂ (ENNReal.ofReal p) (volume : Measure V))
    (h_ae : (f₂ : V → ℂ) =ᵐ[volume] (fp : V → ℂ)) :
    (becknerFourierNDCLM V hp1 hp2 hpq fp : V → ℂ) =ᵐ[volume]
      ((MeasureTheory.Lp.fourierTransformₗᵢ V ℂ f₂ : Lp ℂ 2 (volume : Measure V)) : V → ℂ) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt] : 1 ≤ q)
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
    holderTriple_ofReal hp0 hq0 hpq
  have hB_loc : LocallyIntegrable (becknerFourierNDCLM V hp1 hp2 hpq fp : V → ℂ) volume :=
    (Lp.memLp _).locallyIntegrable hq1
  have hF_loc : LocallyIntegrable
      ((MeasureTheory.Lp.fourierTransformₗᵢ V ℂ f₂ : Lp ℂ 2 (volume : Measure V)) : V → ℂ) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  have hInt_B (ψ : 𝓢(V, ℂ)) :
      Integrable (fun x : V => ψ x • (becknerFourierNDCLM V hp1 hp2 hpq fp : V → ℂ) x) volume :=
    (ψ.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.2 hp0).ne' volume).integrable_mul (Lp.memLp _)
  have hInt_F (ψ : 𝓢(V, ℂ)) :
      Integrable (fun x : V => ψ x •
        ((MeasureTheory.Lp.fourierTransformₗᵢ V ℂ f₂ : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x)
        volume :=
    (ψ.memLp 2 (by norm_num) volume).integrable_mul (Lp.memLp _)
  refine ae_eq_of_forall_schwartz_integral_eq hB_loc hF_loc hInt_B hInt_F fun ψ => ?_
  have h_td_eq : Lp.toTemperedDistribution f₂ = Lp.toTemperedDistribution fp := by
    ext g
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (h_ae.mono fun x hx => by simp [hx])
  calc ∫ x : V, ψ x • (becknerFourierNDCLM V hp1 hp2 hpq fp : V → ℂ) x
    _ = (Lp.toTemperedDistribution (becknerFourierNDCLM V hp1 hp2 hpq fp)) ψ :=
        (Lp.toTemperedDistribution_apply _ ψ).symm
    _ = (𝓕 (Lp.toTemperedDistribution fp)) ψ := by
        rw [toTemperedDistribution_becknerFourierNDCLM]
    _ = (𝓕 (Lp.toTemperedDistribution f₂)) ψ := by rw [← h_td_eq]
    _ = (Lp.toTemperedDistribution (MeasureTheory.Lp.fourierTransformₗᵢ V ℂ f₂)) ψ := by
        rw [Lp.fourier_toTemperedDistribution_eq]; rfl
    _ = ∫ x : V, ψ x •
          ((MeasureTheory.Lp.fourierTransformₗᵢ V ℂ f₂ :
            Lp ℂ 2 (volume : Measure V)) : V → ℂ) x :=
        Lp.toTemperedDistribution_apply _ ψ

end LpExtension

section SaturationWitnesses

private lemma memLp_ofReal_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : Lp ℂ 2 (volume : Measure V)) :
    MemLp (f : V → ℂ) (ENNReal.ofReal 2) volume := by
  rw [ENNReal.ofReal_ofNat 2]
  exact Lp.memLp f

-- Plancherel saturation witness at `p = 2` on any finite-dimensional real inner product space `V`.
private example (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fact (1 ≤ ENNReal.ofReal 2)] (f : Lp ℂ 2 (volume : Measure V)) :
    becknerConst 2 ^ Module.finrank ℝ V = 1 ∧
      ‖becknerFourierNDCLM V (p := 2) (q := 2) (by norm_num) le_rfl
        Real.HolderConjugate.two_two
        ((memLp_ofReal_two f).toLp (f : V → ℂ))‖ = ‖f‖ := by
  let fp : Lp ℂ (ENNReal.ofReal 2) (volume : Measure V) :=
    (memLp_ofReal_two f).toLp (f : V → ℂ)
  have hae : (f : V → ℂ) =ᵐ[volume] (fp : V → ℂ) := (MemLp.coeFn_toLp (memLp_ofReal_two f)).symm
  refine ⟨by rw [becknerConst_two, one_pow], ?_⟩
  have hF := becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two V (by norm_num) le_rfl
    Real.HolderConjugate.two_two f fp hae
  have h_norm_fp : ‖fp‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae.symm, ENNReal.ofReal_ofNat 2]
  rw [Lp.norm_def, eLpNorm_congr_ae hF, ENNReal.ofReal_ofNat 2, ← Lp.norm_def]
  simp

-- Gaussian saturation witness: `g(x) = exp(-π x^2)` achieves exact equality in 1D Babenko-Beckner
-- for every `1 < p ≤ 2`.
private example {p q : ℝ} (hp1 : 1 < p) (_hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q) :
    let g : ℝ → ℂ := fun x => Complex.exp (-↑Real.pi * ↑x ^ 2)
    eLpNorm (𝓕 g) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (becknerConst p) * eLpNorm g (ENNReal.ofReal p) volume := by
  intro g
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  have hF : 𝓕 g = g := by
    simpa [g] using fourier_gaussian_pi (b := 1) (by norm_num)
  have hnorm_r {r : ℝ} (hr0 : 0 < r) :
      eLpNorm g (ENNReal.ofReal r) volume = ENNReal.ofReal (r ^ (-(1 / (2 * r)))) := by
    have h_eq : (fun x : ℝ => ‖g x‖ ^ r) = fun x : ℝ => Real.exp (-(Real.pi * r) * x ^ 2) := by
      ext x
      dsimp only [g]
      rw [Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) * (x : ℂ) ^ 2).re = -(Real.pi * x ^ 2) := by norm_cast; ring
      rw [hre, ← Real.exp_mul]
      congr 1; ring
    have h_int : Integrable (fun x : ℝ => ‖g x‖ ^ r) volume := by
      rw [h_eq]
      exact integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hr0)
    have hmem : MemLp g (ENNReal.ofReal r) volume :=
      memLp_of_integrable_norm_rpow hr0
        (by dsimp only [g]; fun_prop : Continuous g).aestronglyMeasurable h_int
    rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le, h_eq, integral_gaussian (Real.pi * r),
      show Real.pi / (Real.pi * r) = r⁻¹ by field_simp [Real.pi_ne_zero],
      Real.sqrt_eq_rpow, Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le, ← Real.rpow_mul hr0.le]
    congr 1
    field_simp [hr0.ne']
  rw [hF, hnorm_r hq0, hnorm_r hp0, ← ENNReal.ofReal_mul (becknerConst_nonneg p),
    becknerConst_eq hpq]
  congr 1
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hp0.le,
    ← Real.rpow_mul hq0.le, div_eq_mul_inv (p ^ _), ← Real.rpow_neg hq0.le]
  symm
  calc p ^ (1 / p * (1 / 2)) * q ^ (-(1 / q * (1 / 2))) * p ^ (-(1 / (2 * p)))
    _ = (p ^ (1 / p * (1 / 2)) * p ^ (-(1 / (2 * p)))) * q ^ (-(1 / q * (1 / 2))) := by ring
    _ = p ^ (1 / p * (1 / 2) + -(1 / (2 * p))) * q ^ (-(1 / q * (1 / 2))) := by
        rw [← Real.rpow_add hp0]
    _ = q ^ (-(1 / (2 * q))) := by
        have hexp : 1 / p * (1 / 2) + -(1 / (2 * p)) = 0 := by field_simp [hp0.ne']; ring
        rw [hexp, Real.rpow_zero, one_mul]
        congr 1
        ring

end SaturationWitnesses

end

end Cslib.ForMathlib.Analysis.Fourier
