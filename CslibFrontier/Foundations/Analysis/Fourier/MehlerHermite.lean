/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.BecknerTwoPoint
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import CslibFrontier.Foundations.BooleanAnalysis.CentralLimit
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.MeasureTheory.Measure.WeakConvergenceMoments
import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The Mehler Kernel Operator, Hermite Eigenfunctions, and Beckner's Theorem 2

This module formalizes Beckner's Theorem 2 ([Beckner1975], eqs. `[7]`–`[8]`, p. 638) via the
central limit theorem applied to the tensorized complex two-point contraction on the discrete
Rademacher cube:

* **Mehler kernel and Hermite eigenfunctions** (`mehlerKernel`, `mehlerOp`, `mehlerOp_hermite`):
  for `ω = I * √(p - 1)` and standard Gaussian measure `stdGaussian = gaussianReal 0 1`, the
  Mehler kernel operator `mehlerOp ω` diagonalizes the probabilists' Hermite polynomials with
  `mehlerOp ω (fun y => (Polynomial.hermite m).eval y) x = ω ^ m * (Polynomial.hermite m).eval x`.
* **Rademacher cube contraction** (`rademacherKernel`, `eLpNorm_rademacherOp_le`): inductive
  application of Beckner's Lemma 1 (`eLpNorm_twoPointOp_le`) and Lemma 2
  (`eLpNorm_kernelOp_prod_le`) gives `‖T_ω^{(N)}‖_{L^p → L^q} ≤ 1` on `(Fin N → Bool)` with
  `T_ω^{(N)}(φ_{N,m}) = ω^m φ_{N,m}`.
* **Krawtchouk-to-Hermite CLT** (`tendsto_expect_rpow_norm_poly`, `eLpNorm_mehlerOp_poly_le`,
  `mehlerCLM`, `eLpNorm_mehlerOp_le`): uniform subgaussian moment bounds on normalized Rademacher
  sums yield Beckner's contraction `‖mehlerOp ω f‖_{L^q(stdGaussian)} ≤ ‖f‖_{L^p(stdGaussian)}`
  on all polynomials (`1 < p ≤ 2`), extend continuously to `mehlerCLM : L^p →L[ℂ] L^q`, and
  identify `mehlerCLM` with `mehlerOp ω` on `L^2(stdGaussian)` for `1 < p < 2`.

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Theorem 2,
  eqs. `[7]`–`[8]`, pp. 638–641.
-/

public section

namespace Cslib.ForMathlib.Analysis.Fourier

open MeasureTheory Complex Real ProbabilityTheory Filter Cslib.BitString
open scoped ENNReal Finset NNReal Polynomial Topology

/-! ### Standard Gaussian measure and the Mehler kernel operator -/

section MehlerKernel

/-- Standard real Gaussian probability measure `N(0, 1)`. -/
noncomputable def stdGaussian : Measure ℝ :=
  gaussianReal 0 1

instance : IsProbabilityMeasure stdGaussian :=
  by dsimp [stdGaussian]; infer_instance

/-- The Mehler kernel `K_ω(x, y)` ([Beckner1975], eq. `[7]`). -/
noncomputable def mehlerKernel (ω : ℂ) (x y : ℝ) : ℂ :=
  (1 - ω ^ 2) ^ (-(1 / 2 : ℂ)) *
    cexp (-(ω ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * ω * x * y) / (2 * (1 - ω ^ 2)))

/-- The Mehler kernel integral operator `T_ω f(x) = ∫ y, K_ω(x, y) f(y) dμ(y)` with respect to
`stdGaussian` ([Beckner1975], eq. `[7]`). -/
noncomputable def mehlerOp (ω : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  kernelOp stdGaussian (mehlerKernel ω) f x

/-- Unfolding lemma for `mehlerOp`. -/
theorem mehlerOp_apply (ω : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    mehlerOp ω f x = ∫ y, mehlerKernel ω x y * f y ∂stdGaussian := by
  rw [mehlerOp, kernelOp_apply]

/-- Completing the square for `mehlerKernel (I * r) x y * exp (-y^2 / 2)`. -/
private lemma mehlerKernel_mul_gaussian_eq (r x y : ℝ) :
    mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y) =
      ↑((√(2 * π) * √(1 + r ^ 2))⁻¹) *
        cexp (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (y : ℂ) ^ 2 +
          ((I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) * (y : ℂ)) +
          (-((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))))) := by
  have h1r : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h1w : (1 - (I * (r : ℂ)) ^ 2 : ℂ) = ((1 + r ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, I_sq]; ring
  have hexp_half : (-(1 / 2 : ℂ)) = ↑(-(1 / 2 : ℝ)) := by norm_num
  have hcpow : (1 - (I * (r : ℂ)) ^ 2) ^ (-(1 / 2 : ℂ)) = ↑((√(1 + r ^ 2))⁻¹) := by
    rw [h1w, hexp_half, ← ofReal_cpow h1r.le, rpow_neg h1r.le, Real.sqrt_eq_rpow, one_div]
  have hpdf : gaussianPDFReal 0 1 y = (√(2 * π))⁻¹ * rexp (-y ^ 2 / 2) := by
    rw [gaussianPDFReal_def]; simp [NNReal.coe_one, mul_one]
  have hinv : (↑(√(1 + r ^ 2))⁻¹ : ℂ) * ↑(√(2 * π))⁻¹ = ↑((√(2 * π) * √(1 + r ^ 2))⁻¹) := by
    push_cast; rw [mul_inv, mul_comm]
  dsimp only [mehlerKernel]
  rw [hcpow, hpdf, Complex.ofReal_mul, Complex.ofReal_exp, mul_mul_mul_comm, hinv,
    ← Complex.exp_add]
  congr 2
  rw [h1w]
  have hne : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1r.ne'
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  push_cast
  simp only [mul_pow, I_sq]
  field_simp
  ring

private lemma mehlerKernel_exponent_re (r x y : ℝ) :
    (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (y : ℂ) ^ 2 +
        ((I * (r : ℂ) * (x : ℂ) / ((1 + r ^ 2 : ℝ) : ℂ)) * (y : ℂ)) +
        (-((I * (r : ℂ)) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))))).re =
      -(2 * (1 + r ^ 2))⁻¹ * y ^ 2 + r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2)) := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hne_c : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1r.ne'
  have hmid : (I * (r : ℂ) * (x : ℂ) / ((1 + r ^ 2 : ℝ) : ℂ)) * (y : ℂ) =
      ((r * x * y / (1 + r ^ 2) : ℝ) : ℂ) * I := by
    push_cast; field_simp
  have htail : -((I * (r : ℂ)) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))) =
      ((r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2)) : ℝ) : ℂ) := by
    push_cast; field_simp; simp only [I_sq]; ring
  have hfront : (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (y : ℂ) ^ 2) =
      ((-(2 * (1 + r ^ 2))⁻¹ * y ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hmid, htail, hfront]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero]
  ring

private lemma norm_mehlerKernel_mul_gaussian (r x y : ℝ) :
    ‖mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)‖ =
      (√(2 * π) * √(1 + r ^ 2))⁻¹ *
        rexp (r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2))) * rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2) := by
  rw [mehlerKernel_mul_gaussian_eq, Complex.norm_mul, Complex.norm_real, Complex.norm_exp,
    Real.norm_of_nonneg (by positivity), mehlerKernel_exponent_re,
    add_comm (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2), Real.exp_add]
  ring

private lemma integrable_pow_mul_mehlerKernel_gaussian (r x : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ => (y : ℂ) ^ k * (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)))
      volume := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hc : 0 < (2 * (1 + r ^ 2))⁻¹ := by positivity
  have h0 : Integrable (fun y : ℝ => rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq hc
  have h2k : Integrable (fun y : ℝ => y ^ (2 * k) * rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2))
      volume := by
    have hk_pos : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
    refine (integrable_rpow_mul_exp_neg_mul_sq hc (s := ((2 * k : ℕ) : ℝ)) hk_pos).congr
      (Eventually.of_forall fun y => ?_)
    dsimp only; rw [Real.rpow_natCast]
  have hdom : Integrable (fun y : ℝ => (√(2 * π) * √(1 + r ^ 2))⁻¹ *
      rexp (r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2))) *
        ((1 + y ^ (2 * k)) * rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2))) volume :=
    ((h0.add h2k).congr (Eventually.of_forall fun y => by simp [add_mul])).const_mul _
  refine hdom.mono' (by unfold mehlerKernel gaussianPDFReal; fun_prop) ?_
  filter_upwards with y
  rw [Complex.norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
    norm_mehlerKernel_mul_gaussian]
  have hpow_le : |y| ^ k ≤ 1 + y ^ (2 * k) := by
    rcases le_total |y| 1 with hle | hge
    · linarith [pow_le_one₀ (abs_nonneg y) hle (n := k), (even_two_mul k).pow_nonneg y]
    · have h1 := pow_le_pow_right₀ hge (by omega : k ≤ 2 * k)
      have h2 : |y| ^ (2 * k) = y ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
      linarith [h1, h2]
  have hpos1 : 0 ≤ (√(2 * π) * √(1 + r ^ 2))⁻¹ := by positivity
  have hpos2 : 0 ≤ rexp (r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2))) := by positivity
  have hpos3 : 0 ≤ rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hpos3)
    (mul_nonneg hpos1 hpos2)]

private lemma integrable_poly_mul_mehlerKernel_gaussian (r x : ℝ) (Q : ℂ[X]) :
    Integrable
      (fun y : ℝ => Q.eval (y : ℂ) * (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)))
      volume := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      convert hp.add hq using 1
      ext y; simp [Polynomial.eval_add, add_mul]
  | monomial n a =>
      have h := (integrable_pow_mul_mehlerKernel_gaussian r x n).const_mul a
      refine h.congr (Eventually.of_forall fun y => ?_)
      simp [Polynomial.eval_monomial, mul_assoc]

/-- For `ω = I * r`, `mehlerOp ω 1 x = 1`. -/
theorem mehlerOp_one (r x : ℝ) :
    mehlerOp (I * ↑r) (fun _ => 1) x = 1 := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  rw [mehlerOp_apply, stdGaussian, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hcongr : (fun y : ℝ => gaussianPDFReal 0 1 y • (mehlerKernel (I * ↑r) x y * 1)) =
      fun y : ℝ => mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y) := by
    ext y; simp only [real_smul, mul_one]; ring
  rw [hcongr]
  simp_rw [mehlerKernel_mul_gaussian_eq, integral_const_mul]
  have hb : (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ)).re < 0 := by
    rw [Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  have hquad := integral_cexp_quadratic hb (I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ))
    (-((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))))
  rw [hquad]
  have hexp0 : -((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))) -
      (I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) ^ 2 /
        (4 * -((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ)) = 0 := by
    have hne : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1r.ne'
    push_cast; field_simp; simp only [I_sq]; ring
  have hhalf : (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) := by norm_num
  have hsqrt : (π / -(-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ))) ^ (1 / 2 : ℂ) =
      ↑(√(2 * π) * √(1 + r ^ 2)) := by
    rw [neg_neg, div_inv_eq_mul, hhalf, ← ofReal_mul,
      ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 1
    rw [show π * (2 * (1 + r ^ 2)) = (2 * π) * (1 + r ^ 2) by ring,
      Real.sqrt_mul (by positivity)]
  rw [hexp0, Complex.exp_zero, mul_one, hsqrt]
  push_cast
  have hne : (√(2 * π) * √(1 + r ^ 2) : ℂ) ≠ 0 := by positivity
  exact inv_mul_cancel₀ hne

private lemma mehlerKernel_gaussian_hasDerivAt (r x y : ℝ) :
    HasDerivAt (fun t : ℝ => mehlerKernel (I * ↑r) x t * ↑(gaussianPDFReal 0 1 t))
      (-(((y : ℂ) - I * ↑r * ↑x) / ((1 + r ^ 2 : ℝ) : ℂ)) *
        (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y))) y := by
  have h1r : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have hfn : (fun t : ℝ => mehlerKernel (I * ↑r) x t * ↑(gaussianPDFReal 0 1 t)) =
      fun t : ℝ => ↑((√(2 * π) * √(1 + r ^ 2))⁻¹) *
        cexp (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ 2 +
          (I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) * (t : ℂ) +
          -((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ)))) :=
    funext (mehlerKernel_mul_gaussian_eq r x)
  rw [hfn]
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
  have hexp_d : HasDerivAt
      (fun t : ℝ => -((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ 2 +
        (I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) * (t : ℂ) +
        -((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))))
      (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (2 * (y : ℂ) * 1) +
        (I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) * 1) y := by
    refine (((hid.pow 2).const_mul _).add (hid.const_mul _)).add_const _ |>.congr_deriv ?_
    ring
  have hc := (HasDerivAt.cexp hexp_d).const_mul (↑((√(2 * π) * √(1 + r ^ 2))⁻¹) : ℂ)
  refine hc.congr_deriv ?_
  have hcoeff : (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (2 * (y : ℂ) * 1) +
      (I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) * 1) =
      -(((y : ℂ) - I * ↑r * ↑x) / ((1 + r ^ 2 : ℝ) : ℂ)) := by
    have hne : ((1 + r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1r.ne'
    push_cast; field_simp; ring
  rw [hcoeff, mehlerKernel_mul_gaussian_eq r x y]
  ring

private lemma mehlerOp_X_mul_eval (r x : ℝ) (Q : ℂ[X]) :
    mehlerOp (I * ↑r) (fun y => (Polynomial.X * Q).eval (y : ℂ)) x =
      (I * ↑r * ↑x) * mehlerOp (I * ↑r) (fun y => Q.eval (y : ℂ)) x +
        (1 - (I * ↑r) ^ 2) *
          mehlerOp (I * ↑r) (fun y => (Polynomial.derivative Q).eval (y : ℂ)) x := by
  have h1r : (1 - (I * (r : ℂ)) ^ 2 : ℂ) = ((1 + r ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, I_sq]; ring
  set K : ℝ → ℂ := fun y => mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)
  set K' : ℝ → ℂ := fun y => -(((y : ℂ) - I * ↑r * ↑x) / ((1 + r ^ 2 : ℝ) : ℂ)) * K y
  have hK' : ∀ y : ℝ, HasDerivAt K (K' y) y := mehlerKernel_gaussian_hasDerivAt r x
  have hQ_d : ∀ y : ℝ, HasDerivAt (fun t : ℝ => Q.eval (t : ℂ))
      ((Polynomial.derivative Q).eval (y : ℂ)) y := fun y => by
    simpa using (Q.hasDerivAt (y : ℂ)).comp_ofReal
  have hint_prod : Integrable (fun y : ℝ => Q.eval (y : ℂ) * K' y) volume := by
    have h1 := (integrable_poly_mul_mehlerKernel_gaussian r x (Polynomial.X * Q)).add
      ((integrable_poly_mul_mehlerKernel_gaussian r x Q).const_mul (-(I * ↑r * ↑x)))
    refine (h1.div_const (-((1 + r ^ 2 : ℝ) : ℂ))).congr (Eventually.of_forall fun y => ?_)
    dsimp [K']; rw [Polynomial.eval_mul, Polynomial.eval_X]; ring
  have hint_der : Integrable (fun y : ℝ => (Polynomial.derivative Q).eval (y : ℂ) * K y)
      volume :=
    integrable_poly_mul_mehlerKernel_gaussian r x (Polynomial.derivative Q)
  have h_ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ => hQ_d y) (fun y _ => hK' y) hint_prod hint_der
    (integrable_poly_mul_mehlerKernel_gaussian r x Q)
  have h_pt : ∀ y : ℝ, (Polynomial.X * Q).eval (y : ℂ) * K y =
      (I * ↑r * ↑x) * (Q.eval (y : ℂ) * K y) -
        (1 - (I * ↑r) ^ 2) * (Q.eval (y : ℂ) * K' y) := by
    intro y
    have hne : ((1 + r ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
    dsimp [K']
    rw [h1r, Polynomial.eval_mul, Polynomial.eval_X]
    field_simp; ring
  have heval (R : ℂ[X]) : mehlerOp (I * ↑r) (fun y => R.eval (y : ℂ)) x =
      ∫ y : ℝ, R.eval (y : ℂ) * K y := by
    rw [mehlerOp_apply, stdGaussian, integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [real_smul, K]
    ring
  rw [heval (Polynomial.X * Q), heval Q, heval (Polynomial.derivative Q)]
  simp_rw [h_pt]
  rw [integral_sub ((integrable_poly_mul_mehlerKernel_gaussian r x Q).const_mul _)
    (hint_prod.const_mul _), integral_const_mul, integral_const_mul, h_ibp, mul_neg,
    sub_neg_eq_add]

private lemma mehlerOp_add_poly (r x : ℝ) (P Q : ℂ[X]) :
    mehlerOp (I * ↑r) (fun y => (P + Q).eval (y : ℂ)) x =
      mehlerOp (I * ↑r) (fun y => P.eval (y : ℂ)) x +
        mehlerOp (I * ↑r) (fun y => Q.eval (y : ℂ)) x := by
  have heval (R : ℂ[X]) : mehlerOp (I * ↑r) (fun y => R.eval (y : ℂ)) x =
      ∫ y : ℝ, R.eval (y : ℂ) * (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)) := by
    rw [mehlerOp_apply, stdGaussian, integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [real_smul]; ring
  rw [heval (P + Q), heval P, heval Q]
  simp_rw [Polynomial.eval_add, add_mul]
  exact integral_add (integrable_poly_mul_mehlerKernel_gaussian r x P)
    (integrable_poly_mul_mehlerKernel_gaussian r x Q)

private lemma mehlerOp_smul_poly (r x : ℝ) (c : ℂ) (P : ℂ[X]) :
    mehlerOp (I * ↑r) (fun y => (c • P).eval (y : ℂ)) x =
      c * mehlerOp (I * ↑r) (fun y => P.eval (y : ℂ)) x := by
  simp_rw [mehlerOp_apply, Polynomial.eval_smul, smul_eq_mul, mul_left_comm _ c,
    integral_const_mul]

private lemma mehlerOp_sub_poly (r x : ℝ) (P Q : ℂ[X]) :
    mehlerOp (I * ↑r) (fun y => (P - Q).eval (y : ℂ)) x =
      mehlerOp (I * ↑r) (fun y => P.eval (y : ℂ)) x -
        mehlerOp (I * ↑r) (fun y => Q.eval (y : ℂ)) x := by
  have h := mehlerOp_add_poly r x P ((-1 : ℂ) • Q)
  rw [mehlerOp_smul_poly] at h
  simpa [sub_eq_add_neg, neg_smul, one_smul] using h

/-- **Hermite eigenfunctions of the Mehler operator**: for every `r : ℝ` and `m : ℕ`,
`mehlerOp (I * ↑r) (fun y => ↑((Polynomial.hermite m).eval y)) x =`
`(I * ↑r) ^ m * ↑((Polynomial.hermite m).eval x)`. -/
theorem mehlerOp_hermite (r x : ℝ) (m : ℕ) :
    mehlerOp (I * ↑r) (fun y => ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (y : ℂ)) x =
      (I * ↑r) ^ m * ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (x : ℂ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      set H : ℕ → ℂ[X] := fun k => (Polynomial.hermite k).map (Int.castRingHom ℂ)
      cases m with
      | zero => simp [Polynomial.hermite_zero, mehlerOp_one]
      | succ k =>
          have hsucc : H (k + 1) = Polynomial.X * H k - Polynomial.derivative (H k) := by
            simp only [H, Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
              Polynomial.map_X, ← Polynomial.derivative_map]
          have hderiv : Polynomial.derivative (H k) = (k : ℂ) • H (k - 1) := by
            dsimp only [H]
            rw [Polynomial.derivative_map, Polynomial.derivative_hermite, Polynomial.map_mul,
              Polynomial.smul_eq_C_mul]
            simp
          change mehlerOp (I * ↑r) (fun y => (H (k + 1)).eval (y : ℂ)) x =
            (I * ↑r) ^ (k + 1) * (H (k + 1)).eval (x : ℂ)
          rw [hsucc, mehlerOp_sub_poly, mehlerOp_X_mul_eval,
            show mehlerOp (I * ↑r) (fun y => (H k).eval (y : ℂ)) x =
              (I * ↑r) ^ k * (H k).eval (x : ℂ) from ih k (Nat.lt_succ_self k)]
          cases k with
          | zero =>
              have h0 : mehlerOp (I * ↑r) (fun _ => (0 : ℂ)) x = 0 := by simp [mehlerOp_apply]
              simp only [H, Polynomial.hermite_zero, eq_intCast, Int.cast_one, Polynomial.map_one,
                Polynomial.derivative_one, Polynomial.eval_one, Polynomial.eval_zero,
                Polynomial.eval_X, mul_one, h0, mul_zero, sub_zero]
              ring
          | succ j =>
              have hderiv_val :
                  mehlerOp (I * ↑r) (fun y => (Polynomial.derivative (H (j + 1))).eval (y : ℂ))
                    x = ((j : ℂ) + 1) * ((I * ↑r) ^ j * (H j).eval (x : ℂ)) := by
                have ihj := ih j (by omega)
                rw [hderiv]
                simpa [H] using (mehlerOp_smul_poly r x ((j : ℂ) + 1) (H j)).trans
                  (by rw [ihj])
              rw [hderiv_val]
              simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, hderiv,
                Polynomial.eval_smul, smul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              ring

/-- Every complex polynomial expands as a finite linear combination of complexified Hermite
polynomials. -/
theorem exists_hermite_coeff (P : ℂ[X]) :
    ∃ c : ℕ → ℂ, ∀ z : ℂ, P.eval z = ∑ m ∈ Finset.range (P.natDegree + 1),
      c m * ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval z := by
  suffices h : ∀ d : ℕ, ∀ P : ℂ[X], P.natDegree ≤ d →
      ∃ c : ℕ → ℂ, (∀ m, d < m → c m = 0) ∧
        ∀ z : ℂ, P.eval z = ∑ m ∈ Finset.range (d + 1),
          c m * ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval z by
    obtain ⟨c, _, hc⟩ := h P.natDegree P le_rfl
    exact ⟨c, hc⟩
  intro d
  induction d with
  | zero =>
      intro P hP
      refine ⟨fun m => if m = 0 then P.eval 0 else 0, fun m hm => by simp [hm.ne'], fun z => ?_⟩
      rw [Finset.sum_range_one, Polynomial.hermite_zero, eq_intCast, Int.cast_one,
        Polynomial.map_one, Polynomial.eval_one, mul_one]
      dsimp only
      split_ifs with h0
      · rw [Polynomial.eq_C_of_natDegree_le_zero hP]; simp only [Polynomial.eval_C]
      · exact absurd rfl h0
  | succ d ih =>
      intro P hP
      set H : ℕ → ℂ[X] := fun k => (Polynomial.hermite k).map (Int.castRingHom ℂ)
      have hH_monic (k : ℕ) : (H k).Monic := (Polynomial.hermite_monic k).map _
      have hH_deg (k : ℕ) : (H k).natDegree = k := by
        dsimp [H]; rw [(Polynomial.hermite_monic k).natDegree_map, Polynomial.natDegree_hermite]
      by_cases hdeg : P.natDegree ≤ d
      · obtain ⟨c, hcz, hc⟩ := ih P hdeg
        refine ⟨c, fun m hm => hcz m (Nat.lt_of_succ_lt hm), fun z => ?_⟩
        rw [Finset.sum_range_succ, hcz (d + 1) (Nat.lt_succ_self d), zero_mul, add_zero]
        exact hc z
      · have hPd : P.natDegree = d + 1 := by omega
        set a := P.leadingCoeff
        set Q := P - Polynomial.C a * H (d + 1)
        have hQ_deg : Q.natDegree ≤ d := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
          rw [show Q.coeff k = P.coeff k - (Polynomial.C a * H (d + 1)).coeff k from
            Polynomial.coeff_sub _ _ _, Polynomial.coeff_C_mul]
          rcases (by omega : k = d + 1 ∨ d + 1 < k) with rfl | hgt
          · have hHc : (H (d + 1)).coeff (d + 1) = 1 := by
              simpa [hH_deg (d + 1)] using (hH_monic (d + 1)).coeff_natDegree
            have hPc : P.coeff (d + 1) = a := hPd ▸ Polynomial.coeff_natDegree
            rw [hHc, hPc, mul_one, sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hH_deg]; exact hgt), mul_zero,
              sub_zero]
        obtain ⟨c, hcz, hc⟩ := ih Q hQ_deg
        refine ⟨Function.update c (d + 1) a, fun m hm => ?_, fun z => ?_⟩
        · rw [Function.update_of_ne hm.ne']; exact hcz m (Nat.lt_of_succ_lt hm)
        · rw [Finset.sum_range_succ, Function.update_self]
          have hsum : ∑ m ∈ Finset.range (d + 1), Function.update c (d + 1) a m * (H m).eval z =
              ∑ m ∈ Finset.range (d + 1), c m * (H m).eval z :=
            Finset.sum_congr rfl fun m hm => by
              rw [Function.update_of_ne (Finset.mem_range.1 hm).ne]
          rw [hsum, ← hc z]
          simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring

end MehlerKernel

/-! ### Rademacher cube contraction via Beckner's Lemmas 1 and 2 -/

section RademacherCube

/-- Product uniform Bernoulli probability measure on `Fin N → Bool`. -/
noncomputable def bernoulliPi (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi fun _ => bernoulliMeasure

instance (N : ℕ) : IsProbabilityMeasure (bernoulliPi N) := by
  dsimp [bernoulliPi]; infer_instance

/-- Tensorized two-point kernel `∏ i, (1 + ω * signVal (x i) * signVal (y i))` on `Fin N → Bool`.
-/
noncomputable def rademacherKernel (ω : ℂ) (N : ℕ) (x y : Fin N → Bool) : ℂ :=
  ∏ i : Fin N, twoPointKernel ω (x i) (y i)

/-- Relation between Bochner integrals over `bernoulliPi N` and normalized sums. -/
theorem integral_bernoulliPi_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∀ (N : ℕ) (f : (Fin N → Bool) → E),
      ∫ x, f x ∂(bernoulliPi N) = (2 ^ N : ℝ)⁻¹ • ∑ x : Fin N → Bool, f x
  | 0, f => by
      have hf : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim x default)
      conv_lhs => rw [hf]
      rw [integral_const, probReal_univ, one_smul]
      conv_rhs => rw [hf]
      simp
  | N + 1, f => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Bool) 0
      have he : MeasurePreserving e (bernoulliPi (N + 1)) (bernoulliMeasure.prod (bernoulliPi N)) :=
        measurePreserving_piFinSuccAbove (fun _ => bernoulliMeasure) 0
      rw [← he.symm.integral_comp', integral_prod _ Integrable.of_finite]
      simp_rw [integral_bernoulliMeasure, integral_bernoulliPi_eq_sum N]
      have hsum : ∑ x : Fin (N + 1) → Bool, f x =
          ∑ u : Fin N → Bool, (f (e.symm (false, u)) + f (e.symm (true, u))) := by
        rw [Fintype.sum_equiv e.toEquiv f (fun p => f (e.symm p)) (fun x => by simp),
          Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
        congr 1; ext u; rw [add_comm]
      rw [hsum, Finset.sum_add_distrib, pow_succ', mul_inv, ← smul_smul (2 : ℝ)⁻¹, smul_add]
      simp only [smul_add, smul_smul]

/-- Relation between real Bochner integrals over `bernoulliPi N` and `Finset.univ.expect`. -/
theorem integral_bernoulliPi_eq_expect (N : ℕ) (f : (Fin N → Bool) → ℝ) :
    ∫ x, f x ∂(bernoulliPi N) = Finset.univ.expect f := by
  rw [integral_bernoulliPi_eq_sum, Finset.expect_univ]
  simp [Finset.card_univ, NNRat.smul_def]

/-- Factoring product integrals over `bernoulliPi N`. -/
theorem integral_bernoulliPi_prod :
    ∀ (N : ℕ) (g : Fin N → Bool → ℂ),
      ∫ y, (∏ i : Fin N, g i (y i)) ∂(bernoulliPi N) =
        ∏ i : Fin N, ∫ b, g i b ∂bernoulliMeasure
  | 0, _ => by simp
  | N + 1, g => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Bool) 0
      have he : MeasurePreserving e (bernoulliPi (N + 1)) (bernoulliMeasure.prod (bernoulliPi N)) :=
        measurePreserving_piFinSuccAbove (fun _ => bernoulliMeasure) 0
      rw [← he.symm.integral_comp']
      have hfn : (fun p : Bool × (Fin N → Bool) => ∏ i : Fin (N + 1), g i ((e.symm p) i)) =
          fun p => g 0 p.1 * ∏ j : Fin N, g j.succ (p.2 j) := by
        ext ⟨b, u⟩
        rw [Fin.prod_univ_succ]
        rfl
      rw [hfn, integral_prod_mul (μ := bernoulliMeasure) (ν := bernoulliPi N) (g 0)
        (fun u => ∏ j : Fin N, g j.succ (u j)), integral_bernoulliPi_prod N (fun j => g j.succ),
        Fin.prod_univ_succ]

/-- **Rademacher cube contraction**: for `1 < p ≤ 2` with Hölder conjugate `q` and
`ω = I * √(p - 1)`, `kernelOp (bernoulliPi N) (rademacherKernel ω N)` maps `L^p` to `L^q` with
norm at most `1`. -/
theorem eLpNorm_rademacherOp_le {p q : ℝ} (hpq : Real.HolderConjugate p q) (hp2 : p ≤ 2) :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℂ),
      eLpNorm (kernelOp (bernoulliPi N) (rademacherKernel (I * ↑(√(p - 1))) N) f)
          (ENNReal.ofReal q) (bernoulliPi N) ≤
        eLpNorm f (ENNReal.ofReal p) (bernoulliPi N)
  | 0, f => by
      have hp0 : 0 < p := by linarith [hpq.lt]
      have hq0 : 0 < q := by linarith [hpq.symm.lt]
      have hconst (g : (Fin 0 → Bool) → ℂ) :
          kernelOp (bernoulliPi 0) (rademacherKernel (I * ↑(√(p - 1))) 0) g =
            fun _ => g default := by
        ext x
        rw [kernelOp_apply]
        simp_rw [rademacherKernel, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
          Unique.eq_default]
        rw [integral_const, probReal_univ, one_smul]
      have hg_eq : f = fun _ => f default :=
        funext fun x => congrArg f (Subsingleton.elim x default)
      rw [hconst f]
      conv_rhs => rw [hg_eq]
      rw [eLpNorm_const (f default) (ENNReal.ofReal_pos.2 hq0).ne' (IsProbabilityMeasure.ne_zero _),
        eLpNorm_const (f default) (ENNReal.ofReal_pos.2 hp0).ne' (IsProbabilityMeasure.ne_zero _)]
      simp
  | N + 1, f => by
      have hp0 : 0 < p := by linarith [hpq.lt]
      have hq0 : 0 < q := by linarith [hpq.symm.lt]
      have hpq_le : p ≤ q := by
        have hp2' : (1 : ℝ) / 2 ≤ 1 / p := one_div_le_one_div_of_le (by positivity) hp2
        have hinv := hpq.inv_add_inv_eq_one
        rw [← one_div, ← one_div] at hinv
        have hq_inv : 1 / q ≤ (1 : ℝ) / 2 := by linarith
        have hmul := (div_le_iff₀ hq0).1 hq_inv
        linarith
      let ω := I * ↑(√(p - 1))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Bool) 0
      have he : MeasurePreserving e (bernoulliPi (N + 1)) (bernoulliMeasure.prod (bernoulliPi N)) :=
        measurePreserving_piFinSuccAbove (fun _ => bernoulliMeasure) 0
      let K₂ := rademacherKernel ω N
      have hT_eq : ∀ x : Fin (N + 1) → Bool,
          kernelOp (bernoulliPi (N + 1)) (rademacherKernel ω (N + 1)) f x =
            kernelOp (bernoulliMeasure.prod (bernoulliPi N))
              (fun (a : Bool × (Fin N → Bool)) (b : Bool × (Fin N → Bool)) =>
                twoPointKernel ω a.1 b.1 * K₂ a.2 b.2) (f ∘ e.symm) (e x) := by
        intro x
        rw [kernelOp_apply, ← he.symm.integral_comp', kernelOp_apply]
        congr 1; ext ⟨b, u⟩
        have hK_eq : rademacherKernel ω (N + 1) x (e.symm (b, u)) =
            twoPointKernel ω (e x).1 b * K₂ (e x).2 u := by
          rw [rademacherKernel, Fin.prod_univ_succ]
          rfl
        rw [hK_eq]; rfl
      rw [show kernelOp (bernoulliPi (N + 1)) (rademacherKernel ω (N + 1)) f =
          (kernelOp (bernoulliMeasure.prod (bernoulliPi N))
            (fun (a : Bool × (Fin N → Bool)) (b : Bool × (Fin N → Bool)) =>
              twoPointKernel ω a.1 b.1 * K₂ a.2 b.2) (f ∘ e.symm)) ∘ e from funext hT_eq]
      rw [eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable he]
      have h_rhs : eLpNorm (f ∘ e.symm) (ENNReal.ofReal p) (bernoulliMeasure.prod (bernoulliPi N)) =
          eLpNorm f (ENNReal.ofReal p) (bernoulliPi (N + 1)) :=
        eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable he.symm
      rw [← h_rhs]
      simpa using eLpNorm_kernelOp_prod_le hp0 hpq_le (C₁ := 1) (C₂ := 1)
        (μ₁ := bernoulliMeasure) (μ₂ := bernoulliPi N)
        (ν₁ := bernoulliMeasure) (ν₂ := bernoulliPi N)
        Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
        (fun g₁ _ => by simpa using eLpNorm_twoPointOp_le hpq hp2 g₁)
        (fun g₂ _ => by simpa using eLpNorm_rademacherOp_le hpq hp2 N g₂)
        Measurable.of_discrete.aestronglyMeasurable
        (Eventually.of_forall fun _ => Integrable.of_finite)
        (Eventually.of_forall fun _ => Integrable.of_finite)
        (Eventually.of_forall fun _ => Integrable.of_finite)

end RademacherCube

/-! ### Krawtchouk polynomials and their Hermite limit -/

section RademacherKrawtchouk

private def elemSymm (N m : ℕ) (x : Fin N → Bool) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun s => s.card = m),
    ∏ i ∈ s, signVal (x i)

private noncomputable def normSymm (N m : ℕ) (x : Fin N → Bool) : ℝ :=
  (m.factorial : ℝ) * (√(N : ℝ))⁻¹ ^ m * elemSymm N m x

private noncomputable def normRadSum (N : ℕ) (x : Fin N → Bool) : ℝ :=
  (√(N : ℝ))⁻¹ * ∑ i : Fin N, signVal (x i)

private lemma integral_twoPointKernel_bernoulli (ω : ℂ) (a : Bool) :
    ∫ b, twoPointKernel ω a b ∂bernoulliMeasure = 1 := by
  rw [integral_bernoulliMeasure]
  cases a <;> simp [twoPointKernel_apply, signVal, real_smul] <;> ring

private lemma integral_twoPointKernel_mul_signVal (ω : ℂ) (a : Bool) :
    ∫ b, twoPointKernel ω a b * ↑(signVal b) ∂bernoulliMeasure = ω * ↑(signVal a) := by
  rw [integral_bernoulliMeasure]
  cases a <;> simp [twoPointKernel_apply, signVal, real_smul] <;> ring

private lemma rademacherOp_elemSymm (ω : ℂ) (N m : ℕ) (x : Fin N → Bool) :
    kernelOp (bernoulliPi N) (rademacherKernel ω N) (fun y => (elemSymm N m y : ℂ)) x =
      ω ^ m * (elemSymm N m x : ℂ) := by
  rw [kernelOp_apply]
  have hpush (y : Fin N → Bool) :
      rademacherKernel ω N x y * (elemSymm N m y : ℂ) =
        ∑ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun s => s.card = m),
          ∏ i : Fin N, (twoPointKernel ω (x i) (y i) *
            if i ∈ s then (signVal (y i) : ℂ) else 1) := by
    simp only [elemSymm, Complex.ofReal_sum, Complex.ofReal_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, rademacherKernel]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hpush]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun s => s.card = m),
      ∫ y, (∏ i : Fin N, twoPointKernel ω (x i) (y i) *
        if i ∈ s then (signVal (y i) : ℂ) else 1) ∂(bernoulliPi N) =
      ω ^ m * ∏ i ∈ s, (signVal (x i) : ℂ) := by
    intro s hs
    rw [integral_bernoulliPi_prod N
      (fun i b => twoPointKernel ω (x i) b * if i ∈ s then (signVal b : ℂ) else 1)]
    have hfac (i : Fin N) :
        (∫ b, twoPointKernel ω (x i) b *
            if i ∈ s then (signVal b : ℂ) else 1 ∂bernoulliMeasure) =
          if i ∈ s then ω * (signVal (x i) : ℂ) else 1 := by
      split_ifs
      · simpa only [mul_one] using integral_twoPointKernel_mul_signVal ω (x i)
      · simpa only [mul_one] using integral_twoPointKernel_bernoulli ω (x i)
    simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib,
      Finset.prod_const, (Finset.mem_filter.1 hs).2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp only [elemSymm, Complex.ofReal_sum, Complex.ofReal_prod]

private lemma rademacherOp_normSymm (ω : ℂ) (N m : ℕ) (x : Fin N → Bool) :
    kernelOp (bernoulliPi N) (rademacherKernel ω N) (fun y => (normSymm N m y : ℂ)) x =
      ω ^ m * (normSymm N m x : ℂ) := by
  have hconst : kernelOp (bernoulliPi N) (rademacherKernel ω N)
      (fun y => (normSymm N m y : ℂ)) x =
      ↑((m.factorial : ℝ) * (√(N : ℝ))⁻¹ ^ m) *
        kernelOp (bernoulliPi N) (rademacherKernel ω N) (fun y => (elemSymm N m y : ℂ)) x := by
    simp_rw [kernelOp_apply, normSymm, Complex.ofReal_mul]
    rw [← integral_const_mul]
    congr 1; ext y; ring
  rw [hconst, rademacherOp_elemSymm]
  simp only [normSymm, Complex.ofReal_mul]; ring

private lemma elemSymm_zero (N : ℕ) (x : Fin N → Bool) : elemSymm N 0 x = 1 := by
  have hflt : (Finset.univ : Finset (Finset (Fin N))).filter (fun s => s.card = 0) = {∅} := by
    ext s; simp [Finset.card_eq_zero]
  rw [elemSymm, hflt]
  simp

private lemma elemSymm_one (N : ℕ) (x : Fin N → Bool) :
    elemSymm N 1 x = ∑ i : Fin N, signVal (x i) := by
  have hflt : (Finset.univ : Finset (Finset (Fin N))).filter (fun s => s.card = 1) =
      (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N))) := by
    ext s; simp [Finset.card_eq_one, eq_comm]
  rw [elemSymm, hflt, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  simp

private lemma sum_not_mem_elemSymm (N m : ℕ) (x : Fin N → Bool) :
    (∑ i : Fin N, ∑ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter
        (fun s => s.card = m ∧ i ∉ s), signVal (x i) * ∏ j ∈ s, signVal (x j)) =
      (m + 1 : ℝ) * elemSymm N (m + 1) x := by
  let A := ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Finset (Fin N)))).filter
    (fun p : Fin N × Finset (Fin N) => p.2.card = m ∧ p.1 ∉ p.2)
  let B := (Finset.univ : Finset (Finset (Fin N))).filter (fun t => t.card = m + 1)
  have hprod : (∑ i : Fin N, ∑ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter
      (fun s => s.card = m ∧ i ∉ s), signVal (x i) * ∏ j ∈ s, signVal (x j)) =
      ∑ p ∈ A, ∏ j ∈ insert p.1 p.2, signVal (x j) := by
    simp_rw [Finset.sum_filter, ← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.prod_insert (Finset.mem_filter.1 hp).2.2]
  have hmaps : ∀ p ∈ A, insert p.1 p.2 ∈ B := by
    intro ⟨i, s⟩ hp
    simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.card_insert_of_notMem hp.2, hp.1]
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps, elemSymm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htc : t.card = m + 1 := (Finset.mem_filter.1 ht).2
  have hcongr : ∑ p ∈ A with insert p.1 p.2 = t, ∏ j ∈ insert p.1 p.2, signVal (x j) =
      ∑ _p ∈ A with insert _p.1 _p.2 = t, ∏ j ∈ t, signVal (x j) :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  have hcard : (A.filter (fun p => insert p.1 p.2 = t)).card = m + 1 := by
    rw [← htc]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; rw [← (Finset.mem_filter.1 hp).2]; exact Finset.mem_insert_self _ _
    · rintro ⟨i₁, s₁⟩ hp₁ ⟨i₂, s₂⟩ hp₂ (hieq : i₁ = i₂)
      subst hieq
      have h1 := Finset.mem_filter.1 hp₁
      have h2 := Finset.mem_filter.1 hp₂
      have hn1 : i₁ ∉ s₁ := (Finset.mem_filter.1 h1.1).2.2
      have hn2 : i₁ ∉ s₂ := (Finset.mem_filter.1 h2.1).2.2
      have hs : s₁ = s₂ := by
        have hi := congrArg (fun u => Finset.erase u i₁) (h1.2.trans h2.2.symm)
        simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using hi
      exact congrArg (Prod.mk i₁) hs
    · intro i hi
      refine ⟨(i, t.erase i), ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          by rw [Finset.card_erase_of_mem hi, htc, Nat.add_sub_cancel], Finset.notMem_erase _ _⟩,
        Finset.insert_erase hi⟩
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]; norm_cast

private lemma sum_mem_elemSymm (N k : ℕ) (x : Fin N → Bool) :
    (∑ i : Fin N, ∑ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter
        (fun s => s.card = k + 1 ∧ i ∈ s), signVal (x i) * ∏ j ∈ s, signVal (x j)) =
      ((N - k : ℕ) : ℝ) * elemSymm N k x := by
  let A := ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Finset (Fin N)))).filter
    (fun p : Fin N × Finset (Fin N) => p.2.card = k + 1 ∧ p.1 ∈ p.2)
  let B := (Finset.univ : Finset (Finset (Fin N))).filter (fun t => t.card = k)
  have hprod : (∑ i : Fin N, ∑ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter
      (fun s => s.card = k + 1 ∧ i ∈ s), signVal (x i) * ∏ j ∈ s, signVal (x j)) =
      ∑ p ∈ A, ∏ j ∈ p.2.erase p.1, signVal (x j) := by
    simp_rw [Finset.sum_filter, ← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hi : p.1 ∈ p.2 := (Finset.mem_filter.1 hp).2.2
    rw [← Finset.mul_prod_erase p.2 (fun j => signVal (x j)) hi, ← mul_assoc,
      show signVal (x p.1) * signVal (x p.1) = 1 from by cases x p.1 <;> simp [signVal], one_mul]
  have hmaps : ∀ p ∈ A, p.2.erase p.1 ∈ B := by
    intro ⟨i, s⟩ hp
    simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_erase_of_mem hp.2,
      hp.1, Nat.add_sub_cancel]
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps, elemSymm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htc : t.card = k := (Finset.mem_filter.1 ht).2
  have hcongr : ∑ p ∈ A with p.2.erase p.1 = t, ∏ j ∈ p.2.erase p.1, signVal (x j) =
      ∑ _p ∈ A with _p.2.erase _p.1 = t, ∏ j ∈ t, signVal (x j) :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  have hcard : (A.filter (fun p => p.2.erase p.1 = t)).card = N - k := by
    rw [← show tᶜ.card = N - k by rw [Finset.card_compl, Fintype.card_fin, htc]]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_compl, ← (Finset.mem_filter.1 hp).2, Finset.notMem_erase,
        not_false_eq_true]
    · rintro ⟨i₁, s₁⟩ hp₁ ⟨i₂, s₂⟩ hp₂ (hieq : i₁ = i₂)
      subst hieq
      have h1 := Finset.mem_filter.1 hp₁
      have h2 := Finset.mem_filter.1 hp₂
      have hm1 : i₁ ∈ s₁ := (Finset.mem_filter.1 h1.1).2.2
      have hm2 : i₁ ∈ s₂ := (Finset.mem_filter.1 h2.1).2.2
      have hs : s₁ = s₂ := by
        have hi := congrArg (fun u => insert i₁ u) (h1.2.trans h2.2.symm)
        simpa [Finset.insert_erase hm1, Finset.insert_erase hm2] using hi
      exact congrArg (Prod.mk i₁) hs
    · intro i hi
      have hni : i ∉ t := Finset.mem_compl.1 hi
      refine ⟨(i, insert i t), ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          by rw [Finset.card_insert_of_notMem hni, htc], Finset.mem_insert_self _ _⟩,
        Finset.erase_insert hni⟩
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]

private lemma normRadSum_mul_normSymm {N k : ℕ} (hN : 1 ≤ N) (x : Fin N → Bool) :
    normRadSum N x * normSymm N (k + 1) x = normSymm N (k + 2) x +
      ((k + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / N) * normSymm N k x := by
  have hkN_case : k ≤ N ∨ N < k := le_or_gt k N
  have hsum_e : (∑ i : Fin N, signVal (x i)) * elemSymm N (k + 1) x =
      (k + 2 : ℝ) * elemSymm N (k + 2) x + ((N - k : ℕ) : ℝ) * elemSymm N k x := by
    rw [elemSymm, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hsplit : ∀ i : Fin N,
        (∑ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun s => s.card = k + 1),
            signVal (x i) * ∏ j ∈ s, signVal (x j)) =
          (∑ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter
              (fun s => s.card = k + 1 ∧ i ∈ s), signVal (x i) * ∏ j ∈ s, signVal (x j)) +
            (∑ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter
              (fun s => s.card = k + 1 ∧ i ∉ s), signVal (x i) * ∏ j ∈ s, signVal (x j)) := by
      intro i; simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hc : s.card = k + 1 <;> by_cases hi : i ∈ s <;> simp [hc, hi]
    simp_rw [hsplit, Finset.sum_add_distrib, sum_mem_elemSymm, sum_not_mem_elemSymm]
    push_cast; ring
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsq : (√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ ^ (k + 1) = (N : ℝ)⁻¹ * (√(N : ℝ))⁻¹ ^ k := by
    rw [pow_succ', ← mul_assoc]; congr 1
    rw [← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg N)]
  rcases hkN_case with hkN | hgt
  · have hNk : ((N - k : ℕ) : ℝ) / N = 1 - (k : ℝ) / N := by
      rw [Nat.cast_sub hkN]; field_simp
    calc
      normRadSum N x * normSymm N (k + 1) x
          = ((k + 1).factorial : ℝ) * ((√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ ^ (k + 1)) *
              ((∑ i : Fin N, signVal (x i)) * elemSymm N (k + 1) x) := by
        simp only [normRadSum, normSymm]; ring
      _ = ((k + 2).factorial : ℝ) * (√(N : ℝ))⁻¹ ^ (k + 2) * elemSymm N (k + 2) x +
            ((k + 1 : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) / N) *
              ((k.factorial : ℝ) * (√(N : ℝ))⁻¹ ^ k * elemSymm N k x) := by
        rw [hsum_e, mul_add]
        have hsq2 : (√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ ^ (k + 1) = (√(N : ℝ))⁻¹ ^ (k + 2) := by
          rw [pow_succ']; ring
        have hleft : ((k + 1).factorial : ℝ) * ((√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ ^ (k + 1)) *
              ((k + 2 : ℝ) * elemSymm N (k + 2) x) =
            ((k + 2).factorial : ℝ) * (√(N : ℝ))⁻¹ ^ (k + 2) * elemSymm N (k + 2) x := by
          rw [hsq2, Nat.factorial_succ (k + 1)]
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
        have hright : ((k + 1).factorial : ℝ) * ((√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ ^ (k + 1)) *
              (((N - k : ℕ) : ℝ) * elemSymm N k x) =
            ((k + 1 : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) / N) *
              ((k.factorial : ℝ) * (√(N : ℝ))⁻¹ ^ k * elemSymm N k x) := by
          rw [hsq, Nat.factorial_succ k]
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]; ring
        rw [hleft, hright]
      _ = _ := by simp only [normSymm, hNk]
  · have he_zero (m : ℕ) (hm : N < m) : elemSymm N m x = 0 := by
      simp only [elemSymm]
      refine Finset.sum_eq_zero fun s hs => absurd (Finset.mem_filter.1 hs).2 ?_
      have hcard : s.card ≤ N := by simpa using Finset.card_le_univ s
      omega
    simp [normSymm, he_zero k hgt, he_zero (k + 1) (by omega), he_zero (k + 2) (by omega)]

private noncomputable def krawPoly (N : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * krawPoly N (m + 1) -
      Polynomial.C (((m + 1 : ℕ) : ℝ) * (1 - (m : ℝ) / N)) * krawPoly N m

private lemma eval_krawPoly_normRadSum {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Bool) :
    ∀ m : ℕ, (krawPoly N m).eval (normRadSum N x) = normSymm N m x
  | 0 => by simp [krawPoly, normSymm, elemSymm_zero]
  | 1 => by simp [krawPoly, normSymm, normRadSum, elemSymm_one]
  | m + 2 => by
      have ih1 := eval_krawPoly_normRadSum hN x (m + 1)
      have ih0 := eval_krawPoly_normRadSum hN x m
      simp only [krawPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, ih1, ih0, normRadSum_mul_normSymm hN x]
      ring

private lemma krawPoly_natDegree_le (N : ℕ) : ∀ m : ℕ, (krawPoly N m).natDegree ≤ m
  | 0 => by simp [krawPoly]
  | 1 => by simp [krawPoly]
  | m + 2 => by
      have ih1 := krawPoly_natDegree_le N (m + 1)
      have ih0 := krawPoly_natDegree_le N m
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)

private lemma krawPoly_coeff_tendsto :
    ∀ (m k : ℕ), Tendsto (fun N : ℕ => (krawPoly N m).coeff k) atTop
      (𝓝 (((Polynomial.hermite m).map (Int.castRingHom ℝ)).coeff k))
  | 0, k => by simp [krawPoly, Polynomial.hermite_zero]
  | 1, k => by
      have h1 : (Polynomial.hermite 1).map (Int.castRingHom ℝ) = Polynomial.X := by
        rw [Polynomial.hermite_succ, Polynomial.hermite_zero]; simp
      rw [h1]; simp [krawPoly]
  | m + 2, k => by
      have hH : (Polynomial.hermite (m + 2)).map (Int.castRingHom ℝ) =
          Polynomial.X * (Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ) -
            Polynomial.C ((m + 1 : ℕ) : ℝ) *
              (Polynomial.hermite m).map (Int.castRingHom ℝ) := by
        rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
          ← Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.derivative_hermite,
          Polynomial.map_mul, Nat.add_sub_cancel]
        simp
      rw [hH]
      have hc (N : ℕ) : (krawPoly N (m + 2)).coeff k =
          (Polynomial.X * krawPoly N (m + 1)).coeff k -
            (((m + 1 : ℕ) : ℝ) * (1 - (m : ℝ) / N)) * (krawPoly N m).coeff k := by
        simp only [krawPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      simp_rw [hc, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Nat.cast_add, Nat.cast_one]
      have ht_coeff : Tendsto (fun N : ℕ => (((m : ℝ) + 1) * (1 - (m : ℝ) / N))) atTop
          (𝓝 (((m : ℝ) + 1) * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      rw [sub_zero, mul_one] at ht_coeff
      have hx : Tendsto (fun N : ℕ => (Polynomial.X * krawPoly N (m + 1)).coeff k) atTop
          (𝓝 ((Polynomial.X * (Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)).coeff k)) := by
        cases k with
        | zero => simp
        | succ k' =>
            simp only [Polynomial.coeff_X_mul]
            exact krawPoly_coeff_tendsto (m + 1) k'
      exact hx.sub (ht_coeff.mul (krawPoly_coeff_tendsto m k))

private noncomputable def krawApprox (d : ℕ) (c : ℕ → ℂ) (N : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range (d + 1), Polynomial.C (c m) * (krawPoly N m).map Complex.ofRealHom

private lemma rademacherOp_krawApprox (ω : ℂ) (d : ℕ) (c : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Bool) :
    kernelOp (bernoulliPi N) (rademacherKernel ω N)
        (fun y => (krawApprox d c N).eval (normRadSum N y : ℂ)) x =
      (krawApprox d (fun m => ω ^ m * c m) N).eval (normRadSum N x : ℂ) := by
  have heval (a : ℕ → ℂ) (y : Fin N → Bool) :
      (krawApprox d a N).eval (normRadSum N y : ℂ) =
        ∑ m ∈ Finset.range (d + 1), a m * (normSymm N m y : ℂ) := by
    simp only [krawApprox, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      show (normRadSum N y : ℂ) = Complex.ofRealHom (normRadSum N y) from rfl,
      Polynomial.eval_map_apply, eval_krawPoly_normRadSum hN]
    rfl
  simp_rw [heval, kernelOp_apply, Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcm : (fun y => rademacherKernel ω N x y * (c m * (normSymm N m y : ℂ))) =
      fun y => c m * (rademacherKernel ω N x y * (normSymm N m y : ℂ)) := by
    ext y; ring
  rw [hcm, integral_const_mul, ← kernelOp_apply, rademacherOp_normSymm]; ring

private lemma krawApprox_natDegree_le (d : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    (krawApprox d c N).natDegree ≤ d := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_map_le).trans ((krawPoly_natDegree_le N m).trans
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)))

private lemma krawApprox_coeff_tendsto (d : ℕ) (c : ℕ → ℂ) (k : ℕ) :
    Tendsto (fun N : ℕ => (krawApprox d c N).coeff k) atTop
      (𝓝 ((∑ m ∈ Finset.range (d + 1),
        Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)).coeff k)) := by
  simp only [krawApprox, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_map]
  refine tendsto_finsetSum _ fun m _ => tendsto_const_nhds.mul ?_
  have hmap : (Int.castRingHom ℂ) ((Polynomial.hermite m).coeff k) =
      (((Polynomial.hermite m).map (Int.castRingHom ℝ)).coeff k : ℂ) := by
    simp [Polynomial.coeff_map]
  rw [hmap]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (krawPoly_coeff_tendsto m k)

end RademacherKrawtchouk

/-! ### Central limit theorem on polynomials and Beckner's Theorem 2 on polynomials -/

section GaussianCLT

private lemma integral_bernoulliPi_prod_real (N : ℕ) (g : Fin N → Bool → ℝ) :
    ∫ y, (∏ i : Fin N, g i (y i)) ∂(bernoulliPi N) =
      ∏ i : Fin N, ∫ b, g i b ∂bernoulliMeasure := by
  apply Complex.ofReal_injective
  have hL : (↑(∫ y, (∏ i : Fin N, g i (y i)) ∂(bernoulliPi N)) : ℂ) =
      ∫ y, ∏ i : Fin N, (g i (y i) : ℂ) ∂(bernoulliPi N) := by
    change Complex.ofRealCLM (∫ y, (∏ i : Fin N, g i (y i)) ∂(bernoulliPi N)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm Integrable.of_finite]
    simp [Complex.ofReal_prod]
  have hR : (↑(∏ i : Fin N, ∫ b, g i b ∂bernoulliMeasure) : ℂ) =
      ∏ i : Fin N, ∫ b, (g i b : ℂ) ∂bernoulliMeasure := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    change Complex.ofRealCLM (∫ b, g i b ∂bernoulliMeasure) = _
    rw [← Complex.ofRealCLM.integral_comp_comm Integrable.of_finite]
    rfl
  rw [hL, hR]
  exact integral_bernoulliPi_prod N (fun i b => (g i b : ℂ))

private lemma expect_exp_mul_normRadSum_le (s : ℝ) :
    ∀ N : ℕ, Finset.univ.expect (fun x : Fin N → Bool => Real.exp (s * normRadSum N x)) ≤
      Real.exp (s ^ 2 / 2)
  | 0 => by
      have h0 (x : Fin 0 → Bool) : normRadSum 0 x = 0 := by simp [normRadSum]
      simp_rw [h0, mul_zero, Real.exp_zero, Finset.expect_const Finset.univ_nonempty]
      exact Real.one_le_exp (by positivity)
  | n + 1 => by
      rw [← integral_bernoulliPi_eq_expect]
      have hprod (x : Fin (n + 1) → Bool) :
          Real.exp (s * normRadSum (n + 1) x) =
            ∏ i : Fin (n + 1), Real.exp (s * (√(n + 1 : ℝ))⁻¹ * signVal (x i)) := by
        simp only [normRadSum, Finset.mul_sum, Real.exp_sum, Nat.cast_add, Nat.cast_one]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; ring
      simp_rw [hprod]
      rw [integral_bernoulliPi_prod_real (n + 1)
        (fun _ b => Real.exp (s * (√(n + 1 : ℝ))⁻¹ * signVal b))]
      have hfac (i : Fin (n + 1)) :
          ∫ b, Real.exp (s * (√(n + 1 : ℝ))⁻¹ * signVal b) ∂bernoulliMeasure ≤
            Real.exp ((s * (√(n + 1 : ℝ))⁻¹) ^ 2 / 2) := by
        rw [integral_bernoulliMeasure, show signVal false = 1 from by simp [signVal],
          show signVal true = -1 from by simp [signVal], mul_one, mul_neg_one,
          smul_eq_mul, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv, ← Real.cosh_eq]
        exact Real.cosh_le_exp_half_sq _
      have hple : (∏ i : Fin (n + 1),
            ∫ b, Real.exp (s * (√(n + 1 : ℝ))⁻¹ * signVal b) ∂bernoulliMeasure) ≤
          ∏ _i : Fin (n + 1), Real.exp ((s * (√(n + 1 : ℝ))⁻¹) ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
          fun i _ => hfac i
      refine hple.trans_eq ?_
      rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nsmul, nsmul_eq_mul]
      congr 1
      have hnpos : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      push_cast; field_simp

private lemma expect_normRadSum_pow_le (M N : ℕ) :
    Finset.univ.expect (fun x : Fin N → Bool => normRadSum N x ^ (2 * M)) ≤
      2 * ((2 * M).factorial : ℝ) * Real.exp (1 / 2) := by
  have hpt (x : Fin N → Bool) :
      normRadSum N x ^ (2 * M) ≤
        ((2 * M).factorial : ℝ) *
          (Real.exp (1 * normRadSum N x) + Real.exp ((-1) * normRadSum N x)) := by
    have heven : normRadSum N x ^ (2 * M) = |normRadSum N x| ^ (2 * M) := by
      rw [pow_mul, ← sq_abs, ← pow_mul]
    have hfac := Real.pow_div_factorial_le_exp |normRadSum N x| (abs_nonneg _) (2 * M)
    have hpos : (0 : ℝ) < ((2 * M).factorial : ℝ) := by positivity
    have hexp_abs : Real.exp |normRadSum N x| ≤
        Real.exp (1 * normRadSum N x) + Real.exp ((-1) * normRadSum N x) := by
      rcases le_total 0 (normRadSum N x) with hu | hu
      · rw [abs_of_nonneg hu, one_mul]; linarith [Real.exp_pos ((-1) * normRadSum N x)]
      · rw [abs_of_nonpos hu, neg_one_mul]; linarith [Real.exp_pos (1 * normRadSum N x)]
    calc
      normRadSum N x ^ (2 * M) = ((2 * M).factorial : ℝ) *
          (|normRadSum N x| ^ (2 * M) / ((2 * M).factorial : ℝ)) := by
        rw [heven]; field_simp
      _ ≤ ((2 * M).factorial : ℝ) *
            (Real.exp (1 * normRadSum N x) + Real.exp ((-1) * normRadSum N x)) :=
        mul_le_mul_of_nonneg_left (hfac.trans hexp_abs) hpos.le
  rw [← integral_bernoulliPi_eq_expect]
  have hint := integral_mono (μ := bernoulliPi N) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite] at hint
  simp_rw [integral_bernoulliPi_eq_expect] at hint ⊢
  simp only [one_mul, neg_one_mul] at hint
  have h1 := expect_exp_mul_normRadSum_le 1 N
  have h2 := expect_exp_mul_normRadSum_le (-1) N
  norm_num at h1 h2
  nlinarith [show (0 : ℝ) ≤ ((2 * M).factorial : ℝ) by positivity]

private lemma integrable_gaussianReal_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → E} :
    Integrable g (gaussianReal μ v) ↔
      Integrable (fun x => gaussianPDFReal μ v x • g x) volume := by
  simp [gaussianReal, hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]

private lemma integrable_pow_two_stdGaussian (k : ℕ) :
    Integrable (fun z : ℝ => z ^ (2 * k)) stdGaussian := by
  rw [stdGaussian, integrable_gaussianReal_iff one_ne_zero]
  have hk : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  have hbase := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2⁻¹)
    (s := ((2 * k : ℕ) : ℝ)) hk).const_mul (√(2 * π))⁻¹
  refine hbase.congr (Eventually.of_forall fun z => ?_)
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, smul_eq_mul, Real.rpow_natCast]
  rw [show -(z - 0) ^ 2 / 2 = -2⁻¹ * z ^ 2 by ring]
  ring

private lemma norm_poly_eval_le (R : ℂ[X]) (d : ℕ) (hd : R.natDegree ≤ d) (z : ℝ) :
    ‖R.eval (z : ℂ)‖ ≤ (∑ k ∈ Finset.range (d + 1), ‖R.coeff k‖) * (1 + |z| ^ d) := by
  have hlt : R.natDegree < d + 1 := Nat.lt_succ_of_le hd
  rw [Polynomial.eval_eq_sum_range' hlt]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hpow : |z| ^ k ≤ 1 + |z| ^ d := by
    rcases le_total |z| 1 with h1 | h1
    · linarith [pow_le_one₀ (abs_nonneg z) h1 (n := k), pow_nonneg (abs_nonneg z) d]
    · linarith [pow_le_pow_right₀ h1 hk_le]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)

private lemma pow_add_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  calc
    (a + b) ^ k ≤ (2 * max a b) ^ k :=
      pow_le_pow_left₀ (add_nonneg ha hb)
        (by rcases le_total a b with h | h <;> simp [h] <;> linarith) k
    _ = 2 ^ k * (max a b) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (a ^ k + b ^ k) :=
      mul_le_mul_of_nonneg_left (by rcases le_total a b with h | h <;>
        simp [h, pow_nonneg ha, pow_nonneg hb]) (by positivity)

private lemma poly_norm_rpow_le (R : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ z : ℝ, ‖R.eval (z : ℂ)‖ ^ r ≤ C * (1 + z ^ (2 * M)) := by
  set B := ∑ k ∈ Finset.range (R.natDegree + 1), ‖R.coeff k‖
  set m := Nat.ceil r
  refine ⟨B ^ r * 2 ^ m * 2, R.natDegree * m, by positivity, fun z => ?_⟩
  have h1 : ‖R.eval (z : ℂ)‖ ≤ B * (1 + |z| ^ R.natDegree) :=
    norm_poly_eval_le R R.natDegree le_rfl z
  have h2 : ‖R.eval (z : ℂ)‖ ^ r ≤ B ^ r * (1 + |z| ^ R.natDegree) ^ r := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) h1 hr
  have h3 : (1 + |z| ^ R.natDegree) ^ r ≤ (1 + |z| ^ R.natDegree) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [pow_nonneg (abs_nonneg z) R.natDegree])
      (Nat.le_ceil r)
  have h4 : (1 + |z| ^ R.natDegree) ^ m ≤ 2 ^ m * (1 + (|z| ^ R.natDegree) ^ m) := by
    simpa [one_pow] using pow_add_le_two_pow zero_le_one (pow_nonneg (abs_nonneg z) R.natDegree) m
  have h5 : (|z| ^ R.natDegree) ^ m ≤ 1 + z ^ (2 * (R.natDegree * m)) := by
    rw [← pow_mul]
    set k := R.natDegree * m
    rcases le_total |z| 1 with hle | hge
    · linarith [pow_le_one₀ (abs_nonneg z) hle (n := k), (even_two_mul k).pow_nonneg z]
    · have hp := pow_le_pow_right₀ hge (by omega : k ≤ 2 * k)
      have hsq : |z| ^ (2 * k) = z ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
      linarith [hp, hsq]
  rw [Real.rpow_natCast] at h3
  have hB : 0 ≤ B ^ r := by positivity
  have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
  have h5' : 1 + (|z| ^ R.natDegree) ^ m ≤ 2 * (1 + z ^ (2 * (R.natDegree * m))) := by
    linarith [h5, (even_two_mul (R.natDegree * m)).pow_nonneg z]
  have h45 : (1 + |z| ^ R.natDegree) ^ m ≤ 2 ^ m * 2 * (1 + z ^ (2 * (R.natDegree * m))) := by
    nlinarith [h4, h5', h2m]
  have h35 : (1 + |z| ^ R.natDegree) ^ r ≤ 2 ^ m * 2 * (1 + z ^ (2 * (R.natDegree * m))) :=
    h3.trans h45
  nlinarith [mul_le_mul_of_nonneg_left h35 hB]

private lemma integrable_poly_norm_rpow_stdGaussian (R : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z : ℝ => ‖R.eval (z : ℂ)‖ ^ r) stdGaussian := by
  obtain ⟨C, M, _, hbound⟩ := poly_norm_rpow_le R hr
  have hint : Integrable (fun z : ℝ => C * (1 + z ^ (2 * M))) stdGaussian :=
    ((integrable_const 1).add (integrable_pow_two_stdGaussian M)).const_mul C
  refine hint.mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((R.continuous.comp Complex.continuous_ofReal).norm.rpow_const
      (fun _ => Or.inr hr)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hbound z

theorem memLp_poly_stdGaussian (R : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    MemLp (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r) stdGaussian := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ => R.eval (z : ℂ)) stdGaussian :=
    (R.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
  have hf := (integrable_poly_norm_rpow_stdGaussian R hr.le).hasFiniteIntegral
  have hlint : ∫⁻ z : ℝ, ‖R.eval (z : ℂ)‖ₑ ^ r ∂stdGaussian < ∞ := by
    have hcongr : (fun z : ℝ => ‖‖R.eval (z : ℂ)‖ ^ r‖ₑ) =
        fun z : ℝ => ‖R.eval (z : ℂ)‖ₑ ^ r := by
      ext z
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
        ← toReal_eNorm (R.eval (z : ℂ)), ENNReal.ofReal_toReal eNorm_ne_top]
    simpa [HasFiniteIntegral, hcongr] using hf
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top hmeas).2 ?_
  simpa [ENNReal.toReal_ofReal hr.le] using hlint

private lemma eLpNorm_poly_stdGaussian_eq (R : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    (eLpNorm (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r) stdGaussian).toReal =
      (∫ z : ℝ, ‖R.eval (z : ℂ)‖ ^ r ∂stdGaussian) ^ r⁻¹ := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ => R.eval (z : ℂ)) stdGaussian :=
    (R.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hr.le]

private lemma rpow_sub_min_le {f B : ℝ} (hf : 0 ≤ f) (hB : 0 < B) :
    |f - min f B| ≤ f ^ 2 / B := by
  rw [abs_of_nonneg (sub_nonneg.2 (min_le_left f B)), le_div_iff₀ hB]
  rcases le_total f B with h | h
  · rw [min_eq_left h, sub_self, zero_mul]; exact sq_nonneg f
  · rw [min_eq_right h]; nlinarith

private lemma expect_rpow_norm_poly_tail_le (f : ℝ → ℝ) (hf_nonneg : ∀ z, 0 ≤ f z)
    (K B : ℝ) (hK : 0 ≤ K) (hB : 0 < B) (M : ℕ)
    (hsq : ∀ z, f z ^ 2 ≤ K * (1 + z ^ (2 * (2 * M)))) (N : ℕ) :
    |Finset.univ.expect (fun x : Fin N → Bool => f (normRadSum N x)) -
        Finset.univ.expect (fun x : Fin N → Bool => min (f (normRadSum N x)) B)| ≤
      (K / B) * (1 + 2 * ((4 * M).factorial : ℝ) * Real.exp (1 / 2)) := by
  rw [← integral_bernoulliPi_eq_expect, ← integral_bernoulliPi_eq_expect,
    ← integral_sub Integrable.of_finite Integrable.of_finite, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt (x : Fin N → Bool) :
      ‖f (normRadSum N x) - min (f (normRadSum N x)) B‖ ≤
        (K / B) * (1 + normRadSum N x ^ (2 * (2 * M))) := by
    rw [Real.norm_eq_abs]
    refine (rpow_sub_min_le (hf_nonneg _) hB).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hsq _) hB.le
  have hint := integral_mono (μ := bernoulliPi N) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul, integral_add (integrable_const 1) Integrable.of_finite,
    integral_const, probReal_univ, one_smul] at hint
  simp_rw [integral_bernoulliPi_eq_expect] at hint
  have hpow := expect_normRadSum_pow_le (2 * M) N
  rw [show 2 * (2 * M) = 4 * M by ring] at hint hpow
  rw [integral_bernoulliPi_eq_expect]
  exact hint.trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hK hB.le))

private lemma integral_rpow_norm_poly_tail_le (R : ℂ[X]) {r : ℝ} (hr : 0 ≤ r)
    (K B : ℝ) (hB : 0 < B) (M : ℕ)
    (hsq : ∀ z : ℝ, (‖R.eval (z : ℂ)‖ ^ r) ^ 2 ≤ K * (1 + z ^ (2 * (2 * M)))) :
    |∫ z, ‖R.eval (z : ℂ)‖ ^ r ∂stdGaussian -
        ∫ z, min (‖R.eval (z : ℂ)‖ ^ r) B ∂stdGaussian| ≤
      (K / B) * ∫ z, (1 + z ^ (2 * (2 * M))) ∂stdGaussian := by
  set f : ℝ → ℝ := fun z => ‖R.eval (z : ℂ)‖ ^ r
  have hf_cont : Continuous f :=
    (R.continuous.comp Complex.continuous_ofReal).norm.rpow_const (fun _ => Or.inr hr)
  have hf_nonneg (z : ℝ) : 0 ≤ f z := Real.rpow_nonneg (norm_nonneg _) _
  have hf_int := integrable_poly_norm_rpow_stdGaussian R hr
  have hmin_int : Integrable (fun z : ℝ => min (f z) B) stdGaussian := by
    refine (integrable_const B).mono' (hf_cont.min continuous_const).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (le_min (hf_nonneg z) hB.le)]
    exact min_le_right _ _
  have hgauss_int : Integrable (fun z : ℝ => 1 + z ^ (2 * (2 * M))) stdGaussian :=
    (integrable_const 1).add (integrable_pow_two_stdGaussian (2 * M))
  rw [← integral_sub hf_int hmin_int, ← Real.norm_eq_abs (∫ z, f z - min (f z) B ∂stdGaussian)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt (z : ℝ) : ‖f z - min (f z) B‖ ≤ (K / B) * (1 + z ^ (2 * (2 * M))) := by
    rw [Real.norm_eq_abs]
    refine (rpow_sub_min_le (hf_nonneg z) hB).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hsq z) hB.le
  refine (integral_mono (hf_int.sub hmin_int).norm (hgauss_int.const_mul _) hpt).trans_eq ?_
  rw [integral_const_mul]

private lemma tendsto_expect_rpow_norm_poly_fixed (R : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun N : ℕ => Finset.univ.expect
        (fun x : Fin N → Bool => ‖R.eval (normRadSum N x : ℂ)‖ ^ r))
      atTop (𝓝 (∫ z : ℝ, ‖R.eval (z : ℂ)‖ ^ r ∂stdGaussian)) := by
  set f : ℝ → ℝ := fun z => ‖R.eval (z : ℂ)‖ ^ r
  have hf_cont : Continuous f :=
    (R.continuous.comp Complex.continuous_ofReal).norm.rpow_const (fun _ => Or.inr hr)
  have hf_nonneg (z : ℝ) : 0 ≤ f z := Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨C, M, _, hbound⟩ := poly_norm_rpow_le R hr
  have hsq_bound (z : ℝ) : f z ^ 2 ≤ C ^ 2 * 4 * (1 + z ^ (2 * (2 * M))) := by
    have hp := pow_le_pow_left₀ (hf_nonneg z) (hbound z) 2
    have ha := pow_add_le_two_pow zero_le_one (even_two_mul M |>.pow_nonneg z) 2
    rw [mul_pow] at hp
    have hz : (z ^ (2 * M)) ^ 2 = z ^ (2 * (2 * M)) := by rw [← pow_mul]; ring_nf
    rw [one_pow, hz] at ha
    have hp' := mul_le_mul_of_nonneg_left ha (sq_nonneg C)
    have h_eq : C ^ 2 * (2 ^ 2 * (1 + z ^ (2 * (2 * M)))) =
        C ^ 2 * 4 * (1 + z ^ (2 * (2 * M))) := by ring
    linarith [hp, hp', h_eq]
  set K := C ^ 2 * 4
  have hK : 0 ≤ K := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C1 := K * (1 + 2 * ((4 * M).factorial : ℝ) * Real.exp (1 / 2))
  set C2 := K * ∫ z, (1 + z ^ (2 * (2 * M))) ∂stdGaussian
  have hC1 : 0 ≤ C1 := by positivity
  have hpos_int : 0 ≤ ∫ z, (1 + z ^ (2 * (2 * M))) ∂stdGaussian :=
    integral_nonneg (fun z =>
      show (0 : ℝ) ≤ 1 + z ^ (2 * (2 * M)) by linarith [(even_two_mul (2 * M)).pow_nonneg z])
  have hC2 : 0 ≤ C2 := mul_nonneg hK hpos_int
  obtain ⟨B, hB1, hB_le1, hB_le2⟩ : ∃ B : ℝ, 0 < B ∧ C1 / B < ε / 3 ∧ C2 / B < ε / 3 := by
    refine ⟨max 1 ((max C1 C2 + 1) * 3 / ε), by positivity, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      have hmax : (max C1 C2 + 1) * 3 / ε ≤ max 1 ((max C1 C2 + 1) * 3 / ε) := le_max_right _ _
      have hle : C1 < (max C1 C2 + 1) * 3 / ε * (ε / 3) := by
        have : (max C1 C2 + 1) * 3 / ε * (ε / 3) = max C1 C2 + 1 := by field_simp
        linarith [le_max_left C1 C2]
      nlinarith [show (0 : ℝ) < ε / 3 by positivity]
    · rw [div_lt_iff₀ (by positivity)]
      have hmax : (max C1 C2 + 1) * 3 / ε ≤ max 1 ((max C1 C2 + 1) * 3 / ε) := le_max_right _ _
      have hle : C2 < (max C1 C2 + 1) * 3 / ε * (ε / 3) := by
        have : (max C1 C2 + 1) * 3 / ε * (ε / 3) = max C1 C2 + 1 := by field_simp
        linarith [le_max_right C1 C2]
      nlinarith [show (0 : ℝ) < ε / 3 by positivity]
  let gB : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => min (f z) B, hf_cont.min continuous_const⟩ B fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [le_min (hf_nonneg x) hB1.le, min_le_right (f x) B,
        le_min (hf_nonneg y) hB1.le, min_le_right (f y) B]
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (tendsto_expect_inv_sqrt_mul_sum_signVal gB) (ε / 3)
    (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have h1 := expect_rpow_norm_poly_tail_le f hf_nonneg K B hK hB1 M hsq_bound N
  have h2 := integral_rpow_norm_poly_tail_le R hr K B hB1 M hsq_bound
  have h3 := hN0 N hN
  have hgB_eq : (fun x : Fin N → Bool => gB ((√↑N)⁻¹ * ∑ i : Fin N, signVal (x i))) =
      fun x : Fin N → Bool => min (f (normRadSum N x)) B := by
    ext x; simp [gB, normRadSum]
  rw [hgB_eq, Real.dist_eq] at h3
  have hgB_int : (∫ z, gB z ∂gaussianReal 0 1) = ∫ z, min (f z) B ∂stdGaussian := rfl
  rw [hgB_int] at h3
  rw [Real.dist_eq]
  have ht1 : (K / B) * (1 + 2 * ((4 * M).factorial : ℝ) * Real.exp (1 / 2)) = C1 / B := by
    dsimp [C1]; ring
  have ht2 : (K / B) * ∫ z, (1 + z ^ (2 * (2 * M))) ∂stdGaussian = C2 / B := by
    dsimp [C2]; ring
  rw [ht1] at h1
  rw [ht2, abs_sub_comm] at h2
  have htri1 := abs_sub_le (Finset.univ.expect fun x => ‖R.eval (normRadSum N x : ℂ)‖ ^ r)
    (Finset.univ.expect fun x => min (‖R.eval (normRadSum N x : ℂ)‖ ^ r) B)
    (∫ z, ‖R.eval (z : ℂ)‖ ^ r ∂stdGaussian)
  have htri2 := abs_sub_le
    (Finset.univ.expect fun x => min (‖R.eval (normRadSum N x : ℂ)‖ ^ r) B)
    (∫ z, min (‖R.eval (z : ℂ)‖ ^ r) B ∂stdGaussian)
    (∫ z, ‖R.eval (z : ℂ)‖ ^ r ∂stdGaussian)
  linarith

private lemma eLpNorm_normRadSum_rpow_bounded (d : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (eLpNorm (fun x : Fin N → Bool => ((1 + |normRadSum N x| ^ d : ℝ) : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)).toReal ≤ C := by
  set m := Nat.ceil r + 1
  have hm_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hrm : r ≤ 2 * (m : ℝ) := by
    have h1 := Nat.le_ceil r
    have h2 : (0 : ℝ) ≤ (Nat.ceil r : ℝ) := Nat.cast_nonneg _
    dsimp only [m]; push_cast; linarith
  set C := 2 * (1 + 2 * ((2 * (m * d)).factorial : ℝ) * Real.exp (1 / 2)) ^ ((2 * m : ℝ)⁻¹)
  refine ⟨C, by positivity, fun N => ?_⟩
  have hle_exp : eLpNorm (fun x : Fin N → Bool => ((1 + |normRadSum N x| ^ d : ℝ) : ℂ))
      (ENNReal.ofReal r) (bernoulliPi N) ≤
      eLpNorm (fun x : Fin N → Bool => ((1 + |normRadSum N x| ^ d : ℝ) : ℂ))
        (ENNReal.ofReal (2 * (m : ℝ))) (bernoulliPi N) :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hrm)
  have hlt_exp : eLpNorm (fun x : Fin N → Bool => ((1 + |normRadSum N x| ^ d : ℝ) : ℂ))
      (ENNReal.ofReal (2 * (m : ℝ))) (bernoulliPi N) ≠ ∞ :=
    (eLpNorm_lt_top_of_finite Measurable.of_discrete.aestronglyMeasurable).ne
  have htoReal : (eLpNorm (fun x : Fin N → Bool => ((1 + |normRadSum N x| ^ d : ℝ) : ℂ))
      (ENNReal.ofReal r) (bernoulliPi N)).toReal ≤
      (eLpNorm (fun x : Fin N → Bool => ((1 + |normRadSum N x| ^ d : ℝ) : ℂ))
        (ENNReal.ofReal (2 * (m : ℝ))) (bernoulliPi N)).toReal :=
    ENNReal.toReal_mono hlt_exp hle_exp
  refine htoReal.trans ?_
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hm_pos).ne'
    ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable,
    ENNReal.toReal_ofReal hm_pos.le]
  have hpt (x : Fin N → Bool) :
      ‖((1 + |normRadSum N x| ^ d : ℝ) : ℂ)‖ ^ (2 * (m : ℝ)) ≤
        2 ^ (2 * m) * (1 + normRadSum N x ^ (2 * (m * d))) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have ha := pow_add_le_two_pow zero_le_one (pow_nonneg (abs_nonneg (normRadSum N x)) d)
      (2 * m)
    rw [one_pow, ← pow_mul (|normRadSum N x|) d (2 * m),
      show d * (2 * m) = 2 * (m * d) by ring] at ha
    have heven : |normRadSum N x| ^ (2 * (m * d)) = normRadSum N x ^ (2 * (m * d)) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [heven] at ha
    exact ha
  have hint := integral_mono (μ := bernoulliPi N) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul, integral_add (integrable_const 1) Integrable.of_finite, integral_const,
    probReal_univ, one_smul] at hint
  simp_rw [integral_bernoulliPi_eq_expect] at hint
  have hpow := expect_normRadSum_pow_le (m * d) N
  have hmul_le : (∫ x : Fin N → Bool,
        ‖((1 + |normRadSum N x| ^ d : ℝ) : ℂ)‖ ^ (2 * (m : ℝ)) ∂bernoulliPi N) ≤
      (2 : ℝ) ^ (2 * m) * (1 + 2 * ((2 * (m * d)).factorial : ℝ) * Real.exp (1 / 2)) := by
    rw [integral_bernoulliPi_eq_expect]
    exact hint.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    hmul_le (inv_nonneg.2 hm_pos.le)
  refine hrpow.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) (2 * m),
    ← Real.rpow_mul (by positivity), show ((2 * m : ℕ) : ℝ) * (2 * (m : ℝ))⁻¹ = 1 by
      push_cast; exact mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]

private lemma eLpNorm_poly_diff_normRadSum_le (R R' : ℂ[X]) (d : ℕ)
    (hR : R.natDegree ≤ d) (hR' : R'.natDegree ≤ d) {r C : ℝ} (hr : 1 ≤ r)
    (hCbound : ∀ N, (eLpNorm (fun x : Fin N → Bool => ((1 + |normRadSum N x| ^ d : ℝ) : ℂ))
      (ENNReal.ofReal r) (bernoulliPi N)).toReal ≤ C) (N : ℕ) :
    |(eLpNorm (fun x : Fin N → Bool => R'.eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)).toReal -
      (eLpNorm (fun x : Fin N → Bool => R.eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)).toReal| ≤
      (∑ k ∈ Finset.range (d + 1), ‖R'.coeff k - R.coeff k‖) * C := by
  set ε := ∑ k ∈ Finset.range (d + 1), ‖R'.coeff k - R.coeff k‖
  have hsub_deg : (R' - R).natDegree ≤ d := (Polynomial.natDegree_sub_le _ _).trans (max_le hR' hR)
  have hpt_le (x : Fin N → Bool) :
      ‖R'.eval (normRadSum N x : ℂ) - R.eval (normRadSum N x : ℂ)‖ ≤
        ‖(ε : ℂ) * ((1 + |normRadSum N x| ^ d : ℝ) : ℂ)‖ := by
    rw [← Polynomial.eval_sub]
    have h1 := norm_poly_eval_le (R' - R) d hsub_deg (normRadSum N x)
    simp only [Polynomial.coeff_sub] at h1
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    exact h1
  have h_eLp_sub :
      eLpNorm (fun x : Fin N → Bool =>
          R'.eval (normRadSum N x : ℂ) - R.eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N) ≤
      ENNReal.ofReal ε * eLpNorm
        (fun x : Fin N → Bool => ((1 + |normRadSum N x| ^ d : ℝ) : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N) := by
    refine (eLpNorm_mono_ae Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall hpt_le)).trans ?_
    rw [show (fun x : Fin N → Bool => (ε : ℂ) * ((1 + |normRadSum N x| ^ d : ℝ) : ℂ)) =
      (ε : ℂ) • (fun x => ((1 + |normRadSum N x| ^ d : ℝ) : ℂ)) from rfl]
    refine eLpNorm_const_smul_le.trans_eq ?_
    rw [← ENNReal.ofReal_toReal (eNorm_ne_top : ‖(ε : ℂ)‖ₑ ≠ ⊤), toReal_eNorm,
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  have hr1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have htri1 :
      eLpNorm (fun x => R'.eval (normRadSum N x : ℂ)) (ENNReal.ofReal r) (bernoulliPi N) ≤
        eLpNorm (fun x => R.eval (normRadSum N x : ℂ)) (ENNReal.ofReal r) (bernoulliPi N) +
          eLpNorm (fun x => R'.eval (normRadSum N x : ℂ) - R.eval (normRadSum N x : ℂ))
            (ENNReal.ofReal r) (bernoulliPi N) := by
    rw [show (fun x : Fin N → Bool => R'.eval (normRadSum N x : ℂ)) =
      (fun x => R.eval (normRadSum N x : ℂ)) +
        (fun x => R'.eval (normRadSum N x : ℂ) - R.eval (normRadSum N x : ℂ)) from
      funext fun x => by simp]
    exact eLpNorm_add_le hr1
  have htri2 :
      eLpNorm (fun x => R.eval (normRadSum N x : ℂ)) (ENNReal.ofReal r) (bernoulliPi N) ≤
        eLpNorm (fun x => R'.eval (normRadSum N x : ℂ)) (ENNReal.ofReal r) (bernoulliPi N) +
          eLpNorm (fun x => R'.eval (normRadSum N x : ℂ) - R.eval (normRadSum N x : ℂ))
            (ENNReal.ofReal r) (bernoulliPi N) := by
    rw [show (fun x : Fin N → Bool => R.eval (normRadSum N x : ℂ)) =
      (fun x => R'.eval (normRadSum N x : ℂ)) +
        -(fun x => R'.eval (normRadSum N x : ℂ) - R.eval (normRadSum N x : ℂ)) from
      funext fun x => by simp]
    exact (eLpNorm_add_le hr1).trans_eq (by rw [eLpNorm_neg])
  have hlt1 : ∀ (g : (Fin N → Bool) → ℂ),
      eLpNorm g (ENNReal.ofReal r) (bernoulliPi N) ≠ ∞ := fun g =>
    (eLpNorm_lt_top_of_finite Measurable.of_discrete.aestronglyMeasurable).ne
  have hm1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hlt1 _, hlt1 _⟩) htri1
  have hm2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hlt1 _, hlt1 _⟩) htri2
  rw [ENNReal.toReal_add (hlt1 _) (hlt1 _)] at hm1 hm2
  have hm3 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hlt1 (fun x => ((1 + |normRadSum N x| ^ d : ℝ) : ℂ))))
    h_eLp_sub
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    at hm3
  have hε0 : 0 ≤ ε := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hm4 := mul_le_mul_of_nonneg_left (hCbound N) hε0
  have hm34 : (eLpNorm (fun x : Fin N → Bool =>
        R'.eval (normRadSum N x : ℂ) - R.eval (normRadSum N x : ℂ))
      (ENNReal.ofReal r) (bernoulliPi N)).toReal ≤ ε * C := hm3.trans hm4
  rw [abs_sub_le_iff]; constructor <;> linarith

private lemma tendsto_eLpNorm_poly_coeff (R : ℂ[X]) (R_N : ℕ → ℂ[X]) (d : ℕ)
    (hR : R.natDegree ≤ d) (hRN : ∀ N, (R_N N).natDegree ≤ d)
    (ht : ∀ k ∈ Finset.range (d + 1), Tendsto (fun N => (R_N N).coeff k) atTop (𝓝 (R.coeff k)))
    {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun N : ℕ => (eLpNorm (fun x : Fin N → Bool => (R_N N).eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)).toReal)
      atTop
      (𝓝 ((eLpNorm (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r) stdGaussian).toReal)) := by
  have hr0 : 0 < r := by linarith
  have hfixed : Tendsto (fun N : ℕ =>
      (eLpNorm (fun x : Fin N → Bool => R.eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)).toReal)
      atTop
      (𝓝 ((eLpNorm (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r) stdGaussian).toReal)) := by
    have hnorm (N : ℕ) :
        (eLpNorm (fun x : Fin N → Bool => R.eval (normRadSum N x : ℂ))
            (ENNReal.ofReal r) (bernoulliPi N)).toReal =
          (Finset.univ.expect
            (fun x : Fin N → Bool => ‖R.eval (normRadSum N x : ℂ)‖ ^ r)) ^ r⁻¹ := by
      rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hr0).ne'
        ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable,
        ENNReal.toReal_ofReal hr0.le, integral_bernoulliPi_eq_expect]
    simp_rw [hnorm, eLpNorm_poly_stdGaussian_eq R hr0]
    exact (tendsto_expect_rpow_norm_poly_fixed R hr0.le).rpow_const (Or.inr (by positivity))
  obtain ⟨C, _, hCbound⟩ := eLpNorm_normRadSum_rpow_bounded d hr
  set ε : ℕ → ℝ := fun N => ∑ k ∈ Finset.range (d + 1), ‖(R_N N).coeff k - R.coeff k‖
  have hε : Tendsto (fun N => ε N * C) atTop (𝓝 (0 * C)) := by
    refine Tendsto.mul ?_ tendsto_const_nhds
    have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range (d + 1), 0 := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k hk => ?_
    simpa [sub_self] using ((ht k hk).sub_const (R.coeff k)).norm
  rw [zero_mul] at hε
  have hdiff (N : ℕ) := eLpNorm_poly_diff_normRadSum_le R (R_N N) d hR (hRN N) hr hCbound N
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hfixed.sub hε) (by simpa using hfixed.add hε)
    (Eventually.of_forall fun N => by linarith [(abs_le.1 (hdiff N)).1])
    (Eventually.of_forall fun N => by linarith [(abs_le.1 (hdiff N)).2])

private lemma mehlerOp_hermite_sum (r x : ℝ) (d : ℕ) (c : ℕ → ℂ) :
    mehlerOp (I * ↑r) (fun y => (∑ m ∈ Finset.range (d + 1),
        Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (y : ℂ)) x =
      (∑ m ∈ Finset.range (d + 1), Polynomial.C ((I * ↑r) ^ m * c m) *
        (Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (x : ℂ) := by
  induction d with
  | zero =>
      conv_lhs => arg 2; ext y; rw [Finset.sum_range_one]
      rw [Finset.sum_range_one]
      simp only [Polynomial.hermite_zero, eq_intCast, Int.cast_one,
        Polynomial.map_one, pow_zero, one_mul]
      rw [← Polynomial.smul_eq_C_mul, mehlerOp_smul_poly]
      simp only [Polynomial.eval_smul, Polynomial.eval_one, smul_eq_mul,
        mehlerOp_one, mul_one]
  | succ d ih =>
      conv_lhs => arg 2; ext y; rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ, Polynomial.eval_add]
      rw [mehlerOp_add_poly, ih]
      congr 1
      have hterm := mehlerOp_smul_poly r x (c (d + 1))
        ((Polynomial.hermite (d + 1)).map (Int.castRingHom ℂ))
      rw [Polynomial.smul_eq_C_mul, mehlerOp_hermite] at hterm
      rw [hterm, Polynomial.eval_mul, Polynomial.eval_C]
      ring

/-- **Beckner's Theorem 2 on polynomials** ([Beckner1975], eqs. `[7]`–`[8]`): for `1 < p ≤ 2`
with Hölder conjugate `q` and `ω = I * √(p - 1)`, the Mehler operator `mehlerOp ω` is a
contraction from `L^p(stdGaussian)` to `L^q(stdGaussian)` on complex polynomials. -/
theorem eLpNorm_mehlerOp_poly_le {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    eLpNorm (mehlerOp (I * ↑(√(p - 1))) (fun y => P.eval (y : ℂ)))
        (ENNReal.ofReal q) stdGaussian ≤
      eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) stdGaussian := by
  obtain ⟨c, hc⟩ := exists_hermite_coeff P
  set d := P.natDegree
  set ω := I * (√(p - 1) : ℂ)
  set P_herm : ℂ[X] := ∑ m ∈ Finset.range (d + 1),
    Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)
  set Q_herm : ℂ[X] := ∑ m ∈ Finset.range (d + 1),
    Polynomial.C (ω ^ m * c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)
  have hP_eval (z : ℂ) : P_herm.eval z = P.eval z := by
    simp [P_herm, Polynomial.eval_finsetSum, hc]
  have hQ_eval (x : ℝ) :
      mehlerOp ω (fun y => P.eval (y : ℂ)) x = Q_herm.eval (x : ℂ) := by
    have heq : (fun y : ℝ => P.eval (y : ℂ)) = fun y : ℝ => P_herm.eval ↑y :=
      funext fun y => (hP_eval (y : ℂ)).symm
    rw [heq]
    exact mehlerOp_hermite_sum (√(p - 1)) x d c
  have hP_deg : P_herm.natDegree ≤ d := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [(Polynomial.hermite_monic m).natDegree_map, Polynomial.natDegree_hermite]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hQ_deg : Q_herm.natDegree ≤ d := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [(Polynomial.hermite_monic m).natDegree_map, Polynomial.natDegree_hermite]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hrad (N : ℕ) (hN : 1 ≤ N) :
      (eLpNorm (fun x : Fin N → Bool => (krawApprox d (fun m => ω ^ m * c m) N).eval
          (normRadSum N x : ℂ)) (ENNReal.ofReal q) (bernoulliPi N)).toReal ≤
        (eLpNorm (fun x : Fin N → Bool => (krawApprox d c N).eval
          (normRadSum N x : ℂ)) (ENNReal.ofReal p) (bernoulliPi N)).toReal := by
    have hlt_p : eLpNorm (fun x : Fin N → Bool => (krawApprox d c N).eval (normRadSum N x : ℂ))
        (ENNReal.ofReal p) (bernoulliPi N) ≠ ∞ :=
      (eLpNorm_lt_top_of_finite Measurable.of_discrete.aestronglyMeasurable).ne
    refine ENNReal.toReal_mono hlt_p ?_
    have hfun := funext fun x => (rademacherOp_krawApprox ω d c hN x).symm
    rw [hfun]
    exact eLpNorm_rademacherOp_le hpq hp2 N _
  have hq1 : 1 ≤ q := by linarith [hpq.symm.lt]
  have hp1' : 1 ≤ p := hp1.le
  have htL := tendsto_eLpNorm_poly_coeff Q_herm (krawApprox d (fun m => ω ^ m * c m)) d hQ_deg
    (krawApprox_natDegree_le d _) (fun k _ => krawApprox_coeff_tendsto d _ k) hq1
  have htR := tendsto_eLpNorm_poly_coeff P_herm (krawApprox d c) d hP_deg
    (krawApprox_natDegree_le d c) (fun k _ => krawApprox_coeff_tendsto d c k) hp1'
  have htoReal : (eLpNorm (fun z : ℝ => Q_herm.eval (z : ℂ))
        (ENNReal.ofReal q) stdGaussian).toReal ≤
      (eLpNorm (fun z : ℝ => P_herm.eval (z : ℂ)) (ENNReal.ofReal p) stdGaussian).toReal :=
    le_of_tendsto_of_tendsto htL htR (eventually_atTop.2 ⟨1, hrad⟩)
  have hL_lt : eLpNorm (fun z : ℝ => Q_herm.eval (z : ℂ))
      (ENNReal.ofReal q) stdGaussian < ∞ :=
    (memLp_poly_stdGaussian Q_herm (by positivity)).eLpNorm_lt_top
  have hR_lt : eLpNorm (fun z : ℝ => P_herm.eval (z : ℂ))
      (ENNReal.ofReal p) stdGaussian < ∞ :=
    (memLp_poly_stdGaussian P_herm (by positivity)).eLpNorm_lt_top
  have hmain := (ENNReal.toReal_le_toReal hL_lt.ne hR_lt.ne).1 htoReal
  rw [show (mehlerOp ω (fun y => P.eval (y : ℂ))) = fun x : ℝ => Q_herm.eval ↑x from
    funext hQ_eval, show (fun y : ℝ => P.eval (y : ℂ)) = fun y : ℝ => P_herm.eval ↑y from
    funext fun y => (hP_eval (y : ℂ)).symm]
  exact hmain

end GaussianCLT

section MehlerExtension

/-- Unfolding lemma for `stdGaussian`. -/
theorem stdGaussian_eq : stdGaussian = ProbabilityTheory.gaussianReal 0 1 := by
  rw [stdGaussian]

/-- Unfolding lemma for `mehlerKernel`. -/
theorem mehlerKernel_apply (ω : ℂ) (x y : ℝ) :
    mehlerKernel ω x y = (1 - ω ^ 2) ^ (-(1 / 2 : ℂ)) *
      cexp (-(ω ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * ω * x * y) / (2 * (1 - ω ^ 2))) := by
  rw [mehlerKernel]

private noncomputable def toPoly1 : MvPolynomial (Fin 1) ℝ →+* ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

private lemma eval_toPoly1 (q : MvPolynomial (Fin 1) ℝ) (y : ℝ) :
    (toPoly1 q).eval y = MvPolynomial.eval (fun _ => y) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [toPoly1]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, MvPolynomial.eval_X, hp]
    simp [toPoly1]

private noncomputable def ofRealPoly (q : ℝ[X]) : ℂ[X] :=
  q.map Complex.ofRealHom

@[simp]
private lemma eval_ofRealPoly (q : ℝ[X]) (y : ℝ) :
    (ofRealPoly q).eval (y : ℂ) = ((q.eval y : ℝ) : ℂ) := by
  simp [ofRealPoly, Polynomial.eval_eq_sum_range]

/-- Linear embedding of complex polynomials into `L^p(stdGaussian)` for `1 ≤ p`. -/
noncomputable def polyToLpLM (p : ℝ) (hp1 : 1 ≤ p) :
    ℂ[X] →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p) stdGaussian where
  toFun P := (memLp_poly_stdGaussian P (by positivity)).toLp (fun y : ℝ => P.eval (y : ℂ))
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [(memLp_poly_stdGaussian (P + Q) (by positivity)).coeFn_toLp,
      Lp.coeFn_add ((memLp_poly_stdGaussian P (by positivity)).toLp (fun y : ℝ => P.eval (y : ℂ)))
        ((memLp_poly_stdGaussian Q (by positivity)).toLp (fun y : ℝ => Q.eval (y : ℂ))),
      (memLp_poly_stdGaussian P (by positivity)).coeFn_toLp,
      (memLp_poly_stdGaussian Q (by positivity)).coeFn_toLp] with x h1 h2 h3 h4
    rw [h2, Pi.add_apply, h1, h3, h4]
    simp
  map_smul' c P := by
    apply Lp.ext
    filter_upwards [(memLp_poly_stdGaussian (c • P) (by positivity)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_poly_stdGaussian P (by positivity)).toLp
        (fun y : ℝ => P.eval (y : ℂ))),
      (memLp_poly_stdGaussian P (by positivity)).coeFn_toLp] with x h1 h2 h3
    dsimp only [RingHom.id_apply]
    rw [h2, Pi.smul_apply, smul_eq_mul, h1, h3]
    simp

theorem coeFn_polyToLpLM {p : ℝ} (hp1 : 1 ≤ p) (P : ℂ[X]) :
    (polyToLpLM p hp1 P : ℝ → ℂ) =ᵐ[stdGaussian] fun y : ℝ => P.eval (y : ℂ) :=
  (memLp_poly_stdGaussian P (by positivity)).coeFn_toLp

private lemma dense_real_poly_two (f : ℝ → ℝ) (hf : MemLp f 2 stdGaussian) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : ℝ[X], eLpNorm (f - fun x : ℝ => P.eval x) 2 stdGaussian < ENNReal.ofReal ε := by
  let e₁ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hmp : MeasurePreserving e₁ (Measure.pi fun _ : Fin 1 => stdGaussian) stdGaussian :=
    measurePreserving_piUnique (fun _ : Fin 1 => stdGaussian)
  have hf_pi : MemLp (f ∘ e₁) 2 (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
    hf.comp_measurePreserving hmp
  obtain ⟨q, hq⟩ := ProbabilityTheory.exists_eLpNorm_sub_eval_lt_pi_gaussianReal hf_pi
    (ENNReal.ofReal_pos.2 hε)
  refine ⟨toPoly1 q, ?_⟩
  have hcomp :
      ((f - fun x : ℝ => (toPoly1 q).eval x) ∘ e₁) =
        (f ∘ e₁) - fun z : Fin 1 → ℝ => MvPolynomial.eval z q := by
    ext z
    simp only [Pi.sub_apply, Function.comp_apply]
    have hz : (fun _ : Fin 1 => e₁ z) = z := funext fun i => by
      have hi : i = default := Fin.eq_zero i
      simp [e₁, hi]
    rw [eval_toPoly1, hz]
  have hae : AEStronglyMeasurable (f - fun x : ℝ => (toPoly1 q).eval x) stdGaussian :=
    hf.aestronglyMeasurable.sub (toPoly1 q).continuous.aestronglyMeasurable
  rw [← eLpNorm_comp_measurePreserving hae hmp, hcomp]
  exact hq

private lemma eLpNorm_poly_sub_simpleFunc_lt {p : ℝ} (_hp1 : 1 ≤ p)
    (s : Lp.simpleFunc ℂ (ENNReal.ofReal p) stdGaussian) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X],
      eLpNorm ((s : ℝ → ℂ) - fun z : ℝ => P.eval (z : ℂ)) 2 stdGaussian < ENNReal.ofReal ε := by
  let s' := Lp.simpleFunc.toSimpleFunc s
  let Cnn : ℝ≥0 := s'.range.sup (fun z : ℂ => ‖z‖₊)
  let C : ℝ := Cnn
  have hC : ∀ x : ℝ, ‖s' x‖ ≤ C := fun x =>
    NNReal.coe_le_coe.2 (Finset.le_sup (f := fun z : ℂ => ‖z‖₊) (SimpleFunc.mem_range_self s' x))
  have hre_m : Measurable (fun x : ℝ => (s' x).re) :=
    Complex.continuous_re.measurable.comp s'.measurable
  have him_m : Measurable (fun x : ℝ => (s' x).im) :=
    Complex.continuous_im.measurable.comp s'.measurable
  have h_re : MemLp (fun x : ℝ => (s' x).re) 2 stdGaussian :=
    MemLp.of_bound hre_m.aestronglyMeasurable C
      (Eventually.of_forall fun x => (Complex.abs_re_le_norm (s' x)).trans (hC x))
  have h_im : MemLp (fun x : ℝ => (s' x).im) 2 stdGaussian :=
    MemLp.of_bound him_m.aestronglyMeasurable C
      (Eventually.of_forall fun x => (Complex.abs_im_le_norm (s' x)).trans (hC x))
  obtain ⟨q_re, hq_re⟩ := dense_real_poly_two _ h_re (half_pos hε)
  obtain ⟨q_im, hq_im⟩ := dense_real_poly_two _ h_im (half_pos hε)
  let P : ℂ[X] := ofRealPoly q_re + Polynomial.C I * ofRealPoly q_im
  refine ⟨P, ?_⟩
  have hs' : ((s : Lp ℂ (ENNReal.ofReal p) stdGaussian) : ℝ → ℂ) =ᵐ[stdGaussian] s' :=
    (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm
  have hcongr :
      eLpNorm ((s : ℝ → ℂ) - fun z : ℝ => P.eval (z : ℂ)) 2 stdGaussian =
        eLpNorm (fun z : ℝ => s' z - P.eval (z : ℂ)) 2 stdGaussian :=
    eLpNorm_congr_ae (hs'.mono fun z hz => by simp [hz])
  have hsplit : (fun z : ℝ => s' z - P.eval (z : ℂ)) =
      (fun z : ℝ => (((s' z).re - q_re.eval z : ℝ) : ℂ)) +
        (fun z : ℝ => I * (((s' z).im - q_im.eval z : ℝ) : ℂ)) := by
    ext z
    apply Complex.ext <;> simp [P]
  rw [hcongr, hsplit]
  have hre_meas : AEStronglyMeasurable
      (fun z : ℝ => (((s' z).re - q_re.eval z : ℝ) : ℂ)) stdGaussian :=
    (Complex.continuous_ofReal.measurable.comp
      (hre_m.sub q_re.continuous.measurable)).aestronglyMeasurable
  have him_meas : AEStronglyMeasurable
      (fun z : ℝ => I * (((s' z).im - q_im.eval z : ℝ) : ℂ)) stdGaussian :=
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (him_m.sub q_im.continuous.measurable)))).aestronglyMeasurable
  have hre_c :
      eLpNorm (fun z : ℝ => (((s' z).re - q_re.eval z : ℝ) : ℂ)) 2 stdGaussian <
        ENNReal.ofReal (ε / 2) := by
    refine lt_of_le_of_lt (eLpNorm_mono hre_meas fun z => ?_) hq_re
    rw [Complex.norm_real]
    rfl
  have him_c :
      eLpNorm (fun z : ℝ => I * (((s' z).im - q_im.eval z : ℝ) : ℂ)) 2 stdGaussian <
        ENNReal.ofReal (ε / 2) := by
    refine lt_of_le_of_lt (eLpNorm_mono him_meas fun z => ?_) hq_im
    rw [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    rfl
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_lt ?_
  calc
    eLpNorm (fun z : ℝ => (((s' z).re - q_re.eval z : ℝ) : ℂ)) 2 stdGaussian +
        eLpNorm (fun z : ℝ => I * (((s' z).im - q_im.eval z : ℝ) : ℂ)) 2 stdGaussian
      < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hre_c him_c
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

theorem exists_polyToLpLM_dist_lt {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : Lp ℂ (ENNReal.ofReal p) stdGaussian)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : ℂ[X], ‖f - polyToLpLM p hp1 P‖ < ε := by
  have h_sf : DenseRange (Subtype.val :
      Lp.simpleFunc ℂ (ENNReal.ofReal p) stdGaussian → Lp ℂ (ENNReal.ofReal p) stdGaussian) :=
    Lp.simpleFunc.denseRange ENNReal.ofReal_ne_top
  obtain ⟨s, hs⟩ := Metric.denseRange_iff.1 h_sf f (ε / 2) (half_pos hε)
  obtain ⟨P, hP⟩ := eLpNorm_poly_sub_simpleFunc_lt hp1 s (half_pos hε)
  refine ⟨P, ?_⟩
  have hsp_norm :
      ‖(s : Lp ℂ (ENNReal.ofReal p) stdGaussian) - polyToLpLM p hp1 P‖ < ε / 2 := by
    rw [Lp.norm_def]
    have hae :
        ⇑((s : Lp ℂ (ENNReal.ofReal p) stdGaussian) - polyToLpLM p hp1 P) =ᵐ[stdGaussian]
          ⇑(s : Lp ℂ (ENNReal.ofReal p) stdGaussian) - fun z : ℝ => P.eval (z : ℂ) := by
      filter_upwards [Lp.coeFn_sub (s : Lp ℂ (ENNReal.ofReal p) stdGaussian) (polyToLpLM p hp1 P),
        coeFn_polyToLpLM hp1 P] with z hz1 hz2
      rw [hz1, Pi.sub_apply, Pi.sub_apply, hz2]
    have hle :
        eLpNorm ⇑((s : Lp ℂ (ENNReal.ofReal p) stdGaussian) - polyToLpLM p hp1 P)
            (ENNReal.ofReal p) stdGaussian ≤
          eLpNorm (⇑(s : Lp ℂ (ENNReal.ofReal p) stdGaussian) - fun z : ℝ => P.eval (z : ℂ))
            2 stdGaussian := by
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hp2)
    exact (ENNReal.toReal_lt_toReal
      (hle.trans_lt (hP.trans_le le_top)).ne ENNReal.ofReal_ne_top).2 (hle.trans_lt hP) |>.trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  calc
    ‖f - polyToLpLM p hp1 P‖ = dist f (polyToLpLM p hp1 P) := (dist_eq_norm _ _).symm
    _ ≤ dist f (s : Lp ℂ (ENNReal.ofReal p) stdGaussian) +
          dist (s : Lp ℂ (ENNReal.ofReal p) stdGaussian) (polyToLpLM p hp1 P) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hs (by simpa [dist_eq_norm] using hsp_norm)
    _ = ε := add_halves ε

/-- Complex polynomials are dense in `L^p(stdGaussian)` for `1 ≤ p ≤ 2`. -/
theorem dense_polyToLpLM {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    DenseRange (polyToLpLM p hp1) :=
  Metric.denseRange_iff.2 fun f ε hε => by
    simpa [dist_eq_norm] using exists_polyToLpLM_dist_lt hp1 hp2 f ε hε

theorem memLp_mehlerOp_poly {p q : ℝ} (_hp1 : 1 < p) (hpq : Real.HolderConjugate p q)
    (P : ℂ[X]) :
    MemLp (mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)))
      (ENNReal.ofReal q) stdGaussian := by
  obtain ⟨c, hc⟩ := exists_hermite_coeff P
  set d := P.natDegree
  set ω := I * (√(p - 1) : ℂ)
  set Q_herm : ℂ[X] := ∑ m ∈ Finset.range (d + 1),
    Polynomial.C (ω ^ m * c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)
  have hP : (fun y : ℝ => P.eval (y : ℂ)) = fun y : ℝ =>
      (∑ m ∈ Finset.range (d + 1),
        Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (y : ℂ) := by
    ext y; simp [Polynomial.eval_finsetSum, hc]
  have hQ : mehlerOp ω (fun y : ℝ => P.eval (y : ℂ)) = fun x : ℝ => Q_herm.eval (x : ℂ) := by
    ext x; rw [hP]; exact mehlerOp_hermite_sum (√(p - 1)) x d c
  rw [hQ]
  exact memLp_poly_stdGaussian Q_herm (by linarith [hpq.symm.lt])

private noncomputable def mehlerPolyLp {p q : ℝ} (hp1 : 1 < p)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    Lp ℂ (ENNReal.ofReal q) stdGaussian :=
  (memLp_mehlerOp_poly hp1 hpq P).toLp _

private noncomputable def mehlerPolyToLpLM {p q : ℝ} (hp1 : 1 < p)
    (hpq : Real.HolderConjugate p q) :
    ℂ[X] →ₗ[ℂ] Lp ℂ (ENNReal.ofReal q) stdGaussian where
  toFun := mehlerPolyLp hp1 hpq
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [(memLp_mehlerOp_poly hp1 hpq (P + Q)).coeFn_toLp,
      Lp.coeFn_add (mehlerPolyLp hp1 hpq P) (mehlerPolyLp hp1 hpq Q),
      (memLp_mehlerOp_poly hp1 hpq P).coeFn_toLp,
      (memLp_mehlerOp_poly hp1 hpq Q).coeFn_toLp] with x h1 h2 h3 h4
    rw [h2, Pi.add_apply]
    dsimp only [mehlerPolyLp]
    rw [h1, h3, h4]
    simpa using mehlerOp_add_poly (√(p - 1)) x P Q
  map_smul' c P := by
    apply Lp.ext
    filter_upwards [(memLp_mehlerOp_poly hp1 hpq (c • P)).coeFn_toLp,
      Lp.coeFn_smul c (mehlerPolyLp hp1 hpq P),
      (memLp_mehlerOp_poly hp1 hpq P).coeFn_toLp] with x h1 h2 h3
    dsimp only [RingHom.id_apply]
    rw [h2, Pi.smul_apply, smul_eq_mul]
    dsimp only [mehlerPolyLp]
    rw [h1, h3]
    exact mehlerOp_smul_poly (√(p - 1)) x c P

/-- Continuous extension of the Mehler operator `mehlerOp (I * √(p - 1))` from polynomials to
`L^p(stdGaussian) →L[ℂ] L^q(stdGaussian)` for `1 < p ≤ 2` and Hölder conjugate `q`. -/
noncomputable def mehlerCLM {p q : ℝ} (hp1 : 1 < p) (_hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℂ (ENNReal.ofReal p) stdGaussian →L[ℂ] Lp ℂ (ENNReal.ofReal q) stdGaussian :=
  (mehlerPolyToLpLM hp1 hpq).extendOfNorm (polyToLpLM p hp1.le)

private lemma mehlerPolyToLpLM_norm_le {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    ‖mehlerPolyToLpLM hp1 hpq P‖ ≤ 1 * ‖polyToLpLM p hp1.le P‖ := by
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  have hL :
      eLpNorm ((mehlerPolyToLpLM hp1 hpq P : Lp ℂ (ENNReal.ofReal q) stdGaussian) : ℝ → ℂ)
          (ENNReal.ofReal q) stdGaussian =
        eLpNorm (mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)))
          (ENNReal.ofReal q) stdGaussian :=
    eLpNorm_congr_ae (memLp_mehlerOp_poly hp1 hpq P).coeFn_toLp
  have hR :
      eLpNorm ((polyToLpLM p hp1.le P : Lp ℂ (ENNReal.ofReal p) stdGaussian) : ℝ → ℂ)
          (ENNReal.ofReal p) stdGaussian =
        eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) stdGaussian :=
    eLpNorm_congr_ae (coeFn_polyToLpLM hp1.le P)
  rw [hL, hR]
  have hlt : eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) stdGaussian ≠ ∞ :=
    (memLp_poly_stdGaussian P (by positivity)).eLpNorm_lt_top.ne
  exact ENNReal.toReal_mono hlt (eLpNorm_mehlerOp_poly_le hp1 hp2 hpq P)

/-- **Beckner's Theorem 2 (operator norm bound)** ([Beckner1975], eqs. `[7]`–`[8]`):
`‖mehlerCLM‖ ≤ 1` from `L^p(stdGaussian)` to `L^q(stdGaussian)` for `1 < p ≤ 2`. -/
theorem norm_mehlerCLM_le {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ‖mehlerCLM hp1 hp2 hpq‖ ≤ 1 :=
  (mehlerPolyToLpLM hp1 hpq).opNorm_extendOfNorm_le (dense_polyToLpLM hp1.le hp2) zero_le_one
    (mehlerPolyToLpLM_norm_le hp1 hp2 hpq)

/-- `mehlerCLM` agrees a.e. with `mehlerOp (I * √(p - 1))` on complex polynomials. -/
theorem mehlerCLM_poly {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (P : ℂ[X]) :
    (mehlerCLM hp1 hp2 hpq (polyToLpLM p hp1.le P) : ℝ → ℂ) =ᵐ[stdGaussian]
      mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)) := by
  have heq : mehlerCLM hp1 hp2 hpq (polyToLpLM p hp1.le P) = mehlerPolyToLpLM hp1 hpq P :=
    (mehlerPolyToLpLM hp1 hpq).extendOfNorm_eq (dense_polyToLpLM hp1.le hp2)
      ⟨1, mehlerPolyToLpLM_norm_le hp1 hp2 hpq⟩ P
  rw [heq]
  exact (memLp_mehlerOp_poly hp1 hpq P).coeFn_toLp

/-- `eLpNorm` form of `norm_mehlerCLM_le` on `Lp ℂ (ENNReal.ofReal p) stdGaussian`. -/
theorem eLpNorm_mehlerCLM_le {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) stdGaussian) :
    eLpNorm (mehlerCLM hp1 hp2 hpq f : ℝ → ℂ) (ENNReal.ofReal q) stdGaussian ≤
      eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) stdGaussian := by
  have hnorm : ‖mehlerCLM hp1 hp2 hpq f‖ ≤ ‖f‖ :=
    (mehlerCLM hp1 hp2 hpq).le_opNorm f |>.trans (mul_le_of_le_one_left (norm_nonneg f)
      (norm_mehlerCLM_le hp1 hp2 hpq))
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_lt_top _).ne (Lp.eLpNorm_lt_top _).ne).1 hnorm

private lemma norm_mehlerKernel_I_mul {p : ℝ} (hp1 : 1 < p) (x y : ℝ) :
    ‖mehlerKernel (I * ↑(√(p - 1))) x y‖ =
      p ^ (-(1 / 2 : ℝ)) * Real.exp ((p - 1) * (x ^ 2 + y ^ 2) / (2 * p)) := by
  have hp0 : 0 < p := by linarith
  have hsub : 0 ≤ p - 1 := by linarith
  have hsq : (√(p - 1) : ℂ) ^ 2 = ((p - 1 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hsub
  have hω2 : (I * (√(p - 1) : ℂ)) ^ 2 = -((p - 1 : ℝ) : ℂ) := by
    calc (I * (√(p - 1) : ℂ)) ^ 2 = I ^ 2 * (√(p - 1) : ℂ) ^ 2 := by ring
    _ = -1 * ((p - 1 : ℝ) : ℂ) := by rw [I_sq, hsq]
    _ = -((p - 1 : ℝ) : ℂ) := by ring
  have h1ω2 : 1 - (I * (√(p - 1) : ℂ)) ^ 2 = (p : ℂ) := by rw [hω2]; push_cast; ring
  have hpow : (1 - (I * (√(p - 1) : ℂ)) ^ 2) ^ (-(1 / 2 : ℂ)) =
      ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [h1ω2, show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hp0.le]
  have hexp_re :
      (-((I * ((√(p - 1) : ℝ) : ℂ)) ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) -
            2 * (I * ((√(p - 1) : ℝ) : ℂ)) * (x : ℂ) * (y : ℂ)) /
          (2 * (1 - (I * ((√(p - 1) : ℝ) : ℂ)) ^ 2))).re =
        (p - 1) * (x ^ 2 + y ^ 2) / (2 * p) := by
    have hnum :
        (-(-((p - 1 : ℝ) : ℂ) * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) -
              2 * (I * ((√(p - 1) : ℝ) : ℂ)) * (x : ℂ) * (y : ℂ)) / (2 * (p : ℂ))) =
          ((((p - 1) * (x ^ 2 + y ^ 2) / (2 * p) : ℝ) : ℂ) +
            (((√(p - 1) * x * y / p : ℝ) : ℂ) * I)) := by
      push_cast
      have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp0.ne'
      field_simp [hp_ne]
      ring
    rw [h1ω2, hω2, hnum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    ring
  rw [mehlerKernel, Complex.norm_mul, hpow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp, hexp_re]

private lemma memLp_mehlerKernel_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (x : ℝ) :
    MemLp (mehlerKernel (I * ↑(√(p - 1))) x) 2 stdGaussian := by
  have hmeas : Measurable (mehlerKernel (I * ↑(√(p - 1))) x) := by
    unfold mehlerKernel
    fun_prop
  have hgauss_meas : Measurable (fun y : ℝ =>
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 y)) := by
    simp only [ProbabilityTheory.gaussianPDFReal_def]
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable,
    stdGaussian, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ProbabilityTheory.gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul' hgauss_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hp0 : 0 < p := by linarith
  have hb : 0 < (2 - p) / (2 * p) := div_pos (by linarith) (by positivity)
  have hfun : (fun y : ℝ =>
      (ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 y)).toReal •
        ‖mehlerKernel (I * ↑(√(p - 1))) x y‖ ^ 2) =
      fun y : ℝ => ((√(2 * Real.pi * 1))⁻¹ * (p ^ (-(1 / 2 : ℝ))) ^ 2 *
        Real.exp ((p - 1) / p * x ^ 2)) * Real.exp (-((2 - p) / (2 * p)) * y ^ 2) := by
    ext y
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y),
      ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    rw [norm_mehlerKernel_I_mul hp1 x y, smul_eq_mul, NNReal.coe_one, sub_zero, mul_pow,
      ← Real.exp_natCast_mul]
    have hp_ne : p ≠ 0 := hp0.ne'
    have hexp : -(y ^ 2) / (2 * 1) + ↑2 * ((p - 1) * (x ^ 2 + y ^ 2) / (2 * p)) =
        (p - 1) / p * x ^ 2 + -((2 - p) / (2 * p)) * y ^ 2 := by
      field_simp; ring
    calc
      (√(2 * Real.pi * 1))⁻¹ * Real.exp (-(y ^ 2) / (2 * 1)) *
          ((p ^ (-(1 / 2 : ℝ))) ^ 2 * Real.exp (↑2 * ((p - 1) * (x ^ 2 + y ^ 2) / (2 * p))))
        = ((√(2 * Real.pi * 1))⁻¹ * (p ^ (-(1 / 2 : ℝ))) ^ 2) *
            (Real.exp (-(y ^ 2) / (2 * 1)) *
              Real.exp (↑2 * ((p - 1) * (x ^ 2 + y ^ 2) / (2 * p)))) := by ring
      _ = ((√(2 * Real.pi * 1))⁻¹ * (p ^ (-(1 / 2 : ℝ))) ^ 2) *
            (Real.exp ((p - 1) / p * x ^ 2) * Real.exp (-((2 - p) / (2 * p)) * y ^ 2)) := by
          rw [← Real.exp_add, hexp, ← Real.exp_add]
      _ = ((√(2 * Real.pi * 1))⁻¹ * (p ^ (-(1 / 2 : ℝ))) ^ 2 * Real.exp ((p - 1) / p * x ^ 2)) *
            Real.exp (-((2 - p) / (2 * p)) * y ^ 2) := by ring
  rw [hfun]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

private lemma norm_mehlerOp_sub_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (x : ℝ)
    {f g : ℝ → ℂ} (hf : MemLp f 2 stdGaussian) (hg : MemLp g 2 stdGaussian) :
    ‖mehlerOp (I * ↑(√(p - 1))) f x - mehlerOp (I * ↑(√(p - 1))) g x‖ ≤
      (eLpNorm (mehlerKernel (I * ↑(√(p - 1))) x) 2 stdGaussian).toReal *
        (eLpNorm (f - g) 2 stdGaussian).toReal := by
  have hk := memLp_mehlerKernel_two hp1 hp2 x
  have h1 : Integrable (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * f y) stdGaussian :=
    hk.integrable_mul hf
  have h2 : Integrable (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * g y) stdGaussian :=
    hk.integrable_mul hg
  rw [mehlerOp_apply, mehlerOp_apply, ← integral_sub h1 h2]
  have hsub : (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * f y -
      mehlerKernel (I * ↑(√(p - 1))) x y * g y) =
      fun y => mehlerKernel (I * ↑(√(p - 1))) x y * (f - g) y := by
    ext y; simp [mul_sub]
  rw [hsub]
  have heLp_1 :
      eLpNorm (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * (f - g) y) 1 stdGaussian =
        ENNReal.ofReal (∫ y, ‖mehlerKernel (I * ↑(√(p - 1))) x y * (f - g) y‖ ∂stdGaussian) := by
    have hmem : MemLp (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * (f - g) y) 1 stdGaussian :=
      memLp_one_iff_integrable.2 (hk.integrable_mul (hf.sub hg))
    simpa using hmem.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
  have hholder := eLpNorm_smul_le_mul_eLpNorm (p := (2 : ℝ≥0∞)) (q := 2) (r := 1)
    hk.aestronglyMeasurable (hf.sub hg).aestronglyMeasurable
  change eLpNorm (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * (f - g) y) 1 stdGaussian ≤
    _ at hholder
  have hmul_ne : eLpNorm (mehlerKernel (I * ↑(√(p - 1))) x) 2 stdGaussian *
      eLpNorm (f - g) 2 stdGaussian ≠ ∞ :=
    ENNReal.mul_ne_top hk.eLpNorm_lt_top.ne (hf.sub hg).eLpNorm_lt_top.ne
  have htoReal := ENNReal.toReal_mono hmul_ne (heLp_1 ▸ hholder)
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), ENNReal.toReal_mul] at htoReal
  exact (norm_integral_le_integral_norm _).trans htoReal

private lemma tendsto_mehlerOp_poly_of_memLp_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f : ℝ → ℂ} (hf : MemLp f 2 stdGaussian) (P : ℕ → ℂ[X])
    (hP : Tendsto (fun n => ‖(hf.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)).toLp f -
      polyToLpLM 2 (by norm_num) (P n)‖) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => (P n).eval (y : ℂ)) x)
      atTop (𝓝 (mehlerOp (I * ↑(√(p - 1))) f x)) := by
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  let f₂ : Lp ℂ (ENNReal.ofReal 2) stdGaussian :=
    (hf.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)).toLp f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hK_const : Tendsto (fun n =>
      (eLpNorm (mehlerKernel (I * ↑(√(p - 1))) x) 2 stdGaussian).toReal *
        ‖f₂ - polyToLpLM 2 (by norm_num) (P n)‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hP
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_const
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun n => ?_)
  have hPn2 : MemLp (fun y : ℝ => (P n).eval (y : ℂ)) 2 stdGaussian := by
    simpa using memLp_poly_stdGaussian (P n) (r := 2) (by norm_num)
  have hsub := norm_mehlerOp_sub_le hp1 hp2 x hPn2 hf
  have hae2 : ((fun y : ℝ => (P n).eval (y : ℂ)) - f) =ᵐ[stdGaussian]
      -⇑(f₂ - polyToLpLM 2 (by norm_num) (P n)) := by
    filter_upwards [Lp.coeFn_sub f₂ (polyToLpLM 2 (by norm_num) (P n)),
      MemLp.coeFn_toLp (hf.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)),
      coeFn_polyToLpLM (p := 2) (by norm_num) (P n)] with y h1 h2 h3
    rw [Pi.neg_apply, h1, Pi.sub_apply, Pi.sub_apply, h2, h3, neg_sub]
  have hsub' :
      ‖mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => (P n).eval (y : ℂ)) x -
          mehlerOp (I * ↑(√(p - 1))) f x‖ ≤
        (eLpNorm (mehlerKernel (I * ↑(√(p - 1))) x) 2 stdGaussian).toReal *
          (eLpNorm ((fun y : ℝ => (P n).eval (y : ℂ)) - f)
            (ENNReal.ofReal 2) stdGaussian).toReal := by
    simpa only [ENNReal.ofReal_ofNat] using hsub
  rw [Lp.norm_def, ← eLpNorm_neg ⇑(f₂ - polyToLpLM 2 (by norm_num) (P n)),
    ← eLpNorm_congr_ae hae2]
  exact hsub'

/-- On `MemLp f 2 stdGaussian` with `1 < p < 2`, `mehlerCLM` agrees a.e. with `mehlerOp`. -/
theorem mehlerCLM_eq_mehlerOp_of_memLp_two {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {f : ℝ → ℂ} (hf : MemLp f 2 stdGaussian) :
    (mehlerCLM hp1 hp2.le hpq
        ((hf.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2.le)).toLp f) : ℝ → ℂ)
      =ᵐ[stdGaussian] mehlerOp (I * ↑(√(p - 1))) f := by
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  let f₂ : Lp ℂ (ENNReal.ofReal 2) stdGaussian :=
    (hf.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)).toLp f
  let hfp_mem : MemLp f (ENNReal.ofReal p) stdGaussian :=
    hf.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2.le)
  let fp : Lp ℂ (ENNReal.ofReal p) stdGaussian := hfp_mem.toLp f
  have hchoose : ∀ n : ℕ, ∃ P : ℂ[X], ‖f₂ - polyToLpLM 2 (by norm_num) P‖ < 1 / (n + 1 : ℝ) :=
    fun n => exists_polyToLpLM_dist_lt (by norm_num) le_rfl f₂ (1 / (n + 1 : ℝ)) (by positivity)
  choose P hP using hchoose
  have ht2 : Tendsto (fun n => ‖f₂ - polyToLpLM 2 (by norm_num) (P n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => (hP n).le)
  have ht_fp : Tendsto (fun n => fp - polyToLpLM p hp1.le (P n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun n => ?_)
    rw [Lp.norm_def, Lp.norm_def]
    have hae_p : ⇑(fp - polyToLpLM p hp1.le (P n)) =ᵐ[stdGaussian]
        ⇑(f₂ - polyToLpLM 2 (by norm_num) (P n)) := by
      filter_upwards [Lp.coeFn_sub fp (polyToLpLM p hp1.le (P n)),
        Lp.coeFn_sub f₂ (polyToLpLM 2 (by norm_num) (P n)),
        MemLp.coeFn_toLp hfp_mem,
        MemLp.coeFn_toLp (hf.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)),
        coeFn_polyToLpLM hp1.le (P n), coeFn_polyToLpLM (p := 2) (by norm_num) (P n)]
        with y h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5, h6]
    have hle := (eLpNorm_congr_ae hae_p).le.trans
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2.le))
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne hle
  have ht_T : Tendsto (fun n =>
      eLpNorm ((mehlerCLM hp1 hp2.le hpq (polyToLpLM p hp1.le (P n)) : ℝ → ℂ) -
        (mehlerCLM hp1 hp2.le hpq fp : ℝ → ℂ)) (ENNReal.ofReal q) stdGaussian) atTop (𝓝 0) := by
    have ht_diff := ((mehlerCLM hp1 hp2.le hpq).continuous.tendsto _).comp
      (by simpa using (tendsto_const_nhds (x := fp)).sub ht_fp)
    have hnorm0 : Tendsto (fun n => ‖mehlerCLM hp1 hp2.le hpq (polyToLpLM p hp1.le (P n)) -
        mehlerCLM hp1 hp2.le hpq fp‖) atTop (𝓝 0) := by
      simpa [sub_self] using (ht_diff.sub_const (mehlerCLM hp1 hp2.le hpq fp)).norm
    have hEq : (fun n => eLpNorm ((mehlerCLM hp1 hp2.le hpq (polyToLpLM p hp1.le (P n)) : ℝ → ℂ) -
        (mehlerCLM hp1 hp2.le hpq fp : ℝ → ℂ)) (ENNReal.ofReal q) stdGaussian) =
        fun n => ENNReal.ofReal ‖mehlerCLM hp1 hp2.le hpq (polyToLpLM p hp1.le (P n)) -
          mehlerCLM hp1 hp2.le hpq fp‖ := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    rw [hEq, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0
  obtain ⟨ns, hns, h_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.2 (by linarith [hpq.symm.lt])).ne' ht_T).exists_seq_tendsto_ae
  have h_poly : ∀ᵐ x ∂stdGaussian, ∀ n : ℕ,
      (mehlerCLM hp1 hp2.le hpq (polyToLpLM p hp1.le (P n)) : ℝ → ℂ) x =
        mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => (P n).eval (y : ℂ)) x :=
    ae_all_iff.2 fun n => mehlerCLM_poly hp1 hp2.le hpq (P n)
  filter_upwards [h_ae, h_poly] with x hx_ae hx_poly
  have h_sub_pt := (tendsto_mehlerOp_poly_of_memLp_two hp1 hp2 hf P ht2 x).comp hns.tendsto_atTop
  have h_eq_seq : (fun i => (mehlerCLM hp1 hp2.le hpq (polyToLpLM p hp1.le (P (ns i))) : ℝ → ℂ) x) =
      fun i => mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => (P (ns i)).eval (y : ℂ)) x :=
    funext fun i => hx_poly (ns i)
  rw [h_eq_seq] at hx_ae
  exact tendsto_nhds_unique hx_ae h_sub_pt

/-- **Beckner's Theorem 2** ([Beckner1975], eqs. `[7]`–`[8]`): for `1 < p < 2` with Hölder
conjugate `q`, the Mehler operator `mehlerOp (I * √(p - 1))` maps `L^2(stdGaussian)` into
`L^q(stdGaussian)` with `‖mehlerOp (I * √(p - 1)) f‖_{L^q(γ)} ≤ ‖f‖_{L^p(γ)}`. -/
theorem eLpNorm_mehlerOp_le {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hpq : Real.HolderConjugate p q) {f : ℝ → ℂ} (hf : MemLp f 2 stdGaussian) :
    eLpNorm (mehlerOp (I * ↑(√(p - 1))) f) (ENNReal.ofReal q) stdGaussian ≤
      eLpNorm f (ENNReal.ofReal p) stdGaussian := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  have hp_mem : MemLp f (ENNReal.ofReal p) stdGaussian :=
    hf.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2.le)
  have h_eq := mehlerCLM_eq_mehlerOp_of_memLp_two hp1 hp2 hpq hf
  calc
    eLpNorm (mehlerOp (I * ↑(√(p - 1))) f) (ENNReal.ofReal q) stdGaussian
      = eLpNorm (mehlerCLM hp1 hp2.le hpq (hp_mem.toLp f) : ℝ → ℂ)
          (ENNReal.ofReal q) stdGaussian :=
        eLpNorm_congr_ae h_eq.symm
    _ ≤ eLpNorm (hp_mem.toLp f : ℝ → ℂ) (ENNReal.ofReal p) stdGaussian :=
        eLpNorm_mehlerCLM_le hp1 hp2.le hpq (hp_mem.toLp f)
    _ = eLpNorm f (ENNReal.ofReal p) stdGaussian := eLpNorm_congr_ae hp_mem.coeFn_toLp

end MehlerExtension

end Cslib.ForMathlib.Analysis.Fourier
