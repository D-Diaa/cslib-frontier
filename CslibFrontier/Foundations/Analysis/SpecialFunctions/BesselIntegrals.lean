/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Bessel Functions, Differential Equation, and Poisson Integral

This module develops the real-valued Bessel function of the first kind `besselJReal ν x`,
bridging Mathlib's `Complex.besselJ` to `ℝ`, proving its differential recurrences, Bessel's
second-order differential equation, and Poisson's integral representation.

## Main definitions

* `Cslib.ForMathlib.Bessel.besselJReal`: `besselJReal ν x = (Complex.besselJ ν x).re`.

## Main results

* `Cslib.ForMathlib.Bessel.ofReal_besselJReal`,
  `Cslib.ForMathlib.Bessel.ofReal_besselJReal_int`: `Complex.besselJ ν x` is real for `0 ≤ x`
  (and for all `x : ℝ` when `ν : ℤ`).
* `Cslib.ForMathlib.Bessel.besselJReal_eq_tsum`: explicit real power-series representation.
* `Cslib.ForMathlib.Bessel.hasDerivAt_besselJReal`,
  `Cslib.ForMathlib.Bessel.hasDerivAt_besselJReal_int`: derivative formulas in terms of
  `ν - 1` and `ν + 1`.
* `Cslib.ForMathlib.Bessel.hasDerivAt_rpow_mul_besselJReal`,
  `Cslib.ForMathlib.Bessel.hasDerivAt_rpow_neg_mul_besselJReal`: the weighted derivative
  identities `(x^ν J_ν)' = x^ν J_{ν-1}` and `(x^{-ν} J_ν)' = -x^{-ν} J_{ν+1}` for `0 < x`.
* `Cslib.ForMathlib.Bessel.besselODE`, `Cslib.ForMathlib.Bessel.besselODE_int`: Bessel's
  differential equation `x^2 J_ν''(x) + x J_ν'(x) + (x^2 - ν^2) J_ν(x) = 0`.
* `Cslib.ForMathlib.Bessel.besselJReal_poisson_integral`: Poisson's integral representation for
  `ν > -1 / 2` and `a > 0`.
* `Cslib.ForMathlib.Bessel.integral_sqrt_one_sub_sq_mul_cos`: the `ν = 1` semicircle cosine
  integral.

## References

* [N. Sonin, *Recherches sur les fonctions cylindriques et le développement des fonctions
  continues en séries*][Sonin1880], §I eqs. (2)–(3) (pp. 1–2), §II eq. (40) (p. 1) and No. 26
  (p. 27, Poisson integral representation), and §V (p. 1 overview of Bessel's differential
  equation).
-/

public section

namespace Cslib.ForMathlib.Bessel

open Complex MeasureTheory Set Filter Topology
open scoped Real Nat

/-- The real-valued Bessel function of the first kind `J_ν(x) = Re(Complex.besselJ ν x)`. -/
@[expose] noncomputable def besselJReal (ν x : ℝ) : ℝ :=
  (Complex.besselJ ν x).re

/-! ### Reality, series representation, and basic identities -/

private lemma regularizedHGFunCoeff_zero_singleton_ofReal (u : ℝ) (n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {(u : ℂ)} n =
      (((n ! * Real.Gamma (u + n))⁻¹ : ℝ) : ℂ) := by
  simp [Complex.regularizedHGFunCoeff, ← Complex.Gamma_ofReal]

private lemma regularizedHGFun_zero_singleton_im_zero (u x : ℝ) :
    (Complex.regularizedHGFun 0 {(u : ℂ)} (x : ℂ)).im = 0 := by
  have hsum : Summable fun n : ℕ =>
      Complex.regularizedHGFunCoeff 0 {(u : ℂ)} n • (x : ℂ) ^ n := by
    simpa [smul_eq_mul, mul_comm] using
      (Complex.summable_pow_mul_regularizedHGFunCoeff_zero (b := {(u : ℂ)}) (x : ℂ))
  have hmap := Complex.imCLM.map_tsum hsum
  simp only [Complex.imCLM_apply] at hmap
  rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq, hmap]
  rw [show (fun n : ℕ =>
      (Complex.regularizedHGFunCoeff 0 {(u : ℂ)} n • (x : ℂ) ^ n).im) = fun _ => 0 from ?_,
    tsum_zero]
  ext n
  rw [smul_eq_mul, regularizedHGFunCoeff_zero_singleton_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma regularizedHGFun_zero_singleton_re_eq_tsum (u x : ℝ) :
    (Complex.regularizedHGFun 0 {(u : ℂ)} (x : ℂ)).re =
      ∑' n : ℕ, x ^ n / (n ! * Real.Gamma (u + n)) := by
  have hsum : Summable fun n : ℕ =>
      Complex.regularizedHGFunCoeff 0 {(u : ℂ)} n • (x : ℂ) ^ n := by
    simpa [smul_eq_mul, mul_comm] using
      (Complex.summable_pow_mul_regularizedHGFunCoeff_zero (b := {(u : ℂ)}) (x : ℂ))
  have hre := Complex.reCLM.map_tsum hsum
  simp only [Complex.reCLM_apply] at hre
  rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq, hre]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul, regularizedHGFunCoeff_zero_singleton_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm, div_eq_mul_inv]

private lemma regularizedHGFun_neg_half_sq_re_eq_tsum (ν a : ℝ) :
    (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a : ℂ) / 2) ^ 2)).re =
      ∑' n : ℕ, (-1) ^ n * ((a / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n)) := by
  have harg : -((a : ℂ) / 2) ^ 2 = (((-((a / 2) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
  have hparam : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, hparam, regularizedHGFun_zero_singleton_re_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [show (-((a / 2) ^ 2)) ^ n = (-1) ^ n * ((a / 2) ^ 2) ^ n from neg_pow _ _]

/-- Summability of the real power series underlying `besselJReal ν x`. -/
lemma summable_besselJReal_series (ν x : ℝ) :
    Summable fun n : ℕ => (-1) ^ n * ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n)) := by
  have hsum : Summable fun n : ℕ =>
      (-((x : ℂ) / 2) ^ 2) ^ n * Complex.regularizedHGFunCoeff 0 {((ν + 1 : ℝ) : ℂ)} n := by
    simpa using (Complex.regularizedHGFunSeries 0 {((ν + 1 : ℝ) : ℂ)}).summable (by simp)
  have hre := Complex.reCLM.summable hsum
  refine hre.congr fun n => ?_
  have hneg : (-((x : ℂ) / 2) ^ 2) = (((-((x / 2) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
  rw [Complex.reCLM_apply, hneg, regularizedHGFunCoeff_zero_singleton_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, neg_pow]
  ring

/-- Summability of the unsigned power series underlying `besselJReal ν x`. -/
lemma summable_besselJReal_abs_series (ν x : ℝ) :
    Summable fun n : ℕ => ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n)) := by
  have hsum : Summable fun n : ℕ =>
      (((x / 2) ^ 2 : ℝ) : ℂ) ^ n * Complex.regularizedHGFunCoeff 0 {((ν + 1 : ℝ) : ℂ)} n := by
    simpa using (Complex.regularizedHGFunSeries 0 {((ν + 1 : ℝ) : ℂ)}).summable (by simp)
  have hre := Complex.reCLM.summable hsum
  refine hre.congr fun n => ?_
  rw [Complex.reCLM_apply, regularizedHGFunCoeff_zero_singleton_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- For `0 ≤ x`, `Complex.besselJ ν x` is real and equals `(besselJReal ν x : ℂ)`. -/
theorem ofReal_besselJReal {ν x : ℝ} (hx : 0 ≤ x) :
    (besselJReal ν x : ℂ) = Complex.besselJ ν x := by
  rw [besselJReal, Complex.besselJ_def]
  have h1 : (((x : ℂ) / 2) ^ (ν : ℂ)).im = 0 := by
    rw [show (x : ℂ) / 2 = (((x / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), Complex.ofReal_im]
  have h2 : (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).im = 0 := by
    have harg : -((x : ℂ) / 2) ^ 2 = (((-((x / 2) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
    have hparam : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [harg, hparam]
    exact regularizedHGFun_zero_singleton_im_zero (ν + 1) (-((x / 2) ^ 2))
  apply Complex.ext
  · rfl
  · simp [Complex.mul_im, h1, h2]

/-- For integer order `n : ℤ`, `Complex.besselJ n x` is real for every `x : ℝ`. -/
theorem ofReal_besselJReal_int (n : ℤ) (x : ℝ) :
    (besselJReal n x : ℂ) = Complex.besselJ n x := by
  rw [besselJReal, Complex.besselJ_def]
  have h1 : (((x : ℂ) / 2) ^ ((n : ℤ) : ℂ)).im = 0 := by
    rw [Complex.cpow_intCast, show (x : ℂ) / 2 = (((x / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_zpow, Complex.ofReal_im]
  have h2 : (Complex.regularizedHGFun 0 {((n : ℤ) : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).im = 0 := by
    have harg : -((x : ℂ) / 2) ^ 2 = (((-((x / 2) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
    have hparam : ((n : ℤ) : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [harg, hparam]
    exact regularizedHGFun_zero_singleton_im_zero ((n : ℝ) + 1) (-((x / 2) ^ 2))
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, Complex.mul_im]
    rw [h1, h2]
    ring

/-- Representation of `besselJReal ν x` via `Complex.regularizedHGFun` for `0 ≤ x`. -/
theorem besselJReal_eq_re_regularizedHGFun {ν x : ℝ} (hx : 0 ≤ x) :
    besselJReal ν x =
      (x / 2) ^ ν * (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re := by
  rw [besselJReal, Complex.besselJ]
  have h1 : ((x : ℂ) / 2) ^ (ν : ℂ) = (((x / 2) ^ ν : ℝ) : ℂ) := by
    rw [show (x : ℂ) / 2 = (((x / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
  rw [h1, Complex.re_ofReal_mul]

/-- Representation of `besselJReal n x` via `Complex.regularizedHGFun` for integer `n : ℤ`. -/
theorem besselJReal_int_eq_re_regularizedHGFun (n : ℤ) (x : ℝ) :
    besselJReal n x =
      (x / 2) ^ n * (Complex.regularizedHGFun 0 {(n : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re := by
  rw [besselJReal, Complex.besselJ]
  have h1 : ((x : ℂ) / 2) ^ ((n : ℤ) : ℂ) = (((x / 2) ^ n : ℝ) : ℂ) := by
    rw [Complex.cpow_intCast, show (x : ℂ) / 2 = (((x / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_zpow]
  rw [show (((n : ℤ) : ℝ) : ℂ) = ((n : ℤ) : ℂ) by rfl, h1, Complex.re_ofReal_mul]

/-- Power-series representation of `besselJReal ν x` for `0 ≤ x`. -/
theorem besselJReal_eq_tsum {ν x : ℝ} (hx : 0 ≤ x) :
    besselJReal ν x =
      (x / 2) ^ ν *
        ∑' n : ℕ, (-1) ^ n * ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n)) := by
  rw [besselJReal_eq_re_regularizedHGFun hx, regularizedHGFun_neg_half_sq_re_eq_tsum]

/-- Value of `besselJReal ν` at `0`: `1` when `ν = 0` and `0` otherwise. -/
@[simp]
theorem besselJReal_zero (ν : ℝ) : besselJReal ν 0 = if ν = 0 then 1 else 0 := by
  rw [besselJReal, Complex.ofReal_zero, Complex.besselJ_zero]
  split_ifs with h1 <;> simp_all

/-- Symmetry `J_{-n}(x) = (-1)^n J_n(x)` for integer order `n : ℤ`. -/
theorem besselJReal_neg_int (n : ℤ) (x : ℝ) :
    besselJReal (-n) x = (-1) ^ n * besselJReal n x := by
  rw [← Complex.ofReal_inj]
  push_cast
  rw [show (-n : ℝ) = ((-n : ℤ) : ℝ) by push_cast; rfl, ofReal_besselJReal_int,
    ofReal_besselJReal_int, Int.cast_neg, Complex.besselJ_neg_int]

/-- Parity `J_n(-x) = (-1)^n J_n(x)` for integer order `n : ℤ`. -/
theorem besselJReal_int_neg (n : ℤ) (x : ℝ) :
    besselJReal n (-x) = (-1) ^ n * besselJReal n x := by
  rw [← Complex.ofReal_inj]
  push_cast
  rw [ofReal_besselJReal_int, ofReal_besselJReal_int, Complex.ofReal_neg,
    Complex.besselJ_int_neg]

/-! ### Continuity, derivatives, recurrences, and Bessel's ODE -/

/-- For `0 < x`, `besselJReal ν` is differentiable with derivative
`(J_{ν - 1}(x) - J_{ν + 1}(x)) / 2`. -/
theorem hasDerivAt_besselJReal {ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJReal ν) ((besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2) x := by
  have hxsp : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hx
  have hdiff : DifferentiableAt ℂ (Complex.besselJ ν) x :=
    (Complex.analyticAt_besselJ ν hxsp).differentiableAt
  have hderiv_eq : deriv (Complex.besselJ ν) x =
      (Complex.besselJ (ν - 1) x - Complex.besselJ (ν + 1) x) / 2 := by
    rw [← Complex.two_mul_deriv_besselJ ν hxsp]
    ring
  have hderiv : HasDerivAt (Complex.besselJ ν)
      ((Complex.besselJ (ν - 1) x - Complex.besselJ (ν + 1) x) / 2) x :=
    hderiv_eq ▸ hdiff.hasDerivAt
  have hre : ((Complex.besselJ ((ν : ℂ) - 1) x -
      Complex.besselJ ((ν : ℂ) + 1) x) / 2).re =
      (besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2 := by
    rw [div_eq_mul_inv, mul_comm, show ((2 : ℂ)⁻¹) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      Complex.re_ofReal_mul, Complex.sub_re]
    simp only [besselJReal, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
    ring
  exact hre ▸ hderiv.real_of_complex

/-- For integer `n : ℤ`, `besselJReal n` is differentiable on all of `ℝ` with derivative
`(J_{n - 1}(x) - J_{n + 1}(x)) / 2`. -/
theorem hasDerivAt_besselJReal_int (n : ℤ) (x : ℝ) :
    HasDerivAt (besselJReal n)
      ((besselJReal (n - 1 : ℤ) x - besselJReal (n + 1 : ℤ) x) / 2) x := by
  have hdiff : DifferentiableAt ℂ (Complex.besselJ n) x :=
    (Complex.analyticAt_besselJ_int n x).differentiableAt
  have hderiv_eq : deriv (Complex.besselJ n) x =
      (Complex.besselJ (n - 1 : ℤ) x - Complex.besselJ (n + 1 : ℤ) x) / 2 := by
    have heq := Complex.two_mul_deriv_besselJ_int n x
    have hm : ((n : ℂ) - 1) = ((n - 1 : ℤ) : ℂ) := by push_cast; rfl
    have hp : ((n : ℂ) + 1) = ((n + 1 : ℤ) : ℂ) := by push_cast; rfl
    rw [hm, hp] at heq
    rw [← heq]
    ring
  have hderiv : HasDerivAt (Complex.besselJ n)
      ((Complex.besselJ (n - 1 : ℤ) x - Complex.besselJ (n + 1 : ℤ) x) / 2) x :=
    hderiv_eq ▸ hdiff.hasDerivAt
  have hre : ((Complex.besselJ (n - 1 : ℤ) x -
      Complex.besselJ (n + 1 : ℤ) x) / 2).re =
      (besselJReal (n - 1 : ℤ) x - besselJReal (n + 1 : ℤ) x) / 2 := by
    rw [div_eq_mul_inv, mul_comm, show ((2 : ℂ)⁻¹) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      Complex.re_ofReal_mul, Complex.sub_re]
    simp only [besselJReal, Complex.ofReal_intCast]
    ring
  have hfn : (fun t : ℝ => (Complex.besselJ (n : ℂ) t).re) = besselJReal n := by
    ext t
    simp [besselJReal]
  exact hfn ▸ hre ▸ hderiv.real_of_complex

/-- `besselJReal ν` is differentiable at every `x > 0`. -/
lemma differentiableAt_besselJReal {ν x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (besselJReal ν) x :=
  (hasDerivAt_besselJReal hx).differentiableAt

/-- For integer `n : ℤ`, `besselJReal n` is differentiable everywhere on `ℝ`. -/
lemma differentiable_besselJReal_int (n : ℤ) : Differentiable ℝ (besselJReal n) :=
  fun x => (hasDerivAt_besselJReal_int n x).differentiableAt

/-- For integer `n : ℤ`, `besselJReal n` is continuous everywhere on `ℝ`. -/
lemma continuous_besselJReal_int (n : ℤ) : Continuous (besselJReal n) :=
  (differentiable_besselJReal_int n).continuous

/-- For `0 ≤ ν`, `besselJReal ν` is continuous from the right at `0`. -/
theorem continuousWithinAt_besselJReal_zero {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousWithinAt (besselJReal ν) (Ici 0) 0 := by
  have hF : ContinuousAt (fun x : ℝ =>
      (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re) 0 := by
    have hc : Continuous fun x : ℝ =>
        Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2) :=
      (Complex.analyticOnNhd_regularizedHGFun_zero.continuousOn.comp_continuous
        (by fun_prop) fun _ => mem_univ _)
    exact (Complex.continuous_re.comp hc).continuousAt
  have hrpow : ContinuousWithinAt (fun x : ℝ => (x / 2) ^ ν) (Ici 0) 0 := by
    by_cases h0 : ν = 0
    · subst h0
      simp only [Real.rpow_zero]
      exact continuousWithinAt_const
    · have hpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm h0)
      exact ((Real.continuous_rpow_const hpos.le).comp
        (continuous_id.div_const 2)).continuousWithinAt
  have hmul : ContinuousWithinAt (fun x : ℝ => (x / 2) ^ ν *
      (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re) (Ici 0) 0 :=
    hrpow.mul hF.continuousWithinAt
  refine hmul.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun x hx => ?_) ?_
  · exact besselJReal_eq_re_regularizedHGFun hx
  · exact besselJReal_eq_re_regularizedHGFun le_rfl

/-- For `0 ≤ ν`, `besselJReal ν` is continuous on `[0, ∞)`. -/
theorem continuousOn_besselJReal_Ici {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (besselJReal ν) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · exact continuousWithinAt_besselJReal_zero hν
  · exact (differentiableAt_besselJReal hxpos).continuousAt.continuousWithinAt

/-- Three-term recurrence `2 ν J_ν(x) = x J_{ν-1}(x) + x J_{ν+1}(x)` for `0 ≤ x`. -/
theorem two_mul_self_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    2 * ν * besselJReal ν x = x * besselJReal (ν - 1) x + x * besselJReal (ν + 1) x := by
  rw [← Complex.ofReal_inj]
  push_cast
  simp_rw [ofReal_besselJReal hx]
  push_cast
  exact Complex.two_mul_self_mul_besselJ ν x

/-- Three-term recurrence for integer order `n : ℤ` and all `x : ℝ`. -/
theorem two_mul_self_mul_besselJReal_int (n : ℤ) (x : ℝ) :
    2 * (n : ℝ) * besselJReal n x =
      x * besselJReal (n - 1 : ℤ) x + x * besselJReal (n + 1 : ℤ) x := by
  rw [← Complex.ofReal_inj]
  push_cast
  rw [ofReal_besselJReal_int, show (n : ℝ) - 1 = ((n - 1 : ℤ) : ℝ) by push_cast; rfl,
    show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; rfl,
    ofReal_besselJReal_int, ofReal_besselJReal_int]
  simpa using Complex.two_mul_self_mul_besselJ n x

/-- `x J_ν'(x) = ν J_ν(x) - x J_{ν+1}(x)` for `0 < x`. -/
theorem mul_deriv_besselJReal_eq_add_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (besselJReal ν) x = ν * besselJReal ν x - x * besselJReal (ν + 1) x := by
  rw [(hasDerivAt_besselJReal hx).deriv]
  have hrec := two_mul_self_mul_besselJReal ν hx.le
  linarith

/-- `x J_ν'(x) = x J_{ν-1}(x) - ν J_ν(x)` for `0 < x`. -/
theorem mul_deriv_besselJReal_eq_sub_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (besselJReal ν) x = x * besselJReal (ν - 1) x - ν * besselJReal ν x := by
  rw [(hasDerivAt_besselJReal hx).deriv]
  have hrec := two_mul_self_mul_besselJReal ν hx.le
  linarith

/-- `x J_n'(x) = n J_n(x) - x J_{n+1}(x)` for integer `n : ℤ` and all `x : ℝ`. -/
theorem mul_deriv_besselJReal_eq_add_one_int (n : ℤ) (x : ℝ) :
    x * deriv (besselJReal n) x = (n : ℝ) * besselJReal n x - x * besselJReal (n + 1 : ℤ) x := by
  rw [(hasDerivAt_besselJReal_int n x).deriv]
  have hrec := two_mul_self_mul_besselJReal_int n x
  linarith

/-- `x J_n'(x) = x J_{n-1}(x) - n J_n(x)` for integer `n : ℤ` and all `x : ℝ`. -/
theorem mul_deriv_besselJReal_eq_sub_one_int (n : ℤ) (x : ℝ) :
    x * deriv (besselJReal n) x = x * besselJReal (n - 1 : ℤ) x - (n : ℝ) * besselJReal n x := by
  rw [(hasDerivAt_besselJReal_int n x).deriv]
  have hrec := two_mul_self_mul_besselJReal_int n x
  linarith

/-- Derivative of `x ↦ x ^ ν * J_ν(x)` for `0 < x` is `x ^ ν * J_{ν - 1}(x)`. -/
theorem hasDerivAt_rpow_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t ^ ν * besselJReal ν t) (x ^ ν * besselJReal (ν - 1) x) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ ν) (ν * x ^ (ν - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hj := hasDerivAt_besselJReal (ν := ν) hx
  have hmul := hpow.mul hj
  have hsub : ν * x ^ (ν - 1) = ν * x ^ ν / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    ring
  have hd : x * ((besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2) =
      x * besselJReal (ν - 1) x - ν * besselJReal ν x := by
    have := mul_deriv_besselJReal_eq_sub_one ν hx
    rwa [(hasDerivAt_besselJReal hx).deriv] at this
  have hval : ν * x ^ (ν - 1) * besselJReal ν x +
      x ^ ν * ((besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2) =
      x ^ ν * besselJReal (ν - 1) x := by
    rw [hsub]
    apply mul_left_cancel₀ hx.ne'
    calc
      x * (ν * x ^ ν / x * besselJReal ν x +
          x ^ ν * ((besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2))
        = ν * x ^ ν * besselJReal ν x +
            x ^ ν * (x * ((besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2)) := by
          field_simp [hx.ne']
      _ = ν * x ^ ν * besselJReal ν x +
            x ^ ν * (x * besselJReal (ν - 1) x - ν * besselJReal ν x) := by rw [hd]
      _ = x * (x ^ ν * besselJReal (ν - 1) x) := by ring
  exact hval ▸ hmul

/-- Derivative of `x ↦ x ^ (-ν) * J_ν(x)` for `0 < x` is `-x ^ (-ν) * J_{ν + 1}(x)`. -/
theorem hasDerivAt_rpow_neg_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t ^ (-ν) * besselJReal ν t) (-x ^ (-ν) * besselJReal (ν + 1) x) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ (-ν)) ((-ν) * x ^ (-ν - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hj := hasDerivAt_besselJReal (ν := ν) hx
  have hmul := hpow.mul hj
  have hsub : (-ν) * x ^ (-ν - 1) = -ν * x ^ (-ν) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    ring
  have hd : x * ((besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2) =
      ν * besselJReal ν x - x * besselJReal (ν + 1) x := by
    have := mul_deriv_besselJReal_eq_add_one ν hx
    rwa [(hasDerivAt_besselJReal hx).deriv] at this
  have hval : (-ν) * x ^ (-ν - 1) * besselJReal ν x +
      x ^ (-ν) * ((besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2) =
      -x ^ (-ν) * besselJReal (ν + 1) x := by
    rw [hsub]
    apply mul_left_cancel₀ hx.ne'
    calc
      x * ((-ν) * x ^ (-ν) / x * besselJReal ν x +
          x ^ (-ν) * ((besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2))
        = -ν * x ^ (-ν) * besselJReal ν x +
            x ^ (-ν) * (x * ((besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2)) := by
          field_simp [hx.ne']
      _ = -ν * x ^ (-ν) * besselJReal ν x +
            x ^ (-ν) * (ν * besselJReal ν x - x * besselJReal (ν + 1) x) := by rw [hd]
      _ = x * (-x ^ (-ν) * besselJReal (ν + 1) x) := by ring
  exact hval ▸ hmul

/-- Second derivative of `besselJReal ν` at `x > 0`. -/
theorem hasDerivAt_deriv_besselJReal {ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselJReal ν))
      ((deriv (besselJReal (ν - 1)) x - deriv (besselJReal (ν + 1)) x) / 2) x := by
  have h1 := hasDerivAt_besselJReal (ν := ν - 1) hx
  have h2 := hasDerivAt_besselJReal (ν := ν + 1) hx
  have hcomb : HasDerivAt (fun t => (besselJReal (ν - 1) t - besselJReal (ν + 1) t) / 2)
      ((deriv (besselJReal (ν - 1)) x - deriv (besselJReal (ν + 1)) x) / 2) x := by
    rw [h1.deriv, h2.deriv]
    exact (h1.sub h2).div_const 2
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t ht
  exact (hasDerivAt_besselJReal ht).deriv

/-- Second derivative of `besselJReal n` for integer `n : ℤ` everywhere on `ℝ`. -/
theorem hasDerivAt_deriv_besselJReal_int (n : ℤ) (x : ℝ) :
    HasDerivAt (deriv (besselJReal n))
      ((deriv (besselJReal (n - 1 : ℤ)) x - deriv (besselJReal (n + 1 : ℤ)) x) / 2) x := by
  have h1 := hasDerivAt_besselJReal_int (n - 1) x
  have h2 := hasDerivAt_besselJReal_int (n + 1) x
  have hcomb : HasDerivAt (fun t => (besselJReal (n - 1 : ℤ) t - besselJReal (n + 1 : ℤ) t) / 2)
      ((deriv (besselJReal (n - 1 : ℤ)) x - deriv (besselJReal (n + 1 : ℤ)) x) / 2) x := by
    rw [h1.deriv, h2.deriv]
    exact (h1.sub h2).div_const 2
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact (hasDerivAt_besselJReal_int n t).deriv

/-- `deriv (besselJReal ν)` is continuous on `(0, ∞)`. -/
lemma continuousOn_deriv_besselJReal_Ioi (ν : ℝ) :
    ContinuousOn (deriv (besselJReal ν)) (Ioi 0) :=
  fun _ hx => (hasDerivAt_deriv_besselJReal hx).continuousAt.continuousWithinAt

/-- **Bessel's differential equation** for `besselJReal ν` on `(0, ∞)`:
`x^2 J_ν''(x) + x J_ν'(x) + (x^2 - ν^2) J_ν(x) = 0`. -/
theorem besselODE (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselJReal ν)) x + x * deriv (besselJReal ν) x +
      (x ^ 2 - ν ^ 2) * besselJReal ν x = 0 := by
  have hd2 := (hasDerivAt_deriv_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt
  have hlhs : HasDerivAt (fun t => t * deriv (besselJReal ν) t)
      (1 * deriv (besselJReal ν) x + x * deriv (deriv (besselJReal ν)) x) x :=
    (hasDerivAt_id x).mul hd2
  have hrhs : HasDerivAt (fun t => ν * besselJReal ν t - t * besselJReal (ν + 1) t)
      (ν * deriv (besselJReal ν) x -
        (1 * besselJReal (ν + 1) x + x * deriv (besselJReal (ν + 1)) x)) x := by
    have h1 := ((hasDerivAt_besselJReal (ν := ν) hx).const_mul ν)
    have h2 := ((hasDerivAt_id x).mul (hasDerivAt_besselJReal (ν := ν + 1) hx))
    rw [← (hasDerivAt_besselJReal (ν := ν) hx).deriv] at h1
    rw [← (hasDerivAt_besselJReal (ν := ν + 1) hx).deriv] at h2
    exact h1.sub h2
  have heq_ev : ∀ᶠ t in 𝓝 x,
      t * deriv (besselJReal ν) t = ν * besselJReal ν t - t * besselJReal (ν + 1) t := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact mul_deriv_besselJReal_eq_add_one ν ht
  have heq := (hrhs.congr_of_eventuallyEq heq_ev).unique hlhs
  have hrec1 := mul_deriv_besselJReal_eq_add_one ν hx
  have hrec2 := mul_deriv_besselJReal_eq_sub_one (ν + 1) hx
  rw [add_sub_cancel_right] at hrec2
  linear_combination -x * heq + ν * hrec1 - x * hrec2

/-- **Bessel's differential equation** for integer order `n : ℤ` on all of `ℝ`. -/
theorem besselODE_int (n : ℤ) (x : ℝ) :
    x ^ 2 * deriv (deriv (besselJReal n)) x + x * deriv (besselJReal n) x +
      (x ^ 2 - (n : ℝ) ^ 2) * besselJReal n x = 0 := by
  have hd2 := (hasDerivAt_deriv_besselJReal_int n x).differentiableAt.hasDerivAt
  have hlhs : HasDerivAt (fun t => t * deriv (besselJReal n) t)
      (1 * deriv (besselJReal n) x + x * deriv (deriv (besselJReal n)) x) x :=
    (hasDerivAt_id x).mul hd2
  have hrhs : HasDerivAt (fun t => (n : ℝ) * besselJReal n t - t * besselJReal (n + 1 : ℤ) t)
      ((n : ℝ) * deriv (besselJReal n) x -
        (1 * besselJReal (n + 1 : ℤ) x + x * deriv (besselJReal (n + 1 : ℤ)) x)) x := by
    have h1 := ((hasDerivAt_besselJReal_int n x).const_mul (n : ℝ))
    have h2 := ((hasDerivAt_id x).mul (hasDerivAt_besselJReal_int (n + 1) x))
    rw [← (hasDerivAt_besselJReal_int n x).deriv] at h1
    rw [← (hasDerivAt_besselJReal_int (n + 1) x).deriv] at h2
    exact h1.sub h2
  have heq := (hrhs.congr_of_eventuallyEq
    (Eventually.of_forall fun t => mul_deriv_besselJReal_eq_add_one_int n t)).unique hlhs
  have hrec1 := mul_deriv_besselJReal_eq_add_one_int n x
  have hrec2 := mul_deriv_besselJReal_eq_sub_one_int (n + 1) x
  have hn : (n + 1 - 1 : ℤ) = n := by omega
  rw [hn] at hrec2
  push_cast at heq hrec1 hrec2 ⊢
  linear_combination -x * heq + (n : ℝ) * hrec1 - x * hrec2

/-- `J_0'(x) = -J_1(x)` for all `x : ℝ`. -/
theorem deriv_besselJReal_zero (x : ℝ) : deriv (besselJReal 0) x = -besselJReal 1 x := by
  have h := (hasDerivAt_besselJReal_int 0 x).deriv
  have hneg := besselJReal_neg_int 1 x
  simp only [Int.cast_zero, zero_sub, zero_add, Int.cast_neg, Int.cast_one, zpow_one,
    neg_mul, one_mul] at h hneg ⊢
  rw [h, hneg]
  ring

/-! ### Poisson integral representation and semicircle cosine integral -/

private lemma beta_ofReal_integrand_eq (u v : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Complex.reCLM ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)) =
      x ^ (u - 1) * (1 - x) ^ (v - 1) := by
  have h1 : (x : ℂ) ^ ((u : ℂ) - 1) = ((x ^ (u - 1) : ℝ) : ℂ) := by
    rw [show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hx.1.le]
  have h2 : (1 - (x : ℂ)) ^ ((v : ℂ) - 1) = (((1 - x) ^ (v - 1) : ℝ) : ℂ) := by
    rw [show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      show (v : ℂ) - 1 = ((v - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  rw [Complex.reCLM_apply, h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma betaIntegral_ofReal_eq (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (Complex.betaIntegral u v).re =
      ∫ x in Ioo (0 : ℝ) 1, x ^ (u - 1) * (1 - x) ^ (v - 1) := by
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ ((u : ℂ) - 1) *
      (1 - (x : ℂ)) ^ ((v : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa) (by simpa)
  have hcomm := Complex.reCLM.integral_comp_comm (hint.1.mono_set Set.Ioo_subset_Ioc_self)
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← Complex.reCLM_apply]
  change (Complex.reCLM (∫ x in Ioo (0 : ℝ) 1, _)) = _
  rw [← hcomm]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx =>
    beta_ofReal_integrand_eq u v hx

private lemma betaIntegrableOn_Ioo (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun x : ℝ => x ^ (u - 1) * (1 - x) ^ (v - 1)) (Ioo (0 : ℝ) 1) := by
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ ((u : ℂ) - 1) *
      (1 - (x : ℂ)) ^ ((v : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa) (by simpa)
  have hc : IntegrableOn (fun x : ℝ => Complex.reCLM ((x : ℂ) ^ ((u : ℂ) - 1) *
      (1 - (x : ℂ)) ^ ((v : ℂ) - 1))) (Ioo (0 : ℝ) 1) :=
    Complex.reCLM.integrable_comp (hint.1.mono_set Set.Ioo_subset_Ioc_self)
  exact hc.congr_fun (fun x hx => beta_ofReal_integrand_eq u v hx) measurableSet_Ioo

private lemma image_sq_Ioo_zero_one : (fun t : ℝ => t ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
  ext u
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨sq_pos_of_pos ht0, by nlinarith⟩
  · rintro ⟨hu0, hu1⟩
    refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
    exact Real.sqrt_lt' (by positivity) |>.mpr (by simpa using hu1)

private lemma sq_change_var_key {ν : ℝ} (n : ℕ) :
    EqOn (fun t : ℝ => |2 * t| • ((t ^ 2) ^ ((n : ℝ) - 1 / 2) * (1 - t ^ 2) ^ (ν - 1 / 2)))
      (fun t => 2 * ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n))) (Ioo 0 1) := by
  intro t ht
  have ht0 : 0 < t := ht.1
  simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * t)]
  have hp : t * (t ^ 2) ^ ((n : ℝ) - 1 / 2) = t ^ (2 * n) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
    have hexp : ((2 : ℕ) : ℝ) * ((n : ℝ) - 1 / 2) = ((2 * n : ℕ) : ℝ) - 1 := by
      push_cast; ring
    rw [hexp, Real.rpow_sub ht0, Real.rpow_one, Real.rpow_natCast]
    field_simp [ht0.ne']
  calc
    2 * t * ((t ^ 2) ^ ((n : ℝ) - 1 / 2) * (1 - t ^ 2) ^ (ν - 1 / 2))
      = 2 * ((1 - t ^ 2) ^ (ν - 1 / 2) * (t * (t ^ 2) ^ ((n : ℝ) - 1 / 2))) := by ring
    _ = 2 * ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)) := by rw [hp]

private lemma integral_Ioo_one_sub_sq_mul_pow_two_mul {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) :
    IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)) (Ioo (0 : ℝ) 1) ∧
      ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n) =
        (1 / 2 : ℝ) * (Real.Gamma (n + 1 / 2) * Real.Gamma (ν + 1 / 2) /
          Real.Gamma (ν + 1 + n)) := by
  let g : ℝ → ℝ := fun u => u ^ ((n : ℝ) - 1 / 2) * (1 - u) ^ (ν - 1 / 2)
  have hu : 0 < (n : ℝ) + 1 / 2 := by positivity
  have hv : 0 < ν + 1 / 2 := by linarith
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    refine (betaIntegrableOn_Ioo (n + 1 / 2) (ν + 1 / 2) hu hv).congr_fun
      (fun u _ => ?_) measurableSet_Ioo
    simp only [g, show (n : ℝ) + 1 / 2 - 1 = (n : ℝ) - 1 / 2 by ring,
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * t) (Ioo 0 1) t :=
    fun t _ => by convert (hasDerivAt_pow 2 t).hasDerivWithinAt using 1; ring
  have hinj : InjOn (fun x : ℝ => x ^ 2) (Ioo (0 : ℝ) 1) := fun _ ha _ hb hab => by
    nlinarith [ha.1, hb.1]
  have hint_sq : IntegrableOn (fun t => |2 * t| • g (t ^ 2)) (Ioo (0 : ℝ) 1) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      image_sq_Ioo_zero_one]
    exact hg_int
  have hint_two : IntegrableOn (fun t : ℝ => 2 * ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)))
      (Ioo (0 : ℝ) 1) :=
    hint_sq.congr_fun (sq_change_var_key n) measurableSet_Ioo
  refine ⟨?_, ?_⟩
  · have hhalf : IntegrableOn (fun t : ℝ =>
        (1 / 2 : ℝ) * (2 * ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)))) (Ioo (0 : ℝ) 1) :=
      hint_two.const_mul (1 / 2 : ℝ)
    exact hhalf.congr_fun (fun t _ => by ring) measurableSet_Ioo
  · have hJac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
    rw [image_sq_Ioo_zero_one] at hJac
    have hcongr := MeasureTheory.setIntegral_congr_fun (μ := volume) measurableSet_Ioo
      (sq_change_var_key (ν := ν) n)
    have h2 : ∫ t in Ioo (0 : ℝ) 1, 2 * ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)) =
        2 * ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n) :=
      MeasureTheory.integral_const_mul 2 _
    have hg_eq : ∫ u in Ioo (0 : ℝ) 1, g u =
        2 * ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n) := by
      calc
        ∫ u in Ioo (0 : ℝ) 1, g u
          = ∫ t in Ioo (0 : ℝ) 1, |2 * t| • g (t ^ 2) := hJac
        _ = ∫ t in Ioo (0 : ℝ) 1, 2 * ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)) := hcongr
        _ = 2 * ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n) := h2
    have hbeta := betaIntegral_ofReal_eq (n + 1 / 2) (ν + 1 / 2) hu hv
    have hgamma := Complex.betaIntegral_eq_Gamma_mul_div
      ((n + 1 / 2 : ℝ) : ℂ) ((ν + 1 / 2 : ℝ) : ℂ)
      (by simpa using hu) (by simpa using hv)
    have hre : (Complex.betaIntegral ((n + 1 / 2 : ℝ) : ℂ) ((ν + 1 / 2 : ℝ) : ℂ)).re =
        Real.Gamma (n + 1 / 2) * Real.Gamma (ν + 1 / 2) / Real.Gamma (ν + 1 + n) := by
      rw [hgamma, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
        Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re,
        show (n : ℝ) + 1 / 2 + (ν + 1 / 2) = ν + 1 + n by ring]
    have hbeta_eq : ∫ u in Ioo (0 : ℝ) 1, g u =
        Real.Gamma (n + 1 / 2) * Real.Gamma (ν + 1 / 2) / Real.Gamma (ν + 1 + n) := by
      rw [← hre, hbeta]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      simp only [g, show (n : ℝ) - 1 / 2 = (n : ℝ) + 1 / 2 - 1 by ring,
        show ν - 1 / 2 = ν + 1 / 2 - 1 by ring]
    linarith [hg_eq, hbeta_eq]

private lemma gamma_add_half_eq_factorial (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) = ((2 * n)! : ℝ) / (4 ^ n * n !) * Real.sqrt Real.pi := by
  have hdup := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + 1 / 2)
  have hgn1 : Real.Gamma ((n : ℝ) + 1 / 2 + 1 / 2) = (n ! : ℝ) := by
    rw [show (n : ℝ) + 1 / 2 + 1 / 2 = (n : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
  have h2n : Real.Gamma (2 * ((n : ℝ) + 1 / 2)) = ((2 * n)! : ℝ) := by
    rw [show 2 * ((n : ℝ) + 1 / 2) = ((2 * n : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have h2pow : (2 : ℝ) ^ (1 - 2 * ((n : ℝ) + 1 / 2)) = ((4 : ℝ) ^ n)⁻¹ := by
    rw [show 1 - 2 * ((n : ℝ) + 1 / 2) = -((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [hgn1, h2n, h2pow] at hdup
  have hpos : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  rw [show ((n : ℝ) + 1 / 2) = (2 * (n : ℝ) + 1) / 2 by ring] at hdup ⊢
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  calc
    Real.Gamma ((2 * (n : ℝ) + 1) / 2) * (4 ^ n * ↑n !)
      = (Real.Gamma ((2 * (n : ℝ) + 1) / 2) * ↑n !) * 4 ^ n := by ring
    _ = ((2 * n)! : ℝ) * (4 ^ n)⁻¹ * Real.sqrt Real.pi * 4 ^ n := by rw [hdup]
    _ = ((2 * n)! : ℝ) * Real.sqrt Real.pi := by field_simp [h4]

private lemma integral_Ioc_one_sub_sq_mul_pow_two_mul {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) :
    IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)) (Ioc (-1) 1) ∧
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n) =
        ((2 * n)! : ℝ) / (4 ^ n * n !) * Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) /
          Real.Gamma (ν + 1 + n) := by
  let h : ℝ → ℝ := fun t => (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)
  obtain ⟨hint_pos, hval_pos⟩ := integral_Ioo_one_sub_sq_mul_pow_two_mul hν n
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => -x) (-1) (Ioo 0 1) t :=
    fun t _ => (hasDerivAt_neg t).hasDerivWithinAt
  have him : (fun x : ℝ => -x) '' Ioo (0 : ℝ) 1 = Ioo (-1) 0 := by
    ext y
    exact ⟨fun ⟨x, hx, hy⟩ => ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun hy => ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, neg_neg y⟩⟩
  have hinj : InjOn (fun x : ℝ => -x) (Ioo (0 : ℝ) 1) := fun _ _ _ _ he => neg_inj.mp he
  have hkey : EqOn (fun t => |(-1 : ℝ)| • h (-t)) h (Ioo 0 1) := fun t _ => by simp [h, pow_mul]
  have hint_neg : IntegrableOn h (Ioo (-1) 0) := by
    rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact hint_pos.congr_fun hkey.symm measurableSet_Ioo
  have hval_neg : ∫ t in Ioo (-1 : ℝ) 0, h t = ∫ t in Ioo (0 : ℝ) 1, h t := by
    rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj h]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hkey
  have hae : (Ioc (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (-1) 0 ∪ Ioo 0 1 := by
    have hunion : Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 = Ioo (-1) 1 \ {0} := by
      ext t
      simp only [mem_union, mem_Ioo, Set.mem_sdiff]
      grind
    rw [hunion]
    exact MeasureTheory.Ioo_ae_eq_Ioc.symm.trans
      (MeasureTheory.sdiff_ae_eq_self.mpr
        (MeasureTheory.measure_mono_null Set.inter_subset_right
          (MeasureTheory.measure_singleton 0))).symm
  have hint_Ioc : IntegrableOn h (Ioc (-1) 1) := (hint_neg.union hint_pos).congr_set_ae hae
  have hval_Ioc : ∫ t in (-1 : ℝ)..1, h t =
      Real.Gamma (n + 1 / 2) * Real.Gamma (ν + 1 / 2) / Real.Gamma (ν + 1 + n) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.setIntegral_congr_set hae,
      MeasureTheory.setIntegral_union (by rw [disjoint_iff]; ext; simp; grind)
        measurableSet_Ioo hint_neg hint_pos,
      hval_neg, hval_pos]
    ring
  refine ⟨hint_Ioc, ?_⟩
  rw [hval_Ioc, gamma_add_half_eq_factorial n]

private lemma summable_norm_poisson_series {ν : ℝ} (hν : -1 / 2 < ν) (a : ℝ) :
    Summable fun n : ℕ => ∫ t in Ioc (-1 : ℝ) 1,
      ‖(1 - t ^ 2) ^ (ν - 1 / 2) * ((-1) ^ n * a ^ (2 * n) * t ^ (2 * n) / (2 * n)!)‖ := by
  let F : ℕ → ℝ → ℝ := fun n t =>
    (1 - t ^ 2) ^ (ν - 1 / 2) * ((-1) ^ n * a ^ (2 * n) * t ^ (2 * n) / (2 * n)!)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioc (-1) 1) := by
    intro n
    have h0 : IntegrableOn _ (Ioc (-1 : ℝ) 1) :=
      (integral_Ioc_one_sub_sq_mul_pow_two_mul hν n).1.mul_const
        ((-1) ^ n * a ^ (2 * n) / (2 * n)!)
    exact h0.congr_fun (fun t _ => by simp only [F]; ring) measurableSet_Ioc
  have h0_int := (integral_Ioc_one_sub_sq_mul_pow_two_mul hν 0).1
  have hbound : ∀ n : ℕ, ∫ t in Ioc (-1 : ℝ) 1, ‖F n t‖ ≤
      (a ^ (2 * n) / (2 * n)!) * ∫ t in Ioc (-1 : ℝ) 1, (1 - t ^ 2) ^ (ν - 1 / 2) := by
    intro n
    rw [← MeasureTheory.integral_const_mul]
    have h0_int' : IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ (ν - 1 / 2)) (Ioc (-1) 1) := by
      simpa using h0_int
    refine MeasureTheory.setIntegral_mono_on (hF_int n).norm
      (h0_int'.const_mul (a ^ (2 * n) / (2 * n)!)) measurableSet_Ioc
      fun t ht => ?_
    have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have ht1 : t ^ (2 * n) ≤ 1 := by
      rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg t) (by nlinarith [abs_le.mp habs])
    have h0nn : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have hnn : 0 ≤ a ^ (2 * n) := by rw [pow_mul]; positivity
    have htnn : 0 ≤ t ^ (2 * n) := by rw [pow_mul]; positivity
    have hpos_coeff : 0 ≤ a ^ (2 * n) / (2 * n)! * ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)) :=
      mul_nonneg (div_nonneg hnn (by positivity)) (mul_nonneg h0nn htnn)
    have hFnorm : ‖F n t‖ = (a ^ (2 * n) / (2 * n)!) *
        ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)) := by
      rw [Real.norm_eq_abs, show F n t = (-1) ^ n * ((a ^ (2 * n) / (2 * n)!) *
        ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n))) by simp only [F]; ring,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpos_coeff]
    rw [hFnorm]
    calc
      a ^ (2 * n) / (2 * n)! * ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n))
        ≤ a ^ (2 * n) / (2 * n)! * ((1 - t ^ 2) ^ (ν - 1 / 2) * 1) := by gcongr
      _ = a ^ (2 * n) / (2 * n)! * (1 - t ^ 2) ^ (ν - 1 / 2) := by ring
  refine Summable.of_nonneg_of_le
    (fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hbound ?_
  have hcosh : Summable fun n : ℕ => |a| ^ (2 * n) / (2 * n)! :=
    (Real.hasSum_cosh |a|).summable
  refine (hcosh.mul_right (∫ t in Ioc (-1 : ℝ) 1, (1 - t ^ 2) ^ (ν - 1 / 2))).congr fun n => ?_
  simp only [pow_mul, sq_abs]

/-- **Poisson integral representation** for `besselJReal` valid for all `a : ℝ` (including `0`)
in hypergeometric form, for `-1 / 2 < ν`. -/
theorem integral_rpow_one_sub_sq_mul_cos_eq_re_regularizedHGFun
    {ν : ℝ} (hν : -1 / 2 < ν) (a : ℝ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (a * t) =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) *
        (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a : ℂ) / 2) ^ 2)).re := by
  let F : ℕ → ℝ → ℝ := fun n t =>
    (1 - t ^ 2) ^ (ν - 1 / 2) * ((-1) ^ n * a ^ (2 * n) * t ^ (2 * n) / (2 * n)!)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioc (-1 : ℝ) 1) := by
    intro n
    have h0 : IntegrableOn _ (Ioc (-1 : ℝ) 1) :=
      (integral_Ioc_one_sub_sq_mul_pow_two_mul hν n).1.mul_const
        ((-1) ^ n * a ^ (2 * n) / (2 * n)!)
    exact h0.congr_fun (fun t _ => by simp only [F]; ring) measurableSet_Ioc
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
    (summable_norm_poisson_series hν a)
  have hsum_F : ∀ t : ℝ, ∑' n : ℕ, F n t = (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (a * t) := by
    intro t
    have hF_rw : ∀ n : ℕ, F n t =
        (1 - t ^ 2) ^ (ν - 1 / 2) * ((-1) ^ n * (a * t) ^ (2 * n) / (2 * n)!) := by
      intro n; simp only [F]; rw [mul_pow]; ring
    simp_rw [hF_rw, tsum_mul_left, (Real.hasSum_cos (a * t)).tsum_eq]
  rw [intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [← hsum_F]
  rw [← htsum]
  have hterm : ∀ n : ℕ, ∫ t in Ioc (-1 : ℝ) 1, F n t =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) *
        ((-1) ^ n * ((a / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n))) := by
    intro n
    have hfn : (fun t => F n t) =
        fun t => ((-1) ^ n * a ^ (2 * n) / (2 * n)!) *
          ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)) := by
      ext t; simp only [F]; ring
    rw [hfn, MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num),
      (integral_Ioc_one_sub_sq_mul_pow_two_mul hν n).2]
    have hfac : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
    have h4 : (4 : ℝ) ^ n * ((a / 2) ^ 2) ^ n = a ^ (2 * n) := by rw [← mul_pow]; ring_nf
    rw [← h4]
    field_simp [hfac]
  simp_rw [hterm, tsum_mul_left]
  rw [regularizedHGFun_neg_half_sq_re_eq_tsum]

/-- **Poisson integral representation** [Sonin1880, §II, No. 26, p. 27]: for `-1 / 2 < ν` and
`0 < a`,
`∫ t in (-1)..1, (1 - t^2)^(ν - 1/2) * cos (a * t) = √π * Γ(ν + 1/2) * (2 / a)^ν * J_ν(a)`. -/
theorem besselJReal_poisson_integral {ν a : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (a * t) =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) * (2 / a) ^ ν * besselJReal ν a := by
  rw [integral_rpow_one_sub_sq_mul_cos_eq_re_regularizedHGFun hν a,
    besselJReal_eq_re_regularizedHGFun ha.le]
  have hinv : (2 / a) ^ ν * (a / 2) ^ ν = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (2 / a) * (a / 2) = 1 by field_simp [ha.ne'], Real.one_rpow]
  calc
    Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) *
        (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a : ℂ) / 2) ^ 2)).re
      = Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) * ((2 / a) ^ ν * (a / 2) ^ ν) *
          (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a : ℂ) / 2) ^ 2)).re := by
        rw [hinv, mul_one]
    _ = Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) * (2 / a) ^ ν * ((a / 2) ^ ν *
          (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a : ℂ) / 2) ^ 2)).re) := by ring

/-- Semicircle cosine integral (`ν = 1` specialization of `besselJReal_poisson_integral`):
`∫ t in (-1)..1, √(1 - t^2) * cos (a * t) = π * J_1(a) / a` for `a ≠ 0`. -/
theorem integral_sqrt_one_sub_sq_mul_cos {a : ℝ} (ha : a ≠ 0) :
    ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) * Real.cos (a * t) =
      Real.pi * besselJReal 1 a / a := by
  have hcongr : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) * Real.cos (a * t) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) * Real.cos (a * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hb := besselJReal_int_eq_re_regularizedHGFun 1 a
  norm_num at hb
  rw [hcongr, integral_rpow_one_sub_sq_mul_cos_eq_re_regularizedHGFun (by norm_num) a, hb]
  have hgamma : Real.Gamma ((1 : ℝ) + 1 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hgamma, show (((1 : ℝ) : ℂ) + 1) = 2 by norm_num]
  have hpi : Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = Real.pi / 2 := by
    rw [mul_div_assoc', Real.mul_self_sqrt Real.pi_pos.le]
  calc
    Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) *
        (Complex.regularizedHGFun 0 {2} (-((a : ℂ) / 2) ^ 2)).re
      = Real.pi * (a / 2 *
          (Complex.regularizedHGFun 0 {2} (-((a : ℂ) / 2) ^ 2)).re) / a := by
        rw [hpi]
        field_simp [ha]

private example : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) = Real.pi / 2 := by
  have hcongr : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) * Real.cos (0 * t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [hcongr, integral_rpow_one_sub_sq_mul_cos_eq_re_regularizedHGFun (by norm_num) 0]
  have hgamma : Real.Gamma ((1 : ℝ) + 1 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hreg : Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ) + 1} (-(((0 : ℝ) : ℂ) / 2) ^ 2) = 1 := by
    rw [show -(((0 : ℝ) : ℂ) / 2) ^ 2 = 0 by simp, Complex.regularizedHGFun_zero,
      Complex.regularizedHGFunCoeff]
    simp only [Multiset.map_zero, Multiset.prod_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      Multiset.map_singleton, Multiset.prod_singleton, Nat.cast_zero, add_zero, one_div]
    rw [show ((1 : ℝ) : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, inv_one]
  rw [hgamma, hreg, Complex.one_re, mul_one, mul_div_assoc',
    Real.mul_self_sqrt Real.pi_pos.le]

end Cslib.ForMathlib.Bessel
