/-
Copyright (c) 2024 Alex Kontorovich, Terence Tao,
  2026 PrimeNumberTheoremAnd Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich, Terence Tao, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobolev spaces `W^{n,1}(ℝ, E)` and compact-cutoff approximation in `W^{2,1}(ℝ, ℂ)`

This module introduces spaces of compactly supported `C^n` functions (`CS n E`), smooth `C^2`
real cutoff functions (`trunc`), and `L¹` Sobolev spaces (`W1 n E`, with `W21 := W1 2 ℂ`),
together with scaling, differentiation, and cutoff-approximation results used downstream for
Fourier-decay estimates in analytic number theory.

Ported and adapted from `PrimeNumberTheoremAnd.Sobolev` in
[AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
(Apache-2.0, commit `471f10c8164d59ed782680c5cd5d884e632e43c9`). Local adaptations place public
declarations under `Cslib.ForMathlib.Analysis`, remove redundant real-to-complex smoothness
wrappers in favor of `Complex.ofRealCLM.contDiff`, generalize `ofCS` and `W1` integrability helpers
to arbitrary `n : ℕ` and normed spaces `E`, reuse Mathlib's `HasCompactSupport` and
`iteratedDeriv_sub` lemmas, and factor `W21_approximation` across clean `CS`, `trunc`, and `W21`
interface lemmas.

## Main definitions

* `Cslib.ForMathlib.Analysis.CS`: compactly supported `C^n` functions `ℝ → E`.
* `Cslib.ForMathlib.Analysis.trunc`: `C²` compactly supported cutoff functions `g : ℝ → ℝ`
  satisfying `1_{[-1, 1]} ≤ g ≤ 1_{(-2, 2)}`.
* `Cslib.ForMathlib.Analysis.W1`, `Cslib.ForMathlib.Analysis.W21`: `C^n` functions `ℝ → E` whose
  iterated derivatives up to order `n` are integrable, and the specialization `W21 := W1 2 ℂ`.
* `Cslib.ForMathlib.Analysis.W21.norm`: the `W^{2,1}` norm
  `(∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)`.

## Main results

* `Cslib.ForMathlib.Analysis.W21_approximation`: for any `f : W21` and cutoff `g : trunc`, the
  truncated functions `g.scale R * f` converge to `f` in `W21` norm as `R → ∞`.
-/

@[expose] public section

namespace Cslib.ForMathlib.Analysis

open Real Complex MeasureTheory Filter Topology SchwartzMap
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Compactly supported `C^n` functions `ℝ → E`. -/
@[ext]
structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying function `ℝ → E`. -/
  toFun : ℝ → E
  /-- `C^n` regularity of `toFun`. -/
  h1 : ContDiff ℝ n toFun
  /-- Compact support of `toFun`. -/
  h2 : HasCompactSupport toFun

/-- Smooth `C²` real cutoff functions satisfying `1_{[-1, 1]} ≤ g ≤ 1_{(-2, 2)}`. -/
@[ext]
structure trunc extends CS 2 ℝ where
  /-- Lower bound by the indicator of `[-1, 1]`. -/
  h3 : (Set.Icc (-1 : ℝ) 1).indicator 1 ≤ toFun
  /-- Upper bound by the indicator of `(-2, 2)`. -/
  h4 : toFun ≤ (Set.Ioo (-2 : ℝ) 2).indicator 1

/-- Functions `ℝ → E` of class `C^n` whose iterated derivatives up to order `n` are integrable. -/
@[ext]
structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying function `ℝ → E`. -/
  toFun : ℝ → E
  /-- `C^n` regularity of `toFun`. -/
  smooth : ContDiff ℝ n toFun
  /-- Integrability of `iteratedDeriv k toFun` for all `k ≤ n`. -/
  integrable : ∀ ⦃k : ℕ⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

/-- The complex second-order `L¹` Sobolev space `W^{2,1}(ℝ, ℂ)`. -/
abbrev W21 := W1 2 ℂ

namespace CS

variable {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where
  coe f := ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.comp f.h1,
    f.h2.comp_left Complex.ofReal_zero⟩

@[simp]
lemma coe_complex_apply (f : CS n ℝ) (x : ℝ) : ((f : CS n ℂ) x) = (f x : ℂ) := rfl

/-- Negation on compactly supported `C^n` functions. -/
def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := f.h2.neg

instance : Neg (CS n E) where neg := neg

@[simp]
lemma neg_apply (f : CS n E) (x : ℝ) : (-f) x = -f x := rfl

/-- Real scalar multiplication on compactly supported `C^n` functions. -/
def smul (R : ℝ) (f : CS n E) : CS n E :=
  ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp]
lemma smul_apply (R : ℝ) (f : CS n E) (x : ℝ) : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

lemma bounded (f : CS n E) : ∃ C, ∀ v, ‖f v‖ ≤ C :=
  f.h2.exists_bound_of_continuous f.continuous

/-- Derivative of a compactly supported `C^{n+1}` function, as an element of `CS n E`. -/
noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

@[simp]
lemma deriv_apply (f : CS (n + 1) E) (x : ℝ) : f.deriv x = _root_.deriv f x := rfl

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul (R : ℝ) (f : CS (n + 1) E) : (R • f).deriv = R • f.deriv := by
  ext x
  exact ((f.hasDerivAt x).const_smul R).deriv

/-- Spatial dilation `x ↦ g (R⁻¹ • x)` for `R ≠ 0`, and `0` when `R = 0`. -/
noncomputable def scale (g : CS n E) (R : ℝ) : CS n E :=
  if h : R = 0 then
    ⟨0, contDiff_const, HasCompactSupport.zero⟩
  else
    ⟨fun x => g (R⁻¹ • x), g.h1.comp (contDiff_const_smul R⁻¹), g.h2.comp_smul (inv_ne_zero h)⟩

@[simp]
lemma scale_zero_apply (g : CS n E) (x : ℝ) : g.scale 0 x = 0 := by
  simp [scale]

@[simp]
lemma scale_apply {g : CS n E} {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    g.scale R x = g (R⁻¹ • x) := by
  simp [scale, hR]

lemma deriv_scale (f : CS (n + 1) E) (R : ℝ) :
    (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  ext v
  by_cases hR : R = 0
  · rw [hR, deriv_apply, show (f.scale 0 : ℝ → E) = fun _ => 0 from funext (scale_zero_apply f),
      deriv_const', smul_apply, scale_zero_apply, smul_zero]
  · have hfun : (f.scale R : ℝ → E) = f ∘ HSMul.hSMul R⁻¹ := funext (scale_apply hR)
    rw [deriv_apply, hfun, smul_apply, scale_apply hR]
    simpa using ((f.hasDerivAt (R⁻¹ • v)).scomp v ((hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale_apply (f : CS (n + 1) E) (R v : ℝ) :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert (f.scale R).hasDerivAt x using 1
  rw [deriv_scale_apply]
  rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) :
    Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  have h0 : Tendsto (fun R : ℝ => R⁻¹ • x) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).smul_const x
  refine (f.continuous.continuousAt.tendsto.comp h0).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with R hR
  simp [hR]

lemma eventuallyEq_scale_of_eventuallyEq_nhds {f : CS n E} {c : E}
    (hf : f =ᶠ[𝓝 0] fun _ => c) (v : ℝ) :
    ∀ᶠ R in atTop, f.scale R v = c := by
  have h0 : Tendsto (fun R : ℝ => R⁻¹ • v) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).smul_const v
  filter_upwards [h0.eventually hf, eventually_ne_atTop 0] with R hR hRne
  simpa [hRne] using hR

lemma integrable_scale_mul (u : CS n ℝ) (R : ℝ) {φ : ℝ → ℂ} (hφ : Integrable φ) :
    Integrable (fun v => (u.scale R v : ℂ) * φ v) := by
  obtain ⟨C, hC⟩ := u.bounded
  refine (hφ.norm.const_mul (max C 0)).mono'
    ((Complex.continuous_ofReal.comp (u.scale R).continuous).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun v => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hR : R = 0
  · simp [hR]
  · rw [scale_apply hR]
    have hv : |u (R⁻¹ • v)| ≤ C := by simpa using hC (R⁻¹ • v)
    exact hv.trans (le_max_left _ _)

lemma tendsto_integral_norm_scale_mul_of_eventuallyEq_zero
    {u : CS n ℝ} (hu : u =ᶠ[𝓝 0] fun _ => (0 : ℝ)) {φ : ℝ → ℂ} (hφ : Integrable φ) :
    Tendsto (fun R => ∫ v, ‖(u.scale R v : ℂ) * φ v‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := u.bounded
  have e1 : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (fun v => ‖(u.scale R v : ℂ) * φ v‖) volume :=
    Eventually.of_forall fun R => (u.integrable_scale_mul R hφ).norm.aestronglyMeasurable
  have e2 : ∀ᶠ R : ℝ in atTop, ∀ᵐ v : ℝ, ‖‖(u.scale R v : ℂ) * φ v‖‖ ≤ max C 0 * ‖φ v‖ := by
    refine Eventually.of_forall fun R => Eventually.of_forall fun v => ?_
    rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hR : R = 0
    · simp [hR]
    · rw [scale_apply hR]
      have hv : |u (R⁻¹ • v)| ≤ C := by simpa using hC (R⁻¹ • v)
      exact hv.trans (le_max_left _ _)
  have e4 : ∀ᵐ v : ℝ, Tendsto (fun R : ℝ => ‖(u.scale R v : ℂ) * φ v‖) atTop (𝓝 0) := by
    refine Eventually.of_forall fun v => tendsto_norm_zero.comp (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventuallyEq_scale_of_eventuallyEq_nhds hu v] with R hR
    simp [hR]
  simpa using tendsto_integral_filter_of_dominated_convergence (f := (0 : ℝ → ℝ))
    (fun v => max C 0 * ‖φ v‖) e1 e2 (hφ.norm.const_mul _) e4

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x :=
  (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans (Set.indicator_le_self' (by simp) x)

lemma eventuallyEq_one_nhds_zero (g : trunc) : g =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
  have hmem : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  exact eventually_of_mem hmem fun x hx =>
    le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x)

@[simp]
lemma apply_zero (g : trunc) : g 0 = 1 :=
  g.eventuallyEq_one_nhds_zero.eq_of_nhds

lemma abs_one_sub_scale_le_one (g : trunc) (R v : ℝ) : |1 - g.scale R v| ≤ 1 := by
  by_cases hR : R = 0
  · simp [hR]
  · rw [CS.scale_apply hR, abs_le]
    constructor <;> linarith [g.le_one (R⁻¹ • v), g.nonneg (R⁻¹ • v)]

lemma integrable_one_sub_scale_mul (g : trunc) (R : ℝ) {φ : ℝ → ℂ} (hφ : Integrable φ) :
    Integrable (fun v => (1 - g.scale R v : ℂ) * φ v) := by
  have hm : AEStronglyMeasurable (fun v => ((1 : ℂ) - (g.scale R v : ℂ)) * φ v) volume :=
    (Continuous.sub continuous_const
      (Complex.continuous_ofReal.comp (g.scale R).continuous)).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable
  refine hφ.norm.mono' hm (Eventually.of_forall fun v => ?_)
  have hnorm : ‖(1 : ℂ) - (g.scale R v : ℂ)‖ = |1 - g.scale R v| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, hnorm]
  simpa using mul_le_mul_of_nonneg_right (g.abs_one_sub_scale_le_one R v) (norm_nonneg (φ v))

lemma tendsto_integral_norm_one_sub_scale_mul (g : trunc) {φ : ℝ → ℂ} (hφ : Integrable φ) :
    Tendsto (fun R => ∫ v, ‖(1 - g.scale R v : ℂ) * φ v‖) atTop (𝓝 0) := by
  have e1 : ∀ᶠ R : ℝ in atTop,
      AEStronglyMeasurable (fun v => ‖(1 - g.scale R v : ℂ) * φ v‖) volume :=
    Eventually.of_forall fun R => (g.integrable_one_sub_scale_mul R hφ).norm.aestronglyMeasurable
  have e2 : ∀ᶠ R : ℝ in atTop, ∀ᵐ v : ℝ, ‖‖(1 - g.scale R v : ℂ) * φ v‖‖ ≤ ‖φ v‖ := by
    refine Eventually.of_forall fun R => Eventually.of_forall fun v => ?_
    have hnorm : ‖(1 : ℂ) - (g.scale R v : ℂ)‖ = |1 - g.scale R v| := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_norm, norm_mul, hnorm]
    simpa using mul_le_mul_of_nonneg_right (g.abs_one_sub_scale_le_one R v) (norm_nonneg (φ v))
  have e4 : ∀ᵐ v : ℝ, Tendsto (fun R : ℝ => ‖(1 - g.scale R v : ℂ) * φ v‖) atTop (𝓝 0) := by
    refine Eventually.of_forall fun v => tendsto_norm_zero.comp (tendsto_const_nhds.congr' ?_)
    filter_upwards [CS.eventuallyEq_scale_of_eventuallyEq_nhds g.eventuallyEq_one_nhds_zero v]
      with R hR
    simp [hR]
  simpa using tendsto_integral_filter_of_dominated_convergence (f := (0 : ℝ → ℝ))
    (fun v => ‖φ v‖) e1 e2 hφ.norm e4

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

/-- Derivative of a `W1 (n + 1) E` function, as an element of `W1 n E`. -/
noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := (contDiff_succ_iff_deriv.mp f.smooth).2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

@[simp]
lemma deriv_apply (f : W1 (n + 1) E) (x : ℝ) : f.deriv x = _root_.deriv f x := rfl

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

lemma integrable_fun (f : W1 n E) : Integrable f :=
  f.integrable (Nat.zero_le n)

lemma integrable_deriv (f : W1 (n + 1) E) : Integrable (_root_.deriv f) := by
  simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ (Nat.zero_le n))

lemma integrable_deriv_deriv (f : W1 (n + 2) E) : Integrable (_root_.deriv (_root_.deriv f)) := by
  simpa [iteratedDeriv_succ'] using
    f.integrable (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))

/-- Difference of two `W1 n E` functions. -/
def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ∀ x, ContDiffAt ℝ k f x := fun _ => (f.smooth.of_le (mod_cast hk)).contDiffAt
    have hg : ∀ x, ContDiffAt ℝ k g x := fun _ => (g.smooth.of_le (mod_cast hk)).contDiffAt
    refine ((f.integrable hk).sub (g.integrable hk)).congr (Eventually.of_forall fun x => ?_)
    exact (iteratedDeriv_sub (hf x) (hg x)).symm

instance : Sub (W1 n E) where sub := sub

@[simp]
lemma sub_apply (f g : W1 n E) (x : ℝ) : (f - g) x = f x - g x := rfl

/-- Embed a compactly supported `C^n` function into `W1 n E`. -/
def ofCS (f : CS n E) : W1 n E where
  toFun := f
  smooth := f.h1
  integrable k hk := by
    have hsupp : ∀ m : ℕ, HasCompactSupport (iteratedDeriv m f) := by
      intro m
      induction m with
      | zero => simpa using f.h2
      | succ m ih =>
          rw [iteratedDeriv_succ]
          exact ih.deriv
    exact (f.h1.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
      (hsupp k)

instance : Coe (CS n E) (W1 n E) where coe := ofCS

@[simp]
lemma ofCS_apply (f : CS n E) (x : ℝ) : (f : W1 n E) x = f x := rfl

/-- Embed a Schwartz function `ℝ → ℂ` into `W1 n ℂ`. -/
noncomputable def ofSchwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable k _ := by
    have key : ∀ (m : ℕ) (g : 𝓢(ℝ, ℂ)), Integrable (iteratedDeriv m g) := by
      intro m
      induction m with
      | zero => intro g; exact g.integrable
      | succ m ih =>
          intro g
          simpa [iteratedDeriv_succ'] using! ih (SchwartzMap.derivCLM ℝ ℂ g)
    exact key k f

noncomputable instance : Coe 𝓢(ℝ, ℂ) (W1 n ℂ) where coe := ofSchwartz

@[simp]
lemma ofSchwartz_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : (f : W1 n ℂ) x = f x := rfl

end W1

namespace CS

instance : HMul (CS n ℂ) (W1 n ℂ) (CS n ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

@[simp]
lemma mul_W1_apply (g : CS n ℂ) (f : W1 n ℂ) (x : ℝ) : (g * f) x = g x * f x := rfl

instance : HMul (CS n ℝ) (W1 n ℂ) (CS n ℂ) where
  hMul g f := (g : CS n ℂ) * f

@[simp]
lemma real_mul_W1_apply (g : CS n ℝ) (f : W1 n ℂ) (x : ℝ) :
    (g * f) x = (g x : ℂ) * f x := rfl

end CS

namespace W21

/-- The `W^{2,1}` norm `(∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)`. -/
noncomputable def norm (f : ℝ → ℂ) : ℝ :=
  (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg fun _ => _root_.norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => _root_.norm_nonneg _))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

@[simp]
lemma norm_def (f : W21) : ‖f‖ = norm f := rfl

lemma deriv_deriv_real_mul (u : CS 2 ℝ) (f : W21) (v : ℝ) :
    deriv (deriv (fun x => (u x : ℂ) * f x)) v =
      (u.deriv.deriv v : ℂ) * f v + 2 * (u.deriv v : ℂ) * f.deriv v +
        (u v : ℂ) * f.deriv.deriv v := by
  have h1 : ∀ x, HasDerivAt (fun y => (u y : ℂ) * f y)
      ((u.deriv x : ℂ) * f x + (u x : ℂ) * f.deriv x) x := fun x =>
    ((u.hasDerivAt x).ofReal_comp).mul (f.hasDerivAt x)
  have h2 : HasDerivAt (fun x => (u.deriv x : ℂ) * f x)
      ((u.deriv.deriv v : ℂ) * f v + (u.deriv v : ℂ) * f.deriv v) v :=
    ((u.deriv.hasDerivAt v).ofReal_comp).mul (f.hasDerivAt v)
  have h3 : HasDerivAt (fun x => (u x : ℂ) * f.deriv x)
      ((u.deriv v : ℂ) * f.deriv v + (u v : ℂ) * f.deriv.deriv v) v :=
    ((u.hasDerivAt v).ofReal_comp).mul (f.deriv.hasDerivAt v)
  have hd : deriv (fun y => (u y : ℂ) * f y) =
      fun x => (u.deriv x : ℂ) * f x + (u x : ℂ) * f.deriv x :=
    funext fun x => (h1 x).deriv
  rw [hd]
  convert (h2.add h3).deriv using 1
  ring

lemma deriv_deriv_sub_real_mul (u : CS 2 ℝ) (f : W21) (v : ℝ) :
    deriv (deriv (⇑(f - (u * f : W21)))) v =
      (1 - u v : ℂ) * f.deriv.deriv v - 2 * (u.deriv v : ℂ) * f.deriv v -
        (u.deriv.deriv v : ℂ) * f v := by
  have hsub := fun x => iteratedDeriv_sub (f.smooth.contDiffAt (x := x))
    ((u * f : CS 2 ℂ).h1.contDiffAt (x := x)) (n := 2)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hsub
  have hfun : (⇑(f - (u * f : W21))) = (f : ℝ → ℂ) - ⇑(u * f : CS 2 ℂ) := rfl
  rw [hfun, funext hsub]
  change deriv (deriv f) v - deriv (deriv fun x => (u x : ℂ) * f x) v = _
  rw [deriv_deriv_real_mul u f v]
  have hd1 : f.deriv = deriv f := rfl
  have hd2 : f.deriv.deriv = deriv (deriv f) := rfl
  rw [hd1, hd2]
  ring

lemma norm_deriv_deriv_sub_scale_mul_le (u : CS 2 ℝ) (f : W21) {R : ℝ} (hR : 1 ≤ R) (v : ℝ) :
    ‖deriv (deriv (⇑(f - (u.scale R * f : W21)))) v‖ ≤
      ‖(1 - u.scale R v : ℂ) * f.deriv.deriv v‖ +
        2 * ‖(u.deriv.scale R v : ℂ) * f.deriv v‖ +
        ‖(u.deriv.deriv.scale R v : ℂ) * f v‖ := by
  have hRpos : 0 < R := by linarith
  have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  rw [deriv_deriv_sub_real_mul (u.scale R) f v, CS.deriv_scale, CS.deriv_smul,
    CS.deriv_scale, CS.smul_apply, CS.smul_apply, CS.smul_apply]
  have hpt1 : ‖2 * ((R⁻¹ • u.deriv.scale R v : ℝ) : ℂ) * f.deriv v‖ ≤
      2 * ‖(u.deriv.scale R v : ℂ) * f.deriv v‖ := by
    simp only [smul_eq_mul, Complex.ofReal_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hRpos.le)]
    calc 2 * (R⁻¹ * |u.deriv.scale R v|) * ‖f.deriv v‖
        ≤ 2 * (1 * |u.deriv.scale R v|) * ‖f.deriv v‖ := by gcongr
      _ = 2 * (|u.deriv.scale R v| * ‖f.deriv v‖) := by ring
  have hpt2 : ‖((R⁻¹ • (R⁻¹ • u.deriv.deriv.scale R v) : ℝ) : ℂ) * f v‖ ≤
      ‖(u.deriv.deriv.scale R v : ℂ) * f v‖ := by
    simp only [smul_eq_mul, Complex.ofReal_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hRpos.le)]
    calc R⁻¹ * (R⁻¹ * |u.deriv.deriv.scale R v|) * ‖f v‖
        ≤ 1 * (1 * |u.deriv.deriv.scale R v|) * ‖f v‖ := by gcongr
      _ = |u.deriv.deriv.scale R v| * ‖f v‖ := by ring
  calc ‖(1 - u.scale R v : ℂ) * f.deriv.deriv v -
          2 * ((R⁻¹ • u.deriv.scale R v : ℝ) : ℂ) * f.deriv v -
          ((R⁻¹ • (R⁻¹ • u.deriv.deriv.scale R v) : ℝ) : ℂ) * f v‖
      ≤ ‖(1 - u.scale R v : ℂ) * f.deriv.deriv v -
          2 * ((R⁻¹ • u.deriv.scale R v : ℝ) : ℂ) * f.deriv v‖ +
        ‖((R⁻¹ • (R⁻¹ • u.deriv.deriv.scale R v) : ℝ) : ℂ) * f v‖ := norm_sub_le _ _
    _ ≤ ‖(1 - u.scale R v : ℂ) * f.deriv.deriv v‖ +
          ‖2 * ((R⁻¹ • u.deriv.scale R v : ℝ) : ℂ) * f.deriv v‖ +
        ‖((R⁻¹ • (R⁻¹ • u.deriv.deriv.scale R v) : ℝ) : ℂ) * f v‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ ‖(1 - u.scale R v : ℂ) * f.deriv.deriv v‖ +
          2 * ‖(u.deriv.scale R v : ℂ) * f.deriv v‖ +
        ‖(u.deriv.deriv.scale R v : ℂ) * f v‖ := by gcongr

end W21

/-- For any `f : W21` and cutoff `g : trunc`, the truncated functions `g.scale R * f` converge
to `f` in `W21` norm as `R → ∞`. -/
theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by
  let gCS : CS 2 ℝ := g.toCS
  have hg1 : gCS.deriv =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [g.eventuallyEq_one_nhds_zero.deriv] with x hx
    simpa using hx
  have hg2 : gCS.deriv.deriv =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hg1.deriv] with x hx
    simpa using hx
  let U R : ℝ :=
    (∫ v, ‖(1 - g.scale R v : ℂ) * f v‖) + (4 * π ^ 2)⁻¹ *
      ((∫ v, ‖(1 - g.scale R v : ℂ) * f.deriv.deriv v‖) +
        2 * (∫ v, ‖(gCS.deriv.scale R v : ℂ) * f.deriv v‖) +
        (∫ v, ‖(gCS.deriv.deriv.scale R v : ℂ) * f v‖))
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have ht0 := g.tendsto_integral_norm_one_sub_scale_mul f.integrable_fun
    have ht1 := g.tendsto_integral_norm_one_sub_scale_mul f.deriv.deriv.integrable_fun
    have ht2 := CS.tendsto_integral_norm_scale_mul_of_eventuallyEq_zero hg1 f.deriv.integrable_fun
    have ht3 := CS.tendsto_integral_norm_scale_mul_of_eventuallyEq_zero hg2 f.integrable_fun
    have hsum := ht0.add (((ht1.add (ht2.const_mul 2)).add ht3).const_mul (4 * π ^ 2)⁻¹)
    simpa only [U, add_zero, mul_zero] using hsum
  refine squeeze_zero' (Eventually.of_forall fun _ => W21.norm_nonneg) ?_ hU_lim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have h0_eq : (∫ v, ‖(f - (g.scale R * f : W21)) v‖) =
      ∫ v, ‖(1 - g.scale R v : ℂ) * f v‖ := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp [sub_mul]
  have hi0 := (g.integrable_one_sub_scale_mul R f.deriv.deriv.integrable_fun).norm
  have hi1 := ((gCS.deriv.integrable_scale_mul R f.deriv.integrable_fun).norm).const_mul 2
  have hi2 := (gCS.deriv.deriv.integrable_scale_mul R f.integrable_fun).norm
  have h2_le : (∫ v, ‖deriv (deriv (⇑(f - (g.scale R * f : W21)))) v‖) ≤
      (∫ v, ‖(1 - g.scale R v : ℂ) * f.deriv.deriv v‖) +
        2 * (∫ v, ‖(gCS.deriv.scale R v : ℂ) * f.deriv v‖) +
        (∫ v, ‖(gCS.deriv.deriv.scale R v : ℂ) * f v‖) := by
    have hmono : (∫ v, ‖deriv (deriv (⇑(f - (g.scale R * f : W21)))) v‖) ≤
        ∫ v, (fun a => ‖(1 - g.scale R a : ℂ) * f.deriv.deriv a‖ +
          2 * ‖(gCS.deriv.scale R a : ℂ) * f.deriv a‖) v +
          ‖(gCS.deriv.deriv.scale R v : ℂ) * f v‖ :=
      integral_mono (f - (g.scale R * f : W21)).deriv.deriv.integrable_fun.norm
        ((hi0.add hi1).add hi2) (W21.norm_deriv_deriv_sub_scale_mul_le gCS f hR)
    refine hmono.trans_eq ?_
    change ∫ v, ((fun a => ‖(1 - g.scale R a : ℂ) * f.deriv.deriv a‖) +
      (fun a => 2 * ‖(gCS.deriv.scale R a : ℂ) * f.deriv a‖)) v +
      (fun a => ‖(gCS.deriv.deriv.scale R a : ℂ) * f a‖) v = _
    rw [integral_add (hi0.add hi1) hi2]
    congr 1
    dsimp only [Pi.add_apply]
    rw [integral_add hi0 hi1, integral_const_mul]
  rw [W21.norm_def, W21.norm, h0_eq]
  dsimp only [U]
  gcongr

private example :
    ∃ g : trunc, g 0 = 1 ∧ g 2 = 0 ∧
      Tendsto (fun R => ‖(g.toCS : W21) - (g.scale R * (g.toCS : W21) : W21)‖)
        atTop (𝓝 0) := by
  let φ : ℝ → ℝ := fun x => Real.smoothTransition (2 + x) * Real.smoothTransition (2 - x)
  have hφ_cd : ContDiff ℝ 2 φ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Set.Icc (-2) 2) ?_
    intro x hx
    rw [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
    refine ⟨?_, ?_⟩ <;> by_contra hnot
    · exact hx.1 (Real.smoothTransition.zero_of_nonpos (by linarith))
    · exact hx.2 (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hφ_ge : (Set.Icc (-1 : ℝ) 1).indicator 1 ≤ φ := fun x => by
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simp [hx, φ, Real.smoothTransition.one_of_one_le (by linarith [hx.1] : 1 ≤ 2 + x),
        Real.smoothTransition.one_of_one_le (by linarith [hx.2] : 1 ≤ 2 - x)]
    · simp [hx, φ, mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)]
  have hφ_le : φ ≤ (Set.Ioo (-2 : ℝ) 2).indicator 1 := fun x => by
    by_cases hx : x ∈ Set.Ioo (-2 : ℝ) 2
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with hle | hge
      · simp [φ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + x ≤ 0)]
      · simp [φ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - x ≤ 0)]
  let g : trunc := ⟨⟨φ, hφ_cd, hφ_supp⟩, hφ_ge, hφ_le⟩
  refine ⟨g, g.apply_zero, ?_, W21_approximation (g.toCS : W21) g⟩
  simp [g, φ, Real.smoothTransition.zero_of_nonpos]

end Cslib.ForMathlib.Analysis
