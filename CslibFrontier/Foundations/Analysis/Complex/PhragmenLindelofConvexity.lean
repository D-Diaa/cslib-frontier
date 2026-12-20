/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib.Analysis.Complex.PhragmenLindelof`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofStrip
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Basic
import CslibFrontier.Foundations.Analysis.Complex.StripPoissonExtension
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rademacher Convexity Theorems for Vertical Strips

Formalizes Rademacher's Phragmén–Lindelöf strip convexity interpolation for shifted polynomial
powers `‖Q + s‖ ^ α` ([Rademacher1959], §§2–4, pp. 192–197):

* `Cslib.ForMathlib.Complex.rademacher_strip_interpolant`: Theorem 1 of [Rademacher1959] (§2,
  eqs. (2.1)–(2.3)). For `a < b`, `0 < Q + a`, and `γ ≤ δ`, constructs an analytic interpolating
  function `φ` on the strip with `‖φ(a + it)‖ = ‖Q + a + it‖ ^ γ`,
  `‖φ(b + it)‖ = ‖Q + b + it‖ ^ δ`, `‖Q + s‖ ^ L(s.re) ≤ ‖φ(s)‖`, and logarithmic exponent growth.
* `Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow`: Theorem 2 of [Rademacher1959]
  (§3, eqs. (3.1)–(3.4)) when `β ≤ α`.
* `Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth`:
  quadratic-exponential growth wrapper for Theorem 2.
* `Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_lt`: Theorem 2a of
  [Rademacher1959] (§4, eqs. (4.1)–(4.7)) when `α < β`, with explicit constant factor
  `(((Q + b) / (Q + a)) ^ (β - α)) ^ 2`.
* `Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_lt_of_quadratic_exp_growth`:
  quadratic-exponential growth wrapper for Theorem 2a.

## References

* [Rademacher1959], §§2–4, Theorems 1, 2, and 2a (pp. 192–197).
-/

open Complex Filter Real Set
open scoped Asymptotics Topology

namespace Cslib.ForMathlib.Complex

/-! ### Maximum principle and boundary data helpers -/

private lemma second_deriv_nonpos_of_isLocalMax {φ φ' : ℝ → ℝ} {x₀ c : ℝ}
    (hmax : IsLocalMax φ x₀) (h1 : ∀ᶠ x in 𝓝 x₀, HasDerivAt φ (φ' x) x)
    (h2 : HasDerivAt φ' c x₀) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have h0 : φ' x₀ = 0 := hmax.hasDerivAt_eq_zero h1.self_of_nhds
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (φ' (x₀ + t) - φ' x₀)) (𝓝[>] 0) (𝓝 c) := by
    simpa [smul_eq_mul] using h2.tendsto_slope_zero_right
  have hpos_ev : ∀ᶠ t in 𝓝[>] 0, 0 < φ' (x₀ + t) := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hc), self_mem_nhdsWithin] with t ht ht0
    have hmul : 0 < t * (t⁻¹ * (φ' (x₀ + t) - φ' x₀)) := mul_pos (mem_Ioi.mp ht0) ht
    rwa [← mul_assoc, mul_inv_cancel₀ (mem_Ioi.mp ht0).ne', one_mul, h0, sub_zero] at hmul
  have hmax_ev : ∀ᶠ t in 𝓝[>] 0, φ (x₀ + t) ≤ φ x₀ :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_const_add x₀).tendsto 0)).eventually hmax
  have hderiv_ev : ∀ᶠ t in 𝓝[>] 0, HasDerivAt φ (φ' (x₀ + t)) (x₀ + t) :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_const_add x₀).tendsto 0)).eventually h1
  rcases Metric.mem_nhdsWithin_iff.mp (hpos_ev.and (hmax_ev.and hderiv_ev)) with ⟨δ, hδ, hδ_prop⟩
  set t : ℝ := δ / 2
  have ht_eq : t = δ / 2 := rfl
  have hmem : ∀ s ∈ Ioo 0 δ,
      0 < φ' (x₀ + s) ∧ φ (x₀ + s) ≤ φ x₀ ∧ HasDerivAt φ (φ' (x₀ + s)) (x₀ + s) := fun s hs =>
    hδ_prop ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2, hs.1⟩
  have hderiv_icc : ∀ s ∈ Icc x₀ (x₀ + t), HasDerivAt φ (φ' s) s := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | hlt
    · exact h1.self_of_nhds
    · simpa [add_sub_cancel] using (hmem (s - x₀)
        ⟨sub_pos.mpr hlt, by linarith [hs.2, half_lt_self hδ, ht_eq]⟩).2.2
  have hmvt := exists_hasDerivAt_eq_slope φ φ' (by linarith : x₀ < x₀ + t)
    (fun s hs => (hderiv_icc s hs).continuousAt.continuousWithinAt)
    (fun s hs => hderiv_icc s ⟨hs.1.le, hs.2.le⟩)
  rcases hmvt with ⟨ξ, hξ, hξ_eq⟩
  have hξ_pos : 0 < φ' ξ := by
    simpa [add_sub_cancel] using (hmem (ξ - x₀)
      ⟨sub_pos.mpr hξ.1, by linarith [hξ.2, half_lt_self hδ, ht_eq]⟩).1
  have ht_le : φ (x₀ + t) ≤ φ x₀ := (hmem t ⟨half_pos hδ, half_lt_self hδ⟩).2.1
  have hslope_le : (φ (x₀ + t) - φ x₀) / (x₀ + t - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht_le) (by linarith [half_pos hδ])
  linarith

private lemma laplacian_re_holom_zero {h : ℂ → ℂ} {U : Set ℂ} {s₀ : ℂ} (hU : IsOpen U)
    (hs₀ : s₀ ∈ U) (hd : DifferentiableOn ℂ h U) :
    ∃ L : ℝ,
      (∀ᶠ (σ : ℝ) in 𝓝 s₀.re, HasDerivAt (fun x : ℝ => (h ((x : ℂ) + s₀.im * I)).re)
        ((deriv h ((σ : ℂ) + s₀.im * I)).re) σ) ∧
      HasDerivAt (fun x : ℝ => (deriv h ((x : ℂ) + s₀.im * I)).re) L s₀.re ∧
      (∀ᶠ (τ : ℝ) in 𝓝 s₀.im, HasDerivAt (fun y : ℝ => (h ((s₀.re : ℂ) + (y : ℂ) * I)).re)
        ((I * deriv h ((s₀.re : ℂ) + (τ : ℂ) * I)).re) τ) ∧
      HasDerivAt (fun y : ℝ => (I * deriv h ((s₀.re : ℂ) + (y : ℂ) * I)).re) (-L) s₀.im := by
  have hd' : DifferentiableOn ℂ (deriv h) U := hd.deriv hU
  have hx_mem : ∀ᶠ (σ : ℝ) in 𝓝 s₀.re, (σ : ℂ) + s₀.im * I ∈ U :=
    ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + s₀.im * I).continuousAt (x := s₀.re)
      |>.preimage_mem_nhds (by simpa [Complex.re_add_im] using hU.mem_nhds hs₀))
  have hy_mem : ∀ᶠ (τ : ℝ) in 𝓝 s₀.im, (s₀.re : ℂ) + (τ : ℂ) * I ∈ U :=
    ((by fun_prop : Continuous fun y : ℝ => (s₀.re : ℂ) + (y : ℂ) * I).continuousAt (x := s₀.im)
      |>.preimage_mem_nhds (by simpa [Complex.re_add_im] using hU.mem_nhds hs₀))
  refine ⟨(deriv (deriv h) s₀).re, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hx_mem] with σ hσ
    have hdh := (hd.differentiableAt (hU.mem_nhds hσ)).hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) + s₀.im * I) 1 σ := by
      simpa using ((hasDerivAt_id σ).ofReal_comp).add_const (s₀.im * I)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ ((hdh.scomp σ hlin).congr_deriv (by simp))
  · have hdd : HasDerivAt (deriv h) (deriv (deriv h) s₀) ((s₀.re : ℂ) + (s₀.im : ℂ) * I) := by
      rw [Complex.re_add_im]; exact (hd'.differentiableAt (hU.mem_nhds hs₀)).hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) + (s₀.im : ℂ) * I) 1 s₀.re := by
      simpa using ((hasDerivAt_id s₀.re).ofReal_comp).add_const ((s₀.im : ℂ) * I)
    have hcomp := (hdd.scomp s₀.re hlin).congr_deriv (one_smul _ _)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀.re hcomp
  · filter_upwards [hy_mem] with τ hτ
    have hdh := (hd.differentiableAt (hU.mem_nhds hτ)).hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ => (s₀.re : ℂ) + (y : ℂ) * I) I τ := by
      simpa using (((hasDerivAt_id τ).ofReal_comp).mul_const I).const_add (s₀.re : ℂ)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ
      ((hdh.scomp τ hlin).congr_deriv (by rw [smul_eq_mul, mul_comm]))
  · have hdd : HasDerivAt (deriv h) (deriv (deriv h) s₀) ((s₀.re : ℂ) + (s₀.im : ℂ) * I) := by
      rw [Complex.re_add_im]; exact (hd'.differentiableAt (hU.mem_nhds hs₀)).hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ => (s₀.re : ℂ) + (y : ℂ) * I) I s₀.im := by
      simpa using (((hasDerivAt_id s₀.im).ofReal_comp).mul_const I).const_add (s₀.re : ℂ)
    have hcomp := ((hdd.scomp s₀.im hlin).congr_deriv
      (smul_eq_mul I (deriv (deriv h) s₀))).const_mul I
    have hre : (I * (I * deriv (deriv h) s₀)).re = -(deriv (deriv h) s₀).re := by
      simp [← mul_assoc]
    exact hre ▸ Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀.im hcomp

private lemma hasDerivAt_linear_real (lam mu x : ℝ) :
    HasDerivAt (fun t : ℝ => lam * t + mu) lam x := by
  simpa using ((hasDerivAt_id x).const_mul lam).add_const mu

private lemma slice_isLocalMax {φ : ℂ → ℝ} {g : ℝ → ℂ} {t₀ : ℝ} {s₀ : ℂ}
    (hmax : IsLocalMax φ s₀) (hg : Continuous g) (hg0 : g t₀ = s₀) :
    IsLocalMax (fun t => φ (g t)) t₀ := by
  have ht : Tendsto g (𝓝 t₀) (𝓝 s₀) := hg0 ▸ hg.continuousAt.tendsto
  filter_upwards [ht.eventually hmax] with t hle
  exact hle.trans_eq (congrArg φ hg0.symm)

private lemma laplacian_linear_mul_log_contradiction {Q lam mu : ℝ} {H : ℂ → ℂ} {U : Set ℂ}
    {s₀ : ℂ} (hU : IsOpen U) (hs₀ : s₀ ∈ U) (hU_Q : ∀ s ∈ U, 0 < Q + s.re) (hlam : 0 < lam)
    (hdH : DifferentiableOn ℂ H U)
    (hmax : IsLocalMax (fun s : ℂ =>
      (lam * s.re + mu) * (Complex.log ((Q : ℂ) + s)).re - (H s).re) s₀) : False := by
  let Lf : ℂ → ℂ := fun s => Complex.log ((Q : ℂ) + s)
  have hdL : DifferentiableOn ℂ Lf U := fun _ hs => ((differentiableAt_id.const_add (Q : ℂ)).clog
    (Or.inl (by simpa using hU_Q _ hs))).differentiableWithinAt
  obtain ⟨Lu, hux1, hux2, huy1, huy2⟩ := laplacian_re_holom_zero hU hs₀ hdL
  obtain ⟨LH, hHx1, hHx2, hHy1, hHy2⟩ := laplacian_re_holom_zero hU hs₀ hdH
  let φ : ℂ → ℝ := fun s => (lam * s.re + mu) * (Lf s).re - (H s).re
  have hx_max : IsLocalMax (fun x : ℝ => (lam * x + mu) *
      (Lf ((x : ℂ) + (s₀.im : ℂ) * I)).re - (H ((x : ℂ) + (s₀.im : ℂ) * I)).re) s₀.re := by
    simpa only [φ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero] using
      slice_isLocalMax hmax (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (s₀.im : ℂ) * I)
        (Complex.re_add_im s₀)
  have hy_max : IsLocalMax (fun y : ℝ => (lam * s₀.re + mu) *
      (Lf ((s₀.re : ℂ) + (y : ℂ) * I)).re - (H ((s₀.re : ℂ) + (y : ℂ) * I)).re) s₀.im := by
    simpa only [φ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero] using
      slice_isLocalMax hmax (by fun_prop : Continuous fun y : ℝ => (s₀.re : ℂ) + (y : ℂ) * I)
        (Complex.re_add_im s₀)
  have hx1 : ∀ᶠ (σ : ℝ) in 𝓝 s₀.re, HasDerivAt
      (fun x : ℝ => (lam * x + mu) * (Lf ((x : ℂ) + s₀.im * I)).re - (H ((x : ℂ) + s₀.im * I)).re)
      (lam * (Lf ((σ : ℂ) + s₀.im * I)).re + (lam * σ + mu) *
        (deriv Lf ((σ : ℂ) + s₀.im * I)).re - (deriv H ((σ : ℂ) + s₀.im * I)).re) σ := by
    filter_upwards [hux1, hHx1] with σ hu hH
    exact (((hasDerivAt_linear_real lam mu σ).mul hu).sub hH).congr_deriv (by ring)
  have hx2 : HasDerivAt (fun σ : ℝ => lam * (Lf ((σ : ℂ) + s₀.im * I)).re +
        (lam * σ + mu) * (deriv Lf ((σ : ℂ) + s₀.im * I)).re - (deriv H ((σ : ℂ) + s₀.im * I)).re)
      (2 * lam * (deriv Lf s₀).re + (lam * s₀.re + mu) * Lu - LH) s₀.re :=
    ((((hux1.self_of_nhds).const_mul lam).add
      ((hasDerivAt_linear_real lam mu s₀.re).mul hux2)).sub hHx2).congr_deriv
      (by rw [Complex.re_add_im]; ring)
  have hy1 : ∀ᶠ (τ : ℝ) in 𝓝 s₀.im, HasDerivAt
      (fun y : ℝ => (lam * s₀.re + mu) * (Lf ((s₀.re : ℂ) + (y : ℂ) * I)).re -
        (H ((s₀.re : ℂ) + (y : ℂ) * I)).re)
      ((lam * s₀.re + mu) * (I * deriv Lf ((s₀.re : ℂ) + (τ : ℂ) * I)).re -
        (I * deriv H ((s₀.re : ℂ) + (τ : ℂ) * I)).re) τ := by
    filter_upwards [huy1, hHy1] with τ hu hH
    exact (hu.const_mul (lam * s₀.re + mu)).sub hH
  have hcx := second_deriv_nonpos_of_isLocalMax hx_max hx1 hx2
  have hcy := second_deriv_nonpos_of_isLocalMax hy_max hy1 ((huy2.const_mul _).sub hHy2)
  have hder_pos : 0 < (deriv Lf s₀).re := by
    have hre : 0 < ((Q : ℂ) + s₀).re := by simpa using hU_Q s₀ hs₀
    rw [((by simpa using (((hasDerivAt_id s₀).const_add (Q : ℂ)).clog
      (Or.inl (by simpa using hU_Q s₀ hs₀))) : HasDerivAt Lf ((Q : ℂ) + s₀)⁻¹ s₀).deriv),
      Complex.inv_re]
    exact div_pos hre (Complex.normSq_pos.mpr fun h => by simp [h] at hre)
  nlinarith

private noncomputable def stripBoundaryBase (α₀ q₀ L y : ℝ) : ℝ :=
  (α₀ / 2) * Real.log (q₀ ^ 2 + (L * y) ^ 2)

private lemma hasDerivAt_stripBoundaryBase {α₀ q₀ L : ℝ} (hq : 0 < q₀) (y : ℝ) :
    HasDerivAt (stripBoundaryBase α₀ q₀ L)
      (α₀ * L * (L * y) / (q₀ ^ 2 + (L * y) ^ 2)) y := by
  have hden : q₀ ^ 2 + (L * y) ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun v : ℝ => q₀ ^ 2 + (L * v) ^ 2) (2 * L * (L * y)) y := by
    have hlin : HasDerivAt (fun v : ℝ => L * v) L y := by simpa using (hasDerivAt_id y).const_mul L
    convert (hlin.pow 2).const_add (q₀ ^ 2) using 1
    ring
  refine ((hinner.log hden).const_mul (α₀ / 2)).congr_deriv ?_
  change (α₀ / 2) * (2 * L * (L * y) / (q₀ ^ 2 + (L * y) ^ 2)) =
    α₀ * L * (L * y) / (q₀ ^ 2 + (L * y) ^ 2)
  ring

private lemma abs_deriv_stripBoundaryBase_le {α₀ q₀ L : ℝ} (hq : 0 < q₀) (hL : 0 ≤ L) (y : ℝ) :
    |α₀ * L * (L * y) / (q₀ ^ 2 + (L * y) ^ 2)| ≤ |α₀| * L / (2 * q₀) := by
  have hden : 0 < q₀ ^ 2 + (L * y) ^ 2 := by positivity
  have h2ab : 2 * q₀ * |L * y| ≤ q₀ ^ 2 + (L * y) ^ 2 := by
    have hsq := sq_nonneg (q₀ - |L * y|); rw [sub_sq, sq_abs] at hsq; linarith
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
  calc |α₀ * L * (L * y)| * (2 * q₀)
      = |α₀| * L * (2 * q₀ * |L * y|) := by rw [abs_mul, abs_mul, abs_of_nonneg hL]; ring
    _ ≤ |α₀| * L * (q₀ ^ 2 + (L * y) ^ 2) :=
        mul_le_mul_of_nonneg_left h2ab (mul_nonneg (abs_nonneg _) hL)

private lemma abs_stripBoundaryBase_le {α₀ q₀ L : ℝ} (hq : 0 < q₀) (y : ℝ) :
    |stripBoundaryBase α₀ q₀ L y| ≤
      (|α₀| / 2) * (max |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)| + 2) *
        (1 + Real.log (1 + |y|)) := by
  let M₀ : ℝ := max |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)| + 2
  have hden : 0 < q₀ ^ 2 + (L * y) ^ 2 := by positivity
  have hlo : Real.log (q₀ ^ 2) ≤ Real.log (q₀ ^ 2 + (L * y) ^ 2) :=
    Real.log_le_log (sq_pos_of_pos hq) (by nlinarith [sq_nonneg (L * y)])
  have hhi : Real.log (q₀ ^ 2 + (L * y) ^ 2) ≤
      Real.log (q₀ ^ 2 + L ^ 2) + 2 * Real.log (1 + |y|) := by
    have hbd : q₀ ^ 2 + (L * y) ^ 2 ≤ (q₀ ^ 2 + L ^ 2) * (1 + |y|) ^ 2 := by
      have h1 : 1 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
      have h2 : y ^ 2 ≤ (1 + |y|) ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
      nlinarith [sq_nonneg q₀, sq_nonneg L]
    calc Real.log (q₀ ^ 2 + (L * y) ^ 2)
        ≤ Real.log ((q₀ ^ 2 + L ^ 2) * (1 + |y|) ^ 2) := Real.log_le_log hden hbd
      _ = Real.log (q₀ ^ 2 + L ^ 2) + 2 * Real.log (1 + |y|) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  have habs_log : |Real.log (q₀ ^ 2 + (L * y) ^ 2)| ≤ M₀ * (1 + Real.log (1 + |y|)) := by
    have hlog_nn : 0 ≤ Real.log (1 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    have hM : 0 ≤ max |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (q₀ ^ 2)),
        le_max_left |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)|, mul_nonneg hM hlog_nn],
      by nlinarith [le_abs_self (Real.log (q₀ ^ 2 + L ^ 2)),
        le_max_right |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)|]⟩
  rw [stripBoundaryBase, abs_mul, abs_div, (abs_of_pos two_pos : |(2 : ℝ)| = 2)]
  calc (|α₀| / 2) * |Real.log (q₀ ^ 2 + (L * y) ^ 2)|
      ≤ (|α₀| / 2) * (M₀ * (1 + Real.log (1 + |y|))) := by gcongr
    _ = ((|α₀| / 2) * M₀) * (1 + Real.log (1 + |y|)) := by ring

/-! ### Rademacher Theorem 1: Analytic Strip Interpolant -/

private lemma norm_add_ofReal_bounds {a b Q : ℝ} (hab : a < b) (hQ : 0 < Q + a)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    Q + a ≤ ‖(Q : ℂ) + s‖ ∧ ‖(Q : ℂ) + s‖ ≤ (Q + b + 1) * (1 + |s.im|) ∧
      |Real.log ‖(Q : ℂ) + s‖| ≤
        (max |Real.log (Q + a)| |Real.log (Q + b + 1)| + 1) * (1 + Real.log (1 + |s.im|)) := by
  have hre : Q + a ≤ ((Q : ℂ) + s).re := by simp [hsa]
  have hlo : Q + a ≤ ‖(Q : ℂ) + s‖ := hre.trans (Complex.re_le_norm _)
  have hhi : ‖(Q : ℂ) + s‖ ≤ (Q + b + 1) * (1 + |s.im|) := by
    have htri : ‖(Q : ℂ) + s‖ ≤ |Q + s.re| + |s.im| := by
      simpa using Complex.norm_le_abs_re_add_abs_im ((Q : ℂ) + s)
    rw [abs_of_pos (by linarith : 0 < Q + s.re)] at htri
    nlinarith [abs_nonneg s.im]
  refine ⟨hlo, hhi, ?_⟩
  have h1 : Real.log (Q + a) ≤ Real.log ‖(Q : ℂ) + s‖ := Real.log_le_log hQ hlo
  have h2 : Real.log ‖(Q : ℂ) + s‖ ≤ Real.log (Q + b + 1) + Real.log (1 + |s.im|) :=
    (Real.log_le_log (lt_of_lt_of_le hQ hlo) hhi).trans_eq
      (Real.log_mul (by linarith) (by linarith [abs_nonneg s.im]))
  have hlog_nn : 0 ≤ Real.log (1 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hM : 0 ≤ max |Real.log (Q + a)| |Real.log (Q + b + 1)| :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log (Q + a)),
      le_max_left |Real.log (Q + a)| |Real.log (Q + b + 1)|, mul_nonneg hM hlog_nn],
    by nlinarith [le_abs_self (Real.log (Q + b + 1)),
      le_max_right |Real.log (Q + a)| |Real.log (Q + b + 1)|]⟩

private lemma strip_cos_barrier_ge {a b : ℝ} (hab : a < b)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    (1 / 4 : ℝ) * Real.exp ((π / (2 * (b - a))) * |s.im|) ≤
      (Complex.cos ((π / (2 * (b - a)) : ℝ) * (s - (((a + b) / 2 : ℝ) : ℂ)))).re := by
  let κ : ℝ := π / (2 * (b - a))
  let xm : ℝ := (a + b) / 2
  have hκ : 0 < κ := div_pos Real.pi_pos (by linarith)
  have harg : (κ : ℂ) * (s - (xm : ℂ)) =
      ((κ * (s.re - xm) : ℝ) : ℂ) + ((κ * s.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [κ, xm] <;> ring
  rw [harg, Complex.cos_add_mul_I]
  have hre : (Complex.cos ((κ * (s.re - xm) : ℝ) : ℂ) * Complex.cosh ((κ * s.im : ℝ) : ℂ) -
      Complex.sin ((κ * (s.re - xm) : ℝ) : ℂ) * Complex.sinh ((κ * s.im : ℝ) : ℂ) * I).re =
      Real.cos (κ * (s.re - xm)) * Real.cosh (κ * s.im) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos (κ * (s.re - xm)) := by
    have h_abs : |κ * (s.re - xm)| ≤ π / 4 := by
      have hsub : |s.re - xm| ≤ (b - a) / 2 :=
        abs_le.mpr ⟨by dsimp [xm]; linarith, by dsimp [xm]; linarith⟩
      rw [abs_mul, abs_of_pos hκ]
      calc κ * |s.re - xm| ≤ κ * ((b - a) / 2) := mul_le_mul_of_nonneg_left hsub hκ.le
        _ = π / 4 := by dsimp [κ]; field_simp [(sub_pos.mpr hab).ne']; ring
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, h_abs.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h_abs
    rw [Real.cos_abs] at hanti
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith [Real.cos_pi_div_four]
  have hcosh_lb : Real.exp (κ * |s.im|) / 2 ≤ Real.cosh (κ * s.im) := by
    rw [← Real.cosh_abs, Real.cosh_eq, abs_mul, abs_of_pos hκ]
    linarith [Real.exp_pos (-(κ * |s.im|))]
  nlinarith [Real.exp_pos (κ * |s.im|)]

private lemma strip_box_isCompact (a b T : ℝ) :
    IsCompact {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ T} := by
  have hS_eq : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ T} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc a b ×ˢ Icc (-T) T) := by
    ext z; constructor
    · intro hz; exact ⟨(z.re, z.im), ⟨⟨hz.1, hz.2.1⟩, abs_le.mp hz.2.2⟩, Complex.re_add_im z⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, hy⟩, rfl⟩
      exact ⟨by simpa using hx1, by simpa using hx2, abs_le.mpr (by simpa using hy)⟩
  exact hS_eq ▸ (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

private lemma stripBoundary_half (α₀ : ℝ) {q₀ L : ℝ} (hq : 0 < q₀) (hL : 0 < L) :
    ∃ h : ℂ → ℂ, Continuous h ∧ DifferentiableOn ℂ h {z : ℂ | 0 < z.re ∧ z.re < 1} ∧
      (∀ y : ℝ, (h ((y : ℂ) * I)).re = stripBoundaryBase α₀ q₀ L y) ∧
      (∀ y : ℝ, (h (1 + (y : ℂ) * I)).re = 0) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
        |(h z).re| ≤ K * (1 + Real.log (1 + |z.im|)) := by
  let f' : ℝ → ℝ := fun y => α₀ * L * (L * y) / (q₀ ^ 2 + (L * y) ^ 2)
  let M := (|α₀| / 2) * (max |Real.log (q₀ ^ 2)| |Real.log (q₀ ^ 2 + L ^ 2)| + 2)
  have hf'_cont : Continuous f' :=
    Continuous.div (by fun_prop) (by fun_prop) fun _ => by positivity
  exact exists_strip_harmonic_holomorphic_extension (C := M) (by positivity)
    (hasDerivAt_stripBoundaryBase hq) hf'_cont (abs_stripBoundaryBase_le hq)
    (abs_deriv_stripBoundaryBase_le hq hL.le)

private lemma strip_extension_pullback_bound {L K y₀ t : ℝ} (hL : 0 < L) (hK : 0 ≤ K)
    {M : ℝ} (hM1 : 1 ≤ M) (hMinv : L⁻¹ ≤ M)
    (hb : |y₀| ≤ K * (1 + Real.log (1 + |t| / L))) :
    |y₀| ≤ K * (1 + Real.log M) * (1 + Real.log (1 + |t|)) := by
  have hlog_im : Real.log (1 + |t| / L) ≤ Real.log M + Real.log (1 + |t|) :=
    (Real.log_le_log (by positivity) (by
      have h1 : L⁻¹ * |t| ≤ M * |t| := mul_le_mul_of_nonneg_right hMinv (abs_nonneg _)
      rw [show |t| / L = L⁻¹ * |t| by ring]
      nlinarith)).trans_eq (Real.log_mul (by positivity) (by positivity))
  have hlog_nn : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  calc |y₀| ≤ K * (1 + Real.log M + Real.log (1 + |t|)) :=
        hb.trans (mul_le_mul_of_nonneg_left (by linarith) hK)
    _ ≤ K * (1 + Real.log M) * (1 + Real.log (1 + |t|)) := by
        nlinarith [mul_nonneg hK (mul_nonneg hM_nn hlog_nn)]

private lemma norm_add_line_sq {Q x L : ℝ} (hL : L ≠ 0) {s : ℂ} (hs : s.re = x) (sgn : ℝ)
    (hsgn : sgn ^ 2 = 1) :
    ‖(Q : ℂ) + s‖ ^ 2 = (Q + x) ^ 2 + (L * (sgn * s.im / L)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, hs]
  rw [mul_div_cancel₀ _ hL, mul_pow, hsgn, one_mul, sq, sq]

private lemma rademacher_interpolant_core {a b Q γ δ : ℝ} (hab : a < b) (hQ : 0 < Q + a) :
    ∃ H : ℂ → ℂ, Continuous H ∧ DifferentiableOn ℂ H {s : ℂ | a < s.re ∧ s.re < b} ∧
      (∀ s : ℂ, s.re = a → (H s).re = γ * Real.log ‖(Q : ℂ) + s‖) ∧
      (∀ s : ℂ, s.re = b → (H s).re = δ * Real.log ‖(Q : ℂ) + s‖) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        |(H s).re| ≤ K * (1 + Real.log (1 + |s.im|)) := by
  let L : ℝ := b - a; have hL : 0 < L := sub_pos.mpr hab
  obtain ⟨h₁, h₁_cont, h₁_hol, h₁_0, h₁_1, K₁, hK₁, hK₁_bd⟩ := stripBoundary_half γ hQ hL
  obtain ⟨h₂, h₂_cont, h₂_hol, h₂_0, h₂_1, K₂, hK₂, hK₂_bd⟩ :=
    stripBoundary_half δ (by linarith : 0 < Q + b) hL
  let τ : ℂ → ℂ := fun s => (s - (a : ℂ)) / (L : ℂ)
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hτ_re : ∀ s : ℂ, (τ s).re = (s.re - a) / L := fun s => by simp [τ]
  refine ⟨fun s => h₁ (τ s) + h₂ (1 - τ s), (h₁_cont.comp (by fun_prop)).add
    (h₂_cont.comp (by fun_prop)), fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · have hτd : DifferentiableAt ℂ τ s := (differentiableAt_id.sub_const _).div_const _
    have hτ_bd : 0 < (τ s).re ∧ (τ s).re < 1 := by
      rw [hτ_re]; exact ⟨div_pos (by linarith [hs.1]) hL, (div_lt_one hL).mpr (by linarith [hs.2])⟩
    exact (((h₁_hol.differentiableAt (hopen.mem_nhds hτ_bd)).comp s hτd).add
      ((h₂_hol.differentiableAt (hopen.mem_nhds
          ⟨by simp; linarith [hτ_bd.2], by simp; linarith [hτ_bd.1]⟩)).comp s
        (differentiableAt_const 1 |>.sub hτd))).differentiableWithinAt
  · rw [Complex.add_re, show τ s = ((s.im / L : ℝ) : ℂ) * I by
        rw [show τ s = (s - (a : ℂ)) / (L : ℂ) from rfl, (by apply Complex.ext <;> simp [hs] :
          s - (a : ℂ) = (s.im : ℂ) * I), mul_div_right_comm, Complex.ofReal_div],
      show 1 - ((s.im / L : ℝ) : ℂ) * I = 1 + ((-s.im / L : ℝ) : ℂ) * I by
        apply Complex.ext <;> simp [neg_div],
      h₁_0 (s.im / L), h₂_1 (-s.im / L), add_zero, stripBoundaryBase,
      ← (by simpa using norm_add_line_sq hL.ne' hs 1 (one_pow 2) :
        ‖(Q : ℂ) + s‖ ^ 2 = (Q + a) ^ 2 + (L * (s.im / L)) ^ 2), Real.log_pow]; ring
  · rw [Complex.add_re, show τ s = 1 + ((s.im / L : ℝ) : ℂ) * I by
        rw [show τ s = (s - (a : ℂ)) / (L : ℂ) from rfl, (by apply Complex.ext <;> simp [L, hs] :
          s - (a : ℂ) = (L : ℂ) + (s.im : ℂ) * I), add_div, div_self
          (Complex.ofReal_ne_zero.mpr hL.ne'), mul_div_right_comm, Complex.ofReal_div],
      show 1 - (1 + ((s.im / L : ℝ) : ℂ) * I) = ((-s.im / L : ℝ) : ℂ) * I by
        apply Complex.ext <;> simp [neg_div],
      h₁_1 (s.im / L), h₂_0 (-s.im / L), zero_add, stripBoundaryBase,
      ← (by simpa [neg_div] using norm_add_line_sq hL.ne' hs (-1) (by norm_num) :
        ‖(Q : ℂ) + s‖ ^ 2 = (Q + b) ^ 2 + (L * (-s.im / L)) ^ 2), Real.log_pow]; ring
  · refine ⟨(K₁ + K₂) * (1 + Real.log (max 1 L⁻¹)), mul_nonneg (add_nonneg hK₁ hK₂)
        (add_nonneg zero_le_one (Real.log_nonneg (le_max_left 1 L⁻¹))), fun s hsa hsb => ?_⟩
    have him : |(τ s).im| = |s.im| / L := by simp [τ, abs_div, abs_of_pos hL]
    have hre2 : (1 - τ s).re = 1 - (s.re - a) / L := by rw [Complex.sub_re, Complex.one_re, hτ_re]
    have hb1 := strip_extension_pullback_bound hL hK₁ (le_max_left 1 L⁻¹) (le_max_right 1 L⁻¹)
      (him ▸ hK₁_bd (τ s) (by rw [hτ_re]; exact div_nonneg (by linarith) hL.le)
        (by rw [hτ_re]; exact (div_le_one hL).mpr (by linarith)))
    have hb2 := strip_extension_pullback_bound hL hK₂ (le_max_left 1 L⁻¹) (le_max_right 1 L⁻¹)
      ((by simp [Complex.sub_im, him] : |(1 - τ s).im| = |s.im| / L) ▸
        hK₂_bd (1 - τ s) (by linarith [hre2, (div_le_one hL).mpr (by linarith : s.re - a ≤ L)])
          (by linarith [hre2, div_nonneg (by linarith : 0 ≤ s.re - a) hL.le]))
    exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

private lemma abs_strip_affine_le {a b γ δ lam mu : ℝ} (hab : a < b)
    (hlin : ∀ σ : ℝ, lam * σ + mu = γ * ((b - σ) / (b - a)) + δ * ((σ - a) / (b - a)))
    {x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) : |lam * x + mu| ≤ max |γ| |δ| := by
  have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  have hs1 : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self (sub_pos.mpr hab).ne']
  rw [hlin]
  calc |γ * ((b - x) / (b - a)) + δ * ((x - a) / (b - a))|
      ≤ |γ| * ((b - x) / (b - a)) + |δ| * ((x - a) / (b - a)) := by
        simpa [abs_mul, abs_of_nonneg h1, abs_of_nonneg h2] using
          abs_add_le (γ * ((b - x) / (b - a))) (δ * ((x - a) / (b - a)))
    _ ≤ max |γ| |δ| * ((b - x) / (b - a)) + max |γ| |δ| * ((x - a) / (b - a)) := by gcongr <;> simp
    _ = max |γ| |δ| := by rw [← mul_add, hs1, mul_one]

private lemma strip_out_neg_of_cos {a b C₀ ε : ℝ} {u₀ : ℂ → ℝ} (hab : a < b) (hC₀ : 0 ≤ C₀)
    (hε : 0 < ε) (hu₀ : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → u₀ z ≤ C₀ * (1 + Real.log (1 + |z.im|)))
    {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b)
    (hzt : 1 + 16 * C₀ / (ε * (π / (2 * (b - a))) ^ 2) < |z.im|) :
    u₀ z - ε * (Complex.cos ((π / (2 * (b - a)) : ℝ) * (z - (((a + b) / 2 : ℝ) : ℂ)))).re ≤ 0 := by
  let κ := π / (2 * (b - a))
  have hκ : 0 < κ := div_pos Real.pi_pos (by linarith)
  have hz_t : 1 < |z.im| := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hzt
  have hlog : 1 + Real.log (1 + |z.im|) ≤ 2 * |z.im| := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |z.im|)]
  have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hκ.le (abs_nonneg z.im))
  have hψ_lb : (1 / 4 : ℝ) * ((κ * |z.im|) ^ 2 / 2) ≤
      (Complex.cos ((κ : ℂ) * (z - (((a + b) / 2 : ℝ) : ℂ)))).re :=
    (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hκ.le (abs_nonneg z.im)])
      (by norm_num)).trans (strip_cos_barrier_ge hab hza hzb)
  have hlt : 16 * C₀ < |z.im| * (ε * κ ^ 2) := (div_lt_iff₀ (by positivity)).mp (by linarith)
  nlinarith [hu₀ z hza hzb, mul_le_mul_of_nonneg_left hlog hC₀, mul_nonneg hC₀ (abs_nonneg z.im)]

private lemma diffContOnCl_add_cpow_const {a b Q : ℝ} (c : ℂ) (_hab : a < b) (hQ : 0 < Q + a) :
    DiffContOnCl ℂ (fun s : ℂ => ((Q : ℂ) + s) ^ c) {s : ℂ | a < s.re ∧ s.re < b} := by
  have hcl : closure {s : ℂ | a < s.re ∧ s.re < b} ⊆ {s : ℂ | a ≤ s.re ∧ s.re ≤ b} :=
    closure_minimal (fun _ hs => ⟨hs.1.le, hs.2.le⟩)
      ((isClosed_Ici.preimage Complex.continuous_re).inter
        (isClosed_Iic.preimage Complex.continuous_re))
  exact ⟨fun _ hs => ((differentiableAt_id.const_add (Q : ℂ)).cpow_const
      (Or.inl (by simp; linarith [hs.1]))).differentiableWithinAt,
    fun _ hs => ((continuousAt_cpow_const (Or.inl (by simp; linarith [(hcl hs).1]))).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt⟩

private lemma strip_max_interior_mem {a b T : ℝ} {g : ℂ → ℝ} {s₀ : ℂ}
    (hS : a ≤ s₀.re ∧ s₀.re ≤ b ∧ |s₀.im| ≤ T)
    (hmax : IsMaxOn g {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ T} s₀) (hpos : 0 < g s₀)
    (hout : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → T < |z.im| → g z ≤ 0)
    (hbd : ∀ z : ℂ, z.re = a ∨ z.re = b → g z ≤ 0) :
    (a < s₀.re ∧ s₀.re < b) ∧ IsLocalMax g s₀ := by
  have hint : a < s₀.re ∧ s₀.re < b :=
    ⟨lt_of_le_of_ne hS.1 fun h => by linarith [hbd s₀ (Or.inl h.symm)],
     lt_of_le_of_ne hS.2.1 fun h => by linarith [hbd s₀ (Or.inr h)]⟩
  refine ⟨hint, ?_⟩
  filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hint] with z hz
  by_cases hzt : |z.im| ≤ T
  · exact hmax ⟨hz.1.le, hz.2.le, hzt⟩
  · exact (hout z hz.1.le hz.2.le (not_le.mp hzt)).trans hpos.le

private lemma norm_add_cpow_exp_log_bound {a b Q : ℝ} (c : ℝ) (hab : a < b) (hQ : 0 < Q + a)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    ‖((Q : ℂ) + s) ^ (c : ℂ)‖ ≤
      Real.exp (|c| * (max |Real.log (Q + a)| |Real.log (Q + b + 1)| + 1) *
        (1 + Real.log (1 + |s.im|))) := by
  have hpos := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ hsa hsb).1
  rw [Complex.norm_cpow_real, Real.rpow_def_of_pos hpos, mul_comm]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul c (Real.log ‖(Q : ℂ) + s‖)).symm ▸
    (mul_le_mul_of_nonneg_left (norm_add_ofReal_bounds hab hQ hsa hsb).2.2
      (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm))

private lemma strip_affine_mul_log_sub_le {a b Q γ δ lam mu K : ℝ} {H : ℂ → ℂ} (hab : a < b)
    (hQ : 0 < Q + a)
    (hlin : ∀ σ : ℝ, lam * σ + mu = γ * ((b - σ) / (b - a)) + δ * ((σ - a) / (b - a)))
    (hK_bd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |(H z).re| ≤ K * (1 + Real.log (1 + |z.im|))) :
    ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re - (H z).re ≤
        (max |γ| |δ| * (max |Real.log (Q + a)| |Real.log (Q + b + 1)| + 1) + K) *
          (1 + Real.log (1 + |z.im|)) := by
  intro z hza hzb
  have hb := (abs_mul (lam * z.re + mu) (Real.log ‖(Q : ℂ) + z‖)).symm ▸
    mul_le_mul (abs_strip_affine_le hab hlin hza hzb)
      (norm_add_ofReal_bounds hab hQ hza hzb).2.2 (abs_nonneg _)
      (le_trans (abs_nonneg _) (le_max_left _ _))
  rw [Complex.log_re]
  nlinarith [le_abs_self ((lam * z.re + mu) * Real.log ‖(Q : ℂ) + z‖),
    le_abs_self (-(H z).re), abs_neg (H z).re, hK_bd z hza hzb]

private lemma strip_cos_sub_boundary_nonpos {a b Q γ δ lam mu ε : ℝ} {H : ℂ → ℂ} (hab : a < b)
    (hε : 0 < ε)
    (hlin : ∀ σ : ℝ, lam * σ + mu = γ * ((b - σ) / (b - a)) + δ * ((σ - a) / (b - a)))
    (hH_a : ∀ z : ℂ, z.re = a → (H z).re = γ * Real.log ‖(Q : ℂ) + z‖)
    (hH_b : ∀ z : ℂ, z.re = b → (H z).re = δ * Real.log ‖(Q : ℂ) + z‖)
    {z : ℂ} (hz : z.re = a ∨ z.re = b) :
    (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re - (H z).re -
      ε * (Complex.cos ((π / (2 * (b - a)) : ℝ) * (z - (((a + b) / 2 : ℝ) : ℂ)))).re ≤ 0 := by
  have hψz : 0 ≤ (Complex.cos ((π / (2 * (b - a)) : ℝ) *
      (z - (((a + b) / 2 : ℝ) : ℂ)))).re :=
    (by positivity : 0 ≤ (1 / 4 : ℝ) * _).trans
      (strip_cos_barrier_ge hab (hz.elim (fun h => h.symm.le) (fun h => h ▸ hab.le))
        (hz.elim (fun h => h ▸ hab.le) (fun h => h.le)))
  have hu_eq : (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re - (H z).re = 0 := by
    rw [Complex.log_re, hlin]
    rcases hz with hz | hz
    · rw [hH_a z hz, hz]; field_simp [(sub_pos.mpr hab).ne']; ring
    · rw [hH_b z hz, hz]; field_simp [(sub_pos.mpr hab).ne']; ring
  linarith [mul_nonneg hε.le hψz]

private lemma continuousOn_strip_cos_sub {a b Q lam mu ε κ xm T : ℝ} {H : ℂ → ℂ}
    (hQ : 0 < Q + a) (hH_cont : Continuous H) :
    ContinuousOn (fun z : ℂ => (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re -
      (H z).re - ε * (Complex.cos ((κ : ℂ) * (z - (xm : ℂ)))).re)
      {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ T} := fun z hz =>
  ((Continuous.continuousAt (by fun_prop) |>.mul (Complex.continuous_re.continuousAt.comp
    ((continuousAt_clog (Or.inl (by simp; linarith [hz.1]))).comp
      (continuousAt_const.add continuousAt_id))) |>.sub
    (Complex.continuous_re.comp hH_cont).continuousAt).sub
      (Continuous.continuousAt (by fun_prop))).continuousWithinAt

private lemma rademacher_strip_interpolant_eq {a b Q γ : ℝ} (hab : a < b) (hQ : 0 < Q + a) :
    ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ {s : ℂ | a < s.re ∧ s.re < b} ∧
      (∀ s : ℂ, a ≤ s.re → s.re ≤ b → φ s ≠ 0) ∧
      (∀ s : ℂ, s.re = a → ‖φ s‖ = ‖(Q : ℂ) + s‖ ^ γ) ∧
      (∀ s : ℂ, s.re = b → ‖φ s‖ = ‖(Q : ℂ) + s‖ ^ γ) ∧
      (∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖(Q : ℂ) + s‖ ^ (γ * ((b - s.re) / (b - a)) + γ * ((s.re - a) / (b - a))) ≤ ‖φ s‖) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖φ s‖ ≤ Real.exp (K * (1 + Real.log (1 + |s.im|))) :=
  ⟨fun s => ((Q : ℂ) + s) ^ (γ : ℂ), diffContOnCl_add_cpow_const (γ : ℂ) hab hQ,
    fun s hsa _ => by dsimp only; rw [cpow_def_of_ne_zero (fun h => by
      have hre : ((Q : ℂ) + s).re = 0 := by simp [h]
      simp at hre; linarith)]; exact Complex.exp_ne_zero _,
    fun _ _ => Complex.norm_cpow_real _ _, fun _ _ => Complex.norm_cpow_real _ _,
    fun s _ _ => by rw [Complex.norm_cpow_real,
      show γ * ((b - s.re) / (b - a)) + γ * ((s.re - a) / (b - a)) = γ by
        field_simp [(sub_pos.mpr hab).ne']; ring],
    |γ| * (max |Real.log (Q + a)| |Real.log (Q + b + 1)| + 1), by positivity,
    fun s hsa hsb => norm_add_cpow_exp_log_bound γ hab hQ hsa hsb⟩

/-- **Rademacher Strip Interpolant** ([Rademacher1959], Theorem 1, pp. 192–194, eqs. (2.1)–(2.3)).

For `a < b`, `0 < Q + a`, and `γ ≤ δ`, constructs a function `φ : ℂ → ℂ` analytic on
`{a < s.re ∧ s.re < b}`, continuous on its closure `{a ≤ s.re ∧ s.re ≤ b}`, nonvanishing there,
matching `‖Q + s‖ ^ γ` on `s.re = a` and `‖Q + s‖ ^ δ` on `s.re = b`, and satisfying
`‖Q + s‖ ^ (γ * ((b - s.re) / (b - a)) + δ * ((s.re - a) / (b - a))) ≤ ‖φ s‖` together with
exponential-logarithmic growth `‖φ s‖ ≤ Real.exp (K * (1 + Real.log (1 + |s.im|)))`. -/
public theorem rademacher_strip_interpolant {a b Q γ δ : ℝ}
    (hab : a < b) (hQ : 0 < Q + a) (hγδ : γ ≤ δ) :
    ∃ φ : ℂ → ℂ,
      DiffContOnCl ℂ φ {s : ℂ | a < s.re ∧ s.re < b} ∧
      (∀ s : ℂ, a ≤ s.re → s.re ≤ b → φ s ≠ 0) ∧
      (∀ s : ℂ, s.re = a → ‖φ s‖ = ‖(Q : ℂ) + s‖ ^ γ) ∧
      (∀ s : ℂ, s.re = b → ‖φ s‖ = ‖(Q : ℂ) + s‖ ^ δ) ∧
      (∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖(Q : ℂ) + s‖ ^ (γ * ((b - s.re) / (b - a)) + δ * ((s.re - a) / (b - a))) ≤ ‖φ s‖) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖φ s‖ ≤ Real.exp (K * (1 + Real.log (1 + |s.im|))) := by
  rcases hγδ.eq_or_lt with rfl | hlt
  · exact rademacher_strip_interpolant_eq hab hQ
  · obtain ⟨H, hH_cont, hH_hol, hH_a, hH_b, K, hK, hK_bd⟩ :=
      rademacher_interpolant_core (γ := γ) (δ := δ) hab hQ
    refine ⟨fun s => Complex.exp (H s),
      ⟨fun s hs => (hH_hol s hs).cexp, (Complex.continuous_exp.comp hH_cont).continuousOn⟩,
      fun _ _ _ => Complex.exp_ne_zero _,
      fun s hs => by
        have hpos := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ hs.symm.le (hs ▸ hab.le)).1
        rw [Complex.norm_exp, hH_a s hs, mul_comm, ← Real.rpow_def_of_pos hpos],
      fun s hs => by
        have hpos := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ (hs ▸ hab.le) hs.le).1
        rw [Complex.norm_exp, hH_b s hs, mul_comm, ← Real.rpow_def_of_pos hpos],
      fun s hsa hsb => ?_, K, hK, fun s hsa hsb => by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hK_bd s hsa hsb))⟩
    by_contra hbad; push Not at hbad
    let lam := (δ - γ) / (b - a); let mu := γ - lam * a
    let u₀ : ℂ → ℝ := fun z => (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re - (H z).re
    have hlin : ∀ σ : ℝ, lam * σ + mu = γ * ((b - σ) / (b - a)) + δ * ((σ - a) / (b - a)) :=
      fun σ => by dsimp [lam, mu]; field_simp [(sub_pos.mpr hab).ne']; ring
    have hu₀ : 0 < u₀ s := by
      have hpos := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ hsa hsb).1
      rw [Complex.norm_exp, Real.rpow_def_of_pos hpos] at hbad
      have := Real.exp_lt_exp.mp hbad; dsimp [u₀]; rw [Complex.log_re, hlin]; linarith
    let κ := π / (2 * (b - a)); let xm := (a + b) / 2
    let ψ : ℂ → ℝ := fun z => (Complex.cos ((κ : ℂ) * (z - (xm : ℂ)))).re
    let ε := u₀ s / (2 * max (ψ s) 1); let g : ℂ → ℝ := fun z => u₀ z - ε * ψ z
    have hε : 0 < ε := by positivity
    have hg_pos : 0 < g s := by
      have hψ_le : ε * ψ s ≤ u₀ s / 2 := ((mul_le_mul_of_nonneg_left ((div_le_one (lt_of_lt_of_le
        zero_lt_one (le_max_right (ψ s) 1))).mpr (le_max_left (ψ s) 1)) (by linarith)).trans_eq
        (mul_one _)).trans_eq' (by dsimp [ε]; ring)
      dsimp [g]; linarith
    let C₀ := max |γ| |δ| * (max |Real.log (Q + a)| |Real.log (Q + b + 1)| + 1) + K
    let T := 1 + 16 * C₀ / (ε * κ ^ 2)
    have hg_out : ∀ z, a ≤ z.re → z.re ≤ b → T < |z.im| → g z ≤ 0 := fun z hza hzb hzt =>
      strip_out_neg_of_cos hab (by positivity) hε (strip_affine_mul_log_sub_le hab hQ hlin hK_bd)
        hza hzb hzt
    have hs_S : s ∈ {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ T} :=
      ⟨hsa, hsb, not_lt.mp fun hlt => by linarith [hg_out s hsa hsb hlt]⟩
    obtain ⟨s₀, hs₀, hmax_S⟩ := (strip_box_isCompact a b T).exists_isMaxOn ⟨s, hs_S⟩
      (continuousOn_strip_cos_sub hQ hH_cont)
    obtain ⟨hs₀_int, hg_max_loc⟩ := strip_max_interior_mem hs₀ hmax_S
      (lt_of_lt_of_le hg_pos (hmax_S hs_S)) hg_out
      (fun z hz => strip_cos_sub_boundary_nonpos hab hε hlin hH_a hH_b hz)
    have hg_eq : (fun z : ℂ => (lam * z.re + mu) * (Complex.log ((Q : ℂ) + z)).re - (H z).re -
        ε * (Complex.cos ((κ : ℂ) * (z - (xm : ℂ)))).re) = fun z => (lam * z.re + mu) *
        (Complex.log ((Q : ℂ) + z)).re -
          (H z + (ε : ℂ) * Complex.cos ((κ : ℂ) * (z - (xm : ℂ)))).re := by
      ext z; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; ring
    exact laplacian_linear_mul_log_contradiction (Q := Q) (lam := lam) (mu := mu)
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)) hs₀_int
      (fun z hz => by have ha : a < z.re := hz.1; linarith)
      (div_pos (sub_pos.mpr hlt) (sub_pos.mpr hab))
      (hH_hol.add ((Differentiable.const_mul (Complex.differentiable_cos.comp
        ((differentiable_id.sub_const _).const_mul _)) _).differentiableOn))
      (hg_eq ▸ hg_max_loc)

/-! ### Rademacher Theorem 2 and Theorem 2a -/

private lemma isBigO_exp_exp_mul_log_growth {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a b c D K C₀ : ℝ} (hab : a < b) (hc : c < π / (b - a)) (hK : 0 ≤ K)
    {f : ℂ → E} {g : ℂ → ℂ} {h : ℂ → F}
    (hf : f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
      fun z => Real.exp (D * Real.exp (c * |z.im|)))
    (hg : ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖g s‖ ≤ Real.exp (K * (1 + Real.log (1 + |s.im|)) + C₀))
    (hh : ∀ s : ℂ, ‖h s‖ ≤ ‖g s‖ * ‖f s‖) :
    ∃ c' < π / (b - a), ∃ D',
      h =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
        fun z => Real.exp (D' * Real.exp (c' * |z.im|)) := by
  let c' : ℝ := (max c 0 + π / (b - a)) / 2
  have hpi : 0 < π / (b - a) := div_pos Real.pi_pos (sub_pos.mpr hab)
  have hm : max c 0 < π / (b - a) := max_lt hc hpi
  have hc' : c' < π / (b - a) := by dsimp [c']; linarith
  have hc'_pos : 0 < c' := by dsimp [c']; linarith [le_max_right c 0]
  have hc_le : c ≤ c' := by dsimp [c']; linarith [le_max_left c 0]
  obtain ⟨M, hM⟩ := hf.bound
  let M' := max M 1
  let D' := max D 0 + K * max 1 c'⁻¹ + max C₀ 0 + max (Real.log M') 0
  refine ⟨c', hc', D', Asymptotics.IsBigO.of_bound 1 ?_⟩
  filter_upwards [hM, eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)]
    with z hfz hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hfz
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖f z‖ ≤ Real.exp (Real.log M' + D * Real.exp (c * |z.im|)) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    exact hfz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h2 : 1 + Real.log (1 + |z.im|) ≤ max 1 c'⁻¹ * Real.exp (c' * |z.im|) := by
    have hl : 1 + Real.log (1 + |z.im|) ≤ 1 + |z.im| := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |z.im|)]
    have hm1 : 1 ≤ max 1 c'⁻¹ := le_max_left _ _
    have hm2 : 1 ≤ max 1 c'⁻¹ * c' := by
      rw [← mul_inv_cancel₀ hc'_pos.ne']
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc'_pos.le |>.trans_eq (mul_comm _ _)
    have hm3 : 1 + |z.im| ≤ max 1 c'⁻¹ * (1 + c' * |z.im|) := by nlinarith [abs_nonneg z.im]
    exact (hl.trans hm3).trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (c' * |z.im|)]) (by positivity))
  have hexp_ge1 : 1 ≤ Real.exp (c' * |z.im|) :=
    Real.one_le_exp (mul_nonneg hc'_pos.le (abs_nonneg _))
  have hexp_c : Real.exp (c * |z.im|) ≤ Real.exp (c' * |z.im|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc_le (abs_nonneg _))
  have hbd_D : D * Real.exp (c * |z.im|) ≤ max D 0 * Real.exp (c' * |z.im|) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hexp_c (le_max_right _ _))
  have hbd_C₀ : C₀ ≤ max C₀ 0 * Real.exp (c' * |z.im|) :=
    (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hexp_ge1)
  have hbd_M : Real.log M' ≤ max (Real.log M') 0 * Real.exp (c' * |z.im|) :=
    (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hexp_ge1)
  have hbd_K := mul_le_mul_of_nonneg_left h2 hK
  calc ‖h z‖ ≤ ‖g z‖ * ‖f z‖ := hh z
    _ ≤ Real.exp (K * (1 + Real.log (1 + |z.im|)) + C₀) *
          Real.exp (Real.log M' + D * Real.exp (c * |z.im|)) :=
        mul_le_mul (hg z hz.1.le hz.2.le) h1 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (K * (1 + Real.log (1 + |z.im|)) + C₀ + Real.log M' +
          D * Real.exp (c * |z.im|)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (D' * Real.exp (c' * |z.im|)) :=
        Real.exp_le_exp.mpr (by dsimp [D']; linarith)

private lemma exp_strip_interp_eq {a b A' B' x : ℝ} (hab : a ≠ b) :
    (Real.exp ((b * Real.log A' - a * Real.log B') / (b - a)))⁻¹ *
        Real.exp (-((Real.log B' - Real.log A') / (b - a)) * x) =
      Real.exp (-(((b - x) / (b - a)) * Real.log A' + ((x - a) / (b - a)) * Real.log B')) := by
  rw [← Real.exp_neg, ← Real.exp_add]
  congr 1; have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [hne]; ring

private lemma strip_edge_weight_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {E₀ ν C' α₀ x : ℝ} {φ : ℂ → ℂ} {f : ℂ → E} {z : ℂ}
    (hE₀ : 0 < E₀) (hC' : 0 < C') (hpos : 0 < ‖(x : ℂ) + z‖)
    (hE : E₀⁻¹ * Real.exp (-ν * z.re) = C'⁻¹) (hφ : ‖φ z‖ = ‖(x : ℂ) + z‖ ^ (-α₀))
    (hf : ‖f z‖ ≤ C' * ‖(x : ℂ) + z‖ ^ α₀) :
    ‖(((E₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((ν : ℂ) * z)) * φ z) • f z‖ ≤ 1 := by
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hE₀).le,
    Complex.norm_exp, show (-((ν : ℂ) * z)).re = -ν * z.re by simp, hE, hφ, Real.rpow_neg hpos.le]
  calc C'⁻¹ * (‖(x : ℂ) + z‖ ^ α₀)⁻¹ * ‖f z‖
      ≤ C'⁻¹ * (‖(x : ℂ) + z‖ ^ α₀)⁻¹ * (C' * ‖(x : ℂ) + z‖ ^ α₀) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 1 := by field_simp [hC'.ne', (Real.rpow_pos_of_pos hpos α₀).ne']

private lemma strip_exp_weight_props {a b E₀ ν K : ℝ} (hE₀ : 0 < E₀)
    {φ : ℂ → ℂ} (hφ_dc : DiffContOnCl ℂ φ {z : ℂ | a < z.re ∧ z.re < b})
    (hφ_ub : ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖φ z‖ ≤ Real.exp (K * (1 + Real.log (1 + |z.im|)))) :
    DiffContOnCl ℂ (fun z => ((E₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((ν : ℂ) * z)) * φ z)
        {z : ℂ | a < z.re ∧ z.re < b} ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖((E₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((ν : ℂ) * z)) * φ z‖ ≤
        Real.exp (K * (1 + Real.log (1 + |z.im|)) + (Real.log E₀⁻¹ + |ν| * max |a| |b|)) := by
  have hw0 : Differentiable ℂ fun z : ℂ => ((E₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((ν : ℂ) * z)) :=
    (Complex.differentiable_exp.comp ((differentiable_id.const_mul (ν : ℂ)).neg)).const_mul _
  refine ⟨⟨fun z hz => hw0.differentiableAt.differentiableWithinAt.mul (hφ_dc.differentiableOn z
    hz), fun z hz => hw0.continuous.continuousAt.continuousWithinAt.mul (hφ_dc.continuousOn z hz)⟩,
    fun z hza hzb => ?_⟩
  have hre : -ν * z.re ≤ |ν| * max |a| |b| := (le_abs_self _).trans <|
    (abs_mul (-ν) z.re).symm ▸ abs_neg ν ▸ mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
       by linarith [le_abs_self b, le_max_right |a| |b|]⟩) (abs_nonneg _)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hE₀).le,
    Complex.norm_exp, show (-((ν : ℂ) * z)).re = -ν * z.re by simp, Real.exp_add, Real.exp_add,
    Real.exp_log (inv_pos.mpr hE₀)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (inv_pos.mpr hE₀).le)
    (hφ_ub z hza hzb) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma tendsto_max_rpow_mul_le {A B θa θb C R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθa : 0 ≤ θa) (hθb : 0 ≤ θb)
    (hε : ∀ ε : ℝ, 0 < ε → C ≤ (max A ε) ^ θa * (max B ε) ^ θb * R) :
    C ≤ A ^ θa * B ^ θb * R := by
  have htA : Tendsto (fun ε : ℝ => (max A ε) ^ θa) (𝓝[>] 0) (𝓝 (A ^ θa)) := by
    simpa [Function.comp_def, max_eq_left hA] using
      ((Real.continuous_rpow_const hθa).tendsto (max A 0)).comp
        ((continuous_const.max continuous_id : Continuous fun ε : ℝ => max A ε).tendsto 0
          |>.mono_left nhdsWithin_le_nhds)
  have htB : Tendsto (fun ε : ℝ => (max B ε) ^ θb) (𝓝[>] 0) (𝓝 (B ^ θb)) := by
    simpa [Function.comp_def, max_eq_left hB] using
      ((Real.continuous_rpow_const hθb).tendsto (max B 0)).comp
        ((continuous_const.max continuous_id : Continuous fun ε : ℝ => max B ε).tendsto 0
          |>.mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto ((htA.mul htB).mul_const R)
    (eventually_nhdsWithin_of_forall fun ε hε_pos => hε ε hε_pos)

/-- **Rademacher Strip Convexity** ([Rademacher1959], Theorem 2, p. 195, eqs. (3.1)–(3.4)).

Suppose `a < b`, `0 < Q + a`, `β ≤ α`, `0 ≤ A`, and `0 ≤ B`. If `f : ℂ → E` is analytic on
`{a < s.re ∧ s.re < b}`, continuous on its closure `{a ≤ s.re ∧ s.re ≤ b}`, satisfies Mathlib's
Phragmén–Lindelöf double-exponential growth condition with exponent `c < π / (b - a)`, and
satisfies `‖f s‖ ≤ A * ‖Q + s‖ ^ α` on `s.re = a` and `‖f s‖ ≤ B * ‖Q + s‖ ^ β` on `s.re = b`,
then on the closed strip `a ≤ s.re ≤ b`,
`‖f s‖ ≤ A ^ ((b - s.re) / (b - a)) * B ^ ((s.re - a) / (b - a)) *`
`‖Q + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a)))`. -/
public theorem norm_le_on_closed_strip_of_convex_rpow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q α β A B : ℝ} (hab : a < b) (hQ : 0 < Q + a) (hβα : β ≤ α) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℂ → E} (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ c < π / (b - a), ∃ D,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
        fun z => Real.exp (D * Real.exp (c * |z.im|)))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ A * ‖(Q : ℂ) + s‖ ^ α)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ B * ‖(Q : ℂ) + s‖ ^ β) :
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖f s‖ ≤ A ^ ((b - s.re) / (b - a)) * B ^ ((s.re - a) / (b - a)) *
        ‖(Q : ℂ) + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a))) := by
  obtain ⟨φ, hφ_dc, hφ_nz, hφ_a, hφ_b, hφ_lb, K, hK, hφ_ub⟩ :=
    rademacher_strip_interpolant hab hQ (neg_le_neg hβα)
  obtain ⟨c, hc, D, hfO⟩ := hgrowth
  intro s hsa hsb
  have hθa : 0 ≤ (b - s.re) / (b - a) := div_nonneg (by linarith) (by linarith)
  have hθb : 0 ≤ (s.re - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  refine tendsto_max_rpow_mul_le hA hB hθa hθb fun ε hε_pos => ?_
  let A' := max A ε; let B' := max B ε
  have hA' : 0 < A' := lt_of_lt_of_le hε_pos (le_max_right _ _)
  have hB' : 0 < B' := lt_of_lt_of_le hε_pos (le_max_right _ _)
  let ν := (Real.log B' - Real.log A') / (b - a)
  let E₀ := Real.exp ((b * Real.log A' - a * Real.log B') / (b - a))
  have hE₀ : 0 < E₀ := Real.exp_pos _
  let w : ℂ → ℂ := fun z => ((E₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((ν : ℂ) * z)) * φ z
  obtain ⟨hw_dc, hw_bd⟩ := strip_exp_weight_props (ν := ν) hE₀ hφ_dc hφ_ub
  have hg_O := isBigO_exp_exp_mul_log_growth hab hc hK hfO hw_bd fun z => norm_smul_le (w z) (f z)
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hle_a : ∀ z : ℂ, z.re = a → ‖w z • f z‖ ≤ 1 := fun z hz =>
    have hpos := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ hz.symm.le (hz ▸ hab.le)).1
    strip_edge_weight_le hE₀ hA' hpos (by
        rw [hz]; dsimp [E₀, ν]; rw [exp_strip_interp_eq hab.ne]
        simp [hba_ne, Real.exp_neg, Real.exp_log hA'])
      (hφ_a z hz) ((hleft z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _)))
  have hle_b : ∀ z : ℂ, z.re = b → ‖w z • f z‖ ≤ 1 := fun z hz =>
    have hpos := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ (hz ▸ hab.le) hz.le).1
    strip_edge_weight_le hE₀ hB' hpos (by
        rw [hz]; dsimp [E₀, ν]; rw [exp_strip_interp_eq hab.ne]
        simp [hba_ne, Real.exp_neg, Real.exp_log hB'])
      (hφ_b z hz) ((hright z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _)))
  have hg_strip := PhragmenLindelof.vertical_strip (hw_dc.smul hhol) hg_O hle_a hle_b hsa hsb
  have hpos := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ hsa hsb).1
  have hE_eq : E₀ * Real.exp (ν * s.re) =
      A' ^ ((b - s.re) / (b - a)) * B' ^ ((s.re - a) / (b - a)) := by
    have h_inv : E₀ * Real.exp (ν * s.re) = (E₀⁻¹ * Real.exp (-ν * s.re))⁻¹ := by
      rw [mul_inv, inv_inv, neg_mul, Real.exp_neg, inv_inv]
    dsimp [E₀, ν] at h_inv ⊢
    rw [h_inv, exp_strip_interp_eq hab.ne, Real.exp_neg, inv_inv, Real.exp_add,
      Real.rpow_def_of_pos hA', Real.rpow_def_of_pos hB', mul_comm _ (Real.log A'),
      mul_comm _ (Real.log B')]
  have hφ_inv : ‖φ s‖⁻¹ ≤
      ‖(Q : ℂ) + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a))) := by
    rw [show α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a)) =
        -((-α) * ((b - s.re) / (b - a)) + (-β) * ((s.re - a) / (b - a))) by ring,
      Real.rpow_neg hpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) (hφ_lb s hsa hsb)
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hE₀).le,
    Complex.norm_exp, show (-((ν : ℂ) * s)).re = -ν * s.re by simp] at hg_strip
  have hpos_w := mul_pos (mul_pos (inv_pos.mpr hE₀) (Real.exp_pos (-ν * s.re)))
    (norm_pos_iff.mpr (hφ_nz s hsa hsb))
  have hmul : ‖f s‖ ≤ E₀ * Real.exp (ν * s.re) * ‖φ s‖⁻¹ :=
    ((le_div_iff₀' hpos_w).mpr (by simpa [mul_assoc] using hg_strip)).trans_eq (by
      rw [neg_mul, Real.exp_neg]
      field_simp [hE₀.ne', (Real.exp_pos (ν * s.re)).ne', norm_ne_zero_iff.mpr (hφ_nz s hsa hsb)])
  exact hmul.trans (by rw [hE_eq]; exact mul_le_mul_of_nonneg_left hφ_inv (by positivity))

/-- Quadratic-exponential growth wrapper for `norm_le_on_closed_strip_of_convex_rpow`
([Rademacher1959], Theorem 2). -/
public theorem norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q α β A B : ℝ} (hab : a < b) (hQ : 0 < Q + a) (hβα : β ≤ α) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℂ → E} (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ M B₀ : ℝ, ∀ s : ℂ, a < s.re ∧ s.re < b →
      ‖f s‖ ≤ M * Real.exp (B₀ * (1 + |s.im|) ^ 2))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ A * ‖(Q : ℂ) + s‖ ^ α)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ B * ‖(Q : ℂ) + s‖ ^ β) :
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖f s‖ ≤ A ^ ((b - s.re) / (b - a)) * B ^ ((s.re - a) / (b - a)) *
        ‖(Q : ℂ) + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a))) :=
  norm_le_on_closed_strip_of_convex_rpow hab hQ hβα hA hB hhol
    (isBigO_exp_exp_of_quadratic_exp_growth hab hgrowth) hleft hright

private lemma norm_add_reflect_neg_rpow_le {a b Q e : ℝ} (hab : a < b) (hQ : 0 < Q + a)
    (he : 0 ≤ e) {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b) :
    ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ ^ (-e) ≤
      ((Q + b) / (Q + a)) ^ e * ‖(Q : ℂ) + z‖ ^ (-e) := by
  have hQb : 0 < Q + b := by linarith
  have hQz : 0 ≤ Q + z.re := by linarith
  have hQr : 0 ≤ Q + (a + b - z.re) := by linarith
  have hM : 1 ≤ (Q + b) / (Q + a) := (one_le_div hQ).mpr (by linarith)
  have hnr : ‖(Q : ℂ) + z‖ ≤ ((Q + b) / (Q + a)) * ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ := by
    have hsq : ‖(Q : ℂ) + z‖ ^ 2 ≤
        (((Q + b) / (Q + a)) * ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖) ^ 2 := by
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.sub_re,
        Complex.add_im, Complex.ofReal_im, Complex.sub_im, zero_add, zero_sub]
      have hre_sq : (Q + z.re) ^ 2 ≤ ((Q + b) / (Q + a)) ^ 2 * (Q + (a + b - z.re)) ^ 2 := by
        rw [← mul_pow]
        exact sq_le_sq' (by linarith [mul_nonneg (div_nonneg hQb.le hQ.le) hQr]) (by
          calc Q + z.re ≤ Q + b := by linarith
            _ = ((Q + b) / (Q + a)) * (Q + a) := by field_simp [hQ.ne']
            _ ≤ ((Q + b) / (Q + a)) * (Q + (a + b - z.re)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have him_sq : z.im * z.im ≤ ((Q + b) / (Q + a)) ^ 2 * (-z.im * -z.im) := by
        rw [neg_mul_neg]; exact le_mul_of_one_le_left (mul_self_nonneg _) (one_le_pow₀ hM)
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hpos_r := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ (s := ((a + b : ℝ) : ℂ) - z)
    (by rw [Complex.sub_re, Complex.ofReal_re]; linarith)
    (by rw [Complex.sub_re, Complex.ofReal_re]; linarith)).1
  have hpos_z := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ hza hzb).1
  rw [Real.rpow_neg hpos_r.le, Real.rpow_neg hpos_z.le]
  have h1 : ‖(Q : ℂ) + z‖ ^ e ≤
      ((Q + b) / (Q + a)) ^ e * ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ ^ e := by
    simpa [Real.mul_rpow (div_nonneg hQb.le hQ.le) (norm_nonneg _)] using
      Real.rpow_le_rpow hpos_z.le hnr he
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hpos_r _) (Real.rpow_pos_of_pos hpos_z _)]
  simpa [one_mul] using h1

private lemma diffContOnCl_cpow_smul_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q β : ℝ} (hab : a < b) (hQ : 0 < Q + a) {f : ℂ → E}
    (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b}) :
    DiffContOnCl ℂ (fun z => (((Q : ℂ) + (((a + b : ℝ) : ℂ) - z)) ^ (-β : ℂ)) •
        f (((a + b : ℝ) : ℂ) - z)) {s : ℂ | a < s.re ∧ s.re < b} := by
  have hc := diffContOnCl_add_cpow_const (-β : ℂ) hab hQ
  have hh_dc : DiffContOnCl ℂ (fun z => ((Q : ℂ) + z) ^ (-β : ℂ) • f z)
      {z : ℂ | a < z.re ∧ z.re < b} :=
    ⟨fun z hz => (hc.differentiableOn z hz).smul (hhol.differentiableOn z hz),
     fun z hz => (hc.continuousOn z hz).smul (hhol.continuousOn z hz)⟩
  exact hh_dc.comp
    ⟨fun _ _ => (differentiableAt_const _ |>.sub differentiableAt_id).differentiableWithinAt,
      (continuous_const.sub continuous_id).continuousOn⟩
    (fun _ hz => ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩)

private lemma isBigO_cpow_smul_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q β c D : ℝ} (hab : a < b) (hQ : 0 < Q + a) (hc : c < π / (b - a)) {f : ℂ → E}
    (hfO : f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
      fun z => Real.exp (D * Real.exp (c * |z.im|))) :
    ∃ c' < π / (b - a), ∃ D',
      (fun z => (((Q : ℂ) + (((a + b : ℝ) : ℂ) - z)) ^ (-β : ℂ)) • f (((a + b : ℝ) : ℂ) - z))
        =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
          fun z => Real.exp (D' * Real.exp (c' * |z.im|)) := by
  obtain ⟨c', hc', D', hhO'⟩ := isBigO_exp_exp_mul_log_growth (C₀ := 0) hab hc
    (by positivity : 0 ≤ |β| * (max |Real.log (Q + a)| |Real.log (Q + b + 1)| + 1)) hfO
    (fun z hza hzb => by simpa only [← Complex.ofReal_neg, abs_neg, add_zero] using
      norm_add_cpow_exp_log_bound (-β) hab hQ hza hzb)
    fun z => norm_smul_le (((Q : ℂ) + z) ^ (-β : ℂ)) (f z)
  have hrefl_ten : Tendsto (fun z : ℂ => ((a + b : ℝ) : ℂ) - z)
      (comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b})
      (comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b}) := by
    refine Tendsto.inf (tendsto_comap_iff.mpr ?_) (tendsto_principal_principal.mpr
      fun z hz => ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩)
    rw [show (_root_.abs ∘ Complex.im) ∘ (fun z : ℂ => ((a + b : ℝ) : ℂ) - z) =
      (_root_.abs ∘ Complex.im) by ext z; simp]; exact tendsto_comap
  exact ⟨c', hc', D', by simpa only [Function.comp_def, Complex.sub_im, Complex.ofReal_im,
    zero_sub, abs_neg] using hhO'.comp_tendsto hrefl_ten⟩

private lemma rpow_reflect_bound_step {a b Q α β A : ℝ} {s : ℂ} (hab : a < b) (hQ : 0 < Q + a)
    (hαβ : α < β) (hA : 0 ≤ A) (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    (A * ((Q + b) / (Q + a)) ^ (β - α)) ^ ((b - s.re) / (b - a)) *
        ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - s)‖ ^ ((α - β) * ((b - s.re) / (b - a))) ≤
      (((Q + b) / (Q + a)) ^ (β - α)) ^ 2 * A ^ ((b - s.re) / (b - a)) *
        ‖(Q : ℂ) + s‖ ^ ((α - β) * ((b - s.re) / (b - a))) := by
  let M_Q := ((Q + b) / (Q + a)) ^ (β - α)
  have hM_nn : 0 ≤ M_Q := Real.rpow_nonneg (div_nonneg (by linarith) hQ.le) _
  have hθa_le : (b - s.re) / (b - a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  have hMQ_pow := (Real.mul_rpow hA hM_nn).symm ▸ mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (Real.one_le_rpow ((one_le_div hQ).mpr (by linarith))
      (sub_pos.mpr hαβ).le) hθa_le) (Real.rpow_nonneg hA _)
  have hnr := (norm_add_reflect_neg_rpow_le (z := s) hab hQ (mul_nonneg (sub_pos.mpr hαβ).le
    (div_nonneg (sub_nonneg.mpr hsb) (sub_pos.mpr hab).le)) hsa hsb).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ((one_le_div hQ).mpr
      (by linarith : Q + a ≤ Q + b)) (mul_le_of_le_one_right (sub_pos.mpr hαβ).le hθa_le))
      (Real.rpow_nonneg (lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ hsa hsb).1).le _))
  rw [show (α - β) * ((b - s.re) / (b - a)) = -((β - α) * ((b - s.re) / (b - a))) by ring]
  exact (mul_le_mul hMQ_pow hnr (Real.rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg (Real.rpow_nonneg hA _) hM_nn)).trans_eq (by ring)

/-- **Rademacher Strip Convexity (Increasing Exponents)** ([Rademacher1959], Theorem 2a, p. 197,
eqs. (4.1)–(4.7)).

When `α < β`, the convexity interpolation still holds across the strip up to the explicit constant
factor `(((Q + b) / (Q + a)) ^ (β - α)) ^ 2`. -/
public theorem norm_le_on_closed_strip_of_convex_rpow_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q α β A B : ℝ} (hab : a < b) (hQ : 0 < Q + a) (hαβ : α < β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℂ → E} (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ c < π / (b - a), ∃ D,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 {s : ℂ | a < s.re ∧ s.re < b}]
        fun z => Real.exp (D * Real.exp (c * |z.im|)))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ A * ‖(Q : ℂ) + s‖ ^ α)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ B * ‖(Q : ℂ) + s‖ ^ β) :
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖f s‖ ≤ (((Q + b) / (Q + a)) ^ (β - α)) ^ 2 *
        A ^ ((b - s.re) / (b - a)) * B ^ ((s.re - a) / (b - a)) *
        ‖(Q : ℂ) + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a))) := by
  let M_Q := ((Q + b) / (Q + a)) ^ (β - α)
  let refl : ℂ → ℂ := fun z => ((a + b : ℝ) : ℂ) - z
  let g : ℂ → E := fun z => (((Q : ℂ) + refl z) ^ (-β : ℂ)) • f (refl z)
  obtain ⟨c, hc, D, hfO⟩ := hgrowth
  have hg_left : ∀ z : ℂ, z.re = a → ‖g z‖ ≤ B * ‖(Q : ℂ) + z‖ ^ (0 : ℝ) := fun z hz => by
    have hrz : (refl z).re = b := by simp [refl, hz]
    have hpos := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ (hrz ▸ hab.le) hrz.le).1
    rw [show g z = ((Q : ℂ) + refl z) ^ (-β : ℂ) • f (refl z) from rfl, norm_smul,
      ← Complex.ofReal_neg, Complex.norm_cpow_real, Real.rpow_neg hpos.le, Real.rpow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_left (hright (refl z) hrz) (by positivity)).trans_eq (by
      field_simp [(Real.rpow_pos_of_pos hpos β).ne'])
  have hg_right : ∀ z : ℂ, z.re = b → ‖g z‖ ≤ (A * M_Q) * ‖(Q : ℂ) + z‖ ^ (α - β) := fun z hz => by
    have hrz : (refl z).re = a := by simp [refl, hz]
    have hpos_r := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ hrz.symm.le (hrz ▸ hab.le)).1
    have hpow_r : ‖(Q : ℂ) + refl z‖ ^ (α - β) ≤ M_Q * ‖(Q : ℂ) + z‖ ^ (α - β) := by
      simpa only [neg_sub] using norm_add_reflect_neg_rpow_le hab hQ (sub_pos.mpr hαβ).le
        (hz ▸ hab.le) hz.le
    calc ‖g z‖ = ‖(Q : ℂ) + refl z‖ ^ (-β) * ‖f (refl z)‖ := by
          simp [g, norm_smul, ← Complex.ofReal_neg, Complex.norm_cpow_real]
      _ ≤ A * ‖(Q : ℂ) + refl z‖ ^ (α - β) := ((mul_le_mul_of_nonneg_left (hleft (refl z) hrz)
            (Real.rpow_nonneg hpos_r.le _)).trans_eq (by
            rw [mul_comm, mul_assoc, ← Real.rpow_add hpos_r, ← sub_eq_add_neg]))
      _ ≤ (A * M_Q) * ‖(Q : ℂ) + z‖ ^ (α - β) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_r hA
  have hg_strip := norm_le_on_closed_strip_of_convex_rpow hab hQ (by linarith : α - β ≤ 0) hB
    (mul_nonneg hA (Real.rpow_nonneg (div_nonneg (by linarith) hQ.le) _))
    (diffContOnCl_cpow_smul_reflect hab hQ hhol)
    (isBigO_cpow_smul_reflect hab hQ hc hfO) hg_left hg_right
  intro s hsa hsb
  have hpos_s := lt_of_lt_of_le hQ (norm_add_ofReal_bounds hab hQ hsa hsb).1
  have hbd_r := hg_strip (refl s) (by simp [refl]; linarith) (by simp [refl]; linarith)
  rw [show (b - (refl s).re) / (b - a) = (s.re - a) / (b - a) by
      simp [refl]; field_simp [(sub_pos.mpr hab).ne']; ring,
    show ((refl s).re - a) / (b - a) = (b - s.re) / (b - a) by
      simp [refl]; field_simp [(sub_pos.mpr hab).ne']; ring, zero_mul, zero_add] at hbd_r
  have hstep := rpow_reflect_bound_step (α := α) (β := β) (A := A) hab hQ hαβ hA hsa hsb
  have hfs_eq : ‖f s‖ = ‖(Q : ℂ) + s‖ ^ β * ‖g (refl s)‖ := by
    simp only [g, refl, sub_sub_cancel, norm_smul, ← Complex.ofReal_neg, Complex.norm_cpow_real,
      Real.rpow_neg hpos_s.le]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos_s β).ne', one_mul]
  have hexp_eq : α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a)) =
      β + (α - β) * ((b - s.re) / (b - a)) := by
    have hs1 : (b - s.re) / (b - a) + (s.re - a) / (b - a) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self (sub_pos.mpr hab).ne']
    rw [show (s.re - a) / (b - a) = 1 - (b - s.re) / (b - a) by linarith]; ring
  rw [hfs_eq, hexp_eq, Real.rpow_add hpos_s]
  calc ‖(Q : ℂ) + s‖ ^ β * ‖g (refl s)‖
      ≤ ‖(Q : ℂ) + s‖ ^ β * (B ^ ((s.re - a) / (b - a)) * (A * M_Q) ^ ((b - s.re) / (b - a)) *
          ‖(Q : ℂ) + refl s‖ ^ ((α - β) * ((b - s.re) / (b - a)))) :=
        mul_le_mul_of_nonneg_left hbd_r (Real.rpow_nonneg hpos_s.le _)
    _ ≤ ‖(Q : ℂ) + s‖ ^ β * (B ^ ((s.re - a) / (b - a)) * (M_Q ^ 2 * A ^ ((b - s.re) / (b - a)) *
          ‖(Q : ℂ) + s‖ ^ ((α - β) * ((b - s.re) / (b - a))))) := by
        rw [mul_assoc (B ^ _)]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hB _)) (Real.rpow_nonneg hpos_s.le _)
    _ = M_Q ^ 2 * A ^ ((b - s.re) / (b - a)) * B ^ ((s.re - a) / (b - a)) *
          (‖(Q : ℂ) + s‖ ^ β * ‖(Q : ℂ) + s‖ ^ ((α - β) * ((b - s.re) / (b - a)))) := by ring

/-- Quadratic-exponential growth wrapper for `norm_le_on_closed_strip_of_convex_rpow_lt`
([Rademacher1959], Theorem 2a). -/
public theorem norm_le_on_closed_strip_of_convex_rpow_lt_of_quadratic_exp_growth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b Q α β A B : ℝ} (hab : a < b) (hQ : 0 < Q + a) (hαβ : α < β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℂ → E} (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ M B₀ : ℝ, ∀ s : ℂ, a < s.re ∧ s.re < b →
      ‖f s‖ ≤ M * Real.exp (B₀ * (1 + |s.im|) ^ 2))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ A * ‖(Q : ℂ) + s‖ ^ α)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ B * ‖(Q : ℂ) + s‖ ^ β) :
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖f s‖ ≤ (((Q + b) / (Q + a)) ^ (β - α)) ^ 2 *
        A ^ ((b - s.re) / (b - a)) * B ^ ((s.re - a) / (b - a)) *
        ‖(Q : ℂ) + s‖ ^ (α * ((b - s.re) / (b - a)) + β * ((s.re - a) / (b - a))) :=
  norm_le_on_closed_strip_of_convex_rpow_lt hab hQ hαβ hA hB hhol
    (isBigO_exp_exp_of_quadratic_exp_growth hab hgrowth) hleft hright

/-! ### Sanity checks -/

private example : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
    ‖((1 : ℂ) + s)‖ ^ ((1 : ℝ) * ((1 - s.re) / 1) + 0 * (s.re / 1)) =
      ‖(1 : ℂ) + s‖ ^ (1 - s.re) := fun s _ _ => by simp

private example :
    ((2 : ℝ) + 1) / (2 + 0) = 3 / 2 := by norm_num

end Cslib.ForMathlib.Complex
