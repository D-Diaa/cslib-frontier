/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.Analysis.Complex.BorelCaratheodoryBall
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Landau Local Logarithmic-Derivative Lemma via Blaschke Canonical Decomposition

This module proves Landau's local Borel–Carathéodory upper bound for `-Re(g' / g)` (keeping
explicit negative real-part terms `-m_z * Re(1 / (w - z))` from any finite collection `S` of
nearby zeros) and the companion norm upper bound `‖-g' / g‖` away from zeros, for any function
`g : ℂ → ℂ` analytic and bounded by `M` on the unit disk `Metric.ball 0 1` with `g 0 ≠ 0`.

Rather than constructing a global Hadamard factorization, the proof isolates a slightly smaller
zero-free circle `sphere 0 r₀` (`7 / 8 < r₀ < 15 / 16`), applies Mathlib's Blaschke
`MeromorphicOn.exists_ecanonicalDecomp` on `closedBall 0 r₀`, bounds inner zero counts and outer
Blaschke weights `r₀ ^ 2 - ‖z‖ ^ 2` via `ECanonicalDecomp.log_norm_eq` at the origin, and
controls the zero-free quotient `h` by `Complex.exists_continuousOn_eqOn_exp_comp`,
`Cslib.ForMathlib.Complex.borelCaratheodory_zero_closedBall`, and Cauchy's derivative estimate.

## Main results

* `Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_le_of_ball`:
  `(-deriv g w / g w).re ≤ 194 * Real.log (M / ‖g 0‖) -
    ∑ z ∈ S, (analyticOrderNatAt g z : ℝ) * ((w - z)⁻¹).re`
  for `w ∈ closedBall 0 (5 / 8)` with `g w ≠ 0`, when all zeros in `ball 0 (3 / 4)` satisfy
  `z.re < w.re`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.norm_neg_logDeriv_le_of_ball`:
  `‖-deriv g w / g w‖ ≤ 201 * Real.log (M / ‖g 0‖) / δ` when `0 < δ ≤ 1` and all zeros in
  `ball 0 (3 / 4)` stay at distance `≥ δ` from `w ∈ closedBall 0 (5 / 8)`.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.ForMathlib.NumberTheory.DirichletL

open _root_.Complex Finset Metric
open scoped BigOperators Topology ComplexConjugate

/-! ### Local divisor, Blaschke canonical factorization, and quotient bounds -/

section CanonicalLocal

private lemma analyticOn_order_ne_top {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (ball 0 1))
    (hg0 : g 0 ≠ 0) {z : ℂ} (hz : z ∈ ball 0 1) :
    analyticOrderAt g z ≠ ⊤ := by
  intro htop
  have hzero : Set.EqOn g 0 (ball 0 1) :=
    hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 1).isPreconnected hz
      (((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently)
  exact hg0 (hzero (mem_ball_self zero_lt_one))

private lemma meromorphicOrderAt_ball_eq {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (ball 0 1))
    (hg0 : g 0 ≠ 0) {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo 0 1) {z : ℂ} (hz : z ∈ closedBall 0 r₀) :
    meromorphicOrderAt g z = (analyticOrderNatAt g z : ℤ) := by
  have hz1 : z ∈ ball 0 1 := closedBall_subset_ball hr₀.2 hz
  have hga : AnalyticAt ℂ g z := hg_an z hz1
  have hnt : analyticOrderAt g z ≠ ⊤ := analyticOn_order_ne_top hg_an hg0 hz1
  rw [hga.meromorphicOrderAt_eq, ← ENat.natCast_toNat hnt]
  rfl

private lemma divisor_ball_eq_analyticOrderNatAt {g : ℂ → ℂ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo 0 1) {z : ℂ} (hz : z ∈ ball 0 r₀) :
    MeromorphicOn.divisor g (ball 0 r₀) z = (analyticOrderNatAt g z : ℤ) := by
  have hmer : MeromorphicOn g (ball 0 r₀) := fun w hw =>
    (hg_an w (ball_subset_ball hr₀.2.le hw)).meromorphicAt
  rw [hmer.divisor_apply hz,
    meromorphicOrderAt_ball_eq hg_an hg0 hr₀ (ball_subset_closedBall hz)]
  simp

private lemma analyticOrderNatAt_ne_zero_iff {g : ℂ → ℂ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0) {z : ℂ} (hz : z ∈ ball 0 1) :
    analyticOrderNatAt g z ≠ 0 ↔ g z = 0 := by
  have hga : AnalyticAt ℂ g z := hg_an z hz
  have hnt : analyticOrderAt g z ≠ ⊤ := analyticOn_order_ne_top hg_an hg0 hz
  have h1 : analyticOrderNatAt g z ≠ 0 ↔ analyticOrderAt g z ≠ 0 := by
    change (analyticOrderAt g z).toNat ≠ 0 ↔ analyticOrderAt g z ≠ 0
    simp [ENat.toNat_eq_zero, hnt]
  exact h1.trans (by rw [ne_eq, hga.analyticOrderAt_eq_zero, not_not])

private lemma mem_divisor_support_zero {g : ℂ → ℂ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo 0 1) {i : ℂ}
    (hi : i ∈ (MeromorphicOn.divisor g (ball 0 r₀)).support) :
    i ∈ ball (0 : ℂ) r₀ ∧ g i = 0 ∧ i ≠ 0 := by
  have hi_r₀ : i ∈ ball (0 : ℂ) r₀ := (MeromorphicOn.divisor g (ball 0 r₀)).supportWithinDomain hi
  have hne0 : analyticOrderNatAt g i ≠ 0 := by
    rwa [Function.mem_support, divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀ hi_r₀,
      Nat.cast_ne_zero] at hi
  have hgi0 : g i = 0 :=
    (analyticOrderNatAt_ne_zero_iff hg_an hg0 (ball_subset_ball hr₀.2.le hi_r₀)).mp hne0
  exact ⟨hi_r₀, hgi0, fun h0 => hg0 (h0 ▸ hgi0)⟩

private lemma exists_good_radius_ball {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0) :
    ∃ r₀ ∈ Set.Ioo (7 / 8 : ℝ) (15 / 16), ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0 := by
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) := hg_diff.analyticOnNhd isOpen_ball
  have hmer : MeromorphicOn g (closedBall (0 : ℂ) (31 / 32)) := fun z hz =>
    (hg_an z (closedBall_subset_ball (by norm_num) hz)).meromorphicAt
  have hfin_supp : (MeromorphicOn.divisor g (ball (0 : ℂ) (31 / 32))).support.Finite :=
    hmer.divisor_ball_support_finite
  let Z : Set ℂ := {z ∈ closedBall (0 : ℂ) (15 / 16) | g z = 0}
  have hZ_sub : Z ⊆ (MeromorphicOn.divisor g (ball (0 : ℂ) (31 / 32))).support := by
    intro z hz
    have hz_ball : z ∈ ball (0 : ℂ) (31 / 32) := closedBall_subset_ball (by norm_num) hz.1
    rw [Function.mem_support, divisor_ball_eq_analyticOrderNatAt hg_an hg0 (by norm_num) hz_ball,
      Nat.cast_ne_zero]
    exact (analyticOrderNatAt_ne_zero_iff hg_an hg0
      (ball_subset_ball (by norm_num) hz_ball)).mpr hz.2
  have hinf : (Set.Ioo (7 / 8 : ℝ) (15 / 16)).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨r₀, hr₀_mem, hr₀_not⟩ := (hinf.sdiff ((hfin_supp.subset hZ_sub).image norm)).nonempty
  refine ⟨r₀, hr₀_mem, fun z hz hgz => hr₀_not ⟨z, ⟨?_, hgz⟩, ?_⟩⟩
  · rw [mem_closedBall, dist_zero_right]
    rw [mem_sphere_zero_iff_norm] at hz
    linarith [hr₀_mem.2]
  · simpa [mem_sphere_zero_iff_norm] using hz

private lemma divisor_sphere_zero_of_ne_zero {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (ball 0 1))
    (hg0 : g 0 ≠ 0) {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hnozero : ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0) (i : ℂ) :
    MeromorphicOn.divisor g (sphere (0 : ℂ) r₀) i = 0 := by
  by_cases hi : i ∈ sphere (0 : ℂ) r₀
  · have hmer : MeromorphicOn g (sphere (0 : ℂ) r₀) := fun w hw =>
      (hg_an w (closedBall_subset_ball hr₀.2 (sphere_subset_closedBall hw))).meromorphicAt
    rw [hmer.divisor_apply hi,
      meromorphicOrderAt_ball_eq hg_an hg0 hr₀ (sphere_subset_closedBall hi)]
    have hord0 : analyticOrderNatAt g i = 0 := by
      by_contra hne
      exact hnozero i hi ((analyticOrderNatAt_ne_zero_iff hg_an hg0
        (closedBall_subset_ball hr₀.2 (sphere_subset_closedBall hi))).mp hne)
    simp [hord0]
  · by_contra h0
    exact hi ((MeromorphicOn.divisor g (sphere 0 r₀)).supportWithinDomain
      (Function.mem_support.mpr h0))

private lemma canonical_sphere_norm_le {g h : ℂ → ℂ} {r₀ M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0) (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hnozero : ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0) (hg_bd : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M)
    (D : Complex.ECanonicalDecomp g h r₀) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r₀) :
    ‖h w‖ ≤ M := by
  have hsph : ∀ z ∈ sphere (0 : ℂ) r₀, ‖h z‖ ≤ M := fun z hz => by
    have hgz_ne : g z ≠ 0 := hnozero z hz
    have hz_cb : z ∈ closedBall (0 : ℂ) r₀ := sphere_subset_closedBall hz
    have hgz_ord : meromorphicOrderAt g z = 0 := by
      rw [meromorphicOrderAt_ball_eq hg_an hg0 hr₀ hz_cb]
      have hord0 : analyticOrderNatAt g z = 0 := by
        by_contra hne
        exact hgz_ne ((analyticOrderNatAt_ne_zero_iff hg_an hg0
          (closedBall_subset_ball hr₀.2 hz_cb)).mp hne)
      simp [hord0]
    have hlog := D.log_norm_eq hz_cb hgz_ord hr₀.1
    have hcan : (∑ᶠ i, (MeromorphicOn.divisor g (ball 0 r₀) i : ℝ) *
        Real.log ‖Complex.canonicalFactor r₀ i z‖) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
      by_cases hi : i ∈ ball (0 : ℂ) r₀
      · rw [Complex.norm_canonicalFactor_eval_circle_eq_one hi hz, Real.log_one, mul_zero]
      · by_cases hi0 : MeromorphicOn.divisor g (ball 0 r₀) i = 0
        · simp [hi0]
        · exact absurd ((MeromorphicOn.divisor g (ball 0 r₀)).supportWithinDomain
            (Function.mem_support.mpr hi0)) hi
    have htrail : meromorphicTrailingCoeffAt g z = g z :=
      (hg_an z (closedBall_subset_ball hr₀.2 hz_cb)).meromorphicTrailingCoeffAt_of_ne_zero hgz_ne
    simp only [divisor_sphere_zero_of_ne_zero hg_an hg0 hr₀ hnozero, Int.cast_zero, zero_mul,
      finsum_zero, hcan, sub_zero, zero_add, htrail] at hlog
    have hnorm_eq : ‖h z‖ = ‖g z‖ :=
      Real.log_injOn_pos (norm_pos_iff.mpr (D.ne_zero z hz_cb)) (norm_pos_iff.mpr hgz_ne) hlog
    rw [hnorm_eq]
    exact hg_bd z (closedBall_subset_ball hr₀.2 hz_cb)
  have hdiff_on : DiffContOnCl ℂ h (ball 0 r₀) :=
    ⟨D.analyticOnNhd.differentiableOn.mono ball_subset_closedBall,
      D.analyticOnNhd.continuousOn.mono
        (closure_minimal ball_subset_closedBall isClosed_closedBall)⟩
  rw [← closure_ball (0 : ℂ) hr₀.1.ne'] at hw
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_on (fun z hz => ?_) hw
  rw [frontier_ball (0 : ℂ) hr₀.1.ne'] at hz
  exact hsph z hz

private lemma canonical_origin_sum_eq {g h : ℂ → ℂ} {r₀ : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0) (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hnozero : ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0) (D : Complex.ECanonicalDecomp g h r₀)
    (T : Finset ℂ) (hT : (T : Set ℂ) = (MeromorphicOn.divisor g (ball 0 r₀)).support) :
    (∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) =
        Real.log ‖h 0‖ - Real.log ‖g 0‖) ∧
      ‖g 0‖ ≤ ‖h 0‖ := by
  have h0_cb : (0 : ℂ) ∈ closedBall 0 r₀ := mem_closedBall_self hr₀.1.le
  have h0_ord : meromorphicOrderAt g 0 = 0 := by
    rw [meromorphicOrderAt_ball_eq hg_an hg0 hr₀ h0_cb]
    have hord0 : analyticOrderNatAt g 0 = 0 := by
      by_contra hne
      exact hg0 ((analyticOrderNatAt_ne_zero_iff hg_an hg0 (mem_ball_self zero_lt_one)).mp hne)
    simp [hord0]
  have hlog := D.log_norm_eq h0_cb h0_ord hr₀.1
  have htrail : meromorphicTrailingCoeffAt g 0 = g 0 :=
    (hg_an 0 (mem_ball_self zero_lt_one)).meromorphicTrailingCoeffAt_of_ne_zero hg0
  simp only [divisor_sphere_zero_of_ne_zero hg_an hg0 hr₀ hnozero, Int.cast_zero, zero_mul,
    finsum_zero, sub_zero, htrail] at hlog
  have hfin_eq : (∑ᶠ i, (MeromorphicOn.divisor g (ball 0 r₀) i : ℝ) *
      Real.log ‖Complex.canonicalFactor r₀ i 0‖) =
      ∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) := by
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun i hi => by
      by_contra hni
      by_cases hi0 : MeromorphicOn.divisor g (ball 0 r₀) i = 0
      · exact hi (by simp [hi0])
      · exact hni (by
          rw [hT]
          exact Function.mem_support.mpr hi0)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_sup : i ∈ (MeromorphicOn.divisor g (ball 0 r₀)).support := by
      rw [← hT]
      exact hi
    have hi_ball : i ∈ ball (0 : ℂ) r₀ :=
      (MeromorphicOn.divisor g (ball 0 r₀)).supportWithinDomain hi_sup
    have hi_ne0 : i ≠ 0 := by
      rintro rfl
      have hord0 : analyticOrderNatAt g 0 = 0 := by
        by_contra hne
        exact hg0 ((analyticOrderNatAt_ne_zero_iff hg_an hg0 (mem_ball_self zero_lt_one)).mp hne)
      rw [Function.mem_support, divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀ hi_ball,
        hord0] at hi_sup
      simp at hi_sup
    rw [divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀ hi_ball]
    congr 2
    rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_mul, norm_neg,
      Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀.1]
    field_simp [hr₀.1.ne', norm_ne_zero_iff.mpr hi_ne0]
  have hsum_eq : ∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) =
      Real.log ‖h 0‖ - Real.log ‖g 0‖ := by
    linarith [hfin_eq]
  have hsum_nn : 0 ≤ ∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hi_sup : i ∈ (MeromorphicOn.divisor g (ball 0 r₀)).support := by
      rw [← hT]
      exact hi
    have hi_ball : i ∈ ball (0 : ℂ) r₀ :=
      (MeromorphicOn.divisor g (ball 0 r₀)).supportWithinDomain hi_sup
    have hi_ne0 : i ≠ 0 := by
      rintro rfl
      have hord0 : analyticOrderNatAt g 0 = 0 := by
        by_contra hne
        exact hg0 ((analyticOrderNatAt_ne_zero_iff hg_an hg0 (mem_ball_self zero_lt_one)).mp hne)
      rw [Function.mem_support, divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀ hi_ball,
        hord0] at hi_sup
      simp at hi_sup
    have hi_lt : ‖i‖ < r₀ := by simpa [mem_ball_zero_iff] using hi_ball
    have hge1 : 1 ≤ r₀ / ‖i‖ := (one_le_div (norm_pos_iff.mpr hi_ne0)).mpr hi_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hge1)
  have hlog_le : Real.log ‖g 0‖ ≤ Real.log ‖h 0‖ := by linarith
  have hle : ‖g 0‖ ≤ ‖h 0‖ :=
    (Real.log_le_log_iff (norm_pos_iff.mpr hg0) (norm_pos_iff.mpr (D.ne_zero 0 h0_cb))).mp hlog_le
  exact ⟨hsum_eq, hle⟩

private lemma exists_canonical_on_good_radius {g : ℂ → ℂ} {M : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    (hg_bd : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M) :
    ∃ (r₀ : ℝ) (h : ℂ → ℂ) (_ : Complex.ECanonicalDecomp g h r₀) (T : Finset ℂ),
      r₀ ∈ Set.Ioo (7 / 8 : ℝ) (15 / 16) ∧
      (T : Set ℂ) = (MeromorphicOn.divisor g (ball 0 r₀)).support ∧
      (∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0) ∧
      (∀ w ∈ closedBall (0 : ℂ) r₀, ‖h w‖ ≤ M) ∧
      ‖g 0‖ ≤ ‖h 0‖ ∧
      ∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) ≤ Real.log (M / ‖g 0‖) := by
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) := hg_diff.analyticOnNhd isOpen_ball
  obtain ⟨r₀, hr₀_mem, hnozero⟩ := exists_good_radius_ball hg_diff hg0
  have hr₀_01 : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀_mem.1], by linarith [hr₀_mem.2]⟩
  have hmer : MeromorphicOn g (closedBall 0 r₀) := fun z hz =>
    (hg_an z (closedBall_subset_ball hr₀_01.2 hz)).meromorphicAt
  have hnt : ∀ u : closedBall (0 : ℂ) r₀, meromorphicOrderAt g u ≠ ⊤ := fun u => by
    rw [meromorphicOrderAt_ball_eq hg_an hg0 hr₀_01 u.property]
    exact WithTop.coe_ne_top
  obtain ⟨h, D⟩ := hmer.exists_ecanonicalDecomp hnt
  lift (MeromorphicOn.divisor g (ball 0 r₀)).support to Finset ℂ
    using D.meromorphicOn.divisor_ball_support_finite with T hT
  have hcb_bd : ∀ w ∈ closedBall (0 : ℂ) r₀, ‖h w‖ ≤ M := fun w hw =>
    canonical_sphere_norm_le hg_an hg0 hr₀_01 hnozero hg_bd D hw
  obtain ⟨hsum_eq, h0_ge⟩ := canonical_origin_sum_eq hg_an hg0 hr₀_01 hnozero D T hT
  have hM0 : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hg0) (hg_bd 0 (mem_ball_self zero_lt_one))
  have hh0_le : ‖h 0‖ ≤ M := hcb_bd 0 (mem_closedBall_self hr₀_01.1.le)
  have hh0_pos : 0 < ‖h 0‖ := norm_pos_iff.mpr (D.ne_zero 0 (mem_closedBall_self hr₀_01.1.le))
  have hlog_le : Real.log ‖h 0‖ - Real.log ‖g 0‖ ≤ Real.log (M / ‖g 0‖) := by
    rw [Real.log_div hM0.ne' (norm_ne_zero_iff.mpr hg0)]
    linarith [Real.log_le_log hh0_pos hh0_le]
  exact ⟨r₀, h, D, T, hr₀_mem, hT, hnozero, hcb_bd, h0_ge, hsum_eq ▸ hlog_le⟩

private lemma canonical_zero_sum_bounds {g : ℂ → ℂ} {r₀ L₀ : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    (hr₀ : r₀ ∈ Set.Ioo (7 / 8 : ℝ) (15 / 16))
    {T : Finset ℂ} (hT : (T : Set ℂ) = (MeromorphicOn.divisor g (ball 0 r₀)).support)
    (hsum : ∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) ≤ L₀) :
    (∑ i ∈ T.filter (fun z => ‖z‖ < 3 / 4), (analyticOrderNatAt g i : ℝ) ≤ 7 * L₀) ∧
      (∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖),
        (analyticOrderNatAt g i : ℝ) * (r₀ ^ 2 - ‖i‖ ^ 2) ≤ 2 * L₀) := by
  have hr₀_01 : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  have hterm_nn : ∀ i ∈ T, 0 ≤ (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) := fun i hi => by
    have hi_sup : i ∈ (MeromorphicOn.divisor g (ball 0 r₀)).support := by
      rw [← hT]
      exact hi
    have hi_ball : i ∈ ball (0 : ℂ) r₀ :=
      (MeromorphicOn.divisor g (ball 0 r₀)).supportWithinDomain hi_sup
    have hi_ne0 : i ≠ 0 := by
      rintro rfl
      have hord0 : analyticOrderNatAt g 0 = 0 := by
        by_contra hne
        exact hg0 ((analyticOrderNatAt_ne_zero_iff hg_an hg0 (mem_ball_self zero_lt_one)).mp hne)
      rw [Function.mem_support, divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀_01 hi_ball,
        hord0] at hi_sup
      simp at hi_sup
    have hi_lt : ‖i‖ < r₀ := by simpa [mem_ball_zero_iff] using hi_ball
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hi_ne0)).mpr hi_lt.le))
  have hlog76 : (1 / 7 : ℝ) ≤ Real.log (7 / 6) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 7)
    rw [Real.log_div (by norm_num) (by norm_num)] at h1 ⊢
    linarith
  have hin : ∑ i ∈ T.filter (fun z => ‖z‖ < 3 / 4), (analyticOrderNatAt g i : ℝ) ≤ 7 * L₀ := by
    have h1 : ∑ i ∈ T.filter (fun z => ‖z‖ < 3 / 4), (analyticOrderNatAt g i : ℝ) ≤
        7 * ∑ i ∈ T.filter (fun z => ‖z‖ < 3 / 4),
          (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_mem := Finset.mem_filter.mp hi
      have hi_sup : i ∈ (MeromorphicOn.divisor g (ball 0 r₀)).support := by
        rw [← hT]
        exact hi_mem.1
      have hi_ball : i ∈ ball (0 : ℂ) r₀ :=
        (MeromorphicOn.divisor g (ball 0 r₀)).supportWithinDomain hi_sup
      have hi_ne0 : i ≠ 0 := by
        rintro rfl
        have hord0 : analyticOrderNatAt g 0 = 0 := by
          by_contra hne
          exact hg0 ((analyticOrderNatAt_ne_zero_iff hg_an hg0 (mem_ball_self zero_lt_one)).mp hne)
        rw [Function.mem_support, divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀_01 hi_ball,
          hord0] at hi_sup
        simp at hi_sup
      have hge76 : (7 / 6 : ℝ) ≤ r₀ / ‖i‖ := by
        rw [le_div_iff₀ (norm_pos_iff.mpr hi_ne0)]
        nlinarith [hi_mem.2, hr₀.1]
      have hlog_ge : (1 / 7 : ℝ) ≤ Real.log (r₀ / ‖i‖) :=
        hlog76.trans (Real.log_le_log (by norm_num) hge76)
      have hm_nn : (0 : ℝ) ≤ (analyticOrderNatAt g i : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i hi _ => hterm_nn i hi).trans hsum) (by norm_num))
  have hout : ∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖),
      (analyticOrderNatAt g i : ℝ) * (r₀ ^ 2 - ‖i‖ ^ 2) ≤ 2 * L₀ := by
    have h1 : ∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖),
          (analyticOrderNatAt g i : ℝ) * (r₀ ^ 2 - ‖i‖ ^ 2) ≤
        2 * ∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖),
          (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_mem := Finset.mem_filter.mp hi
      have hi_sup : i ∈ (MeromorphicOn.divisor g (ball 0 r₀)).support := by
        rw [← hT]
        exact hi_mem.1
      have hi_ball : i ∈ ball (0 : ℂ) r₀ :=
        (MeromorphicOn.divisor g (ball 0 r₀)).supportWithinDomain hi_sup
      have hi_lt : ‖i‖ < r₀ := by simpa [mem_ball_zero_iff] using hi_ball
      have hi_pos : 0 < ‖i‖ := by linarith [hi_mem.2]
      have hsub := Real.log_le_sub_one_of_pos (div_pos hi_pos hr₀_01.1)
      rw [Real.log_div hi_pos.ne' hr₀_01.1.ne'] at hsub
      have hlog_div : Real.log (r₀ / ‖i‖) = Real.log r₀ - Real.log ‖i‖ :=
        Real.log_div hr₀_01.1.ne' hi_pos.ne'
      have h1_sub : 1 - ‖i‖ / r₀ ≤ Real.log (r₀ / ‖i‖) := by linarith
      have hr_sub : r₀ - ‖i‖ ≤ r₀ * Real.log (r₀ / ‖i‖) := by
        have := mul_le_mul_of_nonneg_left h1_sub hr₀_01.1.le
        rwa [mul_sub, mul_one, mul_div_cancel₀ _ hr₀_01.1.ne'] at this
      have hdiff_sq : r₀ ^ 2 - ‖i‖ ^ 2 ≤ 2 * Real.log (r₀ / ‖i‖) := by
        have hfac : r₀ ^ 2 - ‖i‖ ^ 2 = (r₀ + ‖i‖) * (r₀ - ‖i‖) := by ring
        have hadd2 : r₀ + ‖i‖ ≤ 2 := by linarith [hr₀.2]
        have hr0_1 : r₀ ≤ 1 := hr₀_01.2.le
        have hlog_nn : 0 ≤ Real.log (r₀ / ‖i‖) :=
          Real.log_nonneg ((one_le_div hi_pos).mpr hi_lt.le)
        calc r₀ ^ 2 - ‖i‖ ^ 2 = (r₀ + ‖i‖) * (r₀ - ‖i‖) := hfac
          _ ≤ 2 * (r₀ * Real.log (r₀ / ‖i‖)) :=
              mul_le_mul hadd2 hr_sub (sub_nonneg.mpr hi_lt.le) zero_le_two
          _ ≤ 2 * (1 * Real.log (r₀ / ‖i‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr0_1 hlog_nn) zero_le_two
          _ = 2 * Real.log (r₀ / ‖i‖) := by rw [one_mul]
      have hm_nn : (0 : ℝ) ≤ (analyticOrderNatAt g i : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i hi _ => hterm_nn i hi).trans hsum) zero_le_two)
  exact ⟨hin, hout⟩

private lemma norm_logDeriv_h_le {g h : ℂ → ℂ} {r₀ M : ℝ}
    (hg0 : g 0 ≠ 0) (hr₀ : r₀ ∈ Set.Ioo (7 / 8 : ℝ) (15 / 16))
    (hh_an : AnalyticOnNhd ℂ h (closedBall 0 r₀)) (hh_nz : ∀ w ∈ closedBall 0 r₀, h w ≠ 0)
    (hh_bd : ∀ w ∈ closedBall 0 r₀, ‖h w‖ ≤ M) (h0_ge : ‖g 0‖ ≤ ‖h 0‖)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (5 / 8)) :
    ‖deriv h w / h w‖ ≤ 96 * Real.log (M / ‖g 0‖) := by
  have hr₀_pos : 0 < r₀ := by linarith [hr₀.1]
  have h0_ball : (0 : ℂ) ∈ ball 0 r₀ := mem_ball_self hr₀_pos
  have hsc : IsSimplyConnected (ball (0 : ℂ) r₀) :=
    @SimplyConnectedSpace.ofContractible _ _
      ((convex_ball (0 : ℂ) r₀).contractibleSpace ⟨0, h0_ball⟩)
  let q : ℂ → ℂ := fun z => h z / h 0
  have hq_cont : ContinuousOn q (ball 0 r₀) :=
    (hh_an.continuousOn.mono ball_subset_closedBall).div_const (h 0)
  have hq_nz : (0 : ℂ) ∉ q '' ball 0 r₀ := by
    rintro ⟨z, hz, hqz⟩
    have hz_cb : z ∈ closedBall 0 r₀ := ball_subset_closedBall hz
    exact hh_nz z hz_cb (div_eq_zero_iff.mp hqz |>.resolve_right
      (hh_nz 0 (mem_closedBall_self hr₀_pos.le)))
  obtain ⟨L₀, hL₀_cont, hL₀_exp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hq_cont hq_nz
  let L : ℂ → ℂ := fun z => L₀ z - L₀ 0
  have hL0 : L 0 = 0 := sub_self _
  have hL_exp : ∀ z ∈ ball 0 r₀, Complex.exp (L z) = h z / h 0 := fun z hz => by
    have hz_eq : Complex.exp (L₀ z) = q z := hL₀_exp hz
    have h0_eq : Complex.exp (L₀ 0) = q 0 := hL₀_exp h0_ball
    dsimp [L]
    rw [Complex.exp_sub, hz_eq, h0_eq]
    simp [q, hh_nz 0 (mem_closedBall_self hr₀_pos.le)]
  have hL_deriv : ∀ z ∈ ball 0 r₀, HasDerivAt L (deriv h z / h z) z := fun z hz => by
    have hz_cb : z ∈ closedBall 0 r₀ := ball_subset_closedBall hz
    have hq_deriv : HasDerivAt q (deriv h z / h 0) z :=
      (hh_an z hz_cb).differentiableAt.hasDerivAt.div_const (h 0)
    have hexp_ne : Complex.exp (L z) ≠ 0 := Complex.exp_ne_zero _
    have hcomp : Complex.exp ∘ L =ᶠ[𝓝 z] q := by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu
      exact hL_exp u hu
    have hL_at := (Complex.hasDerivAt_exp (L z)).of_comp_left
      ((hL₀_cont.sub continuousOn_const).continuousAt (isOpen_ball.mem_nhds hz))
      hq_deriv hexp_ne hcomp
    refine hL_at.congr_deriv ?_
    rw [hL_exp z hz, div_div_div_cancel_right₀ (hh_nz 0 (mem_closedBall_self hr₀_pos.le))]
  have hL_diff : DifferentiableOn ℂ L (ball 0 r₀) := fun z hz =>
    (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hM0 : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hg0)
    (h0_ge.trans (hh_bd 0 (mem_closedBall_self hr₀_pos.le)))
  have hL_re : ∀ z ∈ ball 0 r₀, (L z).re ≤ Real.log (M / ‖g 0‖) := fun z hz => by
    have hnorm_exp : Real.exp (L z).re = ‖h z / h 0‖ := by
      rw [← Complex.norm_exp, hL_exp z hz]
    have hdiv_le : ‖h z / h 0‖ ≤ M / ‖g 0‖ := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) (hh_bd z (ball_subset_closedBall hz))
        (norm_pos_iff.mpr hg0) h0_ge
    rw [← Real.log_exp (L z).re]
    exact Real.log_le_log (Real.exp_pos _) (hnorm_exp ▸ hdiv_le)
  have hL_34 : ∀ z ∈ closedBall (0 : ℂ) (3 / 4), ‖L z‖ ≤ 12 * Real.log (M / ‖g 0‖) := fun z hz => by
    have hbc := Cslib.ForMathlib.Complex.borelCaratheodory_zero_closedBall hL_diff
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith [hr₀.1]) hL0 hL_re (by simpa using hz)
    have hlog_nn : 0 ≤ Real.log (M / ‖g 0‖) :=
      Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hg0)).mpr
        (h0_ge.trans (hh_bd 0 (mem_closedBall_self hr₀_pos.le))))
    have hden : (1 / 8 : ℝ) ≤ r₀ - 3 / 4 := by linarith [hr₀.1]
    calc ‖L z‖ ≤ 2 * Real.log (M / ‖g 0‖) * (3 / 4) / (r₀ - 3 / 4) := hbc
      _ ≤ 2 * Real.log (M / ‖g 0‖) * (3 / 4) / (1 / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 12 * Real.log (M / ‖g 0‖) := by ring
  have hw_ball : w ∈ ball (0 : ℂ) r₀ := by
    rw [mem_closedBall, dist_zero_right] at hw
    rw [mem_ball, dist_zero_right]
    linarith [hr₀.1]
  have hsub_cb : closedBall w (1 / 8) ⊆ closedBall (0 : ℂ) (3 / 4) := fun z hz => by
    rw [mem_closedBall, dist_zero_right] at hw ⊢
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 1 / 8 + 5 / 8 := add_le_add hz hw
      _ = 3 / 4 := by norm_num
  have hL_diff_w : DiffContOnCl ℂ L (ball w (1 / 8)) := by
    have hsub_open : closedBall w (1 / 8) ⊆ ball (0 : ℂ) r₀ :=
      hsub_cb.trans (closedBall_subset_ball (by linarith [hr₀.1]))
    exact ⟨hL_diff.mono (ball_subset_closedBall.trans hsub_open),
      hL_diff.continuousOn.mono
        ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans hsub_open)⟩
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
    hL_diff_w fun z hz => hL_34 z (hsub_cb (sphere_subset_closedBall hz))
  rw [(hL_deriv w hw_ball).deriv] at hcauchy
  exact hcauchy.trans_eq (by ring)

end CanonicalLocal

/-! ### Logarithmic-derivative decomposition and Blaschke bounds -/

section BlaschkeBounds

private lemma logDeriv_canonicalFactor_eq {r₀ : ℝ} (hr₀ : 0 < r₀) {i w : ℂ}
    (hi : i ∈ ball (0 : ℂ) r₀) (hw : w ∈ closedBall (0 : ℂ) r₀) (hwi : w ≠ i) :
    logDeriv (Complex.canonicalFactor r₀ i) w =
      -((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)) := by
  have hi_norm : ‖i‖ < r₀ := by simpa [mem_ball_zero_iff] using hi
  have hw_norm : ‖w‖ ≤ r₀ := by simpa [mem_closedBall_zero_iff] using hw
  have hnum_ne : (r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w ≠ 0 := by
    have hmul : ‖starRingEnd ℂ i * w‖ < r₀ ^ 2 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖i‖ * ‖w‖ ≤ ‖i‖ * r₀ := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
        _ < r₀ * r₀ := mul_lt_mul_of_pos_right hi_norm hr₀
        _ = r₀ ^ 2 := (sq r₀).symm
    intro h0
    have hnorm0 : ‖(r₀ : ℂ) ^ 2‖ = ‖starRingEnd ℂ i * w‖ :=
      congrArg norm (sub_eq_zero.mp h0)
    rw [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀] at hnorm0
    linarith
  have hden_ne : (r₀ : ℂ) * (w - i) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀.ne') (sub_ne_zero.mpr hwi)
  have hnum_d : HasDerivAt (fun z : ℂ => (r₀ : ℂ) ^ 2 - starRingEnd ℂ i * z)
      (-starRingEnd ℂ i) w := by
    simpa using ((hasDerivAt_id w).const_mul (starRingEnd ℂ i)).const_sub ((r₀ : ℂ) ^ 2)
  have hden_d : HasDerivAt (fun z : ℂ => (r₀ : ℂ) * (z - i)) (r₀ : ℂ) w := by
    simpa using ((hasDerivAt_id w).sub_const i).const_mul (r₀ : ℂ)
  rw [show Complex.canonicalFactor r₀ i =
      fun z : ℂ => ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * z) / ((r₀ : ℂ) * (z - i)) from
      funext (Complex.canonicalFactor_apply r₀ i),
    logDeriv_fun_div w hnum_ne hden_ne hnum_d.differentiableAt hden_d.differentiableAt,
    logDeriv_apply, logDeriv_apply, hnum_d.deriv, hden_d.deriv]
  have hr₀c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  field_simp [hnum_ne, sub_ne_zero.mpr hwi, hr₀c]
  ring

private lemma neg_logDeriv_eq_of_decomp {g h : ℂ → ℂ} {r₀ : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0) (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hnozero : ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0)
    (D : Complex.ECanonicalDecomp g h r₀) (T : Finset ℂ)
    (hT : (T : Set ℂ) = (MeromorphicOn.divisor g (ball 0 r₀)).support)
    {w : ℂ} (hw_ball : w ∈ ball (0 : ℂ) r₀) (hgw : g w ≠ 0) :
    -deriv g w / g w =
      -(∑ i ∈ T, (analyticOrderNatAt g i : ℂ) *
          ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))) -
        deriv h w / h w := by
  let B : ℂ → ℂ := fun z =>
    (∏ i ∈ T, (Complex.canonicalFactor r₀ i z) ^ (-(analyticOrderNatAt g i : ℤ))) * h z
  have hT_mem : ∀ i ∈ T, i ∈ ball (0 : ℂ) r₀ ∧ i ≠ w := fun i hi => by
    have hi_sup : i ∈ (MeromorphicOn.divisor g (ball 0 r₀)).support := by
      rw [← hT]
      exact hi
    obtain ⟨hi_ball, hgi0, _⟩ := mem_divisor_support_zero hg_an hg0 hr₀ hi_sup
    exact ⟨hi_ball, fun heq => hgw (heq ▸ hgi0)⟩
  have hcf_ne : ∀ i ∈ T, Complex.canonicalFactor r₀ i w ≠ 0 := fun i hi =>
    Complex.canonicalFactor_ne_zero (hT_mem i hi).1
      (ball_subset_closedBall hw_ball) (hT_mem i hi).2.symm
  have hcf_diff : ∀ i ∈ T, DifferentiableAt ℂ (Complex.canonicalFactor r₀ i) w := fun i hi =>
    (Complex.analyticOnNhd_canonicalFactor r₀ i w (hT_mem i hi).2.symm).differentiableAt
  have hprod_an : AnalyticAt ℂ (fun z =>
      ∏ i ∈ T, (Complex.canonicalFactor r₀ i z) ^ (-(analyticOrderNatAt g i : ℤ))) w :=
    Finset.analyticAt_fun_prod T fun i hi =>
      (Complex.analyticOnNhd_canonicalFactor r₀ i w (hT_mem i hi).2.symm).zpow (hcf_ne i hi)
  have hh_an : AnalyticAt ℂ h w := D.analyticOnNhd w (ball_subset_closedBall hw_ball)
  have hev_ne : g =ᶠ[𝓝[≠] w] B := by
    have hRHS :
        (((∏ᶠ u, (Complex.canonicalFactor r₀ u) ^ (-MeromorphicOn.divisor g (ball 0 r₀) u)) *
        Function.factorizedRational (MeromorphicOn.divisor g (sphere 0 r₀))) • h) = B := by
      ext y
      have hrat1 : Function.factorizedRational (MeromorphicOn.divisor g (sphere 0 r₀)) y = 1 := by
        have h0 : MeromorphicOn.divisor g (sphere 0 r₀) = 0 := by
          ext i
          exact divisor_sphere_zero_of_ne_zero hg_an hg0 hr₀ hnozero i
        simp [Function.factorizedRational, h0]
      have hsupp : Function.mulSupport (fun u =>
          (Complex.canonicalFactor r₀ u) ^ (-MeromorphicOn.divisor g (ball 0 r₀) u)) ⊆
          (T : Set ℂ) := fun u hu => by
        by_contra hnu
        have hu0 : MeromorphicOn.divisor g (ball 0 r₀) u = 0 := by
          by_contra hne
          exact hnu (hT ▸ Function.mem_support.mpr hne)
        exact hu (by simp [hu0])
      have hfinp :
          (∏ᶠ u, (Complex.canonicalFactor r₀ u) ^ (-MeromorphicOn.divisor g (ball 0 r₀) u)) y =
          ∏ i ∈ T, (Complex.canonicalFactor r₀ i y) ^ (-(analyticOrderNatAt g i : ℤ)) := by
        rw [finprod_apply (T.finite_toSet.subset hsupp),
          finprod_eq_prod_of_mulSupport_subset (s := T) _ fun u hu =>
            hsupp (fun h1 => hu (congrArg (fun φ => φ y) h1))]
        refine Finset.prod_congr rfl fun i hi => ?_
        change (Complex.canonicalFactor r₀ i y) ^ (-MeromorphicOn.divisor g (ball 0 r₀) i) = _
        rw [divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀ (hT_mem i hi).1]
      simp only [B, Pi.smul_apply', Pi.mul_apply, smul_eq_mul, hrat1, mul_one, hfinp]
    have hev_cod : g =ᶠ[Filter.codiscreteWithin (closedBall 0 r₀)] B := by
      simpa only [hRHS] using D.eventuallyEq
    have hmer := D.meromorphicOn w (ball_subset_closedBall hw_ball)
    exact hmer.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      (hprod_an.mul hh_an).meromorphicAt (ball_subset_closedBall hw_ball) (by
        rw [← closure_ball _ hr₀.1.ne']
        exact isOpen_ball.perfect_closure.preperfect) hev_cod
  have hg_cont : ContinuousAt g w :=
    (hg_an w (ball_subset_ball hr₀.2.le hw_ball)).continuousAt
  have hprod_diff := hprod_an.differentiableAt
  have hgw_eq : g w = B w :=
    tendsto_nhds_unique (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (((hprod_an.mul hh_an).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        hev_ne.symm)
  have hev_nhds : g =ᶠ[𝓝 w] B := by
    filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with y hy
    rcases eq_or_ne y w with rfl | hne
    · exact hgw_eq
    · exact hy hne
  have hprod_ne :
      (∏ i ∈ T, (Complex.canonicalFactor r₀ i w) ^ (-(analyticOrderNatAt g i : ℤ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hcf_ne i hi)
  have hlog : logDeriv g w =
      (∑ i ∈ T, (analyticOrderNatAt g i : ℂ) *
        ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))) +
        logDeriv h w := by
    rw [logDeriv_apply, hev_nhds.deriv_eq, hgw_eq, ← logDeriv_apply B,
      logDeriv_fun_mul w hprod_ne (D.ne_zero w (ball_subset_closedBall hw_ball)) hprod_diff
        hh_an.differentiableAt,
      logDeriv_fun_prod (s := T)
        (f := fun i z => (Complex.canonicalFactor r₀ i z) ^ (-(analyticOrderNatAt g i : ℤ)))
        (fun i hi => zpow_ne_zero _ (hcf_ne i hi))
        (fun i hi => (hcf_diff i hi).zpow (Or.inl (hcf_ne i hi)))]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [logDeriv_fun_zpow (hcf_diff i hi), Int.cast_neg, Int.cast_natCast,
      logDeriv_canonicalFactor_eq hr₀.1 (hT_mem i hi).1 (ball_subset_closedBall hw_ball)
        (hT_mem i hi).2.symm]
    ring
  rw [show -deriv g w / g w = -logDeriv g w by
      rw [logDeriv_apply]
      ring,
    hlog, logDeriv_apply h]
  ring

private lemma blaschke_inner_conj_norm_le {r₀ : ℝ} (hr₀ : 7 / 8 < r₀)
    {i w : ℂ} (hi : ‖i‖ < 3 / 4) (hw : ‖w‖ ≤ 5 / 8) :
    ‖starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)‖ ≤ 64 / 19 := by
  have hden_ge : (19 / 64 : ℝ) ≤ ‖(r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w‖ := by
    have h1 : (49 / 64 : ℝ) ≤ ‖(r₀ : ℂ) ^ 2‖ := by
      rw [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith
    have h2 : ‖starRingEnd ℂ i * w‖ ≤ 30 / 64 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg i, norm_nonneg w]
    linarith [norm_sub_norm_le ((r₀ : ℂ) ^ 2) (starRingEnd ℂ i * w)]
  rw [norm_div, Complex.norm_conj]
  calc ‖i‖ / ‖(r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w‖
      ≤ (3 / 4 : ℝ) / (19 / 64) :=
        div_le_div₀ (by norm_num) hi.le (by norm_num) hden_ge
    _ ≤ 64 / 19 := by norm_num

private lemma blaschke_outer_norm_le {r₀ : ℝ} (hr₀ : 7 / 8 < r₀) (hr₀_lt : r₀ < 15 / 16)
    {i w : ℂ} (hi_lo : 3 / 4 ≤ ‖i‖) (hi_hi : ‖i‖ < r₀) (hw : ‖w‖ ≤ 5 / 8) :
    ‖(w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)‖ ≤
      (256 / 7) * (r₀ ^ 2 - ‖i‖ ^ 2) := by
  have hwi_ge : (1 / 8 : ℝ) ≤ ‖w - i‖ := by
    have h1 : ‖i‖ - ‖w‖ ≤ ‖i - w‖ := norm_sub_norm_le i w
    rw [norm_sub_rev] at h1
    linarith
  have hden2_ge : (7 / 32 : ℝ) ≤ ‖(r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w‖ := by
    have h1 : ‖(r₀ : ℂ) ^ 2‖ = r₀ ^ 2 := by
      rw [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h2 : ‖starRingEnd ℂ i * w‖ ≤ r₀ * (5 / 8) := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hi_hi.le hw (norm_nonneg w) (by linarith)
    have h3 := norm_sub_norm_le ((r₀ : ℂ) ^ 2) (starRingEnd ℂ i * w)
    rw [h1] at h3
    nlinarith
  have hwi_ne : w - i ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hden2_ne : (r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hden2_ne' : (r₀ : ℂ) ^ 2 - w * starRingEnd ℂ i ≠ 0 := by rwa [mul_comm]
  have hid : (w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w) =
      ((r₀ ^ 2 - ‖i‖ ^ 2 : ℝ) : ℂ) / ((w - i) * ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)) := by
    have hconj : starRingEnd ℂ i * i = (‖i‖ : ℂ) ^ 2 := by
      rw [Complex.conj_mul']
    field_simp [hwi_ne, hden2_ne, hden2_ne']
    push_cast
    rw [← hconj]
    ring
  rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg i]) hi_hi.le))]
  have hprod_ge : (7 / 256 : ℝ) ≤ ‖w - i‖ * ‖(r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w‖ := by
    nlinarith
  calc (r₀ ^ 2 - ‖i‖ ^ 2) / (‖w - i‖ * ‖(r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w‖)
      ≤ (r₀ ^ 2 - ‖i‖ ^ 2) / (7 / 256) :=
        div_le_div_of_nonneg_left
          (sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg i]) hi_hi.le))
          (by norm_num) hprod_ge
    _ = (256 / 7) * (r₀ ^ 2 - ‖i‖ ^ 2) := by ring

private lemma blaschke_outer_sum_norm_le {g : ℂ → ℂ} {r₀ M : ℝ}
    (hr₀ : r₀ ∈ Set.Ioo (7 / 8 : ℝ) (15 / 16)) {T : Finset ℂ}
    (hT : (T : Set ℂ) = (MeromorphicOn.divisor g (ball 0 r₀)).support)
    (hout_bd : ∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖),
      (analyticOrderNatAt g i : ℝ) * (r₀ ^ 2 - ‖i‖ ^ 2) ≤ 2 * Real.log (M / ‖g 0‖))
    {w : ℂ} (hw_ball : w ∈ closedBall (0 : ℂ) (5 / 8)) (hL0 : 0 ≤ Real.log (M / ‖g 0‖)) :
    ‖∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖), (analyticOrderNatAt g i : ℂ) *
        ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))‖ ≤
      74 * Real.log (M / ‖g 0‖) := by
  calc ‖∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖), _‖
      ≤ ∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖), ‖(analyticOrderNatAt g i : ℂ) *
          ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖),
          (analyticOrderNatAt g i : ℝ) * ((256 / 7) * (r₀ ^ 2 - ‖i‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_mem := Finset.mem_filter.mp hi
        have hi_sup : i ∈ (MeromorphicOn.divisor g (ball 0 r₀)).support := by
          rw [← hT]
          exact hi_mem.1
        have hi_lt : ‖i‖ < r₀ := by
          simpa [mem_ball_zero_iff] using
            (MeromorphicOn.divisor g (ball 0 r₀)).supportWithinDomain hi_sup
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (blaschke_outer_norm_le hr₀.1 hr₀.2 hi_mem.2 hi_lt
          (by simpa [mem_closedBall_zero_iff] using hw_ball)) (Nat.cast_nonneg _)
    _ = (256 / 7) * ∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖),
          (analyticOrderNatAt g i : ℝ) * (r₀ ^ 2 - ‖i‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (256 / 7) * (2 * Real.log (M / ‖g 0‖)) := mul_le_mul_of_nonneg_left hout_bd (by norm_num)
    _ ≤ 74 * Real.log (M / ‖g 0‖) := by nlinarith

end BlaschkeBounds

/-! ### Public Landau local logarithmic-derivative theorems -/

/-- **Landau Local `-Re(g'/g)` Inequality**: if `g` is analytic and bounded by `M` on the open
unit disk `ball 0 1` with `g 0 ≠ 0`, `w ∈ closedBall 0 (5 / 8)` with `g w ≠ 0`, every zero `z` of
`g` in `ball 0 (3 / 4)` satisfies `z.re < w.re`, and `S` is any finite set of zeros of `g` in
`ball 0 (3 / 4)`, then
`(-deriv g w / g w).re ≤ 194 * Real.log (M / ‖g 0‖) -
  ∑ z ∈ S, (analyticOrderNatAt g z : ℝ) * ((w - z)⁻¹).re`. -/
theorem re_neg_logDeriv_le_of_ball {g : ℂ → ℂ} {M : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    (hg_bd : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M) {w : ℂ} (hw_ball : w ∈ closedBall (0 : ℂ) (5 / 8))
    (hgw : g w ≠ 0) (hw_re : ∀ z ∈ ball (0 : ℂ) (3 / 4), g z = 0 → z.re < w.re)
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ ball (0 : ℂ) (3 / 4) ∧ g z = 0) :
    (-deriv g w / g w).re ≤ 194 * Real.log (M / ‖g 0‖) -
      ∑ z ∈ S, (analyticOrderNatAt g z : ℝ) * ((w - z)⁻¹).re := by
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) := hg_diff.analyticOnNhd isOpen_ball
  obtain ⟨r₀, h, D, T, hr₀, hT, hnozero, hh_bd, h0_ge, hsum_le⟩ :=
    exists_canonical_on_good_radius hg_diff hg0 hg_bd
  have hr₀_01 : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  obtain ⟨hin_bd, hout_bd⟩ := canonical_zero_sum_bounds hg_an hg0 hr₀ hT hsum_le
  have hh_norm : ‖deriv h w / h w‖ ≤ 96 * Real.log (M / ‖g 0‖) :=
    norm_logDeriv_h_le hg0 hr₀ D.analyticOnNhd D.ne_zero hh_bd h0_ge hw_ball
  have hw_r₀ : w ∈ ball (0 : ℂ) r₀ := by
    rw [mem_closedBall, dist_zero_right] at hw_ball
    rw [mem_ball, dist_zero_right]
    linarith [hr₀.1]
  have hdec := neg_logDeriv_eq_of_decomp hg_an hg0 hr₀_01 hnozero D T hT hw_r₀ hgw
  rw [hdec, Complex.sub_re, Complex.neg_re, Complex.re_sum]
  set T_in : Finset ℂ := T.filter (fun z => ‖z‖ < 3 / 4)
  set T_out : Finset ℂ := T.filter (fun z => 3 / 4 ≤ ‖z‖)
  have hpart : T = T_in ∪ T_out := by
    ext z
    simp only [T_in, T_out, Finset.mem_union, Finset.mem_filter]
    rcases lt_or_ge ‖z‖ (3 / 4) with h | h <;> simp [h]
  have hdisj : Disjoint T_in T_out := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
  have hsum_split : ∑ i ∈ T, ((analyticOrderNatAt g i : ℂ) *
      ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))).re =
      ∑ i ∈ T_in, ((analyticOrderNatAt g i : ℝ) * ((w - i)⁻¹).re +
        (analyticOrderNatAt g i : ℝ) *
          (starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)).re) +
      ∑ i ∈ T_out, (analyticOrderNatAt g i : ℝ) *
        ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)).re := by
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_add, Complex.add_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have hS_sub : S ⊆ T_in := fun z hz => by
    obtain ⟨hz34, hgz0⟩ := hS z hz
    have hz_r₀ : z ∈ ball (0 : ℂ) r₀ := ball_subset_ball (by linarith [hr₀.1]) hz34
    have hsup : z ∈ (MeromorphicOn.divisor g (ball 0 r₀)).support := by
      rw [Function.mem_support, divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀_01 hz_r₀,
        Nat.cast_ne_zero]
      exact (analyticOrderNatAt_ne_zero_iff hg_an hg0
        (ball_subset_ball (by norm_num) hz34)).mpr hgz0
    refine Finset.mem_filter.mpr ⟨?_, by simpa [mem_ball_zero_iff] using hz34⟩
    rw [← Finset.mem_coe, hT]
    exact hsup
  have hpole_ge : ∑ z ∈ S, (analyticOrderNatAt g z : ℝ) * ((w - z)⁻¹).re ≤
      ∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) * ((w - i)⁻¹).re := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun i hi _ => ?_
    have hi_mem := Finset.mem_filter.mp hi
    have hi_34 : i ∈ ball (0 : ℂ) (3 / 4) := by simpa [mem_ball_zero_iff] using hi_mem.2
    obtain ⟨_, hgi0, _⟩ := mem_divisor_support_zero hg_an hg0 hr₀_01 (by
        rw [← hT]
        exact hi_mem.1)
    have hre_pos : 0 < ((w - i)⁻¹).re := by
      rw [Complex.inv_re, Complex.sub_re]
      have hre_lt := hw_re i hi_34 hgi0
      exact div_pos (sub_pos.mpr hre_lt)
        (Complex.normSq_pos.mpr
          (sub_ne_zero.mpr fun heq => hre_lt.ne (congrArg Complex.re heq).symm))
    exact mul_nonneg (Nat.cast_nonneg _) hre_pos.le
  have hL0 : 0 ≤ Real.log (M / ‖g 0‖) :=
    Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hg0)).mpr (hg_bd 0 (mem_ball_self zero_lt_one)))
  have hconj_bd : -(∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) *
        (starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)).re) ≤
      24 * Real.log (M / ‖g 0‖) := by
    calc -(∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) *
          (starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)).re)
        ≤ |∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) *
            (starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)).re| := neg_le_abs _
      _ ≤ ∑ i ∈ T_in, |(analyticOrderNatAt g i : ℝ) *
            (starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)).re| :=
              Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) * (64 / 19) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
            (blaschke_inner_conj_norm_le hr₀.1 (Finset.mem_filter.mp hi).2
              (by simpa [mem_closedBall_zero_iff] using hw_ball))) (Nat.cast_nonneg _)
      _ = (64 / 19) * ∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (64 / 19) * (7 * Real.log (M / ‖g 0‖)) :=
          mul_le_mul_of_nonneg_left hin_bd (by norm_num)
      _ ≤ 24 * Real.log (M / ‖g 0‖) := by nlinarith
  have hout_norm := blaschke_outer_sum_norm_le hr₀ hT hout_bd hw_ball hL0
  have hout_le : -(∑ i ∈ T_out, (analyticOrderNatAt g i : ℝ) *
        ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)).re) ≤
      74 * Real.log (M / ‖g 0‖) := by
    have hsum_re : ∑ i ∈ T_out, (analyticOrderNatAt g i : ℝ) *
        ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)).re =
        (∑ i ∈ T_out, (analyticOrderNatAt g i : ℂ) *
          ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [hsum_re]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hout_norm)
  have hh_re : -(deriv h w / h w).re ≤ 96 * Real.log (M / ‖g 0‖) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hh_norm)
  rw [hsum_split, Finset.sum_add_distrib]
  linarith

/-- **Landau Local `‖-g'/g‖` Bound**: if `g` is analytic and bounded by `M` on `ball 0 1` with
`g 0 ≠ 0`, `w ∈ closedBall 0 (5 / 8)`, and every zero `z` of `g` in `ball 0 (3 / 4)` satisfies
`δ ≤ ‖w - z‖` (`0 < δ ≤ 1`), then `‖-deriv g w / g w‖ ≤ 201 * Real.log (M / ‖g 0‖) / δ`. -/
theorem norm_neg_logDeriv_le_of_ball {g : ℂ → ℂ} {M δ : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    (hg_bd : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M) {w : ℂ} (hw_ball : w ∈ closedBall (0 : ℂ) (5 / 8))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hsep : ∀ z ∈ ball (0 : ℂ) (3 / 4), g z = 0 → δ ≤ ‖w - z‖) :
    ‖-deriv g w / g w‖ ≤ 201 * Real.log (M / ‖g 0‖) / δ := by
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) := hg_diff.analyticOnNhd isOpen_ball
  have hgw : g w ≠ 0 := fun h0 => by
    have hw34 : w ∈ ball (0 : ℂ) (3 / 4) := closedBall_subset_ball (by norm_num) hw_ball
    have hle := hsep w hw34 h0
    simp at hle
    linarith
  obtain ⟨r₀, h, D, T, hr₀, hT, hnozero, hh_bd, h0_ge, hsum_le⟩ :=
    exists_canonical_on_good_radius hg_diff hg0 hg_bd
  have hr₀_01 : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  obtain ⟨hin_bd, hout_bd⟩ := canonical_zero_sum_bounds hg_an hg0 hr₀ hT hsum_le
  have hh_norm : ‖deriv h w / h w‖ ≤ 96 * Real.log (M / ‖g 0‖) :=
    norm_logDeriv_h_le hg0 hr₀ D.analyticOnNhd D.ne_zero hh_bd h0_ge hw_ball
  have hw_r₀ : w ∈ ball (0 : ℂ) r₀ := by
    rw [mem_closedBall, dist_zero_right] at hw_ball
    rw [mem_ball, dist_zero_right]
    linarith [hr₀.1]
  have hdec := neg_logDeriv_eq_of_decomp hg_an hg0 hr₀_01 hnozero D T hT hw_r₀ hgw
  set T_in : Finset ℂ := T.filter (fun z => ‖z‖ < 3 / 4)
  set T_out : Finset ℂ := T.filter (fun z => 3 / 4 ≤ ‖z‖)
  have hpart : T = T_in ∪ T_out := by
    ext z
    simp only [T_in, T_out, Finset.mem_union, Finset.mem_filter]
    rcases lt_or_ge ‖z‖ (3 / 4) with h | h <;> simp [h]
  have hdisj : Disjoint T_in T_out := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
  have hL0 : 0 ≤ Real.log (M / ‖g 0‖) :=
    Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hg0)).mpr (hg_bd 0 (mem_ball_self zero_lt_one)))
  have hin_norm : ‖∑ i ∈ T_in, (analyticOrderNatAt g i : ℂ) *
      ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))‖ ≤
      (7 / δ + 24) * Real.log (M / ‖g 0‖) := by
    calc ‖∑ i ∈ T_in, _‖
        ≤ ∑ i ∈ T_in, ‖(analyticOrderNatAt g i : ℂ) *
            ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) * (δ⁻¹ + 64 / 19) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_mem := Finset.mem_filter.mp hi
          have hi_34 : i ∈ ball (0 : ℂ) (3 / 4) := by simpa [mem_ball_zero_iff] using hi_mem.2
          obtain ⟨_, hgi0, _⟩ :=
            mem_divisor_support_zero hg_an hg0 hr₀_01 (by
                rw [← hT]
                exact hi_mem.1)
          rw [norm_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (Nat.cast_nonneg _)
          rw [norm_inv]
          exact add_le_add ((inv_anti₀ hδ0 (hsep i hi_34 hgi0)).trans le_rfl)
            (blaschke_inner_conj_norm_le hr₀.1 hi_mem.2
              (by simpa [mem_closedBall_zero_iff] using hw_ball))
      _ = (δ⁻¹ + 64 / 19) * ∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (δ⁻¹ + 64 / 19) * (7 * Real.log (M / ‖g 0‖)) :=
          mul_le_mul_of_nonneg_left hin_bd (by positivity)
      _ ≤ (7 / δ + 24) * Real.log (M / ‖g 0‖) := by
          have hmul : (δ⁻¹ + 64 / 19) * 7 ≤ 7 / δ + 24 := by
            simp only [div_eq_mul_inv]
            linarith
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hmul hL0
  have hout_norm : ‖∑ i ∈ T_out, (analyticOrderNatAt g i : ℂ) *
      ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))‖ ≤
      74 * Real.log (M / ‖g 0‖) :=
    blaschke_outer_sum_norm_le hr₀ hT hout_bd hw_ball hL0
  set S_sum : ℂ := ∑ i ∈ T, (analyticOrderNatAt g i : ℂ) *
      ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))
  have hsum_bd : ‖S_sum‖ ≤ (7 / δ + 98) * Real.log (M / ‖g 0‖) := by
    change ‖∑ i ∈ T, _‖ ≤ _
    rw [hpart, Finset.sum_union hdisj]
    exact (norm_add_le _ _).trans (by linarith)
  have htotal : ‖-deriv g w / g w‖ ≤ (7 / δ + 194) * Real.log (M / ‖g 0‖) := by
    calc ‖-deriv g w / g w‖
        = ‖-S_sum - deriv h w / h w‖ := by rw [hdec]
      _ ≤ ‖-S_sum‖ + ‖deriv h w / h w‖ := norm_sub_le _ _
      _ = ‖S_sum‖ + ‖deriv h w / h w‖ := by rw [norm_neg]
      _ ≤ (7 / δ + 98) * Real.log (M / ‖g 0‖) + 96 * Real.log (M / ‖g 0‖) :=
          add_le_add hsum_bd hh_norm
      _ = (7 / δ + 194) * Real.log (M / ‖g 0‖) := by ring
  have h194 : 194 * Real.log (M / ‖g 0‖) ≤ 194 * Real.log (M / ‖g 0‖) / δ :=
    (le_div_iff₀ hδ0).mpr (mul_le_of_le_one_right (by positivity) hδ1)
  calc ‖-deriv g w / g w‖ ≤ 7 * Real.log (M / ‖g 0‖) / δ + 194 * Real.log (M / ‖g 0‖) := by
        linarith [show (7 / δ + 194) * Real.log (M / ‖g 0‖) =
          7 * Real.log (M / ‖g 0‖) / δ + 194 * Real.log (M / ‖g 0‖) by ring]
    _ ≤ 7 * Real.log (M / ‖g 0‖) / δ + 194 * Real.log (M / ‖g 0‖) / δ :=
        add_le_add le_rfl h194
    _ = 201 * Real.log (M / ‖g 0‖) / δ := by ring

/-! ### Non-vacuity check -/

private example :
    let g : ℂ → ℂ := fun z => z + 2
    (-deriv g 0 / g 0).re ≤ 194 * Real.log ((3 : ℝ) / ‖g 0‖) - 0 ∧
    ‖-deriv g 0 / g 0‖ ≤ 201 * Real.log ((3 : ℝ) / ‖g 0‖) / 1 := by
  intro g
  have hdiff : DifferentiableOn ℂ g (ball 0 1) := fun z _ =>
    (differentiableAt_id.add (differentiableAt_const (2 : ℂ))).differentiableWithinAt
  have hg0 : g 0 ≠ 0 := by simp [g]
  have hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 3 := fun z hz => by
    rw [mem_ball, dist_zero_right] at hz
    calc ‖z + 2‖ ≤ ‖z‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 2 := by
        norm_num
        linarith
      _ = 3 := by norm_num
  have hno0 : ∀ z ∈ ball (0 : ℂ) (3 / 4), g z ≠ 0 := fun z hz h0 => by
    rw [mem_ball, dist_zero_right] at hz
    have : ‖z‖ = 2 := by
      have : z = -2 := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
      norm_num
    linarith
  refine ⟨?_, ?_⟩
  · simpa using re_neg_logDeriv_le_of_ball hdiff hg0 hbd (mem_closedBall_self (by norm_num))
      hg0 (fun z hz h0 => False.elim (hno0 z hz h0)) ∅ (fun z hz => by simp at hz)
  · exact norm_neg_logDeriv_le_of_ball hdiff hg0 hbd (mem_closedBall_self (by norm_num))
      zero_lt_one le_rfl (fun z hz h0 => False.elim (hno0 z hz h0))

end Cslib.ForMathlib.NumberTheory.DirichletL
