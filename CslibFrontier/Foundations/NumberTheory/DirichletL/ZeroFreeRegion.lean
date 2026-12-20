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
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import CslibFrontier.Foundations.NumberTheory.DirichletL.LandauLogDeriv
import CslibFrontier.Foundations.NumberTheory.DirichletL.StripBounds
import CslibFrontier.Foundations.NumberTheory.DirichletL.TrigonometricPositivity
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Zero-Free Region for Dirichlet L-Functions and Landau Exceptional-Zero Uniqueness

This module combines the trigonometric positivity inequalities (`TrigonometricPositivity`),
strip convexity bounds (`StripBounds`), and Landau's local logarithmic-derivative lemma
(`LandauLogDeriv`) to establish:

* Explicit upper bounds for `-Re(L'/L(s, χ))` and `-Re(L'/L(s, 1))` just to the right of
  `Re(s) = 1`, retaining explicit negative terms from nearby zeros;
* Negativity of `riemannZeta σ` on `(0, 1)` from the Euler–Maclaurin continuation and the
  conjugate symmetry `LFunction χ (conj s) = conj (LFunction χ s)` for quadratic `χ`;
* An explicit zero-free region `σ ≥ 1 - (1 / 1500000) / log (N * (|t| + 2))` for `LFunction χ`
  (covering both `χ ≠ 1` when `χ ^ 2 ≠ 1 ∨ t ≠ 0` and trivial characters away from `s = 1`);
* **Landau's exceptional-zero uniqueness and simplicity theorem** across all characters modulo
  `N`, together with the **Landau–Page two-primitive-quadratic-characters theorem**;
* An explicit `O((log (N * (|t| + 2))) ^ 2)` upper bound for
  `‖-deriv (LFunction χ) s / LFunction χ s‖`
  in the half-width zero-free strip away from any real exceptional zero.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.ForMathlib.NumberTheory.DirichletL

open _root_.Complex DirichletCharacter Finset Metric
open scoped BigOperators Topology ComplexConjugate

/-! ### Elementary logarithmic helpers and right-of-1 `-Re(L'/L)` bounds -/

section RightOfOneBounds

private lemma two_le_mod_mul_add (N : ℕ) [NeZero N] (t : ℝ) :
    (2 : ℝ) ≤ (N : ℝ) * (|t| + 2) := by
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  nlinarith [abs_nonneg t]

private lemma half_le_log_mod_mul_add (N : ℕ) [NeZero N] (t : ℝ) :
    (1 / 2 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := by
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h2
  exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) (two_le_mod_mul_add N t))

private lemma log_two_add_le_two_mul (N : ℕ) [NeZero N] (t : ℝ) :
    Real.log ((N : ℝ) * (2 * |t| + 2)) ≤ 2 * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hX : (2 : ℝ) ≤ (N : ℝ) * (|t| + 2) := two_le_mod_mul_add N t
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (N : ℝ) * (2 * |t| + 2) ≤ ((N : ℝ) * (|t| + 2)) ^ 2 := by
    calc (N : ℝ) * (2 * |t| + 2)
        ≤ 2 * ((N : ℝ) * (|t| + 2)) := by nlinarith [abs_nonneg t]
      _ ≤ ((N : ℝ) * (|t| + 2)) * ((N : ℝ) * (|t| + 2)) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = ((N : ℝ) * (|t| + 2)) ^ 2 := by ring
  calc Real.log ((N : ℝ) * (2 * |t| + 2))
      ≤ Real.log (((N : ℝ) * (|t| + 2)) ^ 2) :=
        Real.log_le_log (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
          (by positivity)) h1
    _ = 2 * Real.log ((N : ℝ) * (|t| + 2)) := by
      rw [Real.log_pow]
      norm_num

private lemma analyticOrderNatAt_comp_add (f : ℂ → ℂ) (s₀ z : ℂ) :
    analyticOrderNatAt (fun u : ℂ => f (s₀ + u)) z = analyticOrderNatAt f (s₀ + z) := by
  have hg : AnalyticAt ℂ (fun u : ℂ => s₀ + u) z := analyticAt_const.add analyticAt_id
  have hg' : deriv (fun u : ℂ => s₀ + u) z ≠ 0 := by
    rw [show deriv (fun u : ℂ => s₀ + u) z = 1 from ((hasDerivAt_id z).const_add s₀).deriv]
    exact one_ne_zero
  have hord := analyticOrderAt_comp_of_deriv_ne_zero (f := f) hg hg'
  simp only [analyticOrderNatAt, Function.comp_def] at hord ⊢
  rw [hord]

private lemma deriv_comp_add (f : ℂ → ℂ) (s₀ w : ℂ) (hf : DifferentiableAt ℂ f (s₀ + w)) :
    deriv (fun u : ℂ => f (s₀ + u)) w = deriv f (s₀ + w) := by
  have hd : HasDerivAt (fun u : ℂ => f (s₀ + u)) (deriv f (s₀ + w) * 1) w :=
    hf.hasDerivAt.comp w ((hasDerivAt_id w).const_add s₀)
  simpa using hd.deriv

private lemma shifted_strip_norm_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (t : ℝ) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ‖LFunction χ ((3 / 2 : ℝ) + (t : ℂ) * I + u)‖ ≤
      41 * ((N : ℝ) * (|t| + 2)) ^ 2 := by
  set z : ℂ := (3 / 2 : ℝ) + (t : ℂ) * I + u
  have hu1 : ‖u‖ < 1 := by simpa [mem_ball_zero_iff] using hu
  have hre_abs : |u.re| < 1 := (Complex.abs_re_le_norm u).trans_lt hu1
  have him_abs : |u.im| < 1 := (Complex.abs_im_le_norm u).trans_lt hu1
  have hz_re_lo : (1 / 4 : ℝ) ≤ z.re := by
    have : z.re = 3 / 2 + u.re := by simp [z]
    linarith [(abs_lt.mp hre_abs).1]
  have hz_re_hi : z.re ≤ 5 / 2 := by
    have : z.re = 3 / 2 + u.re := by simp [z]
    linarith [(abs_lt.mp hre_abs).2]
  have hstrip := norm_LFunction_le_strip hχ hz_re_lo hz_re_hi
  have hNim : (|z.im| + 2) ≤ 3 / 2 * (|t| + 2) := by
    have hzim : z.im = t + u.im := by simp [z]
    have htri : |z.im| ≤ |t| + |u.im| := by
      rw [hzim]
      exact abs_add_le t u.im
    linarith [abs_nonneg t, (abs_lt.mp him_abs).2]
  have hX : (2 : ℝ) ≤ (N : ℝ) * (|t| + 2) := two_le_mod_mul_add N t
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hsqrtN : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg N, by nlinarith⟩
  have hbase_ge1 : (1 : ℝ) ≤ Real.sqrt N * (|z.im| + 2) := by
    have : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN1
    nlinarith [abs_nonneg z.im]
  have hpow_le : (Real.sqrt N * (|z.im| + 2)) ^ max (1 - z.re) 0 ≤
      3 / 2 * ((N : ℝ) * (|t| + 2)) := by
    have hexp_le : max (1 - z.re) 0 ≤ (1 : ℝ) := max_le (by linarith) zero_le_one
    calc (Real.sqrt N * (|z.im| + 2)) ^ max (1 - z.re) 0
        ≤ (Real.sqrt N * (|z.im| + 2)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
      _ = Real.sqrt N * (|z.im| + 2) := Real.rpow_one _
      _ ≤ N * (3 / 2 * (|t| + 2)) :=
          mul_le_mul hsqrtN hNim (by positivity) (Nat.cast_nonneg N)
      _ = 3 / 2 * ((N : ℝ) * (|t| + 2)) := by ring
  have hlog_le : Real.log ((N : ℝ) * (|z.im| + 2)) ≤ 3 / 2 * ((N : ℝ) * (|t| + 2)) := by
    have hpos : 0 < (N : ℝ) * (|z.im| + 2) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : (N : ℝ) * (|z.im| + 2) ≤ 3 / 2 * ((N : ℝ) * (|t| + 2)) := by
      calc (N : ℝ) * (|z.im| + 2) ≤ N * (3 / 2 * (|t| + 2)) :=
            mul_le_mul_of_nonneg_left hNim (Nat.cast_nonneg N)
        _ = 3 / 2 * ((N : ℝ) * (|t| + 2)) := by ring
    linarith
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) * (|z.im| + 2)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg z.im])
  calc ‖LFunction χ z‖
      ≤ 18 * (Real.sqrt N * (|z.im| + 2)) ^ max (1 - z.re) 0 *
          Real.log ((N : ℝ) * (|z.im| + 2)) := hstrip
    _ ≤ 18 * (3 / 2 * ((N : ℝ) * (|t| + 2))) * (3 / 2 * ((N : ℝ) * (|t| + 2))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hlog_le hlog_nn ?_
        positivity
    _ = (81 / 2) * ((N : ℝ) * (|t| + 2)) ^ 2 := by ring
    _ ≤ 41 * ((N : ℝ) * (|t| + 2)) ^ 2 := by nlinarith [sq_nonneg ((N : ℝ) * (|t| + 2))]

/-- **Right-of-1 `-Re(L'/L)` upper bound for nontrivial `χ`**: for `1 < σ ≤ 3 / 2`, `t : ℝ`,
and any finite set `S` of zeros of `LFunction χ` inside `ball ((3 / 2 : ℝ) + t * I) (3 / 4)`,
`(-deriv (LFunction χ) (σ + t * I) / LFunction χ (σ + t * I)).re` is at most
`1746 * log (N * (|t| + 2)) - ∑ ρ ∈ S, m_ρ * Re((σ + t * I - ρ)⁻¹)`. -/
theorem re_neg_logDeriv_LFunction_le_of_one_lt_re {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 3 / 2)
    (t : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ∈ ball ((3 / 2 : ℝ) + (t : ℂ) * I) (3 / 4) ∧ LFunction χ ρ = 0) :
    (-deriv (LFunction χ) ((σ : ℂ) + (t : ℂ) * I) /
        LFunction χ ((σ : ℂ) + (t : ℂ) * I)).re ≤
      1746 * Real.log ((N : ℝ) * (|t| + 2)) -
        ∑ ρ ∈ S, (analyticOrderNatAt (LFunction χ) ρ : ℝ) *
          (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
  set s₀ : ℂ := (3 / 2 : ℝ) + (t : ℂ) * I
  let g : ℂ → ℂ := fun u => LFunction χ (s₀ + u)
  set X : ℝ := (N : ℝ) * (|t| + 2)
  set M : ℝ := 41 * X ^ 2
  have hX : 2 ≤ X := two_le_mod_mul_add N t
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun u _ =>
    ((differentiableAt_LFunction χ (s₀ + u) (.inr hχ)).comp u
      ((hasDerivAt_id u).const_add s₀).differentiableAt).differentiableWithinAt
  have hg0_ge : (1 / 3 : ℝ) ≤ ‖g 0‖ := by
    simpa [g, s₀] using norm_LFunction_three_halves_ge χ t
  have hg0 : g 0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hg_bd : ∀ u ∈ ball (0 : ℂ) 1, ‖g u‖ ≤ M := fun u hu => shifted_strip_norm_le hχ t hu
  set w : ℂ := ((σ - 3 / 2 : ℝ) : ℂ)
  have hw_ball : w ∈ closedBall (0 : ℂ) (5 / 8) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hws : s₀ + w = (σ : ℂ) + (t : ℂ) * I := by
    simp only [s₀, w]
    push_cast
    ring
  have hgw : g w ≠ 0 := by
    rw [show g w = LFunction χ ((σ : ℂ) + (t : ℂ) * I) by simp [g, hws]]
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp [hσ1.le])
  have hw_re : ∀ u ∈ ball (0 : ℂ) (3 / 4), g u = 0 → u.re < w.re := fun u _ hgu => by
    have hsre : (s₀ + u).re < 1 := by
      by_contra hge
      exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (not_lt.mp hge) hgu
    have hre1 : (s₀ + u).re = 3 / 2 + u.re := by simp [s₀]
    have hre2 : w.re = σ - 3 / 2 := by simp [w]
    linarith
  set S' : Finset ℂ := S.image (fun ρ => ρ - s₀)
  have hS' : ∀ u ∈ S', u ∈ ball (0 : ℂ) (3 / 4) ∧ g u = 0 := fun u hu => by
    obtain ⟨ρ, hρS, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hρ_ball, hρ_0⟩ := hS ρ hρS
    refine ⟨?_, ?_⟩
    · simpa [mem_ball_zero_iff, dist_eq_norm] using hρ_ball
    · simpa [g] using hρ_0
  have hld := re_neg_logDeriv_le_of_ball hg_diff hg0 hg_bd hw_ball hgw hw_re S' hS'
  have hderiv : deriv g w = deriv (LFunction χ) ((σ : ℂ) + (t : ℂ) * I) := by
    rw [← hws]
    exact deriv_comp_add (LFunction χ) s₀ w
      (differentiableAt_LFunction χ (s₀ + w) (.inr hχ))
  have hsum_eq : ∑ u ∈ S', (analyticOrderNatAt g u : ℝ) * ((w - u)⁻¹).re =
      ∑ ρ ∈ S, (analyticOrderNatAt (LFunction χ) ρ : ℝ) *
        (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
    rw [Finset.sum_image (fun ρ₁ _ ρ₂ _ h => sub_left_inj.mp h)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [analyticOrderNatAt_comp_add (LFunction χ) s₀ (ρ - s₀), add_sub_cancel, ← hws]
    have : w - (ρ - s₀) = s₀ + w - ρ := by ring
    rw [this]
  have hlog_bd : Real.log (M / ‖g 0‖) ≤ 9 * Real.log X := by
    have hdiv : M / ‖g 0‖ ≤ X ^ 9 := by
      calc M / ‖g 0‖ ≤ (41 * X ^ 2) / (1 / 3) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hg0_ge
        _ = 123 * X ^ 2 := by ring
        _ ≤ 2 ^ 7 * X ^ 2 := by nlinarith [sq_nonneg X]
        _ ≤ X ^ 7 * X ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hX 7) (sq_nonneg X)
        _ = X ^ 9 := by ring
    calc Real.log (M / ‖g 0‖) ≤ Real.log (X ^ 9) :=
          Real.log_le_log (div_pos (by positivity) (norm_pos_iff.mpr hg0)) hdiv
      _ = 9 * Real.log X := by
        rw [Real.log_pow]
        norm_num
  rw [hderiv, show g w = LFunction χ ((σ : ℂ) + (t : ℂ) * I) by simp [g, hws], hsum_eq] at hld
  linarith

private lemma shifted_trivChar1_norm_le (N : ℕ) [NeZero N] (t : ℝ) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) :
    ‖LFunctionTrivChar₁ N ((3 / 2 : ℝ) + (t : ℂ) * I + u)‖ ≤
      7 * ((N : ℝ) * (|t| + 2)) ^ 2 := by
  set z : ℂ := (3 / 2 : ℝ) + (t : ℂ) * I + u
  have hu1 : ‖u‖ < 1 := by simpa [mem_ball_zero_iff] using hu
  have hre_abs : |u.re| < 1 := (Complex.abs_re_le_norm u).trans_lt hu1
  have him_abs : |u.im| < 1 := (Complex.abs_im_le_norm u).trans_lt hu1
  have hz_pos : (1 / 2 : ℝ) < z.re := by
    have : z.re = 3 / 2 + u.re := by simp [z]
    linarith [(abs_lt.mp hre_abs).1]
  have h1 := norm_LFunctionTrivChar₁_le_of_re_pos N (by linarith : 0 < z.re)
  have hz_norm : ‖z‖ ≤ |t| + 5 / 2 := by
    have hz_eq : z = ((3 / 2 : ℝ) : ℂ) + u + (t : ℂ) * I := by simp [z]; ring
    have h32 : ‖((3 / 2 : ℝ) : ℂ) + u‖ ≤ 3 / 2 + ‖u‖ := by
      refine (norm_add_le ((3 / 2 : ℝ) : ℂ) u).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    calc ‖z‖ ≤ ‖((3 / 2 : ℝ) : ℂ) + u‖ + ‖(t : ℂ) * I‖ := by
          rw [hz_eq]
          exact norm_add_le (((3 / 2 : ℝ) : ℂ) + u) ((t : ℂ) * I)
      _ ≤ (3 / 2 + ‖u‖) + |t| := add_le_add h32 (by simp [Complex.norm_real])
      _ ≤ |t| + 5 / 2 := by linarith
  have hz1_norm : ‖z - 1‖ ≤ |t| + 3 / 2 := by
    have hz1_eq : z - 1 = ((1 / 2 : ℝ) : ℂ) + u + (t : ℂ) * I := by simp [z]; ring
    have h12 : ‖((1 / 2 : ℝ) : ℂ) + u‖ ≤ 1 / 2 + ‖u‖ := by
      refine (norm_add_le ((1 / 2 : ℝ) : ℂ) u).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    calc ‖z - 1‖ ≤ ‖((1 / 2 : ℝ) : ℂ) + u‖ + ‖(t : ℂ) * I‖ := by
          rw [hz1_eq]
          exact norm_add_le (((1 / 2 : ℝ) : ℂ) + u) ((t : ℂ) * I)
      _ ≤ (1 / 2 + ‖u‖) + |t| := add_le_add h12 (by simp [Complex.norm_real])
      _ ≤ |t| + 3 / 2 := by linarith
  have hdiv : ‖z‖ / z.re ≤ 2 * |t| + 5 := by
    calc ‖z‖ / z.re ≤ (|t| + 5 / 2) / (1 / 2) :=
          div_le_div₀ (by positivity) hz_norm (by norm_num) hz_pos.le
      _ = 2 * |t| + 5 := by ring
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hbr : 1 + ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ 7 * (|t| + 2) ^ 2 := by
    have hmul : ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ (|t| + 3 / 2) * (1 + (2 * |t| + 5)) :=
      mul_le_mul hz1_norm (by linarith) (by positivity) (by positivity)
    nlinarith [abs_nonneg t]
  calc ‖LFunctionTrivChar₁ N z‖
      ≤ N * (1 + ‖z - 1‖ * (1 + ‖z‖ / z.re)) := h1
    _ ≤ (N : ℝ) * (7 * (|t| + 2) ^ 2) := mul_le_mul_of_nonneg_left hbr (Nat.cast_nonneg N)
    _ ≤ (N : ℝ) * ((N : ℝ) * (7 * (|t| + 2) ^ 2)) := by
        calc (N : ℝ) * (7 * (|t| + 2) ^ 2)
            = 1 * ((N : ℝ) * (7 * (|t| + 2) ^ 2)) := (one_mul _).symm
          _ ≤ (N : ℝ) * ((N : ℝ) * (7 * (|t| + 2) ^ 2)) :=
              mul_le_mul_of_nonneg_right hN1 (by positivity)
    _ = 7 * ((N : ℝ) * (|t| + 2)) ^ 2 := by ring

/-- **Right-of-1 `-Re(LFunctionTrivChar₁'/LFunctionTrivChar₁)` bound**: for `1 < σ ≤ 3 / 2`,
`t : ℝ`, and any finite set `S` of zeros of `LFunctionTrivChar₁ N` inside
`ball ((3 / 2 : ℝ) + t * I) (3 / 4)`, `-Re(deriv/val)` at `σ + t * I` is at most
`1552 * log (N * (|t| + 2)) - ∑ ...`. -/
theorem re_neg_logDeriv_LFunctionTrivChar₁_le_of_one_lt_re (N : ℕ) [NeZero N]
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 3 / 2) (t : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ∈ ball ((3 / 2 : ℝ) + (t : ℂ) * I) (3 / 4) ∧
      LFunctionTrivChar₁ N ρ = 0) :
    (-deriv (LFunctionTrivChar₁ N) ((σ : ℂ) + (t : ℂ) * I) /
        LFunctionTrivChar₁ N ((σ : ℂ) + (t : ℂ) * I)).re ≤
      1552 * Real.log ((N : ℝ) * (|t| + 2)) -
        ∑ ρ ∈ S, (analyticOrderNatAt (LFunctionTrivChar₁ N) ρ : ℝ) *
          (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
  set s₀ : ℂ := (3 / 2 : ℝ) + (t : ℂ) * I
  let g : ℂ → ℂ := fun u => LFunctionTrivChar₁ N (s₀ + u)
  set X : ℝ := (N : ℝ) * (|t| + 2)
  set M : ℝ := 7 * X ^ 2
  have hX : 2 ≤ X := two_le_mod_mul_add N t
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun u _ =>
    ((differentiable_LFunctionTrivChar₁ N (s₀ + u)).comp u
      ((hasDerivAt_id u).const_add s₀).differentiableAt).differentiableWithinAt
  have hg0_ge : (1 / 6 : ℝ) ≤ ‖g 0‖ := by
    simpa [g, s₀] using norm_LFunctionTrivChar₁_three_halves_ge N t
  have hg0 : g 0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hg_bd : ∀ u ∈ ball (0 : ℂ) 1, ‖g u‖ ≤ M := fun u hu => shifted_trivChar1_norm_le N t hu
  have hnz_re1 : ∀ z : ℂ, 1 ≤ z.re → LFunctionTrivChar₁ N z ≠ 0 := fun z hz => by
    rcases eq_or_ne z 1 with rfl | hz1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1) (LFunction_ne_zero_of_one_le_re 1 (.inr hz1) hz)
  set w : ℂ := ((σ - 3 / 2 : ℝ) : ℂ)
  have hw_ball : w ∈ closedBall (0 : ℂ) (5 / 8) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hws : s₀ + w = (σ : ℂ) + (t : ℂ) * I := by
    simp only [s₀, w]
    push_cast
    ring
  have hgw : g w ≠ 0 := by
    rw [show g w = LFunctionTrivChar₁ N ((σ : ℂ) + (t : ℂ) * I) by simp [g, hws]]
    exact hnz_re1 _ (by simp [hσ1.le])
  have hw_re : ∀ u ∈ ball (0 : ℂ) (3 / 4), g u = 0 → u.re < w.re := fun u _ hgu => by
    have hsre : (s₀ + u).re < 1 := by
      by_contra hge
      exact hnz_re1 _ (not_lt.mp hge) hgu
    have hre1 : (s₀ + u).re = 3 / 2 + u.re := by simp [s₀]
    have hre2 : w.re = σ - 3 / 2 := by simp [w]
    linarith
  set S' : Finset ℂ := S.image (fun ρ => ρ - s₀)
  have hS' : ∀ u ∈ S', u ∈ ball (0 : ℂ) (3 / 4) ∧ g u = 0 := fun u hu => by
    obtain ⟨ρ, hρS, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hρ_ball, hρ_0⟩ := hS ρ hρS
    exact ⟨by simpa [mem_ball_zero_iff, dist_eq_norm] using hρ_ball, by simpa [g] using hρ_0⟩
  have hld := re_neg_logDeriv_le_of_ball hg_diff hg0 hg_bd hw_ball hgw hw_re S' hS'
  have hderiv : deriv g w = deriv (LFunctionTrivChar₁ N) ((σ : ℂ) + (t : ℂ) * I) := by
    rw [← hws]
    exact deriv_comp_add (LFunctionTrivChar₁ N) s₀ w (differentiable_LFunctionTrivChar₁ N _)
  have hsum_eq : ∑ u ∈ S', (analyticOrderNatAt g u : ℝ) * ((w - u)⁻¹).re =
      ∑ ρ ∈ S, (analyticOrderNatAt (LFunctionTrivChar₁ N) ρ : ℝ) *
        (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
    rw [Finset.sum_image (fun ρ₁ _ ρ₂ _ h => sub_left_inj.mp h)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [analyticOrderNatAt_comp_add (LFunctionTrivChar₁ N) s₀ (ρ - s₀), add_sub_cancel, ← hws]
    have : w - (ρ - s₀) = s₀ + w - ρ := by ring
    rw [this]
  have hlog_bd : Real.log (M / ‖g 0‖) ≤ 8 * Real.log X := by
    have hdiv : M / ‖g 0‖ ≤ X ^ 8 := by
      calc M / ‖g 0‖ ≤ (7 * X ^ 2) / (1 / 6) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hg0_ge
        _ = 42 * X ^ 2 := by ring
        _ ≤ 2 ^ 6 * X ^ 2 := by nlinarith [sq_nonneg X]
        _ ≤ X ^ 6 * X ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hX 6) (sq_nonneg X)
        _ = X ^ 8 := by ring
    calc Real.log (M / ‖g 0‖) ≤ Real.log (X ^ 8) :=
          Real.log_le_log (div_pos (by positivity) (norm_pos_iff.mpr hg0)) hdiv
      _ = 8 * Real.log X := by
        rw [Real.log_pow]
        norm_num
  rw [hderiv, show g w = LFunctionTrivChar₁ N ((σ : ℂ) + (t : ℂ) * I) by simp [g, hws],
    hsum_eq] at hld
  linarith

/-- **Right-of-1 `-Re(L'/L(s, 1))` bound**: for `1 < σ ≤ 3 / 2` and `t : ℝ`,
`(-deriv (LFunction 1) (σ + t * I) / LFunction 1 (σ + t * I)).re ≤
Re((σ - 1 + t * I)⁻¹) + 1552 * log (N * (|t| + 2))`. -/
theorem re_neg_logDeriv_LFunction_triv_le_of_one_lt_re (N : ℕ) [NeZero N]
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 3 / 2) (t : ℝ) :
    (-deriv (LFunction (1 : DirichletCharacter ℂ N)) ((σ : ℂ) + (t : ℂ) * I) /
        LFunction (1 : DirichletCharacter ℂ N) ((σ : ℂ) + (t : ℂ) * I)).re ≤
      (((σ - 1 : ℝ) + (t : ℂ) * I)⁻¹).re + 1552 * Real.log ((N : ℝ) * (|t| + 2)) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : 1 < s.re := by simp [s, hσ1]
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re (by simpa using hs_re.ne')
  have hnz : LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 :=
    LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs_re.le
  have htriv1_nz : LFunctionTrivChar₁ N s ≠ 0 := by
    rw [LFunctionTrivChar₁, Function.update_of_ne hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) hnz
  have hrel : -deriv (LFunction (1 : DirichletCharacter ℂ N)) s /
        LFunction (1 : DirichletCharacter ℂ N) s =
      (s - 1)⁻¹ + (-deriv (LFunctionTrivChar₁ N) s / LFunctionTrivChar₁ N s) := by
    rw [deriv_LFunctionTrivChar₁_apply_of_ne_one N hs1, LFunctionTrivChar₁,
      Function.update_of_ne hs1]
    change _ = (s - 1)⁻¹ + -((s - 1) * deriv (LFunction (1 : DirichletCharacter ℂ N)) s +
      LFunction (1 : DirichletCharacter ℂ N) s) /
      ((s - 1) * LFunction (1 : DirichletCharacter ℂ N) s)
    field_simp [sub_ne_zero.mpr hs1, hnz]
    ring
  have hbd := re_neg_logDeriv_LFunctionTrivChar₁_le_of_one_lt_re N hσ1 hσ2 t ∅
    (fun ρ hρ => by simp at hρ)
  simp only [Finset.sum_empty, sub_zero] at hbd
  rw [hrel, Complex.add_re]
  have hsub : s - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I := by
    simp only [s]
    push_cast
    ring
  rw [hsub]
  linarith

/-- **Modulus-independent real-axis bound for `-L'/L(σ, 1)`**: for all `N ≥ 1` and
`1 < σ ≤ 3 / 2`, `(-deriv (LFunction 1) σ / LFunction 1 σ).re ≤ (σ - 1)⁻¹ + 1552 * Real.log 2`. -/
theorem re_neg_logDeriv_LFunction_triv_real_le (N : ℕ) [NeZero N]
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 3 / 2) :
    (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
        LFunction (1 : DirichletCharacter ℂ N) σ).re ≤
      (σ - 1)⁻¹ + 1552 * Real.log 2 := by
  have hcomp := re_neg_logDeriv_LFunction_triv_le_riemannZeta N hσ1
  have hmod1 := re_neg_logDeriv_LFunction_triv_le_of_one_lt_re 1 hσ1 hσ2 0
  rw [DirichletCharacter.LFunction_modOne_eq] at hmod1
  have h2 : (0 : ℝ) + 2 = 2 := by norm_num
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, Nat.cast_one, one_mul, h2,
    ← Complex.ofReal_inv, Complex.ofReal_re] at hmod1
  exact hcomp.trans hmod1

end RightOfOneBounds

/-! ### Negativity of `ζ(σ)` on `(0, 1)` and conjugate symmetry of quadratic `L(s, χ)` -/

section RealNegAndConjSymm

/-- **`riemannZeta σ` has strictly negative real part on `(0, 1)`**, proved via the
first-order Euler–Maclaurin representation. -/
theorem riemannZeta_re_neg_of_mem_Ioo_zero_one {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta σ).re < 0 := by
  have hne1 : (σ : ℂ) ≠ 1 := ne_of_apply_ne Complex.re (by simpa using h1.ne)
  have hem := hurwitzZeta_eq_eulerMaclaurin (a := 1) (by norm_num) (by simpa using h0) hne1
  have hu1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
  rw [hu1, HurwitzZeta.hurwitzZeta_zero] at hem
  have hcongr : ∫ u in Set.Ioi (0 : ℝ),
      ((Int.fract u : ℝ) : ℂ) * ((u + 1 : ℝ) : ℂ) ^ (-(σ : ℂ) - 1) =
      ∫ u in Set.Ioi (0 : ℝ), ((Int.fract u * (u + 1) ^ (-σ - 1) : ℝ) : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u + 1 := by linarith [Set.mem_Ioi.mp hu]
    have hcp : ((u + 1 : ℝ) : ℂ) ^ (-(σ : ℂ) - 1) = (((u + 1) ^ (-σ - 1) : ℝ) : ℂ) := by
      rw [show -(σ : ℂ) - 1 = ((-σ - 1 : ℝ) : ℂ) by
          push_cast
          ring,
        ← Complex.ofReal_cpow hu0.le]
    rw [hcp, ← Complex.ofReal_mul]
  have hint_eq : ∫ u in Set.Ioi (0 : ℝ),
      ((Int.fract u : ℝ) : ℂ) * ((u + 1 : ℝ) : ℂ) ^ (-(σ : ℂ) - 1) =
      ((∫ u in Set.Ioi (0 : ℝ), Int.fract u * (u + 1) ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [hcongr]
    simpa using integral_ofReal (𝕜 := ℂ)
      (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun u => Int.fract u * (u + 1) ^ (-σ - 1))
  simp only [Complex.ofReal_one] at hem
  rw [hem, Complex.sub_re, Complex.add_re]
  have hI_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), Int.fract u * (u + 1) ^ (-σ - 1) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (Int.fract_nonneg u) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _)
  have hI_re : (σ * ∫ u in Set.Ioi (0 : ℝ),
      ((Int.fract u : ℝ) : ℂ) * ((u + 1 : ℝ) : ℂ) ^ (-(σ : ℂ) - 1)).re =
      σ * ∫ u in Set.Ioi (0 : ℝ), Int.fract u * (u + 1) ^ (-σ - 1) := by
    rw [hint_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hterm : ((1 : ℂ) ^ (-(σ : ℂ))).re + ((1 : ℂ) ^ (1 - (σ : ℂ)) / ((σ : ℂ) - 1)).re =
      σ / (σ - 1) := by
    have hpow1 : (1 : ℂ) ^ (-(σ : ℂ)) = 1 := Complex.one_cpow _
    have hpow2 : (1 : ℂ) ^ (1 - (σ : ℂ)) = 1 := Complex.one_cpow _
    rw [hpow1, hpow2, Complex.one_re,
      show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by
        push_cast
        ring,
      one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
    field_simp [sub_ne_zero.mpr h1.ne]
    ring
  have hneg : σ / (σ - 1) < 0 := div_neg_of_pos_of_neg h0 (sub_neg.mpr h1)
  have hmain : ((1 : ℂ) ^ (-(σ : ℂ))).re + ((1 : ℂ) ^ (1 - (σ : ℂ)) / ((σ : ℂ) - 1)).re -
      ((σ : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
        ((Int.fract u : ℝ) : ℂ) * ((u + 1 : ℝ) : ℂ) ^ (-(σ : ℂ) - 1)).re =
      σ / (σ - 1) - σ * ∫ u in Set.Ioi (0 : ℝ), Int.fract u * (u + 1) ^ (-σ - 1) := by
    linarith [hterm, hI_re]
  nlinarith [mul_nonneg h0.le hI_nn]

private lemma quad_char_conj {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ2 : χ ^ 2 = 1) (n : ℕ) :
    starRingEnd ℂ (χ n) = χ n := by
  by_cases hu : IsUnit (n : ZMod N)
  · have hsq : χ (n : ZMod N) ^ 2 = 1 := by
      have : (χ ^ 2) (n : ZMod N) = 1 := by
        rw [hχ2]
        exact MulChar.one_apply hu
      simpa [MulChar.pow_apply' χ two_ne_zero] using this
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · simp [h1]
    · simp [h1]
  · simp [χ.map_nonunit hu]

/-- **Schwarz reflection / conjugate symmetry for real quadratic characters**:
if `χ ≠ 1` and `χ ^ 2 = 1`, then `LFunction χ (starRingEnd ℂ s) = starRingEnd ℂ (LFunction χ s)`. -/
theorem LFunction_conj_eq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) (s : ℂ) :
    LFunction χ (starRingEnd ℂ s) = starRingEnd ℂ (LFunction χ s) := by
  let g : ℂ → ℂ := fun z => starRingEnd ℂ (LFunction χ (starRingEnd ℂ z))
  have hf_diff : Differentiable ℂ (LFunction χ) := fun z =>
    differentiableAt_LFunction χ z (.inr hχ)
  have hg_diff : Differentiable ℂ g := fun z => by
    simpa only [Function.comp_def, Complex.conj_conj] using (hf_diff (starRingEnd ℂ z)).conj_conj
  have heq_half : ∀ z : ℂ, 1 < z.re → LFunction χ z = g z := fun z hz => by
    have hz' : 1 < (starRingEnd ℂ z).re := by simpa using hz
    dsimp only [g]
    rw [LFunction_eq_LSeries χ hz, LSeries, LFunction_eq_LSeries χ hz', LSeries,
      Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, map_div₀, quad_char_conj hχ2 n]
      congr 1
      have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have harg : (n : ℂ).arg ≠ Real.pi := by
        rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hpos.le]
        exact Real.pi_ne_zero.symm
      have hconj_pow := Complex.conj_cpow (n : ℂ) z harg
      rw [← Complex.ofReal_natCast, Complex.conj_ofReal, Complex.ofReal_natCast] at hconj_pow
      exact hconj_pow
  have hev : LFunction χ =ᶠ[𝓝 (2 : ℂ)] g := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact heq_half z hz
  have hall := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hf_diff.differentiableOn.analyticOnNhd isOpen_univ)
    (hg_diff.differentiableOn.analyticOnNhd isOpen_univ)
    convex_univ.isPreconnected (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ (starRingEnd ℂ s))
  calc LFunction χ (starRingEnd ℂ s) = g (starRingEnd ℂ s) := hall
    _ = starRingEnd ℂ (LFunction χ s) := by simp [g]

end RealNegAndConjSymm

/-! ### Explicit zero-free region for `L(s, χ)` -/

section ZeroFree

private lemma re_inv_add_real_imag_ge {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ a / 2) :
    (4 / 5 : ℝ) / a ≤ (((a : ℂ) + (t : ℂ) * I)⁻¹).re := by
  have hre : (((a : ℂ) + (t : ℂ) * I)⁻¹).re = a / (a ^ 2 + t ^ 2) := by
    rw [Complex.inv_re]
    simp [Complex.normSq_apply]
    ring
  rw [hre]
  have htsq : t ^ 2 ≤ a ^ 2 / 4 := by nlinarith [abs_nonneg t, sq_abs t]
  have hden_pos : 0 < a ^ 2 + t ^ 2 := by positivity
  calc (4 / 5 : ℝ) / a = (4 * a) / (5 * a ^ 2) := by field_simp [ha.ne']
    _ = a / (5 / 4 * a ^ 2) := by field_simp
    _ ≤ a / (a ^ 2 + t ^ 2) := div_le_div_of_nonneg_left ha.le hden_pos (by linarith)

private lemma one_le_analyticOrderNatAt_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {w₀ ρ : ℂ} (hw₀ : f w₀ ≠ 0) (hρ : f ρ = 0) :
    (1 : ℝ) ≤ (analyticOrderNatAt f ρ : ℝ) := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hnt : analyticOrderAt f ρ ≠ ⊤ := fun htop => hw₀ <|
    (hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero convex_univ.isPreconnected
      (Set.mem_univ ρ) ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently)
      (Set.mem_univ w₀)
  have hne0 : analyticOrderAt f ρ ≠ 0 :=
    (hf_an ρ (Set.mem_univ ρ)).analyticOrderAt_ne_zero.mpr hρ
  have hpos : 0 < analyticOrderNatAt f ρ := by
    change 0 < (analyticOrderAt f ρ).toNat
    rw [Nat.pos_iff_ne_zero, ne_eq, ENat.toNat_eq_zero]
    exact not_or.mpr ⟨hne0, hnt⟩
  exact_mod_cast Nat.succ_le_of_lt hpos

private lemma re_inv_add_real_imag_le6 {a t : ℝ} (ha : 0 < a) (ht : 6 * a ≤ |t|) :
    (((a : ℂ) + (t : ℂ) * I)⁻¹).re ≤ 1 / (37 * a) := by
  have hre : (((a : ℂ) + (t : ℂ) * I)⁻¹).re = a / (a ^ 2 + t ^ 2) := by
    rw [Complex.inv_re]
    simp [Complex.normSq_apply]
    ring
  rw [hre]
  have htsq : 36 * a ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t]
  calc a / (a ^ 2 + t ^ 2) ≤ a / (37 * a ^ 2) :=
        div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
    _ = 1 / (37 * a) := by field_simp [ha.ne']

section LSeriesNegLogDeriv
open scoped LSeries.notation

private lemma neg_logDeriv_riemannZeta_re_nonneg {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv riemannZeta σ / riemannZeta σ).re := by
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  rw [← DirichletCharacter.LFunction_modOne_eq (χ := 1),
    neg_logDeriv_LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hre]
  have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt
    (1 : DirichletCharacter ℂ 1) hre
  unfold LSeries
  rw [Complex.re_tsum hsum]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hunit : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply, hunit, one_mul,
      ArithmeticFunction.vonMangoldt_apply, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hpos.le _)

end LSeriesNegLogDeriv

private lemma seven_eighths_lt_of_half_le_log {L β : ℝ} (hL : (1 / 2 : ℝ) ≤ L)
    (hβ : 1 - (1 / 1500000 : ℝ) / L ≤ β) : 7 / 8 < β := by
  have hdiv : (1 / 1500000 : ℝ) / L ≤ 1 / 750000 :=
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 1500000) (by norm_num) hL).trans
      (by norm_num)
  linarith

private lemma mem_ball_three_halves_of_near_one {β t t₀ : ℝ}
    (hβ_gt : 7 / 8 < β) (hβ_lt : β < 1) (ht : |t - t₀| < 1 / 8) :
    (β : ℂ) + (t : ℂ) * I ∈ ball ((3 / 2 : ℝ) + (t₀ : ℂ) * I) (3 / 4) := by
  rw [mem_ball, dist_eq_norm]
  have hdiff : (β : ℂ) + (t : ℂ) * I - ((3 / 2 : ℝ) + (t₀ : ℂ) * I) =
      ((β - 3 / 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I := by
        push_cast
        ring
  rw [hdiff]
  calc ‖((β - 3 / 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I‖
      ≤ ‖((β - 3 / 2 : ℝ) : ℂ)‖ + ‖((t - t₀ : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |β - 3 / 2| + |t - t₀| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
    _ < 3 / 4 := by
        rw [abs_of_neg (by linarith)]
        linarith

private lemma re_neg_logDeriv_triv_scaled_le (N : ℕ) [NeZero N] {δ L : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hlog2 : Real.log 2 ≤ L) :
    (-deriv (LFunction (1 : DirichletCharacter ℂ N)) ((1 + δ : ℝ) : ℂ) /
        LFunction (1 : DirichletCharacter ℂ N) ((1 + δ : ℝ) : ℂ)).re ≤
      1 / δ + 3104 * L := by
  have h1 := re_neg_logDeriv_LFunction_triv_real_le N (by linarith : 1 < 1 + δ)
    (by linarith : 1 + δ ≤ 3 / 2)
  have hsub : (1 + δ) - 1 = δ := by ring
  rw [hsub, ← one_div] at h1
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith

private lemma sum_pole_pair_ge {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf1 : f 1 ≠ 0)
    {β t δ : ℝ} (hβ_lo : 1 - δ / 150 ≤ β) (hβ_hi : β < 1)
    (ht0 : t ≠ 0) (ht_half : |t| ≤ δ / 2)
    (hz₁ : f ((β : ℂ) + (t : ℂ) * I) = 0) (hz₂ : f ((β : ℂ) - (t : ℂ) * I) = 0) :
    (240 / 151 : ℝ) / δ ≤
      ∑ ρ ∈ ({(β : ℂ) + (t : ℂ) * I, (β : ℂ) - (t : ℂ) * I} : Finset ℂ),
        (analyticOrderNatAt f ρ : ℝ) * ((((1 + δ : ℝ) : ℂ) - ρ)⁻¹).re := by
  set ρ₁ : ℂ := (β : ℂ) + (t : ℂ) * I
  set ρ₂ : ℂ := (β : ℂ) - (t : ℂ) * I
  have hρ₁2 : ρ₁ ≠ ρ₂ := fun h => by
    have := congrArg Complex.im h
    simp only [ρ₁, ρ₂, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, Complex.sub_im, zero_sub] at this
    exact ht0 (by linarith)
  set σ : ℝ := 1 + δ
  have hgap : σ - β ≤ (151 / 150) * δ := by dsimp [σ]; linarith
  have hsb_pos : 0 < σ - β := by dsimp [σ]; linarith
  have hm1 := one_le_analyticOrderNatAt_of_entire hf hf1 hz₁
  have hm2 := one_le_analyticOrderNatAt_of_entire hf hf1 hz₂
  have hp1 := re_inv_add_real_imag_ge (t := -t) hsb_pos (by
    simpa [abs_neg] using (by linarith : |t| ≤ (σ - β) / 2))
  have hp2 := re_inv_add_real_imag_ge (t := t) hsb_pos (by linarith : |t| ≤ (σ - β) / 2)
  have hsub1 : (σ : ℂ) - ρ₁ = ((σ - β : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
    simp only [ρ₁, σ]
    push_cast
    ring
  have hsub2 : (σ : ℂ) - ρ₂ = ((σ - β : ℝ) : ℂ) + (t : ℂ) * I := by
    simp only [ρ₂, σ]
    push_cast
    ring
  rw [← hsub1] at hp1
  rw [← hsub2] at hp2
  rw [Finset.sum_pair hρ₁2]
  have hsb : 0 < (4 / 5 : ℝ) / (σ - β) := div_pos (by norm_num) hsb_pos
  have hdiv : (120 / 151 : ℝ) / δ ≤ (4 / 5 : ℝ) / (σ - β) := by
    calc (120 / 151 : ℝ) / δ = (4 / 5 : ℝ) / ((151 / 150) * δ) := by ring
      _ ≤ (4 / 5 : ℝ) / (σ - β) := div_le_div_of_nonneg_left (by norm_num) hsb_pos hgap
  have h1 := (hdiv.trans hp1).trans (le_mul_of_one_le_left (hsb.trans_le hp1).le hm1)
  have h2 := (hdiv.trans hp2).trans (le_mul_of_one_le_left (hsb.trans_le hp2).le hm2)
  calc (240 / 151 : ℝ) / δ = (120 / 151 : ℝ) / δ + (120 / 151 : ℝ) / δ := by ring
    _ ≤ _ := add_le_add h1 h2

private lemma neg_logDeriv_riemannZeta_eq_add_triv1 {s : ℂ} (hs1 : 1 ≤ s.re) (hne1 : s ≠ 1) :
    -deriv riemannZeta s / riemannZeta s =
      (s - 1)⁻¹ + (-deriv (LFunctionTrivChar₁ 1) s / LFunctionTrivChar₁ 1 s) := by
  have hev : DirichletCharacter.LFunctionTrivChar 1 =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds hne1] with z hz
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz, Nat.primeFactors_one,
      Finset.prod_empty, one_mul]
  rw [deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hne1, hev.deriv_eq, LFunctionTrivChar₁,
    Function.update_of_ne hne1, DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne1,
    Nat.primeFactors_one, Finset.prod_empty, one_mul]
  have hnz := riemannZeta_ne_zero_of_one_le_re hs1
  field_simp [sub_ne_zero.mpr hne1, hnz]
  ring

private lemma riemannZeta_triv_small_imag_contra {β t : ℝ}
    (hβ_lo : 1 - (1 / 1500000 : ℝ) / Real.log (|t| + 2) ≤ β) (hβ_hi : β < 1)
    (ht0 : t ≠ 0) (ht_small : |t| < 1 / (25000 * Real.log (|t| + 2)))
    (hz : riemannZeta ((β : ℂ) + (t : ℂ) * I) = 0) : False := by
  set L : ℝ := Real.log (|t| + 2)
  have hL_half : (1 / 2 : ℝ) ≤ L := by simpa using half_le_log_mod_mul_add 1 t
  have hlog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  set δ : ℝ := 1 / (10000 * L)
  set σ : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 3 / 2 := by
    have : δ ≤ 1 / 5000 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  set ρ₁ : ℂ := (β : ℂ) + (t : ℂ) * I
  set ρ₂ : ℂ := (β : ℂ) - (t : ℂ) * I
  have hne1 : ρ₁ ≠ 1 := fun h => hβ_hi.ne (by simpa [ρ₁] using congrArg Complex.re h)
  have hne2 : ρ₂ ≠ 1 := fun h => hβ_hi.ne (by simpa [ρ₂] using congrArg Complex.re h)
  have hz₁ : LFunctionTrivChar₁ 1 ρ₁ = 0 := by
    rw [LFunctionTrivChar₁, Function.update_of_ne hne1,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne1, Nat.primeFactors_one,
      Finset.prod_empty, one_mul, hz, mul_zero]
  have hz₂ : LFunctionTrivChar₁ 1 ρ₂ = 0 := by
    have hconj : starRingEnd ℂ ρ₁ = ρ₂ := by simp [ρ₁, ρ₂, sub_eq_add_neg]
    have hzeta2 : riemannZeta ρ₂ = 0 := by rw [← hconj, riemannZeta_conj, hz, map_zero]
    rw [LFunctionTrivChar₁, Function.update_of_ne hne2,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne2, Nat.primeFactors_one,
      Finset.prod_empty, one_mul, hzeta2, mul_zero]
  have hβ_gt : 7 / 8 < β := seven_eighths_lt_of_half_le_log hL_half hβ_lo
  have ht_lt : |t| < 1 / 12500 :=
    ht_small.trans_le (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hball : ∀ ρ ∈ ({ρ₁, ρ₂} : Finset ℂ),
      ρ ∈ ball ((3 / 2 : ℝ) + (0 : ℝ) * I) (3 / 4) ∧ LFunctionTrivChar₁ 1 ρ = 0 := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρ2
    · exact ⟨mem_ball_three_halves_of_near_one hβ_gt hβ_hi (by simpa using by linarith), hz₁⟩
    · obtain rfl := Finset.mem_singleton.mp hρ2
      refine ⟨?_, hz₂⟩
      simpa [ρ₂, sub_eq_add_neg] using mem_ball_three_halves_of_near_one (t := -t) (t₀ := 0)
        hβ_gt hβ_hi (by simpa [abs_neg] using by linarith)
  have hS := re_neg_logDeriv_LFunctionTrivChar₁_le_of_one_lt_re 1 hσ1 hσ2 0 {ρ₁, ρ₂} hball
  simp only [Nat.cast_one, abs_zero, zero_add, one_mul, Complex.ofReal_zero, zero_mul,
    add_zero] at hS
  have hσ_ne1 : (σ : ℂ) ≠ 1 := ne_of_apply_ne Complex.re (by simpa using hσ1.ne')
  have hlhs_ge : -(1 / δ) ≤ (-deriv (LFunctionTrivChar₁ 1) (σ : ℂ) /
      LFunctionTrivChar₁ 1 (σ : ℂ)).re := by
    have hrel := neg_logDeriv_riemannZeta_eq_add_triv1 (by simpa using hσ1.le : 1 ≤ (σ : ℂ).re)
      hσ_ne1
    have hsub : ((σ : ℂ) - 1) = (δ : ℂ) := by
      simp only [σ]
      push_cast
      ring
    have hre_inv : (((σ : ℂ) - 1)⁻¹).re = 1 / δ := by
      rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    have hadd_re := congrArg Complex.re hrel
    rw [Complex.add_re, hre_inv] at hadd_re
    linarith [neg_logDeriv_riemannZeta_re_nonneg hσ1]
  have hsum_ge := sum_pole_pair_ge (differentiable_LFunctionTrivChar₁ 1)
    (LFunctionTrivChar₁_apply_one_ne_zero 1) (by
      calc 1 - δ / 150 = 1 - (1 / 1500000 : ℝ) / L := by simp only [δ]; ring
        _ ≤ β := hβ_lo) hβ_hi ht0 (by
      calc |t| ≤ 1 / (25000 * L) := ht_small.le
        _ ≤ 1 / (20000 * L) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        _ = δ / 2 := by simp only [δ]; ring) hz₁ hz₂
  rw [show (1 + δ : ℝ) = σ from rfl] at hsum_ge
  change (240 / 151 : ℝ) / δ ≤ ∑ ρ ∈ ({ρ₁, ρ₂} : Finset ℂ),
    (analyticOrderNatAt (LFunctionTrivChar₁ 1) ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re at hsum_ge
  have hS' : (-deriv (LFunctionTrivChar₁ 1) (σ : ℂ) /
      LFunctionTrivChar₁ 1 (σ : ℂ)).re ≤ 1552 * Real.log 2 - (240 / 151 : ℝ) / δ :=
    hS.trans (sub_le_sub le_rfl hsum_ge)
  have hdiff : (89 / 151 : ℝ) / δ = (240 / 151 : ℝ) / δ - 1 / δ := by ring
  have hlog2' : 1552 * Real.log 2 ≤ 1552 * L := mul_le_mul_of_nonneg_left hlog2 (by norm_num)
  have hcontra : (89 / 151 : ℝ) / δ ≤ 1552 * L := by linarith
  have hL0 : L ≠ 0 := (by linarith : (0 : ℝ) < L).ne'
  have h89 : (89 / 151 : ℝ) / δ = (890000 / 151 : ℝ) * L := by
    simp only [δ]
    field_simp [hL0]
    norm_num
  linarith

private lemma riemannZeta_triv_three_four_one_contra {β t : ℝ}
    (hβ_lo : 1 - (1 / 1500000 : ℝ) / Real.log (|t| + 2) ≤ β) (hβ_hi : β < 1)
    (ht_ge : 1 / (25000 * Real.log (|t| + 2)) ≤ |t|)
    (hz : riemannZeta ((β : ℂ) + (t : ℂ) * I) = 0) : False := by
  set L : ℝ := Real.log (|t| + 2)
  have hL_half : (1 / 2 : ℝ) ≤ L := by simpa using half_le_log_mod_mul_add 1 t
  set δ : ℝ := 1 / (150000 * L)
  set σ : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  have hσ1 : 1 < σ := by linarith
  have hδ_le : δ ≤ 1 / 75000 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hσ2 : σ ≤ 3 / 2 := by linarith
  have h341 := re_sum_neg_logDeriv_LFunction_three_four_one (1 : DirichletCharacter ℂ 1) hσ1 t
  simp only [one_pow, DirichletCharacter.LFunction_modOne_eq] at h341
  have hb1 : (-deriv riemannZeta σ / riemannZeta σ).re ≤ 1 / δ + 3104 * L := by
    have hlog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    simpa [DirichletCharacter.LFunction_modOne_eq, σ] using
      re_neg_logDeriv_triv_scaled_le (L := L) 1 hδ (by linarith) hlog2
  set ρ : ℂ := (β : ℂ) + (t : ℂ) * I
  have hne1 : ρ ≠ 1 := fun h => hβ_hi.ne (by simpa [ρ] using congrArg Complex.re h)
  have htriv1_0 : LFunctionTrivChar₁ 1 ρ = 0 := by
    rw [LFunctionTrivChar₁, Function.update_of_ne hne1,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne1, Nat.primeFactors_one,
      Finset.prod_empty, one_mul, hz, mul_zero]
  have hρ_ball : ρ ∈ ball ((3 / 2 : ℝ) + (t : ℂ) * I) (3 / 4) :=
    mem_ball_three_halves_of_near_one (seven_eighths_lt_of_half_le_log hL_half hβ_lo) hβ_hi
      (by simp)
  have hm := one_le_analyticOrderNatAt_of_entire (differentiable_LFunctionTrivChar₁ 1)
    (LFunctionTrivChar₁_apply_one_ne_zero 1) htriv1_0
  have hS := re_neg_logDeriv_LFunctionTrivChar₁_le_of_one_lt_re 1 hσ1 hσ2 t {ρ}
    fun z hzm => by
      obtain rfl := Finset.mem_singleton.mp hzm
      exact ⟨hρ_ball, htriv1_0⟩
  simp only [Nat.cast_one, one_mul, Finset.sum_singleton] at hS
  have hst_ne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := ne_of_apply_ne Complex.re (by simpa using hσ1.ne')
  have hb2_rel := neg_logDeriv_riemannZeta_eq_add_triv1
    (by simp [hσ1.le] : 1 ≤ ((σ : ℂ) + (t : ℂ) * I).re) hst_ne1
  rw [show (σ : ℂ) + (t : ℂ) * I - 1 = (δ : ℂ) + (t : ℂ) * I by
    simp only [σ]
    push_cast
    ring] at hb2_rel
  have ht6 : 6 * δ ≤ |t| := by
    have h6 : 6 * δ = 1 / (25000 * L) := by
      simp only [δ]
      ring
    linarith
  have hb2 : (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
      riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
      1 / (37 * δ) + 1552 * L - (10 / 11 : ℝ) / δ := by
    have h15 : (1 / 1500000 : ℝ) / L = δ / 10 := by
      simp only [δ]
      ring
    have hgap : σ - β ≤ (11 / 10) * δ := by
      dsimp [σ]
      linarith
    have hpole : (10 / 11 : ℝ) / δ ≤
        (analyticOrderNatAt (LFunctionTrivChar₁ 1) ρ : ℝ) *
          (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
      rw [show (σ : ℂ) + (t : ℂ) * I - ρ = ((σ - β : ℝ) : ℂ) by
          simp only [ρ]
          push_cast
          ring,
        ← Complex.ofReal_inv, Complex.ofReal_re]
      have hinv : (10 / 11 : ℝ) / δ ≤ (σ - β)⁻¹ := by
        rw [show (10 / 11 : ℝ) / δ = ((11 / 10 : ℝ) * δ)⁻¹ by ring]
        exact inv_anti₀ (by linarith) hgap
      exact hinv.trans (le_mul_of_one_le_left (inv_nonneg.mpr (by linarith)) hm)
    have hre1 := re_inv_add_real_imag_le6 hδ ht6
    rw [hb2_rel, Complex.add_re]
    linarith
  have hb3 : (-deriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
      riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      1 / (37 * δ) + 3104 * L := by
    have h3 := re_neg_logDeriv_LFunction_triv_le_of_one_lt_re 1 hσ1 hσ2 (2 * t)
    rw [DirichletCharacter.LFunction_modOne_eq] at h3
    have h2t6 : 6 * δ ≤ |2 * t| := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      linarith
    have hinv2 := re_inv_add_real_imag_le6 hδ h2t6
    have hlog2t : Real.log ((1 : ℝ) * (|2 * t| + 2)) ≤ 2 * L := by
      rw [one_mul, show |2 * t| + 2 = 2 * |t| + 2 by rw [abs_mul, abs_of_pos zero_lt_two]]
      simpa using log_two_add_le_two_mul 1 t
    rw [show σ - 1 = δ by ring] at h3
    linarith [mul_le_mul_of_nonneg_left hlog2t (by norm_num : (0 : ℝ) ≤ 1552)]
  have hfinal : (204 / 407 : ℝ) / δ ≤ 18624 * L := by
    have hre2 : ((2 * t : ℝ) : ℂ) * I = (2 : ℂ) * (t : ℂ) * I := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
    have h341' : 0 ≤ 3 * (-deriv riemannZeta σ / riemannZeta σ).re +
        4 * (-deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).re +
        (-deriv riemannZeta (σ + (2 * t : ℝ) * I) / riemannZeta (σ + (2 * t : ℝ) * I)).re := by
      simpa [hre2, mul_assoc] using h341
    linarith [show 3 * (1 / δ + 3104 * L) + 4 * (1 / (37 * δ) + 1552 * L - (10 / 11 : ℝ) / δ) +
      (1 / (37 * δ) + 3104 * L) = 18624 * L - (204 / 407 : ℝ) / δ by ring]
  have hL0 : L ≠ 0 := (by linarith : (0 : ℝ) < L).ne'
  have h204 : (204 / 407 : ℝ) / δ = (204 * 150000 / 407 : ℝ) * L := by
    simp only [δ]
    field_simp [hL0]
  linarith

/-- **Explicit zero-free region for the trivial character `LFunction 1`** (and `riemannZeta`):
for `N ≥ 1` and `s ≠ 1` with `1 - (1 / 1500000) / log (N * (|s.im| + 2)) ≤ s.re`,
`LFunction (1 : DirichletCharacter ℂ N) s ≠ 0`. -/
theorem LFunction_triv_ne_zero_of_zeroFreeRegion (N : ℕ) [NeZero N] {s : ℂ} (hs1 : s ≠ 1)
    (hs : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|s.im| + 2)) ≤ s.re) :
    LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 := by
  rcases le_or_gt 1 s.re with hge1 | hlt1
  · exact LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hge1
  have hL_half : (1 / 2 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) :=
    half_le_log_mod_mul_add N s.im
  have hs_pos : 0 < s.re := by
    have : 7 / 8 < s.re := seven_eighths_lt_of_half_le_log hL_half hs
    linarith
  rw [show LFunction (1 : DirichletCharacter ℂ N) s =
      DirichletCharacter.LFunctionTrivChar N s by rfl,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr ?_) ?_
  · intro heq
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hnorm := congrArg norm heq.symm
    rw [norm_one, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re] at hnorm
    have hlt : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
    linarith
  · intro hzeta
    have hlog_le : Real.log (|s.im| + 2) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
      exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg s.im])
    have hs_re1 : 1 - (1 / 1500000 : ℝ) / Real.log (|s.im| + 2) ≤ s.re := by
      have hL1 : 0 < Real.log (|s.im| + 2) := by
        have h1 : (1 / 2 : ℝ) ≤ Real.log ((1 : ℝ) * (|s.im| + 2)) := by
          simpa using half_le_log_mod_mul_add 1 s.im
        simp only [one_mul] at h1
        linarith
      have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 1500000) hL1 hlog_le
      linarith
    rcases eq_or_ne s.im 0 with him0 | him0
    · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hs_eq] at hzeta
      exact (riemannZeta_re_neg_of_mem_Ioo_zero_one hs_pos hlt1).ne
        (by rw [hzeta, Complex.zero_re])
    · have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
      rw [hs_eq] at hzeta
      rcases lt_or_ge |s.im| (1 / (25000 * Real.log (|s.im| + 2))) with hlt | hge
      · exact riemannZeta_triv_small_imag_contra hs_re1 hlt1 him0 hlt hzeta
      · exact riemannZeta_triv_three_four_one_contra hs_re1 hlt1 hge hzeta

private lemma nontriv_three_four_one_contra {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {β t : ℝ}
    (hβ_lo : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|t| + 2)) ≤ β) (hβ_hi : β < 1)
    (hcase : χ ^ 2 ≠ 1 ∨ 1 / (25000 * Real.log ((N : ℝ) * (|t| + 2))) ≤ |t|)
    (hz : LFunction χ ((β : ℂ) + (t : ℂ) * I) = 0) : False := by
  set L : ℝ := Real.log ((N : ℝ) * (|t| + 2))
  have hL_half : (1 / 2 : ℝ) ≤ L := half_le_log_mod_mul_add N t
  set δ : ℝ := 1 / (150000 * L)
  set σ : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 3 / 2 := by
    have : δ ≤ 1 / 75000 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have h341 := re_sum_neg_logDeriv_LFunction_three_four_one χ hσ1 t
  have hb1 := re_neg_logDeriv_triv_scaled_le (L := L) N hδ (by linarith)
    (Real.log_le_log (by norm_num) (two_le_mod_mul_add N t))
  rw [show (1 + δ : ℝ) = σ from rfl] at hb1
  set ρ : ℂ := (β : ℂ) + (t : ℂ) * I
  have hβ_gt : 7 / 8 < β := seven_eighths_lt_of_half_le_log hL_half hβ_lo
  have hρ_ball : ρ ∈ ball ((3 / 2 : ℝ) + (t : ℂ) * I) (3 / 4) :=
    mem_ball_three_halves_of_near_one hβ_gt hβ_hi (by simp)
  have hm := one_le_analyticOrderNatAt_of_entire
    (fun z => differentiableAt_LFunction χ z (.inr hχ))
    (LFunction_apply_one_ne_zero hχ) hz
  have hS := re_neg_logDeriv_LFunction_le_of_one_lt_re hχ hσ1 hσ2 t {ρ}
    fun z hzm => by
      obtain rfl := Finset.mem_singleton.mp hzm
      exact ⟨hρ_ball, hz⟩
  have hb2 : (-deriv (LFunction χ) ((σ : ℂ) + (t : ℂ) * I) /
      LFunction χ ((σ : ℂ) + (t : ℂ) * I)).re ≤ 1746 * L - (10 / 11 : ℝ) / δ := by
    have hgap : σ - β ≤ (11 / 10) * δ := by
      calc σ - β = δ + (1 - β) := by dsimp [σ]; ring
        _ ≤ δ + (1 / 1500000 : ℝ) / L := by linarith
        _ = (11 / 10) * δ := by simp only [δ]; ring
    have hpole : (10 / 11 : ℝ) / δ ≤
        (analyticOrderNatAt (LFunction χ) ρ : ℝ) * (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
      rw [show (σ : ℂ) + (t : ℂ) * I - ρ = ((σ - β : ℝ) : ℂ) by
          simp only [ρ]
          push_cast
          ring,
        ← Complex.ofReal_inv, Complex.ofReal_re]
      have hinv : (10 / 11 : ℝ) / δ ≤ (σ - β)⁻¹ := by
        rw [← one_div]
        calc (10 / 11 : ℝ) / δ = 1 / ((11 / 10) * δ) := by ring
          _ ≤ 1 / (σ - β) := div_le_div_of_nonneg_left zero_le_one (by linarith) hgap
      exact hinv.trans (le_mul_of_one_le_left (inv_nonneg.mpr (by linarith)) hm)
    simp only [Finset.sum_singleton] at hS
    linarith
  have hb3 : (-deriv (LFunction (χ ^ 2)) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
      LFunction (χ ^ 2) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      1 / (37 * δ) + 3492 * L := by
    have hlog2t : Real.log ((N : ℝ) * (|2 * t| + 2)) ≤ 2 * L := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      exact log_two_add_le_two_mul N t
    rcases hcase with hsq | ht_ge
    · have h3 := re_neg_logDeriv_LFunction_le_of_one_lt_re hsq hσ1 hσ2 (2 * t) ∅
        fun z hzm => by simp at hzm
      simp only [Finset.sum_empty, sub_zero] at h3
      have : 1746 * Real.log ((N : ℝ) * (|2 * t| + 2)) ≤ 3492 * L := by
        linarith [mul_le_mul_of_nonneg_left hlog2t (by norm_num : (0 : ℝ) ≤ 1746)]
      have hpos : (0 : ℝ) ≤ 1 / (37 * δ) := by positivity
      linarith
    · by_cases hsq : χ ^ 2 = 1
      · have h3 := re_neg_logDeriv_LFunction_triv_le_of_one_lt_re N hσ1 hσ2 (2 * t)
        rw [hsq]
        have h2t6 : 6 * δ ≤ |2 * t| := by
          rw [abs_mul, abs_of_pos zero_lt_two]
          have : 6 * δ = 1 / (25000 * L) := by simp only [δ]; ring
          linarith
        have hinv2 := re_inv_add_real_imag_le6 hδ h2t6
        rw [show σ - 1 = δ by ring] at h3
        have : 1552 * Real.log ((N : ℝ) * (|2 * t| + 2)) ≤ 3104 * L := by
          linarith [mul_le_mul_of_nonneg_left hlog2t (by norm_num : (0 : ℝ) ≤ 1552)]
        linarith
      · have h3 := re_neg_logDeriv_LFunction_le_of_one_lt_re hsq hσ1 hσ2 (2 * t) ∅
          fun z hzm => by simp at hzm
        simp only [Finset.sum_empty, sub_zero] at h3
        have : 1746 * Real.log ((N : ℝ) * (|2 * t| + 2)) ≤ 3492 * L := by
          linarith [mul_le_mul_of_nonneg_left hlog2t (by norm_num : (0 : ℝ) ≤ 1746)]
        have hpos : (0 : ℝ) ≤ 1 / (37 * δ) := by positivity
        linarith
  have hfinal : (248 / 407 : ℝ) / δ ≤ 19788 * L := by
    have hre2 : ((2 * t : ℝ) : ℂ) * I = (2 : ℂ) * (t : ℂ) * I := by
      push_cast
      ring
    have h341' : 0 ≤ 3 * (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
          LFunction (1 : DirichletCharacter ℂ N) σ).re +
        4 * (-deriv (LFunction χ) ((σ : ℂ) + (t : ℂ) * I) /
          LFunction χ ((σ : ℂ) + (t : ℂ) * I)).re +
        (-deriv (LFunction (χ ^ 2)) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
          LFunction (χ ^ 2) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
      simpa [hre2, mul_assoc] using h341
    have hcomb : (40 / 11 : ℝ) / δ - (3 / δ + 1 / (37 * δ)) = (248 / 407 : ℝ) / δ := by ring
    have hmul3 : 3 * (1 / δ + 3104 * L) = 3 / δ + 9312 * L := by ring
    have hmul4 : 4 * (1746 * L - (10 / 11 : ℝ) / δ) = 6984 * L - (40 / 11 : ℝ) / δ := by ring
    linarith
  have hL0 : L ≠ 0 := (by linarith : (0 : ℝ) < L).ne'
  have h248 : (248 / 407 : ℝ) / δ = (248 * 150000 / 407 : ℝ) * L := by
    simp only [δ]
    field_simp [hL0]
  linarith

private lemma quad_small_imag_contra {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {β t : ℝ}
    (hβ_lo : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|t| + 2)) ≤ β) (hβ_hi : β < 1)
    (ht0 : t ≠ 0) (ht_small : |t| < 1 / (25000 * Real.log ((N : ℝ) * (|t| + 2))))
    (hz : LFunction χ ((β : ℂ) + (t : ℂ) * I) = 0) : False := by
  set L : ℝ := Real.log ((N : ℝ) * (|t| + 2))
  have hL_half : (1 / 2 : ℝ) ≤ L := half_le_log_mod_mul_add N t
  set δ : ℝ := 1 / (10000 * L)
  set σ : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 3 / 2 := by
    have : δ ≤ 1 / 5000 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have h1c := re_neg_logDeriv_LFunction_one_add_char_nonneg χ hσ1
  have hb1 := re_neg_logDeriv_triv_scaled_le (L := L) N hδ (by linarith)
    (Real.log_le_log (by norm_num) (two_le_mod_mul_add N t))
  rw [show (1 + δ : ℝ) = σ from rfl] at hb1
  set ρ₁ : ℂ := (β : ℂ) + (t : ℂ) * I
  set ρ₂ : ℂ := (β : ℂ) - (t : ℂ) * I
  have hz₂ : LFunction χ ρ₂ = 0 := by
    have hconj : starRingEnd ℂ ρ₁ = ρ₂ := by simp [ρ₁, ρ₂, sub_eq_add_neg]
    rw [← hconj, LFunction_conj_eq hχ hχ2 ρ₁, hz, map_zero]
  have hβ_gt : 7 / 8 < β := seven_eighths_lt_of_half_le_log hL_half hβ_lo
  have ht_lt : |t| < 1 / 12500 :=
    ht_small.trans_le (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hball : ∀ ρ ∈ ({ρ₁, ρ₂} : Finset ℂ),
      ρ ∈ ball ((3 / 2 : ℝ) + (0 : ℝ) * I) (3 / 4) ∧ LFunction χ ρ = 0 := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρ2
    · exact ⟨mem_ball_three_halves_of_near_one hβ_gt hβ_hi (by simpa using by linarith), hz⟩
    · obtain rfl := Finset.mem_singleton.mp hρ2
      refine ⟨?_, hz₂⟩
      simpa [ρ₂, sub_eq_add_neg] using mem_ball_three_halves_of_near_one (t := -t) (t₀ := 0)
        hβ_gt hβ_hi (by simpa [abs_neg] using by linarith)
  have hS := re_neg_logDeriv_LFunction_le_of_one_lt_re hχ hσ1 hσ2 0 {ρ₁, ρ₂} hball
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero] at hS
  have hsum_ge := sum_pole_pair_ge (fun z => differentiableAt_LFunction χ z (.inr hχ))
    (LFunction_apply_one_ne_zero hχ) (by
      calc 1 - δ / 150 = 1 - (1 / 1500000 : ℝ) / L := by simp only [δ]; ring
        _ ≤ β := hβ_lo) hβ_hi ht0 (by
      calc |t| ≤ 1 / (25000 * L) := ht_small.le
        _ ≤ 1 / (20000 * L) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        _ = δ / 2 := by simp only [δ]; ring) hz hz₂
  rw [show (1 + δ : ℝ) = σ from rfl] at hsum_ge
  change (240 / 151 : ℝ) / δ ≤ ∑ ρ ∈ ({ρ₁, ρ₂} : Finset ℂ),
    (analyticOrderNatAt (LFunction χ) ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re at hsum_ge
  have hS' : (-deriv (LFunction χ) (σ : ℂ) / LFunction χ (σ : ℂ)).re ≤
      1746 * Real.log ((N : ℝ) * (0 + 2)) - (240 / 151 : ℝ) / δ :=
    hS.trans (sub_le_sub le_rfl hsum_ge)
  have hlogN2 : Real.log ((N : ℝ) * (0 + 2)) ≤ L := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
  have hdiff : (89 / 151 : ℝ) / δ = (240 / 151 : ℝ) / δ - 1 / δ := by ring
  have h1746 : 1746 * Real.log ((N : ℝ) * (0 + 2)) ≤ 1746 * L :=
    mul_le_mul_of_nonneg_left hlogN2 (by norm_num)
  have h0 : 0 ≤ (1 / δ + 3104 * L) + (1746 * L - (240 / 151 : ℝ) / δ) :=
    h1c.trans (add_le_add hb1 (hS'.trans (sub_le_sub h1746 le_rfl)))
  have hcontra : (89 / 151 : ℝ) / δ ≤ 4850 * L := by linarith [h0, hdiff]
  have hL0 : L ≠ 0 := (by linarith : (0 : ℝ) < L).ne'
  have h89 : (89 / 151 : ℝ) / δ = (890000 / 151 : ℝ) * L := by
    simp only [δ]
    field_simp [hL0]
    norm_num
  linarith

/-- **Classical Zero-Free Region for `DirichletCharacter.LFunction`**: if `χ ≠ 1` and either
`χ ^ 2 ≠ 1` or `s.im ≠ 0`, then `LFunction χ s ≠ 0` whenever
`1 - (1 / 1500000) / Real.log (N * (|s.im| + 2)) ≤ s.re`. -/
theorem LFunction_ne_zero_of_zeroFreeRegion {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hχ2 : χ ^ 2 ≠ 1 ∨ s.im ≠ 0)
    (hs : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|s.im| + 2)) ≤ s.re) :
    LFunction χ s ≠ 0 := by
  intro hz
  have hlt1 : s.re < 1 := by
    by_contra hge
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (not_lt.mp hge) hz
  have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
  rw [hs_eq] at hz
  rcases hχ2 with hsq | him0
  · exact nontriv_three_four_one_contra hχ hs hlt1 (Or.inl hsq) hz
  · by_cases hsq : χ ^ 2 = 1
    · rcases lt_or_ge |s.im| (1 / (25000 * Real.log ((N : ℝ) * (|s.im| + 2)))) with hlt | hge
      · exact quad_small_imag_contra hχ hsq hs hlt1 him0 hlt hz
      · exact nontriv_three_four_one_contra hχ hs hlt1 (Or.inr hge) hz
    · exact nontriv_three_four_one_contra hχ hs hlt1 (Or.inl hsq) hz

end ZeroFree

/-! ### Landau exceptional-zero uniqueness, simplicity, and Landau–Page theorem -/

section ExceptionalZero

private lemma exceptional_zero_basics {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {ρ : ℂ} (hχs : χ ≠ 1 ∨ ρ ≠ 1) (hz : LFunction χ ρ = 0)
    (hre : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|ρ.im| + 2)) ≤ ρ.re) :
    χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ρ.im = 0 ∧ ρ.re < 1 := by
  have hχ : χ ≠ 1 := by
    rintro rfl
    have hρ1 : ρ ≠ 1 := hχs.resolve_left (not_not.mpr rfl)
    exact LFunction_triv_ne_zero_of_zeroFreeRegion N hρ1 hre hz
  have hlt1 : ρ.re < 1 := by
    by_contra hge
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (not_lt.mp hge) hz
  have hpair : χ ^ 2 = 1 ∧ ρ.im = 0 := by
    by_contra hnot
    rw [not_and_or] at hnot
    exact LFunction_ne_zero_of_zeroFreeRegion hχ hnot hre hz
  exact ⟨hχ, hpair.1, hpair.2, hlt1⟩

private lemma exceptional_zero_same_char_unique {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {β₁ β₂ : ℝ}
    (hβ₁ : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * 2) ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₂ : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * 2) ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hz₁ : LFunction χ β₁ = 0) (hz₂ : LFunction χ β₂ = 0) :
    β₁ = β₂ ∧ analyticOrderNatAt (LFunction χ) β₁ = 1 := by
  set L₀ : ℝ := Real.log ((N : ℝ) * 2)
  have hL₀ : (1 / 2 : ℝ) ≤ L₀ := by simpa using half_le_log_mod_mul_add N 0
  set δ : ℝ := 1 / (20000 * L₀)
  set σ : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 3 / 2 := by
    have : δ ≤ 1 / 10000 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have h1c := re_neg_logDeriv_LFunction_one_add_char_nonneg χ hσ1
  have hb1 := re_neg_logDeriv_triv_scaled_le (L := L₀) N hδ (by linarith)
    (Real.log_le_log (by norm_num) (by simpa using two_le_mod_mul_add N 0))
  rw [show (1 + δ : ℝ) = σ from rfl] at hb1
  have hball : ∀ β : ℝ, 1 - (1 / 1500000 : ℝ) / L₀ ≤ β → β < 1 → LFunction χ β = 0 →
      (β : ℂ) ∈ ball ((3 / 2 : ℝ) + (0 : ℝ) * I) (3 / 4) ∧ LFunction χ β = 0 := by
    intro β hlo hhi hz
    have hgt := seven_eighths_lt_of_half_le_log hL₀ hlo
    have hmb := mem_ball_three_halves_of_near_one (t := 0) (t₀ := 0) hgt hhi (by norm_num)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hmb ⊢
    exact ⟨hmb, hz⟩
  have hm1 := one_le_analyticOrderNatAt_of_entire
    (fun z => differentiableAt_LFunction χ z (.inr hχ))
    (LFunction_apply_one_ne_zero hχ) hz₁
  have hinv_ge : ∀ β : ℝ, 1 - (1 / 1500000 : ℝ) / L₀ ≤ β → β < 1 →
      (75 / 76 : ℝ) / δ ≤ (((σ : ℂ) + (0 : ℂ) * I - (β : ℂ))⁻¹).re := by
    intro β hlo hhi
    have hgap : σ - β ≤ (76 / 75) * δ := by
      calc σ - β = δ + (1 - β) := by dsimp [σ]; ring
        _ ≤ δ + (1 / 1500000 : ℝ) / L₀ := by linarith
        _ = (76 / 75) * δ := by simp only [δ]; ring
    rw [show (σ : ℂ) + (0 : ℂ) * I - (β : ℂ) = ((σ - β : ℝ) : ℂ) by
        push_cast
        ring,
      ← Complex.ofReal_inv, Complex.ofReal_re, ← one_div]
    calc (75 / 76 : ℝ) / δ = 1 / ((76 / 75) * δ) := by ring
      _ ≤ 1 / (σ - β) := div_le_div_of_nonneg_left zero_le_one (by linarith) hgap
  have hL0 : L₀ ≠ 0 := (by linarith : (0 : ℝ) < L₀).ne'
  have h37 : (37 / 38 : ℝ) / δ = (37 * 20000 / 38 : ℝ) * L₀ := by
    simp only [δ]
    field_simp [hL0]
  have heq : β₁ = β₂ := by
    by_contra hne
    have hne_c : (β₁ : ℂ) ≠ (β₂ : ℂ) := fun h => hne (Complex.ofReal_injective h)
    have hS := re_neg_logDeriv_LFunction_le_of_one_lt_re hχ hσ1 hσ2 0 {(β₁ : ℂ), (β₂ : ℂ)}
      fun z hzm => by
        rcases Finset.mem_insert.mp hzm with rfl | hzm2
        · exact hball β₁ hβ₁ hβ₁_lt hz₁
        · obtain rfl := Finset.mem_singleton.mp hzm2
          exact hball β₂ hβ₂ hβ₂_lt hz₂
    have hm2 := one_le_analyticOrderNatAt_of_entire
      (fun z => differentiableAt_LFunction χ z (.inr hχ))
      (LFunction_apply_one_ne_zero hχ) hz₂
    have hi1 := hinv_ge β₁ hβ₁ hβ₁_lt
    have hi2 := hinv_ge β₂ hβ₂ hβ₂_lt
    have hpos_i : (0 : ℝ) < (75 / 76 : ℝ) / δ := by positivity
    have hsum : (150 / 76 : ℝ) / δ ≤
        ∑ ρ ∈ ({(β₁ : ℂ), (β₂ : ℂ)} : Finset ℂ),
          (analyticOrderNatAt (LFunction χ) ρ : ℝ) * (((σ : ℂ) + (0 : ℂ) * I - ρ)⁻¹).re := by
      rw [Finset.sum_pair hne_c]
      have h1 := hi1.trans (le_mul_of_one_le_left (hpos_i.trans_le hi1).le hm1)
      have h2 := hi2.trans (le_mul_of_one_le_left (hpos_i.trans_le hi2).le hm2)
      calc (150 / 76 : ℝ) / δ = (75 / 76 : ℝ) / δ + (75 / 76 : ℝ) / δ := by ring
        _ ≤ _ := add_le_add h1 h2
    simp only [zero_mul, add_zero] at hsum
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, abs_zero] at hS
    have hS' : (-deriv (LFunction χ) (σ : ℂ) / LFunction χ (σ : ℂ)).re ≤
        1746 * L₀ - (150 / 76 : ℝ) / δ :=
      hS.trans (sub_le_sub le_rfl hsum)
    have hdiff : (37 / 38 : ℝ) / δ = (150 / 76 : ℝ) / δ - 1 / δ := by ring
    have hcontra : (37 / 38 : ℝ) / δ ≤ 4850 * L₀ := by linarith [h1c, hb1, hS', hdiff]
    linarith
  refine ⟨heq, ?_⟩
  have hlt2 : analyticOrderNatAt (LFunction χ) β₁ < 2 := by
    by_contra hge2
    have hm2 : (2 : ℝ) ≤ (analyticOrderNatAt (LFunction χ) β₁ : ℝ) := by
      exact_mod_cast not_lt.mp hge2
    have hS := re_neg_logDeriv_LFunction_le_of_one_lt_re hχ hσ1 hσ2 0 {(β₁ : ℂ)}
      fun z hzm => by
        obtain rfl := Finset.mem_singleton.mp hzm
        exact hball β₁ hβ₁ hβ₁_lt hz₁
    simp only [Finset.sum_singleton, Complex.ofReal_zero, zero_mul, add_zero, zero_add,
      abs_zero] at hS
    have hi1 := hinv_ge β₁ hβ₁ hβ₁_lt
    simp only [zero_mul, add_zero] at hi1
    have hpos_i : (0 : ℝ) < (75 / 76 : ℝ) / δ := by positivity
    have hterm : (150 / 76 : ℝ) / δ ≤
        (analyticOrderNatAt (LFunction χ) β₁ : ℝ) * (((σ : ℂ) - (β₁ : ℂ))⁻¹).re := by
      have hp : (0 : ℝ) < (((σ : ℂ) - (β₁ : ℂ))⁻¹).re := hpos_i.trans_le hi1
      calc (150 / 76 : ℝ) / δ = 2 * ((75 / 76 : ℝ) / δ) := by ring
        _ ≤ 2 * (((σ : ℂ) - (β₁ : ℂ))⁻¹).re := mul_le_mul_of_nonneg_left hi1 zero_le_two
        _ ≤ (analyticOrderNatAt (LFunction χ) β₁ : ℝ) * (((σ : ℂ) - (β₁ : ℂ))⁻¹).re :=
            mul_le_mul_of_nonneg_right hm2 hp.le
    have hdiff : (37 / 38 : ℝ) / δ = (150 / 76 : ℝ) / δ - 1 / δ := by ring
    have hcontra : (37 / 38 : ℝ) / δ ≤ 4850 * L₀ := by linarith
    linarith
  have hm1_nat : 1 ≤ analyticOrderNatAt (LFunction χ) β₁ := by exact_mod_cast hm1
  omega

private lemma exceptional_zero_distinct_char_contra {N : ℕ} [NeZero N]
    {χ₁ χ₂ : DirichletCharacter ℂ N} (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1)
    (hq₁ : χ₁ ^ 2 = 1) (hq₂ : χ₂ ^ 2 = 1) (hne : χ₁ ≠ χ₂) {β₁ β₂ : ℝ}
    (hβ₁ : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * 2) ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₂ : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * 2) ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hz₁ : LFunction χ₁ β₁ = 0) (hz₂ : LFunction χ₂ β₂ = 0) : False := by
  set L₀ : ℝ := Real.log ((N : ℝ) * 2)
  have hL₀ : (1 / 2 : ℝ) ≤ L₀ := by simpa using half_le_log_mod_mul_add N 0
  set δ : ℝ := 1 / (20000 * L₀)
  set σ : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 3 / 2 := by
    have : δ ≤ 1 / 10000 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hprod_ne : χ₁ * χ₂ ≠ 1 := fun h => hne (by
    calc χ₁ = χ₁ * 1 := (mul_one χ₁).symm
      _ = χ₁ * (χ₂ * χ₂) := by rw [← sq, hq₂]
      _ = (χ₁ * χ₂) * χ₂ := (mul_assoc _ _ _).symm
      _ = χ₂ := by rw [h, one_mul])
  have h2q := re_neg_logDeriv_LFunction_two_quad_nonneg hq₁ hq₂ hσ1
  have hb1 := re_neg_logDeriv_triv_scaled_le (L := L₀) N hδ (by linarith)
    (Real.log_le_log (by norm_num) (by simpa using two_le_mod_mul_add N 0))
  rw [show (1 + δ : ℝ) = σ from rfl] at hb1
  have hball_bd : ∀ {χ : DirichletCharacter ℂ N}, χ ≠ 1 → ∀ {β : ℝ},
      1 - (1 / 1500000 : ℝ) / L₀ ≤ β → β < 1 → LFunction χ β = 0 →
      (-deriv (LFunction χ) σ / LFunction χ σ).re ≤ 1746 * L₀ - (75 / 76 : ℝ) / δ := by
    intro χ hχ β hlo hhi hz
    have hgt := seven_eighths_lt_of_half_le_log hL₀ hlo
    have hball : (β : ℂ) ∈ ball ((3 / 2 : ℝ) + (0 : ℝ) * I) (3 / 4) ∧ LFunction χ β = 0 := by
      have hmb := mem_ball_three_halves_of_near_one (t := 0) (t₀ := 0) hgt hhi (by norm_num)
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at hmb ⊢
      exact ⟨hmb, hz⟩
    have hm := one_le_analyticOrderNatAt_of_entire
      (fun z => differentiableAt_LFunction χ z (.inr hχ))
      (LFunction_apply_one_ne_zero hχ) hz
    have hS := re_neg_logDeriv_LFunction_le_of_one_lt_re hχ hσ1 hσ2 0 {(β : ℂ)}
      fun z hzm => by
        obtain rfl := Finset.mem_singleton.mp hzm
        exact hball
    simp only [Finset.sum_singleton, Complex.ofReal_zero, zero_mul, add_zero, zero_add,
      abs_zero] at hS
    have hgap : σ - β ≤ (76 / 75) * δ := by
      calc σ - β = δ + (1 - β) := by dsimp [σ]; ring
        _ ≤ δ + (1 / 1500000 : ℝ) / L₀ := by linarith
        _ = (76 / 75) * δ := by simp only [δ]; ring
    have hinv : (75 / 76 : ℝ) / δ ≤ (((σ : ℂ) - (β : ℂ))⁻¹).re := by
      rw [show (σ : ℂ) - (β : ℂ) = ((σ - β : ℝ) : ℂ) by
          push_cast
          ring,
        ← Complex.ofReal_inv, Complex.ofReal_re, ← one_div]
      calc (75 / 76 : ℝ) / δ = 1 / ((76 / 75) * δ) := by ring
        _ ≤ 1 / (σ - β) := div_le_div_of_nonneg_left zero_le_one (by linarith) hgap
    have hpos_i : (0 : ℝ) < (75 / 76 : ℝ) / δ := by positivity
    have hp : (0 : ℝ) < (((σ : ℂ) - (β : ℂ))⁻¹).re := hpos_i.trans_le hinv
    linarith [hinv.trans (le_mul_of_one_le_left hp.le hm)]
  have hb2 := hball_bd hχ₁ hβ₁ hβ₁_lt hz₁
  have hb3 := hball_bd hχ₂ hβ₂ hβ₂_lt hz₂
  have hb4 := re_neg_logDeriv_LFunction_le_of_one_lt_re hprod_ne hσ1 hσ2 0 ∅
    fun z hzm => by simp at hzm
  simp only [Finset.sum_empty, sub_zero, Complex.ofReal_zero, zero_mul, add_zero, zero_add,
    abs_zero] at hb4
  have hdiff : (37 / 38 : ℝ) / δ = (75 / 76 : ℝ) / δ + (75 / 76 : ℝ) / δ - 1 / δ := by ring
  have hcontra : (37 / 38 : ℝ) / δ ≤ 8342 * L₀ := by linarith
  have hL0 : L₀ ≠ 0 := (by linarith : (0 : ℝ) < L₀).ne'
  have h37 : (37 / 38 : ℝ) / δ = (37 * 20000 / 38 : ℝ) * L₀ := by
    simp only [δ]
    field_simp [hL0]
  linarith

/-- **Landau's Exceptional-Zero Uniqueness and Simplicity Theorem**: across all Dirichlet
characters `χ` modulo `N`, there is at most one pair `(χ, ρ)` (with `χ ≠ 1 ∨ ρ ≠ 1`) satisfying
`LFunction χ ρ = 0` and `1 - (1 / 1500000) / Real.log (N * (|ρ.im| + 2)) ≤ ρ.re`; any such
pair has `χ ≠ 1`, `χ ^ 2 = 1`, `ρ.im = 0`, `ρ.re < 1`, and simple zero `analyticOrderNatAt = 1`. -/
theorem exceptional_zero_unique_and_simple (N : ℕ) [NeZero N] :
    ∀ (χ₁ χ₂ : DirichletCharacter ℂ N) (ρ₁ ρ₂ : ℂ),
      (χ₁ ≠ 1 ∨ ρ₁ ≠ 1) → (χ₂ ≠ 1 ∨ ρ₂ ≠ 1) →
      LFunction χ₁ ρ₁ = 0 → LFunction χ₂ ρ₂ = 0 →
      1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|ρ₁.im| + 2)) ≤ ρ₁.re →
      1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|ρ₂.im| + 2)) ≤ ρ₂.re →
      χ₁ = χ₂ ∧ ρ₁ = ρ₂ ∧ χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ ρ₁.im = 0 ∧ ρ₁.re < 1 ∧
        analyticOrderNatAt (LFunction χ₁) ρ₁ = 1 := by
  intro χ₁ χ₂ ρ₁ ρ₂ hχs₁ hχs₂ hz₁ hz₂ hre₁ hre₂
  obtain ⟨hχ₁, hq₁, him₁, hlt₁⟩ := exceptional_zero_basics hχs₁ hz₁ hre₁
  obtain ⟨hχ₂, hq₂, him₂, hlt₂⟩ := exceptional_zero_basics hχs₂ hz₂ hre₂
  have hρ₁_eq : ρ₁ = (ρ₁.re : ℂ) := Complex.ext rfl (by simp [him₁])
  have hρ₂_eq : ρ₂ = (ρ₂.re : ℂ) := Complex.ext rfl (by simp [him₂])
  rw [him₁, abs_zero, zero_add] at hre₁
  rw [him₂, abs_zero, zero_add] at hre₂
  rw [hρ₁_eq] at hz₁
  rw [hρ₂_eq] at hz₂
  have hχ_eq : χ₁ = χ₂ := by
    by_contra hne
    exact exceptional_zero_distinct_char_contra hχ₁ hχ₂ hq₁ hq₂ hne hre₁ hlt₁ hre₂ hlt₂ hz₁ hz₂
  subst hχ_eq
  obtain ⟨hβ_eq, hord⟩ := exceptional_zero_same_char_unique hχ₁ hre₁ hlt₁ hre₂ hlt₂ hz₁ hz₂
  have hρ_eq : ρ₁ = ρ₂ := by rw [hρ₁_eq, hρ₂_eq, hβ_eq]
  refine ⟨rfl, hρ_eq, hχ₁, hq₁, him₁, hlt₁, ?_⟩
  simpa [← hρ₁_eq] using hord

/-- **Product form of Landau's Exceptional-Zero Uniqueness**: any two zeros `(χ₁, ρ₁)` and
`(χ₂, ρ₂)` of the family `{LFunction χ | χ mod N}` (away from `χ = 1, ρ = 1`) in
`1 - (1 / 1500000) / log (N * (|ρ.im| + 2)) ≤ ρ.re` coincide, and in particular
`∏ χ : DirichletCharacter ℂ N, LFunction χ ρ` has at most one zero in that region. -/
theorem exists_unique_exceptional_zero_LFunction_prod (N : ℕ) [NeZero N] :
    Set.Subsingleton {p : DirichletCharacter ℂ N × ℂ |
      (p.1 ≠ 1 ∨ p.2 ≠ 1) ∧ LFunction p.1 p.2 = 0 ∧
      1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|p.2.im| + 2)) ≤ p.2.re} ∧
    ∀ ρ₁ ρ₂ : ℂ, ρ₁ ≠ 1 → ρ₂ ≠ 1 →
      (∏ χ : DirichletCharacter ℂ N, LFunction χ ρ₁) = 0 →
      (∏ χ : DirichletCharacter ℂ N, LFunction χ ρ₂) = 0 →
      1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|ρ₁.im| + 2)) ≤ ρ₁.re →
      1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|ρ₂.im| + 2)) ≤ ρ₂.re →
      ρ₁ = ρ₂ := by
  refine ⟨fun p hp q hq => ?_, fun ρ₁ ρ₂ h1 h2 hp1 hp2 hre1 hre2 => ?_⟩
  · have h := exceptional_zero_unique_and_simple N p.1 q.1 p.2 q.2 hp.1 hq.1 hp.2.1 hq.2.1
      hp.2.2 hq.2.2
    exact Prod.ext h.1 h.2.1
  · obtain ⟨χ₁, _, hz₁⟩ := Finset.prod_eq_zero_iff.mp hp1
    obtain ⟨χ₂, _, hz₂⟩ := Finset.prod_eq_zero_iff.mp hp2
    exact (exceptional_zero_unique_and_simple N χ₁ χ₂ ρ₁ ρ₂ (.inr h1) (.inr h2)
      hz₁ hz₂ hre1 hre2).2.1

/-- **Landau–Page Two-Primitive-Quadratic-Characters Theorem**: two distinct nontrivial primitive
quadratic characters `χ₁ mod q₁` and `χ₂ mod q₂` cannot both have real zeros in
`[1 - (1 / 3000000) / log (q₁ * q₂), 1)`. -/
theorem two_primitive_quad_exceptional_zero_free {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive)
    (_hq₁ : χ₁ ^ 2 = 1) (_hq₂ : χ₂ ^ 2 = 1) (hne₁ : χ₁ ≠ 1) (hne₂ : χ₂ ≠ 1)
    (hdiff : (⟨q₁, χ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, χ₂⟩)
    {β₁ β₂ : ℝ} (hβ₁ : LFunction χ₁ β₁ = 0) (hβ₂ : LFunction χ₂ β₂ = 0) :
    min β₁ β₂ < 1 - (1 / 3000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) := by
  by_contra hnot
  have hge := le_min_iff.mp (not_lt.mp hnot)
  set ψ₁ : DirichletCharacter ℂ (q₁ * q₂) := changeLevel (q₁.dvd_mul_right q₂) χ₁
  set ψ₂ : DirichletCharacter ℂ (q₁ * q₂) := changeLevel (q₂.dvd_mul_left q₁) χ₂
  have hψ_ne : ψ₁ ≠ ψ₂ := by
    intro heq
    have hswap : changeLevel (q₂.dvd_mul_right q₁) χ₂ = changeLevel (q₁.dvd_mul_left q₂) χ₁ := by
      refine MulChar.ext fun u => ?_
      let n : ℕ := (u : ZMod (q₂ * q₁)).val
      have hnu : (n : ZMod (q₂ * q₁)) = (u : ZMod (q₂ * q₁)) :=
        ZMod.natCast_zmod_val (u : ZMod (q₂ * q₁))
      have hcop₁ : IsCoprime (n : ℤ) (q₂ * q₁) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          rw [Int.natAbs_natCast]
          exact (ZMod.isUnit_iff_coprime n (q₂ * q₁)).mp (hnu ▸ u.isUnit))
      have hcop₂ : IsCoprime (n : ℤ) (q₁ * q₂) := by simpa [mul_comm] using hcop₁
      have hEqn := congrArg (fun (f : DirichletCharacter ℂ (q₁ * q₂)) => f (n : ℤ)) heq
      rw [show (u : ZMod (q₂ * q₁)) = ((n : ℤ) : ZMod (q₂ * q₁)) by simpa using hnu.symm]
      rw [changeLevel_eq_cast_of_dvd' χ₂ (q₂.dvd_mul_right q₁) hcop₁,
        changeLevel_eq_cast_of_dvd' χ₁ (q₁.dvd_mul_left q₂) hcop₁]
      rw [changeLevel_eq_cast_of_dvd' χ₁ (q₁.dvd_mul_right q₂) hcop₂,
        changeLevel_eq_cast_of_dvd' χ₂ (q₂.dvd_mul_left q₁) hcop₂] at hEqn
      exact hEqn.symm
    have hf₁ : χ₁.FactorsThrough (q₁.gcd q₂) := χ₁.factorsThrough_gcd χ₂ heq
    have hf₂ : χ₂.FactorsThrough (q₂.gcd q₁) := χ₂.factorsThrough_gcd χ₁ hswap
    have hdvd₁ : q₁ ∣ q₂ := by
      have hle : q₁ ≤ q₁.gcd q₂ := by
        rw [← hp₁]
        exact Nat.sInf_le ((mem_conductorSet_iff χ₁).mpr (by rwa [hp₁]))
      have heq_g : q₁ = q₁.gcd q₂ := le_antisymm hle
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q₁)) (q₁.gcd_dvd_left q₂))
      rw [heq_g]
      exact q₁.gcd_dvd_right q₂
    have hdvd₂ : q₂ ∣ q₁ := by
      have hle : q₂ ≤ q₂.gcd q₁ := by
        rw [← hp₂]
        exact Nat.sInf_le ((mem_conductorSet_iff χ₂).mpr (by rwa [hp₂]))
      have heq_g : q₂ = q₂.gcd q₁ := le_antisymm hle
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q₂)) (q₂.gcd_dvd_left q₁))
      rw [heq_g]
      exact q₂.gcd_dvd_right q₁
    have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hdvd₁ hdvd₂
    subst hq_eq
    have hχ_eq : χ₁ = χ₂ := changeLevel_injective (q₁.dvd_mul_right q₁) heq
    exact hdiff (congrArg (Sigma.mk q₁) hχ_eq)
  have hq₁_ge2 : 2 ≤ q₁ := by
    have h1 : q₁ ≠ 1 := fun h => hne₁ (level_one' _ h)
    have hp := Nat.pos_of_ne_zero (NeZero.ne q₁)
    omega
  have hq₂_ge2 : 2 ≤ q₂ := by
    have h1 : q₂ ≠ 1 := fun h => hne₂ (level_one' _ h)
    have hp := Nat.pos_of_ne_zero (NeZero.ne q₂)
    omega
  have hlog_le : Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2) ≤ 2 * Real.log ((q₁ : ℝ) * q₂) := by
    have h1 : (2 : ℝ) ≤ q₁ := by exact_mod_cast hq₁_ge2
    have h2 : (2 : ℝ) ≤ q₂ := by exact_mod_cast hq₂_ge2
    have h4 : (2 : ℝ) ≤ (q₁ : ℝ) * q₂ := by nlinarith
    have hmul : (((q₁ * q₂ : ℕ) : ℝ) * 2) ≤ ((q₁ : ℝ) * q₂) ^ 2 := by
      simp only [Nat.cast_mul]; nlinarith
    calc Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2)
        ≤ Real.log (((q₁ : ℝ) * q₂) ^ 2) := Real.log_le_log (by positivity) hmul
      _ = 2 * Real.log ((q₁ : ℝ) * q₂) := by
        rw [Real.log_pow]
        norm_num
  have hre_from : ∀ β : ℝ, 1 - (1 / 3000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) ≤ β →
      1 - (1 / 1500000 : ℝ) / Real.log (((q₁ * q₂ : ℕ) : ℝ) * (|(β : ℂ).im| + 2)) ≤
        (β : ℂ).re := by
    intro β hβ
    have hL2 : (1 / 2 : ℝ) ≤ Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2) := by
      simpa using half_le_log_mod_mul_add (q₁ * q₂) 0
    have hd : (1 / 3000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) ≤
        (1 / 1500000 : ℝ) / Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2) := by
      calc (1 / 3000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂)
          = (1 / 1500000 : ℝ) / (2 * Real.log ((q₁ : ℝ) * q₂)) := by ring
        _ ≤ (1 / 1500000 : ℝ) / Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2) :=
            div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 1500000)
              (by linarith) hlog_le
    simpa only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, zero_add] using by linarith
  have hψ₁_nz : ψ₁ ≠ 1 := fun h => hne₁ ((changeLevel_eq_one_iff (q₁.dvd_mul_right q₂)).mp h)
  have hψ₂_nz : ψ₂ ≠ 1 := fun h => hne₂ ((changeLevel_eq_one_iff (q₂.dvd_mul_left q₁)).mp h)
  have hz₁' : LFunction ψ₁ β₁ = 0 := by
    rw [LFunction_changeLevel (q₁.dvd_mul_right q₂) χ₁ (.inl hne₁), hβ₁, zero_mul]
  have hz₂' : LFunction ψ₂ β₂ = 0 := by
    rw [LFunction_changeLevel (q₂.dvd_mul_left q₁) χ₂ (.inl hne₂), hβ₂, zero_mul]
  exact hψ_ne (exceptional_zero_unique_and_simple (q₁ * q₂) ψ₁ ψ₂ β₁ β₂
    (.inl hψ₁_nz) (.inl hψ₂_nz) hz₁' hz₂' (hre_from β₁ hge.1) (hre_from β₂ hge.2)).1

end ExceptionalZero

/-! ### Explicit `‖-L'/L(s, χ)‖` upper bounds in the zero-free region -/

section LogDerivNormThreeHalves
open scoped LSeries.notation

private lemma norm_neg_logDeriv_LFunction_three_halves_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖-deriv (LFunction χ) s / LFunction χ s‖ ≤ 1554 := by
  have hs1 : 1 < s.re := by linarith
  rw [neg_logDeriv_LFunction_eq_LSeries χ hs1]
  have hsum_bd := re_neg_logDeriv_LFunction_triv_real_le 1 (by norm_num : (1 : ℝ) < 3 / 2) le_rfl
  rw [DirichletCharacter.LFunction_modOne_eq] at hsum_bd
  have h32 : 1 < (((3 / 2 : ℝ) : ℂ)).re := by norm_num
  have hser : (-deriv riemannZeta (3 / 2 : ℝ) / riemannZeta (3 / 2 : ℝ)).re =
      ∑' n : ℕ, ‖LSeries.term (↗(1 : DirichletCharacter ℂ 1) *
        ↗ArithmeticFunction.vonMangoldt) (3 / 2 : ℝ) n‖ := by
    rw [← DirichletCharacter.LFunction_modOne_eq (χ := 1),
      neg_logDeriv_LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) h32]
    have hts := DirichletCharacter.LSeriesSummable_twist_vonMangoldt
      (1 : DirichletCharacter ℂ 1) h32
    unfold LSeries
    rw [Complex.re_tsum hts]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hunit : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
        rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
      have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, hunit, one_mul]
      have hq : ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((3 / 2 : ℝ) : ℂ)) =
          ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_div]
      rw [hq, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hpos.le _))]
  have hts1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt
    (1 : DirichletCharacter ℂ 1) h32).norm
  have hts := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hle_tsum : ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s‖ ≤
      ∑' n : ℕ, ‖LSeries.term (↗(1 : DirichletCharacter ℂ 1) *
        ↗ArithmeticFunction.vonMangoldt) (3 / 2 : ℝ) n‖ := by
    refine (norm_tsum_le_tsum_norm hts).trans ?_
    refine Summable.tsum_le_tsum (fun n => ?_) hts hts1
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hunit : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
        rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
      have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hχn : ‖χ (n : ZMod N)‖ ≤ 1 := χ.norm_le_one (n : ZMod N)
      simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply, hunit, one_mul, norm_div, norm_mul,
        ArithmeticFunction.vonMangoldt_apply, ← Complex.ofReal_natCast, Complex.norm_real,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re]
      have hpow : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hn1 hs
      calc ‖χ (n : ZMod N)‖ * |ArithmeticFunction.vonMangoldt n| / (n : ℝ) ^ s.re
          ≤ 1 * |ArithmeticFunction.vonMangoldt n| / (n : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hχn (abs_nonneg _))
              (Real.rpow_pos_of_pos hpos _) hpow
        _ = |ArithmeticFunction.vonMangoldt n| / (n : ℝ) ^ (3 / 2 : ℝ) := by ring
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  linarith [hle_tsum, hser, hsum_bd, hlog2, show (3 / 2 - 1 : ℝ)⁻¹ = 2 by norm_num]

end LogDerivNormThreeHalves

section LogDerivNormBounds

/-- **General local `‖-L'/L(s, χ)‖` upper bound**: if `χ ≠ 1`, `0 < ε ≤ 1 / 4`, every zero `z`
of `LFunction χ` inside `ball ((3 / 2 : ℝ) + s.im * I) (3 / 4)` satisfies `z.re ≤ 1 - ε`, and
`1 - ε / 2 ≤ s.re`, then
`‖-deriv (LFunction χ) s / LFunction χ s‖ ≤ 3618 * log (N * (|s.im| + 2)) / ε`. -/
theorem norm_neg_logDeriv_LFunction_le_of_zeroFree {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hs : 1 - ε / 2 ≤ s.re)
    (hzeros : ∀ z ∈ ball ((3 / 2 : ℝ) + (s.im : ℂ) * I) (3 / 4), LFunction χ z = 0 → z.re ≤ 1 - ε) :
    ‖-deriv (LFunction χ) s / LFunction χ s‖ ≤
      3618 * Real.log ((N : ℝ) * (|s.im| + 2)) / ε := by
  set L : ℝ := Real.log ((N : ℝ) * (|s.im| + 2))
  have hL_half : (1 / 2 : ℝ) ≤ L := half_le_log_mod_mul_add N s.im
  rcases le_or_gt (3 / 2 : ℝ) s.re with hs_ge | hs_lt
  · have h1554 := norm_neg_logDeriv_LFunction_three_halves_le χ hs_ge
    have hLε : (1 : ℝ) ≤ L / ε := (one_le_div hε0).mpr (by linarith)
    calc ‖-deriv (LFunction χ) s / LFunction χ s‖ ≤ 1554 := h1554
      _ ≤ 3618 * 1 := by norm_num
      _ ≤ 3618 * (L / ε) := mul_le_mul_of_nonneg_left hLε (by norm_num)
      _ = 3618 * L / ε := by ring
  · set s₀ : ℂ := (3 / 2 : ℝ) + (s.im : ℂ) * I
    let g : ℂ → ℂ := fun u => LFunction χ (s₀ + u)
    set X : ℝ := (N : ℝ) * (|s.im| + 2)
    set M : ℝ := 41 * X ^ 2
    have hX : 2 ≤ X := two_le_mod_mul_add N s.im
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun u _ =>
      ((differentiableAt_LFunction χ (s₀ + u) (.inr hχ)).comp u
        ((hasDerivAt_id u).const_add s₀).differentiableAt).differentiableWithinAt
    have hg0_ge : (1 / 3 : ℝ) ≤ ‖g 0‖ := by
      simpa [g, s₀] using norm_LFunction_three_halves_ge χ s.im
    have hg0 : g 0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hg_bd : ∀ u ∈ ball (0 : ℂ) 1, ‖g u‖ ≤ M := fun u hu => shifted_strip_norm_le hχ s.im hu
    set w : ℂ := ((s.re - 3 / 2 : ℝ) : ℂ)
    have hw_ball : w ∈ closedBall (0 : ℂ) (5 / 8) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hws : s₀ + w = s := by
      have hre : (s₀ + w).re = s.re := by simp [s₀, w]
      have him : (s₀ + w).im = s.im := by simp [s₀, w]
      exact Complex.ext hre him
    have hsep : ∀ u ∈ ball (0 : ℂ) (3 / 4), g u = 0 → ε / 2 ≤ ‖w - u‖ := fun u hu hgu => by
      have hz_ball : s₀ + u ∈ ball s₀ (3 / 4) := by
        simpa [mem_ball, dist_eq_norm] using hu
      have hz_re : (s₀ + u).re ≤ 1 - ε := hzeros (s₀ + u) hz_ball hgu
      have hre_diff : ε / 2 ≤ w.re - u.re := by
        have h1 : (s₀ + u).re = 3 / 2 + u.re := by simp [s₀]
        have h2 : w.re = s.re - 3 / 2 := by simp [w]
        linarith
      exact hre_diff.trans (by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm (w - u)).trans' (le_abs_self _))
    have hld := norm_neg_logDeriv_le_of_ball hg_diff hg0 hg_bd hw_ball
      (half_pos hε0) (by linarith) hsep
    have hderiv : deriv g w = deriv (LFunction χ) s := by
      rw [← hws]
      exact deriv_comp_add (LFunction χ) s₀ w (differentiableAt_LFunction χ (s₀ + w) (.inr hχ))
    have hlog_bd : Real.log (M / ‖g 0‖) ≤ 9 * L := by
      have hdiv : M / ‖g 0‖ ≤ X ^ 9 := by
        calc M / ‖g 0‖ ≤ (41 * X ^ 2) / (1 / 3) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hg0_ge
          _ = 123 * X ^ 2 := by ring
          _ ≤ 2 ^ 7 * X ^ 2 := by nlinarith [sq_nonneg X]
          _ ≤ X ^ 7 * X ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hX 7) (sq_nonneg X)
          _ = X ^ 9 := by ring
      calc Real.log (M / ‖g 0‖) ≤ Real.log (X ^ 9) :=
            Real.log_le_log (div_pos (by positivity) (norm_pos_iff.mpr hg0)) hdiv
        _ = 9 * Real.log X := by
          rw [Real.log_pow]
          norm_num
        _ = 9 * L := rfl
    rw [hderiv, show g w = LFunction χ s by simp [g, hws]] at hld
    calc ‖-deriv (LFunction χ) s / LFunction χ s‖
        ≤ 201 * Real.log (M / ‖g 0‖) / (ε / 2) := hld
      _ ≤ 201 * (9 * L) / (ε / 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bd (by norm_num))
            (by positivity)
      _ = 3618 * L / ε := by ring

/-- **Explicit `O((log (N * (|s.im| + 2)))^2)` upper bound for `‖-L'/L(s, χ)‖`**:
if `χ ≠ 1`, either `χ ^ 2 ≠ 1` or `LFunction χ` has no real zero in
`(1 - (1 / 3000000) / log (N * (|s.im| + 2)), 1)`, and
`1 - (1 / 6000000) / log (N * (|s.im| + 2)) ≤ s.re`, then
`‖-deriv (LFunction χ) s / LFunction χ s‖ ≤ 10854000000 * (Real.log (N * (|s.im| + 2))) ^ 2`. -/
theorem norm_neg_logDeriv_LFunction_le {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hno_ex : χ ^ 2 ≠ 1 ∨ ∀ β : ℝ,
      1 - (1 / 3000000 : ℝ) / Real.log ((N : ℝ) * (|s.im| + 2)) < β → β < 1 →
        LFunction χ β ≠ 0)
    (hs : 1 - (1 / 6000000 : ℝ) / Real.log ((N : ℝ) * (|s.im| + 2)) ≤ s.re) :
    ‖-deriv (LFunction χ) s / LFunction χ s‖ ≤
      10854000000 * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by
  set L : ℝ := Real.log ((N : ℝ) * (|s.im| + 2))
  have hL_half : (1 / 2 : ℝ) ≤ L := half_le_log_mod_mul_add N s.im
  set ε : ℝ := (1 / 3000000 : ℝ) / L
  have hε0 : 0 < ε := div_pos (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 4 := by
    calc ε = (1 / 3000000 : ℝ) / L := rfl
      _ ≤ (1 / 3000000 : ℝ) / (1 / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_half
      _ ≤ 1 / 4 := by norm_num
  have hzeros : ∀ z ∈ ball ((3 / 2 : ℝ) + (s.im : ℂ) * I) (3 / 4), LFunction χ z = 0 →
      z.re ≤ 1 - ε := by
    intro z hz hgz
    by_contra hgt
    have hz_gt : 1 - ε < z.re := not_le.mp hgt
    have hz_lt1 : z.re < 1 := by
      by_contra hge
      exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (not_lt.mp hge) hgz
    have hlogz : Real.log ((N : ℝ) * (|z.im| + 2)) ≤ 2 * L := by
      rw [mem_ball, dist_eq_norm] at hz
      have him : |z.im - s.im| < 3 / 4 := by
        have h1 : |z.im - s.im| ≤ ‖z - ((3 / 2 : ℝ) + (s.im : ℂ) * I)‖ := by
          simpa using Complex.abs_im_le_norm (z - ((3 / 2 : ℝ) + (s.im : ℂ) * I))
        exact h1.trans_lt hz
      have him_bd : |z.im| + 2 ≤ 2 * (|s.im| + 2) := by
        have htri : |z.im| ≤ |z.im - s.im| + |s.im| := by
          calc |z.im| = |(z.im - s.im) + s.im| := by ring_nf
            _ ≤ |z.im - s.im| + |s.im| := abs_add_le _ _
        linarith [abs_nonneg s.im]
      have hX := two_le_mod_mul_add N s.im
      have hmul : (N : ℝ) * (|z.im| + 2) ≤ ((N : ℝ) * (|s.im| + 2)) ^ 2 := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        calc (N : ℝ) * (|z.im| + 2) ≤ (N : ℝ) * (2 * (|s.im| + 2)) :=
              mul_le_mul_of_nonneg_left him_bd hN
          _ = 2 * ((N : ℝ) * (|s.im| + 2)) := by ring
          _ ≤ ((N : ℝ) * (|s.im| + 2)) ^ 2 := by nlinarith
      have hposz : 0 < (N : ℝ) * (|z.im| + 2) := by
        have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
        positivity
      calc Real.log ((N : ℝ) * (|z.im| + 2)) ≤ Real.log (((N : ℝ) * (|s.im| + 2)) ^ 2) :=
            Real.log_le_log hposz hmul
        _ = 2 * Real.log ((N : ℝ) * (|s.im| + 2)) := by
          rw [Real.log_pow]
          norm_num
        _ = 2 * L := rfl
    have hz_zf : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|z.im| + 2)) ≤ z.re := by
      have hd : (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|z.im| + 2)) ≥ ε := by
        calc ε = (1 / 1500000 : ℝ) / (2 * L) := by simp only [ε]; ring
          _ ≤ (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|z.im| + 2)) :=
              div_le_div_of_nonneg_left (by norm_num)
                (by linarith [half_le_log_mod_mul_add N z.im]) hlogz
      linarith
    by_cases him0 : z.im = 0
    · rcases hno_ex with hsq | hno
      · exact LFunction_ne_zero_of_zeroFreeRegion hχ (.inl hsq) hz_zf hgz
      · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
        rw [hz_eq] at hgz
        exact hno z.re hz_gt hz_lt1 hgz
    · exact LFunction_ne_zero_of_zeroFreeRegion hχ (.inr him0) hz_zf hgz
  have hbd := norm_neg_logDeriv_LFunction_le_of_zeroFree hχ hε0 hε1
    (by have : ε / 2 = (1 / 6000000 : ℝ) / L := by simp only [ε]; ring
        linarith) hzeros
  have hL0 : L ≠ 0 := (by linarith : (0 : ℝ) < L).ne'
  calc ‖-deriv (LFunction χ) s / LFunction χ s‖
      ≤ 3618 * L / ε := hbd
    _ = 10854000000 * L ^ 2 := by
      simp only [ε]
      field_simp [hL0]
      ring

end LogDerivNormBounds

/-! ### Non-vacuity check with `ZMod.χ₄` -/

private example :
    let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    χ₄ ≠ 1 ∧ χ₄ ^ 2 = 1 ∧
      LFunction χ₄ ((1 : ℂ) + (1 : ℂ) * I) ≠ 0 := by
  let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hne : χ₄ ≠ 1 := by
    intro h1
    have hval := congrArg (fun (f : DirichletCharacter ℂ 4) => f (3 : ZMod 4)) h1
    have hu : IsUnit (3 : ZMod 4) := by decide
    simp [χ₄, ZMod.χ₄, MulChar.one_apply hu] at hval
    norm_num at hval
  have hsq : χ₄ ^ 2 = 1 := by
    refine MulChar.ext fun a => ?_
    have ha_cases : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = 3 := by
      revert a
      decide
    simp only [MulChar.pow_apply' χ₄ two_ne_zero, MulChar.one_apply a.isUnit]
    rcases ha_cases with ha1 | ha3
    · rw [ha1]
      dsimp [χ₄]
      rw [MulChar.ringHomComp_apply]
      norm_num [show ZMod.χ₄ (1 : ZMod 4) = 1 by decide]
    · rw [ha3]
      dsimp [χ₄]
      rw [MulChar.ringHomComp_apply]
      norm_num [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]
  refine ⟨hne, hsq, LFunction_ne_zero_of_zeroFreeRegion hne
    (.inr (by simp : ((1 : ℂ) + (1 : ℂ) * I).im ≠ 0)) ?_⟩
  have hL := half_le_log_mod_mul_add 4 1
  norm_num at hL
  have hpos : (0 : ℝ) < (1 / 1500000 : ℝ) / Real.log 12 := div_pos (by norm_num) (by linarith)
  simpa using by linarith

end Cslib.ForMathlib.NumberTheory.DirichletL
