/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct
public import CslibFrontier.Foundations.NumberTheory.HadamardLogDerivative
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.ZetaZeros

import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofStrip
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.CriticalLineDecay
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Crude Riemann Zeta Zero Counting and Kadiri Vertical-Tail Bounds

This module formalizes the vertical-strip polynomial bound for `(s - 1) * ζ(s)` across the
critical strip, Jensen's unit-strip zero count `N(T + 1) - N(T) = O(log T)`, the global
zero-counting bound `N(T) = O(T log T)` ([Hadamard1893], Part III §37, p. 214; [Kadiri2005],
§4 eq. (33) on p. 24), and the vertical-tail reciprocal-square zero sum bound of [Kadiri2005],
§4 Lemma 4.3 (pp. 23–25).

## Main declarations

* `Cslib.ForMathlib.NumberTheory.norm_lfunctionTrivChar₁_le_on_strip`: polynomial vertical-strip
  bound `‖(s - 1) * ζ(s)‖ ≤ 92 * (4 + |s.im|) ^ 3` on `-1 / 2 ≤ s.re ≤ 9 / 2`.
* `Cslib.ForMathlib.NumberTheory.zetaUnitStripZeroCount`: multiplicity-weighted zero count of `ζ`
  in `{z | 0 < z.re < 1 ∧ t ≤ z.im ≤ t + 1}`.
* `Cslib.ForMathlib.NumberTheory.zetaUnitStripZeroCount_le`: explicit unit-strip zero bound
  `(zetaUnitStripZeroCount t : ℝ) ≤ 142 * Real.log (|t| + 2)` for all `t : ℝ`.
* `Cslib.ForMathlib.NumberTheory.zetaZeroCount`: multiplicity-weighted critical-strip zero count
  `N(T)` for `0 < z.im ≤ T`.
* `Cslib.ForMathlib.NumberTheory.zetaZeroCount_le_explicit` and `zetaZeroCount_le`: global bound
  `(zetaZeroCount T : ℝ) ≤ 639 * T * Real.log T` (`2 ≤ T`).
* `Cslib.ForMathlib.NumberTheory.tsum_inv_sq_im_sub_le`: Kadiri (2005) Lemma 4.3 bound
  `∑' ρ : |γ - t| ≥ 1, 1 / (γ - t) ^ 2 ≤ C * Real.log (|t| + 2)`.
-/

public section

open scoped Complex Real Topology
open Complex Filter Metric Cslib.ForMathlib.Complex

namespace Cslib.ForMathlib.NumberTheory

/-! ## Vertical-strip polynomial bound for `(s - 1) * ζ(s)` -/

private theorem norm_cos_pi_half_mul_le_exp (u : ℂ) :
    ‖Complex.cos ((Real.pi : ℂ) * u / 2)‖ ≤ Real.exp (Real.pi * |u.im| / 2) := by
  rw [Complex.cos]
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  have hre1 : ((Real.pi : ℂ) * u / 2 * Complex.I).re ≤ Real.pi * |u.im| / 2 := by
    have h1 : ((Real.pi : ℂ) * u / 2 * Complex.I).re = -(Real.pi / 2) * u.im := by
      simp [Complex.mul_re]
      ring
    rw [h1]
    nlinarith [neg_le_abs u.im]
  have hre2 : (-((Real.pi : ℂ) * u / 2) * Complex.I).re ≤ Real.pi * |u.im| / 2 := by
    have h2 : (-((Real.pi : ℂ) * u / 2) * Complex.I).re = (Real.pi / 2) * u.im := by
      simp [Complex.mul_re]
      ring
    rw [h2]
    nlinarith [le_abs_self u.im]
  calc
    ‖(Complex.exp ((Real.pi : ℂ) * u / 2 * Complex.I) +
        Complex.exp (-((Real.pi : ℂ) * u / 2) * Complex.I)) / 2‖
        = ‖Complex.exp ((Real.pi : ℂ) * u / 2 * Complex.I) +
            Complex.exp (-((Real.pi : ℂ) * u / 2) * Complex.I)‖ / 2 := by
          rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp ((Real.pi : ℂ) * u / 2 * Complex.I)‖ +
          ‖Complex.exp (-((Real.pi : ℂ) * u / 2) * Complex.I)‖) / 2 := by
          gcongr
          exact norm_add_le _ _
    _ = (Real.exp ((Real.pi : ℂ) * u / 2 * Complex.I).re +
          Real.exp (-((Real.pi : ℂ) * u / 2) * Complex.I).re) / 2 := by
          rw [Complex.norm_exp, Complex.norm_exp]
    _ ≤ (Real.exp (Real.pi * |u.im| / 2) + Real.exp (Real.pi * |u.im| / 2)) / 2 := by gcongr
    _ = Real.exp (Real.pi * |u.im| / 2) := by ring

private theorem norm_riemannZeta_re_ge_three_halves_le (u : ℂ) (hu_re : 3 / 2 ≤ u.re) :
    ‖riemannZeta u‖ ≤ 4 + |u.im| := by
  have hu1 : u ≠ 1 := fun h => by simp [h] at hu_re; norm_num at hu_re
  have hbd := norm_riemannZeta_le_of_re_pos (by linarith : 0 < u.re) hu1
  have hu_sub1_norm : 1 / 2 ≤ ‖u - 1‖ := by
    have h := Complex.abs_re_le_norm (u - 1)
    have hre : 1 / 2 ≤ (u - 1).re := by
      simp
      linarith
    have habs : (u - 1).re ≤ |(u - 1).re| := le_abs_self _
    linarith
  have hu_sub1_inv : ‖u - 1‖⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hu_sub1_norm
    linarith
  have hu_norm : ‖u‖ ≤ u.re + |u.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im u
    have ha : |u.re| = u.re := abs_of_pos (by linarith)
    linarith
  have hu_div : ‖u‖ / u.re ≤ 1 + (2 / 3) * |u.im| := by
    have hpos : 0 < u.re := by linarith
    have h1 : ‖u‖ / u.re ≤ (u.re + |u.im|) / u.re := div_le_div_of_nonneg_right hu_norm hpos.le
    have h2 : (u.re + |u.im|) / u.re = 1 + |u.im| / u.re := by field_simp [hpos.ne']
    have h3 : |u.im| / u.re ≤ |u.im| / (3 / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg u.im) (by norm_num) hu_re
    linarith
  calc
    ‖riemannZeta u‖ ≤ 1 + ‖u - 1‖⁻¹ + ‖u‖ / u.re := hbd
    _ ≤ 1 + 2 + (1 + (2 / 3) * |u.im|) := by gcongr
    _ ≤ 4 + |u.im| := by linarith [abs_nonneg u.im]

private theorem norm_riemannZeta_neg_half_line {s : ℂ} (hs : s.re = -(1 / 2 : ℝ)) :
    ‖riemannZeta s‖ ≤ (1 + |s.im|) * (4 + |s.im|) := by
  let u : ℂ := 1 - s
  have hu_re : u.re = 3 / 2 := by simp [u, hs]; norm_num
  have hu_im : u.im = -s.im := by simp [u]
  have hu_nat : ∀ n : ℕ, u ≠ -(n : ℂ) := fun n h => by
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re, hu_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu1 : u ≠ 1 := fun h => by simp [h] at hu_re; norm_num at hu_re
  have hs_fe : riemannZeta s =
      2 * (2 * (Real.pi : ℂ)) ^ (-u) * Complex.Gamma u *
        Complex.cos ((Real.pi : ℂ) * u / 2) * riemannZeta u := by
    rw [show s = 1 - u by simp [u]]
    exact riemannZeta_one_sub hu_nat hu1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcpow : ‖(2 * (Real.pi : ℂ)) ^ (-u)‖ = (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by
    have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.neg_re, hu_re]
  have hgam_eq : Complex.Gamma u =
      (1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I) *
        Complex.Gamma (1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I) := by
    have hu_split : u = (1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I) + 1 := by
      apply Complex.ext
      · simp [hu_re]; norm_num
      · simp [hu_im]
    have hne : (1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I) ≠ 0 := fun h => by
      have hre := congrArg Complex.re h
      simp at hre
    rw [hu_split, Complex.Gamma_add_one _ hne]
  have hgam_lin : ‖1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I‖ ≤ 1 + |s.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I)
    have hre : |(1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I).re| = 1 / 2 := by simp
    have him : |(1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I).im| = |s.im| := by simp
    linarith
  have hgam_crit :=
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_vertical_norm_le_exp (-s.im)
  have hcos := norm_cos_pi_half_mul_le_exp u
  rw [hu_im, abs_neg] at hcos
  have hzeta_u : ‖riemannZeta u‖ ≤ 4 + |s.im| := by
    simpa [hu_im, abs_neg] using
      norm_riemannZeta_re_ge_three_halves_le u (by linarith : 3 / 2 ≤ u.re)
  have hpi_const : 2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.sqrt (2 * Real.pi) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add h2pi_pos,
      show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one,
      show 2 * (2 * Real.pi)⁻¹ = Real.pi⁻¹ by field_simp [Real.pi_pos.ne']]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hexp_cancel : Real.exp (-(Real.pi * |-s.im| / 2)) * Real.exp (Real.pi * |s.im| / 2) = 1 := by
    rw [abs_neg, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hs_fe]
  simp only [norm_mul, Complex.norm_ofNat]
  rw [hcpow, hgam_eq, norm_mul]
  calc
    2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) *
        (‖1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I‖ *
          ‖Complex.Gamma (1 / 2 + ((-s.im : ℝ) : ℂ) * Complex.I)‖) *
        ‖Complex.cos ((Real.pi : ℂ) * u / 2)‖ * ‖riemannZeta u‖
        ≤ 2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) *
            ((1 + |s.im|) * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |-s.im| / 2)))) *
            Real.exp (Real.pi * |s.im| / 2) * (4 + |s.im|) := by gcongr
    _ = (2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.sqrt (2 * Real.pi)) *
          (Real.exp (-(Real.pi * |-s.im| / 2)) * Real.exp (Real.pi * |s.im| / 2)) *
          ((1 + |s.im|) * (4 + |s.im|)) := by ring
    _ ≤ 1 * 1 * ((1 + |s.im|) * (4 + |s.im|)) := by rw [hexp_cancel]; gcongr
    _ = (1 + |s.im|) * (4 + |s.im|) := by ring

private theorem norm_lfunctionTrivChar₁_left_line {s : ℂ} (hs : s.re = -(1 / 2 : ℝ)) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤ (4 + |s.im|) ^ 3 := by
  have hs1 : s ≠ 1 := fun h => by simp [h] at hs; norm_num at hs
  have hs_sub1 : ‖s - 1‖ ≤ 4 + |s.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (s - 1)
    have ha : |(s - 1).re| = 3 / 2 := by simp [hs]; norm_num
    have hb : |(s - 1).im| = |s.im| := by simp
    linarith
  have hzeta_s := norm_riemannZeta_neg_half_line hs
  rw [lfunctionTrivChar₁_apply_of_ne_one hs1, norm_mul]
  calc
    ‖s - 1‖ * ‖riemannZeta s‖ ≤ (4 + |s.im|) * ((1 + |s.im|) * (4 + |s.im|)) := by gcongr
    _ ≤ (4 + |s.im|) * ((4 + |s.im|) * (4 + |s.im|)) := by gcongr; linarith
    _ = (4 + |s.im|) ^ 3 := by ring

private theorem norm_lfunctionTrivChar₁_right_line {s : ℂ} (hs : s.re = 9 / 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤ (4 + |s.im|) ^ 3 := by
  have hs1 : s ≠ 1 := fun h => by simp [h] at hs; norm_num at hs
  have hzeta : ‖riemannZeta s‖ ≤ 4 + |s.im| :=
    norm_riemannZeta_re_ge_three_halves_le s (by linarith : 3 / 2 ≤ s.re)
  have hs_sub1 : ‖s - 1‖ ≤ 4 + |s.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (s - 1)
    have ha : |(s - 1).re| = 7 / 2 := by simp [hs]; norm_num
    have hb : |(s - 1).im| = |s.im| := by simp
    linarith
  have hge1 : 1 ≤ 4 + |s.im| := by linarith [abs_nonneg s.im]
  rw [lfunctionTrivChar₁_apply_of_ne_one hs1, norm_mul]
  calc
    ‖s - 1‖ * ‖riemannZeta s‖ ≤ (4 + |s.im|) * (4 + |s.im|) := by gcongr
    _ ≤ (4 + |s.im|) * (4 + |s.im|) * (4 + |s.im|) :=
        le_mul_of_one_le_right (by positivity) hge1
    _ = (4 + |s.im|) ^ 3 := by ring

/-- Polynomial vertical-strip bound `‖LFunctionTrivChar₁ 1 s‖ ≤ 92 * (4 + |s.im|) ^ 3` on the
strip `-1 / 2 ≤ s.re ≤ 9 / 2`, proved via Phragmén–Lindelöf strip convexity from `ZetaFiniteOrder`
and boundary bounds on `Re s = -1 / 2` and `Re s = 9 / 2`. -/
theorem norm_lfunctionTrivChar₁_le_on_strip {s : ℂ} (hlo : -(1 / 2 : ℝ) ≤ s.re)
    (hhi : s.re ≤ 9 / 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤ 92 * (4 + |s.im|) ^ 3 := by
  have hgrowth : ∃ M B : ℝ, ∀ z : ℂ, -(1 / 2 : ℝ) < z.re ∧ z.re < 9 / 2 →
      ‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ ≤ M * Real.exp (B * (1 + |z.im|) ^ 2) := by
    obtain ⟨C, hCpos, hC⟩ := zeta_minus_pole_entire_growth 1 zero_lt_one
    refine ⟨1, 36 * C, fun z hz => ?_⟩
    have hz_re : |z.re| ≤ 9 / 2 := abs_le.mpr ⟨by linarith [hz.1], hz.2.le⟩
    have hz_norm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have h1z : 1 + ‖z‖ ≤ 6 * (1 + |z.im|) := by linarith [abs_nonneg z.im]
    have hsq : (1 + ‖z‖) ^ (1 + (1 : ℝ)) ≤ 36 * (1 + |z.im|) ^ 2 := by
      rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h0 : 0 ≤ 1 + ‖z‖ := by positivity
      have h1 : 0 ≤ 1 + |z.im| := by positivity
      nlinarith
    rw [one_mul]
    refine (hC z).trans (Real.exp_le_exp.mpr ?_)
    calc
      C * (1 + ‖z‖) ^ (1 + (1 : ℝ)) ≤ C * (36 * (1 + |z.im|) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hCpos.le
      _ = 36 * C * (1 + |z.im|) ^ 2 := by ring
  have hstrip := norm_le_on_closed_strip_of_polynomial_boundary
    (a := -(1 / 2 : ℝ)) (b := 9 / 2) (r := 4) (H := 1) (k := 3)
    (by norm_num) (by norm_num)
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).diffContOnCl
    hgrowth
    (fun z hz => by simpa using norm_lfunctionTrivChar₁_left_line hz)
    (fun z hz => by simpa using norm_lfunctionTrivChar₁_right_line hz)
    s ⟨hlo, hhi⟩
  have hconst : (2 * (1 + (9 / 2 - -(1 / 2 : ℝ)) / 4)) ^ (3 : ℕ) * 1 ≤ 92 := by norm_num
  exact hstrip.trans (mul_le_mul_of_nonneg_right hconst (by positivity))

/-! ## Multiplicity-weighted zero counts and Jensen box bound -/

/-- Number of nontrivial zeros of `riemannZeta` (counted with multiplicity) in the unit-height
critical-strip box `{z : ℂ | 0 < z.re ∧ z.re < 1 ∧ t ≤ z.im ∧ z.im ≤ t + 1}`. -/
noncomputable def zetaUnitStripZeroCount (t : ℝ) : ℕ :=
  ∑ᶠ z : ℂ, if t ≤ z.im ∧ z.im ≤ t + 1 then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
  else 0

/-- Defining equation for `zetaUnitStripZeroCount`. -/
theorem zetaUnitStripZeroCount_def (t : ℝ) :
    zetaUnitStripZeroCount t =
      ∑ᶠ z : ℂ, if t ≤ z.im ∧ z.im ≤ t + 1 then
        (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
      else 0 := by
  unfold zetaUnitStripZeroCount
  rfl

/-- Number `N(T)` of nontrivial zeros of `riemannZeta` (counted with multiplicity) with
`0 < z.re < 1` and `0 < z.im ≤ T`. -/
noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  ∑ᶠ z : ℂ, if 0 < z.im ∧ z.im ≤ T then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
  else 0

/-- Defining equation for `zetaZeroCount`. -/
theorem zetaZeroCount_def (T : ℝ) :
    zetaZeroCount T =
      ∑ᶠ z : ℂ, if 0 < z.im ∧ z.im ≤ T then
        (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
      else 0 := by
  unfold zetaZeroCount
  rfl

private theorem divisor_strip_ne_zero_iff {z : ℂ} :
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat ≠ 0 →
      0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 := by
  intro hne
  have hd_ne : MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z ≠ 0 :=
    fun h => hne (by simp [h])
  have hz_mem : z ∈ {w : ℂ | 0 < w.re ∧ w.re < 1} :=
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1}).supportWithinDomain hd_ne
  have hana : AnalyticOnNhd ℂ riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} :=
    analyticOn_riemannZeta.mono fun w hw h1 => by
      have hw1 : w = 1 := Set.mem_singleton_iff.mp h1
      rw [hw1] at hw
      exact absurd hw.2 (by norm_num)
  have hord_eq := divisor_eq_analyticOrderNatAt hana hz_mem
  have hord_ne : analyticOrderNatAt riemannZeta z ≠ 0 := by
    intro h0
    apply hne
    rw [hord_eq, h0]
    rfl
  exact ⟨hz_mem.1, hz_mem.2, apply_eq_zero_of_analyticOrderNatAt_ne_zero hord_ne⟩

private theorem compact_reProdIm_Icc (a b c d : ℝ) :
    IsCompact (Set.Icc a b ×ℂ Set.Icc c d) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨IsClosed.reProdIm isClosed_Icc isClosed_Icc,
      Bornology.IsBounded.reProdIm (Metric.isBounded_Icc a b) (Metric.isBounded_Icc c d)⟩

private theorem finite_support_strip_box {a b : ℝ} :
    (Function.support fun z : ℂ => if a ≤ z.im ∧ z.im ≤ b then
      (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
    else 0).Finite := by
  have hfin := (compact_reProdIm_Icc 0 1 a b).inter_riemannZetaZeros_finite
  refine hfin.subset fun z hz => ?_
  rw [Function.mem_support] at hz
  split_ifs at hz with him
  · obtain ⟨h0, h1, hζ⟩ := divisor_strip_ne_zero_iff hz
    exact ⟨⟨⟨h0.le, h1.le⟩, him⟩, hζ⟩
  · exact absurd rfl hz

private theorem finite_support_zeroCount (T : ℝ) :
    (Function.support fun z : ℂ => if 0 < z.im ∧ z.im ≤ T then
      (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
    else 0).Finite := by
  have hfin := (compact_reProdIm_Icc 0 1 0 (max 0 T)).inter_riemannZetaZeros_finite
  refine hfin.subset fun z hz => ?_
  rw [Function.mem_support] at hz
  split_ifs at hz with him
  · obtain ⟨h0, h1, hζ⟩ := divisor_strip_ne_zero_iff hz
    exact ⟨⟨⟨h0.le, h1.le⟩, ⟨him.1.le, him.2.trans (le_max_right _ _)⟩⟩, hζ⟩
  · exact absurd rfl hz

/-- `zetaZeroCount T = 0` for `T ≤ 0`. -/
theorem zetaZeroCount_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    zetaZeroCount T = 0 := by
  rw [zetaZeroCount_def]
  have hzero : (fun z : ℂ => if 0 < z.im ∧ z.im ≤ T then
      (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
    else 0) = fun _ => 0 := by
    ext z
    split_ifs with h
    · exfalso
      linarith [h.1, h.2]
    · rfl
  rw [hzero, finsum_zero]

/-- Monotonicity of `zetaZeroCount`. -/
theorem zetaZeroCount_mono {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zetaZeroCount T₁ ≤ zetaZeroCount T₂ := by
  rw [zetaZeroCount_def, zetaZeroCount_def]
  refine finsum_le_finsum (finite_support_zeroCount T₁) (finite_support_zeroCount T₂) fun z => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.trans hT⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Unit-interval increment bound `N(T + 1) - N(T) ≤ zetaUnitStripZeroCount T`. -/
theorem zetaZeroCount_add_one_sub_le (T : ℝ) :
    zetaZeroCount (T + 1) - zetaZeroCount T ≤ zetaUnitStripZeroCount T := by
  rw [Nat.sub_le_iff_le_add, add_comm (zetaUnitStripZeroCount T) (zetaZeroCount T),
    zetaZeroCount_def, zetaZeroCount_def, zetaUnitStripZeroCount_def,
    ← finsum_add_distrib (finite_support_zeroCount T) finite_support_strip_box]
  refine finsum_le_finsum (finite_support_zeroCount (T + 1))
    (((finite_support_zeroCount T).union (finite_support_strip_box (a := T) (b := T + 1))).subset
      (Function.support_add _ _)) fun z => ?_
  by_cases h1 : 0 < z.im ∧ z.im ≤ T + 1
  · by_cases h2 : 0 < z.im ∧ z.im ≤ T
    · simp [h1, h2]
    · have h3 : T ≤ z.im ∧ z.im ≤ T + 1 := by
        have hnot : ¬ z.im ≤ T := fun hle => h2 ⟨h1.1, hle⟩
        exact ⟨(lt_of_not_ge hnot).le, h1.2⟩
      simp [h1, h3]
  · simp [h1]

private theorem norm_riemannZeta_two_add_ge (t : ℝ) :
    1 / 3 ≤ ‖riemannZeta (2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I)‖ := by
  let c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I
  have hc_re : c.re = 2 := by simp [c]
  have hzeta_sum : riemannZeta c = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ c :=
    zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith : 1 < c.re)
  have hterm_norm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ c‖ = 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_div, norm_one]
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hc_re]
    norm_num
  have hreal_sum : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, div_zero, sub_zero,
      Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hs_norm : Summable (fun n : ℕ => ‖1 / ((n : ℂ) + 1) ^ c‖) := by
    simp_rw [hterm_norm]
    exact hreal_sum.summable
  have hsplit_complex : riemannZeta c = 1 + ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c := by
    rw [hzeta_sum, hs_norm.of_norm.tsum_eq_zero_add]
    simp
  have hsplit_real :
      ∑' n : ℕ, (1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
    have htot := hreal_sum.tsum_eq
    rw [hreal_sum.summable.tsum_eq_zero_add] at htot
    simp only [Nat.cast_zero, zero_add, one_pow, div_one, Nat.cast_add, Nat.cast_one] at htot ⊢
    linarith
  have htail_norm : ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have hsum_tail : Summable (fun n : ℕ => ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c‖) := by
      simp_rw [show ∀ n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c‖ =
        1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 from fun n => hterm_norm (n + 1)]
      exact (summable_nat_add_iff 1).mpr hreal_sum.summable
    refine (norm_tsum_le_tsum_norm hsum_tail).trans_eq ?_
    simp_rw [show ∀ n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c‖ =
      1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 from fun n => hterm_norm (n + 1)]
    exact hsplit_real
  have hpi_bd : Real.pi ^ 2 / 6 - 1 < 2 / 3 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpos : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hsub : 1 - ‖riemannZeta c - 1‖ ≤ ‖riemannZeta c‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖riemannZeta c‖ + ‖riemannZeta c - 1‖ := by
      simpa using norm_sub_le (riemannZeta c) (riemannZeta c - 1)
    rw [norm_one] at htri
    linarith
  have heq_tail : riemannZeta c - 1 = ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c := by
    linear_combination hsplit_complex
  rw [heq_tail] at hsub
  linarith

private theorem norm_lfunctionTrivChar₁_center_ge (t : ℝ) :
    1 / 3 ≤ ‖DirichletCharacter.LFunctionTrivChar₁ 1 (2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I)‖ := by
  let c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I
  have hc_re : c.re = 2 := by simp [c]
  have hc1 : c ≠ 1 := fun h => by simp [h] at hc_re
  have hc1_ge : 1 ≤ ‖c - 1‖ := by
    have hre : (c - 1).re = 1 := by simp [c]; norm_num
    have h := Complex.abs_re_le_norm (c - 1)
    rwa [hre, abs_one] at h
  have hzeta_ge := norm_riemannZeta_two_add_ge t
  rw [lfunctionTrivChar₁_apply_of_ne_one hc1, norm_mul]
  exact le_trans (by norm_num) (mul_le_mul hc1_ge hzeta_ge (by norm_num) (norm_nonneg _))

private theorem unit_strip_box_subset_closedBall {t : ℝ} {z : ℂ} (hz0 : 0 < z.re)
    (hz1 : z.re < 1) (ht0 : t ≤ z.im) (ht1 : z.im ≤ t + 1) :
    z ∈ Metric.closedBall (2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I) |(11 / 5 : ℝ)| := by
  let c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I
  have hr : |(11 / 5 : ℝ)| = 11 / 5 := abs_of_pos (by norm_num)
  rw [hr, Metric.mem_closedBall, Complex.dist_eq]
  have hre : (z - c).re ^ 2 ≤ 4 := by
    have h1 : (z - c).re = z.re - 2 := by simp [c]
    rw [h1]
    nlinarith
  have him : (z - c).im ^ 2 ≤ 1 / 4 := by
    have h2 : (z - c).im = z.im - (t + 1 / 2) := by simp [c]
    rw [h2]
    nlinarith
  have hns : ‖z - c‖ ^ 2 ≤ (11 / 5 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    linarith
  nlinarith [norm_nonneg (z - c)]

private theorem divisor_lfunctionTrivChar₁_eq_strip {c : ℂ} {r : ℝ} {z : ℂ}
    (hzU : 0 < z.re ∧ z.re < 1) (hzB : z ∈ Metric.closedBall c |r|) :
    ((MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat : ℝ) =
      (MeromorphicOn.divisor (DirichletCharacter.LFunctionTrivChar₁ 1)
        (Metric.closedBall c |r|) z : ℝ) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hana_zeta : AnalyticOnNhd ℂ riemannZeta U :=
    analyticOn_riemannZeta.mono fun w hw h1 => by
      have hw1 : w = 1 := Set.mem_singleton_iff.mp h1
      rw [hw1] at hw
      exact absurd hw.2 (by norm_num)
  have hana_L : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1)
      (Metric.closedBall c |r|) :=
    (analyticOnNhd_univ_iff_differentiable.mpr
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1)).mono (Set.subset_univ _)
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hzU; norm_num at hzU)
  have heq : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 z] (fun w => w - 1) * riemannZeta := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hzU, fun w hw => ?_⟩
    have hw1 : w ≠ 1 := fun h => by
      rw [h] at hw
      exact absurd hw.2 (by norm_num)
    exact lfunctionTrivChar₁_apply_of_ne_one hw1
  have hd_eq : MeromorphicOn.divisor riemannZeta U z =
      MeromorphicOn.divisor (DirichletCharacter.LFunctionTrivChar₁ 1)
        (Metric.closedBall c |r|) z := by
    have hmul := meromorphicOrderAt_mul_of_ne_zero
      (g := fun w : ℂ => w - 1) (f := riemannZeta) (x := z) (by fun_prop) hz1
    rw [MeromorphicOn.divisor_apply hana_zeta.meromorphicOn hzU,
      MeromorphicOn.divisor_apply hana_L.meromorphicOn hzB,
      meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds), hmul]
  have hnonneg : 0 ≤ MeromorphicOn.divisor riemannZeta U z :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana_zeta z
  rw [← hd_eq]
  exact_mod_cast Int.toNat_of_nonneg hnonneg

private theorem zetaUnitStripZeroCount_le_divisor_sum (t : ℝ) :
    (zetaUnitStripZeroCount t : ℝ) ≤
      (∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunctionTrivChar₁ 1)
        (Metric.closedBall (2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I) |(11 / 5 : ℝ)|) u : ℤ) := by
  let f := DirichletCharacter.LFunctionTrivChar₁ 1
  let c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I
  let r : ℝ := 11 / 5
  have hana_fr : AnalyticOnNhd ℂ f (Metric.closedBall c |r|) :=
    (analyticOnNhd_univ_iff_differentiable.mpr
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1)).mono (Set.subset_univ _)
  let g : ℂ → ℕ := fun z => if t ≤ z.im ∧ z.im ≤ t + 1 then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat else 0
  have hfin_g := finite_support_strip_box (a := t) (b := t + 1)
  have hfin_f : (Function.support (MeromorphicOn.divisor f (Metric.closedBall c |r|))).Finite :=
    hana_fr.meromorphicOn.divisor_support_finite_of_subset
      (isCompact_closedBall c |r|) Set.Subset.rfl
  rw [zetaUnitStripZeroCount_def, finsum_eq_sum _ hfin_g, finsum_eq_sum _ hfin_f]
  push_cast
  have hpt : ∀ z ∈ hfin_g.toFinset,
      (if t ≤ z.im ∧ z.im ≤ t + 1 then
          ((MeromorphicOn.divisor riemannZeta {w | 0 < w.re ∧ w.re < 1} z).toNat : ℝ)
        else 0) =
        (MeromorphicOn.divisor f (Metric.closedBall c |r|) z : ℝ) ∧
        z ∈ hfin_f.toFinset := by
    intro z hz
    have hzs : z ∈ Function.support g := hfin_g.mem_toFinset.mp hz
    rw [Function.mem_support] at hzs
    have him : t ≤ z.im ∧ z.im ≤ t + 1 := by
      by_contra hnot
      exact hzs (by simp [g, hnot])
    have hg_ne : (MeromorphicOn.divisor riemannZeta {w | 0 < w.re ∧ w.re < 1} z).toNat ≠ 0 := by
      simpa [g, him] using hzs
    obtain ⟨hz0, hz1, _⟩ := divisor_strip_ne_zero_iff hg_ne
    have hzB := unit_strip_box_subset_closedBall hz0 hz1 him.1 him.2
    have hdeq := divisor_lfunctionTrivChar₁_eq_strip (c := c) (r := r) ⟨hz0, hz1⟩ hzB
    refine ⟨?_, ?_⟩
    · split_ifs
      exact hdeq
    · rw [Set.Finite.mem_toFinset, Function.mem_support]
      intro hd0
      dsimp only [f] at hd0
      rw [hd0, Int.cast_zero] at hdeq
      exact hg_ne (Nat.cast_eq_zero.mp hdeq)
  calc
    ∑ z ∈ hfin_g.toFinset, (if t ≤ z.im ∧ z.im ≤ t + 1 then
        ((MeromorphicOn.divisor riemannZeta {w | 0 < w.re ∧ w.re < 1} z).toNat : ℝ) else 0)
        = ∑ z ∈ hfin_g.toFinset, (MeromorphicOn.divisor f (Metric.closedBall c |r|) z : ℝ) :=
          Finset.sum_congr rfl fun z hz => (hpt z hz).1
    _ ≤ ∑ z ∈ hfin_f.toFinset, (MeromorphicOn.divisor f (Metric.closedBall c |r|) z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (hpt z hz).2) fun z _ _ => by
            exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana_fr z

private theorem jensen_log_ratio_le (t : ℝ) :
    Real.log (92 * (|t| + 7) ^ 3 / (1 / 3)) / Real.log ((5 / 2) / (11 / 5)) ≤
      142 * Real.log (|t| + 2) := by
  have ht2 : 2 ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hlog2_pos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith)
  have hden_ge : 3 / 25 ≤ Real.log ((5 / 2 : ℝ) / (11 / 5)) := by
    have hlog_le := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 22 / 25)
    have hinv : Real.log ((25 / 22 : ℝ)) = -Real.log (22 / 25) := by
      rw [show (25 / 22 : ℝ) = (22 / 25)⁻¹ by norm_num, Real.log_inv]
    rw [show ((5 / 2 : ℝ) / (11 / 5)) = 25 / 22 by norm_num, hinv]
    linarith
  have ht7 : |t| + 7 ≤ (7 / 2) * (|t| + 2) := by linarith [abs_nonneg t]
  have hpow14 : (12000 : ℝ) ≤ (|t| + 2) ^ (14 : ℕ) := by
    have h1 : (12000 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by norm_num
    exact h1.trans (pow_le_pow_left₀ (by norm_num) ht2 14)
  have harg : 92 * (|t| + 7) ^ 3 / (1 / 3) ≤ (|t| + 2) ^ (17 : ℕ) := by
    calc
      92 * (|t| + 7) ^ 3 / (1 / 3)
          ≤ 92 * ((7 / 2) * (|t| + 2)) ^ 3 / (1 / 3) := by gcongr
      _ = 11833.5 * (|t| + 2) ^ 3 := by ring
      _ ≤ 12000 * (|t| + 2) ^ 3 := by gcongr; norm_num
      _ ≤ (|t| + 2) ^ (14 : ℕ) * (|t| + 2) ^ 3 := by gcongr
      _ = (|t| + 2) ^ (17 : ℕ) := by ring
  have hnum_pos : 0 < 92 * (|t| + 7) ^ 3 / (1 / 3) := by positivity
  have hnum_le : Real.log (92 * (|t| + 7) ^ 3 / (1 / 3)) ≤ 17 * Real.log (|t| + 2) := by
    calc
      Real.log (92 * (|t| + 7) ^ 3 / (1 / 3)) ≤ Real.log ((|t| + 2) ^ (17 : ℕ)) :=
        Real.log_le_log hnum_pos harg
      _ = 17 * Real.log (|t| + 2) := by rw [Real.log_pow]; norm_num
  calc
    Real.log (92 * (|t| + 7) ^ 3 / (1 / 3)) / Real.log ((5 / 2) / (11 / 5))
        ≤ (17 * Real.log (|t| + 2)) / (3 / 25) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
    _ = (425 / 3) * Real.log (|t| + 2) := by ring
    _ ≤ 142 * Real.log (|t| + 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) hlog2_pos.le

/-- Explicit Jensen/Phragmén–Lindelöf unit-strip zero bound:
`(zetaUnitStripZeroCount t : ℝ) ≤ 142 * Real.log (|t| + 2)` for all `t : ℝ`. -/
theorem zetaUnitStripZeroCount_le (t : ℝ) :
    (zetaUnitStripZeroCount t : ℝ) ≤ 142 * Real.log (|t| + 2) := by
  let f := DirichletCharacter.LFunctionTrivChar₁ 1
  let c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * Complex.I
  let r : ℝ := 11 / 5
  let R : ℝ := 5 / 2
  let M : ℝ := 92 * (|t| + 7) ^ 3
  have hR_abs : |R| = R := abs_of_pos (by norm_num)
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ |t| + 7 := by linarith [abs_nonneg t]
    nlinarith [pow_nonneg (by linarith [abs_nonneg t] : 0 ≤ |t| + 7) 2]
  have hfc_ge : 1 / 3 ≤ ‖f c‖ := norm_lfunctionTrivChar₁_center_ge t
  have hfc_ne : f c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hfc_ge; norm_num at hfc_ge
  have hana_f : AnalyticOnNhd ℂ f (Metric.closedBall c |R|) :=
    (analyticOnNhd_univ_iff_differentiable.mpr
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1)).mono (Set.subset_univ _)
  have hbound : ∀ z ∈ Metric.sphere c |R|, ‖f z‖ ≤ M := by
    intro z hz
    rw [hR_abs, Metric.mem_sphere, Complex.dist_eq] at hz
    have hz_re_diff : |z.re - 2| ≤ 5 / 2 := by
      have h := Complex.abs_re_le_norm (z - c)
      simpa [c] using h.trans hz.le
    have hz_im_diff : |z.im - (t + 1 / 2)| ≤ 5 / 2 := by
      have h := Complex.abs_im_le_norm (z - c)
      simpa [c] using h.trans hz.le
    have him_bd : 4 + |z.im| ≤ |t| + 7 := by
      have h1 : |z.im| ≤ |t + 1 / 2| + 5 / 2 := by
        have h := abs_sub_abs_le_abs_sub z.im (t + 1 / 2)
        linarith
      have h2 : |t + 1 / 2| ≤ |t| + 1 / 2 := (abs_add_le t (1 / 2)).trans (by norm_num)
      linarith
    exact (norm_lfunctionTrivChar₁_le_on_strip (by linarith [(abs_le.mp hz_re_diff).1])
      (by linarith [(abs_le.mp hz_re_diff).2])).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) him_bd 3) (by norm_num))
  have hjensen := hana_f.sum_divisor_le (c := c) (r := r) (R := R) (M := M)
    (by rw [abs_of_pos (by norm_num)]; norm_num)
    (by rw [abs_of_pos (by norm_num), hR_abs]; norm_num) hM1 hfc_ne hbound
  have hlog_num : Real.log (M / ‖f c‖) ≤ Real.log (M / (1 / 3)) :=
    Real.log_le_log (div_pos (by positivity) (norm_pos_iff.mpr hfc_ne))
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hfc_ge)
  have hjensen' : ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c |r|) u : ℤ) : ℝ) ≤
      Real.log (M / (1 / 3)) / Real.log (R / r) :=
    hjensen.trans (div_le_div_of_nonneg_right hlog_num (Real.log_pos (by norm_num [R, r])).le)
  exact ((zetaUnitStripZeroCount_le_divisor_sum t).trans hjensen').trans (jensen_log_ratio_le t)

/-! ## Global zero-counting bound `N(T) ≪ T log T` -/

/-- Explicit increment bound `N(T + 1) - N(T) ≤ 284 * Real.log T` for `2 ≤ T`. -/
theorem zetaZeroCount_add_one_sub_cast_le {T : ℝ} (hT : 2 ≤ T) :
    (zetaZeroCount (T + 1) : ℝ) - (zetaZeroCount T : ℝ) ≤ 284 * Real.log T := by
  have hmono : zetaZeroCount T ≤ zetaZeroCount (T + 1) := zetaZeroCount_mono (by linarith)
  have hsub_nat := zetaZeroCount_add_one_sub_le T
  have hsub_real : (zetaZeroCount (T + 1) : ℝ) - (zetaZeroCount T : ℝ) ≤
      (zetaUnitStripZeroCount T : ℝ) := by
    have hcast : ((zetaZeroCount (T + 1) - zetaZeroCount T : ℕ) : ℝ) =
        (zetaZeroCount (T + 1) : ℝ) - (zetaZeroCount T : ℝ) := Nat.cast_sub hmono
    rw [← hcast]
    exact_mod_cast hsub_nat
  have hbox := zetaUnitStripZeroCount_le T
  rw [abs_of_nonneg (by linarith)] at hbox
  have hlog_bd : Real.log (T + 2) ≤ 2 * Real.log T := by
    have hsq : T + 2 ≤ T ^ 2 := by nlinarith
    calc
      Real.log (T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  linarith

private theorem zetaZeroCount_finset_sum_le_box (S : Finset ℂ) (k : ℕ) :
    ∑ z ∈ S, (if (k : ℝ) ≤ z.im ∧ z.im ≤ (k : ℝ) + 1 then
        (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat else 0) ≤
      zetaUnitStripZeroCount k := by
  let gB : ℂ → ℕ := fun z => if (k : ℝ) ≤ z.im ∧ z.im ≤ (k : ℝ) + 1 then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat else 0
  rw [zetaUnitStripZeroCount_def]
  have hfinB := finite_support_strip_box (a := (k : ℝ)) (b := (k : ℝ) + 1)
  rw [finsum_eq_sum _ hfinB]
  have hzero : ∀ z ∈ S \ hfinB.toFinset, gB z = 0 := by
    intro z hz
    have hnot : z ∉ Function.support gB := by
      rw [← hfinB.mem_toFinset]
      exact (Finset.mem_sdiff.mp hz).2
    rwa [Function.mem_support, not_not] at hnot
  calc
    ∑ z ∈ S, gB z ≤ ∑ z ∈ S ∪ hfinB.toFinset, gB z :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ z ∈ (S ∪ hfinB.toFinset) \ hfinB.toFinset, gB z + ∑ z ∈ hfinB.toFinset, gB z :=
        (Finset.sum_sdiff Finset.subset_union_right).symm
    _ = ∑ z ∈ hfinB.toFinset, gB z := by
        have hrest : ∑ z ∈ (S ∪ hfinB.toFinset) \ hfinB.toFinset, gB z = 0 := by
          refine Finset.sum_eq_zero fun z hz => hzero z ?_
          rw [Finset.mem_sdiff] at hz ⊢
          exact ⟨(Finset.mem_union.mp hz.1).resolve_right hz.2, hz.2⟩
        rw [hrest, zero_add]

private theorem zetaZeroCount_le_ceil_sum (T : ℝ) :
    zetaZeroCount T ≤ ∑ k ∈ Finset.range (Nat.ceil T), zetaUnitStripZeroCount k := by
  rw [zetaZeroCount_def]
  let gT : ℂ → ℕ := fun z => if 0 < z.im ∧ z.im ≤ T then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat else 0
  let gB : ℕ → ℂ → ℕ := fun k z => if (k : ℝ) ≤ z.im ∧ z.im ≤ (k : ℝ) + 1 then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat else 0
  have hfinT := finite_support_zeroCount T
  rw [finsum_eq_sum _ hfinT]
  have hpt : ∀ z ∈ hfinT.toFinset, gT z ≤ ∑ k ∈ Finset.range (Nat.ceil T), gB k z := by
    intro z hz
    have hzs : z ∈ Function.support gT := hfinT.mem_toFinset.mp hz
    rw [Function.mem_support] at hzs
    have him : 0 < z.im ∧ z.im ≤ T := by
      by_contra hnot
      exact hzs (by simp [gT, hnot])
    let k : ℕ := Nat.ceil z.im - 1
    have hk_pos : 1 ≤ Nat.ceil z.im := Nat.ceil_pos.mpr him.1
    have hk_lt : k < Nat.ceil T := by
      have hceil : Nat.ceil z.im ≤ Nat.ceil T := Nat.ceil_mono him.2
      omega
    have hk_lo : (k : ℝ) ≤ z.im := by
      have hcast : (k : ℝ) = (Nat.ceil z.im : ℝ) - 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
      have hlt := Nat.ceil_lt_add_one him.1.le
      linarith
    have hk_hi : z.im ≤ (k : ℝ) + 1 := by
      have hcast : (k : ℝ) + 1 = (Nat.ceil z.im : ℝ) := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
        ring
      rw [hcast]
      exact Nat.le_ceil z.im
    have hmem : k ∈ Finset.range (Nat.ceil T) := Finset.mem_range.mpr hk_lt
    have hsingle : gT z ≤ gB k z := by simp [gT, gB, him, hk_lo, hk_hi]
    exact hsingle.trans
      (Finset.single_le_sum (f := fun i => gB i z) (fun _ _ => Nat.zero_le _) hmem)
  calc
    ∑ z ∈ hfinT.toFinset, gT z
        ≤ ∑ z ∈ hfinT.toFinset, ∑ k ∈ Finset.range (Nat.ceil T), gB k z :=
          Finset.sum_le_sum hpt
    _ = ∑ k ∈ Finset.range (Nat.ceil T), ∑ z ∈ hfinT.toFinset, gB k z := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range (Nat.ceil T), zetaUnitStripZeroCount k :=
          Finset.sum_le_sum fun k _ => zetaZeroCount_finset_sum_le_box hfinT.toFinset k

/-- Explicit Hadamard/Backlund crude zero-counting bound:
`(zetaZeroCount T : ℝ) ≤ 639 * T * Real.log T` for all `2 ≤ T`. -/
theorem zetaZeroCount_le_explicit {T : ℝ} (hT : 2 ≤ T) :
    (zetaZeroCount T : ℝ) ≤ 639 * T * Real.log T := by
  have hsum_nat := zetaZeroCount_le_ceil_sum T
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hceil_le : (Nat.ceil T : ℝ) ≤ (3 / 2) * T := by
    have h1 : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hterm : ∀ k ∈ Finset.range (Nat.ceil T),
      (zetaUnitStripZeroCount k : ℝ) ≤ 426 * Real.log T := by
    intro k hk
    have hk_lt : k < Nat.ceil T := Finset.mem_range.mp hk
    have hk_le_T : (k : ℝ) ≤ T := by
      have h1 : (k : ℝ) + 1 ≤ (Nat.ceil T : ℝ) := by exact_mod_cast hk_lt
      have h2 : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hbd := zetaUnitStripZeroCount_le (k : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg k)] at hbd
    have hcub : (k : ℝ) + 2 ≤ T ^ (3 : ℕ) := by
      have hfact : 0 ≤ (T - 2) * (T ^ 2 + 2 * T + 3) :=
        mul_nonneg (by linarith) (by positivity)
      have hpow : T + 2 ≤ T ^ (3 : ℕ) := by linarith
      linarith
    have hlog_k : Real.log ((k : ℝ) + 2) ≤ 3 * Real.log T := by
      calc
        Real.log ((k : ℝ) + 2) ≤ Real.log (T ^ (3 : ℕ)) :=
          Real.log_le_log (by positivity) hcub
        _ = 3 * Real.log T := by rw [Real.log_pow]; norm_num
    linarith
  calc
    (zetaZeroCount T : ℝ)
        ≤ ∑ k ∈ Finset.range (Nat.ceil T), (zetaUnitStripZeroCount k : ℝ) := by
          exact_mod_cast hsum_nat
    _ ≤ ∑ _k ∈ Finset.range (Nat.ceil T), (426 * Real.log T) := Finset.sum_le_sum hterm
    _ = (Nat.ceil T : ℝ) * (426 * Real.log T) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((3 / 2) * T) * (426 * Real.log T) := by gcongr
    _ = 639 * T * Real.log T := by ring

/-- Asymptotic `O(T log T)` crude zero-counting bound ([Hadamard1893], Part III §37 p. 214;
[Kadiri2005], §4 eq. (33) p. 24). -/
theorem zetaZeroCount_le :
    ∃ C > 0, ∀ T : ℝ, 2 ≤ T → (zetaZeroCount T : ℝ) ≤ C * T * Real.log T :=
  ⟨639, by norm_num, fun _ hT => zetaZeroCount_le_explicit hT⟩

private theorem analyticOrderAt_riemannZeta_ne_top {z : ℂ} (hζ : riemannZeta z = 0) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  intro htop
  have hev : ∀ᶠ w in 𝓝 z, riemannZeta w = 0 := analyticOrderAt_eq_top.mp htop
  rw [Filter.Eventually, Metric.mem_nhds_iff] at hev
  obtain ⟨r, hrpos, hrball⟩ := hev
  obtain ⟨V, hVo, hVU⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_riemannZetaZeros z hζ
  have hzV : z ∈ V := by
    have hmem : z ∈ V ∩ riemannZetaZeros := by
      rw [hVU]
      exact Set.mem_singleton z
    exact hmem.1
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hVo z hzV
  let ε : ℝ := min r δ / 2
  have hεpos : 0 < ε := by positivity
  let w : ℂ := z + (ε : ℂ)
  have hw_dist : dist w z < min r δ := by
    rw [Complex.dist_eq, show w - z = (ε : ℂ) by simp [w], Complex.norm_real,
      Real.norm_of_nonneg hεpos.le]
    dsimp only [ε]
    linarith [lt_min hrpos hδpos]
  have hw_ne : w ≠ z := by
    intro h
    have h0 : (ε : ℂ) = 0 := by linear_combination h
    have h0' : ε = 0 := Complex.ofReal_eq_zero.mp h0
    linarith
  have hw_zero : riemannZeta w = 0 := hrball (hw_dist.trans_le (min_le_left _ _))
  have hw_V : w ∈ V := hδball (hw_dist.trans_le (min_le_right _ _))
  have hmem : w ∈ V ∩ riemannZetaZeros := ⟨hw_V, hw_zero⟩
  rw [hVU] at hmem
  exact hw_ne (Set.mem_singleton_iff.mp hmem)

/-- Distinct critical-strip zero cardinality is bounded by the multiplicity-weighted `N(T)`. -/
theorem ncard_riemannZetaZeros_strip_le (T : ℝ) :
    ({z : ℂ | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T} ∩ riemannZetaZeros).ncard ≤
      zetaZeroCount T := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 1}
  let S_set : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T} ∩ riemannZetaZeros
  have hfin_set : S_set.Finite := by
    refine (compact_reProdIm_Icc 0 1 0 (max 0 T)).inter_riemannZetaZeros_finite.subset ?_
    rintro z ⟨⟨h0, h1, h2, h3⟩, hz⟩
    exact ⟨⟨⟨h0.le, h1.le⟩, ⟨h2.le, h3.trans (le_max_right _ _)⟩⟩, hz⟩
  rw [zetaZeroCount_def, Set.ncard_eq_toFinset_card S_set hfin_set]
  have hfin_supp := finite_support_zeroCount T
  rw [finsum_eq_sum _ hfin_supp]
  have hana : AnalyticOnNhd ℂ riemannZeta U :=
    analyticOn_riemannZeta.mono fun w hw h1 => by
      have hw1 : w = 1 := Set.mem_singleton_iff.mp h1
      rw [hw1] at hw
      exact absurd hw.2 (by norm_num)
  have hpt : ∀ z ∈ hfin_set.toFinset,
      1 ≤ (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta U z).toNat else 0) := by
    intro z hz
    rcases hfin_set.mem_toFinset.mp hz with ⟨⟨hz0, hz1, hz2, hz3⟩, hζ⟩
    have hzU : z ∈ U := ⟨hz0, hz1⟩
    simp only [hz2, hz3, and_self, ↓reduceIte]
    rw [divisor_eq_analyticOrderNatAt hana hzU]
    have hne_top := analyticOrderAt_riemannZeta_ne_top hζ
    have hpos : 0 < analyticOrderAt riemannZeta z :=
      pos_iff_ne_zero.mpr ((hana z hzU).analyticOrderAt_ne_zero.mpr hζ)
    have hcast : ((analyticOrderNatAt riemannZeta z : ℕ) : ℕ∞) = analyticOrderAt riemannZeta z :=
      Nat.cast_analyticOrderNatAt hne_top
    rw [← hcast, Nat.cast_pos] at hpos
    exact hpos
  have hsub : hfin_set.toFinset ⊆ hfin_supp.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact Nat.ne_of_gt (hpt z hz)
  calc
    hfin_set.toFinset.card = ∑ _z ∈ hfin_set.toFinset, 1 := by simp
    _ ≤ ∑ z ∈ hfin_set.toFinset,
          (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta U z).toNat else 0) :=
          Finset.sum_le_sum hpt
    _ ≤ ∑ z ∈ hfin_supp.toFinset,
          (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta U z).toNat else 0) :=
          Finset.sum_le_sum_of_subset hsub

/-! ## Kadiri (2005) Lemma 4.3 vertical-tail reciprocal-square bound -/

/-- Multiplicity-counted cardinality of a finite set of `DivisorZeroIndex₀` entries lying in a
unit-height box `[t, t + 1]` is bounded by `zetaUnitStripZeroCount t`. -/
theorem card_divisorZeroIndex₀_box_le (t : ℝ)
    (F : Finset (DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}))
    (hF : ∀ p ∈ F, t ≤ p.val.im ∧ p.val.im ≤ t + 1) :
    F.card ≤ zetaUnitStripZeroCount t := by
  classical
  let g : ℂ → ℕ := fun z => if t ≤ z.im ∧ z.im ≤ t + 1 then
    (MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat else 0
  have hfin := finite_support_strip_box (a := t) (b := t + 1)
  let S : Finset ℂ := hfin.toFinset
  let T_fin : Finset (Σ z : ℂ, ℕ) :=
    S.sigma fun z => Finset.range (MeromorphicOn.divisor riemannZeta
      {w : ℂ | 0 < w.re ∧ w.re < 1} z).toNat
  let φ : DivisorZeroIndex₀ riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} → Σ z : ℂ, ℕ :=
    fun p => ⟨p.val, p.idx⟩
  have h_maps : ∀ p ∈ F, φ p ∈ T_fin := by
    intro p hp
    have him := hF p hp
    have hpos := p.divisor_pos
    have hne : g p.val ≠ 0 := by
      dsimp [g]
      simp only [him, and_self, ↓reduceIte]
      omega
    exact Finset.mem_sigma.mpr
      ⟨hfin.mem_toFinset.mpr (Function.mem_support.mpr hne), Finset.mem_range.mpr p.idx_lt⟩
  have h_inj : Set.InjOn φ F := by
    intro p₁ _ p₂ _ h
    obtain ⟨hval, hidx⟩ := Sigma.ext_iff.mp h
    exact DivisorZeroIndex₀.ext hval (eq_of_heq hidx)
  have hcard : F.card ≤ T_fin.card := Finset.card_le_card_of_injOn φ h_maps h_inj
  rw [Finset.card_sigma] at hcard
  rw [zetaUnitStripZeroCount_def, finsum_eq_sum _ hfin]
  refine hcard.trans_eq ?_
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzs : z ∈ Function.support g := hfin.mem_toFinset.mp hz
  rw [Function.mem_support] at hzs
  have him : t ≤ z.im ∧ z.im ≤ t + 1 := by
    by_contra hnot
    exact hzs (by simp [g, hnot])
  simp [him]

private theorem summable_log_add_four_div_sq :
    Summable (fun k : ℕ => Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2) := by
  have hs32 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
    have hshift := (summable_nat_add_iff 1).mpr h
    refine hshift.congr fun k => ?_
    rw [Real.rpow_neg (by positivity)]
    push_cast
    rfl
  refine (hs32.mul_left 4).of_nonneg_of_le (fun k => div_nonneg
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (sq_nonneg _)) fun k => ?_
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  have hlog : Real.log ((k : ℝ) + 4) ≤ 2 * ((k : ℝ) + 4) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk4 (1 / 2))
    have h2 : Real.log (((k : ℝ) + 4) ^ (1 / 2 : ℝ)) = (1 / 2) * Real.log ((k : ℝ) + 4) := by
      rw [Real.log_rpow hk4]
    linarith
  have hk_bound : ((k : ℝ) + 4) ^ (1 / 2 : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h4 : (k : ℝ) + 4 ≤ 4 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      ((k : ℝ) + 4) ^ (1 / 2 : ℝ) ≤ (4 * ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hk4.le h4 (by norm_num)
      _ = (4 : ℝ) ^ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by norm_num) hk1.le
      _ = 2 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdiv : ((k : ℝ) + 1) ^ (1 / 2 : ℝ) / ((k : ℝ) + 1) ^ 2 =
      ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_sub hk1]
    norm_num
  have hlog2 : Real.log ((k : ℝ) + 4) ≤ 2 * (2 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) :=
    hlog.trans (mul_le_mul_of_nonneg_left hk_bound (by norm_num))
  calc
    Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2
        ≤ (2 * (2 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ))) / ((k : ℝ) + 1) ^ 2 :=
          div_le_div_of_nonneg_right hlog2 (sq_nonneg _)
    _ = 4 * (((k : ℝ) + 1) ^ (1 / 2 : ℝ) / ((k : ℝ) + 1) ^ 2) := by ring
    _ = 4 * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by rw [hdiv]

private theorem kadiri_tail_pos_card_le (t : ℝ) (k : ℕ)
    (G_pos : Finset {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
      1 ≤ |p.val.im - t|})
    (hG : ∀ p ∈ G_pos, k = Nat.floor |p.val.val.im - t| - 1 ∧ t ≤ p.val.val.im) :
    G_pos.card ≤ zetaUnitStripZeroCount (t + (k + 1)) := by
  classical
  let S_map := G_pos.image Subtype.val
  have h_inj : G_pos.card ≤ S_map.card := by
    rw [Finset.card_image_of_injective _ Subtype.coe_injective]
  refine h_inj.trans (card_divisorZeroIndex₀_box_le (t + (k + 1)) S_map ?_)
  intro p hp
  obtain ⟨q, hqG, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hqk_eq, hqt⟩ := hG q hqG
  have hq_ge : (1 : ℝ) ≤ |q.val.val.im - t| := q.property
  have hfl_ge : 1 ≤ Nat.floor |q.val.val.im - t| := Nat.le_floor (by simpa using hq_ge)
  have hq_nonneg : 0 ≤ q.val.val.im - t := sub_nonneg.mpr hqt
  have hfl_lo : (k : ℝ) + 1 ≤ q.val.val.im - t := by
    have hfl := Nat.floor_le (abs_nonneg (q.val.val.im - t))
    have hfl_abs : (k : ℝ) + 1 ≤ |q.val.val.im - t| := by
      rw [hqk_eq, Nat.cast_sub hfl_ge, Nat.cast_one, sub_add_cancel]
      exact hfl
    rwa [abs_of_nonneg hq_nonneg] at hfl_abs
  have hfl_hi : q.val.val.im - t ≤ (k : ℝ) + 2 := by
    have hcast : (k : ℝ) + 2 = (Nat.floor |q.val.val.im - t| : ℝ) + 1 := by
      rw [hqk_eq, Nat.cast_sub hfl_ge, Nat.cast_one]
      ring
    have hlt_abs : |q.val.val.im - t| < (k : ℝ) + 2 := by
      rw [hcast]
      exact Nat.lt_floor_add_one _
    rw [abs_of_nonneg hq_nonneg] at hlt_abs
    linarith
  exact ⟨by linarith, by linarith⟩

private theorem kadiri_tail_neg_card_le (t : ℝ) (k : ℕ)
    (G_neg : Finset {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
      1 ≤ |p.val.im - t|})
    (hG : ∀ p ∈ G_neg, k = Nat.floor |p.val.val.im - t| - 1 ∧ ¬ t ≤ p.val.val.im) :
    G_neg.card ≤ zetaUnitStripZeroCount (t - (k + 2)) := by
  classical
  let S_map := G_neg.image Subtype.val
  have h_inj : G_neg.card ≤ S_map.card := by
    rw [Finset.card_image_of_injective _ Subtype.coe_injective]
  refine h_inj.trans (card_divisorZeroIndex₀_box_le (t - (k + 2)) S_map ?_)
  intro p hp
  obtain ⟨q, hqG, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hqk_eq, hqt⟩ := hG q hqG
  have hq_ge : (1 : ℝ) ≤ |q.val.val.im - t| := q.property
  have hq_lt : q.val.val.im < t := lt_of_not_ge hqt
  have hfl_ge : 1 ≤ Nat.floor |q.val.val.im - t| := Nat.le_floor (by simpa using hq_ge)
  have hq_abs : |q.val.val.im - t| = t - q.val.val.im := by
    rw [abs_of_neg (sub_neg.mpr hq_lt)]
    ring
  have hfl_lo : (k : ℝ) + 1 ≤ t - q.val.val.im := by
    rw [hqk_eq, Nat.cast_sub hfl_ge, Nat.cast_one, sub_add_cancel, ← hq_abs]
    exact Nat.floor_le (abs_nonneg _)
  have hfl_hi : t - q.val.val.im ≤ (k : ℝ) + 2 := by
    have hcast : (k : ℝ) + 2 = (Nat.floor |q.val.val.im - t| : ℝ) + 1 := by
      rw [hqk_eq, Nat.cast_sub hfl_ge, Nat.cast_one]
      ring
    have hlt_abs : |q.val.val.im - t| < (k : ℝ) + 2 := by
      rw [hcast]
      exact Nat.lt_floor_add_one _
    rw [hq_abs] at hlt_abs
    linarith
  exact ⟨by linarith, by linarith⟩

private theorem zetaUnitStripZeroCount_shift_le (t : ℝ) (k : ℕ) :
    (zetaUnitStripZeroCount (t + (k + 1)) : ℝ) ≤
        142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) ∧
      (zetaUnitStripZeroCount (t - (k + 2)) : ℝ) ≤
        142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht0 : 0 ≤ |t| := abs_nonneg t
  refine ⟨?_, ?_⟩
  · refine (zetaUnitStripZeroCount_le (t + (k + 1))).trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hmul_le : |t + (k + 1)| + 2 ≤ (|t| + 2) * ((k : ℝ) + 4) := by
      have htri : |t + (k + 1)| ≤ |t| + (k + 1) := by
        simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] using
          abs_add_le t ((k : ℝ) + 1)
      nlinarith
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) hmul_le
  · refine (zetaUnitStripZeroCount_le (t - (k + 2))).trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hmul_le : |t - (k + 2)| + 2 ≤ (|t| + 2) * ((k : ℝ) + 4) := by
      have htri : |t - (k + 2)| ≤ |t| + (k + 2) := by
        simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)] using
          abs_sub t ((k : ℝ) + 2)
      nlinarith
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) hmul_le

private theorem kadiri_tail_slice_bound (t : ℝ) (k : ℕ)
    (F : Finset {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
      1 ≤ |p.val.im - t|}) :
    ∑ p ∈ F with k = Nat.floor |p.val.val.im - t| - 1, 1 / (p.val.val.im - t) ^ 2 ≤
      2 * 142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) / ((k : ℝ) + 1) ^ 2 := by
  classical
  let G := F.filter fun p => k = Nat.floor |p.val.val.im - t| - 1
  let G_pos := G.filter fun p => t ≤ p.val.val.im
  let G_neg := G.filter fun p => ¬ t ≤ p.val.val.im
  have hterm : ∀ p ∈ G, 1 / (p.val.val.im - t) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    intro p hp
    have hk_eq : k = Nat.floor |p.val.val.im - t| - 1 := (Finset.mem_filter.mp hp).2
    have hfl_ge : 1 ≤ Nat.floor |p.val.val.im - t| := Nat.le_floor (by simpa using p.property)
    have hcast : ((k : ℝ) + 1) ≤ |p.val.val.im - t| := by
      rw [hk_eq, Nat.cast_sub hfl_ge, Nat.cast_one]
      have hfl := Nat.floor_le (abs_nonneg (p.val.val.im - t))
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsq : ((k : ℝ) + 1) ^ 2 ≤ (p.val.val.im - t) ^ 2 := by
      rw [← sq_abs (p.val.val.im - t)]
      exact pow_le_pow_left₀ hk1_pos.le hcast 2
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hk1_pos 2) hsq
  have hcard_pos : G_pos.card ≤ zetaUnitStripZeroCount (t + (k + 1)) :=
    kadiri_tail_pos_card_le t k G_pos fun p hp =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
  have hcard_neg : G_neg.card ≤ zetaUnitStripZeroCount (t - (k + 2)) :=
    kadiri_tail_neg_card_le t k G_neg fun p hp =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
  obtain ⟨hlog_pos, hlog_neg⟩ := zetaUnitStripZeroCount_shift_le t k
  have hsplit_sum :
      ∑ p ∈ G, 1 / (p.val.val.im - t) ^ 2 ≤ (G.card : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    calc
      ∑ p ∈ G, 1 / (p.val.val.im - t) ^ 2
          ≤ ∑ _p ∈ G, 1 / ((k : ℝ) + 1) ^ 2 := Finset.sum_le_sum hterm
      _ = (G.card : ℝ) / ((k : ℝ) + 1) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hcard_split : G.card = G_pos.card + G_neg.card :=
    (Finset.card_filter_add_card_filter_not (s := G) (p := fun p => t ≤ p.val.val.im)).symm
  have hcard_real : (G.card : ℝ) ≤ 2 * 142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) := by
    have h1 : (G.card : ℝ) = (G_pos.card : ℝ) + (G_neg.card : ℝ) := by exact_mod_cast hcard_split
    have hp : (G_pos.card : ℝ) ≤ (zetaUnitStripZeroCount (t + (k + 1)) : ℝ) := by
      exact_mod_cast hcard_pos
    have hn : (G_neg.card : ℝ) ≤ (zetaUnitStripZeroCount (t - (k + 2)) : ℝ) := by
      exact_mod_cast hcard_neg
    linarith
  exact hsplit_sum.trans (div_le_div_of_nonneg_right hcard_real (sq_nonneg _))

private theorem kadiri_range_sum_le (t : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        2 * 142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) / ((k : ℝ) + 1) ^ 2 ≤
      284 * ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) * Real.log (|t| + 2) +
        ∑' k : ℕ, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2) := by
  have hs2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have hshift := (summable_nat_add_iff 1).mpr h
    refine hshift.congr fun k => ?_
    push_cast
    rw [one_div, Real.rpow_two]
  have hdecomp :
      ∑ k ∈ Finset.range K,
          2 * 142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) / ((k : ℝ) + 1) ^ 2 =
        284 * (Real.log (|t| + 2) * (∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) +
          ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2) := by
    calc
      ∑ k ∈ Finset.range K,
          2 * 142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) / ((k : ℝ) + 1) ^ 2
          = ∑ k ∈ Finset.range K,
              (284 * Real.log (|t| + 2) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) +
                284 * (Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2)) :=
            Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k ∈ Finset.range K, 284 * Real.log (|t| + 2) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2)) +
            ∑ k ∈ Finset.range K, 284 * (Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2) :=
          Finset.sum_add_distrib
      _ = 284 * Real.log (|t| + 2) * (∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) +
            284 * ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = 284 * (Real.log (|t| + 2) * (∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) +
            ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2) := by ring
  have hsum1 :
      ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤
        ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 :=
    hs2.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
  have hsum2 :
      ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2 ≤
        ∑' k : ℕ, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2 :=
    summable_log_add_four_div_sq.sum_le_tsum (Finset.range K) fun k _ =>
      div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (sq_nonneg _)
  have hlog_pos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith [abs_nonneg t])
  rw [hdecomp]
  nlinarith

private theorem kadiri_tail_finset_sum_le (t : ℝ)
    (F : Finset {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
      1 ≤ |p.val.im - t|}) :
    ∑ p ∈ F, 1 / (p.val.val.im - t) ^ 2 ≤
      (284 * ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) +
        (∑' k : ℕ, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2) / Real.log 2) + 1) *
        Real.log (|t| + 2) := by
  let S₂ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
  let S_log := ∑' k : ℕ, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2
  have hSlog_nonneg : 0 ≤ S_log :=
    tsum_nonneg fun k => div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (sq_nonneg _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℕ := F.sup (fun p => Nat.floor |p.val.val.im - t|) + 1
  have hmaps : ∀ p ∈ F, (Nat.floor |p.val.val.im - t| - 1) ∈ Finset.range K := by
    intro p hp
    rw [Finset.mem_range]
    have hle := Finset.le_sup (f := fun q => Nat.floor |q.val.val.im - t|) hp
    omega
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps (fun p => 1 / (p.val.val.im - t) ^ 2)
  have hslice : ∑ k ∈ Finset.range K,
        ∑ p ∈ F with Nat.floor |p.val.val.im - t| - 1 = k, 1 / (p.val.val.im - t) ^ 2 ≤
      ∑ k ∈ Finset.range K,
        2 * 142 * (Real.log (|t| + 2) + Real.log ((k : ℝ) + 4)) / ((k : ℝ) + 1) ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h := kadiri_tail_slice_bound t k F
    simpa [eq_comm] using h
  have hlog_t : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have h_range_le := kadiri_range_sum_le t K
  have hSlog_le : S_log ≤ (S_log / Real.log 2) * Real.log (|t| + 2) := by
    have h1 : 1 ≤ Real.log (|t| + 2) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_t
    calc
      S_log = S_log * 1 := (mul_one S_log).symm
      _ ≤ S_log * (Real.log (|t| + 2) / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 hSlog_nonneg
      _ = (S_log / Real.log 2) * Real.log (|t| + 2) := by ring
  calc
    ∑ p ∈ F, 1 / (p.val.val.im - t) ^ 2
        = ∑ k ∈ Finset.range K,
            ∑ p ∈ F with Nat.floor |p.val.val.im - t| - 1 = k,
              1 / (p.val.val.im - t) ^ 2 := hfiber.symm
    _ ≤ _ := hslice
    _ ≤ 284 * (S₂ * Real.log (|t| + 2) + S_log) := h_range_le
    _ ≤ (284 * (S₂ + S_log / Real.log 2) + 1) * Real.log (|t| + 2) := by
        nlinarith [lt_of_lt_of_le hlog2_pos hlog_t]

/-- Kadiri (2005), §4 Lemma 4.3 (pp. 23–25): vertical-tail reciprocal-square sum over all
nontrivial zeros of `ζ` with `|γ - t| ≥ 1` is `O(log (|t| + 2))`. -/
theorem tsum_inv_sq_im_sub_le :
    ∃ C > 0, ∀ t : ℝ,
      Summable (fun p : {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
        1 ≤ |p.val.im - t|} => 1 / (p.val.val.im - t) ^ 2) ∧
      ∑' p : {p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} //
        1 ≤ |p.val.im - t|}, 1 / (p.val.val.im - t) ^ 2 ≤ C * Real.log (|t| + 2) := by
  let S₂ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
  let S_log := ∑' k : ℕ, Real.log ((k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2
  let C : ℝ := 284 * (S₂ + S_log / Real.log 2) + 1
  have hS₂_nonneg : 0 ≤ S₂ := tsum_nonneg fun _ => by positivity
  have hSlog_nonneg : 0 ≤ S_log :=
    tsum_nonneg fun k => div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (sq_nonneg _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by positivity, fun t => ?_⟩
  have hnonneg : 0 ≤ fun p : {p : DivisorZeroIndex₀ riemannZeta
      {z : ℂ | 0 < z.re ∧ z.re < 1} // 1 ≤ |p.val.im - t|} =>
      1 / (p.val.val.im - t) ^ 2 := fun _ => by positivity
  exact ⟨summable_of_sum_le hnonneg (kadiri_tail_finset_sum_le t),
    Real.tsum_le_of_sum_le hnonneg (kadiri_tail_finset_sum_le t)⟩

private example :
    zetaZeroCount 0 = 0 ∧
    (zetaUnitStripZeroCount 0 : ℝ) ≤ 142 * Real.log 2 ∧
    (zetaZeroCount 2 : ℝ) ≤ 639 * 2 * Real.log 2 := by
  refine ⟨zetaZeroCount_eq_zero_of_nonpos le_rfl, ?_, zetaZeroCount_le_explicit (by norm_num)⟩
  simpa using zetaUnitStripZeroCount_le 0

end Cslib.ForMathlib.NumberTheory

end
