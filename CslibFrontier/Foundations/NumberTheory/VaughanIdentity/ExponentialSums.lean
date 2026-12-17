/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.VaughanIdentity.Bilinear
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vaughan–Vinogradov Exponential Sum Bounds over Primes and Möbius

Applications of Vaughan's identity and bilinear dispersion to exponential sums over the von
Mangoldt function `Λ` and the Möbius function `μ` ([Vaughan1977]; [Vaughan1997];
[Davenport2000]; [IwaniecKowalski2004]; [MontgomeryVaughan2007]):

## Main definitions

* `Cslib.NumberTheory.VaughanIdentity.ePhase`, `distToInt`, and `minInvDist`: the standard
  additive character `e(x) = exp(2πix)`, distance to the nearest integer `‖x‖_{ℝ/ℤ}`, and the
  clamped reciprocal distance `min H (1 / (2 ‖θ‖_{ℝ/ℤ}))`.

## Main results

* `Cslib.NumberTheory.VaughanIdentity.norm_sum_Ioc_ePhase_le_minInvDist`: geometric sum bound.
* `Cslib.NumberTheory.VaughanIdentity.sum_Ioc_minInvDist_const_le`,
  `sum_Ioc_minInvDist_div_le`, and `sum_Ioc_dyadic_minInvDist_div_sq_le`: Vinogradov's
  fractional-part spacing estimates under Diophantine approximation `|α - a / q| ≤ 1 / q ^ 2`.
* `Cslib.NumberTheory.VaughanIdentity.norm_sum_vonMangoldt_ePhase_le`: Vaughan's classical
  minor-arc prime exponential sum bound
  `‖∑ n ∈ Ioc 0 N, Λ n * e(α n)‖ ≤ C * (N / √q + N ^ (4 / 5) + √(N * q)) * (log N + 1) ^ 4`.
* `Cslib.NumberTheory.VaughanIdentity.norm_sum_moebius_ePhase_le`: Vaughan's exponential sum
  bound for the Möbius function
  `‖∑ n ∈ Ioc 0 N, μ n * e(α n)‖ ≤ C * (N / √q + N ^ (5 / 6) + √(N * q)) * (log N + 1) ^ 3`.

## References

* [H. Davenport, *Multiplicative Number Theory*][Davenport2000]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
* [R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*][Vaughan1977]
* [R. C. Vaughan, *The Hardy–Littlewood Method*][Vaughan1997]
-/

public section

namespace Cslib.NumberTheory.VaughanIdentity

open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators
open ArithmeticFunction Finset

/-! ### Additive phase and distance to the nearest integer -/

/-- The standard additive exponential `e(x) = Complex.exp (2 * Real.pi * Complex.I * x)`. -/
noncomputable def ePhase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

theorem ePhase_def (x : ℝ) :
    ePhase x = Complex.exp (2 * Real.pi * Complex.I * x) := by
  unfold ePhase
  rfl

@[simp]
theorem ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase_def]

theorem ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  simp only [ePhase_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ePhase_neg (x : ℝ) : ePhase (-x) = (ePhase x)⁻¹ := by
  simp only [ePhase_def, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

@[simp]
theorem norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  rw [ePhase_def, show (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) *
    Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

@[simp]
theorem star_ePhase (x : ℝ) : star (ePhase x) = ePhase (-x) := by
  rw [ePhase_def, Complex.star_def, ← Complex.exp_conj, ePhase_def]
  simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- Distance `‖x‖_{ℝ/ℤ} = |x - round x|` from `x : ℝ` to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

theorem distToInt_def (x : ℝ) : distToInt x = |x - (round x : ℝ)| := by
  unfold distToInt
  rfl

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := by
  rw [distToInt_def]
  exact abs_nonneg _

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  rw [distToInt_def]
  exact abs_sub_round x

theorem distToInt_le_abs_sub (x : ℝ) (k : ℤ) : distToInt x ≤ |x - k| := by
  rw [distToInt_def, abs_sub_round_eq_min]
  have hdecomp : x - k = Int.fract x + ((⌊x⌋ - k : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  rcases le_or_gt k ⌊x⌋ with hk | hk
  · have hk' : (0 : ℝ) ≤ ((⌊x⌋ - k : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hk
    have hge : Int.fract x ≤ |x - k| := by
      rw [hdecomp, abs_of_nonneg (add_nonneg hf0 hk')]
      linarith
    exact (min_le_left _ _).trans hge
  · have hneg : x - k ≤ -(1 - Int.fract x) := by
      rw [hdecomp]
      cast_linarith [hk]
    have hge : 1 - Int.fract x ≤ |x - k| := by
      rw [abs_of_nonpos (hneg.trans (by linarith))]
      linarith
    exact (min_le_right _ _).trans hge

theorem distToInt_sub_le_distToInt (x y : ℝ) : distToInt x - |x - y| ≤ distToInt y := by
  have h1 : distToInt x ≤ |x - (round y : ℝ)| := distToInt_le_abs_sub x (round y)
  have h2 : |x - (round y : ℝ)| ≤ |x - y| + |y - (round y : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - (round y : ℝ))
  rw [← distToInt_def y] at h2
  linarith

theorem distToInt_add_int (x : ℝ) (k : ℤ) : distToInt (x + k) = distToInt x := by
  apply le_antisymm
  · refine (distToInt_le_abs_sub (x + k) (round x + k)).trans_eq ?_
    rw [distToInt_def]; congr 1; push_cast; ring
  · refine (distToInt_le_abs_sub x (round (x + k) - k)).trans_eq ?_
    rw [distToInt_def]; congr 1; push_cast; ring

theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · refine (distToInt_le_abs_sub (-x) (-round x)).trans_eq ?_
    rw [distToInt_def, Int.cast_neg, neg_sub_neg, abs_sub_comm]
  · refine (distToInt_le_abs_sub x (-round (-x))).trans_eq ?_
    rw [distToInt_def, Int.cast_neg,
      show x - -(round (-x) : ℝ) = -((-x) - (round (-x) : ℝ)) by ring, abs_neg]

theorem distToInt_div_natCast {q r : ℕ} (hq : 0 < q) (hr : r < q) :
    distToInt ((r : ℝ) / q) = ((min r (q - r) : ℕ) : ℝ) / q := by
  rw [distToInt_def, abs_sub_round_eq_min]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlt : (r : ℝ) / q < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hr)
  have hnonneg : 0 ≤ (r : ℝ) / q := by positivity
  rw [Int.fract_eq_self.mpr ⟨hnonneg, hlt⟩]
  have hsub : 1 - (r : ℝ) / q = ((q - r : ℕ) : ℝ) / q := by
    rw [Nat.cast_sub hr.le]
    field_simp [hq_pos.ne']
  rw [hsub]
  rcases le_or_gt r (q - r) with hle | hgt
  · have hleR : (r : ℝ) / q ≤ ((q - r : ℕ) : ℝ) / q :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hq_pos.le
    rw [min_eq_left hleR, min_eq_left hle]
  · have hgeR : ((q - r : ℕ) : ℝ) / q ≤ (r : ℝ) / q :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hgt.le) hq_pos.le
    rw [min_eq_right hgeR, min_eq_right hgt.le]

/-- Clamped reciprocal distance `min H (1 / (2 * distToInt θ))`, returning `H` when
`distToInt θ = 0`. -/
noncomputable def minInvDist (H θ : ℝ) : ℝ :=
  if distToInt θ = 0 then H else min H (1 / (2 * distToInt θ))

theorem minInvDist_def (H θ : ℝ) :
    minInvDist H θ = if distToInt θ = 0 then H else min H (1 / (2 * distToInt θ)) := by
  unfold minInvDist
  rfl

theorem minInvDist_nonneg {H : ℝ} (hH : 0 ≤ H) (θ : ℝ) : 0 ≤ minInvDist H θ := by
  unfold minInvDist
  split_ifs
  · exact hH
  · exact le_min hH (div_nonneg zero_le_one (mul_nonneg zero_le_two (distToInt_nonneg θ)))

theorem minInvDist_le (H θ : ℝ) : minInvDist H θ ≤ H := by
  unfold minInvDist
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem minInvDist_le_inv {H θ : ℝ} (hθ : distToInt θ ≠ 0) :
    minInvDist H θ ≤ 1 / (2 * distToInt θ) := by
  unfold minInvDist
  simp only [hθ, ↓reduceIte]
  exact min_le_right _ _

theorem minInvDist_neg (H θ : ℝ) : minInvDist H (-θ) = minInvDist H θ := by
  unfold minInvDist
  simp only [distToInt_neg]

theorem minInvDist_mono_left {H₁ H₂ : ℝ} (h : H₁ ≤ H₂) (θ : ℝ) :
    minInvDist H₁ θ ≤ minInvDist H₂ θ := by
  unfold minInvDist
  split_ifs
  · exact h
  · exact min_le_min_right _ h

/-! ### Geometric exponential sum bound -/

theorem two_mul_distToInt_le_abs_sin (θ : ℝ) :
    2 * distToInt θ ≤ |Real.sin (Real.pi * θ)| := by
  have hpi : Real.pi * θ = Real.pi * (θ - (round θ : ℝ)) + (round θ : ℝ) * Real.pi := by ring
  rw [hpi, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hbd : |Real.pi * (θ - (round θ : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, ← distToInt_def]
    nlinarith [distToInt_le_half θ, Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin hbd
  rw [abs_mul, abs_of_pos Real.pi_pos, ← distToInt_def] at hsin
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  calc 2 * distToInt θ = 2 / Real.pi * (Real.pi * distToInt θ) := by
        field_simp [hpi_ne]
    _ ≤ |Real.sin (Real.pi * (θ - (round θ : ℝ)))| := hsin

private theorem norm_ePhase_sub_one (θ : ℝ) :
    ‖ePhase θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have h1 : ePhase (θ / 2) =
      (Real.cos (Real.pi * θ) : ℂ) + (Real.sin (Real.pi * θ) : ℂ) * Complex.I := by
    rw [ePhase_def, show (2 * Real.pi * Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      ((Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I (Real.pi * θ)
  have h2 : ePhase (-(θ / 2)) =
      (Real.cos (Real.pi * θ) : ℂ) - (Real.sin (Real.pi * θ) : ℂ) * Complex.I := by
    rw [ePhase_def, show (2 * Real.pi * Complex.I * ((-(θ / 2) : ℝ) : ℂ)) =
      ((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
  have hfact : ePhase θ - 1 = ePhase (θ / 2) * (ePhase (θ / 2) - ePhase (-(θ / 2))) := by
    rw [mul_sub, ← ePhase_add, ← ePhase_add, add_halves, add_neg_cancel, ePhase_zero]
  have hdiff : ePhase (θ / 2) - ePhase (-(θ / 2)) =
      (2 * Complex.I) * (Real.sin (Real.pi * θ) : ℂ) := by
    rw [h1, h2]
    ring
  rw [hfact, hdiff, norm_mul, norm_ePhase, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Geometric exponential sum bound
`‖∑ n ∈ Ioc L R, e(θ * n)‖ ≤ min (R - L) (1 / (2 ‖θ‖_{ℝ/ℤ}))`. -/
theorem norm_sum_Ioc_ePhase_le_minInvDist (L R : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Ioc L R, ePhase (θ * n)‖ ≤ minInvDist ((R - L : ℕ) : ℝ) θ := by
  have hcard : ‖∑ n ∈ Ioc L R, ePhase (θ * n)‖ ≤ ((R - L : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp_rw [norm_ePhase]
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  by_cases hθ : distToInt θ = 0
  · unfold minInvDist
    simp only [hθ, ↓reduceIte]
    exact hcard
  · unfold minInvDist
    simp only [hθ, ↓reduceIte]
    refine le_min hcard ?_
    rcases le_or_gt R L with hRL | hLR
    · simp only [Finset.Ioc_eq_empty (not_lt.mpr hRL), Finset.sum_empty, norm_zero]
      exact div_nonneg zero_le_one (mul_nonneg zero_le_two (distToInt_nonneg θ))
    · have hsin_pos : 0 < 4 * distToInt θ :=
        mul_pos (by norm_num) (lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm hθ))
      have hden_ge : 4 * distToInt θ ≤ ‖ePhase θ - 1‖ := by
        rw [norm_ePhase_sub_one]
        linarith [two_mul_distToInt_le_abs_sin θ]
      have htel : (ePhase θ - 1) * ∑ n ∈ Ioc L R, ePhase (θ * n) =
          ePhase (θ * ((R + 1 : ℕ) : ℝ)) - ePhase (θ * ((L + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => by
          rw [sub_mul, one_mul, ← ePhase_add, show θ + θ * (n : ℝ) = θ * ((n + 1 : ℕ) : ℝ) by
            push_cast
            ring]]
        rw [show Ioc L R = Ico (L + 1) (R + 1) by ext n; simp,
          Finset.sum_Ico_sub (fun n : ℕ => ePhase (θ * n)) (Nat.succ_le_succ hLR.le)]
      have hnum : ‖ePhase θ - 1‖ * ‖∑ n ∈ Ioc L R, ePhase (θ * n)‖ ≤ 2 := by
        rw [← norm_mul, htel]
        exact (norm_sub_le _ _).trans_eq (by rw [norm_ePhase, norm_ePhase]; norm_num)
      calc ‖∑ n ∈ Ioc L R, ePhase (θ * n)‖
          ≤ 2 / ‖ePhase θ - 1‖ := (le_div_iff₀' (lt_of_lt_of_le hsin_pos hden_ge)).mpr hnum
        _ ≤ 2 / (4 * distToInt θ) := div_le_div_of_nonneg_left zero_le_two hsin_pos hden_ge
        _ = 1 / (2 * distToInt θ) := by ring

/-! ### Vinogradov fractional-part spacing lemmas -/

private noncomputable def shiftRes (b a : ℤ) (q m : ℕ) : ℕ :=
  ((b + a * m : ℤ) : ZMod q).val

private theorem injOn_shiftRes {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) (b : ℤ) (m₀ : ℕ) :
    Set.InjOn (shiftRes b a q) (Ioc m₀ (m₀ + q) : Set ℕ) := by
  have : NeZero q := ⟨by omega⟩
  have ha_unit : IsUnit (a : ZMod q) :=
    (ZMod.isUnit_intCast_iff_isCoprime a q).mpr
      (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)).symm
  intro m₁ hm₁ m₂ hm₂ h
  simp only [Finset.mem_coe, Finset.mem_Ioc] at hm₁ hm₂
  have hZ : ((b + a * m₁ : ℤ) : ZMod q) = ((b + a * m₂ : ℤ) : ZMod q) :=
    ZMod.val_injective q h
  have hmul : (a : ZMod q) * (m₁ : ZMod q) = (a : ZMod q) * (m₂ : ZMod q) := by
    push_cast at hZ
    exact add_left_cancel hZ
  have hmZ : (m₁ : ZMod q) = (m₂ : ZMod q) := ha_unit.mul_left_cancel hmul
  rw [ZMod.natCast_eq_natCast_iff] at hmZ
  rcases le_or_gt m₁ m₂ with hle | hgt
  · have hdvd : q ∣ m₂ - m₁ := (Nat.modEq_iff_dvd' hle).mp hmZ
    have : m₂ - m₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  · have hdvd : q ∣ m₁ - m₂ := (Nat.modEq_iff_dvd' hgt.le).mp hmZ.symm
    have : m₁ - m₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

private theorem sum_Ioc_block_biject_range {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) (b : ℤ) (m₀ : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Ioc m₀ (m₀ + q), g (shiftRes b a q m) = ∑ r ∈ range q, g r := by
  have : NeZero q := ⟨by omega⟩
  have hinj := injOn_shiftRes hq hcop b m₀
  have himg : (Ioc m₀ (m₀ + q)).image (shiftRes b a q) = range q := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun m _ =>
      Finset.mem_range.mpr (ZMod.val_lt _)) ?_
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ioc, Finset.card_range]
    omega
  rw [← himg, Finset.sum_image hinj]

private theorem distToInt_shiftRes_sub {q : ℕ} (hq : 1 ≤ q) (b a : ℤ) (m : ℕ) :
    distToInt (((b + a * m : ℤ) : ℝ) / q) =
      ((min (shiftRes b a q m) (q - shiftRes b a q m) : ℕ) : ℝ) / q := by
  have : NeZero q := ⟨by omega⟩
  set r := shiftRes b a q m
  have hr_lt : r < q := ZMod.val_lt _
  have hdvd : (q : ℤ) ∣ (b + a * m : ℤ) - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast]
    have hval : ((r : ℕ) : ZMod q) = ((b + a * m : ℤ) : ZMod q) := by
      dsimp only [r, shiftRes]
      exact ZMod.natCast_zmod_val _
    rw [hval, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hreal : ((b + a * m : ℤ) : ℝ) / q = (r : ℝ) / q + (k : ℝ) := by
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    field_simp [hq0]
    cast_linarith [hk]
  rw [hreal, distToInt_add_int, distToInt_div_natCast hq hr_lt]

private theorem fiber_symm_card_le (q k : ℕ) :
    ((range q).filter (fun r => min r (q - r) = k)).card ≤ 2 := by
  have hsub : (range q).filter (fun r => min r (q - r) = k) ⊆ {k, q - k} := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private theorem sum_range_symm_le_double (q k0 : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ r ∈ (range q).filter (fun r => k0 ≤ min r (q - r)), f (min r (q - r)) ≤
      2 * ∑ k ∈ Icc k0 (q / 2), f k := by
  let S1 := (range q).filter (fun r => k0 ≤ min r (q - r))
  have hS1_sub : S1 ⊆
      (Icc k0 (q / 2)).biUnion (fun k => (range q).filter (fun r => min r (q - r) = k)) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    exact Finset.mem_biUnion.mpr ⟨min r (q - r), Finset.mem_Icc.mpr ⟨hr.2, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr.1, rfl⟩⟩
  calc ∑ r ∈ S1, f (min r (q - r))
      ≤ ∑ r ∈ (Icc k0 (q / 2)).biUnion
            (fun k => (range q).filter (fun r => min r (q - r) = k)), f (min r (q - r)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun r _ _ => hf _)
    _ = ∑ k ∈ Icc k0 (q / 2),
          ∑ r ∈ (range q).filter (fun r => min r (q - r) = k), f (min r (q - r)) := by
        refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun r h1 h2 => ?_
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    _ ≤ ∑ k ∈ Icc k0 (q / 2), 2 * f k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hcon : ∑ r ∈ (range q).filter (fun r => min r (q - r) = k), f (min r (q - r)) =
            (((range q).filter (fun r => min r (q - r) = k)).card : ℝ) * f k := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
        rw [hcon]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_symm_card_le q k) (hf k)
    _ = 2 * ∑ k ∈ Icc k0 (q / 2), f k := (Finset.mul_sum _ _ _).symm

private theorem sum_Icc_inv_le_log {K M : ℕ} (hKM : K ≤ M) :
    ∑ k ∈ Icc 1 K, (k : ℝ)⁻¹ ≤ Real.log M + 1 := by
  have hsub : Icc 1 K ⊆ Ioc 0 M := fun k hk => by
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_Ioc.mpr ⟨hk.1, hk.2.trans hKM⟩
  have hinv : ∑ k ∈ Icc 1 K, (k : ℝ)⁻¹ ≤ ∑ k ∈ Ioc 0 M, (k : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hharm : ∑ k ∈ Ioc 0 M, (k : ℝ)⁻¹ = (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    · have hIcc : Icc 1 M = Ioc 0 M := by ext k; simp; omega
      rw [hIcc]
      exact Finset.sum_congr rfl fun k _ => by rw [Rat.cast_inv, Rat.cast_natCast]
  exact hinv.trans (hharm ▸ by linarith [harmonic_le_one_add_log M])

private theorem sum_range_symm_L1 (q : ℕ) (k0 : ℕ) (hk0 : 1 ≤ k0) (c : ℝ) (hc : 0 ≤ c) :
    ∑ r ∈ (range q).filter (fun r => k0 ≤ min r (q - r)),
        (c / ((min r (q - r) : ℕ) : ℝ)) ≤
      2 * c * (Real.log q + 1) := by
  calc ∑ r ∈ (range q).filter (fun r => k0 ≤ min r (q - r)), (c / ((min r (q - r) : ℕ) : ℝ))
      ≤ 2 * ∑ k ∈ Icc k0 (q / 2), (c / k) :=
        sum_range_symm_le_double q k0 (fun k => c / k) (fun _ => by positivity)
    _ = 2 * c * ∑ k ∈ Icc k0 (q / 2), (k : ℝ)⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 2 * c * ∑ k ∈ Icc 1 (q / 2), (k : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_Icc.mpr ⟨hk0.trans (Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hk).2⟩) (fun _ _ _ => by positivity)) (by positivity)
    _ ≤ 2 * c * (Real.log q + 1) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log (Nat.div_le_self q 2)) (by positivity)

private theorem sum_Ioc_inv_sq_tail_le (K₁ M : ℕ) (hK₁ : 2 ≤ K₁) :
    ∑ k ∈ Icc K₁ M, ((k : ℝ) ^ 2)⁻¹ ≤ ((K₁ - 1 : ℕ) : ℝ)⁻¹ := by
  rcases lt_or_ge M K₁ with hlt | _
  · rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.sum_empty]
    positivity
  · have htel := Finset.sum_Ico_sub (fun k : ℕ => -((k - 1 : ℕ) : ℝ)⁻¹) (by omega : K₁ ≤ M + 1)
    simp only [Nat.add_sub_cancel] at htel
    refine (Finset.sum_le_sum fun k hk => ?_).trans (by
      rw [← Finset.Ico_succ_right_eq_Icc]
      change ∑ k ∈ Ico K₁ (M + 1), (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) ≤ ((K₁ - 1 : ℕ) : ℝ)⁻¹
      rw [Finset.sum_congr rfl fun _ _ => (neg_sub_neg _ _).symm, htel]
      linarith [show (0 : ℝ) ≤ (M : ℝ)⁻¹ by positivity])
    have hk2 : 2 ≤ k := hK₁.trans (Finset.mem_Icc.mp hk).1
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
      inv_sub_inv (by cast_linarith [hk2]) (by positivity), sub_sub_cancel, one_div]
    exact inv_anti₀ (mul_pos (by cast_linarith [hk2]) (by positivity)) (by cast_nlinarith [hk2])

private theorem sum_Icc_min_sq_le (M : ℕ) {c H : ℝ} (hc : 0 ≤ c) (hH_pos : 0 < H) :
    ∑ k ∈ Icc 2 M, (min H (c / k)) ^ 2 ≤ 3 * c * H := by
  let K0 := Nat.floor (c / H)
  have hpart1 : ∑ k ∈ (Icc 2 M).filter (fun k => k ≤ K0), (min H (c / k)) ^ 2 ≤ c * H := by
    have hsub : (Icc 2 M).filter (fun k => k ≤ K0) ⊆ Icc 1 K0 := fun k hk => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
    have hcard : (((Icc 2 M).filter (fun k => k ≤ K0)).card : ℝ) ≤ K0 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    calc ∑ k ∈ (Icc 2 M).filter (fun k => k ≤ K0), (min H (c / k)) ^ 2
        ≤ ∑ _k ∈ (Icc 2 M).filter (fun k => k ≤ K0), H ^ 2 := Finset.sum_le_sum fun _ _ =>
          pow_le_pow_left₀ (le_min hH_pos.le (by positivity)) (min_le_left _ _) 2
      _ ≤ (K0 : ℝ) * H ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ ≤ (c / H) * H ^ 2 := mul_le_mul_of_nonneg_right
          (Nat.floor_le (div_nonneg hc hH_pos.le)) (sq_nonneg _)
      _ = c * H := by field_simp [hH_pos.ne']
  have hpart2 : ∑ k ∈ (Icc 2 M).filter (fun k => ¬k ≤ K0), (min H (c / k)) ^ 2 ≤ 2 * c * H := by
    have hsub2 : (Icc 2 M).filter (fun k => ¬k ≤ K0) ⊆ Icc (max 2 (K0 + 1)) M := fun k hk => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact Finset.mem_Icc.mpr ⟨max_le hk.1.1 (by omega), hk.1.2⟩
    have htail := sum_Ioc_inv_sq_tail_le (max 2 (K0 + 1)) M (le_max_left _ _)
    have hinv : c * ((max 2 (K0 + 1) - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * H := by
      by_cases hK0 : K0 = 0
      · rw [show max 2 (K0 + 1) - 1 = 1 by omega, Nat.cast_one, inv_one, mul_one]
        linarith [(div_lt_one hH_pos).mp (Nat.floor_eq_zero.mp hK0)]
      · have h1 : c / H < 2 * (K0 : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
          (by exact_mod_cast (by omega : K0 + 1 ≤ 2 * K0))
        rw [show max 2 (K0 + 1) - 1 = K0 by omega, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith [(div_lt_iff₀ hH_pos).mp h1]
    calc ∑ k ∈ (Icc 2 M).filter (fun k => ¬k ≤ K0), (min H (c / k)) ^ 2
        ≤ ∑ k ∈ Icc (max 2 (K0 + 1)) M, c ^ 2 * ((k : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_le_sum fun k _ => (pow_le_pow_left₀
            (le_min hH_pos.le (div_nonneg hc (Nat.cast_nonneg _))) (min_le_right _ _) 2).trans_eq
            (by rw [div_pow, div_eq_mul_inv])).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity)
      _ ≤ c ^ 2 * ((max 2 (K0 + 1) - 1 : ℕ) : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left htail (sq_nonneg _)
      _ ≤ 2 * c * H := by
          calc c ^ 2 * ((max 2 (K0 + 1) - 1 : ℕ) : ℝ)⁻¹
              = c * (c * ((max 2 (K0 + 1) - 1 : ℕ) : ℝ)⁻¹) := by ring
            _ ≤ c * (2 * H) := mul_le_mul_of_nonneg_left hinv hc
            _ = 2 * c * H := by ring
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 2 M) (fun k => k ≤ K0)]
  linarith

private theorem sum_range_symm_L2 (q : ℕ) (c H : ℝ) (hc : 0 ≤ c) (hH : 0 ≤ H) :
    ∑ r ∈ (range q).filter (fun r => 2 ≤ min r (q - r)),
        (min H (c / ((min r (q - r) : ℕ) : ℝ))) ^ 2 ≤
      6 * c * H := by
  rcases eq_or_lt_of_le hH with rfl | hH_pos
  · exact le_of_eq ((Finset.sum_eq_zero fun r _ => by
      rw [min_eq_left (div_nonneg hc (Nat.cast_nonneg _)), sq, mul_zero]).trans (by ring))
  · calc ∑ r ∈ (range q).filter (fun r => 2 ≤ min r (q - r)),
            (min H (c / ((min r (q - r) : ℕ) : ℝ))) ^ 2
        ≤ 2 * ∑ k ∈ Icc 2 (q / 2), (min H (c / k)) ^ 2 :=
          sum_range_symm_le_double q 2 (fun k => (min H (c / k)) ^ 2) (fun _ => sq_nonneg _)
      _ ≤ 2 * (3 * c * H) :=
          mul_le_mul_of_nonneg_left (sum_Icc_min_sq_le (q / 2) hc hH_pos) zero_le_two
      _ = 6 * c * H := by ring

private theorem minInvDist_block_pointwise (H : ℝ) (m₀ : ℕ)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    {m : ℕ} (hm : m ∈ Ioc m₀ (m₀ + q)) :
    let b₀ : ℤ := round ((α * m₀) * q) - a * m₀
    let s := min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m)
    minInvDist H (α * m) ≤ if s < 2 then H else min H ((2 * q : ℝ) / (s : ℝ)) := by
  intro b₀ s
  rw [Finset.mem_Ioc] at hm
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let b : ℤ := round ((α * m₀) * q)
  have hb : |α * m₀ - (b : ℝ) / q| ≤ 1 / (2 * q) := by
    calc |α * m₀ - (b : ℝ) / q| = |(α * m₀) * q - b| / q := by
          rw [show α * m₀ - (b : ℝ) / q = ((α * m₀) * q - b) / q by field_simp [hq_pos.ne'],
            abs_div, abs_of_pos hq_pos]
      _ ≤ (1 / 2) / q := div_le_div_of_nonneg_right (abs_sub_round _) hq_pos.le
      _ = 1 / (2 * q) := by ring
  set j : ℕ := m - m₀
  have hdiff : |α * m - ((b₀ + a * m : ℤ) : ℝ) / q| ≤ 3 / (2 * q) := by
    have hmR : (m : ℝ) = (m₀ : ℝ) + (j : ℝ) := by exact_mod_cast (by omega : (m : ℤ) = m₀ + j)
    rw [show α * m - ((b₀ + a * m : ℤ) : ℝ) / q =
        (α * m₀ - (b : ℝ) / q) + (α - (a : ℝ) / q) * j by
      rw [show (b₀ + a * m : ℤ) = b + a * j by
        dsimp only [b₀, b]
        rw [show (m : ℤ) = m₀ + j by omega]
        ring]
      rw [hmR]
      push_cast
      ring]
    calc |(α * m₀ - (b : ℝ) / q) + (α - (a : ℝ) / q) * j|
        ≤ |α * m₀ - (b : ℝ) / q| + |α - (a : ℝ) / q| * j :=
          (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ j from Nat.cast_nonneg j)])
      _ ≤ 1 / (2 * q) + (1 / (q : ℝ) ^ 2) * q :=
          add_le_add hb (mul_le_mul hα (by exact_mod_cast (by omega : j ≤ q))
            (Nat.cast_nonneg _) (by positivity))
      _ = 3 / (2 * q) := by
          field_simp [hq_pos.ne']
          ring
  split_ifs with hs
  · exact minInvDist_le H _
  · have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (not_lt.mp hs)
    have hdist : (s : ℝ) / (4 * q) ≤ distToInt (α * m) := by
      have htri := distToInt_sub_le_distToInt (((b₀ + a * m : ℤ) : ℝ) / q) (α * m)
      rw [distToInt_shiftRes_sub hq b₀ a m, abs_sub_comm] at htri
      calc (s : ℝ) / (4 * q) ≤ ((s : ℝ) - 3 / 2) / q := by
            rw [div_le_div_iff₀ (by positivity) hq_pos]
            nlinarith
        _ = (s : ℝ) / q - 3 / (2 * q) := by ring
        _ ≤ (s : ℝ) / q - |α * m - ((b₀ + a * m : ℤ) : ℝ) / q| := sub_le_sub_left hdiff _
        _ ≤ distToInt (α * m) := htri
    have hdist_pos : 0 < distToInt (α * m) := lt_of_lt_of_le (by positivity) hdist
    refine le_min (minInvDist_le H _) ((minInvDist_le_inv hdist_pos.ne').trans ?_)
    calc 1 / (2 * distToInt (α * m))
        ≤ 1 / (2 * ((s : ℝ) / (4 * q))) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left hdist zero_le_two)
      _ = (2 * q : ℝ) / s := by
          field_simp [hq_pos.ne', (by linarith : (s : ℝ) ≠ 0)]
          ring

private theorem card_filter_min_lt_two_le (q : ℕ) :
    ((range q).filter (fun r => min r (q - r) < 2)).card ≤ 3 := by
  have hsub : (range q).filter (fun r => min r (q - r) < 2) ⊆ {0, 1, q - 1} := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))

private theorem sum_Ioc_block_minInvDist_le {H : ℝ} (hH : 0 ≤ H) (m₀ : ℕ)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc m₀ (m₀ + q), minInvDist H (α * m) ≤
      3 * H + 4 * q * (Real.log q + 1) := by
  let b₀ : ℤ := round ((α * m₀) * q) - a * m₀
  calc ∑ m ∈ Ioc m₀ (m₀ + q), minInvDist H (α * m)
      ≤ ∑ m ∈ Ioc m₀ (m₀ + q),
          (if min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) < 2 then H
          else min H ((2 * q : ℝ) /
            ((min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun m hm => minInvDist_block_pointwise H m₀ hq hα hm
    _ = ∑ r ∈ range q, (if min r (q - r) < 2 then H
          else min H ((2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ))) :=
        sum_Ioc_block_biject_range hq hcop b₀ m₀
          (fun r => if min r (q - r) < 2 then H
            else min H ((2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ)))
    _ ≤ 3 * H + 4 * q * (Real.log q + 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not (range q) (fun r => min r (q - r) < 2)]
        refine add_le_add ?_ ?_
        · calc ∑ r ∈ (range q).filter (fun r => min r (q - r) < 2),
                (if min r (q - r) < 2 then H
                else min H ((2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ)))
              = ∑ _r ∈ (range q).filter (fun r => min r (q - r) < 2), H :=
                Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
            _ ≤ 3 * H := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_min_lt_two_le q) hH
        · calc ∑ r ∈ (range q).filter (fun r => ¬min r (q - r) < 2),
                (if min r (q - r) < 2 then H
                else min H ((2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ)))
              = ∑ r ∈ (range q).filter (fun r => 2 ≤ min r (q - r)),
                  min H ((2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ)) :=
                Finset.sum_congr (by ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega)
                  fun r hr => by
                    have hle : ¬min r (q - r) < 2 := by have := (Finset.mem_filter.mp hr).2; omega
                    simp [hle]
            _ ≤ ∑ r ∈ (range q).filter (fun r => 2 ≤ min r (q - r)),
                  (2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ) :=
                Finset.sum_le_sum fun _ _ => min_le_right _ _
            _ ≤ 2 * (2 * q : ℝ) * (Real.log q + 1) :=
                sum_range_symm_L1 q 2 (by norm_num) (2 * q) (by positivity)
            _ = 4 * q * (Real.log q + 1) := by ring

private theorem sum_Ioc_block_minInvDist_sq_le {H : ℝ} (hH : 0 ≤ H) (m₀ : ℕ)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc m₀ (m₀ + q), (minInvDist H (α * m)) ^ 2 ≤
      3 * H ^ 2 + 12 * H * q := by
  let b₀ : ℤ := round ((α * m₀) * q) - a * m₀
  have hbound : ∀ m ∈ Ioc m₀ (m₀ + q), (minInvDist H (α * m)) ^ 2 ≤
      (if min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) < 2 then H ^ 2
      else (min H ((2 * q : ℝ) /
        ((min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) : ℝ))) ^ 2) := by
    intro m hm
    have hpt : minInvDist H (α * m) ≤
        if min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) < 2 then H
        else min H ((2 * q : ℝ) /
          ((min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) : ℝ)) :=
      minInvDist_block_pointwise H m₀ hq hα hm
    by_cases hs : min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) < 2 <;>
      simp only [hs, ↓reduceIte] at hpt ⊢ <;>
      exact pow_le_pow_left₀ (minInvDist_nonneg hH _) hpt 2
  calc ∑ m ∈ Ioc m₀ (m₀ + q), (minInvDist H (α * m)) ^ 2
      ≤ ∑ m ∈ Ioc m₀ (m₀ + q),
          (if min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) < 2 then H ^ 2
          else (min H ((2 * q : ℝ) /
            ((min (shiftRes b₀ a q m) (q - shiftRes b₀ a q m) : ℕ) : ℝ))) ^ 2) :=
        Finset.sum_le_sum hbound
    _ = ∑ r ∈ range q, (if min r (q - r) < 2 then H ^ 2
          else (min H ((2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ))) ^ 2) :=
        sum_Ioc_block_biject_range hq hcop b₀ m₀
          (fun r => if min r (q - r) < 2 then H ^ 2
            else (min H ((2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ))) ^ 2)
    _ ≤ 3 * H ^ 2 + 12 * H * q := by
        rw [← Finset.sum_filter_add_sum_filter_not (range q) (fun r => min r (q - r) < 2)]
        refine add_le_add ?_ ?_
        · calc ∑ r ∈ (range q).filter (fun r => min r (q - r) < 2),
                (if min r (q - r) < 2 then H ^ 2
                else (min H ((2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ))) ^ 2)
              = ∑ _r ∈ (range q).filter (fun r => min r (q - r) < 2), H ^ 2 :=
                Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
            _ ≤ 3 * H ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_min_lt_two_le q)
                  (sq_nonneg _)
        · calc ∑ r ∈ (range q).filter (fun r => ¬min r (q - r) < 2),
                (if min r (q - r) < 2 then H ^ 2
                else (min H ((2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ))) ^ 2)
              = ∑ r ∈ (range q).filter (fun r => 2 ≤ min r (q - r)),
                  (min H ((2 * q : ℝ) / ((min r (q - r) : ℕ) : ℝ))) ^ 2 :=
                Finset.sum_congr (by ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega)
                  fun r hr => by
                    have hle : ¬min r (q - r) < 2 := by have := (Finset.mem_filter.mp hr).2; omega
                    simp [hle]
            _ ≤ 6 * (2 * q : ℝ) * H := sum_range_symm_L2 q (2 * q) H (by positivity) hH
            _ = 12 * H * q := by ring

private theorem shiftRes_zero_injOn_and_sub {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) :
    Set.InjOn (shiftRes 0 a q) (Ioc 0 (q / 2) : Set ℕ) ∧
      (Ioc 0 (q / 2)).image (shiftRes 0 a q) ⊆
        (range q).filter (fun r => 1 ≤ min r (q - r)) ∧
      ∀ m ∈ Ioc 0 (q / 2), 1 ≤ min (shiftRes 0 a q m) (q - shiftRes 0 a q m) := by
  have : NeZero q := ⟨by omega⟩
  have hinj : Set.InjOn (shiftRes 0 a q) (Ioc 0 (q / 2) : Set ℕ) :=
    (injOn_shiftRes hq hcop 0 0).mono
      (Finset.coe_subset.mpr (Finset.Ioc_subset_Ioc_right (by omega)))
  have h1 : ∀ m ∈ Ioc 0 (q / 2), 1 ≤ min (shiftRes 0 a q m) (q - shiftRes 0 a q m) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hr_ne : shiftRes 0 a q m ≠ 0 := by
      intro h0
      have hZ : ((0 + a * m : ℤ) : ZMod q) = 0 :=
        ZMod.val_injective q (by simpa [shiftRes] using h0)
      rw [zero_add] at hZ
      have hdvd : (q : ℤ) ∣ a * m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hZ
      have hm_dvd : q ∣ m := Int.natCast_dvd_natCast.mp
        ((Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)).symm.dvd_of_dvd_mul_left hdvd)
      have : q ≤ m := Nat.le_of_dvd hm.1 hm_dvd
      omega
    have hr_lt : shiftRes 0 a q m < q := ZMod.val_lt _
    omega
  refine ⟨hinj, fun r hr => ?_, h1⟩
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), h1 m hm⟩

private theorem half_block_pointwise (H : ℝ) {q : ℕ} (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    {m : ℕ} (hm : m ∈ Ioc 0 (q / 2)) :
    minInvDist H (α * m) ≤
      min H ((q : ℝ) / ((min (shiftRes 0 a q m) (q - shiftRes 0 a q m) : ℕ) : ℝ)) := by
  have hs1 := (shiftRes_zero_injOn_and_sub hq hcop).2.2 m hm
  rw [Finset.mem_Ioc] at hm
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set s := min (shiftRes 0 a q m) (q - shiftRes 0 a q m)
  have hdiff : |α * m - ((0 + a * m : ℤ) : ℝ) / q| ≤ 1 / (2 * q) := by
    have hm_half : (m : ℝ) ≤ q / 2 := by cast_linarith [(by omega : 2 * m ≤ q)]
    rw [zero_add, show α * m - ((a * m : ℤ) : ℝ) / q = (α - (a : ℝ) / q) * m by
      push_cast
      ring, abs_mul, Nat.abs_cast]
    exact (mul_le_mul hα hm_half (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by field_simp [hq_pos.ne'])
  have hdist : (s : ℝ) / (2 * q) ≤ distToInt (α * m) := by
    have htri := distToInt_sub_le_distToInt (((0 + a * m : ℤ) : ℝ) / q) (α * m)
    rw [distToInt_shiftRes_sub hq 0 a m, abs_sub_comm] at htri
    calc (s : ℝ) / (2 * q) ≤ ((s : ℝ) - 1 / 2) / q := by
          rw [div_le_div_iff₀ (by positivity) hq_pos]
          cast_nlinarith [hs1]
      _ = (s : ℝ) / q - 1 / (2 * q) := by ring
      _ ≤ (s : ℝ) / q - |α * m - ((0 + a * m : ℤ) : ℝ) / q| := sub_le_sub_left hdiff _
      _ ≤ distToInt (α * m) := htri
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hdist_pos : 0 < distToInt (α * m) := lt_of_lt_of_le (by positivity) hdist
  refine le_min (minInvDist_le H _) ((minInvDist_le_inv hdist_pos.ne').trans ?_)
  calc 1 / (2 * distToInt (α * m)) ≤ 1 / (2 * ((s : ℝ) / (2 * q))) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left hdist zero_le_two)
    _ = (q : ℝ) / s := by field_simp [hq_pos.ne', hsR.ne']

private theorem sum_Ioc_half_minInvDist_le (H : ℝ)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 (q / 2), minInvDist H (α * m) ≤ 2 * q * (Real.log q + 1) := by
  obtain ⟨hinj, hsub, _⟩ := shiftRes_zero_injOn_and_sub hq hcop
  calc ∑ m ∈ Ioc 0 (q / 2), minInvDist H (α * m)
      ≤ ∑ m ∈ Ioc 0 (q / 2),
          (q : ℝ) / ((min (shiftRes 0 a q m) (q - shiftRes 0 a q m) : ℕ) : ℝ) :=
        Finset.sum_le_sum fun m hm =>
          (half_block_pointwise H hq hcop hα hm).trans (min_le_right _ _)
    _ = ∑ r ∈ (Ioc 0 (q / 2)).image (shiftRes 0 a q), (q : ℝ) / ((min r (q - r) : ℕ) : ℝ) :=
        (Finset.sum_image (f := fun r : ℕ => (q : ℝ) / ((min r (q - r) : ℕ) : ℝ)) hinj).symm
    _ ≤ ∑ r ∈ (range q).filter (fun r => 1 ≤ min r (q - r)),
          (q : ℝ) / ((min r (q - r) : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 * q * (Real.log q + 1) := sum_range_symm_L1 q 1 le_rfl q (Nat.cast_nonneg q)

/-- Half-modulus L² Vinogradov spacing bound for constant height `H` over `Ioc 0 (q / 2)`. -/
theorem sum_Ioc_half_minInvDist_sq_le {H : ℝ} (hH : 0 ≤ H)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 (q / 2), (minInvDist H (α * m)) ^ 2 ≤ 8 * H * q := by
  obtain ⟨hinj, hsub, _⟩ := shiftRes_zero_injOn_and_sub hq hcop
  have hpart1 : ∑ r ∈ (range q).filter (fun r => min r (q - r) = 1),
      (min H ((q : ℝ) / ((min r (q - r) : ℕ) : ℝ))) ^ 2 ≤ 2 * H * q := by
    rw [Finset.sum_congr rfl fun r hr => show (min H ((q : ℝ) /
      ((min r (q - r) : ℕ) : ℝ))) ^ 2 = (min H (q : ℝ)) ^ 2 by
        rw [(Finset.mem_filter.mp hr).2, Nat.cast_one, div_one],
      Finset.sum_const, nsmul_eq_mul]
    have hmul : (min H (q : ℝ)) ^ 2 ≤ H * q :=
      (sq (min H (q : ℝ))).symm ▸ mul_le_mul (min_le_left _ _) (min_le_right _ _)
        (le_min hH (Nat.cast_nonneg _)) hH
    exact (mul_le_mul (by exact_mod_cast fiber_symm_card_le q 1) hmul
      (sq_nonneg _) zero_le_two).trans_eq (by ring)
  have hle : ∑ m ∈ Ioc 0 (q / 2), (minInvDist H (α * m)) ^ 2 ≤
      ∑ r ∈ (range q).filter (fun r => min r (q - r) = 1),
        (min H ((q : ℝ) / ((min r (q - r) : ℕ) : ℝ))) ^ 2 +
      ∑ r ∈ (range q).filter (fun r => 2 ≤ min r (q - r)),
        (min H ((q : ℝ) / ((min r (q - r) : ℕ) : ℝ))) ^ 2 := by
    refine (((Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (minInvDist_nonneg hH _)
      (half_block_pointwise H hq hcop hα hm) 2).trans_eq (Finset.sum_image (f := fun r : ℕ =>
        (min H ((q : ℝ) / ((min r (q - r) : ℕ) : ℝ))) ^ 2) hinj).symm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)).trans_eq ?_
    rw [← Finset.sum_filter_add_sum_filter_not ((range q).filter (fun r => 1 ≤ min r (q - r)))
      (fun r => min r (q - r) = 1), Finset.filter_filter, Finset.filter_filter]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr (Finset.ext fun r => by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega) fun _ _ => rfl)
      (Finset.sum_congr (Finset.ext fun r => by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega) fun _ _ => rfl)
  linarith [sum_range_symm_L2 q q H (Nat.cast_nonneg q) hH]

private theorem sum_Ioc_le_sum_blocks {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (L R q : ℕ) (hq : 1 ≤ q) :
    ∑ m ∈ Ioc L R, f m ≤
      ∑ b ∈ range ((R - L) / q + 1), ∑ m ∈ Ioc (L + b * q) (L + b * q + q), f m := by
  have hcov : Ioc L R ⊆
      (range ((R - L) / q + 1)).biUnion (fun b => Ioc (L + b * q) (L + b * q + q)) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_biUnion]
    refine ⟨(m - L - 1) / q,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
      Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · have := Nat.div_mul_le_self (m - L - 1) q
      omega
    · have h1 := Nat.lt_mul_div_succ (m - L - 1) hq
      rw [mul_add, mul_one, mul_comm q] at h1
      omega
  calc ∑ m ∈ Ioc L R, f m
      ≤ ∑ m ∈ (range ((R - L) / q + 1)).biUnion
            (fun b => Ioc (L + b * q) (L + b * q + q)), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun m _ _ => hf m)
    _ = ∑ b ∈ range ((R - L) / q + 1), ∑ m ∈ Ioc (L + b * q) (L + b * q + q), f m := by
        refine Finset.sum_biUnion fun b₁ _ b₂ _ hne => Finset.disjoint_left.mpr fun m h1 h2 => ?_
        rw [Finset.mem_Ioc] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : b₁ * q + q ≤ b₂ * q := by nlinarith
          omega
        · have : b₂ * q + q ≤ b₁ * q := by nlinarith
          omega

/-- Vinogradov spacing bound for constant height `H` over `Ioc 0 M`. -/
theorem sum_Ioc_minInvDist_const_le (M : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 M, minInvDist H (α * m) ≤
      4 * ((M / q : ℕ) + 1 : ℝ) * (H + q * (Real.log q + 1)) := by
  calc ∑ m ∈ Ioc 0 M, minInvDist H (α * m)
      ≤ ∑ b ∈ range (M / q + 1), ∑ m ∈ Ioc (0 + b * q) (0 + b * q + q), minInvDist H (α * m) := by
        simpa only [Nat.sub_zero] using
          sum_Ioc_le_sum_blocks (fun m => minInvDist_nonneg hH (α * m)) 0 M q hq
    _ ≤ ∑ _b ∈ range (M / q + 1), (3 * H + 4 * q * (Real.log q + 1)) :=
        Finset.sum_le_sum fun b _ => sum_Ioc_block_minInvDist_le hH (0 + b * q) hq hcop hα
    _ = ((M / q + 1 : ℕ) : ℝ) * (3 * H + 4 * q * (Real.log q + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 4 * ((M / q : ℕ) + 1 : ℝ) * (H + q * (Real.log q + 1)) := by
        have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
        cast_nlinarith [hlog]

private theorem sum_range_add_one_inv_le {K M : ℕ} (hKM : K ≤ M) :
    ∑ b ∈ range K, ((b + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log M + 1 := by
  have hinv : ∑ b ∈ range K, ((b + 1 : ℕ) : ℝ)⁻¹ = ∑ k ∈ Icc 1 K, (k : ℝ)⁻¹ := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => (k : ℝ)⁻¹) 0 K 1, zero_add]
    exact Finset.sum_congr (by ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
      fun _ _ => rfl
  exact hinv ▸ sum_Icc_inv_le_log hKM

private theorem sum_Ioc_split_three_le {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (M q : ℕ) :
    ∑ m ∈ Ioc 0 M, f m ≤
      ∑ m ∈ Ioc 0 (min M (q / 2)), f m +
        ∑ m ∈ Ioc (q / 2) (min M q), f m +
        ∑ m ∈ Ioc q M, f m := by
  have hunion : ∀ s t : Finset ℕ, ∑ m ∈ s ∪ t, f m ≤ ∑ m ∈ s, f m + ∑ m ∈ t, f m := fun s t => by
    have h1 := Finset.sum_sdiff_eq_sub (Finset.subset_union_left : s ⊆ s ∪ t) (f := f)
    have h2 : ∑ m ∈ (s ∪ t) \ s, f m ≤ ∑ m ∈ t, f m := Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left
        (Finset.mem_sdiff.mp hx).2) fun m _ _ => hf m
    linarith
  have hsub : Ioc 0 M ⊆ Ioc 0 (min M (q / 2)) ∪ Ioc (q / 2) (min M q) ∪ Ioc q M := fun m hm => by
    rw [Finset.mem_Ioc] at hm
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hf m).trans
    ((hunion _ _).trans (add_le_add (hunion _ _) le_rfl))

private theorem log_cast_add_one_le {k N : ℕ} (hkN : k ≤ N) (hN : 1 ≤ N) :
    0 ≤ Real.log k + 1 ∧ Real.log k + 1 ≤ Real.log N + 1 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Nat.cast_zero, Real.log_zero, zero_add]
    exact ⟨zero_le_one, by linarith [Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)]⟩
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    exact ⟨by linarith [Real.log_nonneg (by exact_mod_cast hk1 : (1 : ℝ) ≤ k)],
      by linarith [Real.log_le_log (Nat.cast_pos.mpr hk1) (Nat.cast_le.mpr hkN)]⟩

private theorem one_le_log_nat_add_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ Real.log N + 1 := by
  linarith [Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)]

private theorem sum_Ioc_minInvDist_div_tail_le (M q : ℕ) {X : ℝ} (hX : 0 ≤ X)
    (hM : 1 ≤ M) (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc q M, minInvDist (X / m) (α * m) ≤
      3 * (X / q) * (Real.log M + 1) + 4 * M * (Real.log q + 1) := by
  have hlog_q := (log_cast_add_one_le le_rfl hq).1
  have hlog_M := (log_cast_add_one_le le_rfl hM).1
  rcases le_or_gt M q with hMq | hqM
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hMq), Finset.sum_empty]
    positivity
  · have hK_le : (M - q) / q + 1 ≤ M / q := by
      rw [← Nat.add_div_right (M - q) hq, Nat.sub_add_cancel hqM.le]
    have hMqR : (((M - q) / q + 1 : ℕ) : ℝ) * q ≤ M :=
      by exact_mod_cast (Nat.mul_le_mul_right q hK_le).trans (Nat.div_mul_le_self M q)
    have hsum_inv := sum_range_add_one_inv_le (hK_le.trans (Nat.div_le_self M q))
    calc ∑ m ∈ Ioc q M, minInvDist (X / m) (α * m)
        ≤ ∑ b ∈ range ((M - q) / q + 1),
            ∑ m ∈ Ioc (q + b * q) (q + b * q + q), minInvDist (X / ((b + 1 : ℝ) * q)) (α * m) :=
          (sum_Ioc_le_sum_blocks (fun m => minInvDist_nonneg (div_nonneg hX (Nat.cast_nonneg m)) _)
            q M q hq).trans (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun m hm =>
              minInvDist_mono_left (div_le_div_of_nonneg_left hX (by positivity)
                (by cast_linarith [(Finset.mem_Ioc.mp hm).1])) _)
      _ ≤ ∑ b ∈ range ((M - q) / q + 1),
            (3 * (X / ((b + 1 : ℝ) * q)) + 4 * q * (Real.log q + 1)) := Finset.sum_le_sum fun b _ =>
          sum_Ioc_block_minInvDist_le (by positivity) (q + b * q) hq hcop hα
      _ = 3 * (X / q) * ∑ b ∈ range ((M - q) / q + 1), ((b + 1 : ℕ) : ℝ)⁻¹ +
            4 * ((((M - q) / q + 1 : ℕ) : ℝ) * q) * (Real.log q + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.mul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => by
            rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv]
            ring) (by ring)
      _ ≤ 3 * (X / q) * (Real.log M + 1) + 4 * M * (Real.log q + 1) := by gcongr

/-- Vinogradov spacing bound for reciprocal heights `X / m` over `Ioc 0 M`. -/
theorem sum_Ioc_minInvDist_div_le (M : ℕ) {X : ℝ} (hX : 0 ≤ X)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 M, minInvDist (X / m) (α * m) ≤
      10 * (X / q + M + q) * (Real.log (max (M : ℝ) q) + 1) := by
  let LM := Real.log (max (M : ℝ) q) + 1
  have hlog_Mq : 1 ≤ LM :=
    le_add_of_nonneg_left (Real.log_nonneg (le_max_of_le_right (Nat.one_le_cast.mpr hq)))
  rcases eq_or_ne M 0 with rfl | hM
  · rw [Finset.Ioc_self, Finset.sum_empty]
    positivity
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    have hlog_q_le : Real.log q + 1 ≤ LM := by
      linarith [Real.log_le_log (Nat.cast_pos.mpr hq) (le_max_right (M : ℝ) q)]
    have hlog_M_le : Real.log M + 1 ≤ LM := by
      linarith [Real.log_le_log (Nat.cast_pos.mpr hM1) (le_max_left (M : ℝ) q)]
    have hpart1 := ((Finset.sum_le_sum fun m hm => minInvDist_mono_left (div_le_self hX
      (Nat.one_le_cast.mpr (Finset.mem_Ioc.mp hm).1)) _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (min_le_right M (q / 2)))
        fun _ _ _ => minInvDist_nonneg hX _)).trans (sum_Ioc_half_minInvDist_le X hq hcop hα)
    have hle2 : ∀ m ∈ Ioc (q / 2) (min M q), X / m ≤ 2 * X / q := fun m hm => by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1))
        (by positivity)]
      cast_nlinarith [show q ≤ 2 * m by have := (Finset.mem_Ioc.mp hm).1; omega]
    have hpart2 := ((Finset.sum_le_sum fun m hm => minInvDist_mono_left (hle2 m hm) _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc (Nat.zero_le _)
        ((min_le_right _ _).trans (by omega))) fun _ _ _ => minInvDist_nonneg
        (by positivity) _)).trans ((sum_Ioc_block_minInvDist_le (H := 2 * X / q)
      (by positivity) 0 hq hcop hα).trans_eq (show 3 * (2 * X / q) + 4 * q * (Real.log q + 1) =
        6 * (X / q) + 4 * q * (Real.log q + 1) by ring))
    have hcomb := (sum_Ioc_split_three_le (fun _ => minInvDist_nonneg (by positivity) _) M q).trans
      (add_le_add (add_le_add hpart1 hpart2)
        (sum_Ioc_minInvDist_div_tail_le M q hX hM1 hq hcop hα))
    nlinarith [hcomb, mul_le_mul_of_nonneg_left hlog_M_le (show 0 ≤ 3 * (X / q) by positivity),
      mul_le_mul_of_nonneg_left hlog_q_le (show (0 : ℝ) ≤ 6 * q + 4 * M by positivity),
      le_mul_of_one_le_right (show 0 ≤ 6 * (X / q) by positivity) hlog_Mq,
      mul_nonneg (zero_le_one.trans hlog_Mq) (show 0 ≤ X / q + 6 * M + 4 * q by positivity)]

/-- Vinogradov L² spacing bound for constant height `H` over `Ioc L R`. -/
theorem sum_Ioc_minInvDist_const_sq_le (L R : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc L R, (minInvDist H (α * m)) ^ 2 ≤
      (((R - L) / q + 1 : ℕ) : ℝ) * (3 * H ^ 2 + 12 * H * q) := by
  calc ∑ m ∈ Ioc L R, (minInvDist H (α * m)) ^ 2
      ≤ ∑ b ∈ range ((R - L) / q + 1),
          ∑ m ∈ Ioc (L + b * q) (L + b * q + q), (minInvDist H (α * m)) ^ 2 :=
        sum_Ioc_le_sum_blocks (fun _ => sq_nonneg _) L R q hq
    _ ≤ ∑ _b ∈ range ((R - L) / q + 1), (3 * H ^ 2 + 12 * H * q) :=
        Finset.sum_le_sum fun b _ => sum_Ioc_block_minInvDist_sq_le hH (L + b * q) hq hcop hα
    _ = (((R - L) / q + 1 : ℕ) : ℝ) * (3 * H ^ 2 + 12 * H * q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Dyadic L² Vinogradov spacing estimate over `dyadicBlock 0 M j`. -/
theorem sum_Ioc_dyadic_minInvDist_div_sq_le (M j : ℕ) {X : ℝ} (hX : 0 ≤ X)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    (2 ^ j : ℝ) * ∑ m ∈ dyadicBlock 0 M j, (minInvDist (X / m) (α * m)) ^ 2 ≤
      8 * X * q + 12 * X ^ 2 / q + 48 * (2 ^ j : ℝ) * X := by
  set P := 2 ^ j
  let S := dyadicBlock 0 M j
  have hP_posR : (0 : ℝ) < P := Nat.cast_pos.mpr Nat.one_le_two_pow
  have hq_posR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hS_le : ∀ m ∈ S, 0 < m ∧ P ≤ m ∧ m < 2 * P := fun m hm =>
    ⟨(Finset.mem_Ioc.mp (mem_dyadicBlock_iff.mp hm).1).1, (mem_dyadicBlock_iff.mp hm).2.1,
      by simpa [pow_succ, mul_comm] using (mem_dyadicBlock_iff.mp hm).2.2⟩
  have hXP : ∀ m ∈ S, X / m ≤ X / P := fun m hm =>
    div_le_div_of_nonneg_left hX hP_posR (by exact_mod_cast (hS_le m hm).2.1)
  have hmono : ∀ (T T₀ : Finset ℕ) (H' : ℝ), T ⊆ T₀ → (∀ m ∈ T, X / m ≤ H') →
      ∑ m ∈ T, (minInvDist (X / m) (α * m)) ^ 2 ≤ ∑ m ∈ T₀, (minInvDist H' (α * m)) ^ 2 :=
    fun _ _ _ hs hl => (Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (minInvDist_nonneg
      (by positivity) _) (minInvDist_mono_left (hl m hm) _) 2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  have hA : (P : ℝ) * ∑ m ∈ S.filter (fun m => m ≤ q / 2), (minInvDist (X / m) (α * m)) ^ 2 ≤
      8 * X * q :=
    ((mul_le_mul_of_nonneg_left (hmono _ _ (X / P) (fun m hm => Finset.mem_Ioc.mpr
      ⟨(hS_le m (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩)
      fun m hm => hXP m (Finset.mem_filter.mp hm).1) hP_posR.le).trans
      (mul_le_mul_of_nonneg_left (sum_Ioc_half_minInvDist_sq_le (div_nonneg hX hP_posR.le)
        hq hcop hα) hP_posR.le)).trans_eq (by field_simp [hP_posR.ne'])
  have hB : (P : ℝ) * ∑ m ∈ S.filter (fun m => ¬m ≤ q / 2), (minInvDist (X / m) (α * m)) ^ 2 ≤
      12 * X ^ 2 / q + 48 * (P : ℝ) * X := by
    by_cases h2Pq : 2 * P ≤ q
    · have hstep : ∑ m ∈ S.filter (fun m => ¬m ≤ q / 2), (minInvDist (X / m) (α * m)) ^ 2 ≤
          12 * X ^ 2 / (q : ℝ) ^ 2 + 24 * X :=
        (hmono _ (Ioc 0 (0 + q)) (2 * X / q) (fun m hm => Finset.mem_Ioc.mpr
          ⟨(hS_le m (Finset.mem_filter.mp hm).1).1,
            (hS_le m (Finset.mem_filter.mp hm).1).2.2.le.trans (by omega : 2 * P ≤ 0 + q)⟩)
          fun m hm => by
            have hm2 := (Finset.mem_filter.mp hm).2
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hq_posR]
            cast_nlinarith [show q ≤ 2 * m by omega]).trans
          ((sum_Ioc_block_minInvDist_sq_le (H := 2 * X / q) (by positivity) 0 hq hcop hα).trans_eq
            (by rw [div_pow, mul_assoc, div_mul_cancel₀ _ hq_posR.ne']; ring))
      have h1 : (P : ℝ) * (12 * X ^ 2 / (q : ℝ) ^ 2) ≤ 12 * X ^ 2 / q :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : P ≤ q)) (by positivity)).trans_eq
          (by field_simp [hq_posR.ne'])
      linarith [mul_le_mul_of_nonneg_left hstep hP_posR.le, mul_nonneg hP_posR.le hX]
    · have hq_lt : q < 2 * P := lt_of_not_ge h2Pq
      have hstep : ∑ m ∈ S.filter (fun m => ¬m ≤ q / 2), (minInvDist (X / m) (α * m)) ^ 2 ≤
          ((P / q + 1 : ℕ) : ℝ) * (3 * (X / P) ^ 2 + 12 * (X / P) * q) :=
        (hmono _ (Ioc (P - 1) (2 * P - 1)) (X / P) (fun m hm => Finset.mem_Ioc.mpr
          ⟨Nat.sub_one_lt_of_le Nat.one_le_two_pow (hS_le m (Finset.mem_filter.mp hm).1).2.1,
            Nat.le_sub_one_of_lt (hS_le m (Finset.mem_filter.mp hm).1).2.2⟩)
          fun m hm => hXP m (Finset.mem_filter.mp hm).1).trans
          ((sum_Ioc_minInvDist_const_sq_le (P - 1) (2 * P - 1) (div_nonneg hX hP_posR.le)
            hq hcop hα).trans_eq (by rw [show 2 * P - 1 - (P - 1) = P by omega]))
      have hK_le : ((P / q + 1 : ℕ) : ℝ) ≤ 4 * P / q := (le_div_iff₀ hq_posR).mpr <| by
        have := Nat.div_mul_le_self P q
        exact_mod_cast (show (P / q + 1) * q ≤ 4 * P by nlinarith)
      exact (mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_right hK_le
        (by positivity))) hP_posR.le).trans_eq (by
          field_simp [hP_posR.ne', hq_posR.ne']
          ring)
  rw [show (2 ^ j : ℝ) = (P : ℝ) by norm_cast,
    ← Finset.sum_filter_add_sum_filter_not S (fun m => m ≤ q / 2), mul_add]
  linarith [hA, hB]

/-! ### Vaughan–Vinogradov exponential sum bounds -/

private theorem two_mul_log_two_gt_one : (1 : ℝ) < 2 * Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ 2 := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  simpa using hlog

private theorem nat_log2_add_one_le (N : ℕ) : (Nat.log 2 N : ℝ) + 1 ≤ 2 * (Real.log N + 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN
    have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
      have h := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h
    have h1 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
      nlinarith [two_mul_log_two_gt_one, Real.log_nonneg (show (1 : ℝ) ≤ N by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)]
    linarith

private theorem real_log_four_add_four_lt : Real.log 4 + 4 < (27 : ℝ) / 5 := by
  have hexp : (4 : ℝ) ^ (5 : ℕ) < (Real.exp 1) ^ (7 : ℕ) := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : ((4 : ℝ) ^ (5 : ℕ)) < (2.7 : ℝ) ^ (7 : ℕ) := by norm_num
    exact h2.trans (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
  have hlog : Real.log ((4 : ℝ) ^ (5 : ℕ)) < Real.log ((Real.exp 1) ^ (7 : ℕ)) :=
    Real.log_lt_log (by positivity) hexp
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith

private theorem sum_Ioc_minInvDist_diff_le (R₀ V K₀ k₁ : ℕ) (hk₁ : k₁ ∈ Ioc V K₀) (α : ℝ) :
    ∑ k₂ ∈ Ioc V K₀, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) ≤
      R₀ + 2 * ∑ h ∈ Ioc 0 K₀, minInvDist R₀ (α * h) := by
  have hk₁_mem := Finset.mem_Ioc.mp hk₁
  have hmap : ∀ (s : Finset ℕ) (g : ℕ → ℕ), Set.InjOn g (s : Set ℕ) → s.image g ⊆ Ioc 0 K₀ →
      (∀ k₂ ∈ s, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) = minInvDist R₀ (α * (g k₂ : ℝ))) →
      ∑ k₂ ∈ s, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) ≤ ∑ h ∈ Ioc 0 K₀, minInvDist R₀ (α * h) :=
    fun s g hinj hsub heq => (Finset.sum_congr rfl heq).trans_le
      ((Finset.sum_image (f := fun h : ℕ => minInvDist R₀ (α * (h : ℝ))) hinj).symm ▸
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => minInvDist_nonneg
          (Nat.cast_nonneg _) _)
  have hlo := hmap ((Ioc V K₀).filter (· < k₁)) (fun k₂ => k₁ - k₂)
    (fun _ hx _ hy hxy => by
      dsimp only at hxy
      have hx2 := (Finset.mem_filter.mp hx).2
      have hy2 := (Finset.mem_filter.mp hy).2
      omega)
    (Finset.image_subset_iff.mpr fun k₂ hk₂ =>
      Finset.mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_filter.mp hk₂).2,
        (Nat.sub_le k₁ k₂).trans hk₁_mem.2⟩)
    fun k₂ hk₂ => by rw [Nat.cast_sub (Finset.mem_filter.mp hk₂).2.le]
  have hhi := hmap ((Ioc V K₀).filter (k₁ < ·)) (fun k₂ => k₂ - k₁)
    (fun _ hx _ hy hxy => by
      dsimp only at hxy
      have hx2 := (Finset.mem_filter.mp hx).2
      have hy2 := (Finset.mem_filter.mp hy).2
      omega)
    (Finset.image_subset_iff.mpr fun k₂ hk₂ =>
      Finset.mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_filter.mp hk₂).2,
        (Nat.sub_le k₂ k₁).trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk₂).1).2⟩)
    fun k₂ hk₂ => by rw [← minInvDist_neg (R₀ : ℝ), ← mul_neg, neg_sub,
      Nat.cast_sub (Finset.mem_filter.mp hk₂).2.le]
  have hdiag : ∑ k₂ ∈ Ioc V K₀, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) =
      minInvDist R₀ (α * ((k₁ : ℝ) - k₁)) + (∑ k₂ ∈ (Ioc V K₀).filter (· < k₁),
        minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) + ∑ k₂ ∈ (Ioc V K₀).filter (k₁ < ·),
        minInvDist R₀ (α * ((k₁ : ℝ) - k₂))) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ a b =>
      lt_asymm (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2),
      show (Ioc V K₀).filter (· < k₁) ∪ (Ioc V K₀).filter (k₁ < ·) = (Ioc V K₀).erase k₁ from
        Finset.ext fun k₂ => by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_Ioc]
          omega]
    exact (Finset.add_sum_erase (Ioc V K₀) _ hk₁).symm
  linarith [hdiag, minInvDist_le (R₀ : ℝ) (α * ((k₁ : ℝ) - k₁))]

/-- Type II bilinear exponential sum bound via Cauchy–Schwarz dispersion and Vinogradov spacing
(after [Davenport2000]; [IwaniecKowalski2004]; [Vaughan1997]): bounds
`∑_{L₀ < m ≤ R₀} ∑_{V < k ≤ N/m} α_coeff m * β_coeff k * e(α m k)`. -/
theorem norm_bilinear_typeII_ePhase_le (L₀ R₀ V N q : ℕ) (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (α_coeff β_coeff : ℕ → ℂ) :
    ‖∑ m ∈ Ioc L₀ R₀, α_coeff m * ∑ k ∈ Ioc V (N / m), β_coeff k * ePhase (α * (m * k))‖ ≤
      Real.sqrt ((∑ m ∈ Ioc L₀ R₀, ‖α_coeff m‖ ^ 2) *
        (∑ k ∈ Ioc V (N / (L₀ + 1)), ‖β_coeff k‖ ^ 2) *
        (R₀ + 8 * ((N / (L₀ + 1) : ℕ) / (q : ℝ) + 1) * (R₀ + q * (Real.log q + 1)))) := by
  set K₀ := N / (L₀ + 1)
  simp_rw [← Nat.cast_mul]
  refine norm_bilinear_typeII_le_of_inner L₀ R₀ V N α_coeff β_coeff (fun n => ePhase (α * n))
    (D := (R₀ : ℝ) + 8 * ((K₀ : ℝ) / q + 1) * (R₀ + q * (Real.log q + 1))) (fun k₁ hk₁ => ?_)
  have hconst := sum_Ioc_minInvDist_const_le K₀ (H := (R₀ : ℝ)) (Nat.cast_nonneg _) hq hcop hα
  have hK₀_q : ((K₀ / q : ℕ) : ℝ) ≤ (K₀ : ℝ) / q :=
    (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast Nat.div_mul_le_self K₀ q)
  have hRq_nn : 0 ≤ (R₀ : ℝ) + q * (Real.log q + 1) := add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_log_nat_add_one hq)))
  calc ∑ k₂ ∈ Ioc V K₀, _
      ≤ ∑ k₂ ∈ Ioc V K₀, minInvDist R₀ (α * ((k₁ : ℝ) - k₂)) := Finset.sum_le_sum fun k₂ _ => by
        simp_rw [star_ePhase, ← ePhase_add, show ∀ m : ℕ, α * ((m * k₁ : ℕ) : ℝ) +
          -(α * ((m * k₂ : ℕ) : ℝ)) = α * ((k₁ : ℝ) - k₂) * m from fun m => by push_cast; ring]
        exact (norm_sum_Ioc_ePhase_le_minInvDist _ _ _).trans (minInvDist_mono_left
          (Nat.cast_le.mpr ((Nat.sub_le _ L₀).trans (min_le_left R₀ _))) _)
    _ ≤ R₀ + 2 * ∑ h ∈ Ioc 0 K₀, minInvDist R₀ (α * h) :=
        sum_Ioc_minInvDist_diff_le R₀ V K₀ k₁ hk₁ α
    _ ≤ R₀ + 2 * (4 * ((K₀ / q : ℕ) + 1 : ℝ) * (R₀ + q * (Real.log q + 1))) := by gcongr
    _ ≤ R₀ + 8 * ((K₀ : ℝ) / q + 1) * (R₀ + q * (Real.log q + 1)) := by nlinarith

private theorem rpow_le_E_sq_triple (N q : ℕ) {K E : ℝ} (hK : 0 ≤ K)
    (hE : E = (N : ℝ) / Real.sqrt q + Real.sqrt (N * K) + Real.sqrt (N * q)) :
    (N : ℝ) * K ≤ E ^ 2 ∧ (N : ℝ) ^ 2 / q ≤ E ^ 2 ∧ (N : ℝ) * q ≤ E ^ 2 := by
  have hNK : Real.sqrt (N * K) ≤ E := by
    rw [hE]
    linarith [div_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg q), Real.sqrt_nonneg (N * q)]
  have hNdiv : (N : ℝ) / Real.sqrt q ≤ E := by
    rw [hE]
    linarith [Real.sqrt_nonneg (N * K), Real.sqrt_nonneg (N * q)]
  have hNq : Real.sqrt (N * q) ≤ E := by
    rw [hE]
    linarith [div_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg q), Real.sqrt_nonneg (N * K)]
  refine ⟨(Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) hK)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNK 2), ?_,
    (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNq 2)⟩
  calc (N : ℝ) ^ 2 / q = ((N : ℝ) / Real.sqrt q) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    _ ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) hNdiv 2

private theorem vaughan_cutoff_bounds {N : ℕ} (hN : 1 ≤ N) {α β τ θ : ℝ}
    (hsum : α + β = 1) (h2α : 2 * α = τ) (h1β : (1 + β) / 2 = θ) :
    let U := Nat.floor ((N : ℝ) ^ α)
    (U : ℝ) ≤ (N : ℝ) ^ α ∧ ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ τ ∧
      ((N / (U + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ β ∧
      Real.sqrt (N * (N : ℝ) ^ β) = (N : ℝ) ^ θ := by
  intro U
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hU_le : (U : ℝ) ≤ (N : ℝ) ^ α := Nat.floor_le (by positivity)
  have hU_gt : (N : ℝ) ^ α < (U : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨hU_le, ?_, ?_, ?_⟩
  · push_cast
    exact (mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hN_pos, ← two_mul, h2α])
  · calc ((N / (U + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((U : ℝ) + 1) :=
          (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N (U + 1))
      _ ≤ (N : ℝ) / (N : ℝ) ^ α := div_le_div_of_nonneg_left hN_pos.le (by positivity) hU_gt.le
      _ = (N : ℝ) ^ β := by
          rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos, add_comm,
            hsum, Real.rpow_one]
  · rw [← h1β, show (N : ℝ) * (N : ℝ) ^ β = ((N : ℝ) ^ ((1 + β) / 2)) ^ 2 by
      calc (N : ℝ) * (N : ℝ) ^ β = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ β := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + β) := (Real.rpow_add hN_pos _ _).symm
        _ = ((N : ℝ) ^ ((1 + β) / 2)) ^ 2 := by rw [sq, ← Real.rpow_add hN_pos]; congr 1; ring]
    exact Real.sqrt_sq (by positivity)

private theorem norm_ePhase_triv_cases {N q k deg : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {C c0 L E θ : ℝ} (hC : 0 ≤ C) (hC2 : 2 * C ≤ c0) (hL : 1 ≤ L)
    (hθ : (1 : ℝ) / k + θ = 1) (_hθ_nn : 0 ≤ θ)
    (hE : E = (N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q))
    (hcase : N < q ∨ N < 2 ^ k) {z : ℂ} (htriv : ‖z‖ ≤ C * N) :
    ‖z‖ ≤ c0 * E * L ^ deg := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hE_θ : (N : ℝ) ^ θ ≤ E := by
    rw [hE]
    linarith [div_nonneg hN_pos.le (Real.sqrt_nonneg q), Real.sqrt_nonneg (N * q)]
  have hE_nn : 0 ≤ E := (Real.rpow_nonneg hN_pos.le θ).trans hE_θ
  have hc0_nn : 0 ≤ c0 := by linarith
  have hCN : C * N ≤ c0 * E := by
    rcases hcase with hNq | hN2k
    · have hNqE : (N : ℝ) ≤ E := by
        have hsq : (N : ℝ) ≤ Real.sqrt (N * q) :=
          Real.le_sqrt_of_sq_le (by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNq.le) hN_pos.le)
        rw [hE]
        linarith [div_nonneg hN_pos.le (Real.sqrt_nonneg q), Real.rpow_nonneg hN_pos.le θ]
      exact (mul_le_mul_of_nonneg_left hNqE hC).trans
        (mul_le_mul_of_nonneg_right (by linarith) hE_nn)
    · have h1k : (N : ℝ) ^ ((1 : ℝ) / k) ≤ 2 := by
        have hpow : (N : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) := by exact_mod_cast hN2k.le
        calc (N : ℝ) ^ ((1 : ℝ) / k) ≤ ((2 : ℝ) ^ (k : ℕ)) ^ ((1 : ℝ) / k) :=
              Real.rpow_le_rpow hN_pos.le hpow (by positivity)
          _ = 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      have hN_le : (N : ℝ) ≤ 2 * E := by
        calc (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / k) * (N : ℝ) ^ θ := by
              rw [← Real.rpow_add hN_pos, hθ, Real.rpow_one]
          _ ≤ 2 * (N : ℝ) ^ θ := mul_le_mul_of_nonneg_right h1k (Real.rpow_nonneg hN_pos.le θ)
          _ ≤ 2 * E := by linarith
      exact ((mul_le_mul_of_nonneg_left hN_le hC).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hC2 hE_nn)
  exact (htriv.trans hCN).trans (le_mul_of_one_le_right (mul_nonneg hc0_nn hE_nn) (one_le_pow₀ hL))

private theorem sum_Ioc_complex_ofReal_norm_sq_le (L R : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Ioc L R, ‖(g m : ℂ)‖ ^ 2 ≤ ∑ m ∈ Ioc 0 R, g m ^ 2 := by
  exact (Finset.sum_congr rfl fun m _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
      fun _ _ _ => sq_nonneg _)

private theorem norm_ePhase_of_cutoff_regime {N q k deg : ℕ} (hN : 2 ≤ N)
    (hk : 1 ≤ k) {C c0 θ : ℝ} (hC : 0 ≤ C) (hC2 : 2 * C ≤ c0)
    (hθ : (1 : ℝ) / k + θ = 1) (hθ_nn : 0 ≤ θ) {z : ℂ} (htriv : ‖z‖ ≤ C * N)
    (hbig : q ≤ N → 2 ^ k ≤ N → 1 ≤ Real.log N + 1 →
      ‖z‖ ≤ c0 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ deg) :
    ‖z‖ ≤ c0 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q)) *
      (Real.log N + 1) ^ deg := by
  have hL1 := one_le_log_nat_add_one (by omega : 1 ≤ N)
  by_cases hcase : N < q ∨ N < 2 ^ k
  · exact norm_ePhase_triv_cases (by omega) hk hC hC2 hL1 hθ hθ_nn rfl hcase htriv
  · push Not at hcase
    exact hbig hcase.1 hcase.2 hL1

private theorem cast_U_le_E {N q U : ℕ} (hN : 1 ≤ N) {α θ : ℝ} (hαθ : α ≤ θ)
    (hU : (U : ℝ) ≤ (N : ℝ) ^ α) :
    (U : ℝ) ≤ (N : ℝ) / Real.sqrt q + (N : ℝ) ^ θ + Real.sqrt (N * q) := by
  have h1 : (U : ℝ) ≤ (N : ℝ) ^ θ := hU.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN) hαθ)
  linarith [div_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg q), Real.sqrt_nonneg (N * q)]

private theorem card_Icc_le_two_log {a b N : ℕ} (hb : b ≤ Nat.log 2 N) :
    ((Icc a b).card : ℝ) ≤ 2 * (Real.log N + 1) := by
  have hle : (Icc a b).card ≤ Nat.log 2 N + 1 := by
    simp only [Nat.card_Icc]
    omega
  have hleR : ((Icc a b).card : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by exact_mod_cast hle
  exact hleR.trans (nat_log2_add_one_le N)

/-- Dyadic Type II bilinear exponential sum estimate for Vaughan Type II coefficients
(after [Vaughan1977]; [Davenport2000]; [IwaniecKowalski2004]; [Vaughan1997]). -/
theorem norm_sum_dyadic_vaughan_typeII_ePhase_le (N U V q : ℕ)
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    {c : ℕ → ℝ} {A_sq K_max : ℝ} (hA_sq : 0 ≤ A_sq)
    (hUV : ((N / (V + 1) : ℕ) : ℝ) ≤ K_max ∧ ((N / (U + 1) : ℕ) : ℝ) ≤ K_max)
    (hc_sq : ∀ R, R ≤ N / (V + 1) → ∑ m ∈ Ioc 0 R, (c m) ^ 2 ≤ A_sq * R) :
    ∑ j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 (N / (V + 1))),
        ‖∑ m ∈ dyadicBlock U (N / (V + 1)) j, (c m : ℂ) *
          ∑ k ∈ Ioc V (N / m), (vaughanTypeIICoeff (R := ℝ) V k : ℂ) * ePhase (α * (m * k))‖ ≤
      2 * Real.sqrt (82 * A_sq) *
        ((N : ℝ) / Real.sqrt q + Real.sqrt (N * K_max) + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ 3 := by
  let E : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt (N * K_max) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  have hL1 : 1 ≤ L := one_le_log_nat_add_one (by omega : 1 ≤ N)
  obtain ⟨hlogq, hlog_q⟩ := log_cast_add_one_le hqN (by omega : 1 ≤ N)
  have hE_terms := rpow_le_E_sq_triple N q ((Nat.cast_nonneg _).trans hUV.1) (rfl : E = _)
  have hterm : ∀ j ∈ Icc (Nat.log 2 (U + 1)) (Nat.log 2 (N / (V + 1))),
      ‖∑ m ∈ dyadicBlock U (N / (V + 1)) j, (c m : ℂ) *
          ∑ k ∈ Ioc V (N / m), (vaughanTypeIICoeff (R := ℝ) V k : ℂ) * ePhase (α * (m * k))‖ ≤
        Real.sqrt (82 * A_sq) * E * L ^ 2 := by
    intro j _
    set L₀ := max U (2 ^ j - 1)
    set R₀ := min (N / (V + 1)) (2 ^ (j + 1) - 1)
    rw [dyadicBlock_def U (N / (V + 1)) j]
    rcases le_or_gt R₀ L₀ with hRL | hLR
    · rw [Finset.Ioc_eq_empty (not_lt.mpr hRL), Finset.sum_empty, norm_zero]
      positivity
    · set K₀ := N / (L₀ + 1)
      have hR₀K₀ : (R₀ : ℝ) * K₀ ≤ 2 * N := by exact_mod_cast (Nat.mul_le_mul_right K₀
        (dyadicBlock_right_le_double U _ j)).trans ((Nat.mul_le_mul_left 2
        (Nat.mul_div_le N (L₀ + 1))).trans_eq' (mul_assoc 2 (L₀ + 1) K₀).symm)
      have hα_sq := (sum_Ioc_complex_ofReal_norm_sq_le L₀ R₀ c).trans (hc_sq R₀ (min_le_left _ _))
      have hlog_K₀ := log_cast_add_one_le (Nat.div_le_self N (L₀ + 1)) (by omega : 1 ≤ N)
      have hβ_sq : ∑ k ∈ Ioc V K₀, ‖(vaughanTypeIICoeff (R := ℝ) V k : ℂ)‖ ^ 2 ≤ K₀ * L ^ 3 :=
        ((sum_Ioc_complex_ofReal_norm_sq_le V K₀ _).trans
          (sum_Ioc_vaughanTypeIICoeff_sq_le V K₀)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlog_K₀.1 hlog_K₀.2 3) (Nat.cast_nonneg _))
      have hR₀K : (R₀ : ℝ) ≤ K_max := (Nat.cast_le.mpr (min_le_left _ _)).trans hUV.1
      have hK₀K : (K₀ : ℝ) ≤ K_max := (Nat.cast_le.mpr
        (Nat.div_le_div_left (Nat.succ_le_succ (le_max_left _ _)) (Nat.succ_pos U))).trans hUV.2
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hD_le : (R₀ : ℝ) * K₀ *
          (R₀ + 8 * ((K₀ : ℝ) / q + 1) * (R₀ + q * (Real.log q + 1))) ≤ 82 * E ^ 2 * L := by
        have h2 := pow_le_pow_left₀ (by positivity) hR₀K₀ 2
        have hK_nn : 0 ≤ K_max := hR₀K.trans' (Nat.cast_nonneg _)
        calc (R₀ : ℝ) * K₀ * (R₀ + 8 * ((K₀ : ℝ) / q + 1) * (R₀ + q * (Real.log q + 1)))
            = 9 * ((R₀ : ℝ) * K₀) * R₀ + 8 * ((R₀ : ℝ) * K₀) ^ 2 / q +
                8 * ((R₀ : ℝ) * K₀) * (K₀ + q) * (Real.log q + 1) := by
              field_simp [hq_pos.ne']
              ring
          _ ≤ 9 * (2 * (N : ℝ)) * K_max + 8 * (2 * (N : ℝ)) ^ 2 / q +
                8 * (2 * (N : ℝ)) * (K_max + q) * L := by gcongr
          _ = 18 * ((N : ℝ) * K_max) + 32 * ((N : ℝ) ^ 2 / q) +
                (16 * ((N : ℝ) * K_max) + 16 * ((N : ℝ) * q)) * L := by ring
          _ ≤ 82 * E ^ 2 * L := by nlinarith [hE_terms.1, hE_terms.2.1, hE_terms.2.2,
              le_mul_of_one_le_right (sq_nonneg E) hL1, hL1]
      have hMul : (A_sq * R₀) * (K₀ * L ^ 3) * (R₀ + 8 * ((K₀ : ℝ) / q + 1) *
          (R₀ + q * (Real.log q + 1))) ≤ 82 * A_sq * (E * L ^ 2) ^ 2 :=
        ((mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ A_sq * L ^ 3)).trans_eq'
          (by ring)).trans_eq (by ring)
      refine ((norm_bilinear_typeII_ePhase_le L₀ R₀ V N q hq hcop hα _ _).trans
        (Real.sqrt_le_sqrt ((mul_le_mul (mul_le_mul hα_sq hβ_sq (by positivity)
          (by positivity)) le_rfl (by positivity) (by positivity)).trans hMul))).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
  have hcard : ((Icc (Nat.log 2 (U + 1)) (Nat.log 2 (N / (V + 1)))).card : ℝ) ≤ 2 * L :=
    card_Icc_le_two_log (Nat.log_mono_right (Nat.div_le_self N (V + 1)))
  exact ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
    ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring))

/-- Divisor-weighted Vinogradov spacing estimate over `Ioc 0 M`: bounds
`∑ m ∈ Ioc 0 M, d(m) * min (N / m) (1 / (2 ‖α m‖))` for `M ≤ N` and `1 ≤ q ≤ N`. -/
theorem sum_Ioc_divisor_card_minInvDist_div_le (M N q : ℕ) (hMN : M ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N) {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ}
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Ioc 0 M, (m.divisors.card : ℝ) * minInvDist ((N : ℝ) / m) (α * m) ≤
      24 * ((N : ℝ) / Real.sqrt q + Real.sqrt (N * M) + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ 3 := by
  let E : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt (N * M) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  have hN1 : 1 ≤ N := hq.trans hqN
  have hL1 : 1 ≤ L := one_le_log_nat_add_one hN1
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [Finset.Ioc_self, Finset.sum_empty]
    positivity
  · have hE_tri := rpow_le_E_sq_triple N q (Nat.cast_nonneg M) (rfl : E = _)
    have hE_sq : 8 * (N : ℝ) * q + 12 * (N : ℝ) ^ 2 / q + 48 * (M : ℝ) * N ≤ 68 * E ^ 2 := by
      linarith [hE_tri.2.1, hE_tri.2.2, mul_comm (M : ℝ) N ▸ hE_tri.1,
        show 12 * (N : ℝ) ^ 2 / q = 12 * ((N : ℝ) ^ 2 / q) by ring]
    have hblock : ∀ j ∈ Icc (Nat.log 2 1) (Nat.log 2 M),
        ∑ m ∈ dyadicBlock 0 M j, (m.divisors.card : ℝ) * minInvDist ((N : ℝ) / m) (α * m) ≤
          12 * E * L ^ 2 := by
      intro j hj
      set P := 2 ^ j
      have hP_posR : (0 : ℝ) < P := Nat.cast_pos.mpr Nat.one_le_two_pow
      have hP_le_M : (P : ℝ) ≤ M := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hj).2).trans
          (Nat.pow_log_le_self 2 hM0)
      set K := min M (2 * P - 1)
      have hlogK := log_cast_add_one_le (k := K) ((min_le_left _ _).trans hMN) hN1
      have hd_sq : ∑ m ∈ dyadicBlock 0 M j, (m.divisors.card : ℝ) ^ 2 ≤ 2 * P * L ^ 3 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (by
          rw [dyadicBlock_def]
          exact Finset.Ioc_subset_Ioc (Nat.zero_le _) (by omega)) fun _ _ _ => sq_nonneg _).trans
          ((sum_Ioc_divisor_card_sq_le K).trans (mul_le_mul
            (by exact_mod_cast (min_le_right M (2 * P - 1)).trans (by omega) : (K : ℝ) ≤ 2 * P)
            (pow_le_pow_left₀ hlogK.1 hlogK.2 3) (pow_nonneg hlogK.1 3) (by positivity)))
      have hmin_sq := sum_Ioc_dyadic_minInvDist_div_sq_le M j (Nat.cast_nonneg N) hq hcop hα
      rw [show (2 ^ j : ℝ) = (P : ℝ) by norm_cast] at hmin_sq
      have hmin_sq2 : (P : ℝ) * ∑ m ∈ dyadicBlock 0 M j,
          (minInvDist ((N : ℝ) / m) (α * m)) ^ 2 ≤ 68 * E ^ 2 := hmin_sq.trans <| by
        have : 48 * (P : ℝ) * N ≤ 48 * (M : ℝ) * N := by gcongr
        linarith [hE_sq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (dyadicBlock 0 M j)
        (fun m => (m.divisors.card : ℝ)) (fun m => minInvDist ((N : ℝ) / m) (α * m))
      have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num : 3 ≤ 4)
      refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
        ((mul_le_mul_iff_right₀ hP_posR).mp ?_)
      calc (P : ℝ) * (∑ m ∈ dyadicBlock 0 M j, (m.divisors.card : ℝ) *
              minInvDist ((N : ℝ) / m) (α * m)) ^ 2
          ≤ (∑ m ∈ dyadicBlock 0 M j, (m.divisors.card : ℝ) ^ 2) *
              ((P : ℝ) * ∑ m ∈ dyadicBlock 0 M j, (minInvDist ((N : ℝ) / m) (α * m)) ^ 2) :=
            (mul_le_mul_of_nonneg_left hcs hP_posR.le).trans_eq (by ring)
        _ ≤ (2 * P * L ^ 3) * (68 * E ^ 2) := mul_le_mul hd_sq hmin_sq2 (by positivity)
            (by positivity)
        _ ≤ (P : ℝ) * (12 * E * L ^ 2) ^ 2 := by
            have : 0 ≤ (P : ℝ) * L ^ 3 * E ^ 2 := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hL34
              (by positivity : 0 ≤ 2 * (P : ℝ) * 68 * E ^ 2)]
    have hcard : ((Icc (Nat.log 2 1) (Nat.log 2 M)).card : ℝ) ≤ 2 * L :=
      card_Icc_le_two_log (Nat.log_mono_right hMN)
    rw [sum_Ioc_eq_sum_dyadic 0 M]
    exact (((Finset.sum_le_sum hblock).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))).trans_eq (by ring)

/-- Classical Vaughan–Vinogradov exponential sum bound for the von Mangoldt function
(after [Vaughan1977]; [Davenport2000]; [IwaniecKowalski2004]; [Vaughan1997]; explicit
finite-cutoff constant `80`, not a verbatim constant from the cited text). -/
theorem norm_sum_vonMangoldt_ePhase_le {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * ePhase (α * n)‖ ≤
      80 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ 4 := by
  have htriv : ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * ePhase (α * n)‖ ≤ ((27 : ℝ) / 5) * N := by
    simpa only [min_self] using (norm_vaughan_head_le (f := fun n => ePhase (α * n)) N N fun _ =>
      (norm_ePhase _).le).trans (mul_le_mul_of_nonneg_right real_log_four_add_four_lt.le
      (Nat.cast_nonneg _))
  refine norm_ePhase_of_cutoff_regime hN (q := q) (k := 5) (deg := 4) (C := (27 : ℝ) / 5)
    (c0 := 80) (θ := (4 : ℝ) / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) htriv fun hq_le_N _ hL1 => ?_
  let E : ℝ := (N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  obtain ⟨hU_le, hU_sq, hNU, hsqrtE⟩ := vaughan_cutoff_bounds (Nat.one_le_of_lt hN)
    (α := (2 : ℝ) / 5) (β := 3 / 5) (τ := 4 / 5) (θ := 4 / 5) (by norm_num) (by norm_num)
    (by norm_num)
  set U := Nat.floor ((N : ℝ) ^ ((2 : ℝ) / 5))
  have hEq : (q : ℝ) ≤ Real.sqrt (N * q) := Real.le_sqrt_of_sq_le
    ((sq (q : ℝ)).symm ▸ (by exact_mod_cast Nat.mul_le_mul_right q hq_le_N))
  have hEN : (N : ℝ) / q ≤ (N : ℝ) / Real.sqrt q := div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) (Real.sqrt_le_iff.mpr ⟨by positivity,
      (sq (q : ℝ)).symm ▸ (by exact_mod_cast Nat.le_mul_of_pos_left q hq)⟩)
  have hdy := norm_sum_dyadic_vaughan_typeII_ePhase_le N U U q hN hq hq_le_N hcop hα
    (c := fun m => Λ m) (A_sq := (Real.log 4 + 4) * L) (K_max := (N : ℝ) ^ ((3 : ℝ) / 5))
    (by positivity) ⟨hNU, hNU⟩ fun R hR => (sum_Ioc_vonMangoldt_sq_le_all R).trans
      ((mul_le_mul_of_nonneg_left (log_cast_add_one_le (hR.trans (Nat.div_le_self N _))
        (Nat.one_le_of_lt hN)).2 (by positivity)).trans_eq (mul_right_comm _ (R : ℝ) L))
  have hsqrt_c : Real.sqrt (82 * ((Real.log 4 + 4) * L)) ≤ 22 * L := Real.sqrt_le_iff.mpr
    ⟨by positivity, by dsimp only [L]; nlinarith [real_log_four_add_four_lt, hL1]⟩
  have hE_nn : 0 ≤ E := by positivity
  have htII := (hsqrtE ▸ hdy).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsqrt_c zero_le_two) hE_nn) (by positivity)).trans_eq
    (show 2 * (22 * L) * E * L ^ 3 = 44 * E * L ^ 4 by ring))
  have hhead := (mul_le_mul real_log_four_add_four_lt.le (cast_U_le_E (Nat.one_le_of_lt hN)
    (show (2 : ℝ) / 5 ≤ 4 / 5 by norm_num) hU_le : (U : ℝ) ≤ E) (Nat.cast_nonneg _)
    (by positivity)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1 : 1 ≤ L ^ 4))
  have hmain := norm_sum_vonMangoldt_le_of_typeI_typeII N U U (fun n => ePhase (α * n))
    (B₁ := fun d => minInvDist ((N / d : ℕ) : ℝ) (α * d)) (fun n => (norm_ePhase _).le)
    (fun d _ t ht => by
      simp_rw [Nat.cast_mul, ← mul_assoc]
      exact (norm_sum_Ioc_ePhase_le_minInvDist 0 t (α * d)).trans (minInvDist_mono_left
        (Nat.cast_le.mpr ((Nat.sub_le t 0).trans (Finset.mem_Ioc.mp ht).2)) _)) (fun _ _ => le_rfl)
  simp only [Nat.cast_mul] at hmain
  have htI_le : ∀ M : ℕ, M ≤ U * U → Real.log N *
      ∑ m ∈ Ioc 0 (min N M), minInvDist ((N / m : ℕ) : ℝ) (α * m) ≤ 10 * E * L ^ 4 := fun M hM => by
    set M₀ := min N M
    have hlog : 0 ≤ Real.log (max (M₀ : ℝ) q) + 1 ∧ Real.log (max (M₀ : ℝ) q) + 1 ≤ L := by
      rw [← Nat.cast_max]
      exact log_cast_add_one_le (max_le (min_le_left N M) hq_le_N) (Nat.one_le_of_lt hN)
    have hE_sum : (N : ℝ) / q + (M₀ : ℝ) + q ≤ E := add_le_add (add_le_add hEN
      ((Nat.cast_le.mpr (min_le_right N M)).trans ((Nat.cast_le.mpr hM).trans hU_sq))) hEq
    have hsum := (Finset.sum_le_sum fun m hm => minInvDist_mono_left ((le_div_iff₀
      (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hm).1)).mpr (by exact_mod_cast Nat.div_mul_le_self N m) :
      ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m) _).trans ((sum_Ioc_minInvDist_div_le M₀
      (Nat.cast_nonneg _) hq hcop hα).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hE_sum (by norm_num)) hlog.2 hlog.1 (by positivity)))
    exact (mul_le_mul (show Real.log N ≤ L by linarith) hsum (Finset.sum_nonneg fun _ _ =>
      minInvDist_nonneg (Nat.cast_nonneg _) _) (by linarith)).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 4)) (by positivity : 0 ≤ 10 * E)).trans_eq'
      (by ring))
  linarith [hmain, hhead, htI_le (U * U) le_rfl, htI_le U (Nat.le_mul_self U), htII,
    mul_nonneg hE_nn (pow_nonneg (zero_le_one.trans hL1) 4)]

/-- Classical Vaughan–Vinogradov exponential sum bound for the Möbius function
(after [Vaughan1977]; [Davenport2000]; [IwaniecKowalski2004]; [Vaughan1997]; explicit
finite-cutoff constant `50`, not a verbatim constant from the cited text). -/
theorem norm_sum_moebius_ePhase_le {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Ioc 0 N, ((μ n : ℝ) : ℂ) * ePhase (α * n)‖ ≤
      50 * ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((5 : ℝ) / 6) + Real.sqrt (N * q)) *
        (Real.log N + 1) ^ 3 := by
  have hμ_le : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    rcases moebius_eq_or n with h | h | h <;> simp [h]
  have hhead_le : ∀ M : ℕ, ‖∑ n ∈ Ioc 0 M, ((μ n : ℝ) : ℂ) * ePhase (α * n)‖ ≤ M := fun M => by
    calc _ ≤ ∑ n ∈ Ioc 0 M, ‖((μ n : ℝ) : ℂ) * ePhase (α * n)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Ioc 0 M, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ePhase, mul_one]
          exact hμ_le n
      _ = M := by simp
  refine norm_ePhase_of_cutoff_regime hN (q := q) (k := 6) (deg := 3) (C := (1 : ℝ))
    (c0 := 50) (θ := (5 : ℝ) / 6) (by norm_num) zero_le_one (by norm_num) (by norm_num)
    (by norm_num) ((hhead_le N).trans_eq (one_mul _).symm) fun hq_le_N _ hL1 => ?_
  set U := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))
  obtain ⟨hU_le, hU_sq, hNU, hsqrt23⟩ := vaughan_cutoff_bounds (Nat.one_le_of_lt hN)
    (α := (1 : ℝ) / 3) (β := 2 / 3) (τ := 2 / 3) (θ := 5 / 6) (by norm_num) (by norm_num)
    (by norm_num)
  let E : ℝ := (N : ℝ) / Real.sqrt q + (N : ℝ) ^ ((5 : ℝ) / 6) + Real.sqrt (N * q)
  let L : ℝ := Real.log N + 1
  have hvaughan := sum_Ioc_moebius_smul_eq_vaughan N U U (fun n => ePhase (α * n))
  simp_rw [Complex.real_smul, Nat.cast_mul] at hvaughan
  have htI : ‖∑ m ∈ Ioc 0 (min N (U * U)),
      (vaughanMoebiusTypeICoeff (R := ℝ) U U m : ℂ) * ∑ k ∈ Ioc 0 (N / m), ePhase (α * (m * k))‖ ≤
      24 * E * L ^ 3 := by
    have hmin : Real.sqrt (N * (min N (U * U) : ℕ)) ≤ (N : ℝ) ^ ((5 : ℝ) / 6) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (min_le_right _ _)).trans
        hU_sq) (Nat.cast_nonneg _))).trans_eq hsqrt23
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)).trans
      ((sum_Ioc_divisor_card_minInvDist_div_le (min N (U * U)) N q (min_le_left _ _) hq hq_le_N
        hcop hα).trans (by dsimp only [E]; gcongr))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (abs_vaughanMoebiusTypeICoeff_le_card_divisors U U m) ?_ (norm_nonneg _)
      (by positivity)
    simp_rw [show ∀ k, ePhase (α * (m * k)) = ePhase ((α * m) * k) from fun k => by congr 1; ring]
    exact (norm_sum_Ioc_ePhase_le_minInvDist 0 (N / m) (α * m)).trans (minInvDist_mono_left
      ((le_div_iff₀ (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hm).1)).mpr
        (by exact_mod_cast Nat.div_mul_le_self N m)) _)
  have htII : ‖∑ m ∈ Ioc U (N / (U + 1)), ((μ m : ℝ) : ℂ) *
        ∑ k ∈ Ioc U (N / m), (vaughanTypeIICoeff (R := ℝ) U k : ℂ) * ePhase (α * (m * k))‖ ≤
      20 * E * L ^ 3 := by
    rw [sum_Ioc_eq_sum_dyadic]
    have hdy := (norm_sum_le _ _).trans (norm_sum_dyadic_vaughan_typeII_ePhase_le N U U q hN hq
      hq_le_N hcop hα (c := fun m => (μ m : ℝ)) (A_sq := 1) (K_max := (N : ℝ) ^ ((2 : ℝ) / 3))
      zero_le_one ⟨hNU, hNU⟩ fun R _ => (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun m _ =>
        (sq_abs (μ m : ℝ)).symm ▸ pow_le_one₀ (abs_nonneg _) (hμ_le m)).trans_eq (by simp))
    rw [hsqrt23] at hdy
    have hsqrt82 : Real.sqrt (82 * (1 : ℝ)) ≤ 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact hdy.trans ((by gcongr : 2 * Real.sqrt (82 * 1) * E * L ^ 3 ≤ 2 * 10 * E * L ^ 3).trans_eq
      (by ring))
  have hU2 : (2 : ℝ) * U ≤ 2 * E * L ^ 3 := (mul_le_mul_of_nonneg_left
    (cast_U_le_E (Nat.one_le_of_lt hN) (show (1 : ℝ) / 3 ≤ 5 / 6 by norm_num) hU_le)
    zero_le_two).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1 : 1 ≤ L ^ 3))
  rw [hvaughan]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
  have hEL : 0 ≤ E * L ^ 3 := by positivity
  linarith [(hhead_le (min N U)).trans (Nat.cast_le.mpr (min_le_right N U)), htI, htII, hU2]

private example : minInvDist 5 0 = 5 := by
  rw [minInvDist_def, distToInt_def]
  simp

private example : ‖∑ n ∈ Ioc 0 2, (Λ n : ℂ) * ePhase (0 * n)‖ ≤
    80 * ((2 : ℝ) / Real.sqrt (1 : ℕ) + (2 : ℝ) ^ ((4 : ℝ) / 5) + Real.sqrt (2 * 1)) *
      (Real.log 2 + 1) ^ 4 := by
  simpa using norm_sum_vonMangoldt_ePhase_le (N := 2) (q := 1) (a := 0) (α := 0)
    (by norm_num) (by norm_num) (by decide) (by norm_num)

private example : ‖∑ n ∈ Ioc 0 2, ((μ n : ℝ) : ℂ) * ePhase (0 * n)‖ ≤
    50 * ((2 : ℝ) / Real.sqrt (1 : ℕ) + (2 : ℝ) ^ ((5 : ℝ) / 6) + Real.sqrt (2 * 1)) *
      (Real.log 2 + 1) ^ 3 := by
  simpa using norm_sum_moebius_ePhase_le (N := 2) (q := 1) (a := 0) (α := 0)
    (by norm_num) (by norm_num) (by decide) (by norm_num)

end Cslib.NumberTheory.VaughanIdentity
