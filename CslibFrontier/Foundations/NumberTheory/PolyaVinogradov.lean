/-
Copyright (c) 2026 Diaa Abuelroos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa Abuelroos
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pólya–Vinogradov Character-Sum Bounds

Explicit Pólya–Vinogradov bounds for character sums of non-principal Dirichlet characters
`χ : DirichletCharacter ℂ q` (`q ≥ 1`) over finite integer intervals, together with finite-sum
partial-summation corollaries for monotone weights.

## Main results

* `Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_stdAddChar_le`: geometric-sum bound
  `‖∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (a * (n : ZMod q))‖ ≤ 2 / ‖1 - ZMod.stdAddChar a‖`
  for nonzero `a : ZMod q`.
* `Cslib.ForMathlib.NumberTheory.PolyaVinogradov.sum_inv_norm_one_sub_stdAddChar_le`: explicit
  cosecant-type harmonic estimate
  `∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖1 - ZMod.stdAddChar a‖⁻¹ ≤`
  `(q : ℝ) / Real.pi * Real.log q + (q : ℝ) / 3`.
* `Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le_of_isPrimitive_add`: sharp
  Fourier bound `‖∑ n ∈ Finset.Icc M N, χ n‖ ≤ (2 / π) * √q * log q + (2 / 3) * √q` for
  primitive `χ ≠ 1`.
* `Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le_of_isPrimitive`: single-term
  bound `‖∑ n ∈ Finset.Icc M N, χ n‖ ≤ √q * log q` for primitive `χ ≠ 1`.
* `Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le`: general bound
  `‖∑ n ∈ Finset.Icc M N, χ n‖ ≤ 2 * √q * log q` for arbitrary non-principal `χ ≠ 1` via
  conductor reduction and Möbius sieving of coprime primes.
* `Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_mul_le_of_antitoneOn`,
  `Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_mul_le_of_monotoneOn`: partial
  summation bounds for weighted sums `∑ n ∈ Finset.Icc a b, (w n : ℂ) * χ n` (with general
  interval-bound variants `norm_sum_Icc_mul_le_of_antitoneOn_of_bound` and
  `norm_sum_Icc_mul_le_of_monotoneOn_of_bound`).

## References

* G. Pólya, *Über die Verteilung der quadratischen Reste und Nichtreste* [Polya1918].
* I. M. Vinogradov, *Sur la distribution des résidus et des non-résidus des puissances*
  [Vinogradov1918].
* H. Davenport, *Multiplicative Number Theory* [Davenport2000].
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*
  [MontgomeryVaughan2007].
-/

public section

namespace Cslib.ForMathlib.NumberTheory.PolyaVinogradov

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

/-! ### Exponential-sum and trigonometric bounds on `ZMod q` -/

private theorem inv_sin_sub_inv_le {θ : ℝ} (h0 : 0 < θ) (hpi : θ ≤ Real.pi / 2) :
    (Real.sin θ)⁻¹ - θ⁻¹ ≤ Real.pi ^ 2 / 24 := by
  have hmul : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin h0.le hpi
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hmul
  have hcube : θ - Real.sin θ ≤ θ ^ 3 / 6 := by
    have := Real.sin_ge_sub_cube h0.le
    linarith
  have hsub : (Real.sin θ)⁻¹ - θ⁻¹ = (θ - Real.sin θ) / (θ * Real.sin θ) := by
    field_simp
  rw [hsub]
  calc (θ - Real.sin θ) / (θ * Real.sin θ)
      ≤ (θ ^ 3 / 6) / (θ * (2 / Real.pi * θ)) := by gcongr
    _ = Real.pi / 12 * θ := by
        have hθ : θ ≠ 0 := h0.ne'
        field_simp
        ring
    _ ≤ Real.pi / 12 * (Real.pi / 2) := by gcongr
    _ = Real.pi ^ 2 / 24 := by ring

private theorem stdAddChar_Icc_eq_mul_geom {q : ℕ} [NeZero q] (a : ZMod q)
    {M N : ℤ} (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (a * (n : ZMod q)) =
      ZMod.stdAddChar (a * (M : ZMod q)) *
        ∑ k ∈ Finset.range (N - M + 1).toNat, (ZMod.stdAddChar a) ^ k := by
  set L : ℕ := (N - M + 1).toNat
  have himg : (Finset.range L).image (fun k : ℕ => M + (k : ℤ)) = Finset.Icc M N := by
    ext n
    simp only [mem_image, mem_range, mem_Icc, L]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · intro ⟨hMn, hnN⟩
      refine ⟨(n - M).toNat, ?_, ?_⟩ <;> omega
  have hinj : Set.InjOn (fun k : ℕ => M + (k : ℤ)) (Finset.range L) := by
    intro k₁ _ k₂ _ h
    exact Int.ofNat.inj (add_left_cancel h)
  rw [← himg, sum_image hinj, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [mul_add, ZMod.stdAddChar.map_add_eq_mul, ← ZMod.stdAddChar.map_nsmul_eq_pow,
    nsmul_eq_mul, mul_comm (k : ZMod q) a]

/-- Geometric-sum bound for `ZMod.stdAddChar` over any finite integer interval `Finset.Icc M N`. -/
theorem norm_sum_Icc_stdAddChar_le {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) (M N : ℤ) :
    ‖∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (a * (n : ZMod q))‖ ≤
      2 / ‖(1 : ℂ) - ZMod.stdAddChar a‖ := by
  rcases lt_or_ge N M with hNM | hMN
  · rw [Icc_eq_empty (not_le_of_gt hNM), sum_empty, norm_zero]
    positivity
  rw [stdAddChar_Icc_eq_mul_geom a hMN, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
  set L : ℕ := (N - M + 1).toNat
  have hne : (1 : ℂ) - ZMod.stdAddChar a ≠ 0 := sub_ne_zero.mpr <| Ne.symm fun h =>
    ha (ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  rw [le_div_iff₀' (norm_pos_iff.mpr hne), ← norm_mul, mul_comm, geom_sum_mul_neg]
  calc ‖(1 : ℂ) - (ZMod.stdAddChar a) ^ L‖
      ≤ ‖(1 : ℂ)‖ + ‖(ZMod.stdAddChar a) ^ L‖ := norm_sub_le _ _
    _ = 1 + ‖(ZMod.stdAddChar a : ℂ)‖ ^ L := by rw [norm_one, norm_pow]
    _ = 2 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe, one_pow]; norm_num

private theorem norm_one_sub_stdAddChar_eq_two_sin {q : ℕ} [NeZero q] {r : ℕ}
    (hrq : 2 * r ≤ q) :
    ‖(1 : ℂ) - ZMod.stdAddChar (r : ZMod q)‖ = 2 * Real.sin (Real.pi * r / q) := by
  set θ : ℝ := Real.pi * r / q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ hq_pos two_pos, mul_assoc]
    have h2r : (r : ℝ) * 2 ≤ q := by exact_mod_cast (by omega : r * 2 ≤ q)
    exact mul_le_mul_of_nonneg_left h2r Real.pi_pos.le
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (hθ_le.trans (by linarith [Real.pi_pos]))
  have hcoe := ZMod.stdAddChar_coe (N := q) (r : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at hcoe
  have harg : (2 : ℂ) * Real.pi * Complex.I * (r : ℂ) / (q : ℂ) =
      Complex.I * ((2 * θ : ℝ) : ℂ) := by
    dsimp only [θ]
    push_cast
    ring
  rw [norm_sub_rev, hcoe, harg, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * θ / 2 = θ by ring, Real.norm_of_nonneg (mul_nonneg zero_le_two hsin_nn)]

private theorem inv_norm_one_sub_stdAddChar_le {q : ℕ} [NeZero q] {r : ℕ}
    (hr0 : 0 < r) (hrq : 2 * r ≤ q) (b : Bool) :
    ‖(1 : ℂ) - ZMod.stdAddChar (if b then (r : ZMod q) else -(r : ZMod q))‖⁻¹ ≤
      (q : ℝ) / (2 * Real.pi * r) + Real.pi ^ 2 / 48 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
  set θ : ℝ := Real.pi * r / q
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ hq_pos two_pos, mul_assoc]
    have h2r : (r : ℝ) * 2 ≤ q := by exact_mod_cast (by omega : r * 2 ≤ q)
    exact mul_le_mul_of_nonneg_left h2r Real.pi_pos.le
  have hnorm_eq : ‖(1 : ℂ) - ZMod.stdAddChar (if b then (r : ZMod q) else -(r : ZMod q))‖ =
      2 * Real.sin θ := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hconj : star ((1 : ℂ) - ZMod.stdAddChar (r : ZMod q)) =
          (1 : ℂ) - ZMod.stdAddChar (-(r : ZMod q)) := by
        rw [star_sub, star_one, ← starRingEnd_apply, ← AddChar.map_neg_eq_conj]
      rw [← hconj, norm_star]
      exact norm_one_sub_stdAddChar_eq_two_sin hrq
    · simp only [↓reduceIte]
      exact norm_one_sub_stdAddChar_eq_two_sin hrq
  rw [hnorm_eq, mul_inv, ← div_eq_inv_mul]
  have hsin_bd := inv_sin_sub_inv_le hθ_pos hθ_le
  have hθ_inv : θ⁻¹ = (q : ℝ) / (Real.pi * r) := by
    dsimp only [θ]
    rw [inv_div]
  rw [show (q : ℝ) / (2 * Real.pi * r) = θ⁻¹ / 2 by rw [hθ_inv]; ring]
  linarith

private theorem erase_zero_subset_pm (q : ℕ) [NeZero q] :
    (Finset.univ : Finset (ZMod q)).erase 0 ⊆
      ((Finset.Icc 1 (q / 2)) ×ˢ (Finset.univ : Finset Bool)).image
        (fun rb : ℕ × Bool => if rb.2 then (rb.1 : ZMod q) else -(rb.1 : ZMod q)) := by
  intro a ha
  have ha0 : a ≠ 0 := (mem_erase.mp ha).1
  have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero fun h => ha0 ((ZMod.val_eq_zero a).mp h)
  have ha_lt : a.val < q := a.val_lt
  rw [mem_image]
  by_cases hle : a.val ≤ q / 2
  · exact ⟨(a.val, true), mem_product.mpr ⟨mem_Icc.mpr ⟨ha_pos, hle⟩, mem_univ _⟩, by simp⟩
  · refine ⟨(q - a.val, false), mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_univ _⟩, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Nat.cast_sub ha_lt.le, CharP.cast_eq_zero (ZMod q) q, zero_sub, neg_neg,
      ZMod.natCast_zmod_val]

private theorem one_sub_log_two_div_pi_le :
    (1 - Real.log 2) / Real.pi + Real.pi ^ 2 / 48 ≤ 1 / 3 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hl2 := Real.log_two_gt_d9
  have h1 : (1 - Real.log 2) / Real.pi < 0.307 / 3.14 := by
    gcongr
    linarith
  have h2 : Real.pi ^ 2 / 48 < 3.15 ^ 2 / 48 := by gcongr
  linarith

/-- Explicit harmonic-type upper bound on `∑_{a ≠ 0} ‖1 - e(a/q)‖⁻¹` over `ZMod q`. -/
theorem sum_inv_norm_one_sub_stdAddChar_le (q : ℕ) [NeZero q] :
    ∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖(1 : ℂ) - ZMod.stdAddChar a‖⁻¹ ≤
      (q : ℝ) / Real.pi * Real.log q + (q : ℝ) / 3 := by
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [Finset.eq_empty_of_forall_notMem fun x hx =>
      (mem_erase.mp hx).1 (Subsingleton.elim x 0), sum_empty]
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add]
    positivity
  set m : ℕ := q / 2
  have hm1 : 1 ≤ m := by
    have := NeZero.pos q
    omega
  have hm_real : (m : ℝ) ≤ (q : ℝ) / 2 := by
    have : 2 * m ≤ q := Nat.mul_div_le q 2
    cast_linarith
  have hsum1 :
      ∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖(1 : ℂ) - ZMod.stdAddChar a‖⁻¹ ≤
        ∑ rb ∈ (Finset.Icc 1 m) ×ˢ (Finset.univ : Finset Bool),
          ((q : ℝ) / (2 * Real.pi * rb.1) + Real.pi ^ 2 / 48) := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_zero_subset_pm q) fun _ _ _ => by
      positivity).trans ((sum_image_le_of_nonneg fun _ _ => by positivity).trans ?_)
    refine sum_le_sum fun rb hrb => ?_
    have hr := mem_Icc.mp (mem_product.mp hrb).1
    exact inv_norm_one_sub_stdAddChar_le hr.1 (by omega) rb.2
  have hsum2 :
      ∑ rb ∈ (Finset.Icc 1 m) ×ˢ (Finset.univ : Finset Bool),
          ((q : ℝ) / (2 * Real.pi * rb.1) + Real.pi ^ 2 / 48) =
        (q : ℝ) / Real.pi * (harmonic m : ℝ) + Real.pi ^ 2 / 24 * m := by
    rw [sum_product_right]
    dsimp only
    rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, sum_add_distrib, sum_const,
      Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, harmonic_eq_sum_Icc, Rat.cast_sum,
      mul_sum, mul_add]
    push_cast
    congr 1
    · rw [mul_sum]
      exact sum_congr rfl fun r _ => by ring
    · ring
  have hharm : (harmonic m : ℝ) ≤ 1 - Real.log 2 + Real.log q := by
    have h1 := harmonic_le_one_add_log m
    have hlog_le := Real.log_le_log (Nat.cast_pos.mpr hm1) hm_real
    have hlog_div := Real.log_div (Nat.cast_ne_zero.mpr (NeZero.ne q)) two_ne_zero
    linarith
  have hconst : (q : ℝ) / Real.pi * (1 - Real.log 2) + Real.pi ^ 2 / 48 * q ≤ (q : ℝ) / 3 := by
    have hmul := mul_le_mul_of_nonneg_left one_sub_log_two_div_pi_le (Nat.cast_nonneg q)
    linarith [show (q : ℝ) * ((1 - Real.log 2) / Real.pi + Real.pi ^ 2 / 48) =
      (q : ℝ) / Real.pi * (1 - Real.log 2) + Real.pi ^ 2 / 48 * q by ring]
  calc ∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖(1 : ℂ) - ZMod.stdAddChar a‖⁻¹
      ≤ (q : ℝ) / Real.pi * (harmonic m : ℝ) + Real.pi ^ 2 / 24 * m := hsum1.trans_eq hsum2
    _ ≤ (q : ℝ) / Real.pi * (1 - Real.log 2 + Real.log q) + Real.pi ^ 2 / 24 * ((q : ℝ) / 2) := by
        gcongr
    _ ≤ (q : ℝ) / Real.pi * Real.log q + (q : ℝ) / 3 := by linarith

/-! ### Primitive Pólya–Vinogradov inequality -/

private theorem sum_Icc_eq_fourier_of_isPrimitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1) (M N : ℤ) :
    ∑ n ∈ Finset.Icc M N, χ (n : ZMod q) =
      (q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar *
        ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          χ⁻¹ (-k) * ∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (k * (n : ZMod q)) := by
  have hq1 : q ≠ 1 := fun h => hχ_ne (DirichletCharacter.level_one' χ h)
  have hinv : ∀ n : ZMod q, χ n = (q : ℂ)⁻¹ *
      ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ZMod.stdAddChar (k * n) * (χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar) := by
    intro n
    have h0 : χ = (ZMod.dft).symm (ZMod.dft χ) :=
      (LinearEquiv.symm_apply_apply (ZMod.dft (N := q) (E := ℂ)) χ).symm
    have hn := congrFun h0 n
    simp only [ZMod.invDFT_apply, smul_eq_mul] at hn
    rw [hn]
    congr 1
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q)),
      hχ.fourierTransform_eq_inv_mul_gaussSum 0, neg_zero, χ⁻¹.map_zero' hq1,
      zero_mul, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum k, mul_comm (k : ZMod q) n]
  calc ∑ n ∈ Finset.Icc M N, χ (n : ZMod q)
      = ∑ n ∈ Finset.Icc M N, (q : ℂ)⁻¹ *
          ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ZMod.stdAddChar (k * (n : ZMod q)) * (χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar) :=
        sum_congr rfl fun n _ => hinv (n : ZMod q)
    _ = (q : ℂ)⁻¹ * ∑ n ∈ Finset.Icc M N,
          ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            gaussSum χ ZMod.stdAddChar * (χ⁻¹ (-k) * ZMod.stdAddChar (k * (n : ZMod q))) := by
        rw [← mul_sum]
        congr 1
        refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => by ring
    _ = (q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar *
          ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            χ⁻¹ (-k) * ∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (k * (n : ZMod q)) := by
        rw [sum_comm, mul_assoc]
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [← mul_sum, ← mul_sum]

/-- Sharp-constant Fourier Pólya–Vinogradov bound for a nontrivial primitive Dirichlet character
`χ : DirichletCharacter ℂ q`. -/
theorem norm_sum_Icc_le_of_isPrimitive_add {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1) (M N : ℤ) :
    ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤
      2 / Real.pi * Real.sqrt q * Real.log q + 2 / 3 * Real.sqrt q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [sum_Icc_eq_fourier_of_isPrimitive hχ hχ_ne M N, norm_mul, norm_mul, norm_inv,
    Complex.norm_natCast, DirichletCharacter.norm_gaussSum_stdAddChar hχ]
  have hsum_le :
      ‖∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          χ⁻¹ (-k) * ∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (k * (n : ZMod q))‖ ≤
        2 * ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖(1 : ℂ) - ZMod.stdAddChar k‖⁻¹ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    rw [norm_mul]
    have hk0 : k ≠ 0 := (mem_erase.mp hk).1
    have h1 := DirichletCharacter.norm_le_one χ⁻¹ (-k)
    have h2 := norm_sum_Icc_stdAddChar_le hk0 M N
    calc ‖χ⁻¹ (-k)‖ * ‖∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (k * (n : ZMod q))‖
        ≤ 1 * (2 / ‖(1 : ℂ) - ZMod.stdAddChar k‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 * ‖(1 : ℂ) - ZMod.stdAddChar k‖⁻¹ := by rw [one_mul, div_eq_mul_inv]
  have hcoeff_nn : 0 ≤ (q : ℝ)⁻¹ * Real.sqrt q := by positivity
  calc (q : ℝ)⁻¹ * Real.sqrt q *
          ‖∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            χ⁻¹ (-k) * ∑ n ∈ Finset.Icc M N, ZMod.stdAddChar (k * (n : ZMod q))‖
      ≤ (q : ℝ)⁻¹ * Real.sqrt q *
          (2 * ∑ k ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ‖(1 : ℂ) - ZMod.stdAddChar k‖⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
    _ ≤ (q : ℝ)⁻¹ * Real.sqrt q * (2 * ((q : ℝ) / Real.pi * Real.log q + (q : ℝ) / 3)) := by
        gcongr
        exact sum_inv_norm_one_sub_stdAddChar_le q
    _ = 2 / Real.pi * Real.sqrt q * Real.log q + 2 / 3 * Real.sqrt q := by
        have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
        field_simp

private theorem sum_range_dirichlet_eq_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1) (a : ℤ) :
    ∑ k ∈ Finset.range q, χ ((a + k : ℤ) : ZMod q) = 0 := by
  have hsum_univ : ∑ x : ZMod q, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ_ne
  rw [← hsum_univ]
  refine sum_bij (fun k _ => ((a + k : ℤ) : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ h
    rw [mem_range] at hk₁ hk₂
    have hk : (k₁ : ZMod q) = (k₂ : ZMod q) := by
      push_cast at h
      exact add_left_cancel h
    rw [← ZMod.val_natCast_of_lt hk₁, ← ZMod.val_natCast_of_lt hk₂, hk]
  · intro x _
    let d : ZMod q := x - (a : ZMod q)
    refine ⟨d.val, mem_range.mpr d.val_lt, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · intro _ _
    rfl

private theorem norm_sum_Icc_le_half {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1) (M N : ℤ) :
    ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤ (q : ℝ) / 2 := by
  rcases lt_or_ge N M with hNM | hMN
  · rw [Icc_eq_empty (not_le_of_gt hNM), sum_empty, norm_zero]
    positivity
  set L : ℕ := (N - M + 1).toNat
  have hIcc : ∑ n ∈ Finset.Icc M N, χ (n : ZMod q) =
      ∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod q) := by
    have himg : (Finset.range L).image (fun k : ℕ => M + (k : ℤ)) = Finset.Icc M N := by
      ext n
      simp only [mem_image, mem_range, mem_Icc, L]
      constructor
      · rintro ⟨k, hk, rfl⟩; omega
      · intro ⟨_, _⟩; refine ⟨(n - M).toNat, ?_, ?_⟩ <;> omega
    rw [← himg, sum_image]
    intro k₁ _ k₂ _ h
    exact Int.ofNat.inj (add_left_cancel h)
  have hmod : ∀ m : ℕ, ∀ a : ℤ,
      ∑ k ∈ Finset.range (m * q + L % q), χ ((a + k : ℤ) : ZMod q) =
        ∑ k ∈ Finset.range (L % q), χ ((a + k : ℤ) : ZMod q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro a
      rw [Nat.succ_mul, add_assoc, add_comm q, ← add_assoc, sum_range_add]
      have hper : ∑ k ∈ Finset.range q,
          χ ((a + (m * q + L % q + k : ℕ) : ℤ) : ZMod q) = 0 := by
        simpa [Nat.cast_add, add_assoc] using
          sum_range_dirichlet_eq_zero hχ_ne (a + (m * q + L % q : ℕ))
      rw [hper, add_zero]
      exact ih a
  rw [hIcc, ← Nat.div_add_mod L q, mul_comm q, hmod (L / q) M]
  set r : ℕ := L % q
  have hrq : r < q := Nat.mod_lt L (NeZero.pos q)
  by_cases hhalf : 2 * r ≤ q
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range r, ‖χ ((M + k : ℤ) : ZMod q)‖
        ≤ ∑ _k ∈ Finset.range r, (1 : ℝ) := sum_le_sum fun k _ => χ.norm_le_one _
      _ = (r : ℝ) := by simp
      _ ≤ (q : ℝ) / 2 := by cast_linarith
  · have hsplit := sum_range_add_sum_Ico (fun k => χ ((M + k : ℤ) : ZMod q)) hrq.le
    rw [sum_range_dirichlet_eq_zero hχ_ne M] at hsplit
    have hneg : ∑ k ∈ Finset.range r, χ ((M + k : ℤ) : ZMod q) =
        -∑ k ∈ Finset.Ico r q, χ ((M + k : ℤ) : ZMod q) := eq_neg_of_add_eq_zero_left hsplit
    rw [hneg, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Ico r q, ‖χ ((M + k : ℤ) : ZMod q)‖
        ≤ ∑ _k ∈ Finset.Ico r q, (1 : ℝ) := sum_le_sum fun k _ => χ.norm_le_one _
      _ = ((q - r : ℕ) : ℝ) := by simp
      _ ≤ (q : ℝ) / 2 := by
        rw [Nat.cast_sub hrq.le]
        have : q < 2 * r := by omega
        cast_linarith

private theorem three_le_of_dirichletCharacter_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1) : 3 ≤ q := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq1 : q ≠ 1 := fun h => hχ_ne (DirichletCharacter.level_one' χ h)
  have hq2 : q ≠ 2 := by
    rintro rfl
    apply hχ_ne
    have hcard : Fintype.card (ZMod 2)ˣ = 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_two]
    have : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    ext u
    rw [Subsingleton.elim u 1, Units.val_one, map_one, map_one]
  omega

/-- Single-term Pólya–Vinogradov bound for a nontrivial primitive Dirichlet character
`χ : DirichletCharacter ℂ q`. -/
theorem norm_sum_Icc_le_of_isPrimitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1) (M N : ℤ) :
    ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤ Real.sqrt q * Real.log q := by
  have hq3 : 3 ≤ q := three_le_of_dirichletCharacter_ne_one hχ_ne
  have hq_nn : (0 : ℝ) ≤ Real.sqrt q := Real.sqrt_nonneg q
  rcases eq_or_lt_of_le hq3 with rfl | hq4
  · refine (norm_sum_Icc_le_half hχ_ne M N).trans ?_
    simp only [Nat.cast_ofNat]
    have hsqrt3 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hlog3 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    have hsq : (3 : ℝ) / 2 = Real.sqrt 3 * (Real.sqrt 3 / 2) := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 3)
  rcases le_or_gt q 7 with hq7 | hq8
  · refine (norm_sum_Icc_le_half hχ_ne M N).trans ?_
    have hsqrt7 : Real.sqrt q < 2.65 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
      cast_linarith
    have hlog4 : 1.386 < Real.log q := by
      have h4 : (4 : ℝ) ≤ q := by exact_mod_cast hq4
      have hl4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have hl2 := Real.log_two_gt_d9
      have hle : Real.log 4 ≤ Real.log q := Real.log_le_log (by norm_num) h4
      linarith
    have hsq : (q : ℝ) / 2 = Real.sqrt q * (Real.sqrt q / 2) := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (Nat.cast_nonneg q)]
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (by linarith) hq_nn
  · refine (norm_sum_Icc_le_of_isPrimitive_add hχ hχ_ne M N).trans ?_
    have hlog8 : 2 < Real.log q := by
      have h8 : (8 : ℝ) ≤ q := by exact_mod_cast hq8
      have hexp2 : Real.exp 2 < 8 := by
        have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      have hl8 : 2 < Real.log 8 := by
        rw [← Real.log_exp 2]
        exact Real.log_lt_log (Real.exp_pos 2) hexp2
      exact lt_of_lt_of_le hl8 (Real.log_le_log (by norm_num) h8)
    have hpi := Real.pi_gt_d2
    have hineq : 2 / Real.pi * Real.log q + 2 / 3 ≤ Real.log q := by
      have h1 : 2 / Real.pi < 2 / 3.14 := by gcongr
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hineq hq_nn]

/-! ### Conductor reduction and general Pólya–Vinogradov inequality -/

private theorem dirichletCharacter_eq_ite_coprime_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℤ) :
    χ (n : ZMod q) =
      if IsCoprime n ((∏ p ∈ q.primeFactors \ χ.conductor.primeFactors, p : ℕ) : ℤ) then
        χ.primitiveCharacter (n : ZMod χ.conductor)
      else 0 := by
  set d := χ.conductor
  set r := ∏ p ∈ q.primeFactors \ d.primeFactors, p
  have hr_dvd : r ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset).trans (Nat.prod_primeFactors_dvd q)
  by_cases hq : IsCoprime n (q : ℤ)
  · have hr : IsCoprime n (r : ℤ) := hq.of_isCoprime_of_dvd_right (Int.ofNat_dvd.mpr hr_dvd)
    rw [ite_eq_left hr, χ.primitiveCharacter_apply_of_isCoprime hq]
  · rw [(χ.apply_eq_zero_iff n).mpr hq]
    have hgcd_ne : Int.gcd n q ≠ 1 := fun h => hq (Int.isCoprime_iff_gcd_eq_one.mpr h)
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hgcd_ne
    have hp_n : (p : ℤ) ∣ n := Int.dvd_trans (Int.ofNat_dvd.mpr hp_dvd) (Int.gcd_dvd_left n q)
    have hp_q : p ∣ q := Int.ofNat_dvd.mp <|
      Int.dvd_trans (Int.ofNat_dvd.mpr hp_dvd) (Int.gcd_dvd_right n q)
    by_cases hp_d : p ∣ d
    · have hd_ncop : ¬ IsCoprime n (d : ℤ) := fun h => hp_prime.ne_one <|
        Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp (h.isUnit_of_dvd' hp_n (Int.ofNat_dvd.mpr hp_d)))
      rw [(χ.primitiveCharacter.apply_eq_zero_iff n).mpr hd_ncop, ite_self]
    · have hp_mem : p ∈ q.primeFactors \ d.primeFactors :=
        Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_q, NeZero.ne q⟩,
          fun h => hp_d (Nat.dvd_of_mem_primeFactors h)⟩
      have hp_r : p ∣ r := Finset.dvd_prod_of_mem _ hp_mem
      have hr_ncop : ¬ IsCoprime n (r : ℤ) := fun h => hp_prime.ne_one <|
        Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp (h.isUnit_of_dvd' hp_n (Int.ofNat_dvd.mpr hp_r)))
      rw [ite_eq_right hr_ncop]

private theorem ite_isCoprime_eq_sum_moebius (n : ℤ) {r : ℕ} (hr : 0 < r) :
    (if IsCoprime n (r : ℤ) then (1 : ℂ) else 0) =
      ∑ k ∈ r.divisors, if (k : ℤ) ∣ n then (μ k : ℂ) else 0 := by
  set g : ℕ := Int.gcd n r
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hr
  have hg_eq : ∑ k ∈ r.divisors, (if (k : ℤ) ∣ n then (μ k : ℂ) else 0) =
      ∑ k ∈ g.divisors, (μ k : ℂ) := by
    rw [← sum_filter]
    refine sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
    simp only [mem_filter, Nat.mem_divisors, g]
    constructor
    · rintro ⟨⟨hkr, _⟩, hkn⟩
      exact ⟨Nat.dvd_gcd (Int.ofNat_dvd_left.mp hkn) hkr, hg_pos.ne'⟩
    · rintro ⟨hkg, _⟩
      exact ⟨⟨hkg.trans (Nat.gcd_dvd_right _ _), hr.ne'⟩,
        Int.dvd_trans (Int.ofNat_dvd.mpr hkg) (Int.gcd_dvd_left n r)⟩
  rw [hg_eq]
  have hzeta : (∑ k ∈ g.divisors, (μ k : ℂ)) = if g = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℂ => f g)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [hzeta]
  simp only [Int.isCoprime_iff_gcd_eq_one]
  rfl

private theorem sum_Icc_filter_dvd_eq {d : ℕ} (χ₀ : DirichletCharacter ℂ d) (M N : ℤ)
    {k : ℕ} (hk : 0 < k) :
    ∑ n ∈ (Finset.Icc M N).filter (fun n => (k : ℤ) ∣ n), χ₀ (n : ZMod d) =
      χ₀ (k : ZMod d) *
        ∑ m ∈ Finset.Icc (-((-M) / (k : ℤ))) (N / (k : ℤ)), χ₀ (m : ZMod d) := by
  have hk_pos : (0 : ℤ) < k := Int.natCast_pos.mpr hk
  rw [mul_sum]
  refine (Finset.sum_bij (fun m _ => (k : ℤ) * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    rw [mem_Icc] at hm
    rw [mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · have h1 : -m ≤ (-M) / (k : ℤ) := neg_le.mp hm.1
      have h2 := (Int.le_ediv_iff_mul_le hk_pos).mp h1
      linarith
    · have h2 := (Int.le_ediv_iff_mul_le hk_pos).mp hm.2
      linarith
  · intro m₁ _ m₂ _ h
    exact mul_left_cancel₀ hk_pos.ne' h
  · intro n hn
    rw [mem_filter, mem_Icc] at hn
    obtain ⟨m, rfl⟩ := hn.2
    refine ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [neg_le, Int.le_ediv_iff_mul_le hk_pos]
      linarith
    · rw [Int.le_ediv_iff_mul_le hk_pos]
      linarith
  · intro m _
    push_cast
    rw [map_mul]

private theorem card_divisors_sq_le_of_squarefree {r : ℕ} (hr : Squarefree r) :
    ((r.divisors.card : ℝ) ^ 2) ≤ (8 / 3 : ℝ) * r := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hcard : r.divisors.card = 2 ^ r.primeFactors.card := by
    rw [Nat.card_divisors hr0]
    calc ∏ p ∈ r.primeFactors, (r.factorization p + 1)
        = ∏ _p ∈ r.primeFactors, 2 := by
          refine prod_congr rfl fun p hp => ?_
          rw [Nat.factorization_eq_one_of_squarefree hr (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp)]
      _ = 2 ^ r.primeFactors.card := by simp
  have hr_prod : r = ∏ p ∈ r.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hr).symm
  have hratio : ((r.divisors.card : ℝ) ^ 2) / r = ∏ p ∈ r.primeFactors, (4 : ℝ) / p := by
    rw [hcard]
    conv_lhs => rhs; rw [hr_prod]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul, show (2 ^ 2 : ℝ) = 4 by norm_num, ← prod_const,
      ← prod_div_distrib]
  have hprod_le : ∏ p ∈ r.primeFactors, (4 : ℝ) / p ≤ 8 / 3 := by
    have hsplit2 : ∏ p ∈ r.primeFactors, (4 : ℝ) / p =
        (if 2 ∈ r.primeFactors then (2 : ℝ) else 1) *
          ∏ p ∈ r.primeFactors.erase 2, (4 : ℝ) / p := by
      by_cases h2 : 2 ∈ r.primeFactors
      · rw [ite_eq_left h2, ← mul_prod_erase _ _ h2]
        norm_num
      · rw [ite_eq_right h2, one_mul, erase_eq_of_notMem h2]
    have hsplit3 : ∏ p ∈ r.primeFactors.erase 2, (4 : ℝ) / p =
        (if 3 ∈ r.primeFactors.erase 2 then (4 / 3 : ℝ) else 1) *
          ∏ p ∈ (r.primeFactors.erase 2).erase 3, (4 : ℝ) / p := by
      by_cases h3 : 3 ∈ r.primeFactors.erase 2
      · rw [ite_eq_left h3, ← mul_prod_erase _ _ h3]
        norm_num
      · rw [ite_eq_right h3, one_mul, erase_eq_of_notMem h3]
    have hrest : ∏ p ∈ (r.primeFactors.erase 2).erase 3, (4 : ℝ) / p ≤ 1 := by
      refine prod_le_one₀ (fun p _ => by positivity) fun p hp => ?_
      have hp3 : p ≠ 3 := (mem_erase.mp hp).1
      have hp2 : p ≠ 2 := (mem_erase.mp (mem_erase.mp hp).2).1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_erase.mp hp).2).2
      have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (by have := hp_prime.two_le; omega : 4 ≤ p)
      exact (div_le_one (by positivity)).mpr hp4
    rw [hsplit2, hsplit3]
    have hc2 : (if 2 ∈ r.primeFactors then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
    have hc3 : (if 3 ∈ r.primeFactors.erase 2 then (4 / 3 : ℝ) else 1) ≤ 4 / 3 := by
      split_ifs <;> norm_num
    calc (if 2 ∈ r.primeFactors then (2 : ℝ) else 1) *
            ((if 3 ∈ r.primeFactors.erase 2 then (4 / 3 : ℝ) else 1) *
              ∏ p ∈ (r.primeFactors.erase 2).erase 3, (4 : ℝ) / p)
        ≤ 2 * (4 / 3 * 1) := by gcongr
      _ = 8 / 3 := by norm_num
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  calc ((r.divisors.card : ℝ) ^ 2) = (((r.divisors.card : ℝ) ^ 2) / r) * r :=
        (div_mul_cancel₀ _ hr_pos.ne').symm
    _ = (∏ p ∈ r.primeFactors, (4 : ℝ) / p) * r := by rw [hratio]
    _ ≤ (8 / 3 : ℝ) * r := mul_le_mul_of_nonneg_right hprod_le hr_pos.le

private theorem sum_Icc_dirichlet_eq_moebius {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (M N : ℤ) :
    ∑ n ∈ Finset.Icc M N, χ (n : ZMod q) =
      ∑ k ∈ (∏ p ∈ q.primeFactors \ χ.conductor.primeFactors, p).divisors, (μ k : ℂ) *
        (χ.primitiveCharacter (k : ZMod χ.conductor) *
          ∑ m ∈ Finset.Icc (-((-M) / (k : ℤ))) (N / (k : ℤ)),
            χ.primitiveCharacter (m : ZMod χ.conductor)) := by
  set d := χ.conductor
  set χ₀ := χ.primitiveCharacter
  set r := ∏ p ∈ q.primeFactors \ d.primeFactors, p
  have hr_sq : Squarefree r :=
    q.squarefree_prod_primeFactors.squarefree_of_dvd
      (Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_sq.ne_zero
  calc ∑ n ∈ Finset.Icc M N, χ (n : ZMod q)
      = ∑ n ∈ Finset.Icc M N,
          ∑ k ∈ r.divisors, (if (k : ℤ) ∣ n then (μ k : ℂ) * χ₀ (n : ZMod d) else 0) := by
        refine sum_congr rfl fun n _ => ?_
        rw [dirichletCharacter_eq_ite_coprime_primitive χ n,
          show (if IsCoprime n (r : ℤ) then χ₀ (n : ZMod d) else 0) =
            (if IsCoprime n (r : ℤ) then (1 : ℂ) else 0) * χ₀ (n : ZMod d) by
              split_ifs <;> ring,
          ite_isCoprime_eq_sum_moebius n hr_pos, sum_mul]
        exact sum_congr rfl fun k _ => by split_ifs <;> ring
    _ = ∑ k ∈ r.divisors, (μ k : ℂ) *
          ∑ n ∈ (Finset.Icc M N).filter (fun n => (k : ℤ) ∣ n), χ₀ (n : ZMod d) := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_filter, mul_sum]
    _ = _ := by
        refine sum_congr rfl fun k hk => ?_
        rw [sum_Icc_filter_dvd_eq χ₀ M N (Nat.pos_of_mem_divisors hk)]

private theorem prod_sdiff_primeFactors_mul_conductor_dvd {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    (∏ p ∈ q.primeFactors \ χ.conductor.primeFactors, p) * χ.conductor ∣ q := by
  have hr_dvd : (∏ p ∈ q.primeFactors \ χ.conductor.primeFactors, p) ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset).trans (Nat.prod_primeFactors_dvd q)
  have hcop : Nat.Coprime (∏ p ∈ q.primeFactors \ χ.conductor.primeFactors, p) χ.conductor := by
    refine Finset.prod_induction _ (fun x => Nat.Coprime x χ.conductor)
      (fun _ _ ha hb => ha.mul_left hb) (Nat.coprime_one_left _) fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
    exact hp_prime.coprime_iff_not_dvd.mpr fun hpd =>
      (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr ⟨hp_prime, hpd, χ.conductor_ne_zero⟩)
  exact hcop.mul_dvd_of_dvd_of_dvd hr_dvd χ.conductor_dvd_level

/-- Pólya–Vinogradov inequality for any non-principal Dirichlet character
`χ : DirichletCharacter ℂ q` (primitive or imprimitive via conductor reduction). -/
theorem norm_sum_Icc_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1)
    (M N : ℤ) :
    ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤ 2 * Real.sqrt q * Real.log q := by
  set d := χ.conductor
  set χ₀ := χ.primitiveCharacter
  set r := ∏ p ∈ q.primeFactors \ d.primeFactors, p
  have : NeZero d := ⟨χ.conductor_ne_zero⟩
  have hχ₀_prim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ₀_ne : χ.primitiveCharacter ≠ 1 := fun h => hχ_ne <| by
    rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
  have hd3 : 3 ≤ d := three_le_of_dirichletCharacter_ne_one hχ₀_ne
  have hr_sq : Squarefree r := q.squarefree_prod_primeFactors.squarefree_of_dvd
    (Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset)
  have hbd_prim : ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤
      (r.divisors.card : ℝ) * (Real.sqrt d * Real.log d) := by
    rw [sum_Icc_dirichlet_eq_moebius χ M N]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ r.divisors, ‖(μ k : ℂ) * (χ₀ (k : ZMod d) *
            ∑ m ∈ Finset.Icc (-((-M) / (k : ℤ))) (N / (k : ℤ)), χ₀ (m : ZMod d))‖
        ≤ ∑ _k ∈ r.divisors, (Real.sqrt d * Real.log d) := by
          refine sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_intCast]
          have hμ : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hχ₀k : ‖χ₀ (k : ZMod d)‖ ≤ 1 := χ₀.norm_le_one _
          have hs := norm_sum_Icc_le_of_isPrimitive hχ₀_prim hχ₀_ne
            (-((-M) / (k : ℤ))) (N / (k : ℤ))
          calc |(μ k : ℝ)| * (‖χ₀ (k : ZMod d)‖ * _)
              ≤ 1 * (1 * (Real.sqrt d * Real.log d)) := by gcongr
            _ = Real.sqrt d * Real.log d := by ring
      _ = (r.divisors.card : ℝ) * (Real.sqrt d * Real.log d) := by simp
  have hcard_le : (r.divisors.card : ℝ) ≤ 2 * Real.sqrt r := by
    have hsq : (r.divisors.card : ℝ) ^ 2 ≤ (2 * Real.sqrt r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
      norm_num
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      exact (card_divisors_sq_le_of_squarefree hr_sq).trans (by linarith)
    exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp hsq
  have hrd_le : (r : ℝ) * d ≤ q :=
    by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (prod_sdiff_primeFactors_mul_conductor_dvd χ)
  have hdq : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hlog_le : Real.log d ≤ Real.log q := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos d)) hdq
  calc ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖
      ≤ (r.divisors.card : ℝ) * (Real.sqrt d * Real.log d) := hbd_prim
    _ ≤ (2 * Real.sqrt r) * (Real.sqrt d * Real.log d) := by gcongr
    _ = 2 * (Real.sqrt r * Real.sqrt d) * Real.log d := by ring
    _ ≤ 2 * Real.sqrt q * Real.log q := by
        have hsqrt : Real.sqrt r * Real.sqrt d ≤ Real.sqrt q := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg r)]
          exact Real.sqrt_le_sqrt hrd_le
        gcongr

/-! ### Partial summation for monotone weights -/

private theorem sum_Ico_sub_eq (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (w (k + 1) - w k) = w b - w a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [show Finset.Ico a (b + 1) = insert b (Finset.Ico a b) by
      ext k; simp only [mem_Ico, mem_insert]; omega, sum_insert (by simp), ih]
    ring

private theorem sum_Icc_mul_by_parts_top (f : ℕ → ℂ) (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, (w n : ℂ) * f n =
      (w b : ℂ) * (∑ n ∈ Finset.Icc a b, f n) +
        ∑ k ∈ Finset.Ico a b,
          ((w k - w (k + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Icc a k, f n) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hb_not_mem : b + 1 ∉ Finset.Icc a b := by simp
    have hIcc_succ : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    have hIco_succ : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext k
      simp only [mem_Ico, mem_insert]
      omega
    have hb_not_Ico : b ∉ Finset.Ico a b := by simp
    rw [hIcc_succ, sum_insert hb_not_mem, sum_insert hb_not_mem, ih, hIco_succ,
      sum_insert hb_not_Ico]
    push_cast
    ring

private theorem sum_Icc_mul_by_parts_bot (f : ℕ → ℂ) (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, (w n : ℂ) * f n =
      (w a : ℂ) * (∑ n ∈ Finset.Icc a b, f n) +
        ∑ k ∈ Finset.Ico a b,
          ((w (k + 1) - w k : ℝ) : ℂ) * (∑ n ∈ Finset.Icc (k + 1) b, f n) := by
  rw [sum_Icc_mul_by_parts_top f w hab]
  have htel : w b - w a = ∑ k ∈ Finset.Ico a b, (w (k + 1) - w k) :=
    (sum_Ico_sub_eq w hab).symm
  have hsplit : ∀ k ∈ Finset.Ico a b,
      ∑ n ∈ Finset.Icc a k, f n =
        (∑ n ∈ Finset.Icc a b, f n) - ∑ n ∈ Finset.Icc (k + 1) b, f n := by
    intro k hk
    have hak : a ≤ k := (mem_Ico.mp hk).1
    have hkb : k < b := (mem_Ico.mp hk).2
    have hU : Finset.Icc a b = Finset.Icc a k ∪ Finset.Icc (k + 1) b := by
      ext n
      simp only [mem_Icc, mem_union]
      omega
    have hD : Disjoint (Finset.Icc a k) (Finset.Icc (k + 1) b) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [mem_Icc] at hn1 hn2
      omega
    rw [hU, sum_union hD]
    ring
  calc (w b : ℂ) * (∑ n ∈ Finset.Icc a b, f n) +
          ∑ k ∈ Finset.Ico a b, ((w k - w (k + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Icc a k, f n)
      = (w b : ℂ) * (∑ n ∈ Finset.Icc a b, f n) +
          ∑ k ∈ Finset.Ico a b, ((w k - w (k + 1) : ℝ) : ℂ) *
            ((∑ n ∈ Finset.Icc a b, f n) - ∑ n ∈ Finset.Icc (k + 1) b, f n) := by
        congr 1
        refine sum_congr rfl fun k hk => by rw [hsplit k hk]
    _ = ((w b - ∑ k ∈ Finset.Ico a b, (w (k + 1) - w k) : ℝ) : ℂ) *
            (∑ n ∈ Finset.Icc a b, f n) +
          ∑ k ∈ Finset.Ico a b,
            ((w (k + 1) - w k : ℝ) : ℂ) * (∑ n ∈ Finset.Icc (k + 1) b, f n) := by
        push_cast
        simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul]
        ring
    _ = _ := by
        rw [← htel, show w b - (w b - w a) = w a by ring]

/-- Abel summation norm bound for nonnegative antitone weights over `Finset.Icc a b`. -/
theorem norm_sum_Icc_mul_le_of_antitoneOn_of_bound (f : ℕ → ℂ) (w : ℕ → ℝ) {a b : ℕ}
    (hab : a ≤ b) (hw_anti : AntitoneOn w (Set.Icc a b)) (hw_nonneg : 0 ≤ w b) {B : ℝ}
    (hB : ∀ k, a ≤ k → k ≤ b → ‖∑ n ∈ Finset.Icc a k, f n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, (w n : ℂ) * f n‖ ≤ w a * B := by
  rw [sum_Icc_mul_by_parts_top f w hab]
  have htel : w b + ∑ k ∈ Finset.Ico a b, (w k - w (k + 1)) = w a := by
    have := sum_Ico_sub_eq w hab
    have hneg : ∑ k ∈ Finset.Ico a b, (w k - w (k + 1)) =
        -∑ k ∈ Finset.Ico a b, (w (k + 1) - w k) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => by ring
    linarith
  calc ‖(w b : ℂ) * (∑ n ∈ Finset.Icc a b, f n) +
          ∑ k ∈ Finset.Ico a b, ((w k - w (k + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Icc a k, f n)‖
      ≤ ‖(w b : ℂ) * (∑ n ∈ Finset.Icc a b, f n)‖ +
          ∑ k ∈ Finset.Ico a b,
            ‖((w k - w (k + 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Icc a k, f n)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ w b * B + ∑ k ∈ Finset.Ico a b, (w k - w (k + 1)) * B := by
        refine add_le_add ?_ (sum_le_sum fun k hk => ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
          exact mul_le_mul_of_nonneg_left (hB b hab le_rfl) hw_nonneg
        · have hk' := mem_Ico.mp hk
          have hdiff : 0 ≤ w k - w (k + 1) := sub_nonneg.mpr <|
            hw_anti ⟨hk'.1, hk'.2.le⟩ ⟨hk'.1.trans (Nat.le_succ k), hk'.2⟩ (Nat.le_succ k)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_left (hB k hk'.1 hk'.2.le) hdiff
    _ = (w b + ∑ k ∈ Finset.Ico a b, (w k - w (k + 1))) * B := by
        rw [← sum_mul, add_mul]
    _ = w a * B := by rw [htel]

/-- Abel summation norm bound for nonnegative monotone weights over `Finset.Icc a b`. -/
theorem norm_sum_Icc_mul_le_of_monotoneOn_of_bound (f : ℕ → ℂ) (w : ℕ → ℝ) {a b : ℕ}
    (hab : a ≤ b) (hw_mono : MonotoneOn w (Set.Icc a b)) (hw_nonneg : 0 ≤ w a) {B : ℝ}
    (hB : ∀ k, a ≤ k → k ≤ b → ‖∑ n ∈ Finset.Icc k b, f n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, (w n : ℂ) * f n‖ ≤ w b * B := by
  rw [sum_Icc_mul_by_parts_bot f w hab]
  have htel : w a + ∑ k ∈ Finset.Ico a b, (w (k + 1) - w k) = w b := by
    linarith [sum_Ico_sub_eq w hab]
  calc ‖(w a : ℂ) * (∑ n ∈ Finset.Icc a b, f n) +
          ∑ k ∈ Finset.Ico a b,
            ((w (k + 1) - w k : ℝ) : ℂ) * (∑ n ∈ Finset.Icc (k + 1) b, f n)‖
      ≤ ‖(w a : ℂ) * (∑ n ∈ Finset.Icc a b, f n)‖ +
          ∑ k ∈ Finset.Ico a b,
            ‖((w (k + 1) - w k : ℝ) : ℂ) * (∑ n ∈ Finset.Icc (k + 1) b, f n)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ w a * B + ∑ k ∈ Finset.Ico a b, (w (k + 1) - w k) * B := by
        refine add_le_add ?_ (sum_le_sum fun k hk => ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
          exact mul_le_mul_of_nonneg_left (hB a le_rfl hab) hw_nonneg
        · have hk' := mem_Ico.mp hk
          have hdiff : 0 ≤ w (k + 1) - w k := sub_nonneg.mpr <|
            hw_mono ⟨hk'.1, hk'.2.le⟩ ⟨hk'.1.trans (Nat.le_succ k), hk'.2⟩ (Nat.le_succ k)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_left (hB (k + 1) (hk'.1.trans (Nat.le_succ k)) hk'.2) hdiff
    _ = (w a + ∑ k ∈ Finset.Ico a b, (w (k + 1) - w k)) * B := by
        rw [← sum_mul, add_mul]
    _ = w b * B := by rw [htel]

private theorem norm_sum_nat_Icc_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ_ne : χ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Finset.Icc a b, χ (n : ZMod q)‖ ≤ 2 * Real.sqrt q * Real.log q := by
  have hcast : ∑ n ∈ Finset.Icc a b, χ (n : ZMod q) =
      ∑ n ∈ Finset.Icc (a : ℤ) (b : ℤ), χ (n : ZMod q) := by
    refine sum_bij (fun n _ => (n : ℤ)) ?_ (fun _ _ _ _ h => Int.ofNat.inj h) ?_ ?_
    · intro n hn
      rw [mem_Icc] at hn ⊢
      exact ⟨Int.ofNat_le.mpr hn.1, Int.ofNat_le.mpr hn.2⟩
    · intro n hn
      rw [mem_Icc] at hn
      refine ⟨n.toNat, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
    · intro n _
      simp
  rw [hcast]
  exact norm_sum_Icc_le hχ_ne (a : ℤ) (b : ℤ)

/-- Pólya–Vinogradov partial summation for nonnegative antitone weights. -/
theorem norm_sum_Icc_mul_le_of_antitoneOn {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1) (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hw_anti : AntitoneOn w (Set.Icc a b)) (hw_nonneg : 0 ≤ w b) :
    ‖∑ n ∈ Finset.Icc a b, (w n : ℂ) * χ (n : ZMod q)‖ ≤
      w a * (2 * Real.sqrt q * Real.log q) :=
  norm_sum_Icc_mul_le_of_antitoneOn_of_bound (fun n => χ (n : ZMod q)) w hab
    hw_anti hw_nonneg fun k _ _ => norm_sum_nat_Icc_le hχ_ne a k

/-- Pólya–Vinogradov partial summation for nonnegative monotone weights. -/
theorem norm_sum_Icc_mul_le_of_monotoneOn {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1) (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hw_mono : MonotoneOn w (Set.Icc a b)) (hw_nonneg : 0 ≤ w a) :
    ‖∑ n ∈ Finset.Icc a b, (w n : ℂ) * χ (n : ZMod q)‖ ≤
      w b * (2 * Real.sqrt q * Real.log q) :=
  norm_sum_Icc_mul_le_of_monotoneOn_of_bound (fun n => χ (n : ZMod q)) w hab
    hw_mono hw_nonneg fun k _ _ => norm_sum_nat_Icc_le hχ_ne k b

/-! ### Non-vacuity sanity checks -/

private example : ∃ (χ : DirichletCharacter ℂ 4), χ.IsPrimitive ∧ χ ≠ 1 ∧
    ∀ M N : ℤ, ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod 4)‖ ≤ Real.sqrt 4 * Real.log 4 := by
  let χ₄ℂ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hne : χ₄ℂ ≠ 1 := by
    intro h
    have hv := DFunLike.congr_fun h (3 : ZMod 4)
    have h1 : χ₄ℂ (3 : ZMod 4) = -1 := by simp [χ₄ℂ, ZMod.χ₄]
    have h2 : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
      MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
    rw [h1, h2] at hv
    norm_num at hv
  have hprim : χ₄ℂ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hdvd : χ₄ℂ.conductor ∣ 4 := χ₄ℂ.conductor_dvd_level
    have hne1 : χ₄ℂ.conductor ≠ 1 := fun h =>
      hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
    have hne2 : χ₄ℂ.conductor ≠ 2 := by
      intro h2
      obtain ⟨_, χ₂, hχ₂⟩ := h2 ▸ χ₄ℂ.factorsThrough_conductor
      have hχ₂1 : χ₂ = 1 := by
        by_contra h
        have := three_le_of_dirichletCharacter_ne_one h
        omega
      exact hne (by rw [hχ₂, hχ₂1, DirichletCharacter.changeLevel_one])
    have hne3 : χ₄ℂ.conductor ≠ 3 := by
      intro h3
      rw [h3] at hdvd
      norm_num at hdvd
    have hpos := χ₄ℂ.conductor_ne_zero
    have hle4 : χ₄ℂ.conductor ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
  exact ⟨χ₄ℂ, hprim, hne, norm_sum_Icc_le_of_isPrimitive hprim hne⟩

private example : ∃ (χ : DirichletCharacter ℂ 8), χ ≠ 1 ∧ ¬χ.IsPrimitive ∧
    ‖∑ n ∈ Finset.Icc (1 : ℕ) 5, (((n : ℝ) + 1)⁻¹ : ℂ) * χ (n : ZMod 8)‖ ≤
      (1 / 2 : ℝ) * (2 * Real.sqrt 8 * Real.log 8) := by
  let χ₄ℂ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let χ₈ : DirichletCharacter ℂ 8 := DirichletCharacter.changeLevel (by decide : 4 ∣ 8) χ₄ℂ
  have hne4 : χ₄ℂ ≠ 1 := by
    intro h
    have hv := DFunLike.congr_fun h (3 : ZMod 4)
    have h1 : χ₄ℂ (3 : ZMod 4) = -1 := by simp [χ₄ℂ, ZMod.χ₄]
    have h2 : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
      MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
    rw [h1, h2] at hv
    norm_num at hv
  have hne8 : χ₈ ≠ 1 := fun h =>
    hne4 (DirichletCharacter.changeLevel_injective (by decide : 4 ∣ 8)
      (h.trans (DirichletCharacter.changeLevel_one (by decide : 4 ∣ 8)).symm))
  have hnprim : ¬χ₈.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_changeLevel]
    have := χ₄ℂ.conductor_dvd_level
    have := Nat.le_of_dvd (by decide) this
    omega
  have hanti : AntitoneOn (fun n : ℕ => ((n : ℝ) + 1)⁻¹) (Set.Icc 1 5) := by
    intro x _ y _ hxy
    dsimp only
    gcongr
  have hbd := norm_sum_Icc_mul_le_of_antitoneOn hne8 (fun n : ℕ => ((n : ℝ) + 1)⁻¹)
    (by decide : 1 ≤ 5) hanti (by positivity)
  norm_num at hbd
  exact ⟨χ₈, hne8, hnprim, hbd⟩

end Cslib.ForMathlib.NumberTheory.PolyaVinogradov
