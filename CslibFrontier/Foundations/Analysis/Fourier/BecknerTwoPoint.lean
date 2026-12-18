/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.TwoPoint
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beckner's Two-Point Inequality and Product Operator Tensorization

This module formalizes Lemmas 1 and 2 of [Beckner1975] (p. 639):

* **Beckner's complex two-point inequality** ([Beckner1975], Lemma 1, eq. `[9]`,
  `norm_add_mul_I_sqrt_twoPoint_le`): for `1 < p ≤ 2`, `1 / p + 1 / q = 1`, and
  `ω = Complex.I * Real.sqrt (p - 1)`, every `a, b : ℂ` satisfies
  `((‖a + ω * b‖ ^ q + ‖a - ω * b‖ ^ q) / 2) ^ (1 / q) ≤`
  `((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p)`.
  The proof reduces to `a = 1`, `b = x + i y`, applies Minkowski's inequality in `L^{q/2}` and
  reverse Minkowski's inequality in `L^{p/2}` on `Fin 2`, and closes via the real `(p, 2)` and
  `(2, q)` two-point inequalities from `Cslib.BitString`.
* **Minkowski's integral inequality** (`lintegral_rpow_lintegral_le_lintegral_lintegral_rpow`) and
  **product operator tensorization** ([Beckner1975], Lemma 2, p. 639,
  `lintegral_eLpNorm_rpow_le_eLpNorm_lintegral` and `eLpNorm_kernelOp_prod_le`): for
  `1 ≤ p ≤ q`, the product of two `L^p → L^q` bounded integral kernel operators has operator norm
  at most the product of their norms.

## Main definitions

* `Cslib.ForMathlib.Analysis.Fourier.twoPointKernel`: the Bernoulli two-point kernel
  `1 + ω * signVal x * signVal y`.
* `Cslib.ForMathlib.Analysis.Fourier.kernelOp`: integral operator `(T f)(y) = ∫ x, K y x * f x ∂ρ`.

## Main results

* `Cslib.ForMathlib.Analysis.Fourier.norm_add_mul_I_sqrt_twoPoint_le`: Beckner's complex two-point
  inequality ([Beckner1975], Lemma 1, eq. `[9]`).
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_twoPointOp_le`: the two-point operator `C` contracts
  `L^p → L^q` on `Bool` with uniform probability measure.
* `Cslib.ForMathlib.Analysis.Fourier.lintegral_rpow_lintegral_le_lintegral_lintegral_rpow`:
  Minkowski's integral inequality for `ℝ≥0∞`-valued functions.
* `Cslib.ForMathlib.Analysis.Fourier.lintegral_eLpNorm_rpow_le_eLpNorm_lintegral`,
  `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_kernelOp_prod_le`: product operator tensorization
  ([Beckner1975], Lemma 2).

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Lemmas 1 and 2, p. 639.
-/

public section

namespace Cslib.ForMathlib.Analysis.Fourier

open MeasureTheory Complex Real
open scoped ENNReal Finset

/-! ### Real two-point and Minkowski inequalities on `Fin 2` -/

section TwoPoint

/-- Real `(p, 2)` two-point inequality for `1 ≤ p ≤ 2`
(`1 + (p - 1) * x ^ 2 ≤ ((|1 + x| ^ p + |1 - x| ^ p) / 2) ^ (2 / p)`), derived from
`Cslib.BitString.sq_add_sq_mul_sq_rpow_le`. -/
private theorem real_twoPoint_p_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x : ℝ) :
    1 + (p - 1) * x ^ 2 ≤ ((|1 + x| ^ p + |1 - x| ^ p) / 2) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hbase := Cslib.BitString.sq_add_sq_mul_sq_rpow_le (a := 1) (b := x) (ρ := √(p - 1))
    hp1 hp2 (sq_sqrt (sub_nonneg.2 hp1)).le
  rw [one_pow, sq_sqrt (sub_nonneg.2 hp1)] at hbase
  have hrhs := rpow_le_rpow (rpow_nonneg (by positivity) _) hbase (by positivity : 0 ≤ 2 / p)
  rw [← rpow_mul (by positivity), show (p / 2) * (2 / p) = 1 by field_simp, rpow_one] at hrhs
  exact hrhs

/-- Real `(2, q)` two-point inequality for `2 ≤ q`
(`((|1 + (√(q - 1))⁻¹ * y| ^ q + |1 - (√(q - 1))⁻¹ * y| ^ q) / 2) ^ (2 / q) ≤ 1 + y ^ 2`),
derived from `Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two` on one bit. -/
private theorem real_twoPoint_two_q {q : ℝ} (hq2 : 2 ≤ q) (y : ℝ) :
    ((|1 + (√(q - 1))⁻¹ * y| ^ q + |1 - (√(q - 1))⁻¹ * y| ^ q) / 2) ^ (2 / q) ≤ 1 + y ^ 2 := by
  set r := (√(q - 1))⁻¹
  let f : (Unit → Bool) → ℝ := fun x => if x () then 1 - y else 1 + y
  have hf_false : f (fun _ => false) = 1 + y := rfl
  have hf_true : f (fun _ => true) = 1 - y := rfl
  have hnoise_false : Cslib.BitString.noiseOp r f (fun _ => false) = 1 + r * y := by
    rw [Cslib.BitString.noiseOp_unit, Bool.not_false, hf_false, hf_true]; ring
  have hnoise_true : Cslib.BitString.noiseOp r f (fun _ => true) = 1 - r * y := by
    rw [Cslib.BitString.noiseOp_unit, Bool.not_true, hf_false, hf_true]; ring
  have hhc := Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two (ι := Unit) hq2
    (inv_nonneg.2 (sqrt_nonneg _)) le_rfl f
  have hsq := pow_le_pow_left₀ (Cslib.lpNorm_nonneg _ _) hhc 2
  rw [Cslib.lpNorm_two_sq, Fintype.expect_unique_bool, hf_false, hf_true] at hsq
  have hlhs : Cslib.lpNorm q (Cslib.BitString.noiseOp r f) ^ 2 =
      ((|1 + r * y| ^ q + |1 - r * y| ^ q) / 2) ^ (2 / q) := by
    rw [Cslib.lpNorm, Fintype.expect_unique_bool, hnoise_false, hnoise_true,
      ← rpow_natCast (n := 2), ← rpow_mul (by positivity)]
    congr 1; norm_num; ring
  rw [hlhs] at hsq
  exact hsq.trans_eq (by ring)

/-- Binary Minkowski inequality for averages (`1 ≤ r`):
`(((a₁ + b₁) ^ r + (a₂ + b₂) ^ r) / 2) ^ (1 / r) ≤ ((a₁ ^ r + a₂ ^ r) / 2) ^ (1 / r) +
((b₁ ^ r + b₂ ^ r) / 2) ^ (1 / r)`. -/
private theorem minkowski_two_avg {r : ℝ} (a₁ a₂ b₁ b₂ : ℝ) (hr : 1 ≤ r) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    (((a₁ + b₁) ^ r + (a₂ + b₂) ^ r) / 2) ^ (1 / r) ≤
      ((a₁ ^ r + a₂ ^ r) / 2) ^ (1 / r) + ((b₁ ^ r + b₂ ^ r) / 2) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  let f : Fin 2 → ℝ := ![a₁, a₂]
  let g : Fin 2 → ℝ := ![b₁, b₂]
  have hmink := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := f) (g := g) hr
    (fun i _ => by fin_cases i <;> assumption) (fun i _ => by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, f, g] at hmink
  rw [div_eq_mul_inv _ 2, div_eq_mul_inv _ 2, div_eq_mul_inv _ 2,
    mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity), ← add_mul]
  exact mul_le_mul_of_nonneg_right hmink (by positivity)

/-- Two-term reverse Minkowski inequality for `0 < θ ≤ 1`:
`((a₁ ^ θ + a₂ ^ θ) / 2) ^ (1 / θ) + ((b₁ ^ θ + b₂ ^ θ) / 2) ^ (1 / θ) ≤
(((a₁ + b₁) ^ θ + (a₂ + b₂) ^ θ) / 2) ^ (1 / θ)`. -/
private theorem reverse_minkowski_two_avg {θ : ℝ} (a₁ a₂ b₁ b₂ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    ((a₁ ^ θ + a₂ ^ θ) / 2) ^ (1 / θ) + ((b₁ ^ θ + b₂ ^ θ) / 2) ^ (1 / θ) ≤
      (((a₁ + b₁) ^ θ + (a₂ + b₂) ^ θ) / 2) ^ (1 / θ) := by
  set A := ((a₁ ^ θ + a₂ ^ θ) / 2) ^ (1 / θ)
  set B := ((b₁ ^ θ + b₂ ^ θ) / 2) ^ (1 / θ)
  have hA0 : 0 ≤ A := rpow_nonneg (by positivity) _
  have hB0 : 0 ≤ B := rpow_nonneg (by positivity) _
  rcases hA0.eq_or_lt with hAz | hAp
  · rw [← hAz, zero_add]
    exact rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (add_le_add
        (rpow_le_rpow hb₁ (le_add_of_nonneg_left ha₁) hθ0.le)
        (rpow_le_rpow hb₂ (le_add_of_nonneg_left ha₂) hθ0.le)) zero_le_two) (by positivity)
  rcases hB0.eq_or_lt with hBz | hBp
  · rw [← hBz, add_zero]
    exact rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (add_le_add
        (rpow_le_rpow ha₁ (le_add_of_nonneg_right hb₁) hθ0.le)
        (rpow_le_rpow ha₂ (le_add_of_nonneg_right hb₂) hθ0.le)) zero_le_two) (by positivity)
  have hconc := (Real.concaveOn_rpow hθ0.le hθ1).2
  have htA : 0 ≤ A / (A + B) := by positivity
  have htB : 0 ≤ B / (A + B) := by positivity
  have ht1 : A / (A + B) + B / (A + B) = 1 := by rw [← add_div, div_self (by positivity)]
  have h1 := hconc (by positivity : (0 : ℝ) ≤ a₁ / A) (by positivity : (0 : ℝ) ≤ b₁ / B)
    htA htB ht1
  have h2 := hconc (by positivity : (0 : ℝ) ≤ a₂ / A) (by positivity : (0 : ℝ) ≤ b₂ / B)
    htA htB ht1
  have hsum : ((a₁ + b₁) / (A + B)) ^ θ + ((a₂ + b₂) / (A + B)) ^ θ ≥ 2 := by
    have hs1 : A / (A + B) * (a₁ / A) + B / (A + B) * (b₁ / B) = (a₁ + b₁) / (A + B) := by
      field_simp
    have hs2 : A / (A + B) * (a₂ / A) + B / (A + B) * (b₂ / B) = (a₂ + b₂) / (A + B) := by
      field_simp
    dsimp only at h1 h2
    simp only [smul_eq_mul] at h1 h2
    rw [hs1] at h1
    rw [hs2] at h2
    have hA_pow : (a₁ / A) ^ θ + (a₂ / A) ^ θ = 2 := by
      have hA_θ : A ^ θ = (a₁ ^ θ + a₂ ^ θ) / 2 := by
        dsimp [A]
        rw [← rpow_mul (by positivity), one_div_mul_cancel hθ0.ne', rpow_one]
      have hA_ne : a₁ ^ θ + a₂ ^ θ ≠ 0 := by
        intro h; have h0 : A ^ θ = 0 := by rw [hA_θ, h, zero_div]
        linarith [rpow_pos_of_pos hAp θ, h0]
      rw [div_rpow ha₁ hAp.le, div_rpow ha₂ hAp.le, ← add_div, hA_θ,
        div_div_eq_mul_div, mul_div_cancel_left₀ _ hA_ne]
    have hB_pow : (b₁ / B) ^ θ + (b₂ / B) ^ θ = 2 := by
      have hB_θ : B ^ θ = (b₁ ^ θ + b₂ ^ θ) / 2 := by
        dsimp [B]
        rw [← rpow_mul (by positivity), one_div_mul_cancel hθ0.ne', rpow_one]
      have hB_ne : b₁ ^ θ + b₂ ^ θ ≠ 0 := by
        intro h; have h0 : B ^ θ = 0 := by rw [hB_θ, h, zero_div]
        linarith [rpow_pos_of_pos hBp θ, h0]
      rw [div_rpow hb₁ hBp.le, div_rpow hb₂ hBp.le, ← add_div, hB_θ,
        div_div_eq_mul_div, mul_div_cancel_left₀ _ hB_ne]
    calc (2 : ℝ) = A / (A + B) * 2 + B / (A + B) * 2 := by field_simp
      _ = A / (A + B) * ((a₁ / A) ^ θ + (a₂ / A) ^ θ) +
          B / (A + B) * ((b₁ / B) ^ θ + (b₂ / B) ^ θ) := by rw [hA_pow, hB_pow]
      _ ≤ _ := by linarith
  have hle : (A + B) ^ θ ≤ ((a₁ + b₁) ^ θ + (a₂ + b₂) ^ θ) / 2 := by
    have hdiv : ((a₁ + b₁) ^ θ + (a₂ + b₂) ^ θ) / (A + B) ^ θ ≥ 2 := by
      rwa [div_rpow (add_nonneg ha₁ hb₁) (by positivity),
        div_rpow (add_nonneg ha₂ hb₂) (by positivity), ← add_div] at hsum
    have hpos : 0 < (A + B) ^ θ := rpow_pos_of_pos (by positivity) _
    rw [ge_iff_le, le_div_iff₀ hpos] at hdiv
    linarith
  have hpow := rpow_le_rpow (rpow_nonneg (by positivity) _) hle (by positivity : 0 ≤ 1 / θ)
  rwa [← rpow_mul (by positivity), mul_one_div_cancel hθ0.ne', rpow_one] at hpow

/-- Upper bound for `‖1 ± I * (√(q - 1))⁻¹ * (x + I * y)‖` via `L^{q/2}` Minkowski and
`real_twoPoint_two_q`. -/
private theorem twoPoint_upper_sq_le {q : ℝ} (hq2 : 2 ≤ q) (x y : ℝ) :
    ((‖(1 : ℂ) + I * ↑(√(q - 1))⁻¹ * (↑x + I * ↑y)‖ ^ q +
        ‖(1 : ℂ) - I * ↑(√(q - 1))⁻¹ * (↑x + I * ↑y)‖ ^ q) / 2) ^ (2 / q) ≤
      1 + y ^ 2 + (√(q - 1))⁻¹ ^ 2 * x ^ 2 := by
  set r := (√(q - 1))⁻¹
  have hq0 : 0 < q := by linarith
  have hadd : ‖(1 : ℂ) + I * ↑r * (↑x + I * ↑y)‖ ^ 2 = (1 - r * y) ^ 2 + r ^ 2 * x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [mul_add, add_mul, mul_assoc]; ring
  have hsub : ‖(1 : ℂ) - I * ↑r * (↑x + I * ↑y)‖ ^ 2 = (1 + r * y) ^ 2 + r ^ 2 * x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [mul_add, add_mul, mul_assoc]; ring
  have hpow (z : ℂ) : ‖z‖ ^ q = (‖z‖ ^ 2) ^ (q / 2) := by
    rw [← rpow_natCast (n := 2), ← rpow_mul (norm_nonneg z)]; ring_nf
  rw [hpow, hpow, hadd, hsub]
  have hq2_le : 1 ≤ q / 2 := by linarith
  have hmink := minkowski_two_avg ((1 - r * y) ^ 2) ((1 + r * y) ^ 2) (r ^ 2 * x ^ 2)
    (r ^ 2 * x ^ 2) hq2_le (sq_nonneg _) (sq_nonneg _) (by positivity) (by positivity)
  rw [show 1 / (q / 2) = 2 / q by ring] at hmink
  have hrhs1 : ((r ^ 2 * x ^ 2) ^ (q / 2) + (r ^ 2 * x ^ 2) ^ (q / 2)) / 2 =
      (r ^ 2 * x ^ 2) ^ (q / 2) := by ring
  have hrhs2 : ((r ^ 2 * x ^ 2) ^ (q / 2)) ^ (2 / q) = r ^ 2 * x ^ 2 := by
    rw [← rpow_mul (by positivity), show (q / 2) * (2 / q) = 1 by field_simp, rpow_one]
  have hlhs1 (t : ℝ) : (t ^ 2) ^ (q / 2) = |t| ^ q := by
    rw [← sq_abs t, ← rpow_natCast (n := 2), ← rpow_mul (abs_nonneg t)]; ring_nf
  rw [hlhs1, hlhs1, hrhs1, hrhs2, add_comm (|1 - r * y| ^ q)] at hmink
  have h2q_bound := real_twoPoint_two_q hq2 y
  dsimp only [r] at hmink ⊢
  exact hmink.trans (by linarith)

/-- Lower bound for `‖1 ± (x + I * y)‖` via `L^{p/2}` reverse Minkowski and
`real_twoPoint_p_two`. -/
private theorem twoPoint_lower_sq_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x y : ℝ) :
    1 + (p - 1) * x ^ 2 + y ^ 2 ≤
      ((‖(1 : ℂ) + (↑x + I * ↑y)‖ ^ p + ‖(1 : ℂ) - (↑x + I * ↑y)‖ ^ p) / 2) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hadd : ‖(1 : ℂ) + (↑x + I * ↑y)‖ ^ 2 = (1 + x) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsub : ‖(1 : ℂ) - (↑x + I * ↑y)‖ ^ 2 = (1 - x) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hpow (z : ℂ) : ‖z‖ ^ p = (‖z‖ ^ 2) ^ (p / 2) := by
    rw [← rpow_natCast (n := 2), ← rpow_mul (norm_nonneg z)]; ring_nf
  rw [hpow, hpow, hadd, hsub]
  have hp2_pos : 0 < p / 2 := by linarith
  have hp2_le : p / 2 ≤ 1 := by linarith
  have hrev := reverse_minkowski_two_avg ((1 + x) ^ 2) ((1 - x) ^ 2) (y ^ 2) (y ^ 2)
    hp2_pos hp2_le (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  rw [show 1 / (p / 2) = 2 / p by ring] at hrev
  have hy1 : ((y ^ 2) ^ (p / 2) + (y ^ 2) ^ (p / 2)) / 2 = (y ^ 2) ^ (p / 2) := by ring
  have hy2 : ((y ^ 2) ^ (p / 2)) ^ (2 / p) = y ^ 2 := by
    rw [← rpow_mul (sq_nonneg y), show (p / 2) * (2 / p) = 1 by field_simp, rpow_one]
  have hx1 (t : ℝ) : (t ^ 2) ^ (p / 2) = |t| ^ p := by
    rw [← sq_abs t, ← rpow_natCast (n := 2), ← rpow_mul (abs_nonneg t)]; ring_nf
  rw [hx1, hx1, hy1, hy2] at hrev
  linarith [real_twoPoint_p_two hp1 hp2 x]

/-- Normalized (`a = 1`) case of Beckner's complex two-point inequality ([Beckner1975],
Lemma 1, eq. `[9]`). -/
private theorem norm_add_mul_I_sqrt_twoPoint_one {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (hp2 : p ≤ 2) (b : ℂ) :
    ((‖(1 : ℂ) + (I * ↑(√(p - 1))) * b‖ ^ q +
        ‖(1 : ℂ) - (I * ↑(√(p - 1))) * b‖ ^ q) / 2) ^ (1 / q) ≤
      ((‖(1 : ℂ) + b‖ ^ p + ‖(1 : ℂ) - b‖ ^ p) / 2) ^ (1 / p) := by
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  have hq2 : 2 ≤ q := by
    have hp_inv : (1 : ℝ) / 2 ≤ 1 / p := one_div_le_one_div_of_le (by positivity) hp2
    have hinv : 1 / q = 1 - 1 / p := by
      have h := hpq.inv_add_inv_eq_one
      rw [← one_div, ← one_div] at h
      linarith
    have hq_inv : 1 / q ≤ (1 : ℝ) / 2 := by linarith
    have hmul := (div_le_iff₀ (by positivity : 0 < q)).1 hq_inv
    linarith
  have hconj : √(p - 1) = (√(q - 1))⁻¹ := by
    have hpq_eq : (p - 1) * (q - 1) = 1 := by linarith [hpq.mul_eq_add]
    have hmul : √(p - 1) * √(q - 1) = 1 := by
      rw [← sqrt_mul (by linarith), hpq_eq, sqrt_one]
    exact eq_inv_of_mul_eq_one_left hmul
  have hsq_rpow :
      ((‖(1 : ℂ) + (I * ↑(√(p - 1))) * b‖ ^ q +
          ‖(1 : ℂ) - (I * ↑(√(p - 1))) * b‖ ^ q) / 2) ^ (2 / q) ≤
        ((‖(1 : ℂ) + b‖ ^ p + ‖(1 : ℂ) - b‖ ^ p) / 2) ^ (2 / p) := by
    have hup := twoPoint_upper_sq_le hq2 b.re b.im
    have hlo := twoPoint_lower_sq_le hp1.le hp2 b.re b.im
    have hre_im : (↑b.re + I * ↑b.im : ℂ) = b := by
      rw [mul_comm I]; exact Complex.re_add_im b
    rw [hre_im] at hup hlo
    rw [← hconj, sq_sqrt (by linarith)] at hup
    linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hhalf := rpow_le_rpow (rpow_nonneg (by positivity) _) hsq_rpow
    (by positivity : (0 : ℝ) ≤ 1 / 2)
  rwa [← rpow_mul (by positivity), ← rpow_mul (by positivity),
    show (2 / q) * (1 / 2) = 1 / q by ring, show (2 / p) * (1 / 2) = 1 / p by ring] at hhalf

/-- **Beckner's Complex Two-Point Inequality** ([Beckner1975], Lemma 1, eq. `[9]`):
for `1 < p ≤ 2` with Hölder conjugate `q` (`1 / p + 1 / q = 1`) and `ω = I * √(p - 1)`,
every `a, b : ℂ` satisfies
`((‖a + ω * b‖ ^ q + ‖a - ω * b‖ ^ q) / 2) ^ (1 / q) ≤ ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p)`.
-/
theorem norm_add_mul_I_sqrt_twoPoint_le {p q : ℝ} (hpq : Real.HolderConjugate p q) (hp2 : p ≤ 2)
    (a b : ℂ) :
    ((‖a + (I * ↑(√(p - 1))) * b‖ ^ q + ‖a - (I * ↑(√(p - 1))) * b‖ ^ q) / 2) ^ (1 / q) ≤
      ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith [hpq.lt]
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  by_cases ha : a = 0
  · subst ha
    have hsqrt : √(p - 1) ≤ 1 := sqrt_le_one.2 (by linarith)
    simp only [zero_add, zero_sub, norm_neg, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
    rw [show (‖b‖ ^ p + ‖b‖ ^ p) / 2 = ‖b‖ ^ p by ring,
      show ((√(p - 1) * ‖b‖) ^ q + (√(p - 1) * ‖b‖) ^ q) / 2 =
        (√(p - 1) * ‖b‖) ^ q by ring,
      ← rpow_mul (by positivity), mul_one_div_cancel hq0.ne', rpow_one,
      ← rpow_mul (norm_nonneg b), mul_one_div_cancel hp0.ne', rpow_one]
    exact mul_le_of_le_one_left (norm_nonneg b) hsqrt
  · have hscale := norm_add_mul_I_sqrt_twoPoint_one hpq hp2 (b / a)
    have hmul := mul_le_mul_of_nonneg_left hscale (norm_nonneg a)
    have ha_pos : 0 ≤ ‖a‖ := norm_nonneg a
    have factor_pow (r : ℝ) (hr : 0 < r) (u : ℂ) :
        ‖a‖ * ((‖1 + u‖ ^ r + ‖1 - u‖ ^ r) / 2) ^ (1 / r) =
          ((‖a + a * u‖ ^ r + ‖a - a * u‖ ^ r) / 2) ^ (1 / r) := by
      have ha_eq : ‖a‖ = (‖a‖ ^ r) ^ (1 / r) := by
        rw [← rpow_mul ha_pos, mul_one_div_cancel hr.ne', rpow_one]
      conv_lhs => rw [ha_eq]
      rw [← mul_rpow (by positivity) (by positivity)]
      congr 1
      have hm (w : ℂ) : ‖a‖ ^ r * ‖w‖ ^ r = ‖a * w‖ ^ r := by
        rw [← mul_rpow ha_pos (norm_nonneg w), Complex.norm_mul]
      rw [← mul_div_assoc, mul_add, hm, hm, show a * (1 + u) = a + a * u by ring,
        show a * (1 - u) = a - a * u by ring]
    rw [factor_pow q hq0 ((I * ↑(√(p - 1))) * (b / a)), factor_pow p hp0 (b / a)] at hmul
    have h1 : a + a * ((I * ↑(√(p - 1))) * (b / a)) = a + (I * ↑(√(p - 1))) * b := by
      field_simp
    have h2 : a - a * ((I * ↑(√(p - 1))) * (b / a)) = a - (I * ↑(√(p - 1))) * b := by
      field_simp
    have h3 : a + a * (b / a) = a + b := by field_simp
    have h4 : a - a * (b / a) = a - b := by field_simp
    rwa [h1, h2, h3, h4] at hmul

end TwoPoint

/-! ### Two-point Bernoulli kernel operator -/

section KernelOp

/-- Uniform Bernoulli probability measure on `Bool` (assigning mass `1 / 2` to each point). -/
noncomputable def bernoulliMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure bernoulliMeasure := by
  refine ⟨?_⟩
  rw [bernoulliMeasure, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ,
    (by ext b; cases b <;> simp : (Set.univ : Set Bool) = {false, true}),
    Set.encard_pair (by decide : false ≠ true)]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Evaluation of the Bochner integral with respect to `bernoulliMeasure`. -/
theorem integral_bernoulliMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ x, f x ∂bernoulliMeasure = (2 : ℝ)⁻¹ • (f false + f true) := by
  rw [bernoulliMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_fintype Integrable.of_finite, Fintype.univ_bool,
    Finset.sum_pair (by decide : true ≠ false)]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [add_comm (f true)]

/-- Evaluation of the Lebesgue integral with respect to `bernoulliMeasure`. -/
theorem lintegral_bernoulliMeasure (f : Bool → ℝ≥0∞) :
    ∫⁻ x, f x ∂bernoulliMeasure = (2 : ℝ≥0∞)⁻¹ * (f false + f true) := by
  rw [bernoulliMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype, Fintype.sum_bool,
    smul_eq_mul, add_comm]

/-- The Bernoulli two-point kernel `K_ω(y, x) = 1 + ω * signVal y * signVal x` on `Bool`. -/
noncomputable def twoPointKernel (ω : ℂ) (y x : Bool) : ℂ :=
  1 + ω * (Cslib.BitString.signVal y : ℂ) * (Cslib.BitString.signVal x : ℂ)

/-- Unfolding lemma for `twoPointKernel`. -/
theorem twoPointKernel_apply (ω : ℂ) (y x : Bool) :
    twoPointKernel ω y x =
      1 + ω * (Cslib.BitString.signVal y : ℂ) * (Cslib.BitString.signVal x : ℂ) := by
  rfl

/-- Integral operator `(T_K f)(y) = ∫ x, K y x * f x ∂μ` defined by a kernel `K`. -/
noncomputable def kernelOp {α β : Type*} [MeasurableSpace α] (μ : Measure α) (K : β → α → ℂ)
    (f : α → ℂ) (y : β) : ℂ :=
  ∫ x, K y x * f x ∂μ

/-- Unfolding lemma for `kernelOp`. -/
theorem kernelOp_apply {α β : Type*} [MeasurableSpace α] (μ : Measure α) (K : β → α → ℂ)
    (f : α → ℂ) (y : β) :
    kernelOp μ K f y = ∫ x, K y x * f x ∂μ := by
  rfl

/-- `kernelOp bernoulliMeasure (twoPointKernel ω) f` explicitly in terms of `f false ± f true`. -/
theorem twoPointOp_apply (ω : ℂ) (f : Bool → ℂ) (y : Bool) :
    kernelOp bernoulliMeasure (twoPointKernel ω) f y =
      ((f false + f true) / 2) +
        (Cslib.BitString.signVal y : ℂ) * ω * ((f false - f true) / 2) := by
  rw [kernelOp, integral_bernoulliMeasure]
  simp only [twoPointKernel, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true,
    real_smul]
  cases y <;> simp <;> ring

/-- **Two-point operator contraction** ([Beckner1975], Lemma 1, operator form): for `1 < p ≤ 2`
with Hölder conjugate `q` and `ω = I * √(p - 1)`, the two-point kernel operator
`kernelOp bernoulliMeasure (twoPointKernel ω)` maps `L^p(bernoulliMeasure)` to
`L^q(bernoulliMeasure)` with norm at most `1`. -/
theorem eLpNorm_twoPointOp_le {p q : ℝ} (hpq : Real.HolderConjugate p q) (hp2 : p ≤ 2)
    (f : Bool → ℂ) :
    eLpNorm (kernelOp bernoulliMeasure (twoPointKernel (I * ↑(√(p - 1)))) f)
        (ENNReal.ofReal q) bernoulliMeasure ≤
      eLpNorm f (ENNReal.ofReal p) bernoulliMeasure := by
  have hp0 : 0 < p := by linarith [hpq.lt]
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  have havg (g : Bool → ℂ) (r : ℝ) (hr : 0 < r) :
      eLpNorm g (ENNReal.ofReal r) bernoulliMeasure =
        ENNReal.ofReal (((‖g false‖ ^ r + ‖g true‖ ^ r) / 2) ^ (1 / r)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hr.le, lintegral_bernoulliMeasure]
    have hpow_ofReal (z : ℂ) : ‖z‖ₑ ^ r = ENNReal.ofReal (‖z‖ ^ r) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hr.le]
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (zero_lt_two : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [hpow_ofReal, hpow_ofReal, h2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 2; ring
  rw [havg _ q hq0, havg f p hp0, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have h1 :=
    norm_add_mul_I_sqrt_twoPoint_le hpq hp2 ((f false + f true) / 2) ((f false - f true) / 2)
  simp only [twoPointOp_apply, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true,
    sub_eq_add_neg] at h1 ⊢
  simpa [show (f false + f true) / 2 + (f false + -f true) / 2 = f false by ring,
    show (f false + f true) / 2 + -((f false + -f true) / 2) = f true by ring] using h1

end KernelOp

/-! ### Minkowski's integral inequality and product operator tensorization -/

section Tensorization

/-- Finiteness helper for bounded finite-support integrands in Minkowski's integral inequality. -/
private theorem lintegral_rpow_lt_top_of_bounded {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {r : ℝ} (hr0 : 0 < r) {F : α → β → ℝ≥0∞} {A : Set α} {B : Set β}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B) (hA : μ A < ⊤) (hB : ν B < ⊤)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hbound : ∀ x y, F x y ≤ (A ×ˢ B).indicator (fun _ => C) (x, y)) :
    ∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν < ⊤ := by
  let G : β → ℝ≥0∞ := fun y => ∫⁻ x, F x y ∂μ
  have hG_bd : ∀ y, G y ≤ B.indicator (fun _ => C * μ A) y := fun y => by
    classical
    by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy]
      calc G y ≤ ∫⁻ x, A.indicator (fun _ => C) x ∂μ := lintegral_mono fun x => by
            by_cases hx : x ∈ A
            · simpa [hx, hy] using hbound x y
            · simpa [hx, hy] using hbound x y
        _ = C * μ A := by rw [lintegral_indicator hA_meas, setLIntegral_const]
    · simp only [Set.indicator_of_notMem hy]
      calc G y ≤ ∫⁻ _, 0 ∂μ := lintegral_mono fun x => by simpa [hy] using hbound x y
        _ = 0 := lintegral_zero
  have hB_pow : ∫⁻ y, (B.indicator (fun _ => C * μ A) y) ^ r ∂ν = (C * μ A) ^ r * ν B := by
    classical
    have hind : (fun y => B.indicator (fun _ => C * μ A) y ^ r) =
        B.indicator (fun _ => (C * μ A) ^ r) := by
      ext y; by_cases hy : y ∈ B <;> simp [hy, ENNReal.zero_rpow_of_pos hr0]
    rw [hind, lintegral_indicator hB_meas, setLIntegral_const]
  calc ∫⁻ y, G y ^ r ∂ν ≤ ∫⁻ y, (B.indicator (fun _ => C * μ A) y) ^ r ∂ν :=
        lintegral_mono fun y => ENNReal.rpow_le_rpow (hG_bd y) hr0.le
    _ = (C * μ A) ^ r * ν B := hB_pow
    _ < ⊤ := by finiteness

/-- Truncated finite-measure case of Minkowski's integral inequality (`1 < r`). -/
private theorem lintegral_rpow_lintegral_le_bounded {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {r : ℝ} (hr : 1 < r) {F : α → β → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) {A : Set α} {B : Set β} (hA_meas : MeasurableSet A)
    (hB_meas : MeasurableSet B) (hA : μ A < ⊤) (hB : ν B < ⊤) {C : ℝ≥0∞} (hC : C < ⊤)
    (hbound : ∀ x y, F x y ≤ (A ×ˢ B).indicator (fun _ => C) (x, y)) :
    (∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤
      ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrm1 : 0 ≤ r - 1 := sub_nonneg.2 hr.le
  set s := Real.conjExponent r
  have hs : r.HolderConjugate s := Real.HolderConjugate.conjExponent hr
  set G : β → ℝ≥0∞ := fun y => ∫⁻ x, F x y ∂μ
  set I : ℝ≥0∞ := ∫⁻ y, G y ^ r ∂ν
  have hG_meas : Measurable G := hF.lintegral_prod_left
  have hI_lt_top : I < ⊤ := lintegral_rpow_lt_top_of_bounded hr0 hA_meas hB_meas hA hB hC hbound
  rcases eq_or_ne I 0 with hI0 | hI0
  · rw [hI0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hr0)]; simp
  have hHolder : I ≤ (∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ) * I ^ (1 / s) := by
    have hG_pow (y : β) : G y ^ r = G y * G y ^ (r - 1) := by
      nth_rw 2 [← ENNReal.rpow_one (G y)]
      rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hrm1, add_sub_cancel]
    have hprod_meas : Measurable (fun p : α × β => F p.1 p.2 * G p.2 ^ (r - 1)) :=
      hF.mul ((hG_meas.comp measurable_snd).pow_const _)
    have h_step1 : I = ∫⁻ x, ∫⁻ y, F x y * G y ^ (r - 1) ∂ν ∂μ := by
      calc I = ∫⁻ y, (∫⁻ x, F x y ∂μ) * G y ^ (r - 1) ∂ν :=
            lintegral_congr fun y => hG_pow y
        _ = ∫⁻ y, ∫⁻ x, F x y * G y ^ (r - 1) ∂μ ∂ν := by
            refine lintegral_congr fun y => ?_
            have hFy : Measurable (fun x => F x y) :=
              hF.comp (measurable_id.prodMk measurable_const)
            exact (lintegral_mul_const (G y ^ (r - 1)) hFy).symm
        _ = ∫⁻ x, ∫⁻ y, F x y * G y ^ (r - 1) ∂ν ∂μ := by
            have heq1 : (∫⁻ y, ∫⁻ x, F x y * G y ^ (r - 1) ∂μ ∂ν) =
                ∫⁻ p : α × β, F p.1 p.2 * G p.2 ^ (r - 1) ∂(μ.prod ν) :=
              (lintegral_prod_symm' (fun p : α × β => F p.1 p.2 * G p.2 ^ (r - 1))
                hprod_meas).symm
            have heq2 : (∫⁻ p : α × β, F p.1 p.2 * G p.2 ^ (r - 1) ∂(μ.prod ν)) =
                ∫⁻ x, ∫⁻ y, F x y * G y ^ (r - 1) ∂ν ∂μ :=
              lintegral_prod _ hprod_meas.aemeasurable
            exact heq1.trans heq2
    have h_step2 : ∀ x, ∫⁻ y, F x y * G y ^ (r - 1) ∂ν ≤
        (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) * I ^ (1 / s) := fun x => by
      have hFx : AEMeasurable (fun y => F x y) ν :=
        (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hs hFx
        (hG_meas.pow_const (r - 1)).aemeasurable
      refine hH.trans_eq ?_
      have heq : ∫⁻ y, (G y ^ (r - 1)) ^ s ∂ν = I := by
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.rpow_mul, hs.sub_one_mul_conj]
      rw [heq]
    have hR_meas : Measurable fun x => (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) :=
      ((hF.pow_const r).lintegral_prod_right).pow_const _
    calc I = ∫⁻ x, ∫⁻ y, F x y * G y ^ (r - 1) ∂ν ∂μ := h_step1
      _ ≤ ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) * I ^ (1 / s) ∂μ := lintegral_mono h_step2
      _ = (∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ) * I ^ (1 / s) :=
          lintegral_mul_const _ hR_meas
  have hI_eq : I = I ^ (1 / r) * I ^ (1 / s) := by
    rw [← ENNReal.rpow_add _ _ hI0 hI_lt_top.ne, one_div, one_div, hs.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  have hs0 : (0 : ℝ) < 1 / s := hs.symm.one_div_pos
  have hIs_ne0 : I ^ (1 / s) ≠ 0 := by simp [hI0, hI_lt_top.ne]
  have hIs_neTop : I ^ (1 / s) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hs0.le hI_lt_top.ne).ne
  conv_lhs at hHolder => rw [hI_eq]
  exact (ENNReal.mul_le_mul_iff_left hIs_ne0 hIs_neTop).1 hHolder

private theorem spanning_trunc_sup {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] (F : α → β → ℝ≥0∞)
    (x : α) (y : β) :
    ⨆ n : ℕ, ((spanningSets μ n ×ˢ spanningSets ν n).indicator
      (fun p => min (F p.1 p.2) (n : ℝ≥0∞)) (x, y)) = F x y := by
  classical
  refine le_antisymm (iSup_le fun n => by
    by_cases h : (x, y) ∈ spanningSets μ n ×ˢ spanningSets ν n
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]) ?_
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 (iUnion_spanningSets μ ▸ Set.mem_univ x)
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.1 (iUnion_spanningSets ν ▸ Set.mem_univ y)
  have hiSup_min : F x y ≤ ⨆ k : ℕ, min (F x y) (k : ℝ≥0∞) := by
    rcases eq_or_ne (F x y) ⊤ with htop | hntop
    · rw [htop]; refine le_iSup_iff.2 fun b hb => ?_
      by_contra hlt
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.1 (lt_of_not_ge hlt))
      exact not_le_of_gt hk (by simpa using hb k)
    · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hntop
      exact le_iSup_of_le k (min_eq_left hk.le).ge
  refine hiSup_min.trans (iSup_le fun k => ?_)
  set n := max k (max n₁ n₂)
  have hxn : x ∈ spanningSets μ n := monotone_spanningSets μ
    (le_trans (le_max_left n₁ n₂) (le_max_right k (max n₁ n₂))) hn₁
  have hyn : y ∈ spanningSets ν n := monotone_spanningSets ν
    (le_trans (le_max_right n₁ n₂) (le_max_right k (max n₁ n₂))) hn₂
  refine le_iSup_of_le n ?_
  rw [Set.indicator_of_mem (Set.mk_mem_prod hxn hyn)]
  exact min_le_min_left _ (Nat.cast_le.2 (le_max_left k (max n₁ n₂)))

/-- Measurable case of Minkowski's integral inequality (`1 < r`). -/
private theorem lintegral_rpow_lintegral_le_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [SigmaFinite ν] {r : ℝ} (hr1 : 1 < r) {Fm : α → β → ℝ≥0∞}
    (hFm : Measurable (Function.uncurry Fm)) :
    (∫⁻ y, (∫⁻ x, Fm x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤
      ∫⁻ x, (∫⁻ y, Fm x y ^ r ∂ν) ^ (1 / r) ∂μ := by
  let Fn : ℕ → α → β → ℝ≥0∞ := fun n x y =>
    (spanningSets μ n ×ˢ spanningSets ν n).indicator (fun p => min (Fm p.1 p.2) (n : ℝ≥0∞)) (x, y)
  have hFn_meas (n : ℕ) : Measurable (Function.uncurry (Fn n)) :=
    (hFm.min measurable_const).indicator
      ((measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n))
  have hFn_mono : Monotone Fn := fun m n hmn x y => by
    classical
    by_cases h : (x, y) ∈ spanningSets μ m ×ˢ spanningSets ν m
    · have h' : (x, y) ∈ spanningSets μ n ×ˢ spanningSets ν n :=
        ⟨monotone_spanningSets μ hmn h.1, monotone_spanningSets ν hmn h.2⟩
      simp only [Fn, Set.indicator_of_mem h, Set.indicator_of_mem h']
      exact min_le_min_left _ (Nat.cast_le.2 hmn)
    · simp [Fn, Set.indicator_of_notMem h]
  have hr0 : 0 < r := zero_lt_one.trans hr1
  set RHS := ∫⁻ x, (∫⁻ y, Fm x y ^ r ∂ν) ^ (1 / r) ∂μ
  have h_bd (n : ℕ) : (∫⁻ y, (∫⁻ x, Fn n x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤ RHS := by
    refine (lintegral_rpow_lintegral_le_bounded hr1 (hFn_meas n) (measurableSet_spanningSets μ n)
      (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top μ n)
      (measure_spanningSets_lt_top ν n) (ENNReal.natCast_lt_top n) (fun x y =>
        Set.indicator_le_indicator (min_le_right (Fm x y) (n : ℝ≥0∞)))).trans ?_
    refine lintegral_mono fun x => ENNReal.rpow_le_rpow
      (lintegral_mono fun y => ENNReal.rpow_le_rpow ?_ hr0.le) (by positivity)
    exact (le_iSup (fun k => Fn k x y) n).trans_eq (spanning_trunc_sup μ ν Fm x y)
  have hGn_rpow (y : β) : (∫⁻ x, Fm x y ∂μ) ^ r = ⨆ n, (∫⁻ x, Fn n x y ∂μ) ^ r := by
    have hGn : ∫⁻ x, Fm x y ∂μ = ⨆ n, ∫⁻ x, Fn n x y ∂μ := by
      have hFn_y (n : ℕ) : Measurable (fun x => Fn n x y) :=
        (hFn_meas n).comp (measurable_id.prodMk measurable_const)
      rw [← lintegral_iSup hFn_y (fun m n h x => hFn_mono h x y)]
      exact lintegral_congr fun x => (spanning_trunc_sup μ ν Fm x y).symm
    rw [hGn]
    refine le_antisymm ?_ (iSup_le fun n =>
      ENNReal.rpow_le_rpow (le_iSup (fun k => ∫⁻ x, Fn k x y ∂μ) n) hr0.le)
    have hsup : ⨆ n, ∫⁻ x, Fn n x y ∂μ ≤ (⨆ n, (∫⁻ x, Fn n x y ∂μ) ^ r) ^ (1 / r) :=
      iSup_le fun n => by
        have h := ENNReal.rpow_le_rpow (le_iSup (fun k => (∫⁻ x, Fn k x y ∂μ) ^ r) n)
          (by positivity : 0 ≤ 1 / r)
        rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one] at h
    have h := ENNReal.rpow_le_rpow hsup hr0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at h
  have hI_sup : ∫⁻ y, (∫⁻ x, Fm x y ∂μ) ^ r ∂ν = ⨆ n, ∫⁻ y, (∫⁻ x, Fn n x y ∂μ) ^ r ∂ν := by
    simp_rw [hGn_rpow]
    exact lintegral_iSup (fun n => ((hFn_meas n).lintegral_prod_left).pow_const r)
      fun m n h y => ENNReal.rpow_le_rpow (lintegral_mono fun x => hFn_mono h x y) hr0.le
  rw [hI_sup]
  have hle_rhs : ⨆ n, ∫⁻ y, (∫⁻ x, Fn n x y ∂μ) ^ r ∂ν ≤ RHS ^ r := iSup_le fun n => by
    have h := ENNReal.rpow_le_rpow (h_bd n) hr0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at h
  have h := ENNReal.rpow_le_rpow hle_rhs (by positivity : 0 ≤ 1 / r)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one] at h

/-- **Minkowski's integral inequality** for `ℝ≥0∞`-valued functions: for `1 ≤ r` and `σ`-finite
measures `μ` and `ν`,
`(∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤ ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ`. -/
theorem lintegral_rpow_lintegral_le_lintegral_lintegral_rpow {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [SigmaFinite ν] {r : ℝ} (hr : 1 ≤ r) {F : α → β → ℝ≥0∞}
    (hF : AEMeasurable (Function.uncurry F) (μ.prod ν)) :
    (∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν) ^ (1 / r) ≤
      ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ := by
  rcases hr.eq_or_lt with rfl | hr1
  · rw [one_div, inv_one, ENNReal.rpow_one]
    simp_rw [ENNReal.rpow_one]
    exact ((lintegral_prod_symm (Function.uncurry F) hF).symm.trans
      (lintegral_prod (Function.uncurry F) hF)).le
  have hF_ae : Function.uncurry F =ᵐ[μ.prod ν] hF.mk (Function.uncurry F) := hF.ae_eq_mk
  set Fm : α → β → ℝ≥0∞ := fun x y => hF.mk (Function.uncurry F) (x, y)
  have h_mk := lintegral_rpow_lintegral_le_measurable (μ := μ) (ν := ν) hr1 (Fm := Fm)
    hF.measurable_mk
  have hswap : (fun p : β × α => Function.uncurry F p.swap) =ᵐ[ν.prod μ]
      fun p => hF.mk (Function.uncurry F) p.swap :=
    hF_ae.comp_tendsto
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.tendsto_ae
  have hLHS : ∫⁻ y, (∫⁻ x, F x y ∂μ) ^ r ∂ν = ∫⁻ y, (∫⁻ x, Fm x y ∂μ) ^ r ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    congr 1; exact lintegral_congr_ae hy
  have hRHS : ∫⁻ x, (∫⁻ y, F x y ^ r ∂ν) ^ (1 / r) ∂μ =
      ∫⁻ x, (∫⁻ y, Fm x y ^ r ∂ν) ^ (1 / r) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hF_ae] with x hx
    congr 1; exact lintegral_congr_ae (hx.mono fun y hy => by
      dsimp only [Function.uncurry] at hy; simp [Fm, hy])
  rwa [← hLHS, ← hRHS] at h_mk

/-- Iterated `eLpNorm` commutation inequality for `0 < p ≤ q`:
`(∫⁻ y, eLpNorm (G · y) p μ ^ q ∂ν) ^ (1 / q) ≤ (∫⁻ x, eLpNorm (G x ·) q ν ^ p ∂μ) ^ (1 / p)`. -/
theorem lintegral_eLpNorm_rpow_le_eLpNorm_lintegral {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {G : α → β → E}
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν)) :
    (∫⁻ y, eLpNorm (fun x => G x y) (ENNReal.ofReal p) μ ^ q ∂ν) ^ (1 / q) ≤
      (∫⁻ x, eLpNorm (fun y => G x y) (ENNReal.ofReal q) ν ^ p ∂μ) ^ (1 / p) := by
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have hr : 1 ≤ q / p := (one_le_div hp0).2 hpq
  have hF : AEMeasurable (Function.uncurry fun x y => ‖G x y‖ₑ ^ p) (μ.prod ν) :=
    hG.eNorm.pow_const p
  have hmink := lintegral_rpow_lintegral_le_lintegral_lintegral_rpow (μ := μ) (ν := ν)
    (F := fun x y => ‖G x y‖ₑ ^ p) hr hF
  have hpow := ENNReal.rpow_le_rpow hmink (by positivity : 0 ≤ 1 / p)
  have hL : ((∫⁻ y, (∫⁻ x, ‖G x y‖ₑ ^ p ∂μ) ^ (q / p) ∂ν) ^ (1 / (q / p))) ^ (1 / p) =
      (∫⁻ y, eLpNorm (fun x => G x y) (ENNReal.ofReal p) μ ^ q ∂ν) ^ (1 / q) := by
    rw [← ENNReal.rpow_mul, show 1 / (q / p) * (1 / p) = 1 / q by field_simp]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hG.prodMk_right] with y hy
    dsimp only [Function.uncurry] at hy
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hy, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      show 1 / p * q = q / p by ring]
  have hR : (∫⁻ x, (∫⁻ y, (‖G x y‖ₑ ^ p) ^ (q / p) ∂ν) ^ (1 / (q / p)) ∂μ) ^ (1 / p) =
      (∫⁻ x, eLpNorm (fun y => G x y) (ENNReal.ofReal q) ν ^ p ∂μ) ^ (1 / p) := by
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hG.prodMk_left] with x hx
    dsimp only [Function.uncurry] at hx
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hx, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul]
    simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
    rw [show 1 / (q / p) = 1 / q * p by field_simp]
  rwa [hL, hR] at hpow

private theorem aestronglyMeasurable_kernelOp_snd {α₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₂ : Measure β₂} [SFinite μ₂]
    {K₂ : β₂ → α₂ → ℂ} {f : α₁ × α₂ → ℂ}
    (hK₂ : AEStronglyMeasurable (Function.uncurry K₂) (ν₂.prod μ₂))
    (hf : AEStronglyMeasurable f (μ₁.prod μ₂)) :
    AEStronglyMeasurable (Function.uncurry fun x₁ y₂ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂)
      (μ₁.prod ν₂) := by
  have hq1 : QuasiMeasurePreserving (Prod.map (Prod.snd : α₁ × β₂ → β₂) (id : α₂ → α₂))
      ((μ₁.prod ν₂).prod μ₂) (ν₂.prod μ₂) :=
    Measure.quasiMeasurePreserving_snd.prodMap (QuasiMeasurePreserving.id μ₂)
  have hq2 : QuasiMeasurePreserving (Prod.map (Prod.fst : α₁ × β₂ → α₁) (id : α₂ → α₂))
      ((μ₁.prod ν₂).prod μ₂) (μ₁.prod μ₂) :=
    Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id μ₂)
  have hm : AEStronglyMeasurable
      (fun p : (α₁ × β₂) × α₂ => K₂ p.1.2 p.2 * f (p.1.1, p.2)) ((μ₁.prod ν₂).prod μ₂) :=
    (hK₂.comp_quasiMeasurePreserving hq1).mul (hf.comp_quasiMeasurePreserving hq2)
  exact hm.integral_prod_right'

private theorem aestronglyMeasurable_kernelOp_prod {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite μ₁] [SFinite μ₂]
    {K₁ : β₁ → α₁ → ℂ} {K₂ : β₂ → α₂ → ℂ} {f : α₁ × α₂ → ℂ}
    (hK₁ : AEStronglyMeasurable (Function.uncurry K₁) (ν₁.prod μ₁))
    (hK₂ : AEStronglyMeasurable (Function.uncurry K₂) (ν₂.prod μ₂))
    (hf : AEStronglyMeasurable f (μ₁.prod μ₂)) :
    AEStronglyMeasurable
      (kernelOp (μ₁.prod μ₂) (fun (y : β₁ × β₂) (x : α₁ × α₂) => K₁ y.1 x.1 * K₂ y.2 x.2) f)
      (ν₁.prod ν₂) := by
  have hq1 : QuasiMeasurePreserving
      (Prod.map (Prod.fst : β₁ × β₂ → β₁) (Prod.fst : α₁ × α₂ → α₁))
      ((ν₁.prod ν₂).prod (μ₁.prod μ₂)) (ν₁.prod μ₁) :=
    Measure.quasiMeasurePreserving_fst.prodMap Measure.quasiMeasurePreserving_fst
  have hq2 : QuasiMeasurePreserving
      (Prod.map (Prod.snd : β₁ × β₂ → β₂) (Prod.snd : α₁ × α₂ → α₂))
      ((ν₁.prod ν₂).prod (μ₁.prod μ₂)) (ν₂.prod μ₂) :=
    Measure.quasiMeasurePreserving_snd.prodMap Measure.quasiMeasurePreserving_snd
  have hm : AEStronglyMeasurable
      (fun p : (β₁ × β₂) × (α₁ × α₂) => (K₁ p.1.1 p.2.1 * K₂ p.1.2 p.2.2) * f p.2)
      ((ν₁.prod ν₂).prod (μ₁.prod μ₂)) :=
    ((hK₁.comp_quasiMeasurePreserving hq1).mul
      (hK₂.comp_quasiMeasurePreserving hq2)).mul (hf.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  exact hm.integral_prod_right'

private theorem eLpNorm_kernelOp_prod_eq_lintegral {β₁ β₂ : Type*}
    [MeasurableSpace β₁] [MeasurableSpace β₂] {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SigmaFinite ν₁] [SigmaFinite ν₂] {q : ℝ} (hq0 : 0 < q) {Tprod : β₁ × β₂ → ℂ}
    (hTprod_meas : AEStronglyMeasurable Tprod (ν₁.prod ν₂)) :
    eLpNorm Tprod (ENNReal.ofReal q) (ν₁.prod ν₂) =
      (∫⁻ y₂, eLpNorm (fun y₁ => Tprod (y₁, y₂)) (ENNReal.ofReal q) ν₁ ^ q ∂ν₂) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
    ENNReal.ofReal_ne_top hTprod_meas, ENNReal.toReal_ofReal hq0.le]
  congr 1
  rw [lintegral_prod_symm _ (hTprod_meas.eNorm.pow_const q)]
  refine lintegral_congr_ae ?_
  filter_upwards [hTprod_meas.prodMk_right] with y₂ hy₂
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
    ENNReal.ofReal_ne_top hy₂, ENNReal.toReal_ofReal hq0.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

private theorem eLpNorm_kernelOp_prod_left_le {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂]
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (C₁ : ℝ≥0∞)
    {K₁ : β₁ → α₁ → ℂ} {K₂ : β₂ → α₂ → ℂ}
    (hK₁ : AEStronglyMeasurable (Function.uncurry K₁) (ν₁.prod μ₁))
    (hK₂ : AEStronglyMeasurable (Function.uncurry K₂) (ν₂.prod μ₂))
    (hT₁ : ∀ g₁ : α₁ → ℂ, Integrable g₁ μ₁ →
      eLpNorm (kernelOp μ₁ K₁ g₁) (ENNReal.ofReal q) ν₁ ≤ C₁ * eLpNorm g₁ (ENNReal.ofReal p) μ₁)
    {f : α₁ × α₂ → ℂ} (hf : AEStronglyMeasurable f (μ₁.prod μ₂))
    (hFubini : ∀ᵐ (y : β₁ × β₂) ∂(ν₁.prod ν₂),
      Integrable (fun x => (K₁ y.1 x.1 * K₂ y.2 x.2) * f x) (μ₁.prod μ₂))
    (hInt₁ : ∀ᵐ y₂ ∂ν₂,
      Integrable (fun x₁ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂) μ₁) :
    eLpNorm (kernelOp (μ₁.prod μ₂)
        (fun (y : β₁ × β₂) (x : α₁ × α₂) => K₁ y.1 x.1 * K₂ y.2 x.2) f)
        (ENNReal.ofReal q) (ν₁.prod ν₂) ≤
      C₁ * (∫⁻ y₂, eLpNorm (fun x₁ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂)
        (ENNReal.ofReal p) μ₁ ^ q ∂ν₂) ^ (1 / q) := by
  let Tprod : β₁ × β₂ → ℂ :=
    kernelOp (μ₁.prod μ₂) (fun (y : β₁ × β₂) (x : α₁ × α₂) => K₁ y.1 x.1 * K₂ y.2 x.2) f
  let H : α₁ → β₂ → ℂ := fun x₁ y₂ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂
  have hTprod_meas := aestronglyMeasurable_kernelOp_prod hK₁ hK₂ hf
  have hH_meas := aestronglyMeasurable_kernelOp_snd hK₂ hf
  have hswap : ∀ᵐ p : β₂ × β₁ ∂(ν₂.prod ν₁),
      Integrable (fun x => (K₁ p.2 x.1 * K₂ p.1 x.2) * f x) (μ₁.prod μ₂) :=
    (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁)).quasiMeasurePreserving.tendsto_ae hFubini
  have hFub_ae : ∀ᵐ y₂ ∂ν₂, ∀ᵐ y₁ ∂ν₁, Tprod (y₁, y₂) = kernelOp μ₁ K₁ (fun x₁ => H x₁ y₂) y₁ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y₂ hy₂
    filter_upwards [hy₂] with y₁ hy₁
    dsimp only [Tprod, H, kernelOp]
    rw [integral_prod _ hy₁]
    congr 1; ext x₁
    rw [← integral_const_mul]
    congr 1; ext x₂; ring
  have hHp_ae : (fun y₂ => eLpNorm (fun x₁ => H x₁ y₂) (ENNReal.ofReal p) μ₁ ^ q) =ᵐ[ν₂]
      fun y₂ => (∫⁻ x₁, ‖H x₁ y₂‖ₑ ^ p ∂μ₁) ^ (q / p) := by
    filter_upwards [hH_meas.prodMk_right] with y₂ hy₂
    dsimp only [Function.uncurry] at hy₂
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hy₂, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      show 1 / p * q = q / p by ring]
  have hHp_meas :
      AEMeasurable (fun y₂ => eLpNorm (fun x₁ => H x₁ y₂) (ENNReal.ofReal p) μ₁ ^ q) ν₂ :=
    ((hH_meas.eNorm.pow_const p).lintegral_prod_left.pow_const (q / p)).congr hHp_ae.symm
  rw [eLpNorm_kernelOp_prod_eq_lintegral hq0 hTprod_meas]
  calc (∫⁻ y₂, eLpNorm (fun y₁ => Tprod (y₁, y₂)) (ENNReal.ofReal q) ν₁ ^ q ∂ν₂) ^ (1 / q)
      ≤ (∫⁻ y₂, C₁ ^ q * eLpNorm (fun x₁ => H x₁ y₂) (ENNReal.ofReal p) μ₁ ^ q ∂ν₂) ^ (1 / q) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
        filter_upwards [hFub_ae, hInt₁] with y₂ hy₂ hiy₂
        rw [eLpNorm_congr_ae hy₂, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        exact ENNReal.rpow_le_rpow (hT₁ _ hiy₂) hq0.le
    _ = C₁ * (∫⁻ y₂, eLpNorm (fun x₁ => H x₁ y₂) (ENNReal.ofReal p) μ₁ ^ q ∂ν₂) ^ (1 / q) := by
        rw [lintegral_const_mul'' (C₁ ^ q) hHp_meas, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

private theorem eLpNorm_kernelOp_prod_right_le {α₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₂ : Measure β₂} [SigmaFinite μ₂]
    {p q : ℝ} (hp0 : 0 < p) (C₂ : ℝ≥0∞) {K₂ : β₂ → α₂ → ℂ}
    (hT₂ : ∀ g₂ : α₂ → ℂ, Integrable g₂ μ₂ →
      eLpNorm (kernelOp μ₂ K₂ g₂) (ENNReal.ofReal q) ν₂ ≤ C₂ * eLpNorm g₂ (ENNReal.ofReal p) μ₂)
    {f : α₁ × α₂ → ℂ} (hf : AEStronglyMeasurable f (μ₁.prod μ₂))
    (hInt₂ : ∀ᵐ x₁ ∂μ₁, Integrable (fun x₂ => f (x₁, x₂)) μ₂) :
    (∫⁻ x₁, eLpNorm (fun y₂ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂)
        (ENNReal.ofReal q) ν₂ ^ p ∂μ₁) ^ (1 / p) ≤
      C₂ * eLpNorm f (ENNReal.ofReal p) (μ₁.prod μ₂) := by
  have hfp_ae : (fun x₁ => eLpNorm (fun x₂ => f (x₁, x₂)) (ENNReal.ofReal p) μ₂ ^ p) =ᵐ[μ₁]
      fun x₁ => ∫⁻ x₂, ‖f (x₁, x₂)‖ₑ ^ p ∂μ₂ := by
    filter_upwards [hf.prodMk_left] with x₁ hx₁
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hx₁, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hfp_meas :
      AEMeasurable (fun x₁ => eLpNorm (fun x₂ => f (x₁, x₂)) (ENNReal.ofReal p) μ₂ ^ p) μ₁ :=
    ((hf.eNorm.pow_const p).lintegral_prod_right).congr hfp_ae.symm
  calc (∫⁻ x₁, eLpNorm (fun y₂ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂)
          (ENNReal.ofReal q) ν₂ ^ p ∂μ₁) ^ (1 / p)
      ≤ (∫⁻ x₁, C₂ ^ p * eLpNorm (fun x₂ => f (x₁, x₂))
          (ENNReal.ofReal p) μ₂ ^ p ∂μ₁) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
        filter_upwards [hInt₂] with x₁ hx₁
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        exact ENNReal.rpow_le_rpow (hT₂ _ hx₁) hp0.le
    _ = C₂ * (∫⁻ x₁, eLpNorm (fun x₂ => f (x₁, x₂)) (ENNReal.ofReal p) μ₂ ^ p ∂μ₁) ^ (1 / p) := by
        rw [lintegral_const_mul'' (C₂ ^ p) hfp_meas, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ = C₂ * eLpNorm f (ENNReal.ofReal p) (μ₁.prod μ₂) := by
        congr 1
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp0.le]
        congr 1
        rw [lintegral_congr_ae hfp_ae]
        exact (lintegral_prod _ (hf.eNorm.pow_const p)).symm

/-- **Product operator tensorization** ([Beckner1975], Lemma 2, p. 639): if integral kernel
operators with kernels `K₁` and `K₂` have `L^p → L^q` bounds `C₁` and `C₂` with `0 < p ≤ q`,
then their product kernel operator `(y₁, y₂) ↦ ∫ (x₁, x₂), K₁ y₁ x₁ * K₂ y₂ x₂ * f (x₁, x₂)`
maps `L^p(μ₁.prod μ₂)` to `L^q(ν₁.prod ν₂)` with norm at most `C₁ * C₂`. -/
theorem eLpNorm_kernelOp_prod_le {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {C₁ C₂ : ℝ≥0∞}
    {K₁ : β₁ → α₁ → ℂ} {K₂ : β₂ → α₂ → ℂ}
    (hK₁ : AEStronglyMeasurable (Function.uncurry K₁) (ν₁.prod μ₁))
    (hK₂ : AEStronglyMeasurable (Function.uncurry K₂) (ν₂.prod μ₂))
    (hT₁ : ∀ g₁ : α₁ → ℂ, Integrable g₁ μ₁ →
      eLpNorm (kernelOp μ₁ K₁ g₁) (ENNReal.ofReal q) ν₁ ≤ C₁ * eLpNorm g₁ (ENNReal.ofReal p) μ₁)
    (hT₂ : ∀ g₂ : α₂ → ℂ, Integrable g₂ μ₂ →
      eLpNorm (kernelOp μ₂ K₂ g₂) (ENNReal.ofReal q) ν₂ ≤ C₂ * eLpNorm g₂ (ENNReal.ofReal p) μ₂)
    {f : α₁ × α₂ → ℂ} (hf : AEStronglyMeasurable f (μ₁.prod μ₂))
    (hFubini : ∀ᵐ (y : β₁ × β₂) ∂(ν₁.prod ν₂),
      Integrable (fun x => (K₁ y.1 x.1 * K₂ y.2 x.2) * f x) (μ₁.prod μ₂))
    (hInt₁ : ∀ᵐ y₂ ∂ν₂,
      Integrable (fun x₁ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂) μ₁)
    (hInt₂ : ∀ᵐ x₁ ∂μ₁, Integrable (fun x₂ => f (x₁, x₂)) μ₂) :
    eLpNorm (kernelOp (μ₁.prod μ₂) (fun y x => K₁ y.1 x.1 * K₂ y.2 x.2) f)
        (ENNReal.ofReal q) (ν₁.prod ν₂) ≤
      (C₁ * C₂) * eLpNorm f (ENNReal.ofReal p) (μ₁.prod μ₂) := by
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have h1 := eLpNorm_kernelOp_prod_left_le hp0 hq0 C₁ hK₁ hK₂ hT₁ hf hFubini hInt₁
  have h2 := lintegral_eLpNorm_rpow_le_eLpNorm_lintegral hp0 hpq
    (aestronglyMeasurable_kernelOp_snd hK₂ hf)
  have h3 := eLpNorm_kernelOp_prod_right_le hp0 C₂ hT₂ hf hInt₂
  calc eLpNorm (kernelOp (μ₁.prod μ₂) (fun y x => K₁ y.1 x.1 * K₂ y.2 x.2) f)
        (ENNReal.ofReal q) (ν₁.prod ν₂)
      ≤ C₁ * (∫⁻ y₂, eLpNorm (fun x₁ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂)
          (ENNReal.ofReal p) μ₁ ^ q ∂ν₂) ^ (1 / q) := h1
    _ ≤ C₁ * (∫⁻ x₁, eLpNorm (fun y₂ => kernelOp μ₂ K₂ (fun x₂ => f (x₁, x₂)) y₂)
          (ENNReal.ofReal q) ν₂ ^ p ∂μ₁) ^ (1 / p) := by gcongr
    _ ≤ C₁ * (C₂ * eLpNorm f (ENNReal.ofReal p) (μ₁.prod μ₂)) := by gcongr
    _ = (C₁ * C₂) * eLpNorm f (ENNReal.ofReal p) (μ₁.prod μ₂) := by rw [mul_assoc]

end Tensorization

end Cslib.ForMathlib.Analysis.Fourier
