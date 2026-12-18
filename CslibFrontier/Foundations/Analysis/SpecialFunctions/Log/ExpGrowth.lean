/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential bounds from logarithmic growth

Pointwise comparisons between `Real.log (1 + ‖f x‖)`, `‖f x‖`, and `Real.exp (C * r(x) ^ τ)` for
`r(x) ≥ 1`, together with a real-floor midpoint lemma used to preserve Weierstrass genus `⌊ρ⌋`.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.ExpGrowth`). Compared with upstream,
`log_growth_of_norm_le_exp_mul_rpow` drops the hypothesis `0 < C`,
`exists_norm_le_exp_mul_pow_of_rpow_bound` weakens `τ < n` to `τ ≤ n`,
`sq_le_exp_const_mul_rpow` tightens the constant to `2 / b` for all `0 ≤ r` via
`Real.log_le_rpow_div`, `exp_mul_rpow_le_exp_mul_rpow_of_le_mul` drops the derivable `0 ≤ y`,
`log_nonneg_mul_inv_norm_of_norm_le` works in any `SeminormedAddCommGroup`, and
`log_norm_le_of_log_one_add_growth_on_sphere` is stated on arbitrary seminormed groups and radii
`R : ℝ`.

## Main results

* `Cslib.ForMathlib.Real.log_norm_le_log_one_add_norm`,
  `Cslib.ForMathlib.Real.log_nonneg_mul_inv_norm_of_norm_le`,
  `Cslib.ForMathlib.Real.log_two_le_log_two_mul_mul_inv_norm_of_norm_le`: norm/log comparisons.
* `Cslib.ForMathlib.Real.norm_le_exp_mul_rpow_of_exponent_le`,
  `Cslib.ForMathlib.Real.norm_le_exp_mul_rpow_of_log_growth`,
  `Cslib.ForMathlib.Real.log_growth_of_norm_le_exp_mul_rpow`,
  `Cslib.ForMathlib.Real.exists_norm_le_exp_mul_pow_of_rpow_bound`: conversions between
  logarithmic and exponential radial-power growth bounds.
* `Cslib.ForMathlib.Real.sq_le_exp_const_mul_rpow`: absorbs `r ^ 2` into `exp ((2 / b) * r ^ b)`.
* `Cslib.ForMathlib.Real.one_add_le_three_mul_one_add_of_le_two_mul_max`,
  `Cslib.ForMathlib.Real.exp_mul_rpow_le_exp_mul_rpow_of_le_mul`: radius-scaling comparisons.
* `Cslib.ForMathlib.Real.exists_between_self_and_floor_add_one_same_floor`: genus-preserving
  midpoint exponent between `ρ` and `⌊ρ⌋₊ + 1`.
* `Cslib.ForMathlib.Real.log_norm_le_of_log_one_add_growth_on_sphere`: sphere log-growth bound.
-/

public section

open Metric Real

namespace Cslib.ForMathlib.Real

variable {α E G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]

/-- For every `w : E`, `Real.log ‖w‖ ≤ Real.log (1 + ‖w‖)`. When `‖w‖ = 0`, both sides equal `0`
under Mathlib's `Real.log 0 = 0` convention. -/
theorem log_norm_le_log_one_add_norm (w : E) : log ‖w‖ ≤ log (1 + ‖w‖) := by
  by_cases h0 : ‖w‖ = 0
  · simp [h0]
  · exact log_le_log ((norm_nonneg w).lt_of_ne' h0) (by linarith)

/-- If `‖z‖ ≤ r`, then `0 ≤ Real.log (r * ‖z‖⁻¹)`. When `‖z‖ = 0`, the left and right sides both
equal `0` under Mathlib's `0⁻¹ = 0` and `Real.log 0 = 0` conventions. -/
theorem log_nonneg_mul_inv_norm_of_norm_le {z : E} {r : ℝ} (hz : ‖z‖ ≤ r) :
    0 ≤ log (r * ‖z‖⁻¹) := by
  by_cases h0 : ‖z‖ = 0
  · simp [h0]
  · rw [← div_eq_mul_inv]
    exact log_nonneg ((one_le_div ((norm_nonneg z).lt_of_ne' h0)).2 hz)

/-- If `z ≠ 0` and `‖z‖ ≤ R`, then `Real.log 2 ≤ Real.log ((2 * R) * ‖z‖⁻¹)`. -/
theorem log_two_le_log_two_mul_mul_inv_norm_of_norm_le {F : Type*} [NormedAddCommGroup F]
    {z : F} {R : ℝ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ R) :
    log 2 ≤ log ((2 * R) * ‖z‖⁻¹) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine log_le_log two_pos ?_
  rw [mul_assoc, ← div_eq_mul_inv]
  linarith [(one_le_div hzpos).2 hz]

/-- An exponential bound with exponent `ρ` weakens to any larger exponent on bases at least `1`. -/
theorem norm_le_exp_mul_rpow_of_exponent_le
    {f : α → E} {r : α → ℝ} {C ρ τ : ℝ} (hC : 0 ≤ C) (hr : ∀ x, 1 ≤ r x) (hρτ : ρ ≤ τ)
    (hbound : ∀ x, ‖f x‖ ≤ exp (C * r x ^ ρ)) (x : α) :
    ‖f x‖ ≤ exp (C * r x ^ τ) :=
  (hbound x).trans <| exp_le_exp.2 <|
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (hr x) hρτ) hC

/-- A logarithmic growth bound yields an exponential norm bound after weakening the exponent. -/
theorem norm_le_exp_mul_rpow_of_log_growth
    {f : α → E} {r : α → ℝ} {C ρ τ : ℝ} (hC : 0 ≤ C) (hr : ∀ x, 1 ≤ r x) (hρτ : ρ ≤ τ)
    (hlog : ∀ x, log (1 + ‖f x‖) ≤ C * r x ^ ρ) :
    ∀ x, ‖f x‖ ≤ exp (C * r x ^ τ) :=
  norm_le_exp_mul_rpow_of_exponent_le hC hr hρτ fun x => le_exp_of_log_one_add_le (hlog x)

/-- Convert a pointwise exponential norm bound into a logarithmic growth bound with a positive
constant (valid for any `C : ℝ`, including `C ≤ 0`). -/
theorem log_growth_of_norm_le_exp_mul_rpow
    {f : α → E} {r : α → ℝ} {C τ : ℝ} (hτ : 0 ≤ τ)
    (hr : ∀ x, 1 ≤ r x) (hbound : ∀ x, ‖f x‖ ≤ exp (C * r x ^ τ)) :
    ∃ C' > 0, ∀ x, log (1 + ‖f x‖) ≤ C' * r x ^ τ := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨max C 0 + log 2, by positivity, fun x => ?_⟩
  have hpow : 1 ≤ r x ^ τ := one_le_rpow (hr x) hτ
  have hle : ‖f x‖ ≤ exp (max C 0 * r x ^ τ) :=
    (hbound x).trans <| exp_le_exp.2 <| mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  have hlog := log_one_add_le_add_log_two_of_le_exp (by linarith [norm_nonneg (f x)])
    (by positivity) hle
  nlinarith

/-- A pointwise exponential bound with real exponent `τ ≤ n` weakens to natural exponent `n`. -/
theorem exists_norm_le_exp_mul_pow_of_rpow_bound
    {f : α → E} {r : α → ℝ} {τ : ℝ} {n : ℕ} (hr : ∀ x, 1 ≤ r x) (hτn : τ ≤ (n : ℝ))
    (hbound : ∃ C > 0, ∀ x, ‖f x‖ ≤ exp (C * r x ^ τ)) :
    ∃ C > 0, ∀ x, ‖f x‖ ≤ exp (C * r x ^ n) := by
  obtain ⟨C, hCpos, hC⟩ := hbound
  refine ⟨C, hCpos, fun x => ?_⟩
  simpa only [rpow_natCast] using norm_le_exp_mul_rpow_of_exponent_le hCpos.le hr hτn hC x

/-- A quadratic factor `r ^ 2` (`0 ≤ r`) is absorbed by `Real.exp ((2 / b) * r ^ b)` for any
`0 < b`. -/
theorem sq_le_exp_const_mul_rpow {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    r ^ 2 ≤ exp ((2 / b) * r ^ b) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [(exp_pos _).le]
  rw [← log_le_iff_le_exp (sq_pos_of_pos hrpos), log_pow]
  have h := mul_le_mul_of_nonneg_left (log_le_rpow_div hr hb) (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [Nat.cast_ofNat, div_mul_eq_mul_div, mul_div_assoc] using h

/-- If `0 ≤ x` and `r ≤ 2 * max x 1`, then `1 + r ≤ 3 * (1 + x)`. -/
theorem one_add_le_three_mul_one_add_of_le_two_mul_max {x r : ℝ} (hx : 0 ≤ x)
    (hr : r ≤ 2 * max x 1) : 1 + r ≤ 3 * (1 + x) := by
  linarith [max_le (show x ≤ 1 + x by linarith) (show (1 : ℝ) ≤ 1 + x by linarith)]

/-- A multiplicative radius comparison gives the corresponding exponential `rpow` comparison. -/
theorem exp_mul_rpow_le_exp_mul_rpow_of_le_mul
    {A B x y τ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hτ : 0 ≤ τ) (hxy : x ≤ B * y) :
    exp (A * x ^ τ) ≤ exp ((A * B ^ τ) * y ^ τ) := by
  refine exp_le_exp.2 ?_
  rcases hB.eq_or_lt with rfl | hBpos
  · have hx0 : x = 0 := le_antisymm (by simpa using hxy) hx
    subst hx0
    rcases hτ.eq_or_lt with rfl | hτpos
    · simp
    · simp [zero_rpow hτpos.ne']
  · have hy : 0 ≤ y := nonneg_of_mul_nonneg_right (hx.trans hxy) hBpos
    rw [mul_assoc, ← mul_rpow hB hy]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hx hxy hτ) hA

/-- The midpoint between `ρ` and `⌊ρ⌋₊ + 1` has the same natural floor as `ρ`. -/
theorem exists_between_self_and_floor_add_one_same_floor {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ τ : ℝ, ρ < τ ∧ τ < (Nat.floor ρ + 1 : ℝ) ∧ 0 ≤ τ ∧ Nat.floor τ = Nat.floor ρ := by
  set τ : ℝ := (ρ + (Nat.floor ρ + 1 : ℝ)) / 2
  have hm : ρ < (Nat.floor ρ : ℝ) + 1 := Nat.lt_floor_add_one ρ
  have hτ : ρ < τ := by
    dsimp [τ]
    linarith
  have hτ_lt : τ < (Nat.floor ρ : ℝ) + 1 := by
    dsimp [τ]
    linarith
  exact ⟨τ, hτ, hτ_lt, hρ.trans hτ.le,
    (Nat.floor_eq_iff (hρ.trans hτ.le)).2 ⟨(Nat.floor_le hρ).trans hτ.le, hτ_lt⟩⟩

/-- On the sphere of radius `R`, a `Real.log (1 + ‖f ·‖)` growth bound controls `Real.log ‖f ·‖`.
At points with `‖f z‖ = 0`, this uses Mathlib's `Real.log 0 = 0` convention. -/
theorem log_norm_le_of_log_one_add_growth_on_sphere {f : G → E} {C ρ R : ℝ}
    (hC : ∀ z : G, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {z : G}
    (hz : z ∈ sphere (0 : G) R) : log ‖f z‖ ≤ C * (1 + R) ^ ρ := by
  rw [mem_sphere_zero_iff_norm] at hz
  simpa only [hz] using (log_norm_le_log_one_add_norm (f z)).trans (hC z)

private example : (3 : ℝ) ^ 2 ≤ exp ((2 / (1 / 2 : ℝ)) * (3 : ℝ) ^ (1 / 2 : ℝ)) :=
  sq_le_exp_const_mul_rpow (by norm_num) (by norm_num)

private example : ∃ C' > 0, ∀ x : ℝ, log (1 + ‖(0 : ℝ)‖) ≤ C' * (1 + |x|) ^ (1 : ℝ) :=
  log_growth_of_norm_le_exp_mul_rpow zero_le_one (fun x => by linarith [abs_nonneg x])
    (fun _ => by simp [(exp_pos _).le]) (C := -1)

end Cslib.ForMathlib.Real
