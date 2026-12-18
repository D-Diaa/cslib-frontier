/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary real exponential estimates

Small real exponential inequalities used to absorb linear and product factors into finite-order
growth bounds.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Exp`). In `two_mul_le_exp_two_mul_sq`, the
redundant hypothesis `1 ≤ A` is dropped because `2 * A ≤ 1 + 2 * A ^ 2 ≤ exp (2 * A ^ 2)` holds for
all `A : ℝ`.

## Main results

* `Cslib.ForMathlib.Real.le_exp_self`: `x ≤ Real.exp x` for every `x : ℝ`.
* `Cslib.ForMathlib.Real.mul_four_le_exp_add`: combines four exponential majorants into a single
  exponential of their sum.
* `Cslib.ForMathlib.Real.two_mul_le_exp_two_mul_sq`: `x * 2 ≤ Real.exp (2 * (A * A))` whenever
  `x ≤ A`.
-/

public section

open Real

namespace Cslib.ForMathlib.Real

/-- The elementary inequality `x ≤ Real.exp x`. -/
theorem le_exp_self (x : ℝ) : x ≤ exp x := by
  linarith [add_one_le_exp x]

/-- Combine four elementary exponential majorants. -/
theorem mul_four_le_exp_add {a b c d A B C D : ℝ}
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (ha : a ≤ exp A) (hb : b ≤ exp B) (hc : c ≤ exp C) (hd : d ≤ exp D) :
    a * b * c * d ≤ exp (A + B + C + D) := by
  have hab : a * b ≤ exp A * exp B := mul_le_mul ha hb hb0 (exp_pos A).le
  have habc : a * b * c ≤ exp A * exp B * exp C := mul_le_mul hab hc hc0 (by positivity)
  calc a * b * c * d
      ≤ exp A * exp B * exp C * exp D := mul_le_mul habc hd hd0 (by positivity)
    _ = exp (A + B + C + D) := by rw [← exp_add, ← exp_add, ← exp_add]

/-- Whenever `x ≤ A`, the linear factor `x * 2` is bounded by `Real.exp (2 * (A * A))`. -/
theorem two_mul_le_exp_two_mul_sq {x A : ℝ} (hx : x ≤ A) :
    x * 2 ≤ exp (2 * (A * A)) := by
  nlinarith [sq_nonneg (A - 1), add_one_le_exp (2 * (A * A))]

private example : (1 / 2 : ℝ) * 2 ≤ exp (2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ))) :=
  two_mul_le_exp_two_mul_sq le_rfl

private example : (1 : ℝ) * 1 * 1 * 1 ≤ exp (0 + 0 + 0 + 0) :=
  mul_four_le_exp_add zero_le_one zero_le_one zero_le_one
    (by simp) (by simp) (by simp) (by simp)

end Cslib.ForMathlib.Real
