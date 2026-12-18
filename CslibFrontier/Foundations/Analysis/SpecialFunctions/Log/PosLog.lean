/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic-to-exponential conversion estimates

Elementary inequalities converting between `Real.log (1 + y)` bounds and exponential upper bounds.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.PosLog`), weakening the domain
hypothesis of `log_one_add_le_add_log_two_of_le_exp` from `0 ≤ y` to `-1 < y` and dropping the
redundant nonnegativity hypothesis from `le_exp_of_log_one_add_le`.

## Main results

* `Cslib.ForMathlib.Real.log_one_add_exp_le_add_log_two`: `log (1 + exp x) ≤ x + log 2` for
  `0 ≤ x`.
* `Cslib.ForMathlib.Real.log_one_add_le_add_log_two_of_le_exp`: `log (1 + y) ≤ x + log 2` for
  `-1 < y ≤ exp x` and `0 ≤ x`.
* `Cslib.ForMathlib.Real.le_exp_of_log_one_add_le`: `log (1 + y) ≤ x` implies `y ≤ exp x`.
-/

public section

open Real

namespace Cslib.ForMathlib.Real

/-- For `0 ≤ x`, `Real.log (1 + Real.exp x) ≤ x + Real.log 2`. -/
theorem log_one_add_exp_le_add_log_two {x : ℝ} (hx : 0 ≤ x) :
    log (1 + exp x) ≤ x + log 2 := by
  have hexp : (1 : ℝ) ≤ exp x := one_le_exp hx
  calc log (1 + exp x)
      ≤ log (2 * exp x) := log_le_log (by positivity) (by linarith)
    _ = x + log 2 := by
        rw [log_mul two_ne_zero (exp_pos x).ne', log_exp, add_comm]

/-- If `-1 < y`, `0 ≤ x`, and `y ≤ Real.exp x`, then `Real.log (1 + y) ≤ x + Real.log 2`. -/
theorem log_one_add_le_add_log_two_of_le_exp {x y : ℝ} (hy : -1 < y) (hx : 0 ≤ x)
    (hxy : y ≤ exp x) : log (1 + y) ≤ x + log 2 :=
  (log_le_log (by linarith) (by linarith)).trans (log_one_add_exp_le_add_log_two hx)

/-- A bound `Real.log (1 + y) ≤ x` implies `y ≤ Real.exp x`. For `y ≤ -1`, the conclusion already
holds from `0 < Real.exp x` without relying on the `Real.log 0 = 0` convention. -/
theorem le_exp_of_log_one_add_le {x y : ℝ} (hxy : log (1 + y) ≤ x) : y ≤ exp x := by
  rcases lt_or_ge 0 (1 + y) with hpos | hnonpos
  · linarith [(log_le_iff_le_exp hpos).1 hxy]
  · linarith [exp_pos x]

private example : log (1 + exp 0) ≤ 0 + log 2 :=
  log_one_add_exp_le_add_log_two le_rfl

private example : (-2 : ℝ) ≤ exp 0 :=
  le_exp_of_log_one_add_le (by norm_num)

end Cslib.ForMathlib.Real
