/-
Copyright (c) 2026 PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PrimeNumberTheoremAnd contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.DiffContOnCl

import Mathlib.Analysis.Complex.AbsMax

/-!
# Maximum-modulus bounds on closed balls

This module specializes the complex maximum modulus principle to a closed ball controlled by a
uniform norm bound on the bounding sphere.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.AbsMax`, which carries no per-file copyright
header upstream). Compared with upstream, the domain is generalized from `ℂ` to any nontrivial
complex normed space `E`, the center `c : E` is arbitrary, `Differentiable ℂ f` is weakened to
`DiffContOnCl ℂ f (Metric.ball c r)`, `0 < r` is dropped, and the conclusion covers all of
`Metric.closedBall c r`.

## Main results

* `Cslib.ForMathlib.Complex.norm_le_of_mem_closedBall_of_forall_sphere_norm_le`: if `f : E → F` is
  complex differentiable on `Metric.ball c r`, continuous on its closure, and satisfies
  `‖f u‖ ≤ C` on `Metric.sphere c r`, then `‖f z‖ ≤ C` for every `z ∈ Metric.closedBall c r`.
-/

public section

open Metric

namespace Cslib.ForMathlib.Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- If `f : E → F` is complex differentiable on `Metric.ball c r`, continuous on its closure, and
bounded by `C` on `Metric.sphere c r`, then `‖f z‖ ≤ C` for every `z ∈ Metric.closedBall c r`. -/
theorem norm_le_of_mem_closedBall_of_forall_sphere_norm_le {f : E → F} {c z : E} {r C : ℝ}
    (hd : DiffContOnCl ℂ f (ball c r)) (hz : z ∈ closedBall c r)
    (hsphere : ∀ u ∈ sphere c r, ‖f u‖ ≤ C) : ‖f z‖ ≤ C := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact hsphere z (by simpa using hz)
  · exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
      (fun u hu => hsphere u (frontier_ball_subset_sphere hu)) (closure_ball c hr ▸ hz)

private example : ‖((1 / 2 : ℂ))‖ ≤ (1 : ℝ) :=
  norm_le_of_mem_closedBall_of_forall_sphere_norm_le (f := id) (c := (0 : ℂ)) (r := 1)
    differentiable_id.diffContOnCl (by
      simp
      norm_num) (fun u hu => by simpa using hu.le)

private example : ‖((0 : ℂ))‖ ≤ (0 : ℝ) :=
  norm_le_of_mem_closedBall_of_forall_sphere_norm_le (f := id) (c := (0 : ℂ)) (r := 0)
    differentiable_id.diffContOnCl (by simp) (fun u hu => by simpa using hu)

end Cslib.ForMathlib.Complex
