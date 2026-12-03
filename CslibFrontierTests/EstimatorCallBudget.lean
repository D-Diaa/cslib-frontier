/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallBudget

/-! # Boundary examples for estimator stack payment -/

namespace CslibFrontierTests.EstimatorCallBudget

open Matrix.HierarchyParams.H4RankEnvironment

private def caller : RowCallLevel 4 := ⟨8, ⟨2, by decide⟩, 3⟩
private def previous : RowCallLevel 4 := ⟨8, ⟨0, by decide⟩, 0⟩

-- A jump over a group pays for the saved frame even when its evaluation tier resets.
example : 5 + 1 + 3 * previous.rank ≤ 3 * caller.rank :=
  RowCallLevel.frame_add_need_le
    (RowCallLevel.slack_add_rank_le (caller := caller) (callee := previous)
      (.inl ⟨rfl, .inr (by decide)⟩)) (by decide)

-- A smaller table can have budget zero and still has one group at slack one.
example :
    let first : RowCallLevel 4 := ⟨1, ⟨0, by decide⟩, 3⟩
    let zero : RowCallLevel 4 := ⟨0, ⟨0, by decide⟩, 0⟩
    first.slack = 1 ∧ zero.slack = 1 ∧ first.slack + zero.rank ≤ first.rank := by
  refine ⟨rfl, rfl, RowCallLevel.slack_add_rank_le (.inr ?_)⟩
  decide

end CslibFrontierTests.EstimatorCallBudget
