/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal

/-! # Clamped row replay at the first producing group -/

open Matrix.HierarchyParams.H4RankEnvironment
open ForwardTerminal ForwardTerminal.ContributionStack Cslib.LogSpaceEstimation

-- At group zero the current entry replaces the ordinal and the current default keeps
-- the row. The preceding-group route has no row at that boundary.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .bin, false⟩
    let env : EnvData 3 := fun _ => (fun _ => 0, fun _ => 0)
    let row : Row 3 := ⟨task, env, ⟨7, 0, 2⟩⟩
    let owner : Context 3 := ⟨11, 0, some row⟩
    let params : EstimatorParams := ⟨1, 1, 0, 0, 0, 0⟩
    let read (ordinal : Option ℕ) (currentGroup : Bool) :=
      let route : Route 3 := clampedReadRoute ordinal ⟨0, 4⟩ currentGroup
      (owner.step params 0 1 (route.replay.getD (.row .enter))).row
    read (some 6) true = some {row with query := {row.query with ordinal := 6}} ∧
      read none true = some row ∧ read (some 6) false = none := by
  exact ⟨rfl, rfl, rfl⟩

open Cslib.StreamArithmetic Turing.MultiTapeTM in
-- The root's operands are the row default and the retained statistic. Only the
-- statistic interprets the index as a retained ordinal, at the same digit place.
example :
    let ask (statistic : Bool) (index place : ℕ) : Route 3 :=
      finalRankAsk statistic 9 (IndexedDigitOffset.ofRequest 9 (some (index, place)))
    ask false 0 10 = clampedReadRoute none ⟨0, 10⟩ true ∧
      ask false 1 10 = finalRankRoute true 10 ∧
        ask true 1 10 = clampedReadRoute (some 1) ⟨0, 10⟩ true := by
  simp [finalRankAsk, IndexedDigitOffset.decodeRequest_ofRequest]
