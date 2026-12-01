/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowTaskSpace

/-! # Suffixes of stored copy tasks -/

open Matrix.HierarchyParams.H4RankEnvironment

private def copy : RowTaskData 3 :=
  (⟨⟨0, 1, 0, 4, 4, [1], [0]⟩, 2, .bin, false⟩ : RowTaskData 3).copy 3 2 3 2

-- The symbol is reduced modulo the field size and inserted before the existing suffix.
example : copy.frame.ss = [0, 1] ∧ copy.frame.st = [2, 0] ∧
    copy.stage = 1 ∧ copy.frame.a = 2 ∧ copy.frame.t = 4 := by decide
