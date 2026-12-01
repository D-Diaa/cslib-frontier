/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace

/-! # Boundaries of a numbered descriptor at the first matrix -/

open Matrix Matrix.HierarchyParams Matrix.HierarchyParams.H4RankEnvironment
open Cslib.LogSpaceEstimation

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def binTask (HP : FourthRootHierarchyParams 16 1 16 32 8) : RowTask 3 HP :=
  ⟨⟨0, 1, by decide, 0, 0, 0, le_rfl, [], []⟩, 0, .bin, false⟩

private def params : EstimatorParams := ⟨1, 1, 0, 0, 0, 0⟩

private def descriptor (m diff word : ℕ) : Desc m :=
  ⟨true, .exact, 2, diff, 0, 0, word⟩

variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

-- This group has one difference, with four walk steps.
example :
    (descriptor HP.m 0 (614656 ^ 4 - 1)).Admissible params (binTask HP) 3 2 ∧
    ¬ (descriptor HP.m 1 0).Admissible params (binTask HP) 3 2 ∧
    ¬ (descriptor HP.m 0 (614656 ^ 4)).Admissible params (binTask HP) 3 2 := by
  norm_num [Desc.admissible_iff, descriptor, params, binTask, Desc.exponent, DescKind.Fits,
    DescKind.line, lineSet, binRange, lineExponent, Desc.steps, slackCount, slackSteps, slackBudget,
    lastBudget, scaleCutoff, lineOffset]
