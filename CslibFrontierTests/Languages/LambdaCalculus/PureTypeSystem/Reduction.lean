/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Reduction

open Cslib.LambdaCalculus.PureTypeSystem

-- Full reduction must include lambda annotations, not only term bodies.
example : Beta
    (.lam (.app (.lam (.sort false) (.bvar 0)) (.sort true)) (.bvar 0))
    (.lam (.sort true) (.bvar 0)) :=
  .lamDomain (.beta _ _ _)

-- The noninjective renaming that identifies all free variables still reflects beta steps.
example : ∃ u : Term Bool,
    Beta (.app (.lam (.sort false) (.bvar 1)) (.bvar 7)) u ∧
      .bvar 0 = u.rename (fun _ => 0) := by
  have h : Beta
      ((Term.app (.lam (.sort false) (.bvar 1)) (.bvar 7)).rename (fun _ => 0))
      (.bvar 0) := .beta _ _ _
  exact h.rename_inv
