/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VertexSpace

/-! # The incomplete last block of a copy stage -/

open Matrix.HierarchyParams.H4RankEnvironment

-- In radix two modulo three, only the first child of the last parent fits.
example : childNat 1 3 1 0 = some 2 ∧ childNat 1 3 1 1 = none := by decide
