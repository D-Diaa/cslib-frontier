/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.ElementDistinctness

/-! Boundary cases for the total frame parser and fixed-width binary framing. -/

set_option linter.privateModule false

open Cslib.Complexity.ElementDistinctness

-- Zero records are distinct; two empty records are equal.
example : ([] : List Bool) ∈ framedLanguage := by
  unfold framedLanguage
  decide
example : [false, false] ∉ framedLanguage := by
  unfold framedLanguage
  decide
example : encodeBlocks (m := 2) (k := 0) (fun _ => false) = [false, false] := by decide

-- An incomplete final frame is closed by the specified total parser.
example : [true] ∈ framedLanguage := by
  unfold framedLanguage
  decide
example : [false, true] ∉ framedLanguage := by
  unfold framedLanguage
  decide

-- Leading zero payload bits and record terminators are different coordinates.
example : encodeBlocks (m := 2) (k := 2) ![false, false, false, true] =
    [true, false, true, false, false, true, false, true, true, false] := by decide
example : encodeBlocks (m := 2) (k := 2) ![false, false, false, true] ∈ framedLanguage := by
  unfold framedLanguage
  decide
example : encodeBlocks (m := 2) (k := 2) ![true, false, true, false] ∉ framedLanguage := by
  unfold framedLanguage
  decide
