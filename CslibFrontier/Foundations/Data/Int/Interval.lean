/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Int/Interval.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Int.Interval

/-!
# Cardinality of symmetric integer intervals

## Main results

* `Int.card_Icc_neg_natCast`: the symmetric integer interval `[-D, D] ∩ ℤ` has cardinality
  `2 * D + 1`.
-/

public section

namespace Int

open Finset

/-- `[-D, D] ∩ ℤ` has cardinality `2 * D + 1`. -/
theorem card_Icc_neg_natCast (D : ℕ) : #(Icc (-(D : ℤ)) (D : ℤ)) = 2 * D + 1 := by
  rw [Int.card_Icc]
  omega

end Int
