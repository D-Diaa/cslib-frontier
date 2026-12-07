/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.RankCondenser
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for Folded Wronskian Lossless Rank Condensers

Concrete checks in characteristic zero (`ℚ`) and positive characteristic (`ZMod 5`) exercising
`foldedWronskianMatrix`, `isLosslessRankCondenser_foldedWronskianMatrix`,
`injective_two_pow_of_charZero`, and `exists_injective_pow_of_finite`.
-/

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.HittingSet.RankCondenser

open Cslib.Circuits.Arithmetic

/-- Over `ℚ` (`CharZero`), `ω = 2` yields a lossless rank condenser `foldedWronskianMatrix 2 3 4`
for all subspaces of dimension at most `3`. -/
example : IsLosslessRankCondenser (foldedWronskianMatrix (2 : ℚ) 3 4) :=
  isLosslessRankCondenser_foldedWronskianMatrix (injective_two_pow_of_charZero 4)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `ZMod 5` (characteristic `5`, `N = 4 < 5`), there exists `ω : ZMod 5` whose folded
Wronskian matrix `foldedWronskianMatrix ω 2 4` is a lossless rank condenser. -/
example : ∃ ω : ZMod 5, IsLosslessRankCondenser (foldedWronskianMatrix ω 2 4) := by
  obtain ⟨ω, hω⟩ := exists_injective_pow_of_finite (F := ZMod 5) (N := 4) (by decide)
  exact ⟨ω, isLosslessRankCondenser_foldedWronskianMatrix hω⟩

/-- Concrete evaluation of `foldedWronskianMatrix (2 : ℚ) 2 3` at entry `(1, 2)`:
`(2 ^ 1 * X) ^ 2 = 4 * X ^ 2`. -/
example :
    foldedWronskianMatrix (2 : ℚ) 2 3 1 2 = Polynomial.C 4 * Polynomial.X ^ 2 := by
  simp only [foldedWronskianMatrix, Matrix.of_apply, Fin.val_one, Fin.val_two, ← Polynomial.C_pow]
  norm_num

end CslibFrontierTests.Computability.Circuit.Arithmetic.HittingSet.RankCondenser
