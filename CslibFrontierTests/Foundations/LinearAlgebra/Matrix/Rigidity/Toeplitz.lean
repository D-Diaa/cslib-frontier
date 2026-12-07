/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Toeplitz
import Mathlib.Tactic.NormNum

/-!
# Tests for `O(n)`-bit Toeplitz and Hankel Matrix Rigidity

Concrete checks for `Matrix.hankel`, `Matrix.hankel_rigidity_eq_toeplitz`,
`Matrix.toeplitz_transpose`, `Matrix.card_filter_vecMul_toeplitz_eq`, `Matrix.stridedBlockCount`,
`Matrix.half_lt_card_toeplitz_rigidity`, `Matrix.half_lt_card_hankel_rigidity`,
`Matrix.exists_toeplitz_hankel_simultaneous_rigidity`,
`Matrix.half_lt_card_toeplitz_highRank_rigidity`, `Matrix.half_lt_card_hankel_highRank_rigidity`,
and `Matrix.exists_toeplitz_hankel_highRank_rigidity`.
-/

namespace CslibFrontierTests.ToeplitzRigidity

open Finset Matrix

/-- Concrete `3 × 3` Hankel entry, transpose reversal, and rigidity-equality check over `ZMod 2`. -/
example :
    let t : Fin (3 + 3 - 1) → ZMod 2 := ![1, 0, 1, 0, 0]
    hankel t 0 0 = 1 ∧ hankel t 2 2 = 0 ∧
      (toeplitz t)ᵀ = toeplitz (t ∘ Fin.rev) ∧
      (hankel t).rigidity 1 = (toeplitz t).rigidity 1 := by
  intro t
  exact ⟨by decide, by decide, toeplitz_transpose t, hankel_rigidity_eq_toeplitz t 1⟩

/-- Exact fiber size `|ZMod 2| ^ (2 - 1) = 2` for `t ↦ d ᵥ* toeplitz t` at `n = 2`. -/
example :
    let d : Fin 2 → ZMod 2 := ![1, 0]
    let v : Fin 2 → ZMod 2 := ![1, 1]
    #{t : Fin (2 + 2 - 1) → ZMod 2 | d ᵥ* toeplitz t = v} = 2 := by
  intro d v
  have hd : d ≠ 0 := by decide
  rw [card_filter_vecMul_toeplitz_eq (n := 2) (by decide) hd v, ZMod.card]
  norm_num

/-- Concrete `stridedBlockCount 144 = 144`, simultaneous `> 1 / 2` density, and seed existence at
`n = 144` over `ZMod 2` (yielding rigidity `≥ 19` for all `r ≤ 6`). -/
example :
    stridedBlockCount 144 = 144 ∧
      (∃ t : Fin (144 + 144 - 1) → ZMod 2, ∀ r ≤ 6,
        19 ≤ (toeplitz t).rigidity r ∧ 19 ≤ (hankel t).rigidity r) := by
  have hsqrt : Nat.sqrt 144 = 12 := by
    rw [show (144 : ℕ) = 12 * 12 by norm_num, Nat.sqrt_eq]
  refine ⟨by rw [stridedBlockCount, hsqrt], ?_⟩
  obtain ⟨t, ht⟩ := exists_toeplitz_hankel_simultaneous_rigidity (ZMod 2) (n := 144) (by decide)
  have hlog : Nat.log 2 144 = 7 := by
    refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_ <;> norm_num
  refine ⟨t, fun r hr => ?_⟩
  have htr := ht r (by rw [hsqrt]; omega)
  rw [ZMod.card, hlog] at htr
  simpa only [show 144 ^ 2 / (32 * (4 * 7 + 6)) = 19 by decide] using htr

/-- Concrete high-rank (`n = 32`, `r = 4`) Toeplitz/Hankel density and existence check over
`ZMod 2` (yielding rigidity `≥ 12`). -/
example :
    (1 / 2 : ℝ) <
      (#{t : Fin (32 + 32 - 1) → ZMod 2 |
          (32 / (4 + 1)) * (32 / (4 * (Nat.log (Fintype.card (ZMod 2)) 32 + 2)) + 1) ≤
            (hankel t).rigidity 4} : ℝ) /
        Fintype.card (Fin (32 + 32 - 1) → ZMod 2) ∧
      ∃ t : Fin (32 + 32 - 1) → ZMod 2,
        12 ≤ (toeplitz t).rigidity 4 ∧ 12 ≤ (hankel t).rigidity 4 := by
  refine ⟨half_lt_card_hankel_highRank_rigidity (K := ZMod 2) (n := 32) (r := 4)
    (by decide) (by decide), ?_⟩
  obtain ⟨t, ht⟩ := exists_toeplitz_hankel_highRank_rigidity (ZMod 2) (n := 32) (r := 4)
    (by decide) (by decide)
  have hlog : Nat.log 2 32 = 5 := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.log_pow (by decide)]
  rw [ZMod.card, hlog] at ht
  exact ⟨t, by simpa only [show (32 / (4 + 1)) * (32 / (4 * (5 + 2)) + 1) = 12 by decide] using ht⟩

end CslibFrontierTests.ToeplitzRigidity
