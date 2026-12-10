/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Sponge and Hub Indifferentiability

Concrete non-vacuity and boundary witnesses for `Cslib.Crypto` sponge indifferentiability:

* `witness_sponge_r4_c8_Q4`: random-transformation sponge upper bound `1 / 16 < 1` (`r = 4`,
  `c = 8`, `k = 1`, `Q = 4`).
* `witness_spongeRP_r4_c8_Q4`: random-permutation sponge upper bound `1 / 16 + 3 / 2048 < 1`
  (`r = 4`, `c = 8`, `k = 1`, `Q = 4`).
* Concrete checks for `spongePad10Star` / `spongeUnpad10Star`, `spongeDecodePos` suffix decoding
  and out-of-range rejection, non-prefix-freeness of `spongePad10Star`, `spongeLiftRF_no_inverse`,
  and `list_ofFn_spongeEval_pad10star_eq_hash`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HashIndifferentiability

open Cslib Cslib.Crypto Cslib.Crypto.Sponge Cslib.RandomPermutation Cslib.OracleComp

private theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-! ### Non-vacuous sponge indifferentiability witnesses -/

/-- Concrete random-transformation sponge upper bound: Sponge RF with `pad10star`, rate `r = 4`,
capacity `c = 8` (`2^c = 256`), 2-block squeeze (`k = 1`), and budget `Q = 4` has
indifferentiability advantage at most `16 / 256 = 1 / 16 < 1`. -/
theorem witness_sponge_r4_c8_Q4
    (D : IndiffDistinguisher (List Bool) (Fin 2 → BitString 4)
      (BitString 4 × BitString 8) (BitString 4 × BitString 8))
    (hQ : D.CostBounded (spongeRFCost (spongePad10Star 4) 1) 4) :
    indiffAdvantage (spongeRFConstruction (spongePad10Star 4) 1)
      (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
      (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
      (simSpongeRF 1 (spongeUnpad10Star 4)) D ≤ 1 / 16 ∧
      ((1 : ℝ) / 16 < 1) := by
  have h := spongeRF_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 4 hQ
  rw [card_bitString] at h
  norm_num at h
  exact ⟨h, by norm_num⟩

/-- Concrete random-permutation sponge upper bound: Sponge RP over an invertible random permutation
on `BitString 4 × BitString 8` (`r = 4`, `c = 8`) with `pad10star`, 2-block squeeze (`k = 1`), and
budget `Q = 4` has indifferentiability advantage at most `1 / 16 + 3 / 2048 < 1`. -/
theorem witness_spongeRP_r4_c8_Q4
    (D : IndiffDistinguisher (List Bool) (Fin 2 → BitString 4)
      (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8))
    (hQ : D.CostBounded (spongeRPCost (spongePad10Star 4) 1) 4) :
    indiffAdvantage (spongeRPConstruction (spongePad10Star 4) 1)
      (indiffEagerUniformPerm (BitString 4 × BitString 8))
      (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
      (simSpongeRP 1 (spongeUnpad10Star 4)) D ≤ 1 / 16 + 3 / 2048 ∧
      ((1 : ℝ) / 16 + 3 / 2048 < 1) := by
  have h := spongeRP_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 4 hQ
  rw [card_bitString, card_bitString] at h
  norm_num at h
  exact ⟨by linarith, by norm_num⟩

/-! ### Padding, decoding, and forward-lifting boundary checks -/

/-- `spongeUnpad10Star` inverts `spongePad10Star` on empty and multi-block bit strings, and
`spongePad10Star 4` is not prefix-free (`[true, false, false]` is a prefix of
`[true, false, false, true]` after padding). -/
example :
    spongeUnpad10Star 4 (spongePad10Star 4 []) = some [] ∧
    spongeUnpad10Star 4 (spongePad10Star 4 [true, false, true, true, false]) =
      some [true, false, true, true, false] ∧
    spongePad10Star 4 [true, false, false] <+:
      spongePad10Star 4 [true, false, false, true] := by
  refine ⟨(spongeUnpad10Star_eq_some_iff (r := 4) (by decide) _ _).mpr rfl,
    (spongeUnpad10Star_eq_some_iff (r := 4) (by decide) _ _).mpr rfl, ?_⟩
  decide

/-- `spongeDecodePos` recovers `(msg, j)` for `j ≤ k` and rejects out-of-range zero suffixes or
malformed unpadded block lists. -/
example :
    spongeDecodePos 1 (spongeUnpad10Star 4) (spongePad10Star 4 [true] ++ [0]) =
      some ([true], ⟨1, by decide⟩) ∧
    spongeDecodePos 1 (spongeUnpad10Star 4) (spongePad10Star 4 [true] ++ [0, 0]) = none ∧
    spongeDecodePos 1 (spongeUnpad10Star 4) ([] : List (BitString 4)) = none := by
  refine ⟨?_, ?_, ?_⟩
  · exact (spongeDecodePos_eq_some_iff (isSpongePadding_pad10star (r := 4) (by decide))
      (spongeUnpad10Star_eq_some_iff (r := 4) (by decide)) 1 _ [true] ⟨1, by decide⟩).mpr rfl
  · decide
  · decide

/-- `spongeLiftRF` never emits inverse permutation queries, and `spongeEval` agrees with
`Cslib.Crypto.Sponge.hash` under `pad10star`. -/
example
    (D : IndiffDistinguisher (List Bool) (Fin 2 → BitString 4)
      (BitString 4 × BitString 8) (BitString 4 × BitString 8))
    (f : BitString 4 × BitString 8 → BitString 4 × BitString 8) (msg : List Bool) :
    QueriesSatisfy
        (fun q : ℕ ⊕ (List Bool ⊕ PermQuery (BitString 4 × BitString 8)) =>
          match q with | .inr (.inr (.inverse _)) => False | _ => True)
        (spongeLiftRF D) ∧
      List.ofFn (spongeEval f (spongePad10Star 4) 1 msg) =
        Cslib.Crypto.Sponge.hash f Prod.fst 2 msg := by
  refine ⟨?_, list_ofFn_spongeEval_pad10star_eq_hash f 1 msg⟩
  exact (congrArg (fun p => QueriesSatisfy p (spongeLiftRF D))
    (funext fun q => by rcases q with _ | (_ | (_ | _)) <;> rfl)).mpr
    (spongeLiftRF_no_inverse D)

end CslibFrontierTests.Crypto.HashIndifferentiability
