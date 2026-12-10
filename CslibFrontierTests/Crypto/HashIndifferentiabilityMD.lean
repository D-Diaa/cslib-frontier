/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Merkle–Damgård Indifferentiability

Concrete non-vacuity and boundary witnesses for `Cslib.Crypto` Merkle–Damgård indifferentiability:

* `witness_plainMD_attack_b8_n8`: concrete non-indifferentiability lower bound
  `1 - 11 / 256 > 1 / 2` on 8-bit blocks and chaining values (`qS = 10`).
* `witness_prefixFreeMD_stopBit_b8_n8_Q4`: concrete stop-bit-encoded prefix-free Merkle–Damgård
  upper bound `1 / 16 < 1` (`n = 7`, `|H| = 256`, `qH = 1`, `L = 2`, `qF = 2`).
* Concrete `stopBitDecode` round-trip and malformed-input checks, `mdIndiffPayloadLenLe`
  threshold checks, and an iterated `mdEval` / `merkleDamgardChain` evaluation witness.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HashIndifferentiabilityMD

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.OracleComp

private theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-! ### Non-vacuous indifferentiability witnesses -/

/-- Concrete plain Merkle–Damgård lower bound: on 8-bit blocks and 8-bit chaining values
(`|B| = |H| = 256`), every simulator making at most `qS = 10` queries suffers advantage at least
`1 - 11 / 256 > 1 / 2` against `mdIndiffLenExtDistinguisher`. -/
theorem witness_plainMD_attack_b8_n8
    (S : IndiffSimulator (List (BitString 8)) (BitString 8)
      (BitString 8 × BitString 8) (BitString 8))
    (hS : S.QueryBounded 10) :
    (1 : ℝ) - 11 / 256 ≤
        indiffAdvantage (mdIter (0 : BitString 8))
          (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
          (indiffLazyUniformRO (List (BitString 8)) (BitString 8)) S
          (mdIndiffLenExtDistinguisher (0 : BitString 8)) ∧
      (1 : ℝ) / 2 <
        indiffAdvantage (mdIter (0 : BitString 8))
          (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
          (indiffLazyUniformRO (List (BitString 8)) (BitString 8)) S
          (mdIndiffLenExtDistinguisher (0 : BitString 8)) := by
  have h := plainMD_not_indifferentiable (0 : BitString 8) (0 : BitString 8) S 10 hS
  rw [card_bitString] at h
  norm_num at h
  exact ⟨by linarith, by linarith⟩

/-- Concrete prefix-free Merkle–Damgård upper bound: with `stopBitEncode` on 7-bit payload blocks
(8-bit encoded blocks), 8-bit chaining values (`|H| = 256`), and budget `qH = 1`, `L = 2`,
`qF = 2` (`Q = 4`), the indifferentiability advantage is at most `1 / 16 < 1`. -/
theorem witness_prefixFreeMD_stopBit_b8_n8_Q4
    (D : IndiffDistinguisher {m : List (BitString 7) // m ≠ []} (BitString 8)
      (BitString 8 × BitString 8) (BitString 8))
    (hH : IsCostBounded mdIndiffCountH D 1)
    (hLen : QueriesSatisfy (mdIndiffPayloadLenLe 2) D)
    (hF : IsCostBounded mdIndiffCountP D 2) :
    indiffAdvantage
      (prefixFreeMDConstruction (0 : BitString 8)
        (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.val))
      (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
      (indiffLazyUniformRO {m : List (BitString 7) // m ≠ []} (BitString 8))
      (simPrefixFreeMD (0 : BitString 8) stopBitDecode) D ≤ 1 / 16 ∧
      ((1 : ℝ) / 16 < 1) := by
  have h := prefixFreeMD_stopBitEncode_indifferentiable (n := 7) (0 : BitString 8) D 1 2 2
    hH hLen hF
  rw [card_bitString] at h
  norm_num at h
  exact ⟨h, by norm_num⟩

/-! ### Decoder, length-predicate, and chain boundary checks -/

/-- Round-trip decoding recovers a two-block message encoded by `stopBitEncode`. -/
example :
    stopBitDecode (n := 7) (stopBitEncode [0, 1]) =
      some ⟨[(0 : BitString 7), (1 : BitString 7)], by decide⟩ :=
  (stopBitDecode_eq_some_iff _ _).mpr rfl

/-- Malformed inputs to `stopBitDecode` (empty list, non-terminal `false` in single block, or
premature `true` in non-final block) return `none`. -/
example :
    stopBitDecode (n := 7) [] = none ∧
    stopBitDecode [Fin.snoc (0 : BitString 7) false] = none ∧
    stopBitDecode [Fin.snoc (0 : BitString 7) true, Fin.snoc (1 : BitString 7) true] = none := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · decide

/-- Payload block-length bound distinguishes length-1 and length-2 queries cleanly. -/
example :
    mdIndiffPayloadLenLe (n := 7) (PQuery := Unit) 1 (.inr (.inl ⟨[0], by decide⟩)) ∧
    ¬ mdIndiffPayloadLenLe (n := 7) (PQuery := Unit) 1 (.inr (.inl ⟨[0, 1], by decide⟩)) := by
  simp [mdIndiffPayloadLenLe]

/-- `mdEval` matches `Cslib.Crypto.merkleDamgardChain` on bitwise addition over two 4-bit blocks. -/
example :
    List.ofFn (mdEval (fun p : BitString 4 × BitString 4 => p.1 + p.2) 0 [1, 1]) =
      merkleDamgardChain (fun _ xs => List.zipWith Bool.xor (xs.take 4) (xs.drop 4)) []
        (List.ofFn (0 : BitString 4)) [List.ofFn (1 : BitString 4), List.ofFn (1 : BitString 4)] :=
  mdEval_eq_merkleDamgardChain _ [] (fun p => p.1 + p.2) (fun x y => by decide +revert) 0 [1, 1]

end CslibFrontierTests.Crypto.HashIndifferentiabilityMD
