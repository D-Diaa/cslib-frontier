/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.KEM.MLKEM.Failure
import Mathlib.Tactic.NormNum

/-!
# Tests for ML-KEM K-PKE `δ`-Correctness and Failure Bounds

1. Concrete typed and word-level `δ`-correctness bounds (`mlkem_kpke_deltaCorrect_le`,
   `mlkem_word_kpke_deltaCorrect_le`) instantiated on `mlkem768` at `(B = 831, B₁ = 310, B₂ = 415)`.
2. Non-vacuous zero-failure regime (`mlkem_perfect_deltaCorrect_zero`,
   `mlkem_word_perfect_deltaCorrect_zero`) on a small toy instance `n = 2, q = 61, k = 1`.
3. Non-trivial Hoeffding tail bound (`cbdInnerTail`) check.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MLKEMFailure

open Cslib.Crypto.MLKEM Cslib.Crypto.Protocols

private def toyParams : Params :=
  { n := 2, q := 61, k := 1, η₁ := 1, η₂ := 1, du := 5, dv := 5 }

private instance : NeZero toyParams.q := ⟨by decide⟩

private instance : NeZero mlkem768.q := ⟨by decide⟩

example : 4 * mlkemDetNoiseBound toyParams + 2 < toyParams.q := by decide

example : (toExplicitCoinPKE toyParams).DeltaCorrect 0 :=
  mlkem_perfect_deltaCorrect_zero toyParams (by decide)

example (κ : ℕ) : ((kpke (fun _ => toyParams)).finitePKE κ).DeltaCorrect 0 :=
  mlkem_word_perfect_deltaCorrect_zero (fun _ => toyParams) κ (by decide)

example : (toExplicitCoinPKE mlkem768).DeltaCorrect (mlkemDeltaBound mlkem768 310 415) :=
  mlkem_kpke_deltaCorrect_le mlkem768 (B := 831) (by decide) (by norm_num [mlkem768, roundDiv])
    (by norm_num) (by norm_num)

example (κ : ℕ) :
    ((kpke (fun _ => mlkem768)).finitePKE κ).DeltaCorrect (mlkemDeltaBound mlkem768 310 415) :=
  mlkem_word_kpke_deltaCorrect_le (fun _ => mlkem768) κ (B := 831) (by decide)
    (by norm_num [mlkem768, roundDiv]) (by norm_num) (by norm_num)

example : cbdInnerTail 0 2 1 1 3 = 0 := by
  simp [cbdInnerTail]

end CslibFrontierTests.Crypto.MLKEMFailure
