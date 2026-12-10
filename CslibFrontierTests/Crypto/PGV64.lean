/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.IdealCipher.PGV64
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Languages.Probabilistic.Notation

/-!
# Concrete 4-Bit-Block Witnesses for the 64 PGV Hash Functions

External `module` witnesses (without `import all`) for
`CslibFrontier.Crypto.Primitives.IdealCipher.PGV64`
over 4-bit blocks (`Cslib.BitString 4`, 16 blocks):

* `daviesMeyer_bitString_collision_le`: Davies–Meyer compression-function collision bound.
* `miyaguchiPreneel_bitString_preimage_le`: Miyaguchi–Preneel preimage bound.
* `rabinScheme_bitString_freeStart_broken`: explicit 2-query free-start collision on the group-2
  scheme `E_m(h) + v`.
* `rabinScheme_bitString_fixedIV_collision_lt_one`: fixed-IV 1-block collision bound `< 13 / 16`
  for `E_m(h) + v`.
* `swapScheme_bitString_attacked`: explicit 0-query swapped-block collision on `E_m(m) + h`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PGV64

open Cslib Cslib.IdealCipher Cslib.OracleComp Cslib.Probability

/-- The broken scheme `f(h, m) = E_m(m) + h`, whose iterated hash is invariant under swapping
two message blocks. -/
private def swapScheme : PGVScheme := ⟨.m, .m, .h⟩

private theorem swapScheme_mem_pgvBroken : swapScheme ∈ pgvBroken := by decide

private theorem swapScheme_mem_pgvBrokenSwap : swapScheme ∈ pgvBrokenSwap := by decide

/-- The all-ones 4-bit block. -/
private def bitOnes : BitString 4 := fun _ => true

private theorem card_bitString_four : Fintype.card (BitString 4) = 16 := by
  simp

private theorem bitString_add_self (x : BitString 4) : x + x = 0 := BitString.add_self x

private theorem zero_ne_bitOnes : (0 : BitString 4) ≠ bitOnes := fun h =>
  Bool.false_ne_true (congrFun h 0)

/-- Davies–Meyer over 4-bit blocks: a `Q`-query free-start collision finder succeeds with
probability at most `2 · C(Q + 2, 2) / 16`. -/
theorem daviesMeyer_bitString_collision_le (v₀ : BitString 4) {A : CollisionFinder _ _} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) :
    Pr[collisionGame (pgvCompress v₀ daviesMeyerScheme) A] ≤
      2 * ((Q + 2).choose 2 : ℝ) * (16 : ℝ)⁻¹ := by
  have h := pgvGroup1_collision_le bitString_add_self v₀ daviesMeyerScheme_mem_pgvGroup1 hQ
  rwa [card_bitString_four, Nat.cast_ofNat] at h

/-- Miyaguchi–Preneel over 4-bit blocks: a `Q`-query adversary finds a preimage of any target
with probability at most `2 (Q + 1) / 16`. -/
theorem miyaguchiPreneel_bitString_preimage_le (v₀ σ : BitString 4)
    {A : ProbOracleComp (Spec (BitString 4) (BitString 4)) (BitString 4 × BitString 4)} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) :
    Pr[pgvPreimageGame (pgvCompress v₀ miyaguchiPreneelScheme) σ A] ≤ 2 * (Q + 1 : ℝ) / 16 := by
  have h := pgvGroup1_preimage_le bitString_add_self v₀ σ miyaguchiPreneelScheme_mem_pgvGroup1 hQ
  rwa [card_bitString_four, Nat.cast_ofNat] at h

/-- The group-2 scheme `f(h, m) = E_m(h) + v` over 4-bit blocks falls to an explicit 2-query
free-start collision with probability `1`. -/
theorem rabinScheme_bitString_freeStart_broken (v₀ y : BitString 4) :
    collisionGame (pgvCompress v₀ rabinScheme)
      (pgvGroup2FreeStartAdversary v₀ rabinScheme 0 bitOnes y) = PMF.pure true :=
  pgvGroup2FreeStartAdversary_wins zero_ne_bitOnes v₀ y rabinScheme_mem_pgvGroup2

/-- Yet its fixed-IV iteration over 4-bit blocks resists every collision finder that makes no
query and outputs single-block messages: the success probability is at most `13 / 16 < 1`. -/
theorem rabinScheme_bitString_fixedIV_collision_lt_one (v₀ h₀ : BitString 4)
    {A : ProbOracleComp (Spec (BitString 4) (BitString 4))
      (List (BitString 4) × List (BitString 4))}
    (hQ : A.IsQueryBounded 0) :
    Pr[pgvMDCollisionGame v₀ rabinScheme h₀ 1 A] < 1 := by
  refine (pgvGroup2_fixedIV_collision_le rabinScheme_mem_pgvGroup2 h₀ 1 hQ).trans_lt ?_
  rw [card_bitString_four]
  norm_num

/-- The broken scheme `f(h, m) = E_m(m) + h` over 4-bit blocks: the swapped messages `0 1` and
`1 0` collide with probability `1`, with no query. -/
theorem swapScheme_bitString_attacked (v₀ h₀ : BitString 4) :
    pgvMDCollisionGame v₀ swapScheme h₀ 2 (pgvSwapAdversary 0 bitOnes) = PMF.pure true :=
  pgvSwapAdversary_wins zero_ne_bitOnes swapScheme_mem_pgvBrokenSwap le_rfl

/-- External API check instantiating `pgv_brs_classification`, inversion bounds, and `pgvQuery`
over `BitString 4`. -/
example (v₀ h₀ : BitString 4) :
    (∀ s ∈ pgvGroup1, ∀ (A : CollisionFinder (BitString 4) (BitString 4)) (Q : ℕ),
      A.IsQueryBounded Q →
        Pr[collisionGame (pgvCompress v₀ s) A] ≤ 2 * ((Q + 2).choose 2 : ℝ) * (16 : ℝ)⁻¹) ∧
    (∀ s ∈ pgvGroup2, ∃ A : CollisionFinder (BitString 4) (BitString 4), A.IsQueryBounded 2 ∧
      collisionGame (pgvCompress v₀ s) A = PMF.pure true) ∧
    (∀ s ∈ pgvBroken, ∃ A : ProbOracleComp (Spec (BitString 4) (BitString 4))
      (List (BitString 4) × List (BitString 4)), A.IsQueryBounded 2 ∧
        ∀ L, 2 ≤ L → pgvMDCollisionGame v₀ s h₀ L A = PMF.pure true) ∧
    (∀ (E : BitString 4 → Equiv.Perm (BitString 4)) (p : BitString 4 × BitString 4),
      icRun E (pgvQuery v₀ matyasMeyerOseasScheme p) =
        PMF.pure (pgvCompress v₀ matyasMeyerOseasScheme E p)) := by
  have hcls := pgv_brs_classification bitString_add_self zero_ne_bitOnes v₀ h₀
  refine ⟨fun s hs A Q hQ => ?_, hcls.2.1, hcls.2.2.2, fun E p => icRun_pgvQuery E v₀ _ p⟩
  simpa [card_bitString_four] using hcls.1 s hs A Q hQ

end CslibFrontierTests.Crypto.PGV64
