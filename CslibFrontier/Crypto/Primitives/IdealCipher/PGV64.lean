/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.IdealCipher.PGV64.Broken
public import CslibFrontier.Crypto.Primitives.IdealCipher.PGV64.Group1
public import CslibFrontier.Crypto.Primitives.IdealCipher.PGV64.Iterated

import CslibFrontier.Languages.Probabilistic.Notation

/-!
# Classification of the 64 PGV Block-Cipher Hash Functions

[PreneelGovaertsVandewalle1993] (CRYPTO '93) consider the 64 ways to construct a compression
function `f(h, m) = E_a(b) + c` with `a, b, c ∈ {h, m, w = h + m, v}` from a block cipher `E`.
[BlackRogawayShrimpton2002] (and [BlackRogawayShrimptonStam2010]) analyze all of them in the
ideal-cipher model and prove the `12 + 8 + 44` classification (`PGV64.Basic`, `PGV64.Group1`,
`PGV64.Iterated`, `PGV64.Broken`):

* **Group 1** (`pgvGroup1`, 12 schemes): collision resistant and preimage resistant as compression
  functions (`pgvGroup1_collision_le`, `pgvGroup1_preimage_le`, `pgvGroup1_inversion_le`,
  [BlackRogawayShrimpton2002], Section 3, Lemma 3.3, p. 8, and Section 6, Lemma 6.3, p. 12).
* **Group 2** (`pgvGroup2`, 8 schemes): broken by a 2-query free-start collision
  (`pgvGroup2_freeStart_broken`), yet collision and inversion resistant when iterated from a fixed
  initial value (`pgvGroup2_fixedIV_collision_le`, `pgvGroup2_fixedIV_inversion_le`,
  [BlackRogawayShrimpton2002], Section 4, Theorem 4.1, p. 9, and Section 6, Theorem 6.4, p. 12).
* **The other 44** (`pgvBroken`): each has an explicit iterated-hash collision finder with at most
  `2` queries winning with probability `1` (`pgvBroken_all44_attacked`,
  [BlackRogawayShrimpton2002], Appendix A and Figure 6, p. 14).

The partition itself is proved in `card_pgvScheme_eq_64`, `card_pgvGroup1_eq_12`,
`card_pgvGroup2_eq_8`, `card_pgvBroken_eq_44`, and `pgv_partition_complete`. This hub collects the
classification in `pgv_brs_classification`; it reuses `daviesMeyer` from
`CslibFrontier.Crypto.Primitives.Hash.BlockCipherCompression` and `daviesMeyer_collisionGame_le`,
`CollisionFinder`, and `collisionGame` from `IdealCipher.Compression`
(cf. `CslibFrontier.Crypto.Primitives.IdealCipher.CompressionVariants` for non-iterated 2-query
attacks on `keyMasked` and `keyMaskedInput`). Concrete 4-bit witnesses live in
`CslibFrontierTests/Crypto/PGV64.lean`.

## Main results

* `Cslib.IdealCipher.pgv_brs_classification`: combined ideal-cipher classification of all 64 PGV
  schemes over any finite additive commutative group of exponent `2`.

## References

* [B. Preneel, R. Govaerts, and J. Vandewalle, *Hash Functions Based on Block Ciphers: A
  Synthetic Approach*][PreneelGovaertsVandewalle1993], CRYPTO '93, pp. 368–378.
* [J. Black, P. Rogaway, and T. Shrimpton, *Black-Box Analysis of the Block-Cipher-Based
  Hash-Function Constructions from PGV*][BlackRogawayShrimpton2002], CRYPTO 2002, pp. 320–335
  (full version, May 31, 2002).
* [J. Black, P. Rogaway, T. Shrimpton, and M. Stam, *An Analysis of the Blockcipher-Based Hash
  Functions from PGV*][BlackRogawayShrimptonStam2010], J. Cryptology 23(4), pp. 519–545, 2010.
-/

public section

namespace Cslib.IdealCipher

open Cslib Cslib.OracleComp Cslib.Probability

/-- **Ideal-cipher classification of the 64 PGV schemes** ([BlackRogawayShrimpton2002], full
version, Sections 3–6 and Appendix A), over any finite additive commutative group of blocks of
exponent `2` with two distinct blocks `u ≠ u'`, constant `v₀`, and initial value `h₀`: group-1
schemes are collision resistant as compression functions; group-2 schemes have a 2-query free-start
collision yet their fixed-IV iteration is collision resistant; each of the 44 remaining schemes has
a 2-query iterated-hash collision finder winning with probability `1`. -/
theorem pgv_brs_classification {B : Type} [AddCommGroup B] [Fintype B] [DecidableEq B]
    (hB : ∀ x : B, x + x = 0) {u u' : B} (hu : u ≠ u') (v₀ h₀ : B) :
    (∀ s ∈ pgvGroup1, ∀ (A : CollisionFinder B B) (Q : ℕ), A.IsQueryBounded Q →
      Pr[collisionGame (pgvCompress v₀ s) A] ≤
        2 * ((Q + 2).choose 2 : ℝ) * (Fintype.card B : ℝ)⁻¹) ∧
    (∀ s ∈ pgvGroup2, ∃ A : CollisionFinder B B, A.IsQueryBounded 2 ∧
      collisionGame (pgvCompress v₀ s) A = PMF.pure true) ∧
    (∀ s ∈ pgvGroup2, ∀ (L Q : ℕ) (A : ProbOracleComp (Spec B B) (List B × List B)),
      A.IsQueryBounded Q → Pr[pgvMDCollisionGame v₀ s h₀ L A] ≤
        (((Q + 2 * L).choose 2 : ℕ) + 2 * (Q + 2 * L : ℕ) * ((Q + 2 * L : ℕ) + 1) : ℝ) *
          (Fintype.card B : ℝ)⁻¹) ∧
    (∀ s ∈ pgvBroken, ∃ A : ProbOracleComp (Spec B B) (List B × List B),
      A.IsQueryBounded 2 ∧ ∀ L, 2 ≤ L → pgvMDCollisionGame v₀ s h₀ L A = PMF.pure true) :=
  ⟨fun _ hs _ _ hQ => pgvGroup1_collision_le hB v₀ hs hQ,
    fun _ hs => pgvGroup2_freeStart_broken hu v₀ u hs,
    fun _ hs L _ _ hQ => pgvGroup2_fixedIV_collision_le hs h₀ L hQ,
    fun _ hs => pgvBroken_all44_attacked hB hu v₀ h₀ hs⟩

end Cslib.IdealCipher
