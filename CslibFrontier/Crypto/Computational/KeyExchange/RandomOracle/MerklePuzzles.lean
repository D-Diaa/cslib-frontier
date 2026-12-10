/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.OracleLog
public import CslibFrontier.Languages.Probabilistic.UntilBad

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Merkle's Puzzles: Optimality Witness for Random-Oracle Key Agreement

This module formalizes Merkle's 1978 puzzle key-exchange protocol (`MerklePuzzles`) over `N`
puzzles with `q` queries for each honest party (`q ≤ N`) ([Merkle1978], [BarakMahmoody2009]):

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.MerkleAliceChoice`,
  `Cslib.Crypto.KeyExchange.RandomOracle.MerkleBobChoice`,
  `Cslib.Crypto.KeyExchange.RandomOracle.MerklePuzzles`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzlesJoint`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzlesAgree`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzlesAgreeProb`: Alice's `q`-subset, Bob's
  `q` independent draws, and their agreement event and probability.
* `Cslib.Crypto.KeyExchange.RandomOracle.merkleRealHandler`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merkleDummyHandler`: planted-puzzle and ideal lazy
  random-oracle handlers for an adaptive eavesdropper.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_agreement_eq`: exact agreement probability
  `1 - (1 - q / N) ^ q`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_agreement_ge`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_agreement_ge_half`: agreement lower bound
  `1 - (1 - 1 / N) ^ (q ^ 2)` and `≥ 1 / 2` whenever `q ^ 2 ≥ N`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merkle_identicalUntilBad`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eve_hit_le`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eve_distinguish_le`: via
  `Cslib.OracleComp.IdenticalUntilBad`, any adaptive `t`-query eavesdropper hits the planted puzzle
  with probability at most `t / N` and distinguishes it from an independent random puzzle with
  advantage at most `t / N`.

## References

* [R. C. Merkle, *Secure Communications Over Insecure Channels*][Merkle1978],
  Communications of the ACM 21(4), 294–299, 1978.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Merkle's Puzzles Protocol and Agreement Probability -/

/-- Type of `q`-element puzzle subsets of `Fin N` chosen by Alice. -/
abbrev MerkleAliceChoice (N q : ℕ) : Type :=
  {S : Finset (Fin N) // S.card = q}

/-- Type of `q` independent puzzle indices chosen by Bob. -/
abbrev MerkleBobChoice (N q : ℕ) : Type :=
  Fin q → Fin N

/-- Specification of Merkle's puzzle protocol with `N` puzzles and `q` queries per party. -/
structure MerklePuzzles (N q : ℕ) where
  /-- Positivity of puzzle space `N`. -/
  pos_N : 0 < N
  /-- Alice's query count fits within the `N` puzzles. -/
  le_N : q ≤ N

/-- Nonemptiness of `MerkleAliceChoice N q` when `q ≤ N`. -/
theorem merkleAliceChoice_nonempty {N q : ℕ} (hq : q ≤ N) : Nonempty (MerkleAliceChoice N q) := by
  have hcard : q ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hq
  rcases Finset.exists_subset_card_eq hcard with ⟨S, _, hSc⟩
  exact ⟨⟨S, hSc⟩⟩

/-- Nonemptiness of `MerkleBobChoice N q` when `0 < N`. -/
theorem merkleBobChoice_nonempty {N q : ℕ} (hN : 0 < N) : Nonempty (MerkleBobChoice N q) :=
  ⟨fun _ => ⟨0, hN⟩⟩

/-- Joint distribution of Alice's `q`-subset `S_A` and Bob's `q` uniform puzzle draws `b`. -/
@[expose] noncomputable def merklePuzzlesJoint {N q : ℕ} (M : MerklePuzzles N q) :
    PMF (MerkleAliceChoice N q × MerkleBobChoice N q) :=
  haveI : Nonempty (MerkleAliceChoice N q) := merkleAliceChoice_nonempty M.le_N
  haveI : Nonempty (MerkleBobChoice N q) := merkleBobChoice_nonempty M.pos_N
  PMF.uniformOfFintype (MerkleAliceChoice N q × MerkleBobChoice N q)

/-- Event that Alice and Bob share at least one puzzle index. -/
@[expose] def merklePuzzlesAgree {N q : ℕ}
    (p : MerkleAliceChoice N q × MerkleBobChoice N q) : Prop :=
  ∃ j : Fin q, p.2 j ∈ p.1.val

/-- Agreement probability of Merkle's puzzle protocol. -/
@[expose] noncomputable def merklePuzzlesAgreeProb {N q : ℕ} (M : MerklePuzzles N q) : ℝ :=
  ((merklePuzzlesJoint M).toOuterMeasure {p | merklePuzzlesAgree p}).toReal

/-- Number of Bob choices `b : Fin q → Fin N` avoiding a fixed `q`-subset `S`. -/
private theorem card_bob_avoiding {N q : ℕ} (S : Finset (Fin N)) (hS : S.card = q) :
    (Finset.univ.filter fun b : Fin q → Fin N => ∀ j : Fin q, b j ∉ S).card = (N - q) ^ q := by
  have hcompl : (Finset.univ.filter fun x : Fin N => x ∉ S).card = N - q := by
    have h1 : (Finset.univ.filter fun x : Fin N => x ∉ S) = Finset.univ \ S := by
      ext x; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
  have hpi : (Finset.univ.filter fun b : Fin q → Fin N => ∀ j : Fin q, b j ∉ S) =
      Fintype.piFinset fun _ : Fin q => Finset.univ.filter fun x : Fin N => x ∉ S := by
    ext b; simp [Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcompl]

/-- Exact probability that Alice and Bob fail to share a puzzle in `MerklePuzzles`. -/
private theorem merklePuzzles_miss_eq {N q : ℕ} (M : MerklePuzzles N q) :
    ((merklePuzzlesJoint M).toOuterMeasure {p | ¬ merklePuzzlesAgree p}).toReal =
      (1 - (q : ℝ) / (N : ℝ)) ^ q := by
  classical
  have : Nonempty (MerkleAliceChoice N q) := merkleAliceChoice_nonempty M.le_N
  have : Nonempty (MerkleBobChoice N q) := merkleBobChoice_nonempty M.pos_N
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine (Finset.sum_congr rfl (g := fun p : MerkleAliceChoice N q × MerkleBobChoice N q =>
      if ∀ j : Fin q, p.2 j ∉ p.1.val then
        ((Fintype.card (MerkleAliceChoice N q) : ℝ) * (N : ℝ) ^ q)⁻¹ else 0)
      fun p _ => ?_).trans ?_
  · simp only [Set.mem_ofPred_eq, merklePuzzlesAgree, not_exists, merklePuzzlesJoint,
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    split_ifs <;> rfl
  rw [Fintype.sum_prod_type]
  have hinner (S : MerkleAliceChoice N q) :
      (∑ b : MerkleBobChoice N q, if ∀ j : Fin q, b j ∉ S.val then
        ((Fintype.card (MerkleAliceChoice N q) : ℝ) * (N : ℝ) ^ q)⁻¹ else 0) =
      ((N - q : ℕ) : ℝ) ^ q *
        ((Fintype.card (MerkleAliceChoice N q) : ℝ) * (N : ℝ) ^ q)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_bob_avoiding S.val S.property,
      Nat.cast_pow]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hApos : (0 : ℝ) < Fintype.card (MerkleAliceChoice N q) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr M.pos_N
  have hsub : ((N - q : ℕ) : ℝ) / (N : ℝ) = 1 - (q : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub M.le_N, sub_div, div_self hNpos.ne']
  rw [← hsub, div_pow]
  field_simp [hApos.ne', hNpos.ne']

/-- **Exact Agreement Probability of Merkle's Puzzles**: `Pr[agree] = 1 - (1 - q / N) ^ q`. -/
theorem merklePuzzles_agreement_eq {N q : ℕ} (M : MerklePuzzles N q) :
    merklePuzzlesAgreeProb M = 1 - (1 - (q : ℝ) / (N : ℝ)) ^ q := by
  let S : Set (MerkleAliceChoice N q × MerkleBobChoice N q) := {p | merklePuzzlesAgree p}
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (merklePuzzlesJoint M) S
  have hcompl : Sᶜ = {p | ¬ merklePuzzlesAgree p} := rfl
  rw [hcompl, merklePuzzles_miss_eq M] at hadd
  unfold merklePuzzlesAgreeProb; linarith

/-- Elementary Bernoulli inequality `1 - n * x ≤ (1 - x) ^ n` for `x ≤ 1`. -/
private theorem one_sub_mul_le_pow_of_le_one {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) n]

/-- **Merkle's Puzzles Agreement Lower Bound**:
`Pr[agree] ≥ 1 - (1 - 1 / N) ^ (q ^ 2)`. -/
theorem merklePuzzles_agreement_ge {N q : ℕ} (M : MerklePuzzles N q) :
    merklePuzzlesAgreeProb M ≥ 1 - (1 - 1 / (N : ℝ)) ^ (q ^ 2) := by
  rw [merklePuzzles_agreement_eq M]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr M.pos_N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast M.pos_N
  have hbern := one_sub_mul_le_pow_of_le_one (x := 1 / (N : ℝ)) ((div_le_one hNpos).mpr hN1) q
  have h1 : 1 - (q : ℝ) / (N : ℝ) ≤ (1 - 1 / (N : ℝ)) ^ q := by
    rwa [mul_one_div] at hbern
  have hnn : 0 ≤ 1 - (q : ℝ) / (N : ℝ) := by
    have hqle : (q : ℝ) ≤ N := by cast_linarith [M.le_N]
    linarith [(div_le_one hNpos).mpr hqle]
  have hpow : (1 - (q : ℝ) / (N : ℝ)) ^ q ≤ (1 - 1 / (N : ℝ)) ^ (q ^ 2) := by
    calc (1 - (q : ℝ) / (N : ℝ)) ^ q
        ≤ ((1 - 1 / (N : ℝ)) ^ q) ^ q := pow_le_pow_left₀ hnn h1 q
      _ = (1 - 1 / (N : ℝ)) ^ (q * q) := (pow_mul _ q q).symm
      _ = (1 - 1 / (N : ℝ)) ^ (q ^ 2) := by rw [sq]
  linarith

/-- Whenever `q ^ 2 ≥ N`, Merkle's puzzles achieve agreement probability at least `1 / 2`. -/
theorem merklePuzzles_agreement_ge_half {N q : ℕ} (M : MerklePuzzles N q) (hsq : N ≤ q ^ 2) :
    merklePuzzlesAgreeProb M ≥ 1 / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr M.pos_N
  have hN1 : (1 : ℝ) ≤ N := by cast_linarith [M.pos_N]
  have hbase_nn : 0 ≤ 1 - 1 / (N : ℝ) := by linarith [(div_le_one hNpos).mpr hN1]
  have hexp : 1 - 1 / (N : ℝ) ≤ Real.exp (-(1 / (N : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
  have hpow : (1 - 1 / (N : ℝ)) ^ (q ^ 2) ≤ Real.exp (-1) := by
    calc (1 - 1 / (N : ℝ)) ^ (q ^ 2)
        ≤ (Real.exp (-(1 / (N : ℝ)))) ^ (q ^ 2) := pow_le_pow_left₀ hbase_nn hexp (q ^ 2)
      _ = Real.exp ((q ^ 2 : ℕ) * (-(1 / (N : ℝ)))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          have hsqR : (N : ℝ) ≤ (q ^ 2 : ℕ) := by cast_linarith [hsq]
          have hdiv : (1 : ℝ) ≤ ((q ^ 2 : ℕ) : ℝ) / (N : ℝ) := (one_le_div hNpos).mpr hsqR
          linarith [show ((q ^ 2 : ℕ) : ℝ) * (-(1 / (N : ℝ))) = -(((q ^ 2 : ℕ) : ℝ) / (N : ℝ))
            by ring]
  have hhalf := Real.exp_neg_one_lt_half
  linarith [merklePuzzles_agreement_ge M]

/-! ### Query-Resistance Lower Bound Against Any `t`-Query Eavesdropper -/

/-- Planted-puzzle real oracle handler: answers `iStar` with planted key `kStar` and sets
`hit := true`, while answering all other puzzle indices uniformly and lazily. -/
@[expose] noncomputable def merkleRealHandler {N : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (iStar : Fin N) (kStar : Digest) :
    (q : Fin N) → StateT (ROCache (Fin N) Digest × Bool) PMF Digest :=
  fun q ⟨c, hit⟩ =>
    if q = iStar then PMF.pure (kStar, (c, true))
    else (Cslib.RandomOracle.answer (roUniformDist (Fin N) Digest) q c).map
      fun (d, c') => (d, (c', hit))

/-- Ideal dummy oracle handler: ignores `iStar` and `kStar` when answering queries (pure lazy
random oracle), while still latching `hit := true` if `q = iStar`. -/
@[expose] noncomputable def merkleDummyHandler {N : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest] (iStar : Fin N) :
    (q : Fin N) → StateT (ROCache (Fin N) Digest × Bool) PMF Digest :=
  fun q ⟨c, hit⟩ =>
    (Cslib.RandomOracle.answer (roUniformDist (Fin N) Digest) q c).map
      fun (d, c') => (d, (c', hit || decide (q = iStar)))

/-- `merkleRealHandler` and `merkleDummyHandler` are `IdenticalUntilBad` for `hit = true`. -/
theorem merkle_identicalUntilBad {N : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest] (iStar : Fin N) (kStar : Digest) :
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (merkleRealHandler iStar kStar))
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (merkleDummyHandler iStar))
      (fun st : ROCache (Fin N) Digest × Bool => st.2 = true) where
  agree q st hst a st' hst' := by
    cases q with
    | inl n => rfl
    | inr q =>
      rcases st with ⟨c, hit⟩; rcases st' with ⟨c', hit'⟩
      dsimp only at hst hst'
      have hhit' : hit' = false := Bool.eq_false_iff.mpr hst'
      by_cases hq : q = iStar
      · have h1 : (merkleRealHandler iStar kStar q (c, hit)) (a, (c', hit')) = 0 := by
          simp [merkleRealHandler, hq, hhit']
        have h2 : (merkleDummyHandler iStar q (c, hit)) (a, (c', hit')) = 0 := by
          simp [merkleDummyHandler, hq, hhit']
        simpa [OracleComp.sumHandler] using h1.trans h2.symm
      · simp [OracleComp.sumHandler, merkleRealHandler, merkleDummyHandler, hq]
  absorb_first q st hst x hx := by
    cases q with
    | inl n =>
      simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure] at hx
      supp_cases hx
      exact hst
    | inr q =>
      rcases st with ⟨c, hit⟩; dsimp only at hst
      simp only [OracleComp.sumHandler, merkleRealHandler] at hx
      by_cases hq : q = iStar
      · simp only [hq, ↓reduceIte] at hx; supp_cases hx; rfl
      · simp only [hq, ↓reduceIte] at hx; supp_cases hx; exact hst
  absorb_second q st hst x hx := by
    cases q with
    | inl n =>
      simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure] at hx
      supp_cases hx
      exact hst
    | inr q =>
      rcases st with ⟨c, hit⟩; dsimp only at hst
      simp only [OracleComp.sumHandler, merkleDummyHandler, hst, Bool.true_or] at hx
      supp_cases hx
      rfl

/-- Updating one cache slot increases `roCacheDom` cardinality by at most `1`. -/
private theorem roCacheDom_update_card_le {N : ℕ} {Digest : Type}
    (c : ROCache (Fin N) Digest) (q : Fin N) (v : Digest) :
    (roCacheDom (Function.update c q (some v))).card ≤ (roCacheDom c).card + 1 := by
  have hsub : roCacheDom (Function.update c q (some v)) ⊆ insert q (roCacheDom c) := by
    intro z hz
    simp only [roCacheDom, mem_filter, mem_univ, true_and, mem_insert] at hz ⊢
    rcases eq_or_ne z q with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (by simpa [Function.update_of_ne hne] using hz)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Any supported cache produced by a `t`-query `ProbOracleComp` against lazy `answer` has domain
size at most `t`. -/
private theorem merkleDummy_cache_card_le {N : ℕ} {Digest α : Type}
    [Fintype Digest] [Nonempty Digest]
    (eve : ProbOracleComp (ROSpec (Fin N) Digest) α) (t : ℕ) (ht : eve.IsQueryBounded t)
    (x : α × ROCache (Fin N) Digest)
    (hx : x ∈ (ProbOracleComp.runWith
      (Cslib.RandomOracle.answer (roUniformDist (Fin N) Digest)) eve (fun _ => none)).support) :
    (roCacheDom x.2).card ≤ t := by
  have hinv := ProbOracleComp.runWith_invariant
    (OracleComp.withTranscript (Cslib.RandomOracle.answer (roUniformDist (Fin N) Digest)))
    (fun (c, tr) => (roCacheDom c).card ≤ tr.length)
    (fun q ⟨c, tr⟩ hle d ⟨c', tr'⟩ hstep => by
      simp only [OracleComp.withTranscript, PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨⟨d', c''⟩, hmem, heq⟩
      rcases Prod.mk.inj heq with ⟨_, hst⟩
      rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
      cases h : c q with
      | some v =>
        rw [Cslib.RandomOracle.answer_of_some _ _ _ _ h, PMF.mem_support_pure_iff] at hmem
        obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
        exact hle.trans (Nat.le_succ _)
      | none =>
        rw [Cslib.RandomOracle.answer_of_none _ _ _ h, PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨v, _, heq'⟩
        obtain ⟨_, rfl⟩ := Prod.mk.inj heq'
        exact (roCacheDom_update_card_le c q v).trans (Nat.succ_le_succ hle))
    eve (fun _ => none, []) (by simp [roCacheDom])
  rw [← ProbOracleComp.run_interpret_withTranscript _ eve (fun _ => none) [],
    PMF.mem_support_map_iff] at hx
  rcases hx with ⟨⟨a, c, tr⟩, hmem, rfl⟩
  exact (hinv a (c, tr) hmem).trans (ht.length_transcript_le _ hmem)

/-- Relate `merkleDummyHandler iStar` hitting `true` to `(c iStar).isSome` in the `iStar`-free
lazy oracle run. -/
private theorem merkleDummy_hit_eq_isSome {N : ℕ} {Digest α : Type}
    [Fintype Digest] [Nonempty Digest]
    (eve : ProbOracleComp (ROSpec (Fin N) Digest) α) (iStar : Fin N) :
    (ProbOracleComp.runWith (merkleDummyHandler iStar) eve
        (fun _ => none, false)).toOuterMeasure {x | x.2.2 = true} =
      (ProbOracleComp.runWith (Cslib.RandomOracle.answer (roUniformDist (Fin N) Digest)) eve
        (fun _ => none)).toOuterMeasure {x | (x.2 iStar).isSome} := by
  have hmap := ProbOracleComp.runWith_map_state
    (Cslib.RandomOracle.answer (roUniformDist (Fin N) Digest)) (merkleDummyHandler iStar)
    (fun c => (c, (c iStar).isSome))
    (fun q c => by
      simp only [merkleDummyHandler]
      cases h : c q with
      | some d =>
        rw [Cslib.RandomOracle.answer_of_some _ _ _ _ h, PMF.pure_map]
        rcases eq_or_ne q iStar with rfl | hne <;> simp [*]
      | none =>
        rw [Cslib.RandomOracle.answer_of_none _ _ _ h]
        simp only [PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.map · _) (funext fun d => ?_)
        rcases eq_or_ne q iStar with rfl | hne
        · simp
        · simp [Function.update_of_ne (Ne.symm hne), hne])
    eve (fun _ => none)
  simp only [Option.isSome_none] at hmap
  rw [← hmap, PMF.toOuterMeasure_map_apply]; rfl

/-- Average dummy-game hit probability over a uniform planted puzzle `iStar : Fin N` is bounded by
`t / N` for any `t`-query `ProbOracleComp`. -/
private theorem merkleDummy_avg_hit_le {N : ℕ} {Digest α : Type}
    [Fintype Digest] [Nonempty Digest] (hN : 0 < N)
    (eve : ProbOracleComp (ROSpec (Fin N) Digest) α) (t : ℕ) (ht : eve.IsQueryBounded t) :
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    (((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
      ProbOracleComp.runWith (merkleDummyHandler iStar) eve (fun _ => none, false)).toOuterMeasure
      {x | x.2.2 = true}).toReal ≤ (t : ℝ) / (N : ℝ) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
  ennreal_to_real
  simp_rw [merkleDummy_hit_eq_isSome eve, PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
  let ρ := ProbOracleComp.runWith (Cslib.RandomOracle.answer (roUniformDist (Fin N) Digest)) eve
    (fun _ => none)
  have hρ_summ : Summable fun x => (ρ x).toReal :=
    ENNReal.summable_toReal (by rw [ρ.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum_le : (∑ iStar : Fin N, (ρ.toOuterMeasure {x | (x.2 iStar).isSome}).toReal) ≤ t := by
    have h1 (iStar : Fin N) : (ρ.toOuterMeasure {x | (x.2 iStar).isSome}).toReal =
        ∑' x, if (x.2 iStar).isSome then (ρ x).toReal else 0 := by
      rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun _ => by
        rw [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top])]
      exact tsum_congr fun x => by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp
    simp_rw [h1]
    have hsumm (iStar : Fin N) :
        Summable fun x => if (x.2 iStar).isSome then (ρ x).toReal else 0 :=
      Summable.of_nonneg_of_le
        (fun _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hρ_summ
    rw [← Summable.tsum_finsetSum (fun iStar _ => hsumm iStar)]
    have hpt : ∀ x, (∑ iStar : Fin N, if (x.2 iStar).isSome then (ρ x).toReal else 0) ≤
        (ρ x).toReal * (t : ℝ) := fun x => by
      by_cases hx : x ∈ ρ.support
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (merkleDummy_cache_card_le eve t ht x hx)) ENNReal.toReal_nonneg
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
    have htsum1 : (∑' x, (ρ x).toReal) = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _), ρ.tsum_coe, ENNReal.toReal_one]
    calc _ ≤ ∑' x, (ρ x).toReal * (t : ℝ) := Summable.tsum_le_tsum hpt
            (summable_sum fun iStar _ => hsumm iStar) (hρ_summ.mul_right _)
      _ = (t : ℝ) := by rw [tsum_mul_right, htsum1, one_mul]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- **Merkle's Puzzles Eve Hit Bound**: against a uniformly planted shared puzzle `(iStar, kStar)`
among `N` puzzles, any adaptive `t`-query eavesdropper `eve` queries `iStar` with probability at
most `t / N`. -/
theorem merklePuzzles_eve_hit_le {N : ℕ} {Digest α : Type}
    [Fintype Digest] [Nonempty Digest] (hN : 0 < N)
    (eve : ProbOracleComp (ROSpec (Fin N) Digest) α) (t : ℕ) (ht : eve.IsQueryBounded t) :
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    (((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
      (PMF.uniformOfFintype Digest).bind fun kStar =>
        ProbOracleComp.runWith (merkleRealHandler iStar kStar) eve
          (fun _ => none, false)).toOuterMeasure
        {x | let (_, (_, hit)) := x; hit = true}).toReal ≤
      (t : ℝ) / (N : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hset : {x : α × ROCache (Fin N) Digest × Bool | let (_, (_, hit)) := x; hit = true} =
      {x | x.2.2 = true} := by
    ext ⟨_, _, _⟩; rfl
  rw [hset]
  have heq : ((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
      (PMF.uniformOfFintype Digest).bind fun kStar =>
        ProbOracleComp.runWith (merkleRealHandler iStar kStar) eve
          (fun _ => none, false)).toOuterMeasure {x | x.2.2 = true} =
      ((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
        ProbOracleComp.runWith (merkleDummyHandler iStar) eve
          (fun _ => none, false)).toOuterMeasure {x | x.2.2 = true} := by
    simp only [PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun iStar => congrArg _ ?_
    have hbad (kStar : Digest) :
        (ProbOracleComp.runWith (merkleRealHandler iStar kStar) eve
          (fun _ => none, false)).toOuterMeasure {x | x.2.2 = true} =
        (ProbOracleComp.runWith (merkleDummyHandler iStar) eve
          (fun _ => none, false)).toOuterMeasure {x | x.2.2 = true} := by
      rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
      exact (merkle_identicalUntilBad iStar kStar).bad_eq eve (fun _ => none, false)
    simp_rw [hbad, ENNReal.tsum_mul_right, (PMF.uniformOfFintype Digest).tsum_coe, one_mul]
  rw [heq]
  exact merkleDummy_avg_hit_le hN eve t ht

/-- Uniform distribution mass sums to `1` in `ℝ` over any finite nonempty carrier. -/
private theorem sum_uniformOfFintype_toReal (α : Type*) [Fintype α] [Nonempty α] :
    ∑ a : α, ((PMF.uniformOfFintype α) a).toReal = 1 := by
  simp

/-- Expand real and dummy acceptance probabilities as double sums over `(iStar, kStar)`. -/
private theorem merkle_real_dummy_expand {N : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest] [Nonempty (Fin N)]
    (eve : ProbOracleComp (ROSpec (Fin N) Digest) Bool) :
    let uI := PMF.uniformOfFintype (Fin N)
    let uK := PMF.uniformOfFintype Digest
    (((uI.bind fun iStar => uK.bind fun kStar =>
        (ProbOracleComp.runWith (merkleRealHandler iStar kStar) eve
          (fun _ => none, false)).map Prod.fst) true).toReal =
      ∑ iStar : Fin N, ∑ kStar : Digest,
        ((uI iStar).toReal * (uK kStar).toReal) *
          (((ProbOracleComp.runWith (merkleRealHandler iStar kStar) eve
            (fun _ => none, false)).bind fun x => PMF.pure x.1) true).toReal) ∧
    (((uI.bind fun iStar =>
        (ProbOracleComp.runWith (merkleDummyHandler iStar) eve
          (fun _ => none, false)).map Prod.fst) true).toReal =
      ∑ iStar : Fin N, ∑ kStar : Digest,
        ((uI iStar).toReal * (uK kStar).toReal) *
          (((ProbOracleComp.runWith (merkleDummyHandler iStar) eve
            (fun _ => none, false)).bind fun x => PMF.pure x.1) true).toReal) := by
  intro uI uK
  have hK1 := sum_uniformOfFintype_toReal Digest
  constructor
  · rw [PMF.bind_apply, tsum_fintype]
    ennreal_to_real
    refine Finset.sum_congr rfl fun iStar _ => ?_
    rw [PMF.bind_apply, tsum_fintype]
    ennreal_to_real
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]; rfl
  · rw [PMF.bind_apply, tsum_fintype]
    ennreal_to_real
    refine Finset.sum_congr rfl fun iStar _ => ?_
    calc (uI iStar).toReal * (((ProbOracleComp.runWith (merkleDummyHandler iStar) eve
            (fun _ => none, false)).map Prod.fst) true).toReal
        = (uI iStar).toReal * 1 * (((ProbOracleComp.runWith (merkleDummyHandler iStar) eve
            (fun _ => none, false)).bind fun x => PMF.pure x.1) true).toReal := by
          rw [mul_one]; rfl
      _ = _ := by rw [← hK1, Finset.mul_sum, Finset.sum_mul]

/-- **Merkle's Puzzles Distinguishing Bound** (via `IdenticalUntilBad.abs_sub_le`): any adaptive
`t`-query eavesdropper `eve` distinguishes the planted shared-puzzle oracle from an independent
uniform oracle with advantage at most `t / N`. -/
theorem merklePuzzles_eve_distinguish_le {N : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest] (hN : 0 < N)
    (eve : ProbOracleComp (ROSpec (Fin N) Digest) Bool) (t : ℕ) (ht : eve.IsQueryBounded t) :
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    |(((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
        (PMF.uniformOfFintype Digest).bind fun kStar =>
          (ProbOracleComp.runWith (merkleRealHandler iStar kStar) eve
            (fun _ => none, false)).map Prod.fst) true).toReal -
      (((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
        (ProbOracleComp.runWith (merkleDummyHandler iStar) eve
          (fun _ => none, false)).map Prod.fst) true).toReal| ≤
      (t : ℝ) / (N : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let uI := PMF.uniformOfFintype (Fin N)
  let uK := PMF.uniformOfFintype Digest
  have ⟨hreal, hdummy⟩ := merkle_real_dummy_expand (N := N) eve
  have hK1 := sum_uniformOfFintype_toReal Digest
  rw [hreal, hdummy, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ iStar : Fin N, |∑ kStar : Digest, ((uI iStar).toReal * (uK kStar).toReal) *
          ((((ProbOracleComp.runWith (merkleRealHandler iStar kStar) eve
            (fun _ => none, false)).bind fun x => PMF.pure x.1) true).toReal -
          (((ProbOracleComp.runWith (merkleDummyHandler iStar) eve
            (fun _ => none, false)).bind fun x => PMF.pure x.1) true).toReal)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => ?_))
        rw [← Finset.sum_sub_distrib]; congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ iStar : Fin N, ∑ kStar : Digest, ((uI iStar).toReal * (uK kStar).toReal) *
          ((ProbOracleComp.runWith (merkleDummyHandler iStar) eve
            (fun _ => none, false)).toOuterMeasure {x | x.2.2 = true}).toReal := by
        refine Finset.sum_le_sum fun iStar _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun kStar _ => ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        have habs : |(((ProbOracleComp.runWith (merkleRealHandler iStar kStar) eve
              (fun _ => none, false)).bind fun x => PMF.pure x.1) true).toReal -
            (((ProbOracleComp.runWith (merkleDummyHandler iStar) eve
              (fun _ => none, false)).bind fun x => PMF.pure x.1) true).toReal| ≤
            ((ProbOracleComp.runWith (merkleDummyHandler iStar) eve
              (fun _ => none, false)).toOuterMeasure {x | x.2.2 = true}).toReal := by
          have h1 := (merkle_identicalUntilBad iStar kStar).abs_sub_le eve (fun _ => none, false)
            (fun x => PMF.pure x.1) true
          rw [(merkle_identicalUntilBad iStar kStar).bad_eq eve (fun _ => none, false)] at h1
          rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
          exact h1
        exact mul_le_mul_of_nonneg_left habs
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = ((uI.bind fun iStar => ProbOracleComp.runWith (merkleDummyHandler iStar) eve
          (fun _ => none, false)).toOuterMeasure {x | x.2.2 = true}).toReal := by
        rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
        ennreal_to_real
        refine Finset.sum_congr rfl fun iStar _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hK1, mul_one]
    _ ≤ (t : ℝ) / (N : ℝ) := merkleDummy_avg_hit_le hN eve t ht

end Cslib.Crypto.KeyExchange.RandomOracle
