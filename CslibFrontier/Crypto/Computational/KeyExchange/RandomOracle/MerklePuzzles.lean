/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.Model

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Merkle's Puzzles in the Random-Oracle Key-Agreement Model

This module formalizes Merkle's Puzzles (`merklePuzzles`) as an explicit two-turn
`ROMKeyAgreement` protocol over query space `Fin N × Bool` (where `(i, false)` is puzzle `i`'s
public tag and `(i, true)` is puzzle `i`'s secret key) with `q` distinct puzzle queries for Alice
(`2 * q` total queries) and `q` candidate puzzle draws for Bob (`q + 1` total queries), tracking
`#13735`.

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.MerkleMsg`: public transcript messages (`aliceTags`
  broadcasting Alice's `q` puzzle tags and `bobReply` reporting Bob's first matched tag).
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles`: explicit `ROMKeyAgreement` instance over
  `Fin N × Bool → Digest` (`rounds = 2`, `speaker = ![false, true]`, `[NeZero N]`, `[NeZero q]`).
* `Cslib.Crypto.KeyExchange.RandomOracle.merkleRealGame`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merkleIdealGame`: transcript-aware real-or-random
  eavesdropper games passing `(T, kChallenge)` and random-oracle access to `eve`.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_agreement_ge`: honest key-agreement lower
  bound `1 - (1 - q / N) ^ q - 2 * q ^ 2 / |Digest| ≤ P.agreementProb` reusing
  `Cslib.Probability.PMF.toOuterMeasure_iid_exists`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_agreement_ge_half`: whenever `N ≤ q ^ 2`
  and `16 * q ^ 2 ≤ |Digest|`, `1 / 2 ≤ P.agreementProb`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eav_ror_le`: any adaptive `t`-query
  eavesdropper distinguishes the real session key from an independent uniform key with advantage at
  most `t / N`. Note that `Cslib.Crypto.KeyDerivation.roAdvantage_le_mul_guessAdvantage` expects
  `H`-independent side information `info : S → X`, whereas public puzzle tags `H (i, false)`
  correlate with the random oracle so Bob can detect matches in `q` queries without leaking `a` to
  a `0`-query adversary; we therefore prove `≤ t / N` directly via
  `ProbOracleComp.identicalUntilBad_withBadFlag` and `Equiv.Perm (Fin N)` coset symmetry.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. C. Merkle, *Secure communications over insecure channels*][Merkle1978], Communications of
  the ACM, 21(4):294–299, 1978, doi:10.1145/359460.359473.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Protocol Messages, Queries, and `ROMKeyAgreement` Instance -/

/-- Public messages sent in Merkle's Puzzles: Alice broadcasts `q` puzzle tags (`aliceTags`) and
Bob replies with the first matched tag (`bobReply`). -/
inductive MerkleMsg (q : ℕ) (Digest : Type) where
  /-- Alice's `q` public puzzle tags. -/
  | aliceTags (tags : Fin q → Digest)
  /-- Bob's optional matched puzzle tag. -/
  | bobReply (matched : Option Digest)
  deriving DecidableEq

/-- Query a finite family `f : Fin q → Query` sequentially against a random oracle. -/
@[expose] noncomputable def queryFin {Query Digest : Type} :
    {q : ℕ} → (Fin q → Query) → ProbOracleComp (ROSpec Query Digest) (Fin q → Digest)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
    let d₀ ← ProbOracleComp.query (f 0)
    let ds ← queryFin (fun i => f i.succ)
    return Fin.cons d₀ ds

private theorem queryFin_isQueryBounded {Query Digest : Type} :
    ∀ {q : ℕ} (f : Fin q → Query), (queryFin (Digest := Digest) f).IsQueryBounded q
  | 0, _ => OracleComp.IsCostBounded.pure Fin.elim0 0
  | k + 1, f => by
    have hq : ProbOracleComp.IsQueryBounded (queryFin (Digest := Digest) f) (1 + k) := by
      dsimp only [queryFin]
      refine (ProbOracleComp.IsQueryBounded.query (spec := ROSpec Query Digest) (f 0)).bind
        fun d₀ => Eq.mp (congrArg (ProbOracleComp.IsQueryBounded _) (Nat.add_zero k))
          ((queryFin_isQueryBounded (fun i => f i.succ)).bind fun ds =>
            OracleComp.IsCostBounded.pure (Fin.cons d₀ ds : Fin (k + 1) → Digest) 0)
    exact Eq.mp (congrArg (ProbOracleComp.IsQueryBounded _) (Nat.add_comm 1 k)) hq

private theorem eval_run_queryFin {Query Digest : Type} (H : Query → Digest) :
    ∀ {q : ℕ} (f : Fin q → Query),
      ProbComp.eval ((queryFin (Digest := Digest) f).run fun x => pure (H x)) =
        PMF.pure (fun i => H (f i))
  | 0, _ => by
    simp only [queryFin, ProbOracleComp.run_pure, ProbComp.eval_pure]
    exact congrArg PMF.pure (funext fun i => i.elim0)
  | k + 1, f => by
    simp only [queryFin, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      eval_run_queryFin H (fun i => f i.succ)]
    exact congrArg PMF.pure (funext fun i => Fin.cases rfl (fun _ => rfl) i)

/-- Alice's round-0 program: sample `q` distinct puzzle indices `a : Fin q ↪ Fin N`, query their
tags `(a r, false)` and keys `(a r, true)`, and send `aliceTags`. -/
@[expose] noncomputable def merkleAliceRound0 (N q : ℕ) (hle : q ≤ N) (Digest : Type) :
    ProbOracleComp (ROSpec (Fin N × Bool) Digest)
      (MerkleMsg q Digest × Option (Fin q → Digest × Digest)) := do
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let a ← ProbOracleComp.sample (ProbComp.uniform (Fin q ↪ Fin N))
  let tags ← queryFin (fun r => (a r, false))
  let keys ← queryFin (fun r => (a r, true))
  return (.aliceTags tags, some fun r => (tags r, keys r))

private theorem merkleAliceRound0_bounded (N q : ℕ) (hle : q ≤ N) (Digest : Type) :
    (merkleAliceRound0 N q hle Digest).IsQueryBounded (2 * q) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  unfold merkleAliceRound0
  rw [show 2 * q = 0 + (q + (q + 0)) by omega]
  exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
    (queryFin_isQueryBounded _).bind fun tags =>
      (queryFin_isQueryBounded _).bind fun keys =>
        OracleComp.IsCostBounded.pure (MerkleMsg.aliceTags tags, some fun r => (tags r, keys r)) 0

/-- Find Bob's first draw `j : Fin q` whose tag matches some entry of `tags`. -/
@[expose] def findTagMatch {q : ℕ} {Digest : Type} [DecidableEq Digest]
    (tags bTags : Fin q → Digest) : Option (Fin q) :=
  (List.finRange q).find? fun j => decide (∃ r : Fin q, bTags j = tags r)

/-- Bob's round-1 program: sample `q` independent uniform puzzle indices `b : Fin q → Fin N`, query
their tags, look up the first tag match against `aliceTags`, and query the matched secret key. -/
@[expose] noncomputable def merkleBobRound1 (N q : ℕ) [NeZero N] (Digest : Type)
    [DecidableEq Digest] :
    List (MerkleMsg q Digest) → ProbOracleComp (ROSpec (Fin N × Bool) Digest)
      (MerkleMsg q Digest × Option Digest)
  | [.aliceTags tags] => do
    let b ← ProbOracleComp.sample (ProbComp.uniform (Fin q → Fin N))
    let bTags ← queryFin (fun j => (b j, false))
    match findTagMatch tags bTags with
    | some j => do
      let k ← ProbOracleComp.query (b j, true)
      return (.bobReply (some (bTags j)), some k)
    | none => return (.bobReply none, none)
  | _ => pure (.bobReply none, none)

private theorem merkleBobRound1_bounded (N q : ℕ) [NeZero N] (Digest : Type) [DecidableEq Digest]
    (pref : List (MerkleMsg q Digest)) :
    (merkleBobRound1 N q Digest pref).IsQueryBounded (q + 1) := by
  cases pref with
  | nil => exact OracleComp.IsCostBounded.pure _ _
  | cons m rest =>
    cases m with
    | bobReply _ => exact OracleComp.IsCostBounded.pure _ _
    | aliceTags tags =>
      cases rest with
      | cons _ _ => exact OracleComp.IsCostBounded.pure _ _
      | nil =>
        unfold merkleBobRound1
        rw [show q + 1 = 0 + (q + 1) from (Nat.zero_add _).symm]
        refine (ProbOracleComp.IsQueryBounded.sample _).bind fun b => ?_
        refine (queryFin_isQueryBounded _).bind fun bTags => ?_
        cases findTagMatch tags bTags with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some j =>
          rw [show (1 : ℕ) = 1 + 0 from rfl]
          exact (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin N × Bool) Digest)
            (b j, true)).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- **Merkle's Puzzles (`ROMKeyAgreement`)**: 2-turn key-agreement protocol over `N` puzzles with
`q` queries for Alice (`2 * q` total queries) and `q` candidate puzzle draws for Bob (`q + 1`
total queries). When `bobReply` is `none`, Alice derives her first puzzle key `H (a 0, true)` so
the real key stays unrevealed even on honest misses. -/
@[expose] noncomputable def merklePuzzles (N q : ℕ) [NeZero N] [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    ROMKeyAgreement (Fin N × Bool) Digest (MerkleMsg q Digest) Digest where
  rounds := 2
  speaker := ![false, true]
  StateA := Option (Fin q → Digest × Digest)
  StateB := Option Digest
  initA := none
  initB := none
  aliceStep r sA _ :=
    if r.val = 0 then merkleAliceRound0 N q hle Digest else pure (.bobReply none, sA)
  bobStep r sB pref :=
    if r.val = 1 then merkleBobRound1 N q Digest pref else pure (.bobReply none, sB)
  aliceKey sA T :=
    match sA, T with
    | some tbl, [_, .bobReply (some tHit)] =>
        match (List.finRange q).find? fun r => decide ((tbl r).1 = tHit) with
        | some r => (tbl r).2
        | none => (tbl 0).2
    | some tbl, _ => (tbl 0).2
    | none, _ => Classical.arbitrary Digest
  bobKey sB _ := sB.getD (Classical.arbitrary Digest)
  stepBound := ![2 * q, q + 1]
  aliceStep_bounded r _ _ hsp := by
    fin_cases r
    · exact merkleAliceRound0_bounded N q hle Digest
    · exact absurd hsp (by decide)
  bobStep_bounded r _ pref hsp := by
    fin_cases r
    · exact absurd hsp (by decide)
    · exact merkleBobRound1_bounded N q Digest pref

/-! ### Execution Reduction to Pure `(hTag, hKey, a, b)` Sampling -/

/-- Target puzzle index in `Fin N` selected by `(hTag, a, b)`: the matched puzzle index when
`findTagMatch` succeeds, or Alice's first puzzle `a 0` otherwise. -/
private def targetIdx {N q : ℕ} [NeZero q] {Digest : Type} [DecidableEq Digest]
    (hTag : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) : Fin N :=
  let tags := fun r => hTag (a r)
  let bTags := fun j => hTag (b j)
  match findTagMatch tags bTags with
  | some j =>
      match (List.finRange q).find? fun r => decide (tags r = bTags j) with
      | some r => a r
      | none => a 0
  | none => a 0

/-- Public transcript produced by `merklePuzzles` on `(hTag, a, b)`. -/
private def merkleTranscript {N q : ℕ} {Digest : Type} [DecidableEq Digest]
    (hTag : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
    List (MerkleMsg q Digest) :=
  let tags := fun r => hTag (a r)
  let bTags := fun j => hTag (b j)
  match findTagMatch tags bTags with
  | some j => [.aliceTags tags, .bobReply (some (bTags j))]
  | none => [.aliceTags tags, .bobReply none]

/-- Bob's derived key on `(hTag, hKey, a, b)`. -/
private noncomputable def merkleBobKey {N q : ℕ} {Digest : Type} [DecidableEq Digest]
    [Nonempty Digest] (hTag hKey : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
    Digest :=
  match findTagMatch (fun r => hTag (a r)) (fun j => hTag (b j)) with
  | some j => hKey (b j)
  | none => Classical.arbitrary Digest

/-- Split `(Fin N × Bool → Digest)` into tag oracle `hTag` and key oracle `hKey`. -/
private def splitOracleEquiv (N : ℕ) (Digest : Type) :
    (Fin N × Bool → Digest) ≃ (Fin N → Digest) × (Fin N → Digest) where
  toFun H := (fun i => H (i, false), fun i => H (i, true))
  invFun p q := if q.2 then p.2 q.1 else p.1 q.1
  left_inv H := funext fun ⟨_, b⟩ => by cases b <;> rfl
  right_inv _ := Prod.ext rfl rfl

private theorem uniform_splitOracle_bind {N : ℕ} {Digest α : Type}
    [Fintype Digest] [Nonempty Digest] (f : (Fin N × Bool → Digest) → PMF α) :
    (PMF.uniformOfFintype (Fin N × Bool → Digest)).bind f =
      (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
        (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
          f ((splitOracleEquiv N Digest).symm (hTag, hKey)) := by
  relabel_uniform (splitOracleEquiv N Digest) with p
  rw [Equiv.symm_apply_apply]

private theorem eval_runLog_map_fst {Query Digest α : Type}
    (H : Query → Digest) (prog : ProbOracleComp (ROSpec Query Digest) α) :
    (ProbComp.eval (prog.runLog fun q => pure (H q))).map Prod.fst =
      ProbComp.eval (prog.run fun q => pure (H q)) := by
  let logH : Query → StateT (List (Query × Digest)) PMF Digest :=
    fun q log => PMF.pure (H q, log ++ [(q, H q)])
  have hrunLog : ProbComp.eval (prog.runLog fun q => pure (H q)) =
      ProbOracleComp.runWith logH prog [] := by
    rw [ProbOracleComp.runLog, ProbOracleComp.eval_runState]; rfl
  have h := ProbOracleComp.runWith_map_state logH (fun q => StateT.lift (PMF.pure (H q)))
    (fun _ => ()) (fun q s => by simp [logH, StateT.lift]) prog []
  rw [ProbOracleComp.runWith_lift, OracleComp.evalWith_eq_interpret,
    ProbOracleComp.interpret_pure_eq_eval_run] at h
  rw [hrunLog]
  have hmap := congrArg (PMF.map Prod.fst) h
  have hl : PMF.map Prod.fst (PMF.map (fun x : α × List (Query × Digest) => (x.1, ()))
      (ProbOracleComp.runWith logH prog [])) =
      PMF.map Prod.fst (ProbOracleComp.runWith logH prog []) := by
    rw [PMF.map_comp]
    rfl
  have hr : PMF.map Prod.fst (PMF.map (fun x : α => (x, ()))
      (ProbComp.eval (prog.run fun q => pure (H q)))) =
      ProbComp.eval (prog.run fun q => pure (H q)) := by
    rw [PMF.map_comp]; exact PMF.map_id _
  exact hl.symm.trans (hmap.trans hr)

private theorem eval_merkleAliceRound0_map {N q : ℕ} (hle : q ≤ N) (Digest : Type)
    (H : Fin N × Bool → Digest) :
    ProbComp.eval ((merkleAliceRound0 N q hle Digest).run fun x => pure (H x)) =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        PMF.pure (.aliceTags (fun r => H (a r, false)),
          some fun r => (H (a r, false), H (a r, true))) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  simp only [merkleAliceRound0, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    eval_run_queryFin, PMF.pure_bind]

private theorem eval_merkleBobRound1_map {N q : ℕ} [NeZero N] {Digest : Type}
    [DecidableEq Digest] (H : Fin N × Bool → Digest) (tags : Fin q → Digest) :
    ProbComp.eval ((merkleBobRound1 N q Digest [.aliceTags tags]).run fun x => pure (H x)) =
      (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
        match findTagMatch tags (fun j => H (b j, false)) with
        | some j => PMF.pure (.bobReply (some (H (b j, false))), some (H (b j, true)))
        | none => PMF.pure (.bobReply none, none) := by
  simp only [merkleBobRound1, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform, eval_run_queryFin, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  cases findTagMatch tags (fun j => H (b j, false)) with
  | none => simp [ProbComp.eval_pure]
  | some j => simp [ProbOracleComp.run_query, ProbComp.eval_pure]

private theorem merklePuzzles_aliceStep_zero {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [DecidableEq Digest] [Nonempty Digest]
    (sA : (merklePuzzles N q hle Digest).partyState false) (pref : List (MerkleMsg q Digest)) :
    (merklePuzzles N q hle Digest).aliceStep ⟨0, Nat.zero_lt_succ 1⟩ sA pref =
      merkleAliceRound0 N q hle Digest := by
  simp [merklePuzzles]

private theorem merklePuzzles_bobStep_one {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [DecidableEq Digest] [Nonempty Digest]
    (sB : (merklePuzzles N q hle Digest).partyState true) (pref : List (MerkleMsg q Digest)) :
    (merklePuzzles N q hle Digest).bobStep ⟨1, Nat.lt_succ_self 1⟩ sB pref =
      merkleBobRound1 N q Digest pref := by
  simp [merklePuzzles]

private theorem execPrefix_merklePuzzles_round0 {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [DecidableEq Digest] [Nonempty Digest]
    (H : Fin N × Bool → Digest) :
    (ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 1 (@Nat.le_succ 1) H).map
        (fun ⟨T, vA, _⟩ => (T 0, vA.lastState)) =
      ProbComp.eval ((merkleAliceRound0 N q hle Digest).run fun q' => pure (H q')) := by
  have hsp0 : (merklePuzzles N q hle Digest).speaker ⟨0, Nat.zero_lt_succ 1⟩ = false := rfl
  erw [ROMKeyAgreement.execPrefix.eq_2 (merklePuzzles N q hle Digest) H,
    ROMKeyAgreement.execPrefix.eq_1 (merklePuzzles N q hle Digest) H]
  rw [PMF.pure_bind]
  dsimp only [ROMKeyAgreement.partyInit]
  erw [hsp0]
  simp only [ROMKeyAgreement.partyStep, ROMKeyAgreement.activeState, List.ofFn_zero]
  erw [merklePuzzles_aliceStep_zero]
  rw [PMF.map_comp, ← eval_runLog_map_fst H]
  dsimp only [Function.comp_def]
  congr 1

private theorem execPrefix_merklePuzzles_map {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [DecidableEq Digest] [Nonempty Digest]
    (hTag hKey : Fin N → Digest) :
    (ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl
        ((splitOracleEquiv N Digest).symm (hTag, hKey))).map
        (fun ⟨T, vA, vB⟩ => (List.ofFn T,
          (merklePuzzles N q hle Digest).aliceKey vA.lastState (List.ofFn T),
          (merklePuzzles N q hle Digest).bobKey vB.lastState (List.ofFn T))) =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
          PMF.pure (merkleTranscript hTag a b, hKey (targetIdx hTag a b),
            merkleBobKey hTag hKey a b) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let H := (splitOracleEquiv N Digest).symm (hTag, hKey)
  have hsp1 : (merklePuzzles N q hle Digest).speaker ⟨1, Nat.lt_succ_self 1⟩ = true := rfl
  have hcast : (ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl H).map
        (fun ⟨T, vA, vB⟩ => (List.ofFn T,
          (merklePuzzles N q hle Digest).aliceKey vA.lastState (List.ofFn T),
          (merklePuzzles N q hle Digest).bobKey vB.lastState (List.ofFn T))) =
      ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 1
          (@Nat.le_succ 1) H).map (fun ⟨T, vA, _⟩ => (T 0, vA.lastState))).bind fun ⟨m₁, sA⟩ =>
        (ProbComp.eval ((merkleBobRound1 N q Digest [m₁]).run fun q' => pure (H q'))).map
          fun ⟨m₂, sB'⟩ => ([m₁, m₂], (merklePuzzles N q hle Digest).aliceKey sA [m₁, m₂],
            (merklePuzzles N q hle Digest).bobKey sB' [m₁, m₂]) := by
    erw [ROMKeyAgreement.execPrefix.eq_2 (merklePuzzles N q hle Digest) H]
    rw [PMF.map_bind, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨T₁, vA₁, vB₁⟩ _ => ?_
    have hlist : List.ofFn T₁ = [T₁ 0] := by simp [List.ofFn_succ]
    dsimp only
    erw [hsp1]
    simp only [ROMKeyAgreement.partyStep, ROMKeyAgreement.activeState, hlist]
    erw [merklePuzzles_bobStep_one]
    simp only [← eval_runLog_map_fst H, PMF.map_comp, Function.comp_def,
      ROMKeyAgreement.PartyRun.lastState]
    congr 1
  rw [hcast]
  erw [execPrefix_merklePuzzles_round0 hle H]
  rw [eval_merkleAliceRound0_map]
  dsimp only
  erw [PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  erw [PMF.pure_bind]
  simp only [eval_merkleBobRound1_map, PMF.map_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  have hHt (i : Fin N) : H (i, false) = hTag i := rfl
  have hHk (i : Fin N) : H (i, true) = hKey i := rfl
  cases hf : findTagMatch (fun r => hTag (a r)) (fun j => hTag (b j)) with
  | none =>
    simp only [hHt, hHk, hf, PMF.pure_map, merklePuzzles, merkleTranscript, targetIdx,
      merkleBobKey, Option.getD_none]
  | some j =>
    simp only [hHt, hHk, hf, PMF.pure_map, merklePuzzles, merkleTranscript, targetIdx,
      merkleBobKey, Option.getD_some]
    cases (List.finRange q).find? fun r => decide (hTag (a r) = hTag (b j)) <;> rfl

/-! ### Honest Agreement Bound (`toOuterMeasure_iid_exists` + Tag Collision Union Bound) -/

private theorem merkle_agree_of_hit_and_noColl {N q : ℕ} [NeZero q] {Digest : Type}
    [DecidableEq Digest] [Nonempty Digest]
    (hTag hKey : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N)
    (hhit : ∃ j : Fin q, b j ∈ Set.range a)
    (hcollA : ∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → hTag (a r₁) ≠ hTag (a r₂))
    (hcollAB : ∀ r₁ r₂ : Fin q, a r₁ ≠ b r₂ → hTag (a r₁) ≠ hTag (b r₂)) :
    hKey (targetIdx hTag a b) = merkleBobKey hTag hKey a b := by
  rcases hhit with ⟨j₀, r₀, hr₀⟩
  have hsome : (findTagMatch (fun r => hTag (a r)) (fun j => hTag (b j))).isSome := by
    rw [findTagMatch, List.find?_isSome]
    exact ⟨j₀, List.mem_finRange j₀, decide_eq_true ⟨r₀, congrArg hTag hr₀.symm⟩⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨j, hj⟩
  unfold findTagMatch at hj
  have hr_ex : ∃ r : Fin q, hTag (b j) = hTag (a r) := by simpa using List.find?_some hj
  rcases hr_ex with ⟨r, hr⟩
  have hba : b j = a r := by
    by_contra hne
    exact hcollAB r j (Ne.symm hne) hr.symm
  have hfindR : ((List.finRange q).find? fun r' => decide (hTag (a r') = hTag (b j))).isSome := by
    rw [List.find?_isSome]
    exact ⟨r, List.mem_finRange r, decide_eq_true hr.symm⟩
  rcases Option.isSome_iff_exists.mp hfindR with ⟨r', hr'⟩
  have heq_tag : hTag (a r') = hTag (b j) := by simpa using List.find?_some hr'
  have hr_eq : r' = r := by
    by_contra hne
    exact hcollA r' r hne (heq_tag.trans hr)
  subst hr_eq
  have hj' : findTagMatch (fun r => hTag (a r)) (fun j => hTag (b j)) = some j := hj
  simp only [targetIdx, merkleBobKey, hj', hr']
  rw [hba]

private theorem uniform_tag_pair_coll_eq {N : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest] {u v : Fin N} (huv : u ≠ v) :
    (PMF.uniformOfFintype (Fin N → Digest)).toOuterMeasure {hTag | hTag u = hTag v} =
      (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
  classical
  rw [← Cslib.Probability.PMF.bind_pure_decide_apply_true,
    Cslib.Probability.PMF.bind_uniformOfFintype_update u, PMF.bind_comm, PMF.bind_apply]
  simp_rw [Function.update_self, Function.update_of_ne huv.symm,
    Cslib.Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply]
  rw [ENNReal.tsum_mul_right, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

private theorem noTagColl_fail_le {N q : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
    (PMF.uniformOfFintype (Fin N → Digest)).toOuterMeasure
        {hTag | ¬ ((∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → hTag (a r₁) ≠ hTag (a r₂)) ∧
          (∀ r₁ r₂ : Fin q, a r₁ ≠ b r₂ → hTag (a r₁) ≠ hTag (b r₂)))} ≤
      ((2 * q ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) := by
  classical
  let E₁ : Fin q × Fin q → Set (Fin N → Digest) := fun p =>
    if p.1 ≠ p.2 then {hTag | hTag (a p.1) = hTag (a p.2)} else ∅
  let E₂ : Fin q × Fin q → Set (Fin N → Digest) := fun p =>
    if a p.1 ≠ b p.2 then {hTag | hTag (a p.1) = hTag (b p.2)} else ∅
  have hsub : {hTag : Fin N → Digest |
      ¬ ((∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → hTag (a r₁) ≠ hTag (a r₂)) ∧
        (∀ r₁ r₂ : Fin q, a r₁ ≠ b r₂ → hTag (a r₁) ≠ hTag (b r₂)))} ⊆
      (⋃ p : Fin q × Fin q, E₁ p) ∪ (⋃ p : Fin q × Fin q, E₂ p) := by
    intro hTag hnot
    rw [Set.mem_ofPred_eq, not_and_or] at hnot
    rcases hnot with h1 | h2
    · push Not at h1; rcases h1 with ⟨r₁, r₂, hne, heq⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨(r₁, r₂), by simp [E₁, hne, heq]⟩)
    · push Not at h2; rcases h2 with ⟨r₁, r₂, hne, heq⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨(r₁, r₂), by simp [E₂, hne, heq]⟩)
  let μ := PMF.uniformOfFintype (Fin N → Digest)
  calc μ.toOuterMeasure _
      ≤ μ.toOuterMeasure ((⋃ p, E₁ p) ∪ (⋃ p, E₂ p)) := MeasureTheory.measure_mono hsub
    _ ≤ (∑ p : Fin q × Fin q, μ.toOuterMeasure (E₁ p)) +
          ∑ p : Fin q × Fin q, μ.toOuterMeasure (E₂ p) :=
        (MeasureTheory.measure_union_le _ _).trans
          (add_le_add (MeasureTheory.measure_iUnion_fintype_le _ _)
            (MeasureTheory.measure_iUnion_fintype_le _ _))
    _ ≤ (∑ _ : Fin q × Fin q, (Fintype.card Digest : ℝ≥0∞)⁻¹) +
          ∑ _ : Fin q × Fin q, (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
        refine add_le_add (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum fun p _ => ?_)
        · dsimp only [E₁]; split_ifs with h
          · exact le_of_eq (uniform_tag_pair_coll_eq (a.injective.ne h))
          · simp
        · dsimp only [E₂]; split_ifs with h
          · exact le_of_eq (uniform_tag_pair_coll_eq h)
          · simp
    _ = ((2 * q ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          ENNReal.div_eq_inv_mul, sq]
        ring

private theorem bob_miss_prob_eq {N q : ℕ} [NeZero N] (hle : q ≤ N) (a : Fin q ↪ Fin N) :
    (PMF.uniformOfFintype (Fin q → Fin N)).toOuterMeasure
        {b : Fin q → Fin N | ¬ ∃ j : Fin q, b j ∈ Set.range a} =
      ENNReal.ofReal ((1 - (q : ℝ) / (N : ℝ)) ^ q) := by
  have h1 := Cslib.Probability.PMF.toOuterMeasure_iid_exists
    (PMF.uniformOfFintype (Fin N)) (Set.range a) q
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
    (Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Fin N)) q)
    {v : Fin q → Fin N | ∃ j : Fin q, v j ∈ Set.range a}
  have hhit : (PMF.uniformOfFintype (Fin N)).toOuterMeasure (Set.range a) =
      (q : ℝ≥0∞) / (N : ℝ≥0∞) := by
    classical
    rw [PMF.toOuterMeasure_uniformOfFintype]
    have hcard : (Finset.univ.filter fun x : Fin N => x ∈ Set.range a).card = q := by
      rw [show (Finset.univ.filter fun x : Fin N => x ∈ Set.range a) = Finset.univ.image a from by
        ext x; simp]
      rw [Finset.card_image_of_injective _ a.injective, Finset.card_univ, Fintype.card_fin]
    rw [hcard, Fintype.card_fin, ENNReal.div_eq_inv_mul, mul_comm]
  rw [h1, hhit] at hcompl
  have hqN : (q : ℝ≥0∞) / (N : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
      (Or.inl (ENNReal.natCast_ne_top N))]
    simp [Nat.cast_le.mpr hle]
  have hpow : (1 - (q : ℝ≥0∞) / (N : ℝ≥0∞)) ^ q ≤ 1 :=
    pow_le_one₀ (by positivity) tsub_le_self
  have hmiss : (Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Fin N)) q).toOuterMeasure
      {v | ∃ j, v j ∈ Set.range a}ᶜ = (1 - (q : ℝ≥0∞) / (N : ℝ≥0∞)) ^ q := by
    rw [add_comm] at hcompl
    have heq := ENNReal.eq_sub_of_add_eq (ENNReal.sub_ne_top ENNReal.one_ne_top) hcompl
    rw [heq, ENNReal.sub_sub_cancel ENNReal.one_ne_top hpow]
  rw [← Cslib.Probability.PMF.iid_uniformOfFintype (α := Fin N) q,
    show {b : Fin q → Fin N | ¬ ∃ j : Fin q, b j ∈ Set.range a} =
      {v | ∃ j, v j ∈ Set.range a}ᶜ from rfl, hmiss]
  have hsubR : (1 : ℝ≥0∞) - (q : ℝ≥0∞) / (N : ℝ≥0∞) = ENNReal.ofReal (1 - (q : ℝ) / (N : ℝ)) := by
    have hdiv : (q : ℝ≥0∞) / (N : ℝ≥0∞) = ENNReal.ofReal ((q : ℝ) / (N : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (NeZero.pos N)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hnonneg : 0 ≤ (q : ℝ) / (N : ℝ) := by positivity
    rw [hdiv, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hnonneg]
  rw [hsubR, ← ENNReal.ofReal_pow (by
    have hqle : (q : ℝ) ≤ N := by exact_mod_cast hle
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    linarith [(div_le_one hNpos).mpr hqle])]

private theorem agreementProb_eq_one_sub_disagree {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    1 - (merklePuzzles N q hle Digest).agreementProb =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      (((PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
            (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
              PMF.pure (decide (hKey (targetIdx hTag a b) ≠ merkleBobKey hTag hKey a b)))
        true).toReal := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  classical
  let P := merklePuzzles N q hle Digest
  let μA := PMF.uniformOfFintype (Fin q ↪ Fin N)
  let μB := PMF.uniformOfFintype (Fin q → Fin N)
  let μT := PMF.uniformOfFintype (Fin N → Digest)
  let μK := PMF.uniformOfFintype (Fin N → Digest)
  let S : Set ((Fin P.rounds → MerkleMsg q Digest) ×
      ROMKeyAgreement.PartyRun P false P.rounds le_rfl ×
      ROMKeyAgreement.PartyRun P true P.rounds le_rfl) :=
    {x | let (T, vA, vB) := x
      P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T)}
  have hcompl : 1 - P.agreementProb = (P.jointFullLaw.toOuterMeasure Sᶜ).toReal :=
    (eq_sub_of_add_eq' (Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      P.jointFullLaw S)).symm
  rw [hcompl, ← Cslib.Probability.PMF.bind_pure_decide_apply_true]
  congr 1
  unfold ROMKeyAgreement.jointFullLaw
  simp only [uniform_splitOracle_bind, PMF.bind_bind]
  have hstep (hTag hKey : Fin N → Digest) :
      ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl
        ((splitOracleEquiv N Digest).symm (hTag, hKey))).bind fun ⟨T, vA, vB⟩ =>
          PMF.pure (decide ((⟨T, vA, vB⟩ : _ × _ × _) ∈ Sᶜ))) =
        μA.bind fun a => μB.bind fun b =>
          PMF.pure (decide (hKey (targetIdx hTag a b) ≠ merkleBobKey hTag hKey a b)) := by
    have hmap : ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl
        ((splitOracleEquiv N Digest).symm (hTag, hKey))).bind fun ⟨T, vA, vB⟩ =>
          PMF.pure (decide ((⟨T, vA, vB⟩ : _ × _ × _) ∈ Sᶜ))) =
        ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl
          ((splitOracleEquiv N Digest).symm (hTag, hKey))).map
            (fun ⟨T, vA, vB⟩ => (List.ofFn T,
              (merklePuzzles N q hle Digest).aliceKey vA.lastState (List.ofFn T),
              (merklePuzzles N q hle Digest).bobKey vB.lastState (List.ofFn T)))).bind
            fun ⟨_, kA, kB⟩ => PMF.pure (decide (kA ≠ kB)) := by
      rw [PMF.bind_map]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨T, vA, vB⟩ _ => ?_
      have hT : List.ofFn T = [T 0, T 1] := by simp [List.ofFn_succ]
      have hiff : ((T, vA, vB) ∈ Sᶜ) ↔
          ((merklePuzzles N q hle Digest).aliceKey vA.lastState [T 0, T 1] ≠
            (merklePuzzles N q hle Digest).bobKey vB.lastState [T 0, T 1]) := by
        dsimp only [S, P]
        erw [Set.mem_compl_iff, Set.mem_ofPred_eq, hT]
        rfl
      dsimp only [Function.comp_def]
      erw [decide_eq_decide.mpr hiff, hT]
    rw [hmap, execPrefix_merklePuzzles_map hle hTag hKey]
    simp only [PMF.bind_bind, PMF.pure_bind]
    rfl
  trans ((μT.bind fun hTag => μK.bind fun hKey => μA.bind fun a => μB.bind fun b =>
      PMF.pure (decide (hKey (targetIdx hTag a b) ≠ merkleBobKey hTag hKey a b))) true)
  · exact congrArg (· true) (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hTag _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hKey _ => hstep hTag hKey)
  · congr 1
    simp_rw [PMF.bind_comm μK μA]
    rw [PMF.bind_comm μT μA]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    simp_rw [PMF.bind_comm μK μB]
    exact PMF.bind_comm μT μB _

private theorem merkle_disagree_prob_le {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
    (((PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
      (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
        (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
            PMF.pure (decide (hKey (targetIdx hTag a b) ≠ merkleBobKey hTag hKey a b))) true) ≤
      ENNReal.ofReal ((1 - (q : ℝ) / (N : ℝ)) ^ q) +
        ((2 * q ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let μA := PMF.uniformOfFintype (Fin q ↪ Fin N)
  let μB := PMF.uniformOfFintype (Fin q → Fin N)
  let μT := PMF.uniformOfFintype (Fin N → Digest)
  let μK := PMF.uniformOfFintype (Fin N → Digest)
  let goodTag (a : Fin q ↪ Fin N) (b : Fin q → Fin N) (hTag : Fin N → Digest) : Prop :=
    (∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → hTag (a r₁) ≠ hTag (a r₂)) ∧
      (∀ r₁ r₂ : Fin q, a r₁ ≠ b r₂ → hTag (a r₁) ≠ hTag (b r₂))
  simp only [PMF.bind_apply]
  calc ∑' a, μA a * ∑' b, μB b * ∑' hTag, μT hTag * ∑' hKey, μK hKey *
        PMF.pure (decide (hKey (targetIdx hTag a b) ≠ merkleBobKey hTag hKey a b)) true
      ≤ ∑' a, μA a * ∑' b, μB b * ∑' hTag, μT hTag *
          (if ¬ (∃ j, b j ∈ Set.range a) ∨ ¬ goodTag a b hTag then 1 else 0) := by
        refine tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (tsum_le_tsum fun b =>
          mul_le_mul_of_nonneg_left (tsum_le_tsum fun hTag =>
            mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) zero_le
        by_cases hbad : ¬ (∃ j, b j ∈ Set.range a) ∨ ¬ goodTag a b hTag
        · simp only [hbad, ↓reduceIte]
          exact (tsum_le_tsum fun hKey => mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _)
            zero_le).trans_eq (by simpa [tsum_fintype] using μK.tsum_coe)
        · simp only [hbad, ↓reduceIte]
          push Not at hbad
          refine (tsum_le_tsum fun hKey => ?_).trans_eq tsum_zero
          simp [merkle_agree_of_hit_and_noColl hTag hKey a b hbad.1 hbad.2.1 hbad.2.2]
    _ ≤ ∑' a, μA a * (ENNReal.ofReal ((1 - (q : ℝ) / (N : ℝ)) ^ q) +
          ((2 * q ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞)) := by
        refine tsum_le_tsum fun a => mul_le_mul_of_nonneg_left ?_ zero_le
        calc ∑' b, μB b * ∑' hTag, μT hTag *
              (if ¬ (∃ j, b j ∈ Set.range a) ∨ ¬ goodTag a b hTag then 1 else 0)
            ≤ ∑' b, μB b * ((if ¬ ∃ j, b j ∈ Set.range a then 1 else 0) +
                μT.toOuterMeasure {hTag | ¬ goodTag a b hTag}) := by
              refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
              by_cases hb : ∃ j, b j ∈ Set.range a
              · simp only [hb, not_true_eq_false, false_or, ↓reduceIte, zero_add,
                  PMF.toOuterMeasure_apply]
                refine le_of_eq (tsum_congr fun hTag => ?_)
                by_cases hc : goodTag a b hTag
                · simp only [hc, not_true_eq_false, ↓reduceIte, mul_zero]
                  exact (Set.indicator_of_notMem (not_not.mpr hc) _).symm
                · simp only [hc, not_false_eq_true, ↓reduceIte, mul_one]
                  exact (Set.indicator_of_mem hc _).symm
              · simp only [hb, not_false_eq_true, true_or, ↓reduceIte, mul_one]
                exact le_add_of_le_of_nonneg (le_of_eq μT.tsum_coe) zero_le
          _ ≤ ∑' b, μB b * ((if ¬ ∃ j, b j ∈ Set.range a then 1 else 0) +
                ((2 * q ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞)) :=
              tsum_le_tsum fun b => mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (noTagColl_fail_le a b)) zero_le
          _ = ENNReal.ofReal ((1 - (q : ℝ) / (N : ℝ)) ^ q) +
                ((2 * q ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) := by
              simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, μB.tsum_coe, one_mul]
              rw [← bob_miss_prob_eq hle a, PMF.toOuterMeasure_apply]
              refine congrArg (· + _) (tsum_congr fun b => ?_)
              by_cases hb : ∃ j, b j ∈ Set.range a
              · simp only [hb, not_true_eq_false, ↓reduceIte, mul_zero]
                exact (Set.indicator_of_notMem (not_not.mpr hb) _).symm
              · simp only [hb, not_false_eq_true, ↓reduceIte, mul_one, μB]
                exact (Set.indicator_of_mem hb _).symm
    _ = ENNReal.ofReal ((1 - (q : ℝ) / (N : ℝ)) ^ q) +
          ((2 * q ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, μA.tsum_coe, one_mul]

/-- **Merkle's Puzzles Honest Agreement Lower Bound**:
`(merklePuzzles N q hle Digest).agreementProb ≥ 1 - (1 - q / N) ^ q - 2 * q ^ 2 / |Digest|`. -/
theorem merklePuzzles_agreement_ge {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    1 - (1 - (q : ℝ) / (N : ℝ)) ^ q - (2 * (q : ℝ) ^ 2) / (Fintype.card Digest : ℝ) ≤
      (merklePuzzles N q hle Digest).agreementProb := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  have hpow_nn : 0 ≤ (1 - (q : ℝ) / (N : ℝ)) ^ q := pow_nonneg (by
    have hqle : (q : ℝ) ≤ N := by exact_mod_cast hle
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    linarith [(div_le_one hNpos).mpr hqle]) q
  have hbound : (((PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
      (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
        (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
            PMF.pure (decide (hKey (targetIdx hTag a b) ≠ merkleBobKey hTag hKey a b))) true) ≤
      ENNReal.ofReal ((1 - (q : ℝ) / (N : ℝ)) ^ q +
        (2 * (q : ℝ) ^ 2) / (Fintype.card Digest : ℝ)) := by
    refine (merkle_disagree_prob_le hle (Digest := Digest)).trans_eq ?_
    rw [ENNReal.ofReal_add hpow_nn (by positivity),
      ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num)]
    norm_cast
  have hreal : 1 - (merklePuzzles N q hle Digest).agreementProb ≤
      (1 - (q : ℝ) / (N : ℝ)) ^ q + (2 * (q : ℝ) ^ 2) / (Fintype.card Digest : ℝ) := by
    rw [agreementProb_eq_one_sub_disagree hle]
    ennreal_to_real using hbound
  linarith

/-- Whenever `N ≤ q ^ 2` and `16 * q ^ 2 ≤ |Digest|`, Merkle's Puzzles achieves honest key
agreement probability at least `1 / 2`. -/
theorem merklePuzzles_agreement_ge_half {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    (hsq : N ≤ q ^ 2) {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (hdig : 16 * q ^ 2 ≤ Fintype.card Digest) :
    1 / 2 ≤ (merklePuzzles N q hle Digest).agreementProb := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hqle : (q : ℝ) ≤ N := by exact_mod_cast hle
  have hbase_nn : 0 ≤ 1 - (q : ℝ) / (N : ℝ) := by linarith [(div_le_one hNpos).mpr hqle]
  have hexp : 1 - (q : ℝ) / (N : ℝ) ≤ Real.exp (-((q : ℝ) / (N : ℝ))) := by
    linarith [Real.add_one_le_exp (-((q : ℝ) / (N : ℝ)))]
  have hpow : (1 - (q : ℝ) / (N : ℝ)) ^ q ≤ Real.exp (-1) := by
    calc (1 - (q : ℝ) / (N : ℝ)) ^ q
        ≤ (Real.exp (-((q : ℝ) / (N : ℝ)))) ^ q := pow_le_pow_left₀ hbase_nn hexp q
      _ = Real.exp ((q : ℝ) * (-((q : ℝ) / (N : ℝ)))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          have hsqR : (N : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hsq
          have hdiv : (1 : ℝ) ≤ (q : ℝ) ^ 2 / (N : ℝ) := (one_le_div hNpos).mpr hsqR
          linarith [show (q : ℝ) * (-((q : ℝ) / (N : ℝ))) = -((q : ℝ) ^ 2 / (N : ℝ)) by ring]
  have he8 : Real.exp (-1) < 3 / 8 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have hcoll : (2 * (q : ℝ) ^ 2) / (Fintype.card Digest : ℝ) ≤ 1 / 8 := by
    have hcard_pos : (0 : ℝ) < Fintype.card Digest := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_div_iff₀ hcard_pos (by norm_num)]
    cast_linarith [hdig]
  linarith [merklePuzzles_agreement_ge hle (Digest := Digest)]

/-! ### Transcript-Aware ROR Security (`IdenticalUntilBad` + `Equiv.Perm` Coset Symmetry) -/

/-- Real ROR eavesdropper game for `merklePuzzles`: run honest parties against `H`, then run
`eve T kAlice` against the same `H`. -/
@[expose] noncomputable def merkleRealGame (N q : ℕ) [NeZero N] [NeZero q] (hle : q ≤ N)
    (Digest : Type) [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Fin N × Bool → Digest)).bind fun H =>
    (ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl H).bind
      fun ⟨T, vA, _⟩ =>
        ProbComp.eval ((eve (List.ofFn T)
          ((merklePuzzles N q hle Digest).aliceKey vA.lastState (List.ofFn T))).run
          fun q' => pure (H q'))

/-- Ideal ROR eavesdropper game for `merklePuzzles`: run honest parties against `H`, draw an
independent uniform key `kRand`, then run `eve T kRand` against `H`. -/
@[expose] noncomputable def merkleIdealGame (N q : ℕ) [NeZero N] [NeZero q] (hle : q ≤ N)
    (Digest : Type) [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Fin N × Bool → Digest)).bind fun H =>
    (ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl H).bind
      fun ⟨T, _, _⟩ =>
        (PMF.uniformOfFintype Digest).bind fun kRand =>
          ProbComp.eval ((eve (List.ofFn T) kRand).run fun q' => pure (H q'))

private noncomputable def keyHitHandler {N : ℕ} {Digest : Type}
    (H : Fin N × Bool → Digest) (iStar : Fin N) :
    (q : Fin N × Bool) → StateT (Unit × Bool) PMF Digest :=
  OracleComp.withBadFlag fun q _ => PMF.pure (H q, ((), decide (q.1 = iStar)))

private theorem keyHitHandler_identicalUntilBad {N : ℕ} {Digest : Type}
    (H : Fin N × Bool → Digest) (iStar : Fin N) (kRand : Digest) :
    ProbOracleComp.IdenticalUntilBad
      (keyHitHandler (Function.update H (iStar, true) kRand) iStar)
      (keyHitHandler H iStar) OracleComp.FlagBad := by
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q _ _ _ => ?_
  by_cases hq : q.1 = iStar
  · simp [hq]
  · have hq' : q ≠ (iStar, true) := fun h => hq (congrArg Prod.fst h)
    simp [hq, Function.update_of_ne hq']

private theorem runWith_keyHitHandler_map_fst {N : ℕ} {Digest α : Type}
    (H : Fin N × Bool → Digest) (iStar : Fin N)
    (prog : ProbOracleComp (ROSpec (Fin N × Bool) Digest) α) :
    (ProbOracleComp.runWith (keyHitHandler H iStar) prog ((), false)).map Prod.fst =
      ProbComp.eval (prog.run fun q => pure (H q)) := by
  have h := ProbOracleComp.runWith_map_state (keyHitHandler H iStar)
    (fun q => StateT.lift (PMF.pure (H q))) (fun _ => ())
    (fun q ⟨_, _⟩ => by simp [keyHitHandler, OracleComp.withBadFlag, StateT.lift]) prog ((), false)
  rw [ProbOracleComp.runWith_lift, OracleComp.evalWith_eq_interpret,
    ProbOracleComp.interpret_pure_eq_eval_run] at h
  have hmap := congrArg (PMF.map Prod.fst) h
  have hl : PMF.map Prod.fst (PMF.map (fun x : α × Unit × Bool => (x.1, ()))
      (ProbOracleComp.runWith (keyHitHandler H iStar) prog ((), false))) =
      PMF.map Prod.fst (ProbOracleComp.runWith (keyHitHandler H iStar) prog ((), false)) := by
    rw [PMF.map_comp]
    rfl
  have hr : PMF.map Prod.fst (PMF.map (fun x : α => (x, ()))
      (ProbComp.eval (prog.run fun q => pure (H q)))) =
      ProbComp.eval (prog.run fun q => pure (H q)) := by
    rw [PMF.map_comp]; exact PMF.map_id _
  exact hl.symm.trans (hmap.trans hr)

private def permCoset {N : ℕ} (seen : Finset (Fin N)) (π₀ : Equiv.Perm (Fin N)) :
    Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun π => ∀ x ∈ seen, π x = π₀ x

private theorem permCoset_nonempty {N : ℕ} (seen : Finset (Fin N)) (π₀ : Equiv.Perm (Fin N)) :
    (permCoset seen π₀).Nonempty :=
  ⟨π₀, by simp [permCoset]⟩

private def permExtend {N : ℕ} (π₀ : Equiv.Perm (Fin N)) (j u : Fin N) : Equiv.Perm (Fin N) :=
  Equiv.swap (π₀ j) u * π₀

private theorem permExtend_apply_mem {N : ℕ} (seen : Finset (Fin N)) (π₀ : Equiv.Perm (Fin N))
    {j u x : Fin N} (hj : j ∉ seen) (hu : u ∉ seen.image π₀) (hx : x ∈ seen) :
    permExtend π₀ j u x = π₀ x := by
  have h1 : π₀ x ≠ π₀ j := fun h => hj (π₀.injective h ▸ hx)
  have h2 : π₀ x ≠ u := fun h => hu (Finset.mem_image.mpr ⟨x, hx, h⟩)
  simp [permExtend, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem permExtend_apply_self {N : ℕ} (π₀ : Equiv.Perm (Fin N)) (j u : Fin N) :
    permExtend π₀ j u j = u := by
  simp [permExtend, Equiv.Perm.mul_apply]

private theorem permCoset_fiber_card_eq {N : ℕ} (seen : Finset (Fin N))
    (π₀ : Equiv.Perm (Fin N)) (j : Fin N) (u v : Fin N)
    (hu : u ∉ seen.image π₀) (hv : v ∉ seen.image π₀) :
    ((permCoset seen π₀).filter fun π => π j = u).card =
      ((permCoset seen π₀).filter fun π => π j = v).card := by
  refine Finset.card_bij (fun π _ => Equiv.swap u v * π) (fun π hπ => ?_)
    (fun _ _ _ _ h => mul_left_cancel h) (fun π hπ => ?_)
  · rcases Finset.mem_filter.mp hπ with ⟨hπS, hπj⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, ?_⟩
    · have hx' : π x = π₀ x := (Finset.mem_filter.mp hπS).2 x hx
      have h1 : π x ≠ u := fun h => hu (Finset.mem_image.mpr ⟨x, hx, hx'.symm.trans h⟩)
      have h2 : π x ≠ v := fun h => hv (Finset.mem_image.mpr ⟨x, hx, hx'.symm.trans h⟩)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, hx']
    · simp [Equiv.Perm.mul_apply, hπj]
  · refine ⟨Equiv.swap u v * π, ?_, by ext x; simp⟩
    rcases Finset.mem_filter.mp hπ with ⟨hπS, hπj⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, ?_⟩
    · have hx' : π x = π₀ x := (Finset.mem_filter.mp hπS).2 x hx
      have h1 : π x ≠ u := fun h => hu (Finset.mem_image.mpr ⟨x, hx, hx'.symm.trans h⟩)
      have h2 : π x ≠ v := fun h => hv (Finset.mem_image.mpr ⟨x, hx, hx'.symm.trans h⟩)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, hx']
    · simp [Equiv.Perm.mul_apply, hπj]

private theorem uniformOfFinset_mul_sum {α : Type*} [Fintype α]
    (s : Finset α) (hs : s.Nonempty) (f : α → ℝ≥0∞) :
    ∑ x : α, (PMF.uniformOfFinset s hs) x * f x = ∑ x ∈ s, (s.card : ℝ≥0∞)⁻¹ * f x := by
  classical
  simp_rw [PMF.uniformOfFinset_apply, ite_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext x
  simp

private theorem permCoset_rem_nonempty {N : ℕ} (seen : Finset (Fin N))
    (π₀ : Equiv.Perm (Fin N)) (j : Fin N) (hj : j ∉ seen) :
    (Finset.univ \ seen.image π₀).Nonempty :=
  ⟨π₀ j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
    rcases Finset.mem_image.mp h with ⟨x, hx, heq⟩
    exact hj (π₀.injective heq ▸ hx)⟩⟩

private theorem uniformOfFinset_permCoset_split {N : ℕ} (seen : Finset (Fin N))
    (π₀ : Equiv.Perm (Fin N)) (j : Fin N) (hj : j ∉ seen) {α : Type}
    (g : Equiv.Perm (Fin N) → PMF α) :
    (PMF.uniformOfFinset (permCoset seen π₀) (permCoset_nonempty seen π₀)).bind g =
      (PMF.uniformOfFinset (Finset.univ \ seen.image π₀)
          (permCoset_rem_nonempty seen π₀ j hj)).bind fun u =>
        (PMF.uniformOfFinset (permCoset (insert j seen) (permExtend π₀ j u))
          (permCoset_nonempty _ _)).bind g := by
  let S := permCoset seen π₀
  let rem := Finset.univ \ seen.image π₀
  let fiber : Fin N → Finset (Equiv.Perm (Fin N)) := fun u => S.filter fun π => π j = u
  have hfib_eq (u : Fin N) (hu : u ∈ rem) :
      fiber u = permCoset (insert j seen) (permExtend π₀ j u) := by
    have hu' : u ∉ seen.image π₀ := (Finset.mem_sdiff.mp hu).2
    ext π
    simp only [fiber, Finset.mem_filter, permCoset, Finset.mem_univ, true_and, S,
      Finset.mem_insert, forall_eq_or_imp, permExtend_apply_self]
    exact ⟨fun ⟨hs, hju⟩ => ⟨hju, fun x hx => (hs x hx).trans
      (permExtend_apply_mem seen π₀ hj hu' hx).symm⟩,
      fun ⟨hju, hs⟩ => ⟨fun x hx => (hs x hx).trans (permExtend_apply_mem seen π₀ hj hu' hx),
        hju⟩⟩
  have hbi : rem.biUnion fiber = S := by
    ext π
    simp only [Finset.mem_biUnion, fiber, Finset.mem_filter, rem, Finset.mem_sdiff,
      Finset.mem_univ, true_and, S, permCoset]
    refine ⟨fun ⟨_, _, hπ, _⟩ => hπ, fun hπ => ⟨π j, ?_, hπ, rfl⟩⟩
    rw [Finset.mem_image]
    rintro ⟨x, hx, heq⟩
    exact hj (π.injective ((hπ x hx).trans heq) ▸ hx)
  have hdisj : Set.PairwiseDisjoint (rem : Set (Fin N)) fiber := fun u _ v _ huv =>
    Finset.disjoint_filter.mpr fun π _ hu hv => huv (hu.symm.trans hv)
  let u₀ : Fin N := π₀ j
  have hu₀ : u₀ ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
    rcases Finset.mem_image.mp h with ⟨x, hx, heq⟩
    exact hj (π₀.injective heq ▸ hx)⟩
  have hS_card : S.card = rem.card * (fiber u₀).card := by
    rw [← hbi, Finset.card_biUnion hdisj]
    exact (Finset.sum_congr rfl fun u hu => permCoset_fiber_card_eq seen π₀ j u u₀
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hu₀).2).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  have hrem_ne : rem.Nonempty := ⟨u₀, hu₀⟩
  ext a
  simp only [PMF.bind_apply, tsum_fintype]
  calc ∑ π : Equiv.Perm (Fin N), (PMF.uniformOfFinset S (permCoset_nonempty seen π₀)) π * g π a
      = ∑ π ∈ S, (S.card : ℝ≥0∞)⁻¹ * g π a := uniformOfFinset_mul_sum S _ _
    _ = ∑ u ∈ rem, ∑ π ∈ fiber u,
          (rem.card : ℝ≥0∞)⁻¹ * (((fiber u).card : ℝ≥0∞)⁻¹ * g π a) := by
        nth_rw 1 [← hbi]
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun π _ => ?_
        rw [hS_card, permCoset_fiber_card_eq seen π₀ j u u₀
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hu₀).2, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u₀, hu₀⟩).ne'))
            (Or.inl (ENNReal.natCast_ne_top _)),
          mul_assoc]
    _ = ∑ u : Fin N, (PMF.uniformOfFinset rem hrem_ne) u *
          ∑ π : Equiv.Perm (Fin N), (PMF.uniformOfFinset
            (permCoset (insert j seen) (permExtend π₀ j u))
            (permCoset_nonempty _ _)) π * g π a := by
        rw [uniformOfFinset_mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [uniformOfFinset_mul_sum, ← hfib_eq u hu, Finset.mul_sum]

private theorem permCoset_query_step {N : ℕ} {Digest α : Type}
    (H : Fin N × Bool → Digest) (iStar : Fin N) (q : Fin N × Bool)
    (cont : Digest → ProbOracleComp (ROSpec (Fin N × Bool) Digest) α) (π : Equiv.Perm (Fin N)) :
    ProbOracleComp.runWith
      (keyHitHandler (fun q' => H (π q'.1, q'.2)) (π.symm iStar))
      (.liftBind (.inr q) cont) ((), false) =
      if π q.1 = iStar then
        ProbOracleComp.runWith
          (keyHitHandler (fun q' => H (π q'.1, q'.2)) (π.symm iStar))
          (cont (H (π q.1, q.2))) ((), true)
      else
        ProbOracleComp.runWith
          (keyHitHandler (fun q' => H (π q'.1, q'.2)) (π.symm iStar))
          (cont (H (π q.1, q.2))) ((), false) := by
  change (ProbOracleComp.query (spec := ROSpec (Fin N × Bool) Digest) q >>= cont).runWith _ _ = _
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  simp only [keyHitHandler, OracleComp.withBadFlag_false, PMF.pure_bind,
    show (q.1 = π.symm iStar) ↔ (π q.1 = iStar) from Equiv.eq_symm_apply π]
  by_cases hp : π q.1 = iStar <;> simp [hp]

private theorem permCoset_rem_card_pos {N : ℕ} [NeZero N] (seen : Finset (Fin N))
    (π₀ : Equiv.Perm (Fin N)) (iStar : Fin N) (hmiss : ∀ x ∈ seen, π₀ x ≠ iStar) :
    0 < N - seen.card := by
  have himg : seen.image π₀ ⊆ Finset.univ.erase iStar := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_erase.mpr ⟨hmiss x hx, Finset.mem_univ _⟩
  have hle' : seen.card ≤ N - 1 := by
    simpa [Finset.card_image_of_injective _ π₀.injective] using
      (Finset.card_le_card himg).trans (by simp)
  have hN := NeZero.pos N
  omega

private theorem permCoset_telescope_sum {N : ℕ} (t' m : ℕ) (hm : 0 < m)
    (rem : Finset (Fin N)) (iStar : Fin N) (hi : iStar ∈ rem) (hrem : rem.card = m) :
    ∑ u ∈ rem, (rem.card : ℝ≥0∞)⁻¹ *
        (if u = iStar then 1 else (t' : ℝ≥0∞) / ((N - (N - m + 1) : ℕ) : ℝ≥0∞)) ≤
      ((t' + 1 : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞) := by
  rw [← Finset.mul_sum, ← Finset.add_sum_erase rem _ hi, ite_eq_left_iff.mpr fun h => absurd rfl h]
  have hsum : (∑ u ∈ rem.erase iStar, if u = iStar then (1 : ℝ≥0∞) else
      (t' : ℝ≥0∞) / ((N - (N - m + 1) : ℕ) : ℝ≥0∞)) =
      ((m - 1 : ℕ) : ℝ≥0∞) * ((t' : ℝ≥0∞) / ((N - (N - m + 1) : ℕ) : ℝ≥0∞)) := by
    refine (Finset.sum_congr rfl fun u hu =>
      ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hu)).trans ?_
    simp [Finset.card_erase_of_mem hi, hrem]
  rw [hsum, hrem, ENNReal.div_eq_inv_mul (a := ((t' + 1 : ℕ) : ℝ≥0∞))]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hmN : m ≤ N := by simpa [hrem] using Finset.card_le_univ rem
    have hm1 : (N - (N - m + 1) : ℕ) = m - 1 := by omega
    have hne0 : ((m - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (1 : ℝ≥0∞) + ↑(m - 1) * (↑t' / ↑(N - (N - m + 1)))
        = 1 + ↑t' * (↑(m - 1) * (↑(m - 1))⁻¹) := by
          rw [hm1, ENNReal.div_eq_inv_mul]; ring
      _ = ↑(t' + 1) := by
          rw [ENNReal.mul_inv_cancel hne0 (ENNReal.natCast_ne_top _), mul_one]
          push_cast; ring
      _ ≤ ↑(t' + 1) := le_rfl

private theorem permCoset_hit_notMem {N : ℕ} [NeZero N] {Digest α : Type}
    (H : Fin N × Bool → Digest) (iStar : Fin N) (q : Fin N × Bool)
    (cont : Digest → ProbOracleComp (ROSpec (Fin N × Bool) Digest) α)
    (t' : ℕ) (seen : Finset (Fin N)) (π₀ : Equiv.Perm (Fin N))
    (hj : q.1 ∉ seen) (hmiss : ∀ x ∈ seen, π₀ x ≠ iStar)
    (hrec : ∀ (u : Fin N), u ∉ seen.image π₀ → u ≠ iStar →
      ((PMF.uniformOfFinset (permCoset (insert q.1 seen) (permExtend π₀ q.1 u))
          (permCoset_nonempty _ _)).bind fun π =>
        ProbOracleComp.runWith
          (keyHitHandler (fun q' => H (π q'.1, q'.2)) (π.symm iStar))
          (cont (H (u, q.2))) ((), false)).toOuterMeasure {z | OracleComp.FlagBad z.2} ≤
        (t' : ℝ≥0∞) / ((N - (seen.card + 1) : ℕ) : ℝ≥0∞)) :
    ((PMF.uniformOfFinset (permCoset seen π₀) (permCoset_nonempty seen π₀)).bind fun π =>
      ProbOracleComp.runWith
        (keyHitHandler (fun q' => H (π q'.1, q'.2)) (π.symm iStar))
        (.liftBind (.inr q) cont) ((), false)).toOuterMeasure {z | OracleComp.FlagBad z.2} ≤
      ((t' + 1 : ℕ) : ℝ≥0∞) / ((N - seen.card : ℕ) : ℝ≥0∞) := by
  rw [uniformOfFinset_permCoset_split seen π₀ q.1 hj]
  let rem := Finset.univ \ seen.image π₀
  have hcard_pos := permCoset_rem_card_pos seen π₀ iStar hmiss
  have hrem_card : rem.card = N - seen.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ π₀.injective]
  have hiStar_mem : iStar ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
    rcases Finset.mem_image.mp h with ⟨x, hx, heq⟩; exact hmiss x hx heq⟩
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
    uniformOfFinset_mul_sum (Finset.univ \ seen.image π₀)]
  refine (Finset.sum_le_sum fun u hu => ?_).trans
    (permCoset_telescope_sum t' (N - seen.card) hcard_pos rem iStar hiStar_mem hrem_card)
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hui : u = iStar
  · simp only [hui, ↓reduceIte, PMF.toOuterMeasure_le_one]
  · simp only [hui, ↓reduceIte]
    have hsub : ((PMF.uniformOfFinset (permCoset (insert q.1 seen) (permExtend π₀ q.1 u))
          (permCoset_nonempty _ _)).bind fun π =>
        ProbOracleComp.runWith
          (keyHitHandler (fun q' => H (π q'.1, q'.2)) (π.symm iStar))
          (.liftBind (.inr q) cont) ((), false)) =
        (PMF.uniformOfFinset (permCoset (insert q.1 seen) (permExtend π₀ q.1 u))
          (permCoset_nonempty _ _)).bind fun π =>
          ProbOracleComp.runWith
            (keyHitHandler (fun q' => H (π q'.1, q'.2)) (π.symm iStar))
            (cont (H (u, q.2))) ((), false) := by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun π hπ => ?_
      have hmem := (PMF.mem_support_uniformOfFinset_iff _ π).mp hπ
      have hπq : π q.1 = u :=
        ((Finset.mem_filter.mp hmem).2 q.1 (Finset.mem_insert_self _ _)).trans
          (permExtend_apply_self π₀ q.1 u)
      simp only [permCoset_query_step, hπq, hui, ↓reduceIte]
    rw [hsub]
    refine (hrec u (Finset.mem_sdiff.mp hu).2 hui).trans_eq ?_
    congr 2
    omega

private theorem permCoset_hit_le {N : ℕ} [NeZero N] {Digest α : Type}
    (H : Fin N × Bool → Digest) (iStar : Fin N) :
    ∀ (prog : ProbOracleComp (ROSpec (Fin N × Bool) Digest) α) (t : ℕ)
      (_ : prog.IsQueryBounded t) (seen : Finset (Fin N)) (π₀ : Equiv.Perm (Fin N))
      (_ : ∀ x ∈ seen, π₀ x ≠ iStar),
      ((PMF.uniformOfFinset (permCoset seen π₀) (permCoset_nonempty seen π₀)).bind fun π =>
        ProbOracleComp.runWith
          (keyHitHandler (fun q => H (π q.1, q.2)) (π.symm iStar)) prog
          ((), false)).toOuterMeasure {z | OracleComp.FlagBad z.2} ≤
        (t : ℝ≥0∞) / ((N - seen.card : ℕ) : ℝ≥0∞)
  | .pure a, t, _, seen, π₀, _ => by
    change ((PMF.uniformOfFinset (permCoset seen π₀) _).bind fun _ =>
      ProbOracleComp.runWith _ (pure a : ProbOracleComp _ α) ((), false)).toOuterMeasure _ ≤ _
    simp [ProbOracleComp.runWith_pure, OracleComp.FlagBad]
  | .liftBind (.inl k) cont, t, ht, seen, π₀, hmiss => by
    have ht' : ∀ i : Fin (k + 1), ProbOracleComp.IsQueryBounded (cont i) t := by
      rcases OracleComp.IsCostBounded.liftBind_iff.mp ht with ⟨_, hc⟩; simpa using hc
    have hrun (π : Equiv.Perm (Fin N)) :
        ProbOracleComp.runWith
          (keyHitHandler (fun q => H (π q.1, q.2)) (π.symm iStar))
          (.liftBind (.inl k) cont) ((), false) =
          (PMF.uniformOfFintype (Fin (k + 1))).bind fun i =>
            ProbOracleComp.runWith
              (keyHitHandler (fun q => H (π q.1, q.2)) (π.symm iStar)) (cont i) ((), false) := by
      change ((ProbOracleComp.sample (ProbComp.unifFin k) >>= cont).runWith _ _) = _
      rw [ProbOracleComp.runWith_bind]
      simp [ProbOracleComp.runWith_sample, ProbComp.eval_unifFin, Function.comp_def]
    simp_rw [hrun]
    rw [PMF.bind_comm, PMF.toOuterMeasure_bind_apply]
    calc ∑' i : Fin (k + 1), (PMF.uniformOfFintype (Fin (k + 1))) i * _
        ≤ ∑' i : Fin (k + 1), (PMF.uniformOfFintype (Fin (k + 1))) i *
            ((t : ℝ≥0∞) / ((N - seen.card : ℕ) : ℝ≥0∞)) :=
          tsum_le_tsum fun i => mul_le_mul_of_nonneg_left
            (permCoset_hit_le H iStar (cont i) t (ht' i) seen π₀ hmiss) zero_le
      _ = (t : ℝ≥0∞) / ((N - seen.card : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, (PMF.uniformOfFintype (Fin (k + 1))).tsum_coe, one_mul]
  | .liftBind (.inr q) cont, t, ht, seen, π₀, hmiss => by
    rcases OracleComp.IsCostBounded.liftBind_iff.mp ht with ⟨h1t, hcont⟩
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' h1t
    have ht' : ∀ d, ProbOracleComp.IsQueryBounded (cont d) t' := by simpa using hcont
    by_cases hj : q.1 ∈ seen
    · have hconst : ((PMF.uniformOfFinset (permCoset seen π₀)
            (permCoset_nonempty seen π₀)).bind fun π =>
          ProbOracleComp.runWith
            (keyHitHandler (fun q' => H (π q'.1, q'.2)) (π.symm iStar))
            (.liftBind (.inr q) cont) ((), false)) =
          (PMF.uniformOfFinset (permCoset seen π₀) (permCoset_nonempty seen π₀)).bind fun π =>
            ProbOracleComp.runWith
              (keyHitHandler (fun q' => H (π q'.1, q'.2)) (π.symm iStar))
              (cont (H (π₀ q.1, q.2))) ((), false) := by
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun π hπ => ?_
        have hmem := (PMF.mem_support_uniformOfFinset_iff _ π).mp hπ
        have heq := (Finset.mem_filter.mp hmem).2 q.1 hj
        simp only [permCoset_query_step, heq, hmiss q.1 hj, ↓reduceIte]
      rw [hconst]
      exact (permCoset_hit_le H iStar (cont (H (π₀ q.1, q.2))) t' (ht' _) seen π₀ hmiss).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.le_succ _)) _)
    · refine permCoset_hit_notMem H iStar q cont t' seen π₀ hj hmiss fun u hu hui => ?_
      have hmiss' : ∀ x ∈ insert q.1 seen, permExtend π₀ q.1 u x ≠ iStar := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simpa [permExtend_apply_self] using hui
        · rw [permExtend_apply_mem seen π₀ hj hu hx']
          exact hmiss x hx'
      simpa [Finset.card_insert_of_notMem hj] using
        permCoset_hit_le H iStar (cont (H (u, q.2))) t' (ht' _) (insert q.1 seen)
          (permExtend π₀ q.1 u) hmiss'

private def permSampleEquiv (N q : ℕ) (Digest : Type) (π : Equiv.Perm (Fin N)) :
    ((Fin N → Digest) × (Fin N → Digest) × (Fin q ↪ Fin N) × (Fin q → Fin N)) ≃
      ((Fin N → Digest) × (Fin N → Digest) × (Fin q ↪ Fin N) × (Fin q → Fin N)) where
  toFun p := (p.1 ∘ π, p.2.1 ∘ π, p.2.2.1.trans π.symm.toEmbedding, π.symm ∘ p.2.2.2)
  invFun p := (p.1 ∘ π.symm, p.2.1 ∘ π.symm, p.2.2.1.trans π.toEmbedding, π ∘ p.2.2.2)
  left_inv p := by
    rcases p with ⟨hT, hK, a, b⟩
    refine Prod.ext (funext fun _ => by simp) (Prod.ext (funext fun _ => by simp)
      (Prod.ext ?_ (funext fun _ => by simp)))
    ext i; simp
  right_inv p := by
    rcases p with ⟨hT, hK, a, b⟩
    refine Prod.ext (funext fun _ => by simp) (Prod.ext (funext fun _ => by simp)
      (Prod.ext ?_ (funext fun _ => by simp)))
    ext i; simp

private theorem merkleTranscript_perm {N q : ℕ} {Digest : Type} [DecidableEq Digest]
    (π : Equiv.Perm (Fin N)) (hTag : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
    merkleTranscript (hTag ∘ π) (a.trans π.symm.toEmbedding) (π.symm ∘ b) =
      merkleTranscript hTag a b := by
  simp [merkleTranscript]

private theorem targetIdx_perm {N q : ℕ} [NeZero q] {Digest : Type} [DecidableEq Digest]
    (π : Equiv.Perm (Fin N)) (hTag : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
    targetIdx (hTag ∘ π) (a.trans π.symm.toEmbedding) (π.symm ∘ b) =
      π.symm (targetIdx hTag a b) := by
  simp only [targetIdx, Function.comp_def, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  cases findTagMatch (fun r => hTag (a r)) (fun j => hTag (b j)) with
  | none => rfl
  | some j =>
    dsimp only
    cases (List.finRange q).find? (fun x => decide (hTag (a x) = hTag (b j))) <;> rfl

private theorem merkleRealGame_eq_raw {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool) :
    merkleRealGame N q hle Digest eve =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
        (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
          (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
            (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
              ProbComp.eval ((eve (merkleTranscript hTag a b) (hKey (targetIdx hTag a b))).run
                fun q' => pure ((splitOracleEquiv N Digest).symm (hTag, hKey) q')) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let P := merklePuzzles N q hle Digest
  let mkH (hTag hKey : Fin N → Digest) := (splitOracleEquiv N Digest).symm (hTag, hKey)
  unfold merkleRealGame
  rw [uniform_splitOracle_bind]
  have hinner (hTag hKey : Fin N → Digest) :
      ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl (mkH hTag hKey)).bind
          fun ⟨T, vA, _⟩ =>
            ProbComp.eval ((eve (List.ofFn T)
              ((merklePuzzles N q hle Digest).aliceKey vA.lastState (List.ofFn T))).run
              fun q' => pure (mkH hTag hKey q'))) =
        (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
          (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
            ProbComp.eval ((eve (merkleTranscript hTag a b) (hKey (targetIdx hTag a b))).run
              fun q' => pure (mkH hTag hKey q')) := by
    have hmap : ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl
            (mkH hTag hKey)).bind fun ⟨T, vA, _⟩ =>
          ProbComp.eval ((eve (List.ofFn T)
            ((merklePuzzles N q hle Digest).aliceKey vA.lastState (List.ofFn T))).run
            fun q' => pure (mkH hTag hKey q'))) =
        ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl (mkH hTag hKey)).map
          fun ⟨T, vA, vB⟩ => (List.ofFn T,
            (merklePuzzles N q hle Digest).aliceKey vA.lastState (List.ofFn T),
            (merklePuzzles N q hle Digest).bobKey vB.lastState (List.ofFn T))).bind
          fun ⟨T', kA, _⟩ =>
            ProbComp.eval ((eve T' kA).run fun q' => pure (mkH hTag hKey q')) := by
      rw [PMF.bind_map]; rfl
    rw [hmap, execPrefix_merklePuzzles_map hle hTag hKey]
    simp only [PMF.bind_bind, PMF.pure_bind]
  trans ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
      (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
        (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
          (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
            ProbComp.eval ((eve (merkleTranscript hTag a b) (hKey (targetIdx hTag a b))).run
              fun q' => pure (mkH hTag hKey q')))
  · exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hTag _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hKey _ => hinner hTag hKey
  · refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hTag _ => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin N → Digest))
      (PMF.uniformOfFintype (Fin q ↪ Fin N))]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    dsimp only [mkH]
    rw [PMF.bind_comm]

private theorem merkleRealGame_eq_update {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool) :
    merkleRealGame N q hle Digest eve =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      (PMF.uniformOfFintype
          ((Fin N → Digest) × (Fin N → Digest) × (Fin q ↪ Fin N) × (Fin q → Fin N))).bind
        fun ⟨hTag, hKey, a, b⟩ => (PMF.uniformOfFintype Digest).bind fun kRand =>
          ProbComp.eval ((eve (merkleTranscript hTag a b) kRand).run fun q' =>
            pure (Function.update ((splitOracleEquiv N Digest).symm (hTag, hKey))
              (targetIdx hTag a b, true) kRand q')) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let mkH (hTag hKey : Fin N → Digest) := (splitOracleEquiv N Digest).symm (hTag, hKey)
  rw [merkleRealGame_eq_raw]
  have hupd (hTag : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N) :
      ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
        ProbComp.eval ((eve (merkleTranscript hTag a b) (hKey (targetIdx hTag a b))).run
          fun q' => pure (mkH hTag hKey q'))) =
        (PMF.uniformOfFintype Digest).bind fun kRand =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
            ProbComp.eval ((eve (merkleTranscript hTag a b) kRand).run fun q' =>
              pure (Function.update (mkH hTag hKey) (targetIdx hTag a b, true) kRand q')) := by
    rw [Cslib.Probability.PMF.bind_uniformOfFintype_update (targetIdx hTag a b)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun kRand _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hKey _ => ?_
    simp only [Function.update_self]
    congr 2 with q' : 1
    rcases q' with ⟨i, c⟩
    cases c
    · simp [mkH, splitOracleEquiv]
    · by_cases hi : i = targetIdx hTag a b <;> simp [mkH, splitOracleEquiv, hi]
  trans ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
      (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
          (PMF.uniformOfFintype Digest).bind fun kRand =>
            (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
              ProbComp.eval ((eve (merkleTranscript hTag a b) kRand).run fun q' =>
                pure (Function.update (mkH hTag hKey) (targetIdx hTag a b, true) kRand q')))
  · exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hTag _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
        Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => hupd hTag a b
  · conv_rhs =>
      simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, pmf_norm]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hTag _ => ?_
    conv_rhs =>
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin N → Digest))
        (PMF.uniformOfFintype (Fin q ↪ Fin N))]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    conv_rhs =>
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin N → Digest))
        (PMF.uniformOfFintype (Fin q → Fin N))]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    dsimp only [mkH]
    rw [PMF.bind_comm]

private theorem merkleIdealGame_eq_raw {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool) :
    merkleIdealGame N q hle Digest eve =
      let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
      (PMF.uniformOfFintype
          ((Fin N → Digest) × (Fin N → Digest) × (Fin q ↪ Fin N) × (Fin q → Fin N))).bind
        fun ⟨hTag, hKey, a, b⟩ => (PMF.uniformOfFintype Digest).bind fun kRand =>
          ProbComp.eval ((eve (merkleTranscript hTag a b) kRand).run
            fun q' => pure ((splitOracleEquiv N Digest).symm (hTag, hKey) q')) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let mkH (hTag hKey : Fin N → Digest) := (splitOracleEquiv N Digest).symm (hTag, hKey)
  unfold merkleIdealGame
  rw [uniform_splitOracle_bind]
  have hstep (hTag hKey : Fin N → Digest) :
      ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl
          (mkH hTag hKey)).bind fun ⟨T, _, _⟩ =>
        (PMF.uniformOfFintype Digest).bind fun kRand =>
          ProbComp.eval ((eve (List.ofFn T) kRand).run fun q' => pure (mkH hTag hKey q'))) =
        (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
          (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
            (PMF.uniformOfFintype Digest).bind fun kRand =>
              ProbComp.eval ((eve (merkleTranscript hTag a b) kRand).run
                fun q' => pure (mkH hTag hKey q')) := by
    have hmap : ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl
            (mkH hTag hKey)).bind fun ⟨T, _, _⟩ =>
          (PMF.uniformOfFintype Digest).bind fun kRand =>
            ProbComp.eval ((eve (List.ofFn T) kRand).run fun q' => pure (mkH hTag hKey q'))) =
        ((ROMKeyAgreement.execPrefix (merklePuzzles N q hle Digest) 2 le_rfl
          (mkH hTag hKey)).map fun ⟨T, vA, vB⟩ => (List.ofFn T,
            (merklePuzzles N q hle Digest).aliceKey vA.lastState (List.ofFn T),
            (merklePuzzles N q hle Digest).bobKey vB.lastState (List.ofFn T))).bind
          fun ⟨T', _, _⟩ =>
            (PMF.uniformOfFintype Digest).bind fun kRand =>
              ProbComp.eval ((eve T' kRand).run fun q' => pure (mkH hTag hKey q')) := by
      rw [PMF.bind_map]; rfl
    rw [hmap, execPrefix_merklePuzzles_map hle hTag hKey]
    simp only [PMF.bind_bind, PMF.pure_bind]
  trans ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
      (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
        (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
          (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
            (PMF.uniformOfFintype Digest).bind fun kRand =>
              ProbComp.eval ((eve (merkleTranscript hTag a b) kRand).run
                fun q' => pure (mkH hTag hKey q')))
  · exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hTag _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hKey _ => hstep hTag hKey
  · conv_rhs =>
      simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, pmf_norm]

private theorem merkle_bad_hit_prob_le {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool)
    (t : ℕ) (ht : ∀ T k, (eve T k).IsQueryBounded t) :
    let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
    ((PMF.uniformOfFintype
        ((Fin N → Digest) × (Fin N → Digest) × (Fin q ↪ Fin N) × (Fin q → Fin N))).bind
      fun ⟨hTag, hKey, a, b⟩ => (PMF.uniformOfFintype Digest).bind fun kRand =>
        ProbOracleComp.runWith
          (keyHitHandler ((splitOracleEquiv N Digest).symm (hTag, hKey)) (targetIdx hTag a b))
          (eve (merkleTranscript hTag a b) kRand) ((), false)).toOuterMeasure
        {z | OracleComp.FlagBad z.2} ≤ (t : ℝ≥0∞) / (N : ℝ≥0∞) := by
  dsimp only
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let μAll := PMF.uniformOfFintype
    ((Fin N → Digest) × (Fin N → Digest) × (Fin q ↪ Fin N) × (Fin q → Fin N))
  let μD := PMF.uniformOfFintype Digest
  let μP := PMF.uniformOfFintype (Equiv.Perm (Fin N))
  let mkH (hTag hKey : Fin N → Digest) := (splitOracleEquiv N Digest).symm (hTag, hKey)
  have hperm_eq : ((μAll.bind fun ⟨hTag, hKey, a, b⟩ => μD.bind fun kRand =>
      ProbOracleComp.runWith (keyHitHandler (mkH hTag hKey) (targetIdx hTag a b))
        (eve (merkleTranscript hTag a b) kRand) ((), false)).toOuterMeasure
        {z | OracleComp.FlagBad z.2}) =
      (μAll.bind fun ⟨hTag, hKey, a, b⟩ => μD.bind fun kRand => μP.bind fun π =>
        ProbOracleComp.runWith
          (keyHitHandler (fun q' => mkH hTag hKey (π q'.1, q'.2)) (π.symm (targetIdx hTag a b)))
          (eve (merkleTranscript hTag a b) kRand) ((), false)).toOuterMeasure
        {z | OracleComp.FlagBad z.2} := by
    congr 2
    rw [show (μAll.bind fun p => μD.bind fun kRand => _) =
        μP.bind (fun _ => μAll.bind fun p => μD.bind fun kRand => _) from (PMF.bind_const _ _).symm]
    simp_rw [PMF.bind_comm μD μP]
    rw [PMF.bind_comm μAll μP]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun π _ => ?_
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (permSampleEquiv N q Digest π)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hTag, hKey, a, b⟩ _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun kRand _ => ?_
    simp only [permSampleEquiv, Equiv.coe_fn_mk, merkleTranscript_perm, targetIdx_perm]
    have hmk : mkH (hTag ∘ ⇑π) (hKey ∘ ⇑π) =
        fun q' => mkH hTag hKey (π q'.1, q'.2) :=
      funext fun ⟨i, c⟩ => by cases c <;> rfl
    rw [hmk]
  change ((μAll.bind fun ⟨hTag, hKey, a, b⟩ => μD.bind fun kRand =>
      ProbOracleComp.runWith (keyHitHandler (mkH hTag hKey) (targetIdx hTag a b))
        (eve (merkleTranscript hTag a b) kRand) ((), false)).toOuterMeasure
        {z | OracleComp.FlagBad z.2}) ≤ _
  rw [hperm_eq, PMF.toOuterMeasure_bind_apply]
  calc ∑' p, μAll p * (μD.bind fun kRand => μP.bind fun π =>
        ProbOracleComp.runWith
          (keyHitHandler (fun q' => mkH p.1 p.2.1 (π q'.1, q'.2))
            (π.symm (targetIdx p.1 p.2.2.1 p.2.2.2)))
          (eve (merkleTranscript p.1 p.2.2.1 p.2.2.2) kRand) ((), false)).toOuterMeasure
        {z : Bool × Unit × Bool | OracleComp.FlagBad z.2}
      ≤ ∑' p, μAll p * ((t : ℝ≥0∞) / (N : ℝ≥0∞)) := by
        refine tsum_le_tsum fun ⟨hTag, hKey, a, b⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.toOuterMeasure_bind_apply]
        calc ∑' kRand, μD kRand * _
            ≤ ∑' kRand, μD kRand * ((t : ℝ≥0∞) / (N : ℝ≥0∞)) :=
              tsum_le_tsum fun kRand => mul_le_mul_of_nonneg_left (by
                have hcoset := permCoset_hit_le (mkH hTag hKey) (targetIdx hTag a b)
                  (eve (merkleTranscript hTag a b) kRand) t (ht _ _) ∅ 1 (by simp)
                have huniv : PMF.uniformOfFinset (permCoset ∅ (1 : Equiv.Perm (Fin N)))
                    (permCoset_nonempty ∅ 1) = μP := by
                  ext π; simp [permCoset, PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply, μP]
                rw [huniv] at hcoset
                exact hcoset)
                zero_le
          _ = (t : ℝ≥0∞) / (N : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, μD.tsum_coe, one_mul]
    _ = (t : ℝ≥0∞) / (N : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, μAll.tsum_coe, one_mul]

/-- **Merkle's Puzzles Transcript-Aware ROR Security**: for any adaptive `t`-query eavesdropper
`eve : List (MerkleMsg q Digest) → Digest → ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool`
receiving the full public transcript `T` (`aliceTags`, `bobReply`) and a challenge key, `eve`
distinguishes `merkleRealGame` from `merkleIdealGame` with advantage at most `t / N`. -/
theorem merklePuzzles_eav_ror_le {N q : ℕ} [NeZero N] [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool)
    (t : ℕ) (ht : ∀ T k, (eve T k).IsQueryBounded t) :
    |(merkleRealGame N q hle Digest eve true).toReal -
      (merkleIdealGame N q hle Digest eve true).toReal| ≤
      (t : ℝ) / (N : ℝ) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let μAll := PMF.uniformOfFintype
    ((Fin N → Digest) × (Fin N → Digest) × (Fin q ↪ Fin N) × (Fin q → Fin N))
  let μD := PMF.uniformOfFintype Digest
  let mkH (hTag hKey : Fin N → Digest) := (splitOracleEquiv N Digest).symm (hTag, hKey)
  have hclose : CloseTo (merkleRealGame N q hle Digest eve)
      (merkleIdealGame N q hle Digest eve) (ENNReal.ofReal ((t : ℝ) / (N : ℝ))) := fun E => by
    rw [merkleRealGame_eq_update, merkleIdealGame_eq_raw]
    have hpt (hTag hKey : Fin N → Digest) (a : Fin q ↪ Fin N) (b : Fin q → Fin N)
        (kRand : Digest) :
        (ProbComp.eval ((eve (merkleTranscript hTag a b) kRand).run fun q' =>
          pure (Function.update (mkH hTag hKey) (targetIdx hTag a b, true)
            kRand q'))).toOuterMeasure E ≤
          (ProbComp.eval ((eve (merkleTranscript hTag a b) kRand).run
            fun q' => pure (mkH hTag hKey q'))).toOuterMeasure E +
          (ProbOracleComp.runWith (keyHitHandler (mkH hTag hKey) (targetIdx hTag a b))
            (eve (merkleTranscript hTag a b) kRand) ((), false)).toOuterMeasure
            {z | OracleComp.FlagBad z.2} := by
      have hub := keyHitHandler_identicalUntilBad (mkH hTag hKey) (targetIdx hTag a b) kRand
      rw [← runWith_keyHitHandler_map_fst, ← runWith_keyHitHandler_map_fst,
        ← hub.bad_eq (eve (merkleTranscript hTag a b) kRand) ((), false)]
      exact (hub.closeTo_run (eve (merkleTranscript hTag a b) kRand) ((), false)).map Prod.fst E
    simp only [PMF.toOuterMeasure_bind_apply]
    calc ∑' p, μAll p * ∑' kRand, μD kRand * _
        ≤ ∑' p, μAll p * ∑' kRand, μD kRand * (_ + _) :=
          tsum_le_tsum fun ⟨hTag, hKey, a, b⟩ => mul_le_mul_of_nonneg_left
            (tsum_le_tsum fun kRand => mul_le_mul_of_nonneg_left
              (hpt hTag hKey a b kRand) zero_le) zero_le
      _ = (∑' p, μAll p * ∑' kRand, μD kRand * _) +
            ((μAll.bind fun ⟨hTag, hKey, a, b⟩ => μD.bind fun kRand =>
              ProbOracleComp.runWith (keyHitHandler (mkH hTag hKey) (targetIdx hTag a b))
                (eve (merkleTranscript hTag a b) kRand) ((), false)).toOuterMeasure
                {z | OracleComp.FlagBad z.2}) := by
          simp only [mul_add, tsum_add, PMF.toOuterMeasure_bind_apply]; rfl
      _ ≤ _ + ENNReal.ofReal ((t : ℝ) / (N : ℝ)) := by
          gcongr
          refine (merkle_bad_hit_prob_le hle eve t ht).trans_eq ?_
          rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (NeZero.pos N)),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  simpa only [PMF.toOuterMeasure_apply_singleton] using
    hclose.abs_toReal_sub_le (by positivity) {true}

/-! ### Concrete Non-Vacuity and Positive-Advantage Witnesses -/

private def eveQueryKeyZero (q : ℕ) (_ : List (MerkleMsg q Bool)) (k : Bool) :
    ProbOracleComp (ROSpec (Fin 2 × Bool) Bool) Bool := do
  let d ← ProbOracleComp.query ((0 : Fin 2), true)
  return decide (d = k)

private example :
    1 / 2 ≤ (merklePuzzles 16 4 (by omega) (Fin 256)).agreementProb :=
  merklePuzzles_agreement_ge_half (N := 16) (q := 4) (hle := by omega) (Digest := Fin 256)
    (by omega) (by norm_num [Fintype.card_fin])

private theorem eveQueryKeyZero_real_val :
    (merkleRealGame 2 1 (by omega) Bool (eveQueryKeyZero 1) true).toReal = 3 / 4 := by
  let _ : Nonempty (Fin 1 ↪ Fin 2) := ⟨Fin.castLEEmb (by omega)⟩
  have heq_target (hTag : Fin 2 → Bool) (a : Fin 1 ↪ Fin 2) (b : Fin 1 → Fin 2) :
      targetIdx (N := 2) (q := 1) hTag a b = a 0 := by
    simp only [targetIdx]
    cases findTagMatch (fun r => hTag (a r)) (fun j => hTag (b j)) with
    | none => rfl
    | some j =>
      dsimp only
      cases (List.finRange 1).find? (fun x => decide (hTag (a x) = hTag (b j))) with
      | none => rfl
      | some r => rw [Fin.eq_zero r]
  have heq_emb : (PMF.uniformOfFintype (Fin 1 ↪ Fin 2)).map (fun a : Fin 1 ↪ Fin 2 => a 0) =
      PMF.uniformOfFintype (Fin 2) := by
    let e : (Fin 1 ↪ Fin 2) ≃ Fin 2 :=
      { toFun := fun a => a 0
        invFun := fun x => ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
        left_inv := fun a => by ext i; rw [Fin.eq_zero i]; rfl
        right_inv := fun _ => rfl }
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  have h01 : ((PMF.uniformOfFintype (Fin 2 → Bool)).bind fun hKey =>
      PMF.pure (decide (hKey 0 = hKey 1))) true = (2 : ℝ≥0∞)⁻¹ := by
    rw [Cslib.Probability.PMF.bind_uniformOfFintype_update (0 : Fin 2), PMF.bind_comm,
      PMF.bind_apply]
    update_simp
    simp_rw [Cslib.Probability.PMF.bind_pure_decide_eq_apply_true']
    have hconst : ∀ hKey : Fin 2 → Bool,
        (PMF.uniformOfFintype Bool) (hKey 1) = (2 : ℝ≥0∞)⁻¹ := fun _ => by
      simp [PMF.uniformOfFintype_apply]
    simp_rw [hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [merkleRealGame_eq_raw]
  simp only [eveQueryKeyZero, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  have hred : ((PMF.uniformOfFintype (Fin 2 → Bool)).bind fun hTag =>
      (PMF.uniformOfFintype (Fin 1 ↪ Fin 2)).bind fun a =>
        (PMF.uniformOfFintype (Fin 1 → Fin 2)).bind fun b =>
          (PMF.uniformOfFintype (Fin 2 → Bool)).bind fun hKey =>
            PMF.pure (decide ((splitOracleEquiv 2 Bool).symm (hTag, hKey) (0, true) =
              hKey (targetIdx hTag a b)))) =
      (PMF.uniformOfFintype (Fin 2)).bind fun x =>
        (PMF.uniformOfFintype (Fin 2 → Bool)).bind fun hKey =>
          PMF.pure (decide (hKey 0 = hKey x)) := by
    have hsimp (hTag : Fin 2 → Bool) (a : Fin 1 ↪ Fin 2) (b : Fin 1 → Fin 2)
        (hKey : Fin 2 → Bool) :
        decide ((splitOracleEquiv 2 Bool).symm (hTag, hKey) (0, true) =
          hKey (targetIdx (N := 2) (q := 1) hTag a b)) = decide (hKey 0 = hKey (a 0)) := by
      rw [heq_target]; rfl
    simp_rw [hsimp, PMF.bind_const]
    rw [← heq_emb, PMF.bind_map]
    rfl
  rw [hred, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  have h00 : ((PMF.uniformOfFintype (Fin 2 → Bool)).bind fun hKey =>
      PMF.pure (decide (hKey 0 = hKey 0))) true = 1 := by simp [PMF.bind_const]
  rw [h00, h01]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  ennreal_to_real
  norm_num

private example :
    (∀ T k, (eveQueryKeyZero 1 T k).IsQueryBounded 1) ∧
      |(merkleRealGame 2 1 (by omega) Bool (eveQueryKeyZero 1) true).toReal -
        (merkleIdealGame 2 1 (by omega) Bool (eveQueryKeyZero 1) true).toReal| =
        1 / 4 := by
  have hbd : ∀ T k, (eveQueryKeyZero 1 T k).IsQueryBounded 1 := fun _ k =>
    (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 2 × Bool) Bool)
      ((0 : Fin 2), true)).bind fun d => OracleComp.IsCostBounded.pure (decide (d = k)) 0
  refine ⟨hbd, ?_⟩
  have hideal : (merkleIdealGame 2 1 (by omega) Bool (eveQueryKeyZero 1) true).toReal = 1 / 2 := by
    let _ : Nonempty (Fin 1 ↪ Fin 2) := ⟨Fin.castLEEmb (by omega)⟩
    rw [merkleIdealGame_eq_raw]
    simp only [eveQueryKeyZero, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hs : ((PMF.uniformOfFintype
        ((Fin 2 → Bool) × (Fin 2 → Bool) × (Fin 1 ↪ Fin 2) × (Fin 1 → Fin 2))).bind
          fun ⟨hTag, hKey, _, _⟩ => (PMF.uniformOfFintype Bool).bind fun kRand =>
            PMF.pure (decide (((splitOracleEquiv 2 Bool).symm (hTag, hKey) (0, true)) =
              kRand))) true = (2 : ℝ≥0∞)⁻¹ := by
      rw [PMF.bind_apply]
      calc ∑' p, _ = ∑' p : (Fin 2 → Bool) × (Fin 2 → Bool) × (Fin 1 ↪ Fin 2) × (Fin 1 → Fin 2),
            (PMF.uniformOfFintype _) p * (2 : ℝ≥0∞)⁻¹ := tsum_congr fun ⟨hTag, hKey, _, _⟩ => by
              congr 1; exact Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true _
        _ = (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hs]
    ennreal_to_real
    norm_num
  rw [eveQueryKeyZero_real_val, hideal]
  norm_num

end Cslib.Crypto.KeyExchange.RandomOracle
