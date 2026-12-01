/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Hybrid
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Hybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# UC Public-Key Encryption: Prefix-Replay Lemma, Core State, and Pre-Key Alignment

This module supplies the reusable building blocks for the single-challenge 1CCA hybrid reduction in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction`:

1. A generic deterministic-tree prefix-replay equality (`runWith_split_replay`) allowing a
   two-phase adversary on fixed coins to log Phase-1 oracle replies, stop updating the state once a
   single trigger query fires (avoiding duplication of the core state), inject a challenge word at
   the trigger during Phase-2 replay, and finish executing under a Phase-2 oracle that agrees with
   the original oracle on post-injection states.
2. A signed success-probability cancellation lemma (`succProbability_bind_sub_eq`) for mixtures
   whose inactive branches cancel between two experiments.
3. Secret-key-free core hybrid state (`CorePKEState`), its total polynomial-time codecs built
   strictly from `Decoder` combinators, its state-size growth bound, and exact pre-key alignment
   (`eval_runWith_hybridOracle_eq_preKey`) lifting `E.keyGen κ` out of `hybridOracle`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SplitP1State`, `Cslib.Crypto.Protocols.UC.SplitP2State`,
  `Cslib.Crypto.Protocols.UC.splitFullOracle`, `Cslib.Crypto.Protocols.UC.splitP1Oracle`,
  `Cslib.Crypto.Protocols.UC.splitP2Oracle`, `Cslib.Crypto.Protocols.UC.runSplit`: two-phase
  prefix-replay state and semantic oracles on a deterministic word-oracle tree.
* `Cslib.Crypto.Protocols.UC.CorePKEState`, `Cslib.Crypto.Protocols.UC.PKEP1State`,
  `Cslib.Crypto.Protocols.UC.PKEP2State`, `Cslib.Crypto.Protocols.UC.PKESavedState`: core state
  without `sk`, phase states, and active Phase-1-to-Phase-2 saved payload (fields declared in
  serialized wire order so `enc_structure` preserves the framed layout).
* `Cslib.Crypto.Protocols.UC.encPKEPending0`, `Cslib.Crypto.Protocols.UC.encPKEReady0`,
  `Cslib.Crypto.Protocols.UC.encPKETable`, `Cslib.Crypto.Protocols.UC.encCorePKEState`,
  `Cslib.Crypto.Protocols.UC.decCorePKEState`, `Cslib.Crypto.Protocols.UC.encPKEP1State`,
  `Cslib.Crypto.Protocols.UC.encPKEP2State`, `Cslib.Crypto.Protocols.UC.encPKESavedActive`,
  `Cslib.Crypto.Protocols.UC.encPKESavedState`, `Cslib.Crypto.Protocols.UC.decPKESavedState`:
  tagged-sum and `enc_structure` binary encodings and total decoders.

## Main results

* `Cslib.Crypto.Protocols.UC.runWith_split_replay`: exact output-law identity for two-phase
  prefix replay on deterministic `OracleComp` trees.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Generic two-phase prefix replay on deterministic word-oracle trees -/

/-- Phase-1 prefix-logging state for deterministic-tree replay (fields in serialized wire order).
Once `challenge = some m`, both `core` and `revLog` stay frozen, so the pre-trigger state is
preserved without duplicating `core`. -/
structure SplitP1State (S M : Type) : Type where
  /-- Trigger payload captured at the unique split query, if reached. -/
  challenge : Option M := none
  /-- Phase-1 replies recorded in reverse order (`head` is the most recent reply). -/
  revLog : List (List Bool) := []
  /-- Current (or frozen pre-trigger) core state. -/
  core : S
  deriving DecidableEq, Repr

/-- Phase-2 replay state for deterministic-tree replay (fields in serialized wire order). -/
structure SplitP2State (S : Type) : Type where
  /-- Whether the challenge word has already been injected at the trigger query. -/
  injected : Bool := false
  /-- Remaining Phase-1 replies to replay verbatim, in forward order. -/
  replay : List (List Bool) := []
  /-- Frozen pre-trigger core state (during replay) or live post-injection core state. -/
  core : S
  deriving DecidableEq, Repr

section GenericReplay

variable {Q S M α : Type}

/-- Full single-pass stateful word oracle with a single trigger handler `chal` / `inject`. -/
@[expose] noncomputable def splitFullOracle (chal : M → PMF (List Bool))
    (step : Q → S → PMF (List Bool × S)) (trig : Q → S → Option M)
    (inject : Q → S → M → List Bool → List Bool × S) (q : Q) : StateT S PMF (List Bool) :=
  fun s =>
    match trig q s with
    | some m => (chal m).map (inject q s m)
    | none => step q s

/-- Phase-1 stateful word oracle that logs replies in reverse and freezes upon `trig`. -/
@[expose] noncomputable def splitP1Oracle (step : Q → S → PMF (List Bool × S))
    (trig : Q → S → Option M) (q : Q) : StateT (SplitP1State S M) PMF (List Bool) :=
  fun st =>
    match st.challenge with
    | some _ => PMF.pure ([], st)
    | none =>
      match trig q st.core with
      | some m => PMF.pure ([], { st with challenge := some m })
      | none => (step q st.core).map fun p =>
          (p.1, { st with core := p.2, revLog := p.1 :: st.revLog })

/-- Phase-2 stateful word oracle that pops `replay`, injects `ct` at the first post-replay trigger
query via `trig2`, and then delegates to `step2 ct`. -/
@[expose] noncomputable def splitP2Oracle (step2 : List Bool → Q → S → PMF (List Bool × S))
    (trig2 : Q → S → Option M) (inject : Q → S → M → List Bool → List Bool × S)
    (ct : List Bool) (q : Q) : StateT (SplitP2State S) PMF (List Bool) :=
  fun st =>
    match st.replay with
    | r :: rest => PMF.pure (r, { st with replay := rest })
    | [] =>
      if st.injected then
        (step2 ct q st.core).map fun p => (p.1, { st with core := p.2 })
      else
        match trig2 q st.core with
        | some m =>
          let p := inject q st.core m ct
          PMF.pure (p.1, { core := p.2, replay := [], injected := true })
        | none => (step2 ct q st.core).map fun p => (p.1, { st with core := p.2 })

/-- Two-phase split-and-replay execution of a deterministic oracle tree `t`. -/
@[expose] noncomputable def runSplit (chal : M → PMF (List Bool))
    (step : Q → S → PMF (List Bool × S)) (step2 : List Bool → Q → S → PMF (List Bool × S))
    (trig trig2 : Q → S → Option M) (inject : Q → S → M → List Bool → List Bool × S)
    (t : OracleComp (fun _ : Q => List Bool) α) (s : S) : PMF α :=
  ((OracleComp.interpret (splitP1Oracle step trig) t).run ⟨none, [], s⟩).bind fun p =>
    match p.2.challenge with
    | some m => (chal m).bind fun ct =>
        ((OracleComp.interpret (splitP2Oracle step2 trig2 inject ct) t).run
          ⟨false, p.2.revLog.reverse, p.2.core⟩).map Prod.fst
    | none => PMF.pure p.1

private theorem runP1_frozen (step : Q → S → PMF (List Bool × S)) (trig : Q → S → Option M)
    (t : OracleComp (fun _ : Q => List Bool) α) (s : S) (rev : List (List Bool)) (m : M) :
    ∃ a, (OracleComp.interpret (splitP1Oracle step trig) t).run ⟨some m, rev, s⟩ =
      PMF.pure (a, ⟨some m, rev, s⟩) := by
  induction t using OracleComp.induction with
  | pure a => exact ⟨a, rfl⟩
  | query_bind q cont ih =>
    obtain ⟨a, ha⟩ := ih []
    refine ⟨a, ?_⟩
    change ((splitP1Oracle step trig q ⟨some m, rev, s⟩).bind fun p =>
      (OracleComp.interpret (splitP1Oracle step trig) (cont p.1)).run p.2) = _
    simp only [splitP1Oracle, PMF.pure_bind]
    exact ha

private theorem runP1_shift (step : Q → S → PMF (List Bool × S)) (trig : Q → S → Option M)
    (t : OracleComp (fun _ : Q => List Bool) α) (s : S) (rev suf : List (List Bool)) :
    (OracleComp.interpret (splitP1Oracle step trig) t).run ⟨none, rev ++ suf, s⟩ =
      ((OracleComp.interpret (splitP1Oracle step trig) t).run ⟨none, rev, s⟩).map
        fun p => (p.1, { p.2 with revLog := p.2.revLog ++ suf }) := by
  induction t using OracleComp.induction generalizing s rev with
  | pure a =>
    change PMF.pure (a, SplitP1State.mk none (rev ++ suf) s) =
      (PMF.pure (a, SplitP1State.mk none rev s)).map _
    simp only [PMF.pure_map]
  | query_bind q cont ih =>
    change ((splitP1Oracle step trig q ⟨none, rev ++ suf, s⟩).bind fun p =>
        (OracleComp.interpret (splitP1Oracle step trig) (cont p.1)).run p.2) =
      (((splitP1Oracle step trig q ⟨none, rev, s⟩).bind fun p =>
        (OracleComp.interpret (splitP1Oracle step trig) (cont p.1)).run p.2)).map _
    dsimp only [splitP1Oracle]
    cases htr : trig q s with
    | some m =>
      obtain ⟨a, ha1⟩ := runP1_frozen step trig (cont []) s (rev ++ suf) m
      obtain ⟨b, hb1⟩ := runP1_frozen step trig (cont []) s rev m
      have hdet : ∀ (u : OracleComp (fun _ : Q => List Bool) α) (r₁ r₂ : List (List Bool)),
          ((OracleComp.interpret (splitP1Oracle step trig) u).run ⟨some m, r₁, s⟩).map Prod.fst =
            ((OracleComp.interpret (splitP1Oracle step trig) u).run ⟨some m, r₂, s⟩).map
              Prod.fst := by
        intro u r₁ r₂
        induction u using OracleComp.induction with
        | pure x =>
          change (PMF.pure (x, SplitP1State.mk (some m) r₁ s)).map Prod.fst =
            (PMF.pure (x, SplitP1State.mk (some m) r₂ s)).map Prod.fst
          simp only [PMF.pure_map]
        | query_bind q' c' ih' =>
          change (((splitP1Oracle step trig q' ⟨some m, r₁, s⟩).bind fun p =>
            (OracleComp.interpret (splitP1Oracle step trig) (c' p.1)).run p.2)).map Prod.fst =
            (((splitP1Oracle step trig q' ⟨some m, r₂, s⟩).bind fun p =>
            (OracleComp.interpret (splitP1Oracle step trig) (c' p.1)).run p.2)).map Prod.fst
          simp only [splitP1Oracle, PMF.pure_bind]
          exact ih' []
      have hab : a = b := by
        have h := hdet (cont []) (rev ++ suf) rev
        rw [ha1, hb1, PMF.pure_map, PMF.pure_map] at h
        have ha := congrArg (fun p : PMF α => p a) h
        simp only [PMF.pure_apply, ↓reduceIte] at ha
        by_contra hne
        simp [hne] at ha
      subst hab
      simp only [PMF.pure_bind, ha1, hb1, PMF.pure_map]
    | none =>
      simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, ← List.cons_append]
      exact congrArg _ (funext fun p => ih p.1 p.2 (p.1 :: rev))

private theorem runP2_injected (chal : M → PMF (List Bool))
    (step : Q → S → PMF (List Bool × S)) (step2 : List Bool → Q → S → PMF (List Bool × S))
    (trig trig2 : Q → S → Option M) (inject : Q → S → M → List Bool → List Bool × S)
    (Inv : List Bool → S → Prop)
    (htrig_none : ∀ ct s, Inv ct s → ∀ q, trig q s = none)
    (hstep_eq : ∀ ct s, Inv ct s → ∀ q, step2 ct q s = step q s)
    (hstep_inv : ∀ ct s, Inv ct s → ∀ q r s', (r, s') ∈ (step q s).support → Inv ct s')
    (ct : List Bool) (t : OracleComp (fun _ : Q => List Bool) α) (s : S) (hinv : Inv ct s) :
    ((OracleComp.interpret (splitP2Oracle step2 trig2 inject ct) t).run ⟨true, [], s⟩).map
        Prod.fst =
      ((OracleComp.interpret (splitFullOracle chal step trig inject) t).run s).map Prod.fst := by
  induction t using OracleComp.induction generalizing s with
  | pure a =>
    change (PMF.pure (a, SplitP2State.mk true [] s)).map Prod.fst = (PMF.pure (a, s)).map Prod.fst
    simp only [PMF.pure_map]
  | query_bind q cont ih =>
    change (((splitP2Oracle step2 trig2 inject ct q ⟨true, [], s⟩).bind fun p =>
        (OracleComp.interpret (splitP2Oracle step2 trig2 inject ct) (cont p.1)).run p.2)).map
        Prod.fst =
      (((splitFullOracle chal step trig inject q s).bind fun p =>
        (OracleComp.interpret (splitFullOracle chal step trig inject) (cont p.1)).run p.2)).map
        Prod.fst
    simp only [splitP2Oracle, ↓reduceIte, splitFullOracle, htrig_none ct s hinv q,
      hstep_eq ct s hinv q, PMF.bind_map, PMF.map_bind, Function.comp_def]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hm =>
      ih r s' (hstep_inv ct s hinv q r s' hm)

/-- Exact two-phase prefix-replay equality on any deterministic oracle tree `t`. -/
theorem runWith_split_replay (chal : M → PMF (List Bool))
    (step : Q → S → PMF (List Bool × S)) (step2 : List Bool → Q → S → PMF (List Bool × S))
    (trig trig2 : Q → S → Option M) (inject : Q → S → M → List Bool → List Bool × S)
    (Inv : List Bool → S → Prop)
    (htrig2 : ∀ q s m, trig q s = some m → trig2 q s = some m)
    (hinj : ∀ q s m ct, trig q s = some m → Inv ct (inject q s m ct).2)
    (htrig_none : ∀ ct s, Inv ct s → ∀ q, trig q s = none)
    (hstep_eq : ∀ ct s, Inv ct s → ∀ q, step2 ct q s = step q s)
    (hstep_inv : ∀ ct s, Inv ct s → ∀ q r s', (r, s') ∈ (step q s).support → Inv ct s')
    (t : OracleComp (fun _ : Q => List Bool) α) (s : S) :
    ((OracleComp.interpret (splitFullOracle chal step trig inject) t).run s).map Prod.fst =
      runSplit chal step step2 trig trig2 inject t s := by
  induction t using OracleComp.induction generalizing s with
  | pure a =>
    change (PMF.pure (a, s)).map Prod.fst = (PMF.pure (a, SplitP1State.mk none [] s)).bind _
    simp only [PMF.pure_map, PMF.pure_bind]
  | query_bind q cont ih =>
    unfold runSplit
    change (((splitFullOracle chal step trig inject q s).bind fun p =>
        (OracleComp.interpret (splitFullOracle chal step trig inject) (cont p.1)).run p.2)).map
        Prod.fst =
      (((splitP1Oracle step trig q ⟨none, [], s⟩).bind fun p =>
        (OracleComp.interpret (splitP1Oracle step trig) (cont p.1)).run p.2)).bind _
    dsimp only [splitFullOracle, splitP1Oracle]
    cases htr : trig q s with
    | some m =>
      obtain ⟨a, ha⟩ := runP1_frozen step trig (cont []) s [] m
      simp only [PMF.bind_map, PMF.map_bind, PMF.pure_bind, ha, List.reverse_nil, Function.comp_def]
      refine congrArg _ (funext fun ct => ?_)
      change ((OracleComp.interpret (splitFullOracle chal step trig inject)
          (cont (inject q s m ct).1)).run (inject q s m ct).2).map Prod.fst =
        (((splitP2Oracle step2 trig2 inject ct q ⟨false, [], s⟩).bind fun p =>
          (OracleComp.interpret (splitP2Oracle step2 trig2 inject ct) (cont p.1)).run p.2)).map
          Prod.fst
      simp only [splitP2Oracle, Bool.false_eq_true, ↓reduceIte, htrig2 q s m htr, PMF.pure_bind]
      exact (runP2_injected chal step step2 trig trig2 inject Inv htrig_none hstep_eq hstep_inv ct
        (cont (inject q s m ct).1) (inject q s m ct).2 (hinj q s m ct htr)).symm
    | none =>
      simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def]
      refine congrArg _ (funext fun ⟨r, s'⟩ => ?_)
      have hsh := runP1_shift step trig (cont r) s' [] [r]
      simp only [List.nil_append] at hsh
      rw [hsh, PMF.bind_map]
      refine (ih r s').trans (congrArg _ (funext fun ⟨out1, st1⟩ => ?_))
      cases hch : st1.challenge with
      | none => simp only [Function.comp_def, hch]
      | some m =>
        simp only [Function.comp_def, hch, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append]
        refine congrArg _ (funext fun ct => ?_)
        change _ = (((splitP2Oracle step2 trig2 inject ct q
          ⟨false, r :: st1.revLog.reverse, st1.core⟩).bind fun p =>
            (OracleComp.interpret (splitP2Oracle step2 trig2 inject ct) (cont p.1)).run p.2)).map
            Prod.fst
        simp only [splitP2Oracle, PMF.pure_bind]

private theorem runWith_runCoins_eq_interpret {k : ℕ} {Control Op Store : Type} [DecidableEq Op]
    (machine : Turing.MultiTapePTM k Bool Control Op)
    (oracle : Op × List Bool → StateT Store PMF (List Bool))
    (coins input : List Bool) (s : Store) :
    ProbOracleComp.runWith oracle
        (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins input) s =
      (OracleComp.interpret oracle
        (machine.runCoins (fun op w =>
          OracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, w))
          coins input)).run s := by
  have hsub : machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins input =
      OracleComp.interpret (fun q => ProbOracleComp.query q)
        (machine.runCoins (fun op w =>
          OracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, w))
          coins input) := by
    rw [Turing.MultiTapePTM.interpret_runCoins]
    simp only [OracleComp.interpret_query]
  rw [hsub, ProbOracleComp.runWith_eq_run_interpret]
  let h := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle
  have hinterp : ∀ {β : Type} (t : OracleComp (fun _ : Op × List Bool => List Bool) β),
      OracleComp.interpret h (OracleComp.interpret (fun q => ProbOracleComp.query q) t) =
        OracleComp.interpret oracle t := by
    intro β t
    induction t using OracleComp.induction with
    | pure a => rfl
    | query_bind q cont ih =>
      simp only [ProbOracleComp.query, h]
      exact congrArg _ (funext ih)
  rw [hinterp]

end GenericReplay

private theorem succProbability_bind_sub_eq {α : Type} (μ : PMF α) (f₁ f₂ g₁ g₂ : α → PMF Bool)
    (h : ∀ a ∈ μ.support,
      (f₁ a true).toReal - (f₂ a true).toReal = (g₁ a true).toReal - (g₂ a true).toReal) :
    (Game.succProbability (μ.bind f₁) : ℝ) - Game.succProbability (μ.bind f₂) =
      (Game.succProbability (μ.bind g₁) : ℝ) - Game.succProbability (μ.bind g₂) := by
  have hsum : ∀ p : α → PMF Bool, Summable (fun a => (μ a).toReal * (p a true).toReal) ∧
      (Game.succProbability (μ.bind p) : ℝ) = ∑' a, (μ a).toReal * (p a true).toReal := by
    intro p
    have hμ_sum : Summable (fun a => (μ a).toReal) := by
      have ht := μ.tsum_coe
      exact ENNReal.summable_toReal (by rw [ht]; exact ENNReal.one_ne_top)
    have hp_sum : Summable (fun a => (μ a).toReal * (p a true).toReal) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (by
          simpa only [ENNReal.toReal_one] using
            ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (p a) true))) hμ_sum
    refine ⟨hp_sum, ?_⟩
    rw [Game.coe_succProbability, PMF.bind_apply, ENNReal.tsum_toReal_eq]
    · exact tsum_congr fun a => ENNReal.toReal_mul
    · intro a
      exact ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (p a) true)
  rw [(hsum f₁).2, (hsum f₂).2, (hsum g₁).2, (hsum g₂).2,
    ← (hsum f₁).1.tsum_sub (hsum f₂).1, ← (hsum g₁).1.tsum_sub (hsum g₂).1]
  refine tsum_congr fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · simp only [← mul_sub]
    exact congrArg ((μ a).toReal * ·) (h a ((PMF.mem_support_iff μ a).mpr ha))

/-! ### Secret-key-free core hybrid state and total `Decoder` codecs -/

/-- Secret-key-free core state shared by the pre-key hybrid oracle and the 1CCA reduction
(fields declared in serialized wire order so the growing `table` sits last). -/
structure CorePKEState : Type where
  /-- Whether the single challenge public key `pk` has been installed via `.deliver0`. -/
  keyInstalled : Bool := false
  /-- Pending decryptor request awaiting `.deliver0`. -/
  pending0 : Option PKEPending0 := none
  /-- Delivered decryptor result readable via `.poll`. -/
  ready0 : Option PKEReady0 := none
  /-- Pending encryption request `(pk', m)` awaiting `.deliver1`. -/
  pending1 : Option (List Bool × List Bool) := none
  /-- Delivered encryptor output readable via `.poll`. -/
  ready1 : Option PKEOutput := none
  /-- Number of honest-key encryptions delivered so far (unary-framed before `table`). -/
  encCount : ℕ := 0
  /-- First-write-wins table recording `(c, m)` for honest-key encryptions. -/
  table : List (List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-- Phase-1 reduction state (`SplitP1State` over `CorePKEState` and challenge message `m`). -/
abbrev PKEP1State : Type := SplitP1State CorePKEState (List Bool)

/-- Phase-2 reduction state (`SplitP2State` over `CorePKEState`). -/
abbrev PKEP2State : Type := SplitP2State CorePKEState

/-- Active payload passed from Phase 1 to Phase 2 inside the 1CCA adversary's saved state word. -/
structure PKESavedState : Type where
  /-- Challenge public key `pk`. -/
  pk : List Bool
  /-- Sampled auxiliary input `z`. -/
  aux : List Bool
  /-- Fixed coin tape for deterministic replay of the absorbed environment machine. -/
  coins : List Bool
  /-- Frozen pre-trigger core state. -/
  core : CorePKEState
  /-- Phase-1 word replies in forward order. -/
  replay : List (List Bool)
  deriving DecidableEq, Repr

private def pkePending0Equiv : PKEPending0 ≃ Unit ⊕ List Bool where
  toFun | .keyGen => .inl () | .decrypt c => .inr c
  invFun | .inl () => .keyGen | .inr c => .decrypt c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | _ <;> rfl

private def pkeReady0Equiv : PKEReady0 ≃ List Bool ⊕ List Bool ⊕ Option (List Bool) where
  toFun
    | .publicKey pk => .inl pk
    | .decryptTable c => .inr (.inl c)
    | .plaintext m? => .inr (.inr m?)
  invFun
    | .inl pk => .publicKey pk
    | .inr (.inl c) => .decryptTable c
    | .inr (.inr m?) => .plaintext m?
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

/-- Tagged-sum binary encoding for `PKEPending0` (`Unit ⊕ List Bool`). -/
def encPKEPending0 : PKEPending0 ↪ List Bool :=
  pkePending0Equiv.toEmbedding.trans (encSum encUnit encBits)

/-- Tagged-sum binary encoding for `PKEReady0` (`List Bool ⊕ List Bool ⊕ Option (List Bool)`). -/
def encPKEReady0 : PKEReady0 ↪ List Bool :=
  pkeReady0Equiv.toEmbedding.trans (encSum encBits (encSum encBits (encOption encBits)))

/-- Named binary encoding for the ciphertext-plaintext lookup table. -/
@[expose] def encPKETable : List (List Bool × List Bool) ↪ List Bool :=
  encList (encPair encBits encBits)

/-- Multi-tape record encoding of `CorePKEState` in declaration (= wire) order. -/
enc_structure encCorePKEState : CorePKEState where
  keyInstalled : encBool,
  pending0 : (encOption encPKEPending0),
  ready0 : (encOption encPKEReady0),
  pending1 : (encOption (encPair encBits encBits)),
  ready1 : (encOption pkeInputPort.reply),
  encCount : encUnary,
  table : encPKETable

/-- Multi-tape record encoding of `PKEP1State` (`challenge`, `revLog`, `core`). -/
enc_structure encPKEP1State : SplitP1State CorePKEState (List Bool) where
  challenge : (encOption encBits),
  revLog : (encList encBits),
  core : encCorePKEState

/-- Multi-tape record encoding of `PKEP2State` (`injected`, `replay`, `core`). -/
enc_structure encPKEP2State : SplitP2State CorePKEState where
  injected : encBool,
  replay : (encList encBits),
  core : encCorePKEState

/-- Multi-tape record encoding of the active `PKESavedState` payload. -/
enc_structure encPKESavedActive : PKESavedState where
  pk : encBits,
  aux : encBits,
  coins : encBits,
  core : encCorePKEState,
  replay : (encList encBits)

private def decoderOfEncEq {α : Type} {e₁ e₂ : α ↪ List Bool} (h : ∀ a, e₁ a = e₂ a)
    (D : Decoder e₁) : Decoder e₂ where
  decode := D.decode
  decode_enc a := by rw [← h a]; exact D.decode_enc a
  computable := Function.Embedding.ext h ▸ D.computable

private def corePKEStateEquiv :
    CorePKEState ≃ Bool × Option PKEPending0 × Option PKEReady0 ×
      Option (List Bool × List Bool) × Option PKEOutput × ℕ × List (List Bool × List Bool) where
  toFun s := (s.keyInstalled, s.pending0, s.ready0, s.pending1, s.ready1, s.encCount, s.table)
  invFun | (ki, p0, r0, p1, r1, cnt, tbl) => ⟨ki, p0, r0, p1, r1, cnt, tbl⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _⟩; rfl

private def pkeSavedStateEquiv :
    PKESavedState ≃ List Bool × List Bool × List Bool × CorePKEState × List (List Bool) where
  toFun s := (s.pk, s.aux, s.coins, s.core, s.replay)
  invFun | (pk, aux, coins, core, replay) => ⟨pk, aux, coins, core, replay⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

/-- Total polynomial-time decoder for `encCorePKEState`. -/
def decCorePKEState : Decoder encCorePKEState :=
  decoderOfEncEq (fun s => (encCorePKEState_apply s).symm)
    ((Decoder.pair Decoder.bool (Decoder.pair
      (Decoder.option ((Decoder.sum Decoder.unit Decoder.bits).mapEquiv pkePending0Equiv))
      (Decoder.pair (Decoder.option ((Decoder.sum Decoder.bits
        (Decoder.sum Decoder.bits (Decoder.option Decoder.bits))).mapEquiv pkeReady0Equiv))
      (Decoder.pair (Decoder.option (Decoder.pair Decoder.bits Decoder.bits))
      (Decoder.pair (Decoder.option pkeInputPort.replyDecoder)
      (Decoder.pair Decoder.unary
        (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)))))))).mapEquiv corePKEStateEquiv)

/-- Named binary encoding for optional Phase-1-to-Phase-2 saved reduction state. -/
@[expose] def encPKESavedState : Option PKESavedState ↪ List Bool :=
  encOption encPKESavedActive

/-- Total polynomial-time decoder for `encPKESavedState`. -/
def decPKESavedState : Decoder encPKESavedState :=
  Decoder.option (decoderOfEncEq (fun s => (encPKESavedActive_apply s).symm)
    ((Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
      (Decoder.pair decCorePKEState (Decoder.list Decoder.bits))))).mapEquiv pkeSavedStateEquiv))

private theorem length_snd_le_encPKETable {tbl : List (List Bool × List Bool)}
    {entry : List Bool × List Bool} (hmem : entry ∈ tbl) :
    entry.2.length ≤ (encPKETable tbl).length := by
  induction tbl with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [encPKETable, encList_cons, List.length_append]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have : entry.2.length ≤ (encPair encBits encBits entry).length := by enc_len
      have hfr := length_frame (encPair encBits encBits entry)
      omega
    · have := ih htl
      simp only [encPKETable] at this
      omega

private theorem length_encCorePKEState (s : CorePKEState) :
    (encCorePKEState s).length =
      2 * (encBool s.keyInstalled).length + 1 +
      (2 * (encOption encPKEPending0 s.pending0).length + 1 +
      (2 * (encOption encPKEReady0 s.ready0).length + 1 +
      (2 * (encOption (encPair encBits encBits) s.pending1).length + 1 +
      (2 * (encOption pkeInputPort.reply s.ready1).length + 1 +
      (2 * s.encCount + 1 + (encPKETable s.table).length))))) := by
  simp only [encCorePKEState_apply, length_encPair, encUnary_apply, List.length_replicate]

/-! ### Pre-sampled key hybrid oracle and exact alignment with `hybridOracle` -/

private def corePartyStep (validMsg : List Bool → Bool) (i : Fin 2) (x : PKEInput)
    (s : CorePKEState) : Option PKEOutput × CorePKEState :=
  if i = 0 then
    match x with
    | .keyGen => (none, if !s.keyInstalled && s.pending0.isNone then
        { s with pending0 := some .keyGen } else s)
    | .decrypt c => (none, if s.keyInstalled && s.pending0.isNone then
        { s with pending0 := some (.decrypt c) } else s)
    | .poll => match s.ready0 with
      | none => (none, s)
      | some (.publicKey pk) => (some (.publicKey pk), s)
      | some (.decryptTable c) => (some (.plaintext (s.table.lookup c)), s)
      | some (.plaintext m?) => (some (.plaintext m?), s)
    | .encrypt _ _ => (none, s)
  else
    match x with
    | .encrypt pk' m => (none, if s.pending1.isNone && validMsg m then
        { s with pending1 := some (pk', m) } else s)
    | .poll => (s.ready1, s)
    | _ => (none, s)

private noncomputable def coreProtocolStep (E : WordPKEScheme) (split κ : ℕ)
    (keys : List Bool × List Bool) :
    (q : (Fin 2 × PKEInput) ⊕ PKENetQ) → StateT CorePKEState PMF
      (protocolSpec 2 PKEInput PKEOutput PKENetQ Unit q)
  | .inl (i, x), s => PMF.pure (corePartyStep (E.validMsg κ) i x s)
  | .inr .deliver0, s =>
    match s.pending0 with
    | some .keyGen =>
      PMF.pure ((), { s with
        keyInstalled := true, pending0 := none, ready0 := some (.publicKey keys.1) })
    | some (.decrypt c) =>
      let r0' := if (s.table.lookup c).isSome then PKEReady0.decryptTable c
        else PKEReady0.plaintext (if s.keyInstalled then E.decrypt κ keys.2 c else none)
      PMF.pure ((), { s with pending0 := none, ready0 := some r0' })
    | none => PMF.pure ((), s)
  | .inr .deliver1, s =>
    match s.pending1 with
    | some (pk', m) =>
      if s.keyInstalled && (keys.1 == pk') then
        let msg := if s.encCount < split then E.dummy κ m else m
        (E.encrypt κ pk' msg).eval.map fun c => ((), { s with
          pending1 := none, ready1 := some (.ciphertext c)
          table := insertTableIfAbsent s.table c m, encCount := s.encCount + 1 })
      else
        (E.encrypt κ pk' m).eval.map fun c =>
          ((), { s with pending1 := none, ready1 := some (.ciphertext c) })
    | none => PMF.pure ((), s)

private noncomputable def coreHybridOracle (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    (keys : List Bool × List Bool) :
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) → StateT CorePKEState PMF
      (execSpec 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) q)
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, s) else coreProtocolStep E split κ keys (.inl (i, x)) s
  | .inr (.inl (i, x)), s =>
    if i ∈ C then (coreProtocolStep E split κ keys (.inl (i, x)) s).map fun p => (.inl p.1, p.2)
    else PMF.pure (.inl none, s)
  | .inr (.inr nq), s =>
    (coreProtocolStep E split κ keys (.inr nq) s).map fun p => (.inr p.1, p.2)

private def hybridToCore (h : HybridPKEState) : CorePKEState where
  keyInstalled := h.keys.isSome
  pending0 := h.pending0
  ready0 := h.ready0.map toPKEReady0
  pending1 := h.pending1
  ready1 := h.ready1
  encCount := h.encCount
  table := h.table

private noncomputable def relatePreKey (E : WordPKEScheme) (κ : ℕ) (h : HybridPKEState) :
    PMF ((List Bool × List Bool) × CorePKEState) :=
  match h.keys with
  | none => (E.keyGen κ).eval.map fun ks => (ks, hybridToCore h)
  | some ks => PMF.pure (ks, hybridToCore h)

private theorem preKey_protocol_step (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (s : HybridPKEState)
    (hinv : s.pending0 = some .keyGen → s.keys = none) :
    (Machine.closeEval (((hybridMachine E split κ C).handle q).run s)).bind
      (fun p => (relatePreKey E κ p.2).map (p.1, ·)) =
      (relatePreKey E κ s).bind fun ⟨ks, cs⟩ =>
        (coreProtocolStep E split κ ks q cs).map fun p => (p.1, ks, p.2) := by
  rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
  rcases q with ⟨i, x⟩ | (_ | _)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | keyGen => cases keys <;> cases p0 <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            StateT.run, PMF.map]
      | decrypt _ => cases keys <;> cases p0 <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            StateT.run, PMF.map]
      | poll => cases keys <;> rcases r0 with _ | (_ | _ | _) <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            toPKEReady0, StateT.run, PMF.map]
      | encrypt _ _ => cases keys <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            StateT.run, PMF.map]
    · cases x with
      | encrypt _ m => cases keys <;> cases p1 <;> cases hv : E.validMsg κ m <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            StateT.run, hv, PMF.map]
      | poll | keyGen | decrypt _ => cases keys <;>
          simp [hybridMachine, coreProtocolStep, corePartyStep, relatePreKey, hybridToCore,
            StateT.run, PMF.map]
  · rcases p0 with _ | (_ | c)
    · cases keys <;>
        simp [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, StateT.run, PMF.map]
    · have hk : keys = none := hinv rfl; subst hk
      simp [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, toPKEReady0,
        StateT.run, PMF.map]
    · cases keys <;> cases hlu : (tbl.lookup c).isSome <;>
        simp [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, toPKEReady0,
          StateT.run, hlu, PMF.map]
  · rcases p1 with _ | ⟨pk', m⟩
    · cases keys <;>
        simp [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, StateT.run, PMF.map]
    · cases keys with
      | none =>
        simp only [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, StateT.run,
          Option.map_none, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          reduceCtorEq, beq_iff_eq, Machine.closeEval_bind, Machine.closeEval_sample,
          Machine.closeEval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        exact PMF.bind_comm _ _ _
      | some ks =>
        by_cases hmatch : ks.1 = pk' <;>
          simp [hybridMachine, coreProtocolStep, relatePreKey, hybridToCore, StateT.run, hmatch,
            PMF.map, Function.comp_def]

private theorem runWith_fixedKey {ι α K S : Type} {spec : ι → Type}
    (o : K → (q : ι) → StateT S PMF (spec q)) (prog : ProbOracleComp spec α) (k : K) (s : S) :
    (ProbOracleComp.runWith (fun q (ks : K × S) =>
      (o ks.1 q ks.2).map fun p => (p.1, ks.1, p.2)) prog (k, s)).map Prod.fst =
      (ProbOracleComp.runWith (o k) prog s).map Prod.fst := by
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    change (PMF.pure (a, k, s)).map Prod.fst = (PMF.pure (a, s)).map Prod.fst
    simp only [PMF.pure_map]
  | query_bind q cont ih =>
    rcases q with n | q
    · change (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont)
          (k, s)).map Prod.fst =
        (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) s).map
          Prod.fst
      simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      exact congrArg _ (funext fun a => ih a s)
    · change (ProbOracleComp.runWith _ (ProbOracleComp.query q >>= cont) (k, s)).map Prod.fst =
        (ProbOracleComp.runWith _ (ProbOracleComp.query q >>= cont) s).map Prod.fst
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_map,
        PMF.map_bind, Function.comp_def]
      exact congrArg _ (funext fun ⟨r, s'⟩ => ih r s')

private theorem eval_runWith_hybridOracle_eq_preKey (E : WordPKEScheme) (split κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : WordOracleComp pkeExecWire.Channel α) :
    (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E split κ C)) prog {}).map
        Prod.fst =
      (E.keyGen κ).eval.bind fun keys =>
        (ProbOracleComp.runWith (pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys))
          prog {}).map Prod.fst := by
  let Inv : HybridPKEState → Prop := fun h => h.pending0 = some .keyGen → h.keys = none
  let oR : pkeExecWire.Channel × List Bool →
      StateT ((List Bool × List Bool) × CorePKEState) PMF (List Bool) :=
    fun q ⟨ks, cs⟩ =>
      (pkeExecWire.encodeOracle (coreHybridOracle E split κ C ks) q cs).map fun p =>
        (p.1, ks, p.2)
  have hpres : ∀ q s, Inv s → ∀ r t,
      (r, t) ∈ (pkeExecWire.encodeOracle (hybridOracle E split κ C) q s).support → Inv t := by
    intro q s hs r t ht
    rw [WordInterface.encodeOracle_apply] at ht
    obtain ⟨⟨a, u⟩, hu, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
    refine routed_rel_of_protocol C (hybridMachine E split κ C)
      (fun u v => Inv u → Inv v) (fun _ h => h) (fun pq st a' v hv hst => ?_)
      (pkeExecWire.decodeQuery q.1 q.2) s a u hu hs
    rcases pq with ⟨i, x⟩ | (_ | _)
    · rcases hybridMachine_party_support_cases hv with
        rfl | ⟨hk, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · exact hst
      · exact fun _ => hk
      · exact fun h => by cases h
      · exact hst
    · rcases st with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
      rcases p0 with _ | (_ | _) <;> dsimp only [hybridMachine, StateT.run] at hv
      · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hv)).2 ▸ hst
      · obtain ⟨_, _, hEq'⟩ := Machine.mem_support_closeEval_bind.mp hv
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq')
        exact fun h => by cases h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hv)
        exact fun h => by cases h
    · rcases st with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
      rcases p1 with _ | ⟨pk', m⟩ <;> dsimp only [hybridMachine, StateT.run] at hv
      · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hv)).2 ▸ hst
      · by_cases hm : (keys.map Prod.fst == some pk') = true <;>
          (simp only [hm, ↓reduceIte] at hv
           obtain ⟨_, _, hEq'⟩ := Machine.mem_support_closeEval_bind.mp hv
           obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq')
           exact hst)
  have hstep : ∀ q s, Inv s →
      (pkeExecWire.encodeOracle (hybridOracle E split κ C) q s).bind
        (fun p => (relatePreKey E κ p.2).map (p.1, ·)) =
      (relatePreKey E κ s).bind (oR q) := by
    intro q s hs
    have hwrap : ∀ {γ δ : Type} (f : γ → δ) (μ : PMF (γ × HybridPKEState))
        (ν : (List Bool × List Bool) × CorePKEState →
          PMF (γ × (List Bool × List Bool) × CorePKEState)),
        μ.bind (fun p => (relatePreKey E κ p.2).map (p.1, ·)) = (relatePreKey E κ s).bind ν →
        (μ.map fun p => (f p.1, p.2)).bind (fun p => (relatePreKey E κ p.2).map (p.1, ·)) =
          (relatePreKey E κ s).bind fun x => (ν x).map fun p => (f p.1, p.2) := by
      intro γ δ f μ ν h
      have hm := congrArg (PMF.map fun p : γ × (List Bool × List Bool) × CorePKEState =>
        (f p.1, p.2)) h
      simpa only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] using hm
    rcases q with ⟨ch, w⟩
    simp only [oR, WordInterface.encodeOracle_apply]
    refine (hwrap (pkeExecWire.reply (pkeExecWire.decodeQuery ch w))
      (hybridOracle E split κ C (pkeExecWire.decodeQuery ch w) s)
      (fun x => (coreHybridOracle E split κ C x.1 (pkeExecWire.decodeQuery ch w) x.2).map
        fun p => (p.1, x.1, p.2)) ?_).trans
      (congrArg (PMF.bind _) (funext fun ⟨ks, cs⟩ => by
        simp only [PMF.map_comp, Function.comp_def]))
    rcases pkeExecWire.decodeQuery ch w with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
    · by_cases hi : i ∈ C
      · simp only [hybridOracle, coreHybridOracle, corruptRouter_handle_inl_of_mem C _ hi, hi,
          ↓reduceIte]
        change (Machine.closeEval (pure (none, s))).bind _ =
          (relatePreKey E κ s).bind fun x => (PMF.pure (none, x.2)).map fun p => (p.1, x.1, p.2)
        simp only [Machine.closeEval_pure, PMF.pure_bind, PMF.map, Function.comp_def]
      · simp only [hybridOracle, coreHybridOracle, corruptRouter_handle_inl_of_notMem C _ hi, hi,
          ↓reduceIte]
        exact preKey_protocol_step E split κ C (.inl (i, x)) s hs
    · by_cases hi : i ∈ C
      · rw [show hybridOracle E split κ C (.inr (.inl (i, x))) s = _ from
          closeEval_corruptRouter_inr_inl_mem C (hybridMachine E split κ C) hi x s]
        simp only [coreHybridOracle, hi, ↓reduceIte]
        refine (hwrap (Sum.inl (β := Unit)) _
          (fun p => (coreProtocolStep E split κ p.1 (.inl (i, x)) p.2).map
            fun r => (r.1, p.1, r.2))
          (preKey_protocol_step E split κ C (.inl (i, x)) s hs)).trans
          (congrArg (PMF.bind _) (funext fun ⟨ks, cs⟩ => by
            simp only [PMF.map_comp, Function.comp_def]))
      · simp only [hybridOracle, coreHybridOracle, corruptRouter_handle_inr_inl_of_notMem C _ hi,
          hi, ↓reduceIte]
        change (Machine.closeEval (pure (Sum.inl (β := Unit) none, s))).bind _ =
          (relatePreKey E κ s).bind fun x =>
            (PMF.pure (Sum.inl (β := Unit) none, x.2)).map fun p => (p.1, x.1, p.2)
        simp only [Machine.closeEval_pure, PMF.pure_bind, PMF.map, Function.comp_def]
    · rw [show hybridOracle E split κ C (.inr (.inr nq)) s = _ from
        closeEval_corruptRouter_inr_inr C (hybridMachine E split κ C) nq s]
      simp only [coreHybridOracle]
      refine (hwrap (Sum.inr (α := Option PKEOutput)) _
        (fun p => (coreProtocolStep E split κ p.1 (.inr nq) p.2).map fun r => (r.1, p.1, r.2))
        (preKey_protocol_step E split κ C (.inr nq) s hs)).trans
        (congrArg (PMF.bind _) (funext fun ⟨ks, cs⟩ => by
          simp only [PMF.map_comp, Function.comp_def]))
  have hsim := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_simulation_of_invariant
    (pkeExecWire.encodeOracle (hybridOracle E split κ C)) oR (relatePreKey E κ) Inv hpres hstep
    prog {} (fun h => by cases h))
  have hrel0 : relatePreKey E κ {} = (E.keyGen κ).eval.map (·, ({} : CorePKEState)) := rfl
  rw [hrel0, PMF.bind_map] at hsim
  have hsim' : (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E split κ C)) prog
      {}).map Prod.fst =
      (E.keyGen κ).eval.bind fun ks =>
        (ProbOracleComp.runWith oR prog (ks, ({} : CorePKEState))).map Prod.fst := by
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, PMF.bind_const, Function.comp_def] using hsim
  refine hsim'.trans (congrArg (PMF.bind _) (funext fun ks => ?_))
  exact runWith_fixedKey (fun k => pkeExecWire.encodeOracle (coreHybridOracle E split κ C k))
    prog ks {}

end Cslib.Crypto.Protocols.UC
