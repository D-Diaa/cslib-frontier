/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.Encryption.CCA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Hybrid
public import CslibFrontier.Languages.Probabilistic.UniformNat
-- Reads private `decCorePKEState` from `Replay`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Replay
-- Reads private `encPKEChan`, `encPKEReq`, `encCoreTrigIn`, `CoreStepCall`, `encCoreStepCall`, `pkeAckWord`,
-- `coreTriggerNoSplit`, `coreTrigger`, `coreInject`, `coreExecStep`,
-- `pending1_of_coreTriggerNoSplit_eq_some`, and private poly-time/PPT step certificates.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep
-- Reads private `CoreBound`, `CoreBound.mono`, `coreBound_of_encCore`, `coreBound_coreInject`,
-- and `coreExecStep_bound_and_growth` from `CoreBound`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.PolyTime

/-!
# UC Public-Key Encryption: Saved-Coin 1CCA Reduction Adversary and PPT Certificate

This module defines the single-challenge adaptive chosen-ciphertext (1CCA) reduction adversary
`pkeCCA2Adversary` (and its fixed-split companion `pkeCCA2AdversaryAt`) together with the strict
oracle-PPT certificate `isPPT_pkeCCA2Adversary`. The hybrid-hop and dyadic-averaging semantic
identities live in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction`.

Phase 1 logs prefix replies in reverse order (`SplitP1State.revLog`) and freezes `core` and
`revLog` at the `split`-th honest-key encryption without duplicating `CorePKEState`, yielding
additive state growth. Phase 2 replays logged replies on the saved coin tape, injects the 1CCA
challenge ciphertext `ct` via `insertTableIfAbsent` (keeping `(table.lookup ct).isSome = true`, so
every subsequent unrecorded decryption miss satisfies `c ≠ ct`), and forwards post-injection misses
to `cca2Phase2Oracle`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pkeCCA2AdversaryAt`: fixed-split saved-coin `WordCCA2Adversary`.
* `Cslib.Crypto.Protocols.UC.pkeCCA2Adversary`: uniformly split saved-coin `WordCCA2Adversary`
  sampling `split ← ProbComp.sampleDyadicIndex (hops κ)`.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_pkeCCA2Adversary`: strict oracle-PPT certificate
  (`Encryption.CCA2AdversaryOf.IsPPT encBits`) for `pkeCCA2Adversary`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Reduction-internal phase states and total saved-state codec -/

private abbrev PKEP1State : Type := SplitP1State CorePKEState (List Bool)

private abbrev PKEP2State : Type := SplitP2State CorePKEState

private structure PKESavedState : Type where
  pk : List Bool
  aux : List Bool
  coins : List Bool
  core : CorePKEState
  replay : List (List Bool)
  deriving DecidableEq, Repr

private enc_structure encPKEP1State : SplitP1State CorePKEState (List Bool) where
  challenge : (encOption encBits),
  revLog : (encList encBits),
  core : encCorePKEState

private enc_structure encPKEP2State : SplitP2State CorePKEState where
  injected : encBool,
  replay : (encList encBits),
  core : encCorePKEState

private enc_structure encPKESavedActive : PKESavedState where
  pk : encBits,
  aux : encBits,
  coins : encBits,
  core : encCorePKEState,
  replay : (encList encBits)

private abbrev encPKESavedState : Option PKESavedState ↪ List Bool :=
  encOption encPKESavedActive

private def decPKESavedState : Decoder encPKESavedState :=
  Decoder.option <|
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
      (Decoder.pair decCorePKEState (Decoder.list Decoder.bits))))).map
      (fun ⟨pk, aux, coins, core, replay⟩ => ⟨pk, aux, coins, core, replay⟩)
      (fun s => (s.pk, s.aux, s.coins, s.core, s.replay))
      (fun s => by cases s; rfl)
      (fun _ => encPKESavedActive_apply _)

attribute [local fun_prop] encCoreStepCall_mk_polyTime computable_pkeCiphertext
  computable_insertTable

/-! ### Two-phase saved-coin 1CCA adversaries -/

private noncomputable def p1StepBody (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk : List Bool) (split : ℕ)
    (req : pkeExecWire.Channel × List Bool) (st : PKEP1State) :
    WordOracleComp Unit (List Bool × PKEP1State) :=
  match st.challenge with
  | some _ => pure ([], st)
  | none => match coreTrigger pk split req st.core with
    | some m => pure ([], { st with challenge := some m })
    | none => (fun p : List Bool × CorePKEState =>
        (p.1, { st with core := p.2, revLog := p.1 :: st.revLog })) <$>
        coreExecStep E C decBound κ pk (decide (st.core.encCount < split)) req st.core

private noncomputable def p2StepBody (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk ct : List Bool)
    (req : pkeExecWire.Channel × List Bool) (st : PKEP2State) :
    WordOracleComp Unit (List Bool × PKEP2State) :=
  match st.replay with
  | r :: rest => pure (r, { st with replay := rest })
  | [] => if st.injected then
      (fun p : List Bool × CorePKEState => (p.1, { st with core := p.2 })) <$>
        coreExecStep E C decBound κ pk false req st.core
    else match coreTriggerNoSplit pk req st.core with
      | some m => let p := coreInject req st.core m ct
        pure (p.1, { injected := true, replay := [], core := p.2 })
      | none => (fun p : List Bool × CorePKEState => (p.1, { st with core := p.2 })) <$>
          coreExecStep E C decBound κ pk false req st.core

private noncomputable def p1ChooseSplit (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ)
    (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (κ : ℕ) (pk : List Bool) (split : ℕ) :
    WordOracleComp Unit ((List Bool × List Bool) × List Bool) := do
  let aux ← ProbOracleComp.sample (draw κ)
  let coins ← ProbOracleComp.sample (BitString.sampleList (clk κ aux))
  let inp := encPair encUnary encBits (κ, aux)
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (p1StepBody E C decBound κ pk split))
    (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins inp)).run ⟨none, [], {}⟩
  match res.2.challenge with
  | some m => pure ((m, E.dummy κ m), encPKESavedState (some
      { pk := pk, aux := aux, coins := coins, core := res.2.core, replay := res.2.revLog.reverse }))
  | none => pure (([], []), encPKESavedState none)

private noncomputable def p2Guess (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (κ : ℕ) (savedWord ct : List Bool) : WordOracleComp Unit Bool :=
  match decPKESavedState.decode savedWord with
  | none => pure false
  | some saved => do
    let inp := encPair encUnary encBits (κ, saved.aux)
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (p2StepBody E C decBound κ saved.pk ct))
      (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) saved.coins inp)).run
      ⟨false, saved.replay, saved.core⟩
    pure (Decoder.bool.decode res.1)

/-- Fixed-split saved-coin 1CCA reduction adversary targeting the `split`-th honest-key encryption.
-/
noncomputable def pkeCCA2AdversaryAt (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (split : ℕ) : Encryption.WordCCA2Adversary where
  choose κ pk := p1ChooseSplit E C draw clk decBound machine κ pk split
  guess := p2Guess E C decBound machine

/-- Uniform-split saved-coin 1CCA reduction adversary sampling `split ← sampleDyadicIndex (hops κ)`.
-/
noncomputable def pkeCCA2Adversary (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hops : ℕ → ℕ) : Encryption.WordCCA2Adversary where
  choose κ pk := do
    let split ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (hops κ))
    if split < hops κ then
      (pkeCCA2AdversaryAt E C draw clk decBound machine split).choose κ pk
    else pure (([], []), encPKESavedState none)
  guess := (pkeCCA2AdversaryAt E C draw clk decBound machine 0).guess

/-! ### Strict oracle-PPT certificates -/

private theorem query_budget_of_prep {A Op : Type} [DecidableEq Op] {eA : A ↪ List Bool}
    {m : List Bool × List Bool → WordOracleComp Op (List Bool)}
    (hm : IsOraclePPTOn (encPair encBits encBits) encBits m) {prep : A → List Bool × List Bool}
    (hprep : ComputableInPolyTime prep eA (encPair encBits encBits)) :
    ∃ budget : A → ℕ, ComputableInPolyTime budget eA encUnary ∧
      (∀ a, (m (prep a)).IsQueryBounded (budget a)) ∧
      (∀ a, (m (prep a)).QueriesSatisfy fun r => r.2.length ≤ budget a) := by
  obtain ⟨cb, db, hqb⟩ := hm.query_bounds
  refine ⟨fun a => cb * ((encPair encBits encBits (prep a)).length + 1) ^ db, ?_,
    fun a => (hqb (prep a)).1, fun a => (hqb (prep a)).2⟩
  have := (ComputableInPolyTime.encoding_length (encPair encBits encBits)).comp hprep; polytime

private theorem isOraclePPTOn_p1ChooseSplit {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (C : Finset (Fin 2))
    {draw : ℕ → ProbComp (List Bool)} {clk : ℕ → List Bool → ℕ}
    {decBound : ℕ → List Bool → ℕ}
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hdraw : IsPPTOn encUnary encBits draw)
    (hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hm : IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p => machine.runCoins (fun op w => ProbOracleComp.query (op, w)) p.1 p.2)) :
    IsOraclePPTOn (encPair encUnary (encPair encBits encUnary)) (Encryption.encChoiceOut encBits)
      (fun p => p1ChooseSplit E C draw clk decBound machine p.1 p.2.1 p.2.2) := by
  let e1 := encPair encUnary (encPair encBits encUnary)
  let encCaller := encPair e1 (encPair encBits encBits); let eOut := encPair encBits encPKEP1State
  let prep (a : (ℕ × List Bool × ℕ) × List Bool × List Bool) :=
    (a.2.2, encPair encUnary encBits (a.1.1, a.2.1))
  have hprep : ComputableInPolyTime prep encCaller (encPair encBits encBits) := by polytime
  obtain ⟨budget, hbudget, hqb1, hqb2⟩ := query_budget_of_prep hm hprep
  let eHC := encHandlerCall encCaller encPKEChan encPKEP1State
  have hHandler : IsOraclePPTOn eHC eOut
      (fun ⟨a, req, st⟩ => p1StepBody E C decBound a.1.1 a.1.2.1 a.1.2.2 req st) := by
    have hSt := (ComputableInPolyTime.snd encPKEReq encPKEP1State).comp (.snd encCaller _)
    have hTrig : ComputableInPolyTime (fun x : _ × (pkeExecWire.Channel × List Bool) × PKEP1State =>
        coreTrigger x.1.1.2.1 x.1.1.2.2 x.2.1 x.2.2.core) eHC (encOption encBits) := by
      unfold coreTrigger; dsimp only [eHC, encCaller, e1]; exact .ite' (by fun_prop)
        (computable_coreTriggerNoSplit.comp (by fun_prop :
          ComputableInPolyTime (fun x => (x.1.1.2.1, x.2.1, x.2.2.core)) eHC encCoreTrigIn))
        (.const none)
    have hStep := ((isOraclePPTOn_coreExecStep hPPT hLeak C hdecB).preprocess (by polytime :
        ComputableInPolyTime (fun x : _ × (pkeExecWire.Channel × List Bool) × PKEP1State =>
          (⟨x.1.1.1, x.1.1.2.1, decide (x.2.2.core.encCount < x.1.1.2.2), x.2.1, x.2.2.core⟩ :
            CoreStepCall)) eHC encCoreStepCall)).map_with (output := eOut) (f := fun p r =>
              (r.1, { p.2.2 with core := r.2, revLog := r.1 :: p.2.2.revLog })) (by polytime)
    have hNil : ComputableInPolyTime (fun _ => ([] : List Bool)) eHC encBits := .const []
    exact (IsOraclePPTOn.cond (.optionIsSome (encPKEP1State_challenge_polyTime hSt))
      (hNil.pair hSt).isOraclePPTOn (IsOraclePPTOn.cond (.optionIsSome hTrig) (hNil.pair
        (encPKEP1State_mk_polyTime hTrig (encPKEP1State_revLog_polyTime hSt)
          (encPKEP1State_core_polyTime hSt))).isOraclePPTOn hStep)).congr
      fun ⟨a, req, ⟨ch, _, core⟩⟩ _ _ _ => by
        dsimp only [p1StepBody, Function.comp_apply]; cases ch <;>
          [cases coreTrigger a.1.2.1 a.1.2.2 req core; skip] <;>
          simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨inPoly, outPoly, hinP, houtP, hCore⟩ := coreExecStep_bound_and_growth hPPT hLeak C hdecB
  let inC a := inPoly (budget a); let outC a := outPoly a.1.1 a.1.2.1.length (inC a)
  let growth a := 14 * inC a + 12 * outC a + 150
  have hSub := hm.run_interpret_preprocess_open_of_budget (stateEncoding := encPKEP1State)
    (operationEncoding := encPKEChan) (initial := fun _ => (⟨none, [], {}⟩ : PKEP1State))
    (handler := fun a req st => p1StepBody E C decBound a.1.1 a.1.2.1 a.1.2.2 req st)
    (growth := growth) hprep hHandler (.const _) hbudget hqb1 hqb2
    (fun a _ st => CoreBound (inC a) (outC a) st.core)
    (fun _ => ⟨fun _ => nofun, fun _ _ => nofun, fun _ => nofun, Nat.zero_le _, Nat.zero_le _⟩)
    (by have : PolyBounded (fun a => (encCaller a).length) inC := by growth_poly
        have := houtP.comp (g := fun a => ((a.1.1, a.1.2.1.length), inC a)) (by dsimp; growth_poly)
        growth_poly)
    (fun a _ req st _ hcap hinv res hres => by
      dsimp only [p1StepBody] at hres; cases hch : st.challenge <;> rw [hch] at hres
      · cases htr : coreTrigger a.1.2.1 a.1.2.2 req st.core
        · rw [htr, OracleComp.mem_supportWith_map_iff] at hres; rcases hres with ⟨p, hp, rfl⟩
          obtain ⟨hb, hr, hcg⟩ := hCore a.1.1 a.1.2.1 _ (budget a) (inC a) (outC a) req st.core
            hcap le_rfl le_rfl hinv p hp
          exact ⟨hb, by simp only [encPKEP1State_apply, length_encPair, hch, length_encList,
            List.map_cons, List.sum_cons, encBits_apply, growth]; omega⟩
        · rw [htr] at hres; cases OracleComp.eq_of_mem_supportWith_pure hres
          dsimp only [coreTrigger] at htr; split_ifs at htr
          have hmLe := (hinv.p1_len _ _ (pending1_of_coreTriggerNoSplit_eq_some htr).1).2
          exact ⟨hinv, by simp only [encPKEP1State_apply, length_encPair, hch, encOption,
            Function.Embedding.coeFn_mk, Option.elim_some, Option.elim_none, encBits_apply,
            List.length_nil, List.length_cons, growth]; omega⟩
      · cases OracleComp.eq_of_mem_supportWith_pure hres; exact ⟨hinv, Nat.le_add_right _ _⟩)
  let post (a : (ℕ × List Bool × ℕ) × List Bool × List Bool) (r : List Bool × PKEP1State) :=
    r.2.challenge.elim (([], []), encPKESavedState none) fun m => ((m, E.dummy a.1.1 m),
      encPKESavedState (some ⟨a.1.2.1, a.2.1, a.2.2, r.2.core, r.2.revLog.reverse⟩))
  have hPost : ComputableInPolyTime (fun p => post p.1 p.2) (encPair encCaller eOut)
      (Encryption.encChoiceOut encBits) := by
    have := hLeak.dummy; dsimp only [encCaller, e1, eOut]
    exact .optionElimWithInput (encPKEP1State_challenge_polyTime (.comp (.snd _ _) (.snd _ _)))
      (.const _) (.pair (by fun_prop) ((ComputableInPolyTime.of_eq (encIn := encPKESavedState)
        (encOut := encBits) fun _ => rfl).comp (by fun_prop : ComputableInPolyTime (fun q =>
          some ⟨q.1.1.1.2.1, q.1.1.2.1, q.1.1.2.2, q.1.2.2.core, q.1.2.2.revLog.reverse⟩)
          (encPair (encPair encCaller eOut) encBits) encPKESavedState)))
  let run a := post a <$> (OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift
    (ProbOracleComp.sample (ProbComp.unifFin n))) (p1StepBody E C decBound a.1.1 a.1.2.1 a.1.2.2))
    (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) (prep a).1 (prep a).2)).run
    { core := {} }
  exact ((hdraw.preprocess (.fst _ _)).isOraclePPTOn.bind_with (second := fun a aux => do
      let coins ← ProbOracleComp.sample (BitString.sampleList (clk a.1 aux)); run (a, aux, coins))
    ((isPPTOn_sampleList.preprocess (hclk.comp (ComputableInPolyTime.pair
      ((ComputableInPolyTime.fst encUnary _).comp (.fst _ _)) (.snd _ encBits)))).isOraclePPTOn
      |>.bind_with (second := fun p c => run (p.1, p.2, c)) ((hSub.map_with
        (output := Encryption.encChoiceOut encBits) hPost).preprocess (by fun_prop)))).congr
    fun ⟨_, _, _⟩ _ _ _ => by
      simp only [p1ChooseSplit, run, prep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        PMF.map, Function.comp_def, Prod.map, id_eq]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext
        fun ⟨⟨_, ⟨ch, _, _⟩⟩, _⟩ => by cases ch <;> simp only [post, Option.elim_none,
          Option.elim_some, ProbOracleComp.runWith_pure])))

private theorem isOraclePPTOn_p2Guess {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (C : Finset (Fin 2)) {decBound : ℕ → List Bool → ℕ}
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hm : IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p => machine.runCoins (fun op w => ProbOracleComp.query (op, w)) p.1 p.2)) :
    IsOraclePPTOn Encryption.encGuessInput encBool
      (fun p => p2Guess E C decBound machine p.1 p.2.1 p.2.2) := by
  let eC := encPair encUnary (encPair encPKESavedActive encBits)
  let eOut := encPair encBits encPKEP2State; let eHC := encHandlerCall eC encPKEChan encPKEP2State
  let prep (a : ℕ × PKESavedState × List Bool) :=
    (a.2.1.coins, encPair encUnary encBits (a.1, a.2.1.aux))
  have hprep : ComputableInPolyTime prep eC (encPair encBits encBits) := by polytime
  obtain ⟨budget, hbudget, hqb1, hqb2⟩ := query_budget_of_prep hm hprep
  have hHandler : IsOraclePPTOn eHC eOut
      (fun ⟨a, req, st⟩ => p2StepBody E C decBound a.1 a.2.1.pk a.2.2 req st) := by
    let X := (ℕ × PKESavedState × List Bool) × (pkeExecWire.Channel × List Bool) × PKEP2State
    have hSt := (ComputableInPolyTime.snd encPKEReq encPKEP2State).comp (.snd eC _)
    have hRep := encPKEP2State_replay_polyTime hSt; have := encPKEP2State_core_polyTime hSt
    have hTrig : ComputableInPolyTime (fun x : X => coreTriggerNoSplit x.1.2.1.pk x.2.1 x.2.2.core)
        eHC (encOption encBits) := by have := computable_coreTriggerNoSplit; polytime
    have := ComputableInPolyTime.listHeadDWithInput hRep (.const [])
    have := ComputableInPolyTime.optionGetDWithInput hTrig (.const [])
    have hStep := ((isOraclePPTOn_coreExecStep hPPT hLeak C hdecB).preprocess (by polytime :
        ComputableInPolyTime (fun x : X => (⟨x.1.1, x.1.2.1.pk, false, x.2.1, x.2.2.core⟩ :
          CoreStepCall)) eHC encCoreStepCall)).map_with (output := eOut)
      (f := fun p r => (r.1, { p.2.2 with core := r.2 })) (by polytime)
    have hInj : ComputableInPolyTime (fun x : X => (pkeAckWord, (⟨true, [],
        ⟨x.2.2.core.keyInstalled, x.2.2.core.pending0, x.2.2.core.ready0, none,
          some (.ciphertext x.1.2.2), x.2.2.core.encCount + 1, insertTableIfAbsent x.2.2.core.table
            x.1.2.2 ((coreTriggerNoSplit x.1.2.1.pk x.2.1 x.2.2.core).getD [])⟩⟩ : PKEP2State)))
        eHC eOut := by polytime
    exact (IsOraclePPTOn.cond (by polytime : ComputableInPolyTime (fun x : X =>
        x.2.2.replay.isEmpty) eHC encBool) (IsOraclePPTOn.cond (encPKEP2State_injected_polyTime hSt)
        hStep (IsOraclePPTOn.cond (.optionIsSome hTrig) hInj.isOraclePPTOn hStep))
      (by polytime : ComputableInPolyTime (fun x : X => (x.2.2.replay.headD [],
        { x.2.2 with replay := x.2.2.replay.tail })) eHC eOut).isOraclePPTOn).congr
      fun ⟨a, req, ⟨inj, rep, core⟩⟩ _ _ _ => by
        dsimp only [p2StepBody, coreInject, pkeAckWord, Function.comp_apply]
        cases rep <;> [cases inj; skip] <;> [cases coreTriggerNoSplit a.2.1.pk req core; skip; skip]
        <;> simp only [List.isEmpty_nil, List.isEmpty_cons, Option.isSome_none, Option.isSome_some,
          Option.getD_some, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
  obtain ⟨inPoly, outPoly, hinP, houtP, hCore⟩ := coreExecStep_bound_and_growth hPPT hLeak C hdecB
  let cL (a : ℕ × PKESavedState × List Bool) := (encCorePKEState a.2.1.core).length
  let inC a := inPoly (budget a) + cL a
  let outC a := outPoly a.1 a.2.1.pk.length (inC a) + cL a + a.2.2.length + 10
  let growth a := 10 * inC a + 8 * outC a + 4 * a.2.2.length + 60
  have hSub := hm.run_interpret_preprocess_open_of_budget (State := PKEP2State) (input := eC)
    (stateEncoding := encPKEP2State) (operationEncoding := encPKEChan) (growth := growth)
    (initial := fun a => ⟨false, a.2.1.replay, a.2.1.core⟩) (handler := fun a req st =>
      p2StepBody E C decBound a.1 a.2.1.pk a.2.2 req st) hprep hHandler (by fun_prop) hbudget hqb1
    hqb2 (fun a _ st => CoreBound (inC a) (outC a) st.core)
    (fun a => (coreBound_of_encCore a.2.1.core).mono (Nat.le_add_left _ _)
      (by dsimp only [outC, cL]; omega))
    (by have : PolyBounded (fun a => (eC a).length) cL := PolyBounded.self.mono fun ⟨_, _, _⟩ =>
          by simp only [eC, cL, encPKESavedActive_apply, length_encPair]; omega
        have : PolyBounded (fun a => (eC a).length) inC := by growth_poly
        have := houtP.comp (g := fun a => ((a.1, a.2.1.pk.length), inC a)) (by dsimp; growth_poly)
        growth_poly)
    (fun a _ req st _ hcap hinv res hres => by
      rcases st with ⟨inj, _ | ⟨w, rep⟩, core⟩ <;> dsimp only [p2StepBody] at hinv hres
      · have hstep (p : List Bool × CorePKEState) (hp : p ∈ OracleComp.support (coreExecStep E C
            decBound a.1 a.2.1.pk false req core)) : CoreBound (inC a) (outC a) p.2 ∧
            (encPKEP2State ⟨inj, [], p.2⟩).length ≤ (encPKEP2State ⟨inj, [], core⟩).length +
            growth a := by
          obtain ⟨hb, _, hcg⟩ := hCore a.1 a.2.1.pk false (budget a) (inC a) (outC a) req core
            hcap (Nat.le_add_right _ _) (by dsimp only [outC]; omega) hinv p hp
          exact ⟨hb, by simp only [encPKEP2State_apply, length_encPair, growth]; omega⟩
        cases inj <;> simp only [Bool.false_eq_true, ↓reduceIte] at hres
        · cases htr : coreTriggerNoSplit a.2.1.pk req core <;> rw [htr] at hres
          · rcases OracleComp.mem_supportWith_map_iff.mp hres with ⟨p, hp, rfl⟩; exact hstep p hp
          · cases OracleComp.eq_of_mem_supportWith_pure hres
            obtain ⟨hs', hcg⟩ := coreBound_coreInject hinv (c := a.2.2)
              (hinv.p1_len _ _ (pending1_of_coreTriggerNoSplit_eq_some htr).1).2
              (by dsimp only [outC]; omega) req
            exact ⟨hs', by simp only [encPKEP2State_apply, length_encPair, encBool_apply,
              List.length_singleton, growth]; omega⟩
        · rcases OracleComp.mem_supportWith_map_iff.mp hres with ⟨p, hp, rfl⟩; exact hstep p hp
      · cases OracleComp.eq_of_mem_supportWith_pure hres; exact ⟨hinv, by
          simp only [encPKEP2State_apply, length_encPair, length_encList, List.map_cons,
            List.sum_cons]; omega⟩)
  have hDec := decPKESavedState.computableInPolyTime.comp (ComputableInPolyTime.comp
    (.fst encBits encBits) (.snd encUnary (encPair encBits encBits)))
  exact (IsOraclePPTOn.cond (.optionIsSome hDec) ((hSub.map (output := encBool)
      (Decoder.bool.computableInPolyTime.comp (.fst _ _))).preprocess (.pair (.fst encUnary _)
        (.pair (enc := encPair encPKESavedActive encBits)
          (.optionGetDWithInput hDec (.const ⟨[], [], [], {}, []⟩))
          (.comp (.snd encBits encBits) (.snd encUnary (encPair encBits encBits))))))
    (ComputableInPolyTime.const false).isOraclePPTOn).congr fun ⟨_, sw, _⟩ _ _ _ => by
      dsimp only [p2Guess, prep, Function.comp_apply]
      rcases Option.eq_none_or_eq_some (decPKESavedState.decode sw) with hdec | ⟨_, hdec⟩ <;>
        simp only [hdec, Option.isSome_none, Option.isSome_some, Option.getD_some,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_pure, PMF.map, Function.comp_def, Prod.map, id_eq]

/-- Strict oracle-PPT certificate for the uniform-split reduction adversary `pkeCCA2Adversary`. -/
theorem isPPT_pkeCCA2Adversary {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (C : Finset (Fin 2)) {draw : ℕ → ProbComp (List Bool)} {clk : ℕ → List Bool → ℕ}
    {decBound : ℕ → List Bool → ℕ}
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    {hops : ℕ → ℕ} (hdraw : IsPPTOn encUnary encBits draw)
    (hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hm : IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p => machine.runCoins (fun op w => ProbOracleComp.query (op, w)) p.1 p.2))
    (hhops : ComputableInPolyTime hops encUnary encUnary) :
    (pkeCCA2Adversary E C draw clk decBound machine hops).IsPPT := by
  unfold pkeCCA2Adversary pkeCCA2AdversaryAt
  refine ⟨?_, isOraclePPTOn_p2Guess hPPT hLeak C machine hdecB hm⟩
  have hSamp : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encUnary
      (fun p => ProbOracleComp.sample (ProbComp.sampleDyadicIndex (hops p.1))) :=
    (isPPTOn_sampleDyadicIndex (by polytime)).isOraclePPTOn
  have hYes := (isOraclePPTOn_p1ChooseSplit hPPT hLeak C machine hdraw hclk hdecB hm).preprocess
    (by polytime : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => (p.1.1, p.1.2, p.2)) _ _)
  exact hSamp.bind_with ((IsOraclePPTOn.cond (by polytime : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => decide (p.2 < hops p.1.1))
      (encPair (encPair encUnary encBits) encUnary) encBool) hYes
    ((ComputableInPolyTime.const (([], []), encPKESavedState none)).isOraclePPTOn)).congr
      fun ⟨⟨κ, pk⟩, sp⟩ _ _ _ => by simp [decide_eq_true_eq])

end Cslib.Crypto.Protocols.UC
