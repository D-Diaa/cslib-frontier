/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.Encryption.CCA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreBound
public import CslibFrontier.Languages.Probabilistic.UniformNat
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Replay
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# UC Public-Key Encryption: Saved-Coin 1CCA Reduction Adversary and PPT Certificates

This module defines the single-challenge adaptive chosen-ciphertext (1CCA) reduction adversary
`pkeCCA2Adversary` (and its fixed-split companion `pkeCCA2AdversaryAt`) together with their strict
oracle-PPT certificates (`isPPT_pkeCCA2Adversary` and `isPPT_pkeCCA2AdversaryAt`). The hybrid-hop
and dyadic-averaging semantic identities live in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction`.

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

* `Cslib.Crypto.Protocols.UC.isPPT_pkeCCA2AdversaryAt`,
  `Cslib.Crypto.Protocols.UC.isPPT_pkeCCA2Adversary`: strict oracle-PPT certificates
  (`Encryption.CCA2AdversaryOf.IsPPT encBits`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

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

private noncomputable def p1Handler (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk : List Bool) (split cap : ℕ)
    (req : pkeExecWire.Channel × List Bool) (st : PKEP1State) :
    WordOracleComp Unit (List Bool × PKEP1State) :=
  if req.2.length ≤ cap then p1StepBody E C decBound κ pk split req st else pure ([], st)

private noncomputable def p2Handler (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk : List Bool) (cap : ℕ) (ct : List Bool)
    (req : pkeExecWire.Channel × List Bool) (st : PKEP2State) :
    WordOracleComp Unit (List Bool × PKEP2State) :=
  if req.2.length ≤ cap then p2StepBody E C decBound κ pk ct req st else pure ([], st)

private noncomputable def p1ChooseSplit (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ)
    (reqCap : List Bool → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (κ : ℕ) (pk : List Bool) (split : ℕ) :
    WordOracleComp Unit ((List Bool × List Bool) × List Bool) := do
  let aux ← ProbOracleComp.sample (draw κ)
  let coins ← ProbOracleComp.sample (BitString.sampleList (clk κ aux))
  let inp := encPair encUnary encBits (κ, aux)
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (p1Handler E C decBound κ pk split (reqCap coins inp)))
    (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins inp)).run ⟨none, [], {}⟩
  match res.2.challenge with
  | some m => pure ((m, E.dummy κ m), encPKESavedState (some
      { pk := pk, aux := aux, coins := coins, core := res.2.core, replay := res.2.revLog.reverse }))
  | none => pure (([], []), encPKESavedState none)

private noncomputable def p2Guess (E : WordPKEScheme) (C : Finset (Fin 2))
    (reqCap : List Bool → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (κ : ℕ) (savedWord ct : List Bool) : WordOracleComp Unit Bool :=
  match decPKESavedState.decode savedWord with
  | none => pure false
  | some saved => do
    let inp := encPair encUnary encBits (κ, saved.aux)
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (p2Handler E C decBound κ saved.pk (reqCap saved.coins inp) ct))
      (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) saved.coins inp)).run
      ⟨false, saved.replay, saved.core⟩
    pure (Decoder.bool.decode res.1)

/-- Fixed-split saved-coin 1CCA reduction adversary targeting the `split`-th honest-key encryption.
-/
noncomputable def pkeCCA2AdversaryAt (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ)
    (reqCap : List Bool → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (split : ℕ) : Encryption.WordCCA2Adversary where
  choose κ pk := p1ChooseSplit E C draw clk reqCap decBound machine κ pk split
  guess := p2Guess E C reqCap decBound machine

/-- Uniform-split saved-coin 1CCA reduction adversary sampling `split ← sampleDyadicIndex (hops κ)`.
-/
noncomputable def pkeCCA2Adversary (E : WordPKEScheme) (C : Finset (Fin 2))
    (draw : ℕ → ProbComp (List Bool)) (clk : ℕ → List Bool → ℕ)
    (reqCap : List Bool → List Bool → ℕ) (decBound : ℕ → List Bool → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hops : ℕ → ℕ) : Encryption.WordCCA2Adversary where
  choose κ pk := do
    let split ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (hops κ))
    if split < hops κ then p1ChooseSplit E C draw clk reqCap decBound machine κ pk split
    else pure (([], []), encPKESavedState none)
  guess := p2Guess E C reqCap decBound machine

/-! ### Strict oracle-PPT certificates -/

private theorem polyBounded_of_unary {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    PolyBounded (fun a => (enc a).length) f := by
  obtain ⟨c, d, hc⟩ := hf.polyBounded_length.exists_le
  refine (PolyBounded.of_polynomiallyBounded_comp (by fun_prop :
    PolynomiallyBounded fun n => c * (n + 1) ^ d) PolyBounded.self).mono fun a => ?_
  simpa only [encUnary_apply, List.length_replicate] using hc a

private theorem isOraclePPTOn_p1ChooseSplit {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (C : Finset (Fin 2))
    {draw : ℕ → ProbComp (List Bool)} {clk : ℕ → List Bool → ℕ}
    {reqCap : List Bool → List Bool → ℕ} {decBound : ℕ → List Bool → ℕ}
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hdraw : IsPPTOn encUnary encBits draw)
    (hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hreq : ComputableInPolyTime (fun p : List Bool × List Bool => reqCap p.1 p.2)
      (encPair encBits encBits) encUnary)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hm : IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p => machine.runCoins (fun op w => ProbOracleComp.query (op, w)) p.1 p.2)) :
    IsOraclePPTOn (encPair encUnary (encPair encBits encUnary)) (Encryption.encChoiceOut encBits)
      (fun p => p1ChooseSplit E C draw clk reqCap decBound machine p.1 p.2.1 p.2.2) := by
  let Caller := (ℕ × List Bool × ℕ) × List Bool × List Bool
  let encCaller : Caller ↪ List Bool :=
    encPair (encPair encUnary (encPair encBits encUnary)) (encPair encBits encBits)
  let capOf (a : Caller) : ℕ := reqCap a.2.2 (encPair encUnary encBits (a.1.1, a.2.1))
  have hprep : ComputableInPolyTime (fun a : Caller =>
      (a.2.2, encPair encUnary encBits (a.1.1, a.2.1))) encCaller (encPair encBits encBits) :=
    (by fun_prop : ComputableInPolyTime (fun a : Caller => a.2.2) encCaller encBits).prod
      (by fun_prop : ComputableInPolyTime (fun a : Caller => (a.1.1, a.2.1)) encCaller
        (encPair encUnary encBits)).encoding_comp
  have hcapOf : ComputableInPolyTime capOf encCaller encUnary := hreq.comp hprep
  let eHC := encHandlerCall encCaller encPKEChan encPKEP1State
  have hHandler : IsOraclePPTOn eHC (encPair encBits encPKEP1State)
      (fun ⟨a, req, st⟩ => p1Handler E C decBound a.1.1 a.1.2.1 a.1.2.2 (capOf a) req st) := by
    have ha : ComputableInPolyTime (fun x : Caller × _ => x.1) eHC encCaller := by fun_prop
    have hq : ComputableInPolyTime (fun x : Caller × (pkeExecWire.Channel × List Bool) × _ =>
        x.2.1) eHC encPKEReq := by fun_prop
    have hst : ComputableInPolyTime (fun x : Caller × (pkeExecWire.Channel × List Bool) ×
        PKEP1State => x.2.2) eHC encPKEP1State := by fun_prop
    have hch := encPKEP1State_challenge_polyTime hst
    have hrev := encPKEP1State_revLog_polyTime hst
    have hcore := encPKEP1State_core_polyTime hst
    have hκ : ComputableInPolyTime
        (fun x : Caller × (pkeExecWire.Channel × List Bool) × PKEP1State => x.1.1.1)
        eHC encUnary := (by fun_prop : ComputableInPolyTime (fun a : Caller => a.1.1)
          encCaller encUnary).comp ha
    have hpk : ComputableInPolyTime
        (fun x : Caller × (pkeExecWire.Channel × List Bool) × PKEP1State => x.1.1.2.1)
        eHC encBits := (by fun_prop : ComputableInPolyTime (fun a : Caller => a.1.2.1)
          encCaller encBits).comp ha
    have hsp : ComputableInPolyTime
        (fun x : Caller × (pkeExecWire.Channel × List Bool) × PKEP1State => x.1.1.2.2)
        eHC encUnary := (by fun_prop : ComputableInPolyTime (fun a : Caller => a.1.2.2)
          encCaller encUnary).comp ha
    have hGuard := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.snd encPKEChan encBits).comp hq)).prod (hcapOf.comp ha))
    have hTrig := ComputableInPolyTime.ite'
      (ComputableInPolyTime.beq (encCorePKEState_encCount_polyTime hcore) hsp)
      (computable_coreTriggerNoSplit.comp (hpk.prod (hq.prod hcore))) (.const none)
    have hDum := ComputableInPolyTime.unary_lt.comp
      ((encCorePKEState_encCount_polyTime hcore).prod hsp)
    let eR := encPair encBits encCorePKEState
    have hfR := ComputableInPolyTime.fst eHC eR
    have hsR := ComputableInPolyTime.snd eHC eR
    have hStep := ((isOraclePPTOn_coreExecStep hPPT hLeak C hdecB).preprocess
      ((hκ.prod (hpk.prod hDum)).prod (hq.prod hcore))).map_with
      (f := fun p r => (r.1, { p.2.2 with core := r.2, revLog := r.1 :: p.2.2.revLog }))
      (((ComputableInPolyTime.fst encBits encCorePKEState).comp hsR).prod
        (encPKEP1State_mk_polyTime (hch.comp hfR)
          (ComputableInPolyTime.cons'
            ((ComputableInPolyTime.fst encBits encCorePKEState).comp hsR) (hrev.comp hfR))
          ((ComputableInPolyTime.snd encBits encCorePKEState).comp hsR)))
    have hFreeze := ((ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
      (encPKEP1State_mk_polyTime hTrig hrev hcore)).isOraclePPTOn (Operation := Unit)
    have hNoop := ((ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
      hst).isOraclePPTOn (Operation := Unit)
    exact (IsOraclePPTOn.cond hGuard
      (IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hch) hNoop
        (IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hTrig) hFreeze hStep))
      hNoop).congr fun ⟨a, req, st⟩ _ _ _ => by
        rcases st with ⟨ch, rev, core⟩
        dsimp only [p1Handler, p1StepBody, Function.comp_apply]
        rw [coreTrigger_eq]
        by_cases hg : req.2.length ≤ capOf a
        · simp only [hg, decide_true, ↓reduceIte]
          cases ch with
          | some _ => simp
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            by_cases hec : core.encCount = a.1.2.2
            · simp only [hec, beq_self_eq_true, ↓reduceIte]
              cases htr : coreTriggerNoSplit a.1.2.1 req core <;> simp
            · simp [beq_false_of_ne hec]
        · simp [hg]
  obtain ⟨inPoly, outPoly, hinP, houtP, hCore⟩ :=
    coreExecStep_bound_and_growth hPPT hLeak C hdecB
  let inC (a : Caller) : ℕ := inPoly (capOf a)
  let outC (a : Caller) : ℕ := outPoly a.1.1 a.1.2.1.length (inC a)
  let growth (a : Caller) (_ : List Bool) : ℕ := 14 * inC a + 12 * outC a + 150
  have hinPB := PolyBounded.of_polynomiallyBounded_comp hinP (polyBounded_of_unary hcapOf)
  have hgrowthPB : PolyBounded (fun p : Caller × List Bool => (encPair encCaller encBits p).length)
      (fun p => growth p.1 p.2) := by
    obtain ⟨ci, di, hci⟩ := hinPB.exists_le
    obtain ⟨co, do_, hco⟩ := houtP.exists_le
    let g (n : ℕ) : ℕ :=
      14 * (ci * (n + 1) ^ di) + 12 * (co * (n + ci * (n + 1) ^ di + 1) ^ do_) + 150
    have hg : PolynomiallyBounded g := by dsimp only [g]; fun_prop
    refine (PolyBounded.of_polynomiallyBounded_comp hg PolyBounded.self).mono fun ⟨a, w⟩ => ?_
    have haL : (encCaller a).length ≤ (encPair encCaller encBits (a, w)).length := by
      have h := @length_encPair _ _ encCaller encBits (a, w); dsimp only at h; omega
    have hκpk : a.1.1 + a.1.2.1.length ≤ (encCaller a).length := by
      have h0 := @length_encPair _ _ (encPair encUnary (encPair encBits encUnary))
        (encPair encBits encBits) a
      have h1 := @length_encPair _ _ encUnary (encPair encBits encUnary) a.1
      have h2 := @length_encPair _ _ encBits encUnary a.1.2
      simp only [encUnary_apply, List.length_replicate, encBits_apply] at h1 h2
      change (encPair (encPair encUnary (encPair encBits encUnary))
        (encPair encBits encBits) a).length ≥ _; omega
    have h1 : inC a ≤ ci * ((encPair encCaller encBits (a, w)).length + 1) ^ di :=
      (hci a).trans (Nat.mul_le_mul_left ci (Nat.pow_le_pow_left (by omega) di))
    have h2 : outC a ≤ co * ((encPair encCaller encBits (a, w)).length +
        ci * ((encPair encCaller encBits (a, w)).length + 1) ^ di + 1) ^ do_ :=
      (hco ((a.1.1, a.1.2.1.length), inC a)).trans
        (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by dsimp only; omega) do_))
    dsimp only [growth, g]; omega
  have hSub := hm.run_interpret_preprocess_open_of_bounded_growth
    (input := encCaller) (operationEncoding := encPKEChan) (stateEncoding := encPKEP1State)
    (handler := fun a req st => p1Handler E C decBound a.1.1 a.1.2.1 a.1.2.2 (capOf a) req st)
    (prepare := fun a : Caller => (a.2.2, encPair encUnary encBits (a.1.1, a.2.1)))
    (initial := fun _ => (⟨none, [], {}⟩ : PKEP1State)) (growth := growth) hprep hHandler
    (.const (⟨none, [], {}⟩ : PKEP1State))
    (fun a st => CoreBound (inC a) (outC a) st.core)
    (fun a => ⟨fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
      (by change ([] : List Bool).length ≤ _; simp),
      (by change ([] : List Bool).length ≤ _; simp)⟩)
    hgrowthPB
    (fun a req st hinv res hres => by
      have hlenEq : ∀ s : PKEP1State, (encPKEP1State s).length =
          2 * (encOption encBits s.challenge).length + 1 +
          (2 * (encList encBits s.revLog).length + 1 + (encCorePKEState s.core).length) := fun s =>
        by simp only [encPKEP1State_apply, length_encPair]
      dsimp only [p1Handler, p1StepBody] at hres; split_ifs at hres with hcap
      · cases hch : st.challenge with
        | some _ =>
          rw [hch] at hres; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact ⟨hinv, by dsimp only; omega⟩
        | none =>
          rw [hch] at hres; cases htr : coreTrigger a.1.2.1 a.1.2.2 req st.core with
          | some m =>
            rw [htr] at hres; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            rw [coreTrigger_eq] at htr; split_ifs at htr
            have hmLe : m.length ≤ inC a :=
              (hinv.p1_len _ _ (pending1_of_coreTriggerNoSplit_eq_some htr).1).2
            refine ⟨hinv, ?_⟩; rw [hlenEq, hlenEq]
            have h0 : (encOption encBits (some m)).length = m.length + 1 := rfl
            rw [h0, hch]; dsimp only [growth]; omega
          | none =>
            rw [htr] at hres; rw [OracleComp.mem_supportWith_map_iff] at hres
            rcases hres with ⟨p, hp, rfl⟩
            obtain ⟨hb, hr, hcg⟩ := hCore a.1.1 a.1.2.1 _ (capOf a) (inC a) (outC a) req st.core
              hcap le_rfl le_rfl hinv p hp
            refine ⟨hb, ?_⟩; rw [hlenEq, hlenEq]
            simp only [hch, encList_cons, List.length_append, length_frame, encBits_apply]
            dsimp only [growth]; omega
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact ⟨hinv, by dsimp only; omega⟩)
  let ePost := encPair encCaller (encPair encBits encPKEP1State)
  have hPost : ComputableInPolyTime (fun p : Caller × (List Bool × PKEP1State) =>
      match p.2.2.challenge with
      | some m => ((m, E.dummy p.1.1.1 m), encPKESavedState (some
          { pk := p.1.1.2.1, aux := p.1.2.1, coins := p.1.2.2
            core := p.2.2.core, replay := p.2.2.revLog.reverse }))
      | none => (([], []), encPKESavedState none)) ePost (Encryption.encChoiceOut encBits) := by
    have hst : ComputableInPolyTime (fun p : Caller × List Bool × PKEP1State => p.2.2) ePost
        encPKEP1State := by fun_prop
    have hch := encPKEP1State_challenge_polyTime hst
    have hrev := encPKEP1State_revLog_polyTime hst
    have hcore := encPKEP1State_core_polyTime hst
    have hf := ComputableInPolyTime.fst ePost encBits
    have hm := ComputableInPolyTime.snd ePost encBits
    have hcal : ComputableInPolyTime (fun p : (Caller × List Bool × PKEP1State) × List Bool =>
        p.1.1) (encPair ePost encBits) encCaller :=
      (ComputableInPolyTime.fst encCaller (encPair encBits encPKEP1State)).comp hf
    have hκ := (by fun_prop : ComputableInPolyTime (fun a : Caller => a.1.1)
      encCaller encUnary).comp hcal
    have hpk := (by fun_prop : ComputableInPolyTime (fun a : Caller => a.1.2.1)
      encCaller encBits).comp hcal
    have haux := (by fun_prop : ComputableInPolyTime (fun a : Caller => a.2.1)
      encCaller encBits).comp hcal
    have hco := (by fun_prop : ComputableInPolyTime (fun a : Caller => a.2.2)
      encCaller encBits).comp hcal
    have hSome : ComputableInPolyTime (fun p : (Caller × List Bool × PKEP1State) × List Bool =>
        ((p.2, E.dummy p.1.1.1.1 p.2), encPKESavedState (some
          { pk := p.1.1.1.2.1, aux := p.1.1.2.1, coins := p.1.1.2.2
            core := p.1.2.2.core, replay := p.1.2.2.revLog.reverse })))
        (encPair ePost encBits) (Encryption.encChoiceOut encBits) :=
      ((hm.prod (hLeak.dummy.comp (hκ.prod hm))).prod
        (((ComputableInPolyTime.optionSome encPKESavedActive).comp
          (encPKESavedActive_mk_polyTime hpk haux hco (hcore.comp hf)
            ((ComputableInPolyTime.listReverse encBits).comp
              (hrev.comp hf)))).encoding_comp)).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.optionElimWithInput
      (body := fun (p : Caller × List Bool × PKEP1State) (m : List Bool) =>
        ((m, E.dummy p.1.1.1 m), encPKESavedState (some
          { pk := p.1.1.2.1, aux := p.1.2.1, coins := p.1.2.2
            core := p.2.2.core, replay := p.2.2.revLog.reverse })))
      hch (.const (([], []), encPKESavedState none)) hSome).of_enc_eq fun ⟨_, _, ⟨ch, _, _⟩⟩ => by
        congr 1; cases ch <;> rfl
  let eIn := encPair encUnary (encPair encBits encUnary)
  have hDraw : IsOraclePPTOn eIn encBits (fun p => ProbOracleComp.sample (draw p.1)) :=
    (hdraw.preprocess (ComputableInPolyTime.fst encUnary (encPair encBits encUnary))).isOraclePPTOn
      (Operation := Unit)
  have hCoins : IsOraclePPTOn (encPair eIn encBits) encBits
      (fun p => ProbOracleComp.sample (BitString.sampleList (clk p.1.1 p.2))) :=
    (isPPTOn_sampleList.preprocess (hclk.comp
      (((ComputableInPolyTime.fst encUnary (encPair encBits encUnary)).comp
        (ComputableInPolyTime.fst eIn encBits)).prod
        (ComputableInPolyTime.snd eIn encBits)))).isOraclePPTOn (Operation := Unit)
  have hReassoc : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × ℕ) × List Bool) × List Bool => (p.1.1, p.1.2, p.2))
      (encPair (encPair eIn encBits) encBits) encCaller :=
    ((ComputableInPolyTime.fst eIn encBits).comp
      (ComputableInPolyTime.fst (encPair eIn encBits) encBits)).prod
      (((ComputableInPolyTime.snd eIn encBits).comp
        (ComputableInPolyTime.fst (encPair eIn encBits) encBits)).prod
        (ComputableInPolyTime.snd (encPair eIn encBits) encBits))
  have hMapped := (hSub.map_with (output := Encryption.encChoiceOut encBits)
    (f := fun (a : Caller) (r : List Bool × PKEP1State) =>
      match r.2.challenge with
      | some m => ((m, E.dummy a.1.1 m), encPKESavedState (some
          { pk := a.1.2.1, aux := a.2.1, coins := a.2.2
            core := r.2.core, replay := r.2.revLog.reverse }))
      | none => (([], []), encPKESavedState none)) hPost).preprocess hReassoc
  have hMapped' : IsOraclePPTOn (encPair (encPair eIn encBits) encBits)
      (Encryption.encChoiceOut encBits) (fun p => do
        let inp := encPair encUnary encBits (p.1.1.1, p.1.2)
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (p1Handler E C decBound p.1.1.1 p.1.1.2.1 p.1.1.2.2 (reqCap p.2 inp)))
          (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) p.2 inp)).run
            ({ core := {} } : PKEP1State)
        match res.2.challenge with
        | some m => pure ((m, E.dummy p.1.1.1 m), encPKESavedState (some
            { pk := p.1.1.2.1, aux := p.1.2, coins := p.2
              core := res.2.core, replay := res.2.revLog.reverse }))
        | none => pure (([], []), encPKESavedState none)) :=
    hMapped.congr fun ⟨⟨⟨κ, pk, sp⟩, aux⟩, coins⟩ _ _ _ => by
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, PMF.map]
      refine congrArg _ (funext fun ⟨⟨_, ⟨ch, _, _⟩⟩, _⟩ => ?_)
      cases ch <;> simp [ProbOracleComp.runWith_pure]
  exact hDraw.bind_with (hCoins.bind_with hMapped')

private theorem isOraclePPTOn_p2Guess {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (C : Finset (Fin 2)) {reqCap : List Bool → List Bool → ℕ} {decBound : ℕ → List Bool → ℕ}
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
    (hreq : ComputableInPolyTime (fun p : List Bool × List Bool => reqCap p.1 p.2)
      (encPair encBits encBits) encUnary)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hm : IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p => machine.runCoins (fun op w => ProbOracleComp.query (op, w)) p.1 p.2)) :
    IsOraclePPTOn Encryption.encGuessInput encBool
      (fun p => p2Guess E C reqCap decBound machine p.1 p.2.1 p.2.2) := by
  let Caller := ℕ × PKESavedState × List Bool
  let encCaller : Caller ↪ List Bool := encPair encUnary (encPair encPKESavedActive encBits)
  have hsav : ComputableInPolyTime (fun a : Caller => a.2.1) encCaller encPKESavedActive := by
    fun_prop
  have hprep : ComputableInPolyTime (fun a : Caller =>
      (a.2.1.coins, encPair encUnary encBits (a.1, a.2.1.aux)))
      encCaller (encPair encBits encBits) :=
    (encPKESavedActive_coins_polyTime hsav).prod
      (((by fun_prop : ComputableInPolyTime Prod.fst encCaller encUnary).prod
        (encPKESavedActive_aux_polyTime hsav)).encoding_comp)
  let capOf (a : Caller) : ℕ := reqCap a.2.1.coins (encPair encUnary encBits (a.1, a.2.1.aux))
  have hcapOf : ComputableInPolyTime capOf encCaller encUnary := hreq.comp hprep
  let eHC := encHandlerCall encCaller encPKEChan encPKEP2State
  have hHandler : IsOraclePPTOn eHC (encPair encBits encPKEP2State)
      (fun ⟨a, req, st⟩ => p2Handler E C decBound a.1 a.2.1.pk (capOf a) a.2.2 req st) := by
    have ha : ComputableInPolyTime (fun x : Caller × _ => x.1) eHC encCaller := by fun_prop
    have hq : ComputableInPolyTime (fun x : Caller × (pkeExecWire.Channel × List Bool) × _ =>
        x.2.1) eHC encPKEReq := by fun_prop
    have hst : ComputableInPolyTime (fun x : Caller × (pkeExecWire.Channel × List Bool) ×
        PKEP2State => x.2.2) eHC encPKEP2State := by fun_prop
    have hinj := encPKEP2State_injected_polyTime hst
    have hrep := encPKEP2State_replay_polyTime hst
    have hcore := encPKEP2State_core_polyTime hst
    have hκ : ComputableInPolyTime
        (fun x : Caller × (pkeExecWire.Channel × List Bool) × PKEP2State => x.1.1)
        eHC encUnary := (by fun_prop : ComputableInPolyTime Prod.fst encCaller encUnary).comp ha
    have hpk := encPKESavedActive_pk_polyTime (hsav.comp ha)
    have hct : ComputableInPolyTime
        (fun x : Caller × (pkeExecWire.Channel × List Bool) × PKEP2State => x.1.2.2)
        eHC encBits := (by fun_prop : ComputableInPolyTime (fun a : Caller => a.2.2)
          encCaller encBits).comp ha
    have hGuard := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.snd encPKEChan encBits).comp hq)).prod (hcapOf.comp ha))
    have hEmpty := (ComputableInPolyTime.listIsEmpty' encBits).comp hrep
    have hPop := ((ComputableInPolyTime.listHeadDWithInput hrep (.const ([] : List Bool))).prod
      (encPKEP2State_mk_polyTime hinj ((ComputableInPolyTime.listTail encBits).comp hrep)
        hcore)).isOraclePPTOn (Operation := Unit)
    let eR := encPair encBits encCorePKEState
    have hfR := ComputableInPolyTime.fst eHC eR
    have hsR := ComputableInPolyTime.snd eHC eR
    have hStep := ((isOraclePPTOn_coreExecStep hPPT hLeak C hdecB).preprocess
      ((hκ.prod (hpk.prod (.const false))).prod (hq.prod hcore))).map_with
      (f := fun p r => (r.1, { p.2.2 with core := r.2 }))
      (((ComputableInPolyTime.fst encBits encCorePKEState).comp hsR).prod
        (encPKEP2State_mk_polyTime (hinj.comp hfR) (hrep.comp hfR)
          ((ComputableInPolyTime.snd encBits encCorePKEState).comp hsR)))
    have hTrig := computable_coreTriggerNoSplit.comp (hpk.prod (hq.prod hcore))
    have hMsg := ComputableInPolyTime.optionGetDWithInput hTrig (.const ([] : List Bool))
    have hNil : ComputableInPolyTime (fun _ => ([] : List (List Bool))) eHC (encList encBits) :=
      .const []
    have hInjRes := ((ComputableInPolyTime.const (encOut := encBits) pkeAckWord).prod
      (encPKEP2State_mk_polyTime (ComputableInPolyTime.const (encOut := encBool) true) hNil
        (encCorePKEState_mk_polyTime (encCorePKEState_keyInstalled_polyTime hcore)
          (encCorePKEState_pending0_polyTime hcore) (encCorePKEState_ready0_polyTime hcore)
          (.const none)
          ((ComputableInPolyTime.optionSome pkeInputPort.reply).comp
            (computable_pkeCiphertext.comp hct))
          (ComputableInPolyTime.unary_succ.comp (encCorePKEState_encCount_polyTime hcore))
          (computable_insertTable (encCorePKEState_table_polyTime hcore) hct hMsg)))).isOraclePPTOn
      (Operation := Unit)
    have hNoop := ((ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
      hst).isOraclePPTOn (Operation := Unit)
    exact (IsOraclePPTOn.cond hGuard
      (IsOraclePPTOn.cond hEmpty (IsOraclePPTOn.cond hinj hStep
        (IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hTrig) hInjRes hStep)) hPop)
      hNoop).congr fun ⟨a, req, st⟩ _ _ _ => by
        rcases st with ⟨inj, rep, core⟩
        dsimp only [p2Handler, p2StepBody, coreInject, pkeAckWord, Function.comp_apply]
        by_cases hg : req.2.length ≤ capOf a
        · simp only [hg, decide_true, ↓reduceIte]
          cases rep with
          | cons _ _ => simp
          | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            cases inj with
            | true => simp
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rcases Option.eq_none_or_eq_some (coreTriggerNoSplit a.2.1.pk req core) with
                htr | ⟨m, htr⟩ <;> simp [htr]
        · simp [hg]
  obtain ⟨inPoly, outPoly, hinP, houtP, hCore⟩ :=
    coreExecStep_bound_and_growth hPPT hLeak C hdecB
  let inC (a : Caller) : ℕ := inPoly (capOf a) + (encCorePKEState a.2.1.core).length
  let outC (a : Caller) : ℕ :=
    outPoly a.1 a.2.1.pk.length (inC a) + (encCorePKEState a.2.1.core).length + a.2.2.length + 10
  let growth (a : Caller) (_ : List Bool) : ℕ := 10 * inC a + 8 * outC a + 4 * a.2.2.length + 60
  have hinCapPB := PolyBounded.of_polynomiallyBounded_comp hinP (polyBounded_of_unary hcapOf)
  have hgrowthPB : PolyBounded (fun p : Caller × List Bool => (encPair encCaller encBits p).length)
      (fun p => growth p.1 p.2) := by
    obtain ⟨ci, di, hci⟩ := hinCapPB.exists_le
    obtain ⟨co, do_, hco⟩ := houtP.exists_le
    let gIn (n : ℕ) : ℕ := ci * (n + 1) ^ di + n
    let gOut (n : ℕ) : ℕ := co * (n + gIn n + 1) ^ do_ + 2 * n + 10
    let g (n : ℕ) : ℕ := 10 * gIn n + 8 * gOut n + 4 * n + 60
    have hg : PolynomiallyBounded g := by dsimp only [g, gOut, gIn]; fun_prop
    refine (PolyBounded.of_polynomiallyBounded_comp hg PolyBounded.self).mono fun ⟨a, w⟩ => ?_
    have haL : (encCaller a).length ≤ (encPair encCaller encBits (a, w)).length := by
      have h := @length_encPair _ _ encCaller encBits (a, w); dsimp only at h; omega
    have hparts : a.1 + a.2.1.pk.length ≤ (encCaller a).length ∧
        (encCorePKEState a.2.1.core).length ≤ (encCaller a).length ∧
        a.2.2.length ≤ (encCaller a).length := by
      have h0 := @length_encPair _ _ encUnary (encPair encPKESavedActive encBits) a
      have h1 := @length_encPair _ _ encPKESavedActive encBits a.2
      have h2 : (encPKESavedActive a.2.1).length =
          2 * a.2.1.pk.length + 1 + (2 * a.2.1.aux.length + 1 + (2 * a.2.1.coins.length + 1 +
            (2 * (encCorePKEState a.2.1.core).length + 1 +
              (encList encBits a.2.1.replay).length))) := by
        simp only [encPKESavedActive_apply, length_encPair, encBits_apply]
      simp only [encUnary_apply, List.length_replicate, encBits_apply] at h0 h1
      change _ ≤ (encPair encUnary (encPair encPKESavedActive encBits) a).length ∧
        _ ≤ (encPair encUnary (encPair encPKESavedActive encBits) a).length ∧
        _ ≤ (encPair encUnary (encPair encPKESavedActive encBits) a).length
      omega
    have h1 : inC a ≤ gIn (encPair encCaller encBits (a, w)).length := by
      have hc : inPoly (capOf a) ≤
          ci * ((encPair encCaller encBits (a, w)).length + 1) ^ di :=
        (hci a).trans (Nat.mul_le_mul_left ci (Nat.pow_le_pow_left (by omega) di))
      dsimp only [inC, gIn]; omega
    have h2 : outC a ≤ gOut (encPair encCaller encBits (a, w)).length := by
      have ho : outPoly a.1 a.2.1.pk.length (inC a) ≤
          co * ((encPair encCaller encBits (a, w)).length +
            gIn (encPair encCaller encBits (a, w)).length + 1) ^ do_ :=
        (hco ((a.1, a.2.1.pk.length), inC a)).trans
          (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by dsimp only; omega) do_))
      dsimp only [outC, gOut]; omega
    dsimp only [growth, g]; omega
  have hSub := hm.run_interpret_preprocess_open_of_bounded_growth
    (input := encCaller) (operationEncoding := encPKEChan) (stateEncoding := encPKEP2State)
    (handler := fun a req st => p2Handler E C decBound a.1 a.2.1.pk (capOf a) a.2.2 req st)
    (prepare := fun a : Caller => (a.2.1.coins, encPair encUnary encBits (a.1, a.2.1.aux)))
    (initial := fun a : Caller => ⟨false, a.2.1.replay, a.2.1.core⟩) (growth := growth)
    hprep hHandler ((encPKEP2State_mk_polyTime (.const false)
      (encPKESavedActive_replay_polyTime hsav)
      (encPKESavedActive_core_polyTime hsav)).of_enc_eq fun _ => rfl)
    (fun a st => CoreBound (inC a) (outC a) st.core)
    (fun a => by
      have hb := coreBound_of_encCore a.2.1.core
      exact ⟨fun c hc => (hb.p0_dec c hc).trans (by dsimp only [inC]; omega),
        fun p m hp => ⟨(hb.p1_len p m hp).1.trans (by dsimp only [inC]; omega),
          (hb.p1_len p m hp).2.trans (by dsimp only [inC]; omega)⟩,
        fun e he => (hb.tbl_val e he).trans (by dsimp only [inC]; omega),
        hb.r0_len.trans (by dsimp only [outC]; omega),
        hb.r1_len.trans (by dsimp only [outC]; omega)⟩)
    hgrowthPB
    (fun a req st hinv res hres => by
      have hlenEq : ∀ s : PKEP2State, (encPKEP2State s).length =
          2 * (encBool s.injected).length + 1 +
          (2 * (encList encBits s.replay).length + 1 + (encCorePKEState s.core).length) := fun s =>
        by simp only [encPKEP2State_apply, length_encPair]
      have hBoolLen : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
      unfold p2Handler p2StepBody at hres
      by_cases hcap : req.2.length ≤ capOf a
      · simp only [hcap, ↓reduceIte] at hres
        cases hr : st.replay with
        | cons _ _ =>
          rw [hr] at hres; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          refine ⟨hinv, ?_⟩; dsimp only; rw [hlenEq, hlenEq]; simp [hr, encList_cons]; omega
        | nil =>
          rw [hr] at hres
          have hstepCase : ∀ p ∈ OracleComp.support
              (coreExecStep E C decBound a.1 a.2.1.pk false req st.core),
              CoreBound (inC a) (outC a) p.2 ∧ (encPKEP2State { st with core := p.2 }).length ≤
                (encPKEP2State st).length + growth a req.2 := fun p hp => by
            obtain ⟨hb, _, hcg⟩ := hCore a.1 a.2.1.pk false (capOf a) (inC a) (outC a) req st.core
              hcap (by dsimp only [inC]; omega) (by dsimp only [outC]; omega) hinv p hp
            refine ⟨hb, ?_⟩; rw [hlenEq, hlenEq]; dsimp only [growth]; omega
          cases hin : st.injected with
          | true =>
            simp only [hin, ↓reduceIte] at hres; rw [OracleComp.mem_supportWith_map_iff] at hres
            rcases hres with ⟨p, hp, rfl⟩
            simpa only [hr, hin] using hstepCase p hp
          | false =>
            simp only [hin, Bool.false_eq_true, ↓reduceIte] at hres
            cases htr : coreTriggerNoSplit a.2.1.pk req st.core with
            | none =>
              simp only [htr] at hres; rw [OracleComp.mem_supportWith_map_iff] at hres
              rcases hres with ⟨p, hp, rfl⟩
              simpa only [hr, hin] using hstepCase p hp
            | some m =>
              simp only [htr] at hres; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
              have hmLe : m.length ≤ inC a :=
                (hinv.p1_len _ _ (pending1_of_coreTriggerNoSplit_eq_some htr).1).2
              have hs' : CoreBound (inC a) (outC a) (coreInject req st.core m a.2.2).2 :=
                { hinv with p1_len := fun _ _ h => by cases h
                            tbl_val := fun e he => by
                              dsimp only [coreInject] at he; unfold insertTableIfAbsent at he
                              split_ifs at he
                              · exact hinv.tbl_val e he
                              · rcases List.mem_cons.mp he with rfl | ht
                                · exact hmLe
                                · exact hinv.tbl_val e ht
                            r1_len := by
                              change (true :: true :: false :: a.2.2).length ≤ outC a
                              dsimp only [outC]; simp; omega }
              have htblLen : (encPKETable (insertTableIfAbsent st.core.table a.2.2 m)).length ≤
                  (encPKETable st.core.table).length + (4 * a.2.2.length + 2 * inC a + 5) := by
                unfold insertTableIfAbsent; split_ifs
                · omega
                · simp only [encPKETable, encList_cons, List.length_append, length_frame,
                    length_encPair, encBits_apply]; omega
              have hcg := length_encCore_growth hs' le_rfl htblLen
              refine ⟨hs', ?_⟩; dsimp only; rw [hlenEq, hlenEq]; simp only [hBoolLen, hr]
              dsimp only [growth]; omega
      · simp only [hcap, ↓reduceIte] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact ⟨hinv, by dsimp only; omega⟩)
  have hActive := hSub.map (output := encBool) (f := fun r => Decoder.bool.decode r.1)
    ((Decoder.bool.computableInPolyTime.comp
      (ComputableInPolyTime.fst encBits encPKEP2State)).of_enc_eq fun _ => rfl)
  have hDec : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      decPKESavedState.decode p.2.1) Encryption.encGuessInput (encOption encPKESavedActive) :=
    decPKESavedState.computableInPolyTime.comp (by fun_prop)
  have hPrep := (by fun_prop : ComputableInPolyTime Prod.fst Encryption.encGuessInput encUnary).prod
    ((ComputableInPolyTime.optionGetDWithInput hDec (.const (⟨[], [], [], {}, []⟩ :
      PKESavedState))).prod
      (by fun_prop : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
        Encryption.encGuessInput encBits))
  exact (IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hDec) (hActive.preprocess hPrep)
    ((ComputableInPolyTime.const false).isOraclePPTOn)).congr fun ⟨κ, sw, ct⟩ _ _ _ => by
      dsimp only [p2Guess, Function.comp_apply]
      rcases hd : decPKESavedState.decode sw with _ | s
      · simp
      · simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map]; rfl

/-- Strict oracle-PPT certificate for the fixed-split reduction adversary `pkeCCA2AdversaryAt`. -/
theorem isPPT_pkeCCA2AdversaryAt {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (C : Finset (Fin 2)) {draw : ℕ → ProbComp (List Bool)} {clk : ℕ → List Bool → ℕ}
    {reqCap : List Bool → List Bool → ℕ} {decBound : ℕ → List Bool → ℕ}
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control (Unit ⊕ Unit))
    (split : ℕ) (hdraw : IsPPTOn encUnary encBits draw)
    (hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hreq : ComputableInPolyTime (fun p : List Bool × List Bool => reqCap p.1 p.2)
      (encPair encBits encBits) encUnary)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hm : IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p => machine.runCoins (fun op w => ProbOracleComp.query (op, w)) p.1 p.2)) :
    (pkeCCA2AdversaryAt E C draw clk reqCap decBound machine split).IsPPT := by
  unfold pkeCCA2AdversaryAt
  exact ⟨(isOraclePPTOn_p1ChooseSplit hPPT hLeak C machine hdraw hclk hreq hdecB hm).preprocess
      ((ComputableInPolyTime.fst encUnary encBits).prod
        ((ComputableInPolyTime.snd encUnary encBits).prod (.const split))),
    isOraclePPTOn_p2Guess hPPT hLeak C machine hreq hdecB hm⟩

/-- Strict oracle-PPT certificate for the uniform-split reduction adversary `pkeCCA2Adversary`. -/
theorem isPPT_pkeCCA2Adversary {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (C : Finset (Fin 2)) {draw : ℕ → ProbComp (List Bool)} {clk : ℕ → List Bool → ℕ}
    {reqCap : List Bool → List Bool → ℕ} {decBound : ℕ → List Bool → ℕ}
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control (Unit ⊕ Unit))
    {hops : ℕ → ℕ} (hdraw : IsPPTOn encUnary encBits draw)
    (hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hreq : ComputableInPolyTime (fun p : List Bool × List Bool => reqCap p.1 p.2)
      (encPair encBits encBits) encUnary)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hm : IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p => machine.runCoins (fun op w => ProbOracleComp.query (op, w)) p.1 p.2))
    (hhops : ComputableInPolyTime hops encUnary encUnary) :
    (pkeCCA2Adversary E C draw clk reqCap decBound machine hops).IsPPT := by
  unfold pkeCCA2Adversary
  refine ⟨?_, isOraclePPTOn_p2Guess hPPT hLeak C machine hreq hdecB hm⟩
  have hSamp : IsOraclePPTOn (encPair encUnary encBits) encUnary
      (fun p => ProbOracleComp.sample (ProbComp.sampleDyadicIndex (hops p.1))) :=
    (isPPTOn_sampleDyadicIndex (hhops.comp (ComputableInPolyTime.fst encUnary encBits)))
      |>.isOraclePPTOn (Operation := Unit)
  have hCond := ComputableInPolyTime.unary_lt.comp
    ((ComputableInPolyTime.snd (encPair encUnary encBits) encUnary).prod
      (hhops.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encUnary))))
  have hf := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
  have hs := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
  have hYes := (isOraclePPTOn_p1ChooseSplit hPPT hLeak C machine hdraw hclk hreq hdecB hm)
    |>.preprocess (((ComputableInPolyTime.fst encUnary encBits).comp hf).prod
      (((ComputableInPolyTime.snd encUnary encBits).comp hf).prod hs))
  exact hSamp.bind_with ((IsOraclePPTOn.cond hCond hYes
    ((ComputableInPolyTime.const (([], []), encPKESavedState none)).isOraclePPTOn)).congr
      fun ⟨⟨κ, pk⟩, sp⟩ _ _ _ => by simp [decide_eq_true_eq])

end Cslib.Crypto.Protocols.UC
