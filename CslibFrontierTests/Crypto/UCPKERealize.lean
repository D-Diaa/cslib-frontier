/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Adversary
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Computational UC Realization of Public-Key Encryption

This regression suite imports the realization stack strictly via ordinary imports (no `import all`)
and exercises:

1. **Private deterministic fixture (`idPKE`)**: verifies `WordPKEScheme.IsPPT`,
   `WordPKEScheme.LeakagePPT`, `WordPKEScheme.Correct`, and `WordPKEScheme.validPair_dummy`
   (used strictly as a correctness and profile-admission witness, not an IND-CCA2 witness).
2. **Exact `enc_structure` wire layouts and total `Decoder` round-trips**: universally quantified
   layout and decode-after-encode checks for `encCorePKEState`, `decCorePKEState`, `encPKEP1State`,
   `encPKEP2State`, `encPKESavedActive`, `encPKESavedState` (`none` and `some`), and
   `decPKESavedState`.
3. **Hybrid execution, profile admission, and first-write-wins collision**: separates
   `hybridMachine idPKE 0` (matching real `pkeProtocol idPKE`) from `hybridMachine idPKE 1`,
   verifies non-vacuous admission of `probeEnv` at `C = ∅`, verifies unconditional admission of any
   strict-PPT environment at `C = {0}` and `C = {0, 1}` without `AdversaryCap` or `PKECut`, and
   checks first-write-wins ciphertext collision on `hybridMachine idPKE 2`.
4. **Fixed-tree saved-coin replay and no-trigger zero-gap**: runs a concrete 4-query deterministic
   tree through `splitP1Oracle` and `splitP2Oracle` with `coreInject` and `cca2Phase2Oracle`,
   asserting the exact Phase-2 forwarded decryption log (prefix miss replayed without calling the
   external oracle, challenge ciphertext absorbed by the table hit, unrecorded post-challenge miss
   forwarded once) and single-pass equality; plus a concrete no-trigger tree verifying both full
   and padded-CCA signed gaps are `0` even though per-branch acceptance probabilities differ
   (`1 ≠ 0`).
5. **Concrete Cramer–Shoup message pair**: instantiates `cramerShoupWordPKEScheme` on the Schnorr
   group `d23` (order `11` mod `23`, generator `2`), exhibiting two distinct canonical messages
   `(1 : ℕ).bits ≠ (2 : ℕ).bits` with identical `dummy` and `validPair = true` (plus rejection of
   non-member `(5 : ℕ).bits`).
6. **Public reduction adversary and `*_admissibleTesters` instantiations**: checks
   `pkeCCA2AdversaryAt`, `isPPT_pkeCCA2AdversaryAt`, `pkeCCA2Adversary`, `isPPT_pkeCCA2Adversary`,
   `witness_pkeProtocol`, `emulatesOn_pkeProtocol_admissibleTesters`,
   `emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters`,
   `emulatesOn_cramerShoup_admissibleTesters`, and `Computational.oneChild_of_emulates`.
-/

public section

namespace CslibFrontierTests.Crypto.UCPKERealize

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Private correctness and profile-admission fixture -/

private def idPKE : WordPKEScheme where
  keyGen _ := pure ([true], [true])
  encrypt _ _ m := pure m
  decrypt _ _ c := some c
  validMsg _ _ := true
  dummy _ _ := []

private theorem idPKE_isPPT : idPKE.IsPPT where
  keyGen := (ComputableInPolyTime.const ([true], [true])).isPPTOn
  encrypt := (ComputableInPolyTime.snd encBits encBits |>.comp
    (ComputableInPolyTime.snd encUnary (encPair encBits encBits))).isPPTOn
  decrypt := (ComputableInPolyTime.optionSome encBits).comp
    ((ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd encUnary (encPair encBits encBits)))

private theorem idPKE_leakagePPT : idPKE.LeakagePPT where
  validMsg := .const true
  dummy := .const []
  dummy_valid _ _ _ := rfl
  dummy_idem _ _ _ := rfl

private theorem idPKE_correct : idPKE.Correct := by
  intro _ _ _ m _ c hc
  simp only [idPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  subst hc; rfl

example (κ : ℕ) (pk m : List Bool) :
    idPKE.validPair κ pk m (idPKE.dummy κ m) = true :=
  WordPKEScheme.validPair_dummy idPKE_leakagePPT pk rfl

/-! ### 2. `enc_structure` wire layouts and total `Decoder` round-trips -/

example (s : CorePKEState) :
    encCorePKEState s =
      encPair encBool (encPair (encOption encPKEPending0) (encPair (encOption encPKEReady0)
        (encPair (encOption (encPair encBits encBits)) (encPair (encOption pkeInputPort.reply)
          (encPair encUnary encPKETable)))))
        (s.keyInstalled, s.pending0, s.ready0, s.pending1, s.ready1, s.encCount, s.table) ∧
    decCorePKEState.decode (encCorePKEState s) = s :=
  ⟨encCorePKEState_apply s, decCorePKEState.decode_enc s⟩

example (s : PKEP1State) :
    encPKEP1State s =
      encPair (encOption encBits) (encPair (encList encBits) encCorePKEState)
        (s.challenge, s.revLog, s.core) :=
  encPKEP1State_apply s

example (s : PKEP2State) :
    encPKEP2State s =
      encPair encBool (encPair (encList encBits) encCorePKEState)
        (s.injected, s.replay, s.core) :=
  encPKEP2State_apply s

example (s : PKESavedState) :
    encPKESavedActive s =
      encPair encBits (encPair encBits (encPair encBits
        (encPair encCorePKEState (encList encBits))))
        (s.pk, s.aux, s.coins, s.core, s.replay) ∧
    encPKESavedState none = [] ∧
    encPKESavedState (some s) = true :: encPKESavedActive s ∧
    decPKESavedState.decode (encPKESavedState none) = none ∧
    decPKESavedState.decode (encPKESavedState (some s)) = some s :=
  ⟨encPKESavedActive_apply s, rfl, rfl,
   decPKESavedState.decode_enc none, decPKESavedState.decode_enc (some s)⟩

/-! ### 3. Multi-step hybrid check, profile admission, and collision regression -/

private abbrev ProbeEnv :=
  Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)

private def probeEnv : ProbeEnv := fun _ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 0 .poll
  let _ ← queryParty 1 (.encrypt [true] [true, false])
  let _ ← queryAdv (.inr .deliver1)
  let ctOut ← queryParty 1 .poll
  pure (decide (ctOut = some (.ciphertext [true, false])))

/-- Concrete execution separates `hybridMachine idPKE 0` (matching real `pkeProtocol idPKE` via
`eval_run_hybridMachine_zero`, returning `true`) from `hybridMachine idPKE 1` (which encrypts the
dummy `[]`, returning `false`). -/
example (κ : ℕ) (z : List Bool) :
    (exec (pkeProtocol idPKE) (dummyAdversary 2 _ _) ∅ probeEnv κ z).eval = PMF.pure true ∧
    ((corruptRouter ∅ (hybridMachine idPKE 0 κ ∅)).run (probeEnv κ z)).eval = PMF.pure true ∧
    ((corruptRouter ∅ (hybridMachine idPKE 1 κ ∅)).run (probeEnv κ z)).eval = PMF.pure false := by
  have h0 : ((corruptRouter ∅ (hybridMachine idPKE 0 κ ∅)).run (probeEnv κ z)).eval =
      PMF.pure true := by
    have hprog : (corruptRouter ∅ (hybridMachine idPKE 0 κ ∅)).run (probeEnv κ z) = pure true := rfl
    rw [hprog, ProbComp.eval_pure]
  have h1 : ((corruptRouter ∅ (hybridMachine idPKE 1 κ ∅)).run (probeEnv κ z)).eval =
      PMF.pure false := by
    have hprog : (corruptRouter ∅ (hybridMachine idPKE 1 κ ∅)).run (probeEnv κ z) =
        pure false := rfl
    rw [hprog, ProbComp.eval_pure]
  refine ⟨?_, h0, h1⟩
  rw [exec_dummyAdversary, eval_run_hybridMachine_zero idPKE_correct κ ∅ (probeEnv κ z)]
  exact h0

private theorem probeEnv_isPPT : probeEnv.IsPPT pkePartyPort pkeRealNetPort := by
  have hb : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  let step (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (e : EnvParam) :=
    ProbOracleComp.lowerWith pkeExecWire e.replyBound
      (ProbOracleComp.query (spec := execSpec 2 PKEInput PKEOutput _ _) q)
  have hStep (q) : IsOraclePPTOn (Operation := pkeExecWire.Channel) encEnvParam
      (pkeExecWire.reply q) (step q) :=
    pkeExecWire.isOraclePPTOn_lowerWith_query (query := fun _ : EnvParam => q)
      (limit := EnvParam.replyBound) (.const _) (.const _) hb
  have seq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
      {f : EnvParam → WordOracleComp pkeExecWire.Channel α}
      {g : EnvParam → WordOracleComp pkeExecWire.Channel β}
      (hf : IsOraclePPTOn encEnvParam eA f) (hg : IsOraclePPTOn encEnvParam eB g) :
      IsOraclePPTOn encEnvParam eB (fun e => f e >>= fun _ => g e) :=
    hf.bind_with (hg.preprocess (ComputableInPolyTime.fst encEnvParam eA))
  have hPoll := (hStep (.inl (1, .poll))).map
    (show ComputableInPolyTime (fun r => decide (r = some (PKEOutput.ciphertext [true, false])))
        pkePartyPort.reply encBool from
      ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.ciphertext [true, false]))))
  have hAll := seq (hStep (.inl (0, .keyGen))) (seq (hStep (.inr (.inr .deliver0)))
    (seq (hStep (.inl (0, .poll))) (seq (hStep (.inl (1, .encrypt [true] [true, false])))
      (seq (hStep (.inr (.inr .deliver1))) hPoll))))
  refine hAll.congr fun e _ oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
  simp only [step, probeEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query,
    map_eq_bind_pure_comp]
  rfl

private theorem probeEnv_cut : PKECut idPKE (dummyAdversary 2 _ _) ∅ probeEnv := by
  refine ⟨fun _ => 10, .const 10, fun e split s0 hs0 => ?_⟩
  have hs0' : (s0 : HybridPKEState) = {} := (PMF.mem_support_pure_iff _ _).mp hs0
  cases hs0'
  simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id,
    probeEnv, queryParty, queryAdv]
  have stepPure : ∀ (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (s : HybridPKEState)
      {r} (s' : HybridPKEState) {k : _ → ProbOracleComp _ Bool},
      ((corruptRouter ∅ (hybridMachine idPKE split e.secParam ∅)).handle q).run s = pure (r, s') →
      (pkeExecWire.reply q r).length ≤ 10 →
      RepliesFitOn (corruptRouter ∅ (hybridMachine idPKE split e.secParam ∅))
        WordInterface.empty pkeExecWire e.replyBound 10 (fun q => q.1.elim) (k r) s' () →
      RepliesFitOn (corruptRouter ∅ (hybridMachine idPKE split e.secParam ∅))
        WordInterface.empty pkeExecWire e.replyBound 10 (fun q => q.1.elim)
        (ProbOracleComp.query q >>= k) s () := by
    intro q s r s' k hEq hLen hk
    apply RepliesFitOn.query
    · intro ⟨⟨r', s''⟩, u⟩ hmem
      rw [hEq] at hmem
      have h : ((r', s''), u) ∈ (PMF.pure ((r, s'), ())).support := hmem
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).1
      exact hLen
    · intro ⟨⟨r', s''⟩, u⟩ hmem
      rw [hEq] at hmem
      have h : ((r', s''), u) ∈ (PMF.pure ((r, s'), ())).support := hmem
      obtain ⟨h1, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact hk
  let s1 : HybridPKEState := { pending0 := some .keyGen }
  let s2 : HybridPKEState := { keys := some ([true], [true]), ready0 := some (.publicKey [true]) }
  let s3 : HybridPKEState := { s2 with pending1 := some ([true], [true, false]) }
  refine stepPure _ _ s1 rfl (by decide) (stepPure _ _ s2 rfl (by decide)
    (stepPure _ _ s2 rfl (by decide) (stepPure _ _ s3 rfl (by decide) ?_)))
  rcases split with _ | _
  · let s4 : HybridPKEState := { s2 with
      ready1 := some (.ciphertext [true, false]),
      table := [([true, false], [true, false])], encCount := 1 }
    exact stepPure _ _ s4 rfl (by decide) (stepPure _ _ s4 rfl (by decide) (.pure _ _ _))
  · let s4 : HybridPKEState := { s2 with
      ready1 := some (.ciphertext []), table := [([], [true, false])], encCount := 1 }
    exact stepPure _ _ s4 rfl (by decide) (stepPure _ _ s4 rfl (by decide) (.pure _ _ _))

/-- Non-vacuous admission of `dummyAdversary` and `probeEnv` at `C = ∅`. -/
example :
    (pkeSourceProfile idPKE pkeRealNetPort).Eligible pkeRealNetPort (dummyAdversary 2 _ _) ∧
    (pkeSourceProfile idPKE pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
      (dummyAdversary 2 _ _) ∅ probeEnv := by
  refine ⟨⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort, trivial⟩, probeEnv_isPPT,
    fun _ => ⟨?_, probeEnv_cut⟩⟩
  apply Computational.ReplyCap.of_global
  exact (Machine.isReplyBounded_id (WordInterface.net pkeRealNetPort)).liftRight

/-- Unconditional admission of every strict-PPT environment when `(0 : Fin 2) ∈ C` (`{0}` and
`{0, 1}`), without requiring `AdversaryCap` or `PKECut`. -/
theorem pkeSourceProfile_admits_corrupt0 {E : WordPKEScheme} {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (Z : Environment 2 PKEInput PKEOutput Q R) (hZ : Z.IsPPT pkePartyPort control) :
    (pkeSourceProfile E control).Tests pkePartyPort control A {0} Z ∧
    (pkeSourceProfile E control).Tests pkePartyPort control A {0, 1} Z :=
  ⟨⟨hZ, fun h => absurd (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))) h⟩,
   ⟨hZ, fun h => absurd (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) h⟩⟩

private def collisionEnv : ProbeEnv := fun _ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 1 (.encrypt [true] [true])
  let _ ← queryAdv (.inr .deliver1)
  let _ ← queryParty 1 (.encrypt [true] [false, true])
  let _ ← queryAdv (.inr .deliver1)
  let _ ← queryParty 0 (.decrypt [])
  let _ ← queryAdv (.inr .deliver0)
  let decOut ← queryParty 0 .poll
  pure (decide (decOut = some (.plaintext (some [true]))))

/-- First-write-wins ciphertext collision on `hybridMachine idPKE 2`: both `[true]` and
`[false, true]` map to colliding dummy ciphertext `[]`, and decrypting `[]` returns the first
plaintext `some [true]`. -/
example (κ : ℕ) (z : List Bool) :
    ((corruptRouter ∅ (hybridMachine idPKE 2 κ ∅)).run (collisionEnv κ z)).eval =
      PMF.pure true := by
  let M := corruptRouter ∅ (hybridMachine idPKE 2 κ ∅)
  let o := fun q (t : M.State) => Machine.closeEval ((M.handle q).run t)
  have step : ∀ (q) (s : M.State) {r} (s' : M.State) {k : _ → ProbOracleComp _ Bool},
      (M.handle q).run s = pure (r, s') →
      ProbOracleComp.runWith o (ProbOracleComp.query q >>= k) s =
        ProbOracleComp.runWith o (k r) s' := by
    intro q s r s' k hq
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    dsimp only [o]
    rw [hq, Machine.closeEval_pure, PMF.pure_bind]
  change (M.run (collisionEnv κ z)).eval = PMF.pure true
  rw [Protocols.SSP.eval_run_eq_runWith]
  let s0 : M.State := ({} : HybridPKEState)
  change (PMF.pure s0).bind (fun s =>
    (ProbOracleComp.runWith o (collisionEnv κ z) s).map Prod.fst) = PMF.pure true
  rw [PMF.pure_bind]
  let s1 : M.State := ({ pending0 := some .keyGen } : HybridPKEState)
  let s2h : HybridPKEState := { keys := some ([true], [true]), ready0 := some (.publicKey [true]) }
  let s2 : M.State := s2h
  let s3 : M.State := ({ s2h with pending1 := some ([true], [true]) } : HybridPKEState)
  let s4h : HybridPKEState := { s2h with
    ready1 := some (.ciphertext []), table := [([], [true])], encCount := 1 }
  let s4 : M.State := s4h
  let s5 : M.State := ({ s4h with pending1 := some ([true], [false, true]) } : HybridPKEState)
  let s6h : HybridPKEState := { s4h with encCount := 2 }
  let s6 : M.State := s6h
  let s7 : M.State := ({ s6h with pending0 := some (.decrypt []) } : HybridPKEState)
  let s8 : M.State := ({ s6h with ready0 := some (.decryptTable []) } : HybridPKEState)
  have hrun : ProbOracleComp.runWith o (collisionEnv κ z) s0 = PMF.pure (true, s8) := by
    dsimp only [collisionEnv, queryParty, queryAdv]
    rw [step _ _ s1 rfl, step _ _ s2 rfl, step _ _ s3 rfl, step _ _ s4 rfl, step _ _ s5 rfl,
      step _ _ s6 rfl, step _ _ s7 rfl, step _ _ s8 rfl,
      step _ _ s8 (r := some (.plaintext (some [true]))) rfl]
    exact ProbOracleComp.runWith_pure o true s8
  rw [hrun, PMF.pure_map]

/-! ### 4. Fixed-tree saved-coin replay and no-trigger zero-gap regressions -/

private theorem interp_query_bind {Q S α : Type} (o : Q → StateT S PMF (List Bool))
    (q : Q) (s : S) (r : List Bool) (s' : S)
    (k : List Bool → OracleComp (fun _ : Q => List Bool) α) (ho : o q s = PMF.pure (r, s')) :
    (OracleComp.interpret o (OracleComp.query q >>= k)).run s =
      (OracleComp.interpret o (k r)).run s' := by
  change (o q s).bind (fun p => (OracleComp.interpret o (k p.1)).run p.2) = _
  rw [ho, PMF.pure_bind]

private def replayTree :
    OracleComp (fun _ : Option (List Bool) => List Bool) (List (List Bool)) := do
  let rPre ← OracleComp.query (some [true, true])
  let rTrig ← OracleComp.query none
  let rChal ← OracleComp.query (some [true, false])
  let rPost ← OracleComp.query (some [false, false])
  pure [rPre, rTrig, rChal, rPost]

private def replayInit : CorePKEState :=
  { keyInstalled := true, pending1 := some ([true], [true]) }

private noncomputable def replayStep (q : Option (List Bool)) (s : CorePKEState) :
    PMF (List Bool × CorePKEState) :=
  match q with
  | none => PMF.pure ([], s)
  | some c =>
    match s.table.lookup c with
    | some m => PMF.pure (encOption encBits (some m), s)
    | none => PMF.pure (encOption encBits (idPKE.decrypt 0 [true] c), s)

private noncomputable def replayStep2Logged (ct : List Bool) (q : Option (List Bool))
    (sl : CorePKEState × List (List Bool)) : PMF (List Bool × (CorePKEState × List (List Bool))) :=
  match q with
  | none => PMF.pure ([], sl)
  | some c =>
    match sl.1.table.lookup c with
    | some m => PMF.pure (encOption encBits (some m), sl)
    | none =>
      ((Encryption.cca2Phase2Oracle encBits idPKE.decrypt 0 [true] ct ((), c)).run ()).eval.map
        fun p => (p.1, (sl.1, sl.2 ++ [c]))

private def replayTrig (q : Option (List Bool)) (s : CorePKEState) : Option (List Bool) :=
  match q, s.pending1 with
  | none, some (_, m) => if s.encCount == 0 then some m else none
  | _, _ => none

private def replayTrig2 (q : Option (List Bool)) (s : CorePKEState) : Option (List Bool) :=
  match q, s.pending1 with
  | none, some (_, m) => some m
  | _, _ => none

private def replayInj (_ : Option (List Bool)) (s : CorePKEState) (m ct : List Bool) :
    List Bool × CorePKEState :=
  coreInject (.inr (), []) s m ct

/-- Concrete two-phase saved-coin replay on `replayTree`: Phase 1 records the prefix decryption miss
`[true, true]` and freezes at the trigger; Phase 2 replays that prefix without querying
`cca2Phase2Oracle`, injects challenge `ct* = [true, false]` via `coreInject`, absorbs the
post-challenge query `ct*` via table lookup, forwards only the unrecorded miss `[false, false]`
(exact log `[[false, false]]`, length `1`), and reproduces the single-pass `splitFullOracle`
output verbatim. -/
example :
    let ctChal : List Bool := [true, false]
    let p1Run := (OracleComp.interpret (splitP1Oracle replayStep replayTrig) replayTree).run
      ⟨none, [], replayInit⟩
    let p2Run := p1Run.bind fun p =>
      (OracleComp.interpret (splitP2Oracle replayStep2Logged (fun q sl => replayTrig2 q sl.1)
        (fun q sl m ct => let r := replayInj q sl.1 m ct; (r.1, (r.2, sl.2))) ctChal)
        replayTree).run ⟨false, p.2.revLog.reverse, (p.2.core, [])⟩
    let fullRun := ((OracleComp.interpret
      (splitFullOracle (fun _ => PMF.pure ctChal) replayStep replayTrig replayInj)
      replayTree).run replayInit).map Prod.fst
    p2Run.map (fun r => (r.1, r.2.core.2)) =
      PMF.pure ([encOption encBits (some [true, true]), pkeRealNetPort.reply (.inr ()),
        encOption encBits (some [true]), encOption encBits (some [false, false])],
        [[false, false]]) ∧
    fullRun = p2Run.map Prod.fst := by
  dsimp only
  let r0 := encOption encBits (some [true, true])
  let r1 := pkeRealNetPort.reply (.inr ())
  let r2 := encOption encBits (some [true])
  let r3 := encOption encBits (some [false, false])
  let sPost : CorePKEState := {
    keyInstalled := true, ready1 := some (.ciphertext [true, false]),
    encCount := 1, table := [([true, false], [true])] }
  let o1 := splitP1Oracle replayStep replayTrig
  have hp1 : (OracleComp.interpret o1 replayTree).run ⟨none, [], replayInit⟩ =
      PMF.pure ([r0, [], [], []], ⟨some [true], [r0], replayInit⟩) := by
    dsimp only [replayTree]
    rw [interp_query_bind o1 _ _ r0 ⟨none, [r0], replayInit⟩ _ (by
          simp only [o1, splitP1Oracle, replayTrig, replayStep, replayInit, idPKE, List.lookup,
            PMF.pure_map]; rfl),
      interp_query_bind o1 _ _ [] ⟨some [true], [r0], replayInit⟩ _ rfl,
      interp_query_bind o1 _ _ [] ⟨some [true], [r0], replayInit⟩ _ rfl,
      interp_query_bind o1 _ _ [] ⟨some [true], [r0], replayInit⟩ _ rfl]
    rfl
  let o2 := splitP2Oracle replayStep2Logged (fun q sl => replayTrig2 q sl.1)
    (fun q sl m ct => let r := replayInj q sl.1 m ct; (r.1, (r.2, sl.2))) [true, false]
  have hp2Step4 : o2 (some [false, false]) ⟨true, [], (sPost, [])⟩ =
      PMF.pure (r3, ⟨true, [], (sPost, [[false, false]])⟩) := by
    have hlu : sPost.table.lookup [false, false] = none := rfl
    have hne : ([false, false] == [true, false]) = false := rfl
    have hcca : ((Encryption.cca2Phase2Oracle encBits idPKE.decrypt 0 [true] [true, false]
        ((), [false, false])).run ()).eval = PMF.pure (r3, ()) := by
      unfold Encryption.cca2Phase2Oracle
      simp only [hne, Bool.false_eq_true, ↓reduceIte, idPKE, r3]
      rfl
    simp only [o2, splitP2Oracle, ↓reduceIte, replayStep2Logged, hlu, hcca, PMF.pure_map,
      List.nil_append]
  have hp2 :
      (((OracleComp.interpret o1 replayTree).run ⟨none, [], replayInit⟩).bind fun p =>
        (OracleComp.interpret o2 replayTree).run ⟨false, p.2.revLog.reverse, (p.2.core, [])⟩) =
        PMF.pure ([r0, r1, r2, r3], ⟨true, [], (sPost, [[false, false]])⟩) := by
    rw [hp1, PMF.pure_bind]
    dsimp only [replayTree, List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [interp_query_bind o2 _ _ r0 ⟨false, [], (replayInit, [])⟩ _ rfl,
      interp_query_bind o2 _ _ r1 ⟨true, [], (sPost, [])⟩ _ rfl,
      interp_query_bind o2 _ _ r2 ⟨true, [], (sPost, [])⟩ _ (by
        have hlu : sPost.table.lookup [true, false] = some [true] := rfl
        simp only [o2, splitP2Oracle, ↓reduceIte, replayStep2Logged, hlu, PMF.pure_map, r2]),
      interp_query_bind o2 _ _ r3 ⟨true, [], (sPost, [[false, false]])⟩ _ hp2Step4]
    rfl
  let oF := splitFullOracle (fun _ => PMF.pure [true, false]) replayStep replayTrig replayInj
  have hfull : ((OracleComp.interpret oF replayTree).run replayInit).map Prod.fst =
      PMF.pure [r0, r1, r2, r3] := by
    have hr : (OracleComp.interpret oF replayTree).run replayInit =
        PMF.pure ([r0, r1, r2, r3], sPost) := by
      dsimp only [replayTree]
      rw [interp_query_bind oF _ _ r0 replayInit _ rfl,
        interp_query_bind oF _ _ r1 sPost _ (by
          simp only [oF, splitFullOracle, replayTrig, replayInit, beq_self_eq_true, ↓reduceIte,
            PMF.pure_map, replayInj, coreInject, insertTableIfAbsent, List.lookup,
            Option.isSome_none, Bool.false_eq_true, r1, sPost]),
        interp_query_bind oF _ _ r2 sPost _ rfl,
        interp_query_bind oF _ _ r3 sPost _ rfl]
      rfl
    rw [hr, PMF.pure_map]
  refine ⟨by rw [hp2, PMF.pure_map], by rw [hp2, PMF.pure_map, hfull]⟩

private def noTrigTree : OracleComp (fun _ : Option (List Bool) => List Bool) Bool := do
  let _ ← OracleComp.query (some [true])
  pure true

/-- No-trigger padding zero-gap: when a tree never hits the trigger, the full runs both accept
with probability `1` while the padded CCA wrapper maps `challenge = none` to `false` (probability
`0`), so the individual branch probabilities differ (`1 ≠ 0`) while both signed gaps are `0`. -/
example :
    let fullOf (ct : List Bool) : Game :=
      ((OracleComp.interpret
        (splitFullOracle (fun _ => PMF.pure ct) replayStep replayTrig replayInj)
        noTrigTree).run replayInit).map Prod.fst
    let ccaOf (ct : List Bool) : Game :=
      ((OracleComp.interpret (splitP1Oracle replayStep replayTrig) noTrigTree).run
        ⟨none, [], replayInit⟩).bind fun p =>
          match p.2.challenge with
          | none => PMF.pure false
          | some _ => ((OracleComp.interpret
              (splitP2Oracle (fun _ => replayStep) replayTrig2 replayInj ct)
              noTrigTree).run ⟨false, p.2.revLog.reverse, p.2.core⟩).map Prod.fst
    ((Game.succProbability (fullOf [false]) : ℝ) - Game.succProbability (fullOf [true]) = 0) ∧
    ((Game.succProbability (ccaOf [false]) : ℝ) - Game.succProbability (ccaOf [true]) = 0) ∧
    Game.succProbability (fullOf [false]) ≠ Game.succProbability (ccaOf [false]) := by
  dsimp only
  let r := encOption encBits (some [true])
  have hf : ∀ ct, ((OracleComp.interpret
      (splitFullOracle (fun _ => PMF.pure ct) replayStep replayTrig replayInj)
      noTrigTree).run replayInit).map Prod.fst = PMF.pure true := fun ct => by
    dsimp only [noTrigTree]
    rw [interp_query_bind _ _ _ r replayInit _ rfl]
    exact PMF.pure_map _ _
  have hc : ∀ ct, (((OracleComp.interpret (splitP1Oracle replayStep replayTrig) noTrigTree).run
      ⟨none, [], replayInit⟩).bind fun p =>
        match p.2.challenge with
        | none => PMF.pure false
        | some _ => ((OracleComp.interpret
            (splitP2Oracle (fun _ => replayStep) replayTrig2 replayInj ct)
            noTrigTree).run ⟨false, p.2.revLog.reverse, p.2.core⟩).map Prod.fst) =
      PMF.pure false := fun ct => by
    dsimp only [noTrigTree]
    rw [interp_query_bind _ _ _ r ⟨none, [r], replayInit⟩ _ (by
      simp only [splitP1Oracle, replayTrig, replayStep, replayInit, idPKE, List.lookup,
        PMF.pure_map]; rfl)]
    exact PMF.pure_bind _ _
  refine ⟨by rw [hf [false], hf [true], sub_self], by rw [hc [false], hc [true], sub_self], ?_⟩
  rw [hf [false], hc [false]]
  intro h
  have h1 : Game.succProbability (PMF.pure true) = 1 := by
    apply NNReal.eq; simp [Game.coe_succProbability]
  have h0 : Game.succProbability (PMF.pure false) = 0 := by
    apply NNReal.eq; simp [Game.coe_succProbability]
  rw [h1, h0] at h
  exact one_ne_zero h

/-! ### 5. Concrete Cramer–Shoup message pair on `schnorrDecodableGroups` (`d23`) -/

private noncomputable def d23 : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- On the concrete Schnorr group of order `11` mod `23` generated by `2`, `(1 : ℕ).bits` and
`(2 : ℕ).bits` are distinct canonical valid messages of `cramerShoupWordPKEScheme` sharing the
fixed encoded generator `dummy`, so `validPair = true`; non-subgroup residue `(5 : ℕ).bits` is
rejected. -/
example (H : schnorrDecodableGroups.withKey.Desc × List Bool → List Bool)
    (keyLen : ℕ → ℕ) (pk : List Bool) :
    let E := cramerShoupWordPKEScheme schnorrDecodableGroups H (fun _ => d23) keyLen
    (1 : ℕ).bits ≠ (2 : ℕ).bits ∧
    E.validMsg 0 (1 : ℕ).bits = true ∧
    E.validMsg 0 (2 : ℕ).bits = true ∧
    E.validMsg 0 (5 : ℕ).bits = false ∧
    E.dummy 0 (1 : ℕ).bits = E.dummy 0 (2 : ℕ).bits ∧
    E.validPair 0 pk (1 : ℕ).bits (2 : ℕ).bits = true := by
  have h1 : schnorrDecodableGroups.isElem (d23, (1 : ℕ).bits) = true :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h2 : schnorrDecodableGroups.isElem (d23, (2 : ℕ).bits) = true :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h5 : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  refine ⟨by decide, h1, h2, h5, rfl, ?_⟩
  simp only [WordPKEScheme.validPair, cramerShoupWordPKEScheme, h1, h2, beq_self_eq_true,
    Bool.and_self]

/-! ### 6. Reduction adversary and public realization theorem instantiations -/

/-- Type-checks the uniform-split and fixed-split 1CCA reduction adversaries and PPT witnesses. -/
example {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT) (C : Finset (Fin 2))
    {draw clk reqCap decBound hops k Control}
    (machine : Turing.MultiTapePTM k Bool Control (Unit ⊕ Unit)) (split : ℕ)
    (hdraw : IsPPTOn encUnary encBits draw)
    (hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hreq : ComputableInPolyTime (fun p : List Bool × List Bool => reqCap p.1 p.2)
      (encPair encBits encBits) encUnary)
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    (hm : IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p => machine.runCoins (fun op w => ProbOracleComp.query (op, w)) p.1 p.2))
    (hhops : ComputableInPolyTime hops encUnary encUnary) :
    (pkeCCA2AdversaryAt E C draw clk reqCap decBound machine split).IsPPT ∧
    (pkeCCA2Adversary E C draw clk reqCap decBound machine hops).IsPPT :=
  ⟨isPPT_pkeCCA2AdversaryAt hPPT hLeak C machine split hdraw hclk hreq hdecB hm,
   isPPT_pkeCCA2Adversary hPPT hLeak C machine hdraw hclk hreq hdecB hm hhops⟩

/-- Instantiates `witness_pkeProtocol` across all four static corruption sets `C ⊆ Fin 2`. -/
example {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R) (A) (hA : A.IsPPT pkeRealNetPort control)
    (C : Finset (Fin 2)) (Z) (hZ : (pkeSourceProfile E control).Tests pkePartyPort control A C Z) :
    Computational.Close (exec (pkeProtocol E) A C Z)
      (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) :=
  (witness_pkeProtocol hPPT hLeak hCorr hCCA control A ⟨hA, trivial⟩).close C Z hZ

/-- Instantiates `emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters`. -/
example {keyGen encrypt decrypt} (hK : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hE : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hD : ComputableInPolyTime (fun ⟨n, sk, c⟩ => decrypt n sk c)
      (encKeyedInput encBits) (encOption encBits))
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct)
    (hCCA : Encryption.WordINDCCA2 keyGen encrypt decrypt) {Q R : Type} (control : WordPort Q R) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    Computational.EmulatesOn pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E) fpkeWord.toProtocol :=
  emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters hK hE hD hCorr hCCA control

/-- Instantiates `emulatesOn_cramerShoup_admissibleTesters`. -/
example {F : DecodablePrimeOrderGroupFamily} {H d keyLen}
    (hH : ComputableInPolyTime H (encPair F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hDDH : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hCR : CollisionResistantForOn F.withKey.encDesc
      (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) (F.withKey.cramerShoupHashMod H)
      (fun _ => F.withKey.isCramerShoupHashInput false
        (F.toPrimeOrderGroupFamily.isElemWithKey F.isElem)))
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, m n ≤ F.order (d n))
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) {Q R : Type} (control : WordPort Q R) :
    let E := cramerShoupWordPKEScheme F H d keyLen
    Computational.EmulatesOn pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E)
      (fpke (fun n x => F.isElem (d n, x))
        (fun n _ => F.encode (d n) (F.generator (d n)))).toProtocol :=
  emulatesOn_cramerShoup_admissibleTesters hH hd hkeyLen hDDH hCR hm0 hm hinv control

/-- One-child UC composition smoke check lifting `emulatesOn_pkeProtocol_admissibleTesters`. -/
example {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {I O N B Q R : Type} (P : HybridProtocol 2 I O N B PKEInput PKEOutput)
    (party : WordPort (Fin 2 × I) (Option O)) (control : WordPort Q R) {p t}
    (hSim : ∀ S, Computational.Witness pkePartyPort pkeRealNetPort
        (pkeSourceProfile E pkeRealNetPort) (pkeTargetProfile _ _)
        (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol (dummyAdversary 2 _ _) S →
      ∀ A, p.Eligible control A → t.Eligible control (compSim (hybridSim S) A))
    (hAbs : ∀ A, p.Eligible control A → ∀ C Z, p.Tests party control A C Z →
      (pkeSourceProfile E pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
        (dummyAdversary 2 _ _) C (Computational.innerTester P C A Z))
    (hCarry : ∀ S, Computational.Witness pkePartyPort pkeRealNetPort
        (pkeSourceProfile E pkeRealNetPort) (pkeTargetProfile _ _)
        (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol (dummyAdversary 2 _ _) S →
      ∀ A, p.Eligible control A → ∀ C Z, p.Tests party control A C Z →
      (pkeTargetProfile _ _).Tests pkePartyPort pkeRealNetPort S C
        (Computational.innerTester P C A Z) →
      t.Tests party control (compSim (hybridSim S) A) C Z) :
    Computational.EmulatesOn party control p t
      (compose P (pkeProtocol E)) (compose P (fpke E.validMsg E.dummy).toProtocol) :=
  Computational.oneChild_of_emulates P (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol
    party control pkePartyPort pkeRealNetPort p t
    (pkeSourceProfile E pkeRealNetPort) (pkeTargetProfile _ _)
    (emulatesOn_pkeProtocol_admissibleTesters hPPT hLeak hCorr hCCA pkeRealNetPort)
    ⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort, trivial⟩ hSim hAbs hCarry

end CslibFrontierTests.Crypto.UCPKERealize
