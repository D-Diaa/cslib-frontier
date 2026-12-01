/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Replay
-- Reads private `corePartyStep`, `pkePending0Equiv`, `pkeReady0Equiv`, and the unexposed
-- `encPKEPending0` and `encPKEReady0` bodies from `Replay`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Replay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# UC Public-Key Encryption: Core Single-Step Handler and PPT Certificate

This module factors out the executable single-step handler `coreExecStep` shared by both phases of
the saved-coin 1CCA hybrid reduction in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Adversary` together with its private uniform
strict oracle-PPT certificate. Length invariants, additive state growth, and semantic agreement live
in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreBound`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.coreTriggerNoSplit`, `Cslib.Crypto.Protocols.UC.coreInject`,
  `Cslib.Crypto.Protocols.UC.coreExecStep`: trigger detector, challenge injection, and shared
  single-step executable handler.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Named encodings -/

private def encPKEChan : pkeExecWire.Channel ↪ List Bool := encSum encUnit encUnit

private def encPKEReq : pkeExecWire.Channel × List Bool ↪ List Bool := encPair encPKEChan encBits

private def encCoreTrigIn :
    List Bool × (pkeExecWire.Channel × List Bool) × CorePKEState ↪ List Bool :=
  encPair encBits (encPair encPKEReq encCorePKEState)

private def encCoreStepCall :
    (ℕ × List Bool × Bool) × (pkeExecWire.Channel × List Bool) × CorePKEState ↪ List Bool :=
  encPair (encPair encUnary (encPair encBits encBool)) (encPair encPKEReq encCorePKEState)

/-! ### Trigger predicates, challenge injection, and shared executable handler -/

private def pkeAckWord : List Bool := pkeRealNetPort.reply (.inr ())

private def pkeEmptyPartyWord : List Bool := pkePartyPort.reply none

private def pkeEmptyNetPartyWord : List Bool := pkeRealNetPort.reply (.inl none)

private def isDeliverReq (b : Bool) (req : pkeExecWire.Channel × List Bool) : Bool :=
  match req.1 with
  | .inl () => false
  | .inr () => match pkeRealNetPort.queryDecoder.decode req.2 with
    | .inr nq => pkeNetQEquiv nq == b
    | .inl _ => false

/-- Return `some m` when `req` is `.deliver1` on a pending honest-key encryption (ignoring
`encCount`). -/
def coreTriggerNoSplit (pk : List Bool) (req : pkeExecWire.Channel × List Bool)
    (s : CorePKEState) : Option (List Bool) :=
  if isDeliverReq true req then
    match s.pending1 with
    | some (pk', m) => if s.keyInstalled && (pk == pk') then some m else none
    | none => none
  else none

private def coreTrigger (pk : List Bool) (split : ℕ) (req : pkeExecWire.Channel × List Bool)
    (s : CorePKEState) : Option (List Bool) :=
  if s.encCount == split then coreTriggerNoSplit pk req s else none

/-- Inject challenge ciphertext `ct` for plaintext `m` at a trigger `.deliver1` step. -/
@[expose] def coreInject (_req : pkeExecWire.Channel × List Bool) (s : CorePKEState)
    (m ct : List Bool) : List Bool × CorePKEState :=
  (pkeRealNetPort.reply (.inr ()), { s with
    pending1 := none, ready1 := some (.ciphertext ct)
    table := insertTableIfAbsent s.table ct m, encCount := s.encCount + 1 })

private def corePartyWordStep (E : WordPKEScheme) (C : Finset (Fin 2)) (κ : ℕ)
    (req : pkeExecWire.Channel × List Bool) (s : CorePKEState) : List Bool × CorePKEState :=
  match req.1 with
  | .inl () =>
    let q := pkePartyPort.queryDecoder.decode req.2
    if q.1 ∈ C then (pkeEmptyPartyWord, s)
    else let res := corePartyStep (E.validMsg κ) q.1 q.2 s; (pkePartyPort.reply res.1, res.2)
  | .inr () => match pkeRealNetPort.queryDecoder.decode req.2 with
    | .inl q =>
      if q.1 ∈ C then
        let res := corePartyStep (E.validMsg κ) q.1 q.2 s
        (pkeRealNetPort.reply (.inl res.1), res.2)
      else (pkeEmptyNetPartyWord, s)
    | .inr _ => (pkeAckWord, s)

private noncomputable def coreDeliver0 (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk : List Bool)
    (s : CorePKEState) : WordOracleComp Unit (List Bool × CorePKEState) :=
  match s.pending0 with
  | none => pure (pkeAckWord, s)
  | some .keyGen => pure (pkeAckWord,
      { s with keyInstalled := true, pending0 := none, ready0 := some (.publicKey pk) })
  | some (.decrypt c) =>
    if (s.table.lookup c).isSome then
      pure (pkeAckWord, { s with pending0 := none, ready0 := some (.decryptTable c) })
    else if s.keyInstalled then
      (fun w => (pkeAckWord, { s with
        pending0 := none
        ready0 := some (.plaintext ((Decoder.option Decoder.bits).decode w)) })) <$>
        (List.take (decBound κ c) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), c))
    else pure (pkeAckWord, { s with pending0 := none, ready0 := some (.plaintext none) })

private noncomputable def coreDeliver1 (E : WordPKEScheme) (κ : ℕ) (pk : List Bool)
    (useDummy : Bool) (s : CorePKEState) : WordOracleComp Unit (List Bool × CorePKEState) :=
  match s.pending1 with
  | none => pure (pkeAckWord, s)
  | some (pk', m) =>
    if s.keyInstalled && (pk == pk') then
      (fun c => (pkeAckWord, { s with
        pending1 := none, ready1 := some (.ciphertext c)
        table := insertTableIfAbsent s.table c m, encCount := s.encCount + 1 })) <$>
        ProbOracleComp.sample (E.encrypt κ pk' (if useDummy then E.dummy κ m else m))
    else
      (fun c => (pkeAckWord, { s with pending1 := none, ready1 := some (.ciphertext c) })) <$>
        ProbOracleComp.sample (E.encrypt κ pk' m)

/-- Shared executable non-trigger step handler over the single-channel 1CCA decryption oracle. -/
noncomputable def coreExecStep (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (pk : List Bool) (useDummy : Bool)
    (req : pkeExecWire.Channel × List Bool) (s : CorePKEState) :
    WordOracleComp Unit (List Bool × CorePKEState) :=
  if isDeliverReq false req then coreDeliver0 decBound κ pk s
  else if isDeliverReq true req then coreDeliver1 E κ pk useDummy s
  else pure (corePartyWordStep E C κ req s)

private theorem coreTrigger_eq (pk : List Bool) (split : ℕ) (req : pkeExecWire.Channel × List Bool)
    (s : CorePKEState) :
    coreTrigger pk split req s =
      if s.encCount == split then coreTriggerNoSplit pk req s else none := by
  unfold coreTrigger; rfl

private theorem pending1_of_coreTriggerNoSplit_eq_some {pk : List Bool}
    {req : pkeExecWire.Channel × List Bool} {s : CorePKEState} {m : List Bool}
    (h : coreTriggerNoSplit pk req s = some m) :
    s.pending1 = some (pk, m) ∧ s.keyInstalled = true := by
  unfold coreTriggerNoSplit at h; split_ifs at h
  rcases hp : s.pending1 with _ | ⟨pk', m'⟩
  · simp [hp] at h
  · rw [hp] at h; dsimp only at h; split_ifs at h with hhon
    cases h; obtain ⟨hki, hpk⟩ := Bool.and_eq_true_iff.mp hhon
    exact ⟨by rw [eq_of_beq hpk], hki⟩

private theorem coreTriggerNoSplit_eq_of_channel (pk : List Bool) (ch : pkeExecWire.Channel)
    (w : List Bool) (s : CorePKEState) :
    coreTriggerNoSplit pk (ch, w) s =
      match (ch : Unit ⊕ Unit) with
      | .inl () => none
      | .inr () => match pkeRealNetPort.queryDecoder.decode w with
        | .inr .deliver1 => match s.pending1 with
          | some (pk', m) => if s.keyInstalled && (pk == pk') then some m else none
          | none => none
        | _ => none := by
  rcases ch with ⟨⟩ | ⟨⟩
  · unfold coreTriggerNoSplit isDeliverReq; rfl
  · unfold coreTriggerNoSplit isDeliverReq
    cases pkeRealNetPort.queryDecoder.decode w with
    | inl _ => rfl
    | inr nq => cases nq <;> rfl

/-! ### Polynomial-time certificates -/

private abbrev encPKEInSum :
    Unit ⊕ (List Bool × List Bool) ⊕ List Bool ⊕ Unit ↪ List Bool :=
  encSum encUnit (encSum (encPair encBits encBits) (encSum encBits encUnit))
private abbrev encPKEOutSum : List Bool ⊕ List Bool ⊕ Option (List Bool) ↪ List Bool :=
  encSum encBits (encSum encBits (encOption encBits))

private def pkeInToSum : PKEInput → Unit ⊕ (List Bool × List Bool) ⊕ List Bool ⊕ Unit
  | .keyGen => .inl () | .encrypt pk m => .inr (.inl (pk, m))
  | .decrypt c => .inr (.inr (.inl c)) | .poll => .inr (.inr (.inr ()))

private def pkeOutOfSum : List Bool ⊕ List Bool ⊕ Option (List Bool) → PKEOutput
  | .inl pk => .publicKey pk | .inr (.inl c) => .ciphertext c | .inr (.inr m?) => .plaintext m?

private theorem computable_pkeCiphertext :
    ComputableInPolyTime PKEOutput.ciphertext encBits pkeInputPort.reply :=
  (ComputableInPolyTime.of_eq (f := pkeOutOfSum) (encIn := encPKEOutSum)
    (encOut := pkeInputPort.reply) fun x => by rcases x with _ | _ | _ <;> rfl).comp
    ((ComputableInPolyTime.sumInr encBits _).comp
      (ComputableInPolyTime.sumInl encBits (encOption encBits)))

private theorem computable_pkeInputCases {γ β : Type} {enc : γ ↪ List Bool}
    {encOut : β ↪ List Bool} {inp : γ → PKEInput}
    (hinp : ComputableInPolyTime inp enc pkeInputPort.query)
    {fKG : γ → β} {fEnc : γ → List Bool × List Bool → β}
    {fDec : γ → List Bool → β} {fPoll : γ → β}
    (hKG : ComputableInPolyTime fKG enc encOut)
    (hEnc : ComputableInPolyTime (fun p : γ × List Bool × List Bool => fEnc p.1 p.2)
      (encPair enc (encPair encBits encBits)) encOut)
    (hDec : ComputableInPolyTime (fun p : γ × List Bool => fDec p.1 p.2)
      (encPair enc encBits) encOut)
    (hPoll : ComputableInPolyTime fPoll enc encOut) :
    ComputableInPolyTime (fun a => match inp a with
      | .keyGen => fKG a
      | .encrypt pk m => fEnc a (pk, m)
      | .decrypt c => fDec a c
      | .poll => fPoll a) enc encOut := by
  let B := (List Bool × List Bool) ⊕ (List Bool ⊕ Unit)
  let C := List Bool ⊕ Unit
  let eB : B ↪ List Bool := encSum (encPair encBits encBits) (encSum encBits encUnit)
  let eC : C ↪ List Bool := encSum encBits encUnit
  have hInSum : ComputableInPolyTime pkeInToSum pkeInputPort.query encPKEInSum :=
    ComputableInPolyTime.of_eq fun x => by cases x <;> rfl
  have hf2 : ComputableInPolyTime (fun x : (γ × B) × List Bool × List Bool => x.1.1)
      (encPair (encPair enc eB) (encPair encBits encBits)) enc :=
    (ComputableInPolyTime.fst enc eB).comp
      (ComputableInPolyTime.fst (encPair enc eB) (encPair encBits encBits))
  have hf3Dec : ComputableInPolyTime (fun x : ((γ × B) × C) × List Bool => x.1.1.1)
      (encPair (encPair (encPair enc eB) eC) encBits) enc :=
    (ComputableInPolyTime.fst enc eB).comp ((ComputableInPolyTime.fst (encPair enc eB) eC).comp
      (ComputableInPolyTime.fst (encPair (encPair enc eB) eC) encBits))
  have hf3Poll : ComputableInPolyTime (fun x : ((γ × B) × C) × Unit => x.1.1.1)
      (encPair (encPair (encPair enc eB) eC) encUnit) enc :=
    (ComputableInPolyTime.fst enc eB).comp ((ComputableInPolyTime.fst (encPair enc eB) eC).comp
      (ComputableInPolyTime.fst (encPair (encPair enc eB) eC) encUnit))
  have hsubC := ComputableInPolyTime.sumElimWithInput
    (left := fun (p : (γ × B) × C) (c : List Bool) => fDec p.1.1 c)
    (right := fun (p : (γ × B) × C) (_ : Unit) => fPoll p.1.1)
    (ComputableInPolyTime.snd (encPair enc eB) eC)
    ((hDec.comp (hf3Dec.prod (ComputableInPolyTime.snd _ encBits))).of_enc_eq fun _ => rfl)
    ((hPoll.comp hf3Poll).of_enc_eq fun _ => rfl)
  have hsubB := ComputableInPolyTime.sumElimWithInput
    (left := fun (p : γ × B) (pm : List Bool × List Bool) => fEnc p.1 pm)
    (right := fun (p : γ × B) (c : C) => Sum.elim (fDec p.1) (fun _ => fPoll p.1) c)
    (ComputableInPolyTime.snd enc eB)
    ((hEnc.comp (hf2.prod (ComputableInPolyTime.snd _ (encPair encBits encBits)))).of_enc_eq
      fun _ => rfl)
    (hsubC.of_enc_eq fun _ => rfl)
  have hsub := ComputableInPolyTime.sumElimWithInput
    (left := fun (a : γ) (_ : Unit) => fKG a)
    (right := fun (a : γ) (b : B) => Sum.elim (fEnc a) (Sum.elim (fDec a) (fun _ => fPoll a)) b)
    (hInSum.comp hinp)
    ((hKG.comp (ComputableInPolyTime.fst enc encUnit)).of_enc_eq fun _ => rfl)
    (hsubB.of_enc_eq fun _ => rfl)
  exact hsub.of_enc_eq fun a => by
    cases h : inp a <;> simp only [h, pkeInToSum, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

private theorem computable_tableLookup {γ : Type} {enc : γ ↪ List Bool}
    {key : γ → List Bool} {tbl : γ → List (List Bool × List Bool)}
    (hk : ComputableInPolyTime key enc encBits) (ht : ComputableInPolyTime tbl enc encPKETable) :
    ComputableInPolyTime (fun a => (tbl a).lookup (key a)) enc (encOption encBits) := by
  have hfind : ComputableInPolyTime (fun a => (tbl a).find? fun e => key a == e.1) enc
      (encOption (encPair encBits encBits)) :=
    ComputableInPolyTime.findWithInput ht
      (ComputableInPolyTime.beq (hk.comp (by fun_prop)) (by fun_prop))
  refine (ComputableInPolyTime.optionElimWithInput (body := fun _ e => some e.2) hfind
    (.const none) (((ComputableInPolyTime.optionSome encBits).comp
      (by fun_prop : ComputableInPolyTime (fun p : γ × List Bool × List Bool => p.2.2)
        (encPair enc (encPair encBits encBits)) encBits)).of_enc_eq fun _ => rfl)).of_enc_eq
      fun a => ?_
  rw [List.lookup_eq_map_find?]
  cases (tbl a).find? (fun e => key a == e.1) <;> rfl

private theorem computable_insertTable {γ : Type} {enc : γ ↪ List Bool}
    {tbl : γ → List (List Bool × List Bool)} {k v : γ → List Bool}
    (ht : ComputableInPolyTime tbl enc encPKETable)
    (hk : ComputableInPolyTime k enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a => insertTableIfAbsent (tbl a) (k a) (v a)) enc encPKETable :=
  ComputableInPolyTime.ite' (ComputableInPolyTime.optionIsSome (computable_tableLookup hk ht))
    ht (ComputableInPolyTime.cons' (hk.prod hv) ht)

private theorem pkeChan_eq (ch : pkeExecWire.Channel) : ch = Sum.inl () ∨ ch = Sum.inr () := by
  rcases ch with u | u
  · left; rcases (u : Unit) with ⟨⟩; rfl
  · right; rcases (u : Unit) with ⟨⟩; rfl

private theorem computable_isDeliverReq (b : Bool) :
    ComputableInPolyTime (isDeliverReq b) encPKEReq encBool := by
  have hdec := pkeRealNetPort.queryDecoder.computableInPolyTime.comp
    (ComputableInPolyTime.snd encPKEChan encBits)
  have hnet : ComputableInPolyTime (pkeNetQEquiv : PKENetQ → Bool) pkeNetPort.query encBool :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have htest : ComputableInPolyTime (fun q : RoutedNetQ 2 PKEInput PKENetQ =>
      match q with | .inl _ => false | .inr nq => (pkeNetQEquiv nq == b))
      pkeRealNetPort.query encBool :=
    (ComputableInPolyTime.sumElim (.const false)
      (ComputableInPolyTime.beq hnet (.const b))).of_enc_eq fun q => by
        rcases q with _ | (_ | _) <;> rfl
  exact (ComputableInPolyTime.sumElimWithInput
    (left := fun _ _ => false)
    (right := fun r _ => match pkeRealNetPort.queryDecoder.decode r.2 with
      | .inl _ => false | .inr nq => pkeNetQEquiv nq == b)
    (ComputableInPolyTime.fst encPKEChan encBits) (.const false)
    ((htest.comp (hdec.comp (ComputableInPolyTime.fst encPKEReq encUnit))).of_enc_eq
      fun _ => rfl)).of_enc_eq fun ⟨ch, w⟩ => by
        rcases pkeChan_eq ch with rfl | rfl
        · rfl
        · dsimp only [isDeliverReq]; cases pkeRealNetPort.queryDecoder.decode w <;> rfl

private theorem computable_coreTriggerNoSplit :
    ComputableInPolyTime (fun p => coreTriggerNoSplit p.1 p.2.1 p.2.2)
      encCoreTrigIn (encOption encBits) := by
  have hpk : ComputableInPolyTime (fun p : _ × _ × _ => p.1) encCoreTrigIn encBits := by fun_prop
  have hreq : ComputableInPolyTime (fun p : _ × _ × _ => p.2.1) encCoreTrigIn encPKEReq := by
    fun_prop
  have hs : ComputableInPolyTime (fun p : _ × _ × _ => p.2.2) encCoreTrigIn encCorePKEState := by
    fun_prop
  have hbranch := ComputableInPolyTime.optionElimWithInput
    (body := fun p (pm : List Bool × List Bool) =>
      if p.2.2.keyInstalled && (p.1 == pm.1) then some pm.2 else none)
    (encCorePKEState_pending1_polyTime hs) (.const none)
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_and'
        ((encCorePKEState_keyInstalled_polyTime hs).comp (by fun_prop))
        (ComputableInPolyTime.beq (hpk.comp (by fun_prop)) (by fun_prop)))
      (((ComputableInPolyTime.optionSome encBits).comp
        (by fun_prop : ComputableInPolyTime (fun p : _ × List Bool × List Bool => p.2.2)
          (encPair encCoreTrigIn (encPair encBits encBits)) encBits)).of_enc_eq fun _ => rfl)
      (.const none))
  exact (ComputableInPolyTime.ite' ((computable_isDeliverReq true).comp hreq) hbranch
    (.const none)).of_enc_eq fun ⟨pk, req, s⟩ => by
      unfold coreTriggerNoSplit
      cases hd : isDeliverReq true req with
      | false => simp [hd]
      | true => rcases hp : s.pending1 with _ | pm <;> simp [hd]

private theorem computable_corePartyStep {E : WordPKEScheme} (hLeak : E.LeakagePPT) :
    ComputableInPolyTime
      (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState =>
        corePartyStep (E.validMsg p.1.1) p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary pkePartyPort.query) encCorePKEState)
      (encPair pkePartyPort.reply encCorePKEState) := by
  let encA := encPair (encPair encUnary pkePartyPort.query) encCorePKEState
  have hκ : ComputableInPolyTime (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState => p.1.1)
      encA encUnary := by fun_prop
  have hi : ComputableInPolyTime (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState => p.1.2.1)
      encA (encFinEnum (Fin 2)) := by fun_prop
  have hx : ComputableInPolyTime (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState => p.1.2.2)
      encA pkeInputPort.query := by fun_prop
  have hs : ComputableInPolyTime (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState => p.2)
      encA encCorePKEState := by fun_prop
  have hOutOf : ComputableInPolyTime pkeOutOfSum encPKEOutSum pkeInputPort.reply :=
    ComputableInPolyTime.of_eq fun x => by rcases x with _ | _ | _ <;> rfl
  have hSomeOut := ComputableInPolyTime.optionSome pkeInputPort.reply
  have hP0Of : ComputableInPolyTime pkePending0Equiv.symm (encSum encUnit encBits)
      encPKEPending0 := ComputableInPolyTime.of_eq fun _ => by simp [encPKEPending0]
  have hR0To : ComputableInPolyTime pkeReady0Equiv encPKEReady0 encPKEOutSum :=
    ComputableInPolyTime.of_eq fun _ => rfl
  let poll0 : CorePKEState → Option PKEOutput := fun s =>
    match s.ready0 with
    | none => none
    | some (.publicKey pk) => some (.publicKey pk)
    | some (.decryptTable c) => some (.plaintext (s.table.lookup c))
    | some (.plaintext m?) => some (.plaintext m?)
  have hPoll0 : ComputableInPolyTime poll0 encCorePKEState pkePartyPort.reply := by
    let eSR := encPair encCorePKEState encPKEReady0
    let eMid := encSum encBits (encOption encBits)
    have hR := ComputableInPolyTime.sumElimWithInput
      (left := fun (x : (CorePKEState × PKEReady0) × (List Bool ⊕ Option (List Bool))) c =>
        some (pkeOutOfSum (.inr (.inr (x.1.1.table.lookup c)))))
      (right := fun _ m? => some (pkeOutOfSum (.inr (.inr m?))))
      (ComputableInPolyTime.snd eSR eMid)
      (hSomeOut.comp (hOutOf.comp ((ComputableInPolyTime.sumInr encBits eMid).comp
        ((ComputableInPolyTime.sumInr encBits (encOption encBits)).comp
          (computable_tableLookup (ComputableInPolyTime.snd _ encBits)
            (encCorePKEState_table_polyTime (by fun_prop)))))))
      (hSomeOut.comp (hOutOf.comp ((ComputableInPolyTime.sumInr encBits eMid).comp
        ((ComputableInPolyTime.sumInr encBits (encOption encBits)).comp
          (ComputableInPolyTime.snd _ (encOption encBits))))))
    have hbody := ComputableInPolyTime.sumElimWithInput
      (left := fun _ pk => some (pkeOutOfSum (.inl pk)))
      (right := fun sr u => Sum.elim
        (fun c => some (pkeOutOfSum (.inr (.inr (sr.1.table.lookup c)))))
        (fun m? => some (pkeOutOfSum (.inr (.inr m?)))) u)
      (hR0To.comp (ComputableInPolyTime.snd encCorePKEState encPKEReady0))
      ((hSomeOut.comp (hOutOf.comp ((ComputableInPolyTime.sumInl encBits eMid).comp
        (ComputableInPolyTime.snd eSR encBits)))).of_enc_eq fun _ => rfl) hR
    exact (ComputableInPolyTime.optionElimWithInput
      (body := fun s r => Sum.elim (fun pk => some (pkeOutOfSum (.inl pk)))
        (fun u => Sum.elim (fun c => some (pkeOutOfSum (.inr (.inr (s.table.lookup c)))))
          (fun m? => some (pkeOutOfSum (.inr (.inr m?)))) u) (pkeReady0Equiv r))
      (encCorePKEState_ready0_polyTime (ComputableInPolyTime.id' (encIn := encCorePKEState)))
      (.const none) hbody).of_enc_eq fun s => by
        rcases hr : s.ready0 with _ | (_ | _ | _) <;>
          simp only [poll0, hr, Option.elim_none, Option.elim_some, pkeReady0Equiv,
            Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, pkeOutOfSum] <;> rfl
  have hki := encCorePKEState_keyInstalled_polyTime hs
  have hp0 := encCorePKEState_pending0_polyTime hs
  have hr0 := encCorePKEState_ready0_polyTime hs
  have hp1 := encCorePKEState_pending1_polyTime hs
  have hr1 := encCorePKEState_ready1_polyTime hs
  have hcnt := encCorePKEState_encCount_polyTime hs
  have htbl := encCorePKEState_table_polyTime hs
  have hp0None := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome hp0)
  have hP0KG := encCorePKEState_mk_polyTime hki
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hki) hp0None)
      (.const (some PKEPending0.keyGen)) hp0) hr0 hp1 hr1 hcnt htbl
  let eOut := encPair pkePartyPort.reply encCorePKEState
  have hnoop : ComputableInPolyTime (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState =>
      ((none : Option PKEOutput), p.2)) encA eOut := (ComputableInPolyTime.const none).prod hs
  have hParty0 : ComputableInPolyTime (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState =>
      corePartyStep (E.validMsg p.1.1) 0 p.1.2.2 p.2) encA eOut := by
    have hfDec := ComputableInPolyTime.fst encA encBits
    have hdecB : ComputableInPolyTime
        (fun x : ((ℕ × Fin 2 × PKEInput) × CorePKEState) × List Bool =>
          ((none : Option PKEOutput),
            { x.1.2 with
              pending0 := if x.1.2.keyInstalled && !x.1.2.pending0.isSome
                then some (.decrypt x.2) else x.1.2.pending0 }))
        (encPair encA encBits) eOut :=
      ((ComputableInPolyTime.const (encOut := pkePartyPort.reply) (none : Option PKEOutput)).prod
        (encCorePKEState_mk_polyTime (hki.comp hfDec)
          (ComputableInPolyTime.ite' ((ComputableInPolyTime.bool_and' hki hp0None).comp hfDec)
            ((ComputableInPolyTime.optionSome encPKEPending0).comp
              (hP0Of.comp ((ComputableInPolyTime.sumInr encUnit encBits).comp
                (ComputableInPolyTime.snd encA encBits))))
            (hp0.comp hfDec))
          (hr0.comp hfDec) (hp1.comp hfDec) (hr1.comp hfDec) (hcnt.comp hfDec)
          (htbl.comp hfDec))).of_enc_eq fun _ => rfl
    exact (computable_pkeInputCases (encOut := eOut)
      (fEnc := fun p _ => ((none : Option PKEOutput), p.2))
      (fDec := fun p c => ((none : Option PKEOutput),
        { p.2 with
          pending0 := if p.2.keyInstalled && !p.2.pending0.isSome
            then some (.decrypt c) else p.2.pending0 }))
      hx
      ((ComputableInPolyTime.const (encOut := pkePartyPort.reply)
        (none : Option PKEOutput)).prod hP0KG)
      ((hnoop.comp (ComputableInPolyTime.fst encA (encPair encBits encBits))).of_enc_eq
        fun _ => rfl)
      hdecB ((hPoll0.comp hs).prod hs)).of_enc_eq fun ⟨⟨_, _, x⟩, s⟩ => by
        cases x with
        | keyGen | decrypt _ =>
          rcases s with ⟨ki, p0, _, _, _, _, _⟩; cases ki <;> cases p0 <;> rfl
        | encrypt _ _ => simp only [corePartyStep, ↓reduceIte]
        | poll => rcases hr : s.ready0 with _ | (_ | _ | _) <;>
            simp only [corePartyStep, poll0, hr, ↓reduceIte, Function.comp_apply]
  have hParty1 : ComputableInPolyTime (fun p : (ℕ × Fin 2 × PKEInput) × CorePKEState =>
      corePartyStep (E.validMsg p.1.1) 1 p.1.2.2 p.2) encA eOut := by
    have hfEnc := ComputableInPolyTime.fst encA (encPair encBits encBits)
    have hp1None := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome hp1)
    have hval := hLeak.validMsg.comp ((hκ.comp hfEnc).prod
      ((ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encA (encPair encBits encBits))))
    have hencB : ComputableInPolyTime
        (fun x : ((ℕ × Fin 2 × PKEInput) × CorePKEState) × List Bool × List Bool =>
          ((none : Option PKEOutput),
            { x.1.2 with
              pending1 := if !x.1.2.pending1.isSome && E.validMsg x.1.1.1 x.2.2
                then some x.2 else x.1.2.pending1 }))
        (encPair encA (encPair encBits encBits)) eOut :=
      ((ComputableInPolyTime.const (encOut := pkePartyPort.reply) (none : Option PKEOutput)).prod
        (encCorePKEState_mk_polyTime (hki.comp hfEnc) (hp0.comp hfEnc) (hr0.comp hfEnc)
          (ComputableInPolyTime.ite' (ComputableInPolyTime.bool_and' (hp1None.comp hfEnc) hval)
            ((ComputableInPolyTime.optionSome (encPair encBits encBits)).comp
              (ComputableInPolyTime.snd encA (encPair encBits encBits)))
            (hp1.comp hfEnc))
          (hr1.comp hfEnc) (hcnt.comp hfEnc) (htbl.comp hfEnc))).of_enc_eq fun _ => rfl
    exact (computable_pkeInputCases
      (fEnc := fun p pm => ((none : Option PKEOutput),
        { p.2 with
          pending1 := if !p.2.pending1.isSome && E.validMsg p.1.1 pm.2
            then some pm else p.2.pending1 }))
      (fDec := fun p _ => ((none : Option PKEOutput), p.2))
      hx hnoop hencB
      ((hnoop.comp (ComputableInPolyTime.fst encA encBits)).of_enc_eq fun _ => rfl)
      (hr1.prod hs)).of_enc_eq fun ⟨⟨κ, _, x⟩, s⟩ => by
        cases x with
        | encrypt _ m =>
          rcases s with ⟨_, _, _, p1, _, _, _⟩
          cases p1 <;> cases hvm : E.validMsg κ m <;>
            simp [corePartyStep, hvm]
        | keyGen | decrypt _ | poll =>
          simp only [corePartyStep, one_ne_zero, ↓reduceIte]
  exact ComputableInPolyTime.finite_cases (tagEncoding := encFinEnum (Fin 2))
    (branch := fun j (p : (ℕ × Fin 2 × PKEInput) × CorePKEState) =>
      corePartyStep (E.validMsg p.1.1) j p.1.2.2 p.2) hi fun j => by
    fin_cases j
    · exact hParty0
    · exact hParty1

private theorem computable_corePartyWordStep {E : WordPKEScheme} (hLeak : E.LeakagePPT)
    (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun p : ℕ × (pkeExecWire.Channel × List Bool) × CorePKEState =>
        corePartyWordStep E C p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encPKEReq encCorePKEState))
      (encPair encBits encCorePKEState) := by
  let encA := encPair encUnary (encPair encPKEReq encCorePKEState)
  have hκ : ComputableInPolyTime (fun p : _ × _ × _ => p.1) encA encUnary := by fun_prop
  have hw : ComputableInPolyTime (fun p : ℕ × (pkeExecWire.Channel × List Bool) × CorePKEState =>
      p.2.1.2) encA encBits := by fun_prop
  have hs : ComputableInPolyTime (fun p : _ × _ × _ => p.2.2) encA encCorePKEState := by fun_prop
  have hInC : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2))
      encBool := ComputableInPolyTime.of_finite _
  have hqL := pkePartyPort.queryDecoder.computableInPolyTime.comp hw
  have hstepL := (computable_corePartyStep hLeak).comp ((hκ.prod hqL).prod hs)
  have hL := ComputableInPolyTime.ite'
    (hInC.comp ((ComputableInPolyTime.fst (encFinEnum (Fin 2)) pkeInputPort.query).comp hqL))
    ((ComputableInPolyTime.const pkeEmptyPartyWord).prod hs)
    (((ComputableInPolyTime.fst pkePartyPort.reply encCorePKEState).comp hstepL).encoding_comp.prod
      ((ComputableInPolyTime.snd pkePartyPort.reply encCorePKEState).comp hstepL))
  have hqR := pkeRealNetPort.queryDecoder.computableInPolyTime.comp hw
  have hstepR := (computable_corePartyStep hLeak).comp
    (((hκ.comp (ComputableInPolyTime.fst encA pkePartyPort.query)).prod
      (ComputableInPolyTime.snd encA pkePartyPort.query)).prod
      (hs.comp (ComputableInPolyTime.fst encA pkePartyPort.query)))
  have hRinl := ComputableInPolyTime.ite'
    (hInC.comp ((ComputableInPolyTime.fst (encFinEnum (Fin 2)) pkeInputPort.query).comp
      (ComputableInPolyTime.snd encA pkePartyPort.query)))
    (((ComputableInPolyTime.sumInl pkePartyPort.reply pkeNetPort.reply).comp
      ((ComputableInPolyTime.fst pkePartyPort.reply encCorePKEState).comp
        hstepR)).encoding_comp.prod
      ((ComputableInPolyTime.snd pkePartyPort.reply encCorePKEState).comp hstepR))
    ((ComputableInPolyTime.const pkeEmptyNetPartyWord).prod
      (hs.comp (ComputableInPolyTime.fst encA pkePartyPort.query)))
  have hR := ComputableInPolyTime.sumElimWithInput
    (left := fun (a : ℕ × (pkeExecWire.Channel × List Bool) × CorePKEState)
        (q : Fin 2 × PKEInput) =>
      if decide (q.1 ∈ C) then
        let r := corePartyStep (E.validMsg a.1) q.1 q.2 a.2.2
        (pkeRealNetPort.reply (.inl r.1), r.2)
      else (pkeEmptyNetPartyWord, a.2.2))
    (right := fun (a : ℕ × (pkeExecWire.Channel × List Bool) × CorePKEState) (_ : PKENetQ) =>
      (pkeAckWord, a.2.2)) hqR (hRinl.of_enc_eq fun _ => rfl)
    (((ComputableInPolyTime.const pkeAckWord).prod
      (hs.comp (ComputableInPolyTime.fst encA pkeNetPort.query))).of_enc_eq fun _ => rfl)
  refine (ComputableInPolyTime.sumElimWithInput
    (left := fun (a : ℕ × (pkeExecWire.Channel × List Bool) × CorePKEState) (_ : Unit) =>
      let q := pkePartyPort.queryDecoder.decode a.2.1.2
      if decide (q.1 ∈ C) then (pkeEmptyPartyWord, a.2.2)
      else let r := corePartyStep (E.validMsg a.1) q.1 q.2 a.2.2; (pkePartyPort.reply r.1, r.2))
    (right := fun (a : ℕ × (pkeExecWire.Channel × List Bool) × CorePKEState) (_ : Unit) =>
      match pkeRealNetPort.queryDecoder.decode a.2.1.2 with
      | .inl q => if decide (q.1 ∈ C) then
          let r := corePartyStep (E.validMsg a.1) q.1 q.2 a.2.2
          (pkeRealNetPort.reply (.inl r.1), r.2)
        else (pkeEmptyNetPartyWord, a.2.2)
      | .inr _ => (pkeAckWord, a.2.2))
    (by fun_prop : ComputableInPolyTime (fun p : ℕ × (pkeExecWire.Channel × List Bool) ×
      CorePKEState => p.2.1.1) encA encPKEChan)
    ((hL.comp (ComputableInPolyTime.fst encA encUnit)).of_enc_eq fun _ => rfl)
    ((hR.comp (ComputableInPolyTime.fst encA encUnit)).of_enc_eq fun x => by
      cases h : pkeRealNetPort.queryDecoder.decode x.1.2.1.2 <;> simp [h])).of_enc_eq
      fun ⟨κ, ⟨ch, w⟩, s⟩ => ?_
  rcases pkeChan_eq ch with rfl | rfl
  · congr 1; simp only [corePartyWordStep, decide_eq_true_eq]; rfl
  · congr 1; simp only [corePartyWordStep, decide_eq_true_eq]
    cases pkeRealNetPort.queryDecoder.decode w <;> rfl

private theorem isOraclePPTOn_coreExecStep {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (C : Finset (Fin 2)) {decBound : ℕ → List Bool → ℕ}
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary) :
    IsOraclePPTOn encCoreStepCall (encPair encBits encCorePKEState)
      (fun p => coreExecStep E C decBound p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  have hκ : ComputableInPolyTime (fun p : (ℕ × List Bool × Bool) × _ => p.1.1)
      encCoreStepCall encUnary := by fun_prop
  have hpk : ComputableInPolyTime (fun p : (ℕ × List Bool × Bool) × _ => p.1.2.1)
      encCoreStepCall encBits := by fun_prop
  have hdum : ComputableInPolyTime (fun p : (ℕ × List Bool × Bool) × _ => p.1.2.2)
      encCoreStepCall encBool := by fun_prop
  have hreq : ComputableInPolyTime (fun p : _ × (pkeExecWire.Channel × List Bool) × CorePKEState =>
      p.2.1) encCoreStepCall encPKEReq := by fun_prop
  have hs : ComputableInPolyTime (fun p : _ × (pkeExecWire.Channel × List Bool) × CorePKEState =>
      p.2.2) encCoreStepCall encCorePKEState := by fun_prop
  have hR0Of : ComputableInPolyTime pkeReady0Equiv.symm encPKEOutSum encPKEReady0 :=
    ComputableInPolyTime.of_eq fun _ => by simp [encPKEReady0]
  have hP0To : ComputableInPolyTime pkePending0Equiv encPKEPending0 (encSum encUnit encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hki := encCorePKEState_keyInstalled_polyTime hs
  have hp0 := encCorePKEState_pending0_polyTime hs
  have hr0 := encCorePKEState_ready0_polyTime hs
  have hp1 := encCorePKEState_pending1_polyTime hs
  have hr1 := encCorePKEState_ready1_polyTime hs
  have hcnt := encCorePKEState_encCount_polyTime hs
  have htbl := encCorePKEState_table_polyTime hs
  have hSomeR0 := ComputableInPolyTime.optionSome encPKEReady0
  have hSomeOut := ComputableInPolyTime.optionSome pkeInputPort.reply
  have hfB := ComputableInPolyTime.fst encCoreStepCall encBits
  have hsB := ComputableInPolyTime.snd encCoreStepCall encBits
  have hDel0 : IsOraclePPTOn encCoreStepCall (encPair encBits encCorePKEState)
      (fun p => coreDeliver0 decBound p.1.1 p.1.2.1 p.2.2) := by
    have hIsKG : ComputableInPolyTime (fun p : (ℕ × List Bool × Bool) ×
        (pkeExecWire.Channel × List Bool) × CorePKEState =>
        p.2.2.pending0.elim false fun b =>
          Sum.elim (fun _ => true) (fun _ => false) (pkePending0Equiv b))
        encCoreStepCall encBool :=
      ComputableInPolyTime.optionElimWithInput hp0 (.const false)
        (((ComputableInPolyTime.sumElim (.const true) (.const false)).comp
          (hP0To.comp (ComputableInPolyTime.snd encCoreStepCall encPKEPending0))).of_enc_eq
          fun _ => rfl)
    have hGetC : ComputableInPolyTime (fun p : (ℕ × List Bool × Bool) ×
        (pkeExecWire.Channel × List Bool) × CorePKEState =>
        p.2.2.pending0.elim ([] : List Bool) fun b =>
          Sum.elim (fun _ => []) id (pkePending0Equiv b))
        encCoreStepCall encBits :=
      ComputableInPolyTime.optionElimWithInput hp0 (.const ([] : List Bool))
        (((ComputableInPolyTime.sumElim (.const []) ComputableInPolyTime.id').comp
          (hP0To.comp (ComputableInPolyTime.snd encCoreStepCall encPKEPending0))).of_enc_eq
          fun _ => rfl)
    have hIsDec := ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hp0)
      (ComputableInPolyTime.bool_not.comp hIsKG)
    have hHit := ComputableInPolyTime.optionIsSome (computable_tableLookup hGetC htbl)
    have hAck : ComputableInPolyTime (fun _ : (ℕ × List Bool × Bool) ×
        (pkeExecWire.Channel × List Bool) × CorePKEState => pkeAckWord) encCoreStepCall encBits :=
      .const pkeAckWord
    have hKGRes := hAck.prod (encCorePKEState_mk_polyTime (.const true) (.const none)
      (hSomeR0.comp (hR0Of.comp ((ComputableInPolyTime.sumInl encBits _).comp hpk)))
      hp1 hr1 hcnt htbl)
    have hHitRes := hAck.prod (encCorePKEState_mk_polyTime hki (.const none)
      (hSomeR0.comp (hR0Of.comp ((ComputableInPolyTime.sumInr encBits _).comp
        ((ComputableInPolyTime.sumInl encBits _).comp hGetC)))) hp1 hr1 hcnt htbl)
    have hNoKeyRes := hAck.prod (encCorePKEState_mk_polyTime hki (.const none)
      (.const (some (PKEReady0.plaintext none))) hp1 hr1 hcnt htbl)
    have hDecQ : IsOraclePPTOn encCoreStepCall (encPair encBits encCorePKEState)
        (fun p => (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), p.2.2.pending0.elim [] fun b => Sum.elim (fun _ => []) id (pkePending0Equiv b))
            |>.map (List.take (decBound p.1.1 (p.2.2.pending0.elim [] fun b =>
              Sum.elim (fun _ => []) id (pkePending0Equiv b))))).map fun w =>
          (pkeAckWord, { p.2.2 with
            pending0 := none
            ready0 := some (.plaintext ((Decoder.option Decoder.bits).decode w)) })) :=
      (IsOraclePPTOn.query_take () hGetC (hdecB.comp (hκ.prod hGetC))).map_with
        ((hAck.comp hfB).prod (encCorePKEState_mk_polyTime (hki.comp hfB) (.const none)
          (hSomeR0.comp (hR0Of.comp ((ComputableInPolyTime.sumInr encBits _).comp
            ((ComputableInPolyTime.sumInr encBits _).comp
              ((Decoder.option Decoder.bits).computableInPolyTime.comp hsB)))))
          (hp1.comp hfB) (hr1.comp hfB) (hcnt.comp hfB) (htbl.comp hfB)))
    exact (IsOraclePPTOn.cond hIsKG hKGRes.isOraclePPTOn
      (IsOraclePPTOn.cond hIsDec
        (IsOraclePPTOn.cond hHit hHitRes.isOraclePPTOn
          (IsOraclePPTOn.cond hki hDecQ hNoKeyRes.isOraclePPTOn))
        (hAck.prod hs).isOraclePPTOn)).congr
      fun ⟨⟨κ, pk, dum⟩, req, s⟩ _ _ _ => by
        rcases hp : s.pending0 with _ | (_ | c)
        · simp [coreDeliver0, hp]
        · simp [coreDeliver0, hp, pkePending0Equiv, pkeReady0Equiv]
        · simp only [coreDeliver0, hp, Function.comp_apply, Option.isSome_some, Option.elim_some,
            pkePending0Equiv, Equiv.coe_fn_mk, Sum.elim_inr, Bool.not_false, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, id_eq, pkeReady0Equiv, Equiv.coe_fn_symm_mk]
          split_ifs <;> simp [ProbOracleComp.runWith_map]
  have hDel1 : IsOraclePPTOn encCoreStepCall (encPair encBits encCorePKEState)
      (fun p => coreDeliver1 E p.1.1 p.1.2.1 p.1.2.2 p.2.2) := by
    have hHasP1 := ComputableInPolyTime.optionIsSome hp1
    have hPair := ComputableInPolyTime.optionGetDWithInput hp1 (.const (([] : List Bool), []))
    have hpk' := (ComputableInPolyTime.fst encBits encBits).comp hPair
    have hm := (ComputableInPolyTime.snd encBits encBits).comp hPair
    have hHon := ComputableInPolyTime.bool_and' hki (ComputableInPolyTime.beq hpk hpk')
    have hMsg := ComputableInPolyTime.ite' hdum (hLeak.dummy.comp (hκ.prod hm)) hm
    have hAck : ComputableInPolyTime (fun _ : (ℕ × List Bool × Bool) ×
        (pkeExecWire.Channel × List Bool) × CorePKEState => pkeAckWord) encCoreStepCall encBits :=
      .const pkeAckWord
    have hEncH := ((hPPT.encrypt.preprocess (hκ.prod (hpk'.prod hMsg))).isOraclePPTOn
      (Operation := Unit)).map_with
      (output := encPair encBits encCorePKEState)
      (f := fun p c => (pkeAckWord, { p.2.2 with
        pending1 := none, ready1 := some (.ciphertext c)
        table := insertTableIfAbsent p.2.2.table c (p.2.2.pending1.getD ([], [])).2
        encCount := p.2.2.encCount + 1 }))
      ((hAck.comp hfB).prod (encCorePKEState_mk_polyTime
        (hki.comp hfB) (hp0.comp hfB) (hr0.comp hfB) (.const none)
        (hSomeOut.comp (computable_pkeCiphertext.comp hsB))
        (ComputableInPolyTime.unary_succ.comp (hcnt.comp hfB))
        (computable_insertTable (htbl.comp hfB) hsB (hm.comp hfB))))
    have hEncO := ((hPPT.encrypt.preprocess (hκ.prod (hpk'.prod hm))).isOraclePPTOn
      (Operation := Unit)).map_with
      (output := encPair encBits encCorePKEState)
      (f := fun p c => (pkeAckWord, { p.2.2 with
        pending1 := none, ready1 := some (.ciphertext c) }))
      ((hAck.comp hfB).prod (encCorePKEState_mk_polyTime
        (hki.comp hfB) (hp0.comp hfB) (hr0.comp hfB) (.const none)
        (hSomeOut.comp (computable_pkeCiphertext.comp hsB)) (hcnt.comp hfB) (htbl.comp hfB)))
    exact (IsOraclePPTOn.cond hHasP1 (IsOraclePPTOn.cond hHon hEncH hEncO)
      (hAck.prod hs).isOraclePPTOn).congr
      fun ⟨⟨κ, pk, dum⟩, req, s⟩ _ _ _ => by
        rcases hp : s.pending1 with _ | ⟨pk', m⟩
        · simp [coreDeliver1, hp]
        · simp only [coreDeliver1, hp, Function.comp_apply, Option.isSome_some, Option.getD_some,
            ↓reduceIte]
  exact IsOraclePPTOn.cond ((computable_isDeliverReq false).comp hreq) hDel0
    (IsOraclePPTOn.cond ((computable_isDeliverReq true).comp hreq) hDel1
      ((computable_corePartyWordStep hLeak C).comp (hκ.prod (hreq.prod hs))).isOraclePPTOn)

end Cslib.Crypto.Protocols.UC
