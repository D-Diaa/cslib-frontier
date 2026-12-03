/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.AppendOutput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import Mathlib.Tactic.FinCases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputHead

/-!
# Transition lookup for a transcript control pass

The control pass has the current state, a bounded observation from the physical input
cursor, and the guessed work-symbol vector. Its transition request contains only the
description and these local values. In particular it contains neither the input word
nor the work-tape contents accumulated during the run.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open ComputableInO

/-- A request contains the framed description followed by the transition key. -/
public abbrev eLookupRequest : Desc × Key ↪ List Bool := encProd eDesc eKey

/-- The selected action, if a transition matches the local observations. -/
@[expose] public def lookupAction (r : Desc × Key) : Option Act :=
  (r.1.table.find? (·.1 = r.2)).map Prod.snd

/-- The capped input symbol selects the same transition as the original input symbol. -/
public theorem lookupAction_clip (d : Desc) (q : ℕ) (input : Option ℕ)
    (work : List (Option ℕ)) :
    lookupAction (d, ⟨q, input.map (min (descLen d + 1)), work⟩) =
      lookupAction (d, ⟨q, input, work⟩) :=
  congrArg (Option.map Prod.snd) (find?_clip d q work input (descLen d + 1) (Nat.lt_succ_self _))

private theorem lookupAction_inO :
    ComputableInO lookupAction eLookupRequest (encOption eAct)
      (fun r => ((eLookupRequest r).length + 1) ^ 3) (fun r => (eLookupRequest r).length) := by
  have hk := (ComputableInDegree.snd eDesc eKey).inO_one
  have ht := eDesc_table_inO.comp_linear (ComputableInDegree.fst eDesc eKey).inO_one
  have hmap := optionMap_linear (ComputableInDegree.snd eKey eAct)
  refine (hmap.comp_linear (find_inO hk ht)).mono 10 (fun r => ?_) (fun r => ?_)
  all_goals
    dsimp only [Function.comp_apply]
    have hd : (eDesc r.1).length ≤ (eLookupRequest r).length :=
      length_le_encProd_left eDesc eKey r
    have hk : (eKey r.2).length ≤ (eLookupRequest r).length :=
      length_le_encProd_right eDesc eKey r
    have ht := (eDesc_table_length_le r.1).trans hd
    have hn := (table_le r.1).trans hd
    generalize (eLookupRequest r).length = n at *
  · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hn 1)
      (Nat.add_le_add_right ht 1))
      (show (encList (encProd eKey eAct) r.1.table).length +
        (eKey r.2).length + 1 ≤ 2 * (n + 1) by omega)
    have hcube := Nat.le_self_pow (a := n + 1) (n := 3) (by decide)
    nlinarith [hm]
  · omega

/-- If the active state and guessed reads fit the description, the packed request length is
bounded by the description alone. The guess count is limited to the declared tape count. -/
public theorem length_lookupRequest_le (d : Desc) (q : ℕ) (inp : Option ℕ)
    (work : List (Option ℕ))
    (hq : q ≤ descLen d) (hi : inp.getD 0 ≤ descLen d + 1)
    (hn : work.length ≤ d.tapes) (hw : ∀ o ∈ work, o.getD 0 ≤ descLen d + 1) :
    (eLookupRequest (d, ⟨q, inp, work⟩)).length + 1 ≤ 8 * (descLen d + 1) ^ 2 := by
  have hni := length_eSym_le hi
  have hn' := hn.trans (tapes_le d)
  have hc := (length_cells_le hw).trans (Nat.mul_le_mul_right _ hn')
  simp only [eLookupRequest, length_encProd, eKey_apply, encUnary_apply,
    List.length_replicate, descLen] at *
  nlinarith

private def bitSymbolWord : Transducer Bool (Option Bool) where
  q₀ := none
  step
    | none, present => (some present, if present then [true] else [])
    | some present, value => (some present, if present && value then [true] else [])
  final _ := []
  length_step_le := by
    rintro (_ | present) value
    · cases value <;> decide
    · cases present <;> cases value <;> decide
  length_final_le _ := by decide

private theorem bitSymbolWord_run (a : Option Bool) :
    bitSymbolWord.run none (peekWord a) = eSym (a.map eBit) := by
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

/-- Read the input bit at the current cursor and prepare its unary optional-symbol code.
Tape one holds a two-cell observation buffer. Tapes zero and two start blank, and tape
zero receives the key field. -/
public noncomputable def sampleLookupBit :=
  (peekInput.extendTapes (tapeEmb (1 : Fin 3))).seq
    (bitSymbolWord.projectWorkWord true (Function.Embedding.refl (Fin 3)))

/-- Preparing the bit field takes constant time, including on both blank input endmarkers.
The input cursor does not move. -/
public theorem sampleLookupBit_run (x : List Bool) (p : Fin (x.length + 2))
    (saved : List Bool) (hs : saved.length = 2) :
    let symbol := Turing.MultiTapeTM.inputSymbolAt x p
    TransformsWordsAt sampleLookupBit x p.val p.val ![[], saved, []]
      ![eSym (symbol.map eBit), peekWord symbol, []] [] 26 30 := by
  intro symbol
  let ws : Fin 1 → List Bool := fun _ => saved
  let peeked : Fin 1 → List Bool := fun _ => peekWord symbol
  let mid : Fin 3 → List Bool := ![[], peekWord symbol, []]
  have hpeek : TransformsWordsAt peekInput x p.val p.val ws peeked [] 2 2 := by
    refine transformsTapesAt_peekInput.wordsAt (fun _ _ => hs.ge) ?_
    intro q q' v e hq ⟨hpos, hword, hout⟩
    have heq : q = p := Fin.ext hq
    subst q
    subst q'
    refine ⟨rfl, funext fun i => ?_, hout⟩
    rw [Fin.fin_one_eq_zero i]
    simpa [symbol, ws, peeked, List.drop_eq_nil_of_le hs.le] using hword
  have hpeek' : TransformsWordsAt (peekInput.extendTapes (tapeEmb (1 : Fin 3))) x
      p.val p.val ![[], saved, []] mid [] 2 4 := by
    refine hpeek.extendTapes (tapeEmb 1) (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
    · fin_cases i
      rfl
    · fin_cases i
      rfl
    · fin_cases i
      · rfl
      · exact (hi ⟨0, rfl⟩).elim
      · rfl
  have hproject := bitSymbolWord.transformsWordsAt_projectWorkWord true
    (Function.Embedding.refl (Fin 3)) x p.val mid rfl rfl
  dsimp only at hproject
  change TransformsWordsAt _ _ _ _ _
    (Function.update mid 0 (bitSymbolWord.run none (peekWord symbol))) []
    (4 * (peekWord symbol).length + (bitSymbolWord.run none (peekWord symbol)).length + 14)
    (2 * (peekWord symbol).length + 2 * (bitSymbolWord.run none (peekWord symbol)).length + 18)
    at hproject
  rw [bitSymbolWord_run] at hproject
  have hmid : Function.update mid 0 (eSym (symbol.map eBit)) =
      ![eSym (symbol.map eBit), peekWord symbol, []] := by
    funext i
    fin_cases i <;> rfl
  rw [hmid] at hproject
  have hsize : (eSym (symbol.map eBit)).length ≤ 2 := by
    cases symbol with
    | none => decide
    | some a => cases a <;> decide
  have hlen : (peekWord symbol).length = 2 := rfl
  exact (hpeek'.seq hproject).mono (by omega) (by omega)

private def requestTapes (i : Fin 4) : Fin 3 ↪ Fin 6 :=
  threeTapes (Fin.castAdd 2 i) 4 5
    (fun h => by have he := congrArg Fin.val h; have hi := i.isLt; simp at he; omega)
    (fun h => by have he := congrArg Fin.val h; have hi := i.isLt; simp at he; omega)
    (by decide)

private noncomputable abbrev appendRequestFrame (i : Fin 4) :=
  appendWorkField true (requestTapes i)

/-- Construct the lookup word from six work registers. The first four hold the
encoded description, state, input symbol, and read vector. The last two are blank.
The first three fields are framed, and the encoded read vector ends the word. -/
public noncomputable def prepareLookupRequest :=
  (appendRequestFrame 0).seq ((appendRequestFrame 1).seq
    ((appendRequestFrame 2).seq (appendWorkWord (tidyCopy Bool) true (requestTapes 3))))

/-- Separate local fields of a lookup request, a blank marker tape, and the packed prefix. -/
@[expose] public def requestWords (r : Desc × Key) (packed : List Bool) : Fin 6 → List Bool :=
  ![eDesc r.1, encUnary r.2.state, eSym r.2.input, encList eSym r.2.work, [], packed]

private theorem requestWords_update (r : Desc × Key) (v w : List Bool) :
    Function.update (requestWords r v) 5 w = requestWords r w := by
  funext i
  fin_cases i <;> simp [requestWords]

private theorem appendRequestFrame_run (r : Desc × Key) (x v : List Bool) (p : ℕ) (i : Fin 4) :
    let w := requestWords r [] (Fin.castAdd 2 i)
    TransformsWordsAt (appendRequestFrame i) x p p (requestWords r v)
      (requestWords r (v ++ delimit w)) []
      (6 * w.length + 2 * v.length + 16) (6 * w.length + 3 * v.length + 27) := by
  dsimp only
  let w := requestWords r [] (Fin.castAdd 2 i)
  have he : requestWords r v (requestTapes i 0) = w := by
    change requestWords r v (Fin.castAdd 2 i) = _
    fin_cases i <;> rfl
  have h := appendWorkField_run true (requestTapes i) x p (requestWords r v) rfl
  dsimp only at h
  rw [he] at h
  change TransformsWordsAt _ _ _ _ _ (Function.update (requestWords r v) 5 (v ++ delimit w))
    _ (4 * w.length + 2 * v.length + (delimit w).length + 15)
    (2 * w.length + 3 * v.length + 2 * (delimit w).length + 6 + 19) at h
  rw [requestWords_update] at h
  change TransformsWordsAt _ _ _ _ _ _ _ (6 * w.length + 2 * v.length + 16)
    (6 * w.length + 3 * v.length + 27)
  exact h.mono (by simp only [length_delimit]; omega) (by simp only [length_delimit]; omega)

/-- Preparing the request reads only these local fields. The input cursor stays in place
and the packed word is the existing lookup encoding. -/
public theorem prepareLookupRequest_run (r : Desc × Key) (x : List Bool) (p : ℕ) :
    let packed := eLookupRequest r
    TransformsWordsAt prepareLookupRequest x p p (requestWords r []) (requestWords r packed) []
      (100 * (packed.length + 1)) (100 * (packed.length + 1)) := by
  let desc := eDesc r.1
  let state := encUnary r.2.state
  let input := eSym r.2.input
  let work := encList eSym r.2.work
  let v₀ := delimit desc
  let v₁ := v₀ ++ delimit state
  let v₂ := v₁ ++ delimit input
  have hp : v₂ ++ work = eLookupRequest r := by
    simp only [v₂, v₁, v₀, List.append_assoc]
    rfl
  have h₀ := appendRequestFrame_run r x [] p 0
  have h₁ := appendRequestFrame_run r x v₀ p 1
  have h₂ := appendRequestFrame_run r x v₁ p 2
  have h₃ := (computesTidily_tidyCopy work).appendWorkWord true (requestTapes 3) x p
    (requestWords r v₂) rfl rfl
  change TransformsWordsAt _ _ _ _ _ (Function.update (requestWords r v₂) 5 (v₂ ++ work)) _
    (2 * work.length + 4 + 2 * v₂.length + work.length + 7)
    (0 + 2 * work.length + 3 * v₂.length + 2 * work.length + 6 + 19) at h₃
  rw [requestWords_update, hp] at h₃
  have hlen := congrArg List.length hp
  change (v₂ ++ work).length = (eLookupRequest r).length at hlen
  simp only [v₂, v₁, v₀, List.length_append, length_delimit] at hlen
  refine (h₀.seq (h₁.seq (h₂.seq h₃))).mono ?_ ?_
  · change (6 * desc.length + 2 * ([] : List Bool).length + 16) +
      ((6 * state.length + 2 * v₀.length + 16) +
        ((6 * input.length + 2 * v₁.length + 16) +
          (2 * work.length + 4 + 2 * v₂.length + work.length + 7))) ≤ _
    simp only [List.length_nil, v₂, v₁, v₀, List.length_append, length_delimit]
    omega
  · change (6 * desc.length + 3 * ([] : List Bool).length + 27) +
      ((6 * state.length + 3 * v₀.length + 27) +
        ((6 * input.length + 3 * v₁.length + 27) +
          (0 + 2 * work.length + 3 * v₂.length + 2 * work.length + 6 + 19))) ≤ _
    simp only [List.length_nil, v₂, v₁, v₀, List.length_append, length_delimit]
    omega

/-- A fixed native lookup works on embedded work registers. The input cursor, work-head
positions and unselected tapes stay where they started. Only the response register changes.
When the read vector is bounded by the description, so are the time and space of the lookup,
regardless of the input word's length or the already accumulated transcript. -/
public theorem exists_lookupAction :
    ∃ scratch, ∀ {K : ℕ} (registers : Fin (scratch + 3) ↪ Fin K),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (inp : Option ℕ) (work : List (Option ℕ))
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) →
          (∀ i, c.workTapes (registers i) = tapeOfList (onWordsRegisters scratch
            (eLookupRequest (d, ⟨q, inp.map (min (descLen d + 1)), work⟩)) i)) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c
            { c with
              workTapes := Function.update c.workTapes (registers ((Fin.last scratch).castAdd 2))
                (tapeOfList response) }
            (C * (size ^ 3 + size + 1) + 6) ((3 * C + 2) * size + 3 * scratch + 18 + K) := by
  obtain ⟨b, ⟨k, State, _, tm, htm⟩, hsize⟩ := Internal.NormalForm.inO lookupAction_inO
  let body := (tm.onWords true).freezeInput
  refine ⟨k, fun {K} e => ⟨_, inferInstance, body.extendTapes e, b, ?_⟩⟩
  intro d q inp work x c hq hn hw hwords hhead
  let clipped := inp.map (min (descLen d + 1))
  let r : Desc × Key := (d, ⟨q, clipped, work⟩)
  let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
  have heq : encOption eAct (lookupAction r) = response := by
    exact congrArg (encOption eAct) (lookupAction_clip d q inp work)
  have hrun := (htm r).runsBetween_onWords true e c hwords hhead
  rw [heq] at hrun
  have hclip : clipped.getD 0 ≤ descLen d + 1 := by
    cases inp with
    | none => exact Nat.zero_le _
    | some a => exact Nat.min_le_left _ _
  have hrequest := length_lookupRequest_le d q clipped work hq hclip hn hw
  change (eLookupRequest r).length + 1 ≤ _ at hrequest
  have hresp : response.length ≤ b * ((eLookupRequest r).length + 1) := by
    rw [← heq]
    exact hsize r
  let size := 8 * (descLen d + 1) ^ 2
  change _ ≤ size at hrequest
  have hp := Nat.pow_le_pow_left hrequest 3
  have hlen : (eLookupRequest r).length ≤ size := (Nat.le_succ _).trans hrequest
  have hlarge := Nat.mul_le_mul_left b hrequest
  have hsmall := hresp.trans hlarge
  refine hrun.mono ?_ ?_
  · have hh := Nat.mul_le_mul_left b (Nat.add_le_add_right hp 1)
    have h := Nat.add_le_add_right (Nat.add_le_add hh hsmall) 6
    convert h using 1
    ring
  · have h := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hlarge (Nat.mul_le_mul_left 2 hlen))
        (Nat.mul_le_mul_left 2 hsmall))
      (show 3 * k + 18 + (K - (k + 3)) ≤ 3 * k + 18 + K from Nat.add_le_add_left
        (Nat.sub_le _ _) _)
    change b * ((eLookupRequest r).length + 1) + 2 * (eLookupRequest r).length +
      2 * response.length + 3 * k + 18 + (K - (k + 3)) ≤
        (3 * b + 2) * size + 3 * k + 18 + K
    rw [show (3 * b + 2) * size = b * size + 2 * size + 2 * (b * size) by ring]
    omega

/-- Assemble the encoded local fields, then look up the transition using only their work
registers. Both stages preserve the input cursor, all work-head positions, and external output.
The final report charges time and visited cells only in terms of the description and ambient tape
count. The designated packing tape is shared with the lookup subroutine. -/
public theorem exists_lookupFromFields :
    ∃ scratch, ∀ {K : ℕ} (fields : Fin 6 ↪ Fin K) (registers : Fin (scratch + 3) ↪ Fin K),
      registers (Fin.natAdd (scratch + 1) (0 : Fin 2)) = fields 5 →
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (inp : Option ℕ) (work : List (Option ℕ))
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → inp.getD 0 ≤ descLen d + 1 → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) →
          (∀ i, c.workTapes (fields i) = tapeOfList (requestWords (d, ⟨q, inp, work⟩) [] i)) →
          (∀ i, c.workTapePos (fields i) = 0) →
          (∀ i, c.workTapes (registers i) = tapeOfList []) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let packed := eLookupRequest (d, ⟨q, inp, work⟩)
          let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c
            { c with
              workTapes := Function.update (Function.update c.workTapes (fields 5)
                (tapeOfList packed)) (registers ((Fin.last scratch).castAdd 2))
                (tapeOfList response) }
            (100 * size + C * (size ^ 3 + size + 1) + 6)
            (100 * size + (3 * C + 2) * size + 3 * scratch + 18 + 2 * K) := by
  obtain ⟨s, hs⟩ := exists_lookupAction
  refine ⟨s, fun {K} fields registers hsrc => ?_⟩
  obtain ⟨State, hState, lookup, C, hlookup⟩ := hs registers
  refine ⟨_, inferInstance, (prepareLookupRequest.extendTapes fields).seq lookup, C, ?_⟩
  intro d q inp work x c hq hi hn hw hfields hheads hblank hregs
  let r : Desc × Key := (d, ⟨q, inp, work⟩)
  let packed := eLookupRequest r
  let mid := { c with workTapes := Function.update c.workTapes (fields 5) (tapeOfList packed) }
  have hp := prepareLookupRequest_run r x c.inputPos.val
  dsimp only at hp
  rw [← requestWords_update r [] packed] at hp
  have hprep := TransformsWordsAt.runsBetween_update fields c hp hfields hheads
  have hclip : inp.map (min (descLen d + 1)) = inp := by
    cases inp with
    | none => rfl
    | some a => exact congrArg some (min_eq_right hi)
  have hwords (i : Fin (s + 3)) :
      mid.workTapes (registers i) = tapeOfList (onWordsRegisters s (eLookupRequest r) i) := by
    change Function.update c.workTapes (fields 5) (tapeOfList packed) (registers i) = _
    rw [← hsrc]
    by_cases h : i = Fin.natAdd (s + 1) (0 : Fin 2)
    · subst i
      simp [onWordsRegisters, packed]
    · simp [onWordsRegisters, h, registers.injective.ne h, hblank]
  have hrun := hlookup d q inp work mid hq hn hw (by simpa only [hclip] using hwords) hregs
  have hlen := length_lookupRequest_le d q inp work hq hi hn hw
  change packed.length + 1 ≤ _ at hlen
  have haux := Nat.sub_le K 6
  refine (hprep.seq hrun).mono ?_ ?_
  · change 100 * (packed.length + 1) + _ ≤ _
    omega
  · change 100 * (packed.length + 1) + (K - 6) + _ ≤ _
    omega

/-- Sample the actual input head into the key register, then run lookup with the supplied
state and work reads. The sample and request use the same input-symbol field, and the
input cursor remains in place. -/
public theorem exists_lookupAtCursor :
    ∃ scratch, ∀ {K : ℕ} (sample : Fin 3 ↪ Fin K) (fields : Fin 6 ↪ Fin K)
      (registers : Fin (scratch + 3) ↪ Fin K),
      sample 0 = fields 2 →
      registers (Fin.natAdd (scratch + 1) (0 : Fin 2)) = fields 5 →
      (∀ i ≠ 2, fields i ∉ Set.range sample) →
      (∀ i, registers i ∉ Set.range sample) →
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (work : List (Option ℕ)) (saved : List Bool)
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) → saved.length = 2 →
          let symbol := inputSymbolAt x c.inputPos
          let r : Desc × Key := (d, ⟨q, symbol.map eBit, work⟩)
          (∀ i ≠ 2, c.workTapes (fields i) = tapeOfList (requestWords r [] i)) →
          (∀ i, c.workTapePos (fields i) = 0) →
          (∀ i, c.workTapes (sample i) = tapeOfList (![[], saved, []] i)) →
          (∀ i, c.workTapePos (sample i) = 0) →
          (∀ i, c.workTapes (registers i) = tapeOfList []) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let sampled := Function.update (Function.update c.workTapes (sample 0)
            (tapeOfList (eSym r.2.input))) (sample 1) (tapeOfList (peekWord symbol))
          let packed := Function.update sampled (fields 5) (tapeOfList (eLookupRequest r))
          let tapes := Function.update packed (registers ((Fin.last scratch).castAdd 2))
            (tapeOfList (encOption eAct (lookupAction r)))
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c { c with workTapes := tapes }
            (100 * size + C * (size ^ 3 + size + 1) + 32)
            (100 * size + (3 * C + 2) * size + 3 * scratch + 48 + 3 * K) := by
  obtain ⟨s, hs⟩ := exists_lookupFromFields
  refine ⟨s, fun {K} sample fields registers hsource hpacked hdisj hscratch => ?_⟩
  obtain ⟨Q, hQ, lookup, C, hlookup⟩ := hs fields registers hpacked
  refine ⟨_, inferInstance, (sampleLookupBit.extendTapes sample).seq lookup, C, ?_⟩
  intro d q work saved x c hq hn hw hsaved symbol r hfields hheads hsample hsampleHeads hblank
    hregs sampled packed tapes size
  let mid := { c with workTapes := sampled }
  have hf (i : Fin K) (hi : i ∉ Set.range sample) : mid.workTapes i = c.workTapes i := by
    change sampled i = c.workTapes i
    simp only [sampled, Function.update_of_ne (fun h => hi ⟨1, h.symm⟩),
      Function.update_of_ne (fun h => hi ⟨0, h.symm⟩)]
  have hmid (i : Fin 3) : mid.workTapes (sample i) =
      tapeOfList (![eSym r.2.input, peekWord symbol, []] i) := by
    fin_cases i <;> simp [mid, sampled, hsample, sample.injective.eq_iff]
  obtain ⟨pos, hpos, hr⟩ := (sampleLookupBit_run x c.inputPos saved hsaved).runsBetween_extendTapes
    sample c rfl hsample hsampleHeads hmid hf
  obtain rfl : pos = c.inputPos := Fin.ext hpos
  rw [List.append_nil] at hr
  have hwords (i : Fin 6) : mid.workTapes (fields i) = tapeOfList (requestWords r [] i) := by
    by_cases hi : i = 2
    · subst i
      rw [← hsource]
      exact hmid 0
    · exact (hf (fields i) (hdisj i hi)).trans (hfields i hi)
  have hbound : (symbol.map eBit).getD 0 ≤ descLen d + 1 := by
    cases symbol with
    | none => exact Nat.zero_le _
    | some bit =>
      cases bit
      · exact Nat.zero_le _
      · exact Nat.le_add_left _ _
  have hl := hlookup d q (symbol.map eBit) work mid hq hbound hn hw hwords hheads
    (fun i => (hf (registers i) (hscratch i)).trans (hblank i)) hregs
  have hspace : K - 3 ≤ K := Nat.sub_le _ _
  refine (hr.seq hl).mono ?_ ?_ <;> dsimp only [size] <;> omega

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
