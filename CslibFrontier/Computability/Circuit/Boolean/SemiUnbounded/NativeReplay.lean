/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.GateAnswer
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.WeightGenerator
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.CompilerParametersSpace
public import CslibFrontier.Computability.Machines.AuxPDA.StackTransfer
public import CslibFrontier.Computability.Machines.AuxPDA.PrefixQuery
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerScan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.CodecWordMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Reverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size


/-!
# Native gate frames for proof-tree replay

The Boolean stack operations and the child-guess phase act on the fixed-width gate frames of
the online proof-tree checker. A valid gate ID has exactly one native guessing trace.
Decoding a gate answer and dispatching to its case add a fixed prefix to the case's traces.
For a binary AND gate with prepared child words, the unique complete trace pushes both
children in left-to-right replay order. The OR visit follows the chosen word with a
unique checking continuation and derives an all-branches clock from uniform continuation bounds.
A buffered update reads a completed layer sweep's reply and writes the resumed controller state.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA
open Cslib.BitString

variable {N k : ℕ} {input : List Bool}

/-- Read the marked interval holding a gate frame. The native guess and pop write every cell
of the interval. The default bit only makes this word reader total on arbitrary tapes. -/
def readGateFrame (N : ℕ) (work : ℤ → Option Bool) (start : ℤ) : List Bool :=
  List.ofFn fun j : Fin N.size => (work (start + (j.val : ℤ))).getD false

private theorem readGateFrame_writeBlock (work : ℤ → Option Bool) (start : ℤ)
    (word : List Bool) (hwidth : word.length = N.size) :
    readGateFrame N (MultiTapeTM.CopyBlock.writeBlock work start
      (fun j => word[j.toNat]?) word.length) start = word := by
  apply List.ext_getElem (by simp [readGateFrame, hwidth])
  intro i hi hw
  simp only [readGateFrame, List.getElem_ofFn]
  rw [MultiTapeTM.CopyBlock.writeBlock_apply _ _ _ hw]
  simp [List.getElem?_eq_getElem hw]

open MultiTapeCTM.GuessMachine in
/-- Each valid gate ID has exactly one halting branch of the native guess whose written
work-tape frame decodes to that ID. -/
theorem existsUnique_guessGateFrame (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (hstate : cfg.tapes.state = some ())
    (hmarks : ∀ j < N.size,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (N.size : ℤ)) = none) :
    ∃! indices : List ℕ, indices ∈ (guessWorkWord tape).branches (N.size + 1) cfg ∧
      ∃ out, (guessWorkWord tape).runBranch cfg indices = some out ∧
        decodeFinWord (N := N) (readGateFrame N (out.tapes.workTapes tape)
          (cfg.tapes.workTapePos tape)) = some g := by
  have hrun (word : List Bool) (hw : word.length = N.size) :
      ∃ out, (guessWorkWord tape).runBranch cfg (trace word) = some out ∧
        readGateFrame N (out.tapes.workTapes tape) (cfg.tapes.workTapePos tape) = word := by
    have h := guessWorkWord_runBranch tape cfg word hstate
      (by simpa only [hw] using hmarks) (by simpa only [hw] using hblank)
    refine ⟨_, h, ?_⟩
    simpa only [Function.update_self] using
      readGateFrame_writeBlock (cfg.tapes.workTapes tape) (cfg.tapes.workTapePos tape) word hw
  let canonical := finWord g
  have hwidth : canonical.length = N.size :=
    length_finWord g
  have hbranches := guessWorkWord_mem_branches tape cfg N.size hstate hmarks hblank
  obtain ⟨out, hout, hword⟩ := hrun canonical hwidth
  refine ⟨trace canonical, ⟨(hbranches _).mpr ⟨canonical, hwidth, rfl⟩,
    out, hout, ?_⟩, ?_⟩
  · rw [hword]
    exact (decodeFinWord_eq_some_iff _ _).mpr rfl
  · rintro indices ⟨hi, out', hresult, hdecoded⟩
    obtain ⟨word, hw, rfl⟩ := (hbranches _).mp hi
    obtain ⟨out'', hout', hactual⟩ := hrun word hw
    rw [hout', Option.some.injEq] at hresult
    rw [← hresult, hactual] at hdecoded
    rw [(decodeFinWord_eq_some_iff _ _).mp hdecoded]

/-- A prepared reversed gate frame is pushed by the native machine in one pass. The original
stack is retained and only the designated work head moves, to the end of the frame. -/
theorem pushGateFrame_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j ≤ N.size,
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) =
        (finWord g).reverse[j]?) :
    ∃ out, (pushWorkWord tape).runBranch cfg (List.replicate (N.size + 1) 0) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (g :: pending) ∧
        out.tapes.workTapes = cfg.tapes.workTapes ∧
        out.tapes.workTapePos = Function.update cfg.tapes.workTapePos tape
          (cfg.tapes.workTapePos tape + (N.size : ℤ)) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output := by
  let frame := finWord g
  have hlen : frame.reverse.length = N.size := by
    rw [List.length_reverse]
    exact length_finWord g
  have h := pushWorkWord_runBranch tape cfg frame.reverse hstate
    (by simpa only [hlen] using hword)
  rw [hlen] at h
  exact ⟨_, h, rfl, by simp [pendingGateBits, hstack, frame], rfl, rfl, rfl, rfl⟩

open MultiTapeTM in
/-- Pop a gate frame into the marked register and rewind its head for inspection. -/
noncomputable def popGateRegister (tape : Fin k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ RewindWorkState) :=
  (popWorkWord tape).seq (rewindAuxWorkWord tape)

open MultiTapeTM in
/-- Popping and rewinding a gate offers at most one transition per configuration. -/
theorem popGateRegister_actions_length_le_one (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input) :
    ((popGateRegister tape).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (popWorkWord tape) (rewindAuxWorkWord tape)
    (popWorkWord_actions_length_le_one tape) (rewindAuxWorkWord_actions_length_le_one tape) cfg

open MultiTapeTM in
/-- The popped gate becomes a complete binary word with its head at cell zero.
The other work tapes, input cursor, and pending gate frames below the popped frame are preserved.
The pop and rewind use a single complete trace, within `2 * N.size + 3` transitions. -/
theorem popGateRegister_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (marks : List Bool)
    (hlen : marks.length = N.size) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits (g :: pending))
    (hmarks : cfg.tapes.workTapes tape = tapeOfList marks)
    (hhead : cfg.tapes.workTapePos tape = 0) :
    let entry := Sequential.left (rewindAuxWorkWord tape) cfg
    let word := finWord g
    let finish : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨{ cfg.tapes.withState none with
        workTapes := Function.update cfg.tapes.workTapes tape (tapeOfList word) },
        pendingGateBits pending⟩
    (popGateRegister tape).HaltsWithin (2 * N.size + 3) entry ∧
      ∃! trace, (popGateRegister tape).runBranch entry trace = some finish := by
  let word := finWord g
  have hw : word.length = N.size :=
    length_finWord g
  let mid : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨{ cfg.tapes with
      state := none
      workTapes := Function.update cfg.tapes.workTapes tape (tapeOfList word)
      workTapePos := Function.update cfg.tapes.workTapePos tape (word.length : ℤ) },
      pendingGateBits pending⟩
  have hmarks' : ∀ j < word.length,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome := by
    intro j hj
    rw [hmarks, hhead, zero_add, tapeOfList_ofNat,
      List.getElem?_eq_getElem (by simpa only [hw, hlen] using hj)]
    rfl
  have hblank : cfg.tapes.workTapes tape
      (cfg.tapes.workTapePos tape + (word.length : ℤ)) = none := by
    rw [hmarks, hhead, zero_add, tapeOfList_ofNat, List.getElem?_eq_none_iff, hlen, hw]
  have hpop : (popWorkWord tape).runBranch cfg (List.replicate (word.length + 1) 0) =
      some mid := by
    have hr := popWorkWord_runBranch tape cfg word (pendingGateBits pending) hstate
      (by simpa only [word, pendingGateBits, List.flatMap_cons] using hstack) hmarks' hblank
    simpa only [hmarks, hhead, zero_add,
      CopyBlock.writeBlock_tapeOfList marks word (hlen.trans hw.symm), mid] using hr
  obtain ⟨rewindTrace, ⟨htime, hrewind⟩, _⟩ := rewindAuxWorkWord_runBranch tape mid word
    word.length (Function.update_self _ _ _) (Function.update_self _ _ _) le_rfl
  have hfull := Sequential.runBranch_append (popWorkWord tape) (rewindAuxWorkWord tape)
    hpop rfl hrewind
  simp only [mid, Function.update_idem,
    show Function.update cfg.tapes.workTapePos tape 0 = cfg.tapes.workTapePos by
      rw [← hhead, Function.update_eq_self],
    Sequential.right, Cfg.withState, Cfg.mapState, Option.map_none] at hfull
  have hdet := popGateRegister_actions_length_le_one (input := input) tape
  have hc := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hfull rfl
  refine ⟨hc.mono ?_, _, hfull, fun _ hr =>
    runBranch_unique_of_actions_length_le_one _ hdet hr hfull rfl rfl⟩
  simp only [List.length_append, List.length_replicate]
  omega

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Prepare the reversed frame that the native push reads. The binary gate count already
accounts for the full padded width in the workspace bound. -/
theorem reversedGateFrame_inSpace {α : Type} {enc : α ↪ List Bool} {budget count : α → ℕ}
    {gate : ∀ x, Fin (count x)} (hcount : ComputableInSpace count enc encNat budget)
    (hgate : ComputableInSpace (fun x => (gate x).val) enc encNat budget) :
    ComputableInSpace (fun x => (Cslib.BitString.binaryWord (count x).size (gate x).val).reverse)
      enc encBits budget := by
  have hwidth : (fun x => (count x).size) ≼ budget := by
    simpa only [length_encNat_eq_size] using hcount.length_le
  refine (budget_comp_linear listToBits
    (budget_lowBits (budget_comp_linear natSize hcount) hgate hwidth)).of_enc_eq fun x => ?_
  rw [Cslib.BitString.binaryWord_reverse_eq_lowBits
    ((gate x).isLt.trans (Nat.lt_size_self (count x)))]

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem reverseBits_inSpace :
    ComputableInSpace List.reverse encBits encBits List.length := by
  refine ⟨fun w => 2 * (encBits w).length + 2, 1, ?_, ?_⟩
  · exact (computableInTimeAndSpace_reverse (encIn := encBits) (encOut := encBits)
      (f := List.reverse) fun _ => rfl).mono (fun _ => le_rfl) (fun _ => Nat.zero_le _)
  · intro w
    simp

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Decode a guessed replay word within the workspace for its bits and gate count.
Malformed widths and unused values yield an absent result. Successful results are binary IDs
that can be passed directly to the indexed edge query. -/
theorem decodeFinWord_inSpace {α : Type} {enc : α ↪ List Bool} {budget count : α → ℕ}
    {bits : α → List Bool} (hcount : ComputableInSpace count enc encNat budget)
    (hbits : ComputableInSpace bits enc encBits budget) :
    ComputableInSpace (fun x => (decodeFinWord (N := count x) (bits x)).map Fin.val)
      enc (encOption encNat) budget := by
  have hvalue : ComputableInSpace (fun x => Cslib.BitString.binaryValue (bits x))
      enc encNat budget :=
    (budget_ofBits (budget_comp_linear reverseBits_inSpace hbits)).of_enc_eq fun x =>
      congrArg encNat (by simp only [ofBits, Cslib.BitString.binaryValue, List.foldr_reverse,
        Nat.bit_val])
  have hlength := (inputLength encBits).mono_le fun w => Nat.log2_le_self (encBits w).length
  have hwidth := budget_natEq (budget_comp_linear hlength hbits)
    (budget_comp_linear natSize hcount)
  refine (budget_ite hwidth (budget_ite (budget_natLt hvalue hcount)
    (budget_optionSome hvalue) (budget_const none)) (budget_const none)).of_enc_eq fun x =>
      congrArg (encOption encNat) ?_
  by_cases hw : (bits x).length = (count x).size
  · by_cases hv : Cslib.BitString.binaryValue (bits x) < count x <;>
      simp [decodeFinWord, hw, hv]
  · simp [decodeFinWord, hw]

/-- Decode the guessed word and retain its gate ID exactly when it is an OR child. -/
def replayOrChild (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (parent : Fin N) (bits : List Bool) : Option (Fin N) := do
  let child ← decodeFinWord (N := N) bits
  if C.orChild parent child then some child else none

/-- A successful guess encodes the chosen child and follows a circuit edge. -/
theorem replayOrChild_eq_some_iff (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (parent child : Fin N) (bits : List Bool) :
    C.replayOrChild parent bits = some child ↔
      decodeFinWord (N := N) bits = some child ∧ C.orChild parent child := by
  cases h : decodeFinWord (N := N) bits with
  | none => simp [replayOrChild, h]
  | some g =>
    by_cases he : C.orChild parent g <;> simp [replayOrChild, h, he] <;> aesop

/-- Validate an OR choice and reverse its fixed-width word for the stack push. -/
def replayOrFrame (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (parent : Fin N) (bits : List Bool) : Option (List Bool) :=
  (C.replayOrChild parent bits).map (fun _ => bits.reverse)

/-- The buffered answer contains the canonical reversed word of the chosen child. -/
theorem replayOrFrame_eq_map_child (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (parent : Fin N) (bits : List Bool) :
    C.replayOrFrame parent bits = (C.replayOrChild parent bits).map (fun child =>
      (finWord child).reverse) := by
  cases h : C.replayOrChild parent bits with
  | none => simp [replayOrFrame, h]
  | some child =>
    have hc := ((C.replayOrChild_eq_some_iff parent child bits).mp h).1
    simp only [replayOrFrame, h, Option.map_some, Option.some.injEq]
    exact congrArg List.reverse ((decodeFinWord_eq_some_iff _ _).mp hc)

/-- A successful buffered answer identifies the chosen edge and its canonical push word. -/
theorem replayOrFrame_eq_some_iff (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (parent : Fin N) (bits frame : List Bool) :
    C.replayOrFrame parent bits = some frame ↔ ∃ child,
      decodeFinWord (N := N) bits = some child ∧ C.orChild parent child ∧
        frame = (finWord child).reverse := by
  rw [C.replayOrFrame_eq_map_child, Option.map_eq_some_iff]
  simp only [C.replayOrChild_eq_some_iff, and_assoc]
  exact exists_congr (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => eq_comm)))

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Check a guessed OR-child word against the compiled circuit and prepare its reversed
push frame within the common register budget. Invalid words and non-edges yield no frame. -/
theorem compileAuxPDA_replayOrFrame_inSpace {α ρ : Type} {encA : α ↪ List Bool}
    {encR : ρ ↪ List Bool} {s t budget : ρ × α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    {parent : ∀ p : ρ × α,
      Fin (compiledGateCount mStack mState k (encA p.2).length (s p) (t p))}
    {bits : ρ × α → List Bool}
    (hContext : CoversContext encR encA budget)
    (hs : ComputableInSpace s (encPair encR encA) encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encPair encR encA) encNat budget)
    (hg : ComputableInSpace (fun p => (parent p).val) (encPair encR encA) encNat budget)
    (hb : ComputableInSpace bits (encPair encR encA) encBits budget) :
    ComputableInSpace (fun p =>
      let count := compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
      let C : LayeredSemiUnboundedCircuit (Fin count) :=
        compileAuxPDA M eStack eState (encA p.2) (s p) (t p)
      @replayOrFrame count C (fun g c => Classical.propDecidable (C.orChild g c))
        (parent p) (bits p))
      (encPair encR encA) (encOption encBits) budget := by
  let count (p : ρ × α) := compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
  let checked (p : ρ × α) := decodeFinWord (N := count p) (bits p)
  let fallback (p : ρ × α) : Fin (count p) := ⟨0, Nat.zero_lt_succ _⟩
  let child (p : ρ × α) : Fin (count p) := (checked p).getD (fallback p)
  have hcount : ComputableInSpace count (encPair encR encA) encNat budget :=
    compiledGateCount_inSpace mStack mState k (budget_inputLength hContext) hs hRadius ht
  have hdecode := decodeFinWord_inSpace hcount hb
  have hchild : ComputableInSpace (fun p => (child p).val) (encPair encR encA) encNat budget :=
    (budget_optionGetD 0 hdecode).of_enc_eq fun p => congrArg encNat (by
      cases h : checked p <;> simp [child, checked, h, fallback])
  have hedge := compileAuxPDA_orChild_inSpace M eStack eState hContext hs hRadius ht hg hchild
  have hframe := budget_comp_linear reverseBits_inSpace hb
  refine (budget_ite ((budget_optionIsSome hdecode).of_enc_eq
    (g := fun p => (checked p).isSome) fun p => by simp [checked])
    (budget_ite hedge (budget_optionSome hframe) (budget_const none))
    (budget_const none)).of_enc_eq fun p => congrArg (encOption encBits) ?_
  cases h : checked p with
  | none => simp [replayOrFrame, replayOrChild, checked, h, count]
  | some g =>
    have hc : child p = g := by simp [child, h]
    simp only [checked, count] at h
    rw [hc]
    by_cases he : (compileAuxPDA M eStack eState (encA p.2) (s p) (t p)).orChild (parent p) g <;>
      simp [replayOrFrame, replayOrChild, h, he]

/-- Check the raw parent and child words supplied by the native OR case. A malformed parent
is rejected before testing the chosen edge. -/
def replayOrWords (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (words : List Bool × List Bool) : Option (List Bool) := do
  let parent ← decodeFinWord (N := N) words.1
  C.replayOrFrame parent words.2

/-- For the current gate's canonical frame, the raw query checks just the guessed child. -/
theorem replayOrWords_binaryWord (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (parent : Fin N) (bits : List Bool) :
    C.replayOrWords (finWord parent, bits) =
      C.replayOrFrame parent bits := by
  simp [replayOrWords, (decodeFinWord_eq_some_iff _ parent).mpr rfl]

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- The compiled OR query consumes the popped parent and guessed child as two raw bit words.
It validates both IDs and checks the edge in the common register budget. The stored pair's
first word is framed, followed by the unframed second word. -/
theorem compileAuxPDA_replayOrWords_inSpace {α : Type} {encA : α ↪ List Bool}
    {s t budget : (List Bool × List Bool) × α → ℕ} {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState)
    (hContext : CoversContext (encPair encBits encBits) encA budget)
    (hs : ComputableInSpace s (encPair (encPair encBits encBits) encA) encNat budget)
    (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encPair (encPair encBits encBits) encA) encNat budget) :
    ComputableInSpace (fun p =>
      let C := compileAuxPDA M eStack eState (encA p.2) (s p) (t p)
      @replayOrWords _ C (fun g c => Classical.propDecidable (C.orChild g c)) p.1)
      (encPair (encPair encBits encBits) encA) (encOption encBits) budget := by
  let count (p : (List Bool × List Bool) × α) :=
    compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
  let checked (p : (List Bool × List Bool) × α) := decodeFinWord (N := count p) p.1.1
  let fallback (p : (List Bool × List Bool) × α) : Fin (count p) := ⟨0, Nat.zero_lt_succ _⟩
  let parent (p : (List Bool × List Bool) × α) := (checked p).getD (fallback p)
  have hcount : ComputableInSpace count _ encNat budget :=
    compiledGateCount_inSpace mStack mState k (budget_inputLength hContext) hs hRadius ht
  have hregisters := budget_registers hContext
  have hfirst := budget_comp_linear (fst encBits encBits) hregisters
  have hguess := budget_comp_linear (snd encBits encBits) hregisters
  have hdecode := decodeFinWord_inSpace hcount hfirst
  have hparent : ComputableInSpace (fun p => (parent p).val) _ encNat budget :=
    (budget_optionGetD 0 hdecode).of_enc_eq fun p => congrArg encNat (by
      cases h : checked p <;> simp [parent, checked, h, fallback])
  have hcheck := compileAuxPDA_replayOrFrame_inSpace M eStack eState
    hContext hs hRadius ht hparent hguess
  refine (budget_ite (budget_optionIsSome hdecode) hcheck (budget_const none)).of_enc_eq
    fun p => congrArg (encOption encBits) ?_
  cases h : checked p with
  | none => simp [replayOrWords, checked, count, h]
  | some g => simp [replayOrWords, parent, checked, count, h]

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem mapGateKind_inSpace {ρ G H : Type} {encR : ρ ↪ List Bool}
    {encG : G ↪ List Bool} {encH : H ↪ List Bool} {f : ρ × G → H}
    (hf : ComputableInSpace f (encPair encR encG) encH
      (fun p => (encPair encR encG p).length)) :
    ComputableInSpace (fun p : ρ × GateKind G => p.2.map (fun g => f (p.1, g)))
      (encPair encR (encGateKind encG)) (encGateKind encH)
      (fun p => (encPair encR (encGateKind encG) p).length) := by
  have hleaf : ComputableInSpace (fun p : ρ × Bool => GateKind.leaf p.2)
      (encPair encR encBool) (encGateKind encH)
      (fun p => (encPair encR encBool p).length) :=
    (budget_sumInl (encC := encSum (encSum encH (encPair encH encH)) encUnit)
      (snd encR encBool)).of_enc_eq fun _ => rfl
  have hunary : ComputableInSpace (fun p : ρ × G => GateKind.and (.unary (f p)))
      (encPair encR encG) (encGateKind encH) (fun p => (encPair encR encG p).length) :=
    (budget_sumInr (encB := encBool) (budget_sumInl (encC := encUnit)
      (budget_sumInl (encC := encPair encH encH) hf))).of_enc_eq fun _ => rfl
  let encChildren := encPair encG encG
  have hleft := budget_comp_linear hf
    (budget_prod (fst encR encChildren) (budget_comp_linear (fst encG encG) (snd encR encChildren)))
  have hright := budget_comp_linear hf
    (budget_prod (fst encR encChildren) (budget_comp_linear (snd encG encG) (snd encR encChildren)))
  have hbinary : ComputableInSpace (fun p : ρ × (G × G) =>
      GateKind.and (.binary (f (p.1, p.2.1)) (f (p.1, p.2.2))))
      (encPair encR encChildren) (encGateKind encH)
      (fun p => (encPair encR encChildren p).length) :=
    (budget_sumInr (encB := encBool) (budget_sumInl (encC := encUnit)
      (budget_sumInr (encB := encH) (budget_prod hleft hright)))).of_enc_eq fun _ => rfl
  have hor : ComputableInSpace (fun _ : ρ × Unit => GateKind.or)
      (encPair encR encUnit) (encGateKind encH)
      (fun p => (encPair encR encUnit p).length) := budget_const (GateKind.or : GateKind H)
  refine ((sumElimSnd hleaf (sumElimSnd (sumElimSnd hunary hbinary) hor)).of_encIn_eq
    (fun p : ρ × GateKind G => (p.1, GateKind.equivSum G p.2)) (fun _ => rfl)).of_enc_eq ?_
  rintro ⟨_, kind⟩
  cases kind with
  | leaf b => rfl
  | or => rfl
  | and inputs => cases inputs <;> rfl

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem reversedGateWord_budget {α : Type} {enc : α ↪ List Bool}
    {count value budget : α → ℕ}
    (hcount : ComputableInSpace count enc encNat budget)
    (hvalue : ComputableInSpace value enc encNat budget) :
    ComputableInSpace (fun x => Cslib.BitString.lowBits (count x).size (value x))
      enc encBits budget := by
  have hwidth : (fun x => (count x).size) ≼ budget := by
    simpa only [length_encNat_eq_size] using hcount.length_le
  exact budget_comp_linear listToBits (budget_lowBits (budget_comp_linear natSize hcount)
    hvalue hwidth)

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Inspect a compiled gate and prepare the ordered reversed frames for its AND children.
The tag of the gate kind is retained for native dispatch. -/
theorem compileAuxPDA_replayKind_inSpace {α : Type} {enc : α ↪ List Bool}
    {s t budget : α → ℕ} {word : α → List Bool} {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    {gate : ∀ x : α, Fin (compiledGateCount mStack mState k (word x).length (s x) (t x))}
    (hn : ComputableInSpace (fun x => (word x).length) enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t enc encNat budget)
    (hg : ComputableInSpace (fun x => (gate x).val) enc encNat budget) :
    ComputableInSpace (fun x =>
      (((compileAuxPDA M eStack eState (word x) (s x) (t x)).kind (gate x)).map fun g =>
        (finWord g).reverse))
      enc (encGateKind encBits) budget := by
  let count (x : α) := compiledGateCount mStack mState k (word x).length (s x) (t x)
  have hcount : ComputableInSpace count enc encNat budget :=
    compiledGateCount_inSpace mStack mState k hn hs hRadius ht
  have hkind := compileAuxPDA_kind_inSpace M eStack eState hn hs hRadius ht hg
  have hbits := reversedGateWord_budget (fst encNat encNat) (snd encNat encNat)
  refine (budget_comp_linear (mapGateKind_inSpace hbits) (budget_prod hcount hkind)).of_enc_eq
    fun x => congrArg (encGateKind encBits) ?_
  have hframe (g : Fin (count x)) : (finWord g).reverse =
      Cslib.BitString.lowBits (count x).size g.val :=
    Cslib.BitString.binaryWord_reverse_eq_lowBits (g.isLt.trans (Nat.lt_size_self (count x)))
  cases (compileAuxPDA M eStack eState (word x) (s x) (t x)).kind (gate x) with
  | leaf b => rfl
  | or => rfl
  | and inputs => cases inputs <;> simp [GateKind.map, AndInputs.map, hframe, count]

/-- Inspect the fixed-width gate frame popped by the native replay. A malformed frame
selects a false leaf. Child frames are reversed for the left-to-right stack transfer. -/
def replayGateKind (C : LayeredSemiUnboundedCircuit (Fin N)) (bits : List Bool) :
    GateKind (List Bool) :=
  ((decodeFinWord (N := N) bits).map fun g => (C.kind g).map fun child =>
    (finWord child).reverse).getD (.leaf false)

/-- The canonical popped frame selects its gate kind and prepared child words. -/
theorem replayGateKind_binaryWord (C : LayeredSemiUnboundedCircuit (Fin N)) (g : Fin N) :
    C.replayGateKind (finWord g) =
      (C.kind g).map (fun child => (finWord child).reverse) := by
  simp [replayGateKind, (decodeFinWord_eq_some_iff _ g).mpr rfl]

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- The compiler's inspection query accepts the raw popped frame as its stored register.
It checks the gate ID and produces the native controller's gate kind and child words
within the common register budget. -/
theorem compileAuxPDA_replayGateKind_inSpace {α : Type} {encA : α ↪ List Bool}
    {s t budget : List Bool × α → ℕ} {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (hContext : CoversContext encBits encA budget)
    (hs : ComputableInSpace s (encPair encBits encA) encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encPair encBits encA) encNat budget) :
    ComputableInSpace (fun p =>
      replayGateKind (compileAuxPDA M eStack eState (encA p.2) (s p) (t p)) p.1)
      (encPair encBits encA) (encGateKind encBits) budget := by
  let count (p : List Bool × α) := compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
  let decoded (p : List Bool × α) := decodeFinWord (N := count p) p.1
  let fallback (p : List Bool × α) : Fin (count p) := ⟨0, Nat.zero_lt_succ _⟩
  let gate (p : List Bool × α) : Fin (count p) := (decoded p).getD (fallback p)
  have hn := budget_inputLength hContext
  have hcount : ComputableInSpace count (encPair encBits encA) encNat budget :=
    compiledGateCount_inSpace mStack mState k hn hs hRadius ht
  have hdecode := decodeFinWord_inSpace hcount (budget_registers hContext)
  have hgate : ComputableInSpace (fun p => (gate p).val) (encPair encBits encA) encNat budget :=
    (budget_optionGetD 0 hdecode).of_enc_eq fun p => congrArg encNat (by
      cases h : decoded p <;> simp [gate, decoded, h, fallback])
  have hkind := compileAuxPDA_replayKind_inSpace M eStack eState hn hs hRadius ht hgate
  refine (budget_ite (budget_optionIsSome hdecode) hkind (budget_const (.leaf false))).of_enc_eq
    fun p => congrArg (encGateKind encBits) ?_
  cases h : decoded p <;> simp [decoded, count] at h <;>
    simp [replayGateKind, gate, decoded, count, h]

open MultiTapeTM in
/-- The live Justesen seed and accumulated proof-tree weight. -/
structure ReplayWeightState where
  /-- Seed bits in increasing index order. -/
  seed : List Bool
  /-- Total weight of gates already visited, counted with multiplicity. -/
  total : ℕ

open MultiTapeTM in
/-- The framed raw seed followed by the accumulated weight in binary. -/
enc_structure encReplayWeightState : ReplayWeightState where
  seed : encBits, total : encNat

open MultiTapeTM in
/-- The framed popped gate word followed by the encoded seed and running total. -/
abbrev encReplayWeightQuery : List Bool × ReplayWeightState ↪ List Bool :=
  encPair encBits encReplayWeightState

/-- Append the popped gate's contribution to the running total. Invalid gate words
leave the total unchanged, and the seed is preserved on every input. -/
def replayWeightAdvance (C : LayeredSemiUnboundedCircuit (Fin N))
    (p : List Bool × ReplayWeightState) : ReplayWeightState :=
  match decodeFinWord (N := N) p.1 with
  | none => p.2
  | some g =>
    ⟨p.2.seed, p.2.total + WeightGenerator.evalInput
      ⟨⟨N, C.andLevel g, C.isAndGate g, g.val⟩, p.2.seed⟩⟩

/-- A canonical gate word and seed add the same gate weight used in proof-tree replay. -/
theorem replayWeightAdvance_binaryWord (C : LayeredSemiUnboundedCircuit (Fin N))
    (g : Fin N) (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool) (total : ℕ) :
    C.replayWeightAdvance (finWord g, ⟨List.ofFn seed, total⟩) =
      ⟨List.ofFn seed, total + C.generatedGateWeight seed g⟩ := by
  rw [replayWeightAdvance, (decodeFinWord_eq_some_iff _ g).mpr rfl]
  change ReplayWeightState.mk (List.ofFn seed)
    (total + WeightGenerator.evalInput (WeightGenerator.canonicalInput C seed g)) = _
  rw [WeightGenerator.evalInput_canonicalInput]

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem gateKindAnd_inSpace :
    ComputableInSpace (fun kind : GateKind ℕ => match kind with
      | .and _ => true
      | _ => false) (encGateKind encNat) encBool
      (fun kind => (encGateKind encNat kind).length) := by
  let encArgs := encSum encNat (encPair encNat encNat)
  let encTail := encSum encArgs encUnit
  have htail : ComputableInSpace (fun x : (ℕ ⊕ (ℕ × ℕ)) ⊕ Unit => x.isLeft)
      encTail encBool (fun x => (encTail x).length) :=
    of_inO (ComputableInO.isLeft_deg encArgs encUnit).inO_one
  have hleaf : ComputableInSpace (fun _ : Bool => false) encBool encBool
      (fun b => (encBool b).length) := budget_const false
  apply ((sumElim hleaf htail).of_encIn_eq (GateKind.equivSum ℕ) fun _ => rfl).of_enc_eq
  intro kind
  cases kind with
  | leaf b => rfl
  | or => rfl
  | and children => cases children <;> rfl

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem compileAuxPDA_weightAt_inSpace {α : Type} {enc : α ↪ List Bool}
    {word : α → List Bool} {s t budget : α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState)
    {gate : ∀ x : α, Fin (compiledGateCount mStack mState k (word x).length (s x) (t x))}
    {seed : α → List Bool}
    (hn : ComputableInSpace (fun x => (word x).length) enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget)
    (ht : ComputableInSpace t enc encNat budget)
    (hg : ComputableInSpace (fun x => (gate x).val) enc encNat budget)
    (hseed : ComputableInSpace seed enc encBits budget) :
    ComputableInSpace (fun x =>
      let C := compileAuxPDA M eStack eState (word x) (s x) (t x)
      WeightGenerator.evalInput ⟨⟨compiledGateCount mStack mState k (word x).length (s x) (t x),
        C.andLevel (gate x), C.isAndGate (gate x), (gate x).val⟩, seed x⟩)
      enc encNat budget := by
  let circuit (x : α) := compileAuxPDA M eStack eState (word x) (s x) (t x)
  let count (x : α) := compiledGateCount mStack mState k (word x).length (s x) (t x)
  let request (x : α) : WeightGenerator.Input :=
    ⟨⟨count x, (circuit x).andLevel (gate x), (circuit x).isAndGate (gate x), (gate x).val⟩,
      seed x⟩
  have hcount : ComputableInSpace count enc encNat budget :=
    compiledGateCount_inSpace mStack mState k hn hs hRadius ht
  have hlayer := compileAuxPDA_layer_inSpace M eStack eState hn hs hRadius ht hg
  have hlevel : ComputableInSpace (fun x => (circuit x).andLevel (gate x)) enc encNat budget :=
    budget_natDiv hlayer (budget_const 2)
  have hkind := compileAuxPDA_kind_inSpace M eStack eState hn hs hRadius ht hg
  have hand : ComputableInSpace (fun x => (circuit x).isAndGate (gate x)) enc encBool budget :=
    (budget_comp_linear gateKindAnd_inSpace hkind).of_enc_eq fun x => congrArg encBool (by
      unfold isAndGate
      cases (circuit x).kind (gate x) <;> rfl)
  have hrequest : ComputableInSpace request enc WeightGenerator.encInput budget :=
    WeightGenerator.encInput_mk_budget
      (WeightGenerator.encHeader_mk_budget hcount hlevel hand hg) hseed
  have hdepth : (fun x => (request x).header.andLevel + 1) ≼ budget := by
    apply BigOLe.trans (.of_le _) ((compiledRounds_le_budget ht).add (.const 3 _))
    intro x
    change (circuit x).andLevel (gate x) + 1 ≤ (compiledRounds (t x) + 2) + 1
    exact Nat.add_le_add_right
      (compileAuxPDA_andLevel_le M eStack eState (word x) (s x) (t x) (gate x)) 1
  have hrequestBudget : (fun x => (WeightGenerator.encInput (request x)).length +
      (request x).header.andLevel + 1) ≼ budget := by
    simpa only [Nat.add_assoc] using hrequest.length_le.add hdepth
  exact budget_comp WeightGenerator.evalInput_inSpace hrequest hrequestBudget

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- The compiled replay weight update reads its gate and the seed/total registers next to
the original read-only input. The compiler's layer and kind queries supply the Justesen
metadata in the same workspace as the stored registers and the compiler parameters. -/
theorem compileAuxPDA_replayWeightAdvance_inSpace {α : Type} {encA : α ↪ List Bool}
    {s t budget : (List Bool × ReplayWeightState) × α → ℕ}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (hContext : CoversContext encReplayWeightQuery encA budget)
    (hs : ComputableInSpace s (encPair encReplayWeightQuery encA) encNat budget)
    (hRadius : s ≼ budget)
    (ht : ComputableInSpace t (encPair encReplayWeightQuery encA) encNat budget) :
    ComputableInSpace (fun p =>
      replayWeightAdvance (compileAuxPDA M eStack eState (encA p.2) (s p) (t p)) p.1)
      (encPair encReplayWeightQuery encA) encReplayWeightState budget := by
  let count (p : (List Bool × ReplayWeightState) × α) :=
    compiledGateCount mStack mState k (encA p.2).length (s p) (t p)
  let decoded (p : (List Bool × ReplayWeightState) × α) := decodeFinWord (N := count p) p.1.1
  let fallback (p : (List Bool × ReplayWeightState) × α) : Fin (count p) :=
    ⟨0, Nat.zero_lt_succ _⟩
  let gate (p : (List Bool × ReplayWeightState) × α) := (decoded p).getD (fallback p)
  have hn := budget_inputLength hContext
  have hr := budget_registers hContext
  have hcount : ComputableInSpace count (encPair encReplayWeightQuery encA) encNat budget :=
    compiledGateCount_inSpace mStack mState k hn hs hRadius ht
  have hword := budget_comp_linear (fst encBits encReplayWeightState) hr
  have hstate := budget_comp_linear (snd encBits encReplayWeightState) hr
  have hseed := encReplayWeightState_seed_budget hstate
  have htotal := encReplayWeightState_total_budget hstate
  have hdecode := decodeFinWord_inSpace hcount hword
  have hgate : ComputableInSpace (fun p => (gate p).val) _ encNat budget :=
    (budget_optionGetD 0 hdecode).of_enc_eq fun p => congrArg encNat (by
      cases h : decoded p <;> simp [gate, decoded, h, fallback])
  have hweight := compileAuxPDA_weightAt_inSpace M eStack eState hn hs hRadius ht hgate hseed
  have hnext := encReplayWeightState_mk_budget hseed (budget_natAdd htotal hweight)
  apply (budget_ite (budget_optionIsSome hdecode) hnext hstate).of_enc_eq
  intro p
  apply congrArg encReplayWeightState
  cases hd : decoded p with
  | none => simp [replayWeightAdvance, decoded, count, hd]
  | some g => simp [replayWeightAdvance, gate, decoded, count, hd]

/-! ## Gate visit controller -/

/-- Work tapes shared by the native gate visit and its query phases.
A caller prepares the popped-frame interval before entering the visit. -/
structure GateVisitTapes (k : ℕ) where
  /-- The marked interval into which the popped gate is read. -/
  frame : Fin k
  /-- The reversed frame of the left or sole AND child. -/
  left : Fin k
  /-- The reversed frame of the right AND child. -/
  right : Fin k
  /-- The marked interval in which an OR child word is guessed. -/
  guess : Fin k
  /-- A flag whose false value tells the surrounding replay loop to reject. -/
  status : Fin k
  /-- The first three gate-kind bits at three work heads, in code order. -/
  tagBits : Fin 3 → Fin k

/-- Read the gate-kind prefix using the tags of `encGateKind`, with payloads omitted.
A missing prefix bit required by the tag selects rejection. -/
def gateVisitKind (tapes : GateVisitTapes k) (_ : Option Bool) (work : Fin k → Option Bool)
    (_ : Option Bool) : GateKind Unit :=
  match work (tapes.tagBits 0), work (tapes.tagBits 1), work (tapes.tagBits 2) with
  | some false, some b, _ => .leaf b
  | some true, some true, _ => .or
  | some true, some false, some false => .and (.unary ())
  | some true, some false, some true => .and (.binary () ())
  | _, _, _ => .leaf false

/-- The dispatcher's local view agrees with the existing gate encoding. The three cells
supply the first three code bits, with blank cells if the code ends earlier. -/
theorem gateVisitKind_of_encoding {G : Type} (tapes : GateVisitTapes k)
    (child : G ↪ List Bool) (kind : GateKind G) (work : Fin k → Option Bool)
    (h : ∀ i : Fin 3, work (tapes.tagBits i) = (encGateKind child kind)[i.val]?)
    (inp top : Option Bool) :
    gateVisitKind tapes inp work top = kind.map (fun _ => ()) := by
  rw [gateVisitKind, h 0, h 1, h 2]
  cases kind with
  | leaf b => rfl
  | and inputs => cases inputs <;> rfl
  | or => rfl

open MultiTapeTM in
/-- Read a buffered inspection answer on the controller's selected tag and child tapes. -/
noncomputable def decodeGateAnswerAux (e : Fin 7 ↪ Fin k) :
    CountingAuxPDA k Bool Bool GateAnswerDecoderState :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic
    ((decodeGateAnswer (Function.Embedding.refl (Fin 7))).extendTapes e))

open MultiTapeTM in
/-- The decoder sets the controller's local view and delivers both child payloads with heads
at their first cells. It preserves unselected tapes, the stack, and the physical input cursor.
Only the seven selected work heads need to start at cell zero. -/
theorem decodeGateAnswerAux_runBranch (tapes : GateVisitTapes k) (e : Fin 7 ↪ Fin k)
    (htag : ∀ i : Fin 3, tapes.tagBits i = e ((i.castAdd 2).castAdd 2))
    (hleft : tapes.left = e 3) (hright : tapes.right = e 4)
    (kind : GateKind (List Bool)) (pos : Fin (input.length + 2)) (ws : Fin 7 → List Bool)
    (tapeCells : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (stack output : List Bool)
    (hsource : ws 5 = encGateKind encBits kind) (hscratch : ws 6 = [])
    (hblank : ∀ i : Fin 5, ws (i.castAdd 2) = []) :
    let idTapes := Function.Embedding.refl (Fin 7)
    let tm := (decodeGateAnswer idTapes).extendTapes e
    let M := decodeGateAnswerAux e
    let start := embed e (wordsCfgAt input pos (some M.q₀) ws output) tapeCells heads
    let done := embed e (wordsCfgAt input pos (none : Option GateAnswerDecoderState)
      (decodedGateAnswerWords idTapes kind ws) output) tapeCells heads
    let time := 30 * (encGateKind encBits kind).length + 80
    (MultiTapeNTM.RunPath.ofDeterministic tm start time).space ≤
      30 * (encGateKind encBits kind).length + 130 + (k - 7) ∧
      M.HaltsWithin time ⟨start, stack⟩ ∧
      (∃! trace, trace.length ≤ time ∧ M.runBranch ⟨start, stack⟩ trace = some ⟨done, stack⟩) ∧
      gateVisitKind tapes done.inputSymbol done.workTapeSymbols stack.head? =
        kind.map (fun _ => ()) ∧
      done.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
      done.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) kind) := by
  let idTapes := Function.Embedding.refl (Fin 7)
  let localTM := decodeGateAnswer idTapes
  let tm := localTM.extendTapes e
  let M := decodeGateAnswerAux e
  let before := wordsCfgAt input pos (some localTM.q₀) ws output
  let after := wordsCfgAt input pos (none : Option GateAnswerDecoderState)
    (decodedGateAnswerWords idTapes kind ws) output
  let start := embed e before tapeCells heads
  let done := embed e after tapeCells heads
  let time := 30 * (encGateKind encBits kind).length + 80
  have hm : M.q₀ = localTM.q₀ := by
    simp [M, localTM, idTapes, decodeGateAnswerAux, ofMultiTapeCTM,
      MultiTapeCTM.ofDeterministic, MultiTapeTM.extendTapes, MultiTapeTM.adapt]
  have h := transformsWordsAt_decodeGateAnswer idTapes kind input pos.val ws hsource hscratch hblank
  obtain ⟨p', _, _, hrun, ⟨_, hp', rfl, rfl⟩, hspace⟩ :=
    h input pos ws output ⟨rfl, rfl, rfl⟩
  have hp : p' = pos := Fin.ext hp'
  rw [hp, List.append_nil] at hrun
  have he : tm.runFrom start time = done := by
    dsimp only [tm, start, done]
    rw [← embedHom_apply localTM, runFrom_map, embedHom_apply,
      show localTM.runFrom before time = after from hrun]
  have hh : (tm.runFrom start time).Halted := by rw [he]; rfl
  have hc := (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic tm) time start stack).mpr
    ((MultiTapeCTM.haltsWithin_ofDeterministic_iff tm time start).mpr hh)
  have htrace := existsUnique_runBranch_ofDeterministic tm
    (⟨start, stack⟩ : AuxPDA.Cfg k Bool Bool _ input) time hh
  rw [he] at htrace
  dsimp only
  change (MultiTapeNTM.RunPath.ofDeterministic tm
    (embed e (wordsCfgAt input pos (some M.q₀) ws output) tapeCells heads) time).space ≤ _ ∧ _
  rw [hm]
  refine ⟨(space_embed_le localTM e before tapeCells heads time).trans ?_, hc, htrace,
    ?_, ?_, ?_⟩
  · exact Nat.add_le_add_right hspace _
  · apply gateVisitKind_of_encoding tapes encBits kind
    intro i
    rw [htag, embed_workTapeSymbols_embed]
    change tapeOfList
      (decodedGateAnswerWords idTapes kind ws (idTapes ((i.castAdd 2).castAdd 2))) 0 = _
    rw [decodedGateAnswerWords_destination idTapes, tapeOfList_zero]
    have hi : gateAnswerPartAt (i.castAdd 2) = .inl i := by fin_cases i <;> rfl
    rw [hi, gateAnswerWord]
    cases (encGateKind encBits kind)[i.val]? <;> rfl
  · rw [hleft, embed_workTapes_embed]
    change tapeOfList (decodedGateAnswerWords idTapes kind ws (idTapes ((3 : Fin 5).castAdd 2))) = _
    rw [decodedGateAnswerWords_destination idTapes]
    rfl
  · rw [hright, embed_workTapes_embed]
    change tapeOfList (decodedGateAnswerWords idTapes kind ws (idTapes ((4 : Fin 5).castAdd 2))) = _
    rw [decodedGateAnswerWords_destination idTapes]
    rfl

/-- Finish a leaf case, leaving the stack in place and setting the rejection flag if false. -/
def finishGateLeaf (tapes : GateVisitTapes k) (truth : Bool) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ _ _ :=
    [⟨⟨0, fun i => (if truth = false ∧ i = tapes.status then some (some false) else none, 0),
      none, none⟩, .stay⟩]

/-- The leaf transition keeps the pending stack and all head positions. A false leaf
clears the success flag, and a true leaf leaves all tape contents unchanged. -/
theorem finishGateLeaf_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (truth : Bool) (hstate : cfg.tapes.state = some ()) :
    ∃ out, (finishGateLeaf tapes truth).runBranch cfg [0] = some out ∧
      out.Halted ∧ out.stack = cfg.stack ∧
      out.tapes.workTapeSymbols tapes.status =
        (if truth then cfg.tapes.workTapeSymbols tapes.status else some false) ∧
      out.tapes.workTapePos = cfg.tapes.workTapePos ∧
      out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
      ∀ i, truth = true ∨ i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  let act : Turing.Action k Bool Unit :=
    ⟨0, fun i => (if truth = false ∧ i = tapes.status then some (some false) else none, 0),
      none, none⟩
  let done : AuxPDA.Cfg k Bool Bool Unit input := ⟨act.apply cfg.tapes, cfg.stack⟩
  refine ⟨done, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [runBranch_cons, step?, actions, hstate, finishGateLeaf, List.getElem?_cons_zero,
      Option.bind_some, AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some,
      runBranch_nil, act, done]
  · cases truth <;> simp [done, act, Turing.Action.apply, Cfg.workTapeSymbols]
  · funext i
    simp [done, act, Turing.Action.apply]
  · exact moveInputPos_zero _
  · simp [done, act, Turing.Action.apply]
  · intro i hi
    have hwrite : ¬ (truth = false ∧ i = tapes.status) := by
      rintro ⟨hf, rfl⟩
      simp [hf] at hi
    funext z
    change (act.apply cfg.tapes).workTapes i z = _
    rw [Turing.Action.apply_workTapes_eq_ite]
    simp [act, hwrite]

/-- Push the prepared child frame only on a true verdict. A blank verdict also rejects. -/
def orTransfer (tapes : GateVisitTapes k) :
    CountingAuxPDA k Bool Bool (Option (Σ _ : Bool, Unit)) :=
  dispatch (fun valid => if valid then pushWorkWord tapes.left else finishGateLeaf tapes false)
    (fun _ work _ => (work tapes.status).getD false)

/-- A rejected OR child leaves the stack and head positions unchanged and records a false
status. Every other work tape, the physical input cursor and the output are preserved. -/
theorem orTransfer_rejected {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input)
    (h : (cfg.tapes.workTapeSymbols tapes.status).getD false = false) :
    ∃ out, (orTransfer tapes).runBranch (Dispatch.entry (fun _ : Bool => Unit) cfg)
        [0, 0] = some out ∧ out.Halted ∧ out.stack = cfg.stack ∧
        out.tapes.workTapeSymbols tapes.status = some false ∧
        out.tapes.workTapePos = cfg.tapes.workTapePos ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        ∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  unfold orTransfer
  rw [Dispatch.runBranch_entry]
  simp only [Dispatch.selected, h, ite_true, Bool.false_eq_true, ite_false]
  obtain ⟨out, hr, hh, hs, hf, hheads, hinput, houtput, hwork⟩ :=
    finishGateLeaf_runBranch tapes ⟨cfg.tapes.withState (some ()), cfg.stack⟩ false rfl
  refine ⟨Dispatch.embed (State := fun _ : Bool => Unit) false out, ?_,
    (Dispatch.embed_halted_iff (State := fun _ : Bool => Unit) false out).mpr hh,
    hs, hf, hheads, hinput, houtput, fun i hi => hwork i (Or.inr hi)⟩
  change ((finishGateLeaf tapes false).runBranch
    ⟨cfg.tapes.withState (some ()), cfg.stack⟩ [0]).map
      (Dispatch.embed (State := fun _ : Bool => Unit) false) = _
  rw [hr]
  rfl

/-- A true OR verdict and a prepared child buffer push exactly the corresponding gate
frame above the old pending frames. Only the child head moves. -/
theorem orTransfer_accepted {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (g : Fin N) (pending : List (Fin N))
    (hdisjoint : tapes.left ≠ tapes.status)
    (h : cfg.tapes.workTapeSymbols tapes.status = some true)
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (finWord g).reverse[j]?) :
    ∃ out, (orTransfer tapes).runBranch (Dispatch.entry (fun _ : Bool => Unit) cfg)
        (0 :: List.replicate (N.size + 1) 0) = some out ∧
        out.Halted ∧ out.stack = pendingGateBits (g :: pending) ∧
        out.tapes.workTapeSymbols tapes.status = some true ∧
        out.tapes.workTapePos = Function.update cfg.tapes.workTapePos tapes.left
          (cfg.tapes.workTapePos tapes.left + (N.size : ℤ)) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        out.tapes.workTapes = cfg.tapes.workTapes := by
  let start : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨cfg.tapes.withState (some ()), cfg.stack⟩
  obtain ⟨out, hr, hh, hs, hwork, hheads, hinput, houtput⟩ :=
    pushGateFrame_runBranch tapes.left start g pending rfl hstack hword
  let tagged := Dispatch.embed (State := fun _ : Bool => Unit) true out
  refine ⟨tagged, ?_, ?_, hs, ?_, hheads, hinput, houtput, hwork⟩
  · unfold orTransfer
    rw [Dispatch.runBranch_entry]
    simp only [Dispatch.selected, h, Option.getD_some, ite_true]
    change ((pushWorkWord tapes.left).runBranch start (List.replicate (N.size + 1) 0)).map
      (Dispatch.embed (State := fun _ : Bool => Unit) true) = _
    rw [hr]
    rfl
  · have he : out.tapes.state = none := hh
    change (Dispatch.embed (State := fun _ : Bool => Unit) true out).tapes.state = none
    simp [Dispatch.embed, Cfg.mapState, he]
  · change out.tapes.workTapes tapes.status (out.tapes.workTapePos tapes.status) = some true
    rw [hwork, hheads, Function.update_of_ne hdisjoint.symm]
    exact h

/-- Read the optional OR answer on the left child tape. Record its verdict and advance past
the presence tag on success, leaving the head at the reversed child frame. -/
def prepareOrAnswer (tapes : GateVisitTapes k) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ work _ :=
    let valid := work tapes.left == some true
    [⟨⟨0, fun i => (if i = tapes.status then some (some valid) else none,
      if valid && i == tapes.left then 1 else 0), none, none⟩, .stay⟩]

/-- A buffered OR answer becomes the local verdict and child interval expected by
`orTransfer`. The preparation step writes the status cell and advances the child head past a
present tag. It preserves the stack, the other work tapes, the input cursor and the output. -/
theorem prepareOrAnswer_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (answer : Option (List Bool))
    (hstate : cfg.tapes.state = some ()) (hdisjoint : tapes.left ≠ tapes.status)
    (hword : ∀ j : ℕ,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (MultiTapeTM.encOption MultiTapeTM.encBits answer)[j]?) :
    ∃ out, (prepareOrAnswer tapes).runBranch cfg [0] = some out ∧
      out.Halted ∧ out.stack = cfg.stack ∧
        out.tapes.workTapeSymbols tapes.status = some answer.isSome ∧
        (∀ word, answer = some word → ∀ j : ℕ,
          out.tapes.workTapes tapes.left (out.tapes.workTapePos tapes.left + (j : ℤ)) =
            word[j]?) ∧
        out.tapes.workTapePos =
          (if answer.isSome then Function.update cfg.tapes.workTapePos tapes.left
            (cfg.tapes.workTapePos tapes.left + 1) else cfg.tapes.workTapePos) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        ∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  let valid := (cfg.tapes.workTapeSymbols tapes.left == some true)
  have hv : valid = answer.isSome := by
    have h := hword 0
    cases answer <;> simpa [valid, Cfg.workTapeSymbols, MultiTapeTM.encBits_apply] using
      congrArg (· == some true) h
  let act : Turing.Action k Bool Unit :=
    ⟨0, fun i => (if i = tapes.status then some (some valid) else none,
      if valid && i == tapes.left then 1 else 0), none, none⟩
  let out : AuxPDA.Cfg k Bool Bool Unit input := ⟨act.apply cfg.tapes, cfg.stack⟩
  refine ⟨out, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [runBranch_cons, step?, actions, hstate, prepareOrAnswer, List.getElem?_cons_zero,
      Option.bind_some, AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some,
      runBranch_nil, valid, act, out]
  · simp [out, act, Turing.Action.apply, Cfg.workTapeSymbols, hdisjoint.symm, hv]
  · rintro word rfl j
    have hn : ((j + 1 : ℕ) : ℤ) = 1 + j := by push_cast; omega
    simpa only [out, act, Turing.Action.apply, hdisjoint, ite_false, hv, Option.isSome_some,
      beq_self_eq_true, Bool.and_self, ite_true, hn, SignType.coe_one, Int.add_assoc,
      MultiTapeTM.encOption_some, MultiTapeTM.encBits_apply, List.getElem?_cons_succ] using
      hword (j + 1)
  · funext i
    cases answer <;> by_cases hi : i = tapes.left <;>
      simp [out, act, Turing.Action.apply, hv, hi]
  · exact moveInputPos_zero _
  · simp [out, act, Turing.Action.apply]
  · intro i hi
    funext z
    change (act.apply cfg.tapes).workTapes i z = _
    rw [Turing.Action.apply_workTapes_eq_ite]
    simp [act, hi]

/-- Interpret a buffered optional frame at its first cell, then either push it or reject. -/
def transferOrAnswer (tapes : GateVisitTapes k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ Option (Σ _ : Bool, Unit)) :=
  (prepareOrAnswer tapes).seq (orTransfer tapes)

private theorem transferOrAnswer_actions_length_le_one (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ Option (Σ _ : Bool, Unit)) input) :
    ((transferOrAnswer tapes).actions cfg).length ≤ 1 := by
  apply seq_actions_length_le_one
  · intro c
    cases hc : c.tapes.state <;> simp [actions, hc, prepareOrAnswer]
  · intro c
    rcases hc : c.tapes.state with _ | (_ | ⟨valid, q⟩)
    · simp [actions, hc]
    · simp [actions, hc, orTransfer, dispatch]
    · cases valid <;> cases hw : c.tapes.workTapeSymbols tapes.left <;>
        simp [actions, hc, orTransfer, dispatch, pushWorkWord, finishGateLeaf, hw]

/-- The tagged result of a query selects a stack transfer. A present child is pushed above the
old stack and its head moves to the closing blank. An absent result leaves the stack and heads
unchanged. The status is the only work tape whose contents may change. -/
theorem transferOrAnswer_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (child : Option (Fin N)) (pending : List (Fin N))
    (hstate : cfg.tapes.state = some ()) (hdisjoint : tapes.left ≠ tapes.status)
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j : ℕ,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (MultiTapeTM.encOption MultiTapeTM.encBits
          (child.map fun g => (finWord g).reverse))[j]?) :
    ∃ out, (transferOrAnswer tapes).runBranch (Sequential.left (orTransfer tapes) cfg)
        (0 :: if child.isSome then 0 :: List.replicate (N.size + 1) 0 else [0, 0]) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update cfg.tapes.workTapePos tapes.left
            (cfg.tapes.workTapePos tapes.left + (N.size : ℤ) + 1) else cfg.tapes.workTapePos) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        ∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  obtain ⟨mid, hmid, hmhalt, hmstack, hflag, hframe, hmheads, hminput, hmoutput, hmwork⟩ :=
    prepareOrAnswer_runBranch tapes cfg _ hstate hdisjoint hword
  cases child with
  | none =>
    have hfalse : (mid.tapes.workTapeSymbols tapes.status).getD false = false := by
      simp [hflag]
    obtain ⟨out, hrun, hh, hstack', hstatus, hheads, hinput, houtput, hwork⟩ :=
      orTransfer_rejected tapes mid hfalse
    have hr := Sequential.runBranch_append (prepareOrAnswer tapes) (orTransfer tapes)
      hmid hmhalt hrun
    exact ⟨Sequential.right out, hr, Option.map_eq_none_iff.mpr hh,
      hstack'.trans (hmstack.trans hstack), hstatus, hheads.trans hmheads,
      hinput.trans hminput, houtput.trans hmoutput, fun i hi => (hwork i hi).trans (hmwork i hi)⟩
  | some g =>
    obtain ⟨out, hrun, hh, hstack', hstatus, hheads, hinput, houtput, hwork⟩ :=
      orTransfer_accepted tapes mid g pending hdisjoint
      (by simpa only [Option.map_some, Option.isSome_some] using hflag)
      (hmstack.trans hstack) (fun j _ => hframe _ rfl j)
    have hr := Sequential.runBranch_append (prepareOrAnswer tapes) (orTransfer tapes)
      hmid hmhalt hrun
    refine ⟨Sequential.right out, hr, Option.map_eq_none_iff.mpr hh, hstack', hstatus, ?_,
      hinput.trans hminput, houtput.trans hmoutput,
      fun i hi => (congrFun hwork i).trans (hmwork i hi)⟩
    change out.tapes.workTapePos = _
    have hp : mid.tapes.workTapePos = Function.update cfg.tapes.workTapePos tapes.left
        (cfg.tapes.workTapePos tapes.left + 1) := hmheads
    rw [hheads, hp, Function.update_self, Function.update_idem]
    simp [add_right_comm]

open MultiTapeTM in
/-- Consume the buffered output of a deterministic OR-child check. The composed machine
has a unique complete trace, and its transfer preserves the non-status tape contents,
physical input cursor and output left by the check. Transferring the answer enlarges the
work-head bound of the check by at most the frame width plus three. -/
theorem transferOrAnswer_after_runBranch {State : Type}
    (check : CountingAuxPDA k Bool Bool State)
    (hdet : ∀ cfg : AuxPDA.Cfg k Bool Bool State input, (check.actions cfg).length ≤ 1)
    (tapes : GateVisitTapes k) (child : Option (Fin N)) (pending : List (Fin N))
    (hstatus : tapes.left ≠ tapes.status)
    {start done : AuxPDA.Cfg k Bool Bool State input} {indices : List ℕ}
    (hrun : check.runBranch start indices = some done) (hdone : done.Halted)
    (hstack : done.stack = pendingGateBits pending)
    (hword : ∀ j : ℕ,
      done.tapes.workTapes tapes.left (done.tapes.workTapePos tapes.left + (j : ℤ)) =
        (encOption encBits
          (child.map fun g => (finWord g).reverse))[j]?) :
    let machine := check.seq (transferOrAnswer tapes)
    let entry := Sequential.left (transferOrAnswer tapes) start
    let suffix := 0 :: if child.isSome then 0 :: List.replicate (N.size + 1) 0 else [0, 0]
    let trace := indices ++ suffix
    machine.HaltsWithin trace.length entry ∧ (∃ out, machine.runBranch entry trace = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update done.tapes.workTapePos tapes.left
            (done.tapes.workTapePos tapes.left + (N.size : ℤ) + 1) else done.tapes.workTapePos) ∧
        out.tapes.inputPos = done.tapes.inputPos ∧ out.tapes.output = done.tapes.output ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = done.tapes.workTapes i) ∧
        ∀ js target, machine.runBranch entry js = some target → target.Halted → js = trace) ∧
      ∀ {r : ℕ}, (∀ choices out, check.runBranch start choices = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ)) →
        ∀ choices out, machine.runBranch entry choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (r + (N.size + 3) : ℕ) := by
  let next : AuxPDA.Cfg k Bool Bool Unit input := ⟨done.tapes.withState (some ()), done.stack⟩
  obtain ⟨out, hrun', hhalt, hstack', hflag, hheads, hinput, houtput, hwork⟩ :=
    transferOrAnswer_runBranch tapes next child pending rfl hstatus hstack hword
  dsimp only
  have htransfer : (transferOrAnswer tapes).runBranch
      (Sequential.start (transferOrAnswer tapes) done)
      (0 :: if child.isSome then 0 :: List.replicate (N.size + 1) 0 else [0, 0]) =
        some out := by
    simpa only [Sequential.left, Sequential.start, next, Cfg.mapState, Cfg.withState,
      transferOrAnswer, seq_q₀, prepareOrAnswer, Option.elim_some] using hrun'
  have hfull := Sequential.runBranch_append check (transferOrAnswer tapes) hrun hdone htransfer
  have hh : (Sequential.right (First := State) out).Halted := Option.map_eq_none_iff.mpr hhalt
  let transfer := transferOrAnswer tapes
  have htdet := transferOrAnswer_actions_length_le_one (input := input) tapes
  have hboth := seq_actions_length_le_one check transfer hdet htdet
  refine ⟨haltsWithin_of_runBranch_of_actions_length_le_one _ hboth hfull hh,
    ⟨_, hfull, hh, hstack', hflag, hheads, hinput, houtput, hwork, ?_⟩, ?_⟩
  · exact fun _ _ hr ht => runBranch_unique_of_actions_length_le_one _ hboth hr hfull ht hh
  · intro r hpos choices final hr
    have hc := haltsWithin_of_runBranch_of_actions_length_le_one transfer htdet htransfer hhalt
    exact Sequential.abs_workTapePos_le_of_short_second check transfer hdet hrun hdone hpos
      (hc.mono (by cases child <;> simp)) hr

/-- The internal states of each gate case. The OR case guesses, checks, and then dispatches
to a transfer or a rejecting halt. -/
abbrev GateCaseState (Check : Type) : GateKind Unit → Type
  | .leaf _ | .and (.unary _) => Unit
  | .and (.binary _ _) => Unit ⊕ Unit
  | .or => Unit ⊕ (Check ⊕ (Unit ⊕ Option (Σ _ : Bool, Unit)))

/-- Handle a gate kind after inspection. The AND cases push their prepared child frames with
the left child on top. The OR case guesses a marked word, checks it, and interprets the buffered
optional child frame. -/
def gateVisitCase (tapes : GateVisitTapes k) {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) :
    (kind : GateKind Unit) → CountingAuxPDA k Bool Bool (GateCaseState Check kind)
  | .leaf b => finishGateLeaf tapes b
  | .and (.unary _) => pushWorkWord tapes.left
  | .and (.binary _ _) => (pushWorkWord tapes.right).seq (pushWorkWord tapes.left)
  | .or => (guessWorkWord tapes.guess).seq (orCheck.seq (transferOrAnswer tapes))

open MultiTapeCTM.GuessMachine in
/-- A uniform bound on the completed continuation for each guessed word bounds every
branch of the OR visit. The marked guess contributes one occurrence per bit and one halt. -/
theorem gateVisitCase_or_haltsWithin {Check : Type} (tapes : GateVisitTapes k)
    (check : CountingAuxPDA k Bool Bool Check)
    (hdet : ∀ cfg : AuxPDA.Cfg k Bool Bool Check input, (check.actions cfg).length ≤ 1)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (width fuel : ℕ)
    (hstate : cfg.tapes.state = some ())
    (hmarks : ∀ j < width, (cfg.tapes.workTapes tapes.guess
      (cfg.tapes.workTapePos tapes.guess + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tapes.guess (cfg.tapes.workTapePos tapes.guess + (width : ℤ)) =
      none)
    (hvisit : ∀ word : List Bool, word.length = width → ∃ suffix out, suffix.length ≤ fuel ∧
      (gateVisitCase tapes check .or).runBranch
        (Sequential.left (check.seq (transferOrAnswer tapes)) cfg) (trace word ++ suffix) =
          some out ∧ out.Halted) :
    (gateVisitCase tapes check .or).HaltsWithin (width + 1 + fuel)
      (Sequential.left (check.seq (transferOrAnswer tapes)) cfg) := by
  let guesser := guessWorkWord (StackSym := Bool) tapes.guess
  let continuation := check.seq (transferOrAnswer tapes)
  have hfirst := guessWorkWord_haltsWithin tapes.guess cfg width hstate hmarks hblank
  change (guesser.seq continuation).HaltsWithin _ _
  apply Sequential.haltsWithin_left guesser continuation hfirst
  intro before middle hrun hh
  have hmem : before ∈ guesser.branches (width + 1) cfg :=
    (mem_branches_iff _ _ _ _).mpr ⟨hfirst.length_le hrun, middle, hrun, hh⟩
  obtain ⟨word, hlen, rfl⟩ :=
    (guessWorkWord_mem_branches tapes.guess cfg width hstate hmarks hblank before).mp hmem
  obtain ⟨suffix, out, ht, hvisit', ho⟩ := hvisit word hlen
  change (guesser.seq continuation).runBranch
    (Sequential.left continuation cfg) (trace word ++ suffix) = some out at hvisit'
  rw [Sequential.runBranch_suffix guesser continuation hrun hh, Option.map_eq_some_iff] at hvisit'
  obtain ⟨final, hr, rfl⟩ := hvisit'
  have hboth := seq_actions_length_le_one check (transferOrAnswer tapes)
    hdet (transferOrAnswer_actions_length_le_one tapes)
  exact (haltsWithin_of_runBranch_of_actions_length_le_one continuation hboth hr
    (Option.map_eq_none_iff.mp ho)).mono ht

open MultiTapeTM in
/-- Rewind the freshly written child word and pass it with the parent to a packed query. -/
noncomputable def packedOrCheck {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) :=
  (rewindAuxWorkWord (e 3)).seq (packedPrefixQuery tm layout e Bool)

open MultiTapeTM in
/-- Rewinding and running the packed OR query offer at most one transition per configuration. -/
theorem packedOrCheck_actions_length_le_one {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N)
    (cfg : AuxPDA.Cfg N Bool Bool _ input) :
    ((packedOrCheck tm layout e).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (rewindAuxWorkWord (e 3)) (packedPrefixQuery tm layout e Bool)
    (rewindAuxWorkWord_actions_length_le_one (e 3))
    (packedPrefixQuery_actions_length_le_one tm layout e) cfg

open MultiTapeTM MultiTapeCTM.GuessMachine in
/-- A native OR visit with a specified guess uses that word's occurrence trace, then follows
a unique continuation. The continuation rewinds the word and runs the packed check. A present
answer pushes its child over the pending stack and advances the child head over the tag and
frame. An absent answer sets the rejecting flag and leaves all heads where the query left them. -/
theorem gateVisitCase_or_packed_runBranch {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) (tapes : GateVisitTapes N)
    (hguess : tapes.guess = e 3) (hstatus : tapes.left ≠ tapes.status)
    (parent marks guess : List Bool) (hlen : marks.length = guess.length)
    {gateCount : ℕ} (child : Option (Fin gateCount)) (pending : List (Fin gateCount))
    (otherTapes : Fin N → ℤ → Option Bool) (otherHeads : Fin N → ℤ) :
    let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
    let registers (word : List Bool) := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], parent, [], word] origins origins [])
    let entry := embed e (registers marks) otherTapes otherHeads
    let query := packedPrefixQuery tm layout e Bool
    let queryStart : AuxPDA.Cfg N Bool Bool _ input :=
      ⟨(embed e (registers guess) otherTapes otherHeads).withState (some query.q₀),
        pendingGateBits pending⟩
    let check := packedOrCheck tm layout e
    let start : AuxPDA.Cfg N Bool Bool Unit input :=
      ⟨entry.withState (some ()), pendingGateBits pending⟩
    let continuation := check.seq (transferOrAnswer tapes)
    let machine := gateVisitCase tapes check .or
    ∀ {queryTrace result},
      query.runBranch queryStart queryTrace = some result →
      result.Halted → result.stack = pendingGateBits pending →
      (∀ j : ℕ, result.tapes.workTapes tapes.left (result.tapes.workTapePos tapes.left + (j : ℤ)) =
        (encOption encBits
          (child.map fun g => (finWord g).reverse))[j]?) →
      (∃ tail out, machine.runBranch (Sequential.left continuation start) (trace guess ++ tail) =
        some out ∧ out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        tail.length ≤ guess.length + 2 + queryTrace.length + (gateCount.size + 3) ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update result.tapes.workTapePos tapes.left
            (result.tapes.workTapePos tapes.left + (gateCount.size : ℤ) + 1)
            else result.tapes.workTapePos) ∧
        out.tapes.inputPos = result.tapes.inputPos ∧ out.tapes.output = result.tapes.output ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = result.tapes.workTapes i) ∧
        ∀ js target, machine.runBranch (Sequential.left continuation start) (trace guess ++ js) =
          some target → target.Halted → js = tail) ∧
      ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ js out, query.runBranch queryStart js = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ js out, machine.runBranch (Sequential.left continuation start) (trace guess ++ js) =
          some out → ∀ i, |out.tapes.workTapePos i| ≤
            (max (r + (2 * guess.length + 3)) q + (gateCount.size + 3) : ℕ) := by
  dsimp only
  intro queryTrace result hquery hhalt hstack hword
  let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
  let registers (word : List Bool) := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], parent, [], word] origins origins [])
  let entry := embed e (registers marks) otherTapes otherHeads
  let ready := embed e (registers guess) otherTapes otherHeads
  let start : AuxPDA.Cfg N Bool Bool Unit input :=
    ⟨entry.withState (some ()), pendingGateBits pending⟩
  let guessed : AuxPDA.Cfg N Bool Bool Unit input :=
    ⟨{ ready with workTapePos := Function.update ready.workTapePos (e 3) (guess.length : ℤ) },
      start.stack⟩
  have hhead : start.tapes.workTapePos (e 3) = 0 := by
    change entry.workTapePos (e 3) = 0
    rw [embed_workTapePos_embed]
    rfl
  have hmarks : start.tapes.workTapes (e 3) = tapeOfList marks := by
    change entry.workTapes (e 3) = tapeOfList marks
    rw [embed_workTapes_embed]
    simp [registers, origins, FreezeInput.atPos, tapesCfg]
  have hm (j : ℕ) (hj : j < guess.length) : (start.tapes.workTapes (e 3)
      (start.tapes.workTapePos (e 3) + (j : ℤ))).isSome := by
    rw [hhead, hmarks, zero_add, tapeOfList_ofNat, List.getElem?_eq_getElem (hlen.symm ▸ hj)]
    rfl
  have hb : start.tapes.workTapes (e 3) (start.tapes.workTapePos (e 3) + (guess.length : ℤ)) =
      none := by
    rw [hhead, hmarks, zero_add, tapeOfList_ofNat, List.getElem?_eq_none_iff, hlen]
  have htapes : Function.update entry.workTapes (e 3) (tapeOfList guess) = ready.workTapes := by
    funext i
    by_cases hi : i = e 3
    · subst i
      rw [Function.update_self, embed_workTapes_embed]
      simp [registers, origins, FreezeInput.atPos, tapesCfg]
    · rw [Function.update_of_ne hi]
      by_cases hi' : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi'
        have hj : j ≠ 3 := fun h => hi (congrArg e h)
        unfold entry ready
        rw [embed_workTapes_embed, embed_workTapes_embed]
        fin_cases j <;> first | rfl | exact (hj rfl).elim
      · unfold entry ready
        rw [embed_workTapes_of_notMem_range _ _ _ _ hi',
          embed_workTapes_of_notMem_range _ _ _ _ hi']
  have hg : (guessWorkWord tapes.guess).runBranch start (trace guess) = some guessed := by
    rw [hguess]
    have hr := guessWorkWord_runBranch (e 3) start guess rfl hm hb
    rw [hhead, hmarks, CopyBlock.writeBlock_tapeOfList marks guess hlen] at hr
    change _ = some (⟨{ entry with
      state := none
      workTapes := Function.update entry.workTapes (e 3) (tapeOfList guess)
      workTapePos := Function.update entry.workTapePos (e 3) (0 + (guess.length : ℤ)) },
      start.stack⟩ : AuxPDA.Cfg N Bool Bool Unit input) at hr
    rw [htapes, zero_add] at hr
    exact hr
  let query := packedPrefixQuery tm layout e Bool
  let rewind := rewindAuxWorkWord (Symbol := Bool) (StackSym := Bool) (e 3)
  have hraw : guessed.tapes.workTapes (e 3) = tapeOfList guess := by
    change ready.workTapes (e 3) = _
    rw [embed_workTapes_embed]
    simp [registers, origins, FreezeInput.atPos, tapesCfg]
  have hpos : guessed.tapes.workTapePos (e 3) = guess.length := Function.update_self _ _ _
  obtain ⟨revTrace, ⟨hrevLen, hrev⟩, _⟩ :=
    rewindAuxWorkWord_runBranch (e 3) guessed guess guess.length hraw hpos le_rfl
  have hsingle : Function.update guessed.tapes.workTapePos (e 3) 0 = ready.workTapePos := by
    change Function.update (Function.update ready.workTapePos (e 3) (guess.length : ℤ))
      (e 3) 0 = ready.workTapePos
    rw [Function.update_idem, ← show ready.workTapePos (e 3) = 0 from hhead,
      Function.update_eq_self]
  have hre : rewind.runBranch (Sequential.start rewind guessed) revTrace =
      some ⟨ready.withState none, start.stack⟩ := by
    change rewind.runBranch (Sequential.start rewind guessed) revTrace =
      some ⟨{ guessed.tapes.withState none with
        workTapePos := Function.update guessed.tapes.workTapePos (e 3) 0 }, guessed.stack⟩ at hrev
    rw [hsingle] at hrev
    exact hrev
  have hcheck := Sequential.runBranch_append rewind query hre rfl hquery
  have hchalt : (Sequential.right (First := RewindWorkState) result).Halted :=
    Option.map_eq_none_iff.mpr hhalt
  obtain ⟨_, ⟨out, hout, ho, hs, hf, hheads, hinput, houtput, hwork, hu⟩, htailSpace⟩ :=
    transferOrAnswer_after_runBranch
    (packedOrCheck tm layout e) (packedOrCheck_actions_length_le_one tm layout e)
    tapes child pending hstatus hcheck hchalt hstack hword
  let continuation := (packedOrCheck tm layout e).seq (transferOrAnswer tapes)
  let transferTrace := 0 :: if child.isSome then 0 :: List.replicate (gateCount.size + 1) 0
    else [0, 0]
  let tail := (revTrace ++ queryTrace) ++ transferTrace
  have hstart : Sequential.start continuation guessed =
      Sequential.left (transferOrAnswer tapes)
        (Sequential.left query (Sequential.start rewind guessed)) := by
    simp only [continuation, Sequential.start, Sequential.left, Cfg.mapState, Cfg.withState,
      seq_q₀, Option.elim_some, packedOrCheck, rewind]
  have hout' : continuation.runBranch (Sequential.start continuation guessed) tail =
      some out := by
    rw [hstart]
    exact hout
  have hall := Sequential.runBranch_append (guessWorkWord tapes.guess) continuation hg rfl hout'
  have htransferLen : transferTrace.length ≤ gateCount.size + 3 := by
    cases child <;> simp [transferTrace]
  have htailLen : tail.length ≤ guess.length + 2 + queryTrace.length + (gateCount.size + 3) := by
    simp only [tail, List.length_append]
    omega
  refine ⟨⟨tail, _, hall, Option.map_eq_none_iff.mpr ho, hs, hf, htailLen,
    hheads, hinput, houtput, hwork, ?_⟩, ?_⟩
  · intro js target hr ht
    change ((guessWorkWord tapes.guess).seq continuation).runBranch
      (Sequential.left continuation start) (trace guess ++ js) = some target at hr
    rw [Sequential.runBranch_suffix _ continuation hg rfl, Option.map_eq_some_iff] at hr
    obtain ⟨tailOut, hr, rfl⟩ := hr
    exact hu js tailOut (hstart ▸ hr) (Option.map_eq_none_iff.mp ht)
  · intro r q hentryPos hqueryPos js target hr i
    have hguessLen : (trace guess).length ≤ guess.length + 1 := (length_trace guess).le
    have hafterGuess := abs_workTapePos_le_of_length_le hg hentryPos hguessLen
    have hcheckPos (choices result) (h : (packedOrCheck tm layout e).runBranch
        (Sequential.left query (Sequential.start rewind guessed)) choices = some result) :
        ∀ i, |result.tapes.workTapePos i| ≤ (max (r + (2 * guess.length + 3)) q : ℕ) := by
      have hrecover (idx result) (hrun : query.runBranch
          (Sequential.start query (⟨ready.withState (none : Option RewindWorkState), start.stack⟩ :
            AuxPDA.Cfg N Bool Bool _ input)) idx = some result) :
          ∀ i, |result.tapes.workTapePos i| ≤ (q : ℤ) := hqueryPos idx result hrun
      have hb := Sequential.abs_workTapePos_le_of_deterministic_first rewind query
        (rewindAuxWorkWord_actions_length_le_one (e 3)) hre rfl hrevLen hafterGuess hrecover h
      intro i
      convert hb i using 1
      omega
    change ((guessWorkWord tapes.guess).seq continuation).runBranch
      (Sequential.left continuation start) (trace guess ++ js) = some target at hr
    rw [Sequential.runBranch_suffix _ continuation hg rfl, Option.map_eq_some_iff] at hr
    obtain ⟨tailOut, hr, rfl⟩ := hr
    exact htailSpace hcheckPos js tailOut (hstart ▸ hr) i

open MultiTapeCTM.GuessMachine in
private theorem orVisitSuccessEquiv {State : Type} {count fuel : ℕ}
    (machine : CountingAuxPDA N Bool Bool State) (entry : AuxPDA.Cfg N Bool Bool State input)
    (status : Fin N) (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (parent : Fin count) (pending : List (Fin count))
    (hclock : machine.HaltsWithin fuel entry)
    (hvisit : ∀ guess : List Bool, guess.length = count.size →
      let child := C.replayOrChild parent guess
      ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols status = some child.isSome ∧
        ∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
          target.Halted → js = tail)
    (hclass : ∀ indices out, machine.runBranch entry indices = some out → out.Halted →
      ∃ guess tail, guess.length = count.size ∧ indices = trace guess ++ tail ∧
        out.tapes.workTapeSymbols status = some (C.replayOrChild parent guess).isSome) :
    let successes := (machine.branches fuel entry).filter fun indices =>
      (machine.runBranch entry indices).any
        (fun out => out.tapes.workTapeSymbols status == some true)
    ∃ branches : {child : Fin count // C.orChild parent child} ≃ ↥successes,
      ∀ child, ∃ tail out, (branches child).val =
        trace (finWord child.val) ++ tail ∧
        machine.runBranch entry (branches child).val = some out ∧
        out.stack = pendingGateBits (child.val :: pending) := by
  classical
  let successes := (machine.branches fuel entry).filter fun indices =>
    (machine.runBranch entry indices).any (fun out => out.tapes.workTapeSymbols status == some true)
  let Child := {child : Fin count // C.orChild parent child}
  let word (child : Child) := finWord child.val
  have hlen (child : Child) : (word child).length = count.size :=
    length_finWord child.val
  have hchild (child : Child) : C.replayOrChild parent (word child) = some child.val :=
    (C.replayOrChild_eq_some_iff parent child.val _).mpr
      ⟨(decodeFinWord_eq_some_iff _ _).mpr rfl, child.property⟩
  have heach (child : Child) :
      ∃ tail out, machine.runBranch entry (trace (word child) ++ tail) = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (child.val :: pending) ∧
        out.tapes.workTapeSymbols status = some true ∧
        ∀ js target, machine.runBranch entry (trace (word child) ++ js) = some target →
          target.Halted → js = tail := by
    have h := hvisit (word child) (hlen child)
    dsimp only at h
    simpa only [hchild child, Option.toList_some, List.singleton_append, Option.isSome_some]
      using h
  choose tail out hr hh hs hf hu using heach
  let follow (child : Child) : ↥successes :=
    ⟨trace (word child) ++ tail child, Finset.mem_filter.mpr
      ⟨(machine.mem_branches_iff _ _ _).mpr
        ⟨hclock.length_le (hr child), out child, hr child, hh child⟩,
        by simp [hr child, hf child]⟩⟩
  have hprefix (child : Child) : (follow child).val.take (count.size + 1) = trace (word child) := by
    have h := (length_trace (word child)).trans (congrArg (· + 1) (hlen child))
    change (trace (word child) ++ tail child).take (count.size + 1) = _
    rw [← h, List.take_append_of_le_length le_rfl, List.take_length]
  have hinj : Function.Injective follow := by
    intro a b hab
    have htr : trace (word a) = trace (word b) :=
      (hprefix a).symm.trans (hab ▸ hprefix b)
    have he := congrArg (C.replayOrChild parent) (trace_injective htr)
    rw [hchild a, hchild b] at he
    exact Subtype.ext (Option.some.inj he)
  have hsurj : Function.Surjective follow := by
    intro branch
    obtain ⟨hm, hsuc⟩ := Finset.mem_filter.mp branch.property
    obtain ⟨_, result, hrun, hhalt⟩ := (machine.mem_branches_iff _ _ _).mp hm
    have hstatus : result.tapes.workTapeSymbols status = some true := by
      simpa [hrun] using hsuc
    obtain ⟨guess, suffix, _, htrace, hflag⟩ := hclass branch.val result hrun hhalt
    cases hchoice : C.replayOrChild parent guess with
    | none => simp [hchoice, hstatus] at hflag
    | some child =>
      obtain ⟨hdecode, hedge⟩ := (C.replayOrChild_eq_some_iff parent child guess).mp hchoice
      let g : Child := ⟨child, hedge⟩
      have hw : guess = word g := (decodeFinWord_eq_some_iff _ _).mp hdecode
      have hn : machine.runBranch entry (trace (word g) ++ suffix) = some result := by
        rw [← hw, ← htrace]
        exact hrun
      have ht := hu g suffix result hn hhalt
      refine ⟨g, Subtype.ext ?_⟩
      change trace (word g) ++ tail g = branch.val
      rw [← ht, ← hw, htrace]
  exact ⟨Equiv.ofBijective follow ⟨hinj, hsurj⟩,
    fun child => ⟨tail child, out child, rfl, hr child, hs child⟩⟩

open MultiTapeTM MultiTapeCTM.GuessMachine in
/-- Lift a uniform clock for the buffered OR-child query to the full native gate visit.
Every fixed-width word has one complete continuation, with the decoded OR child pushed
on success and the pending stack preserved on failure. The clock adds the costs of
guessing, rewinding, packing, framing and transferring the answer. Every completed
trace starts with the occurrence trace of one fixed-width word. The successful traces
are in bijection with the OR children and each trace pushes its corresponding child.
Every occurrence prefix stays within the query's work-head bound enlarged by the linear
cost of preparation and transfer. The marked guess interval can contain any word of the
required width, including the guess retained from a previous visit. -/
theorem gateVisitCase_or_of_prefixQuery {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) (tapes : GateVisitTapes N)
    (hshared : e 0 = layout (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), layout i.castSucc ∉ Set.range e)
    (hguess : tapes.guess = e 3) (hleft : tapes.left = layout (Fin.last k).castSucc)
    (hstatus : tapes.left ≠ tapes.status) {count : ℕ}
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (parent : Fin count) (pending : List (Fin count))
    (marks : List Bool) (hmarks : marks.length = count.size)
    (otherTapes : Fin N → ℤ → Option Bool) (otherHeads : Fin N → ℤ)
    (hblank : ∀ i : Fin (k + 1), otherTapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), otherHeads (layout i.castSucc) = 0)
    (queryClock : ℕ)
    (hquery : ∀ guess : List Bool, guess.length = count.size →
      let parentWord := finWord parent
      let pre := frame (encPair encBits encBits (parentWord, guess))
      let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
      let init := InputPrefix.config pre (tm.initCfg (pre ++ input))
      let answer := encOption encBits (C.replayOrFrame parent guess)
      let done := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
        (Function.update (fun _ => []) (Fin.last k) answer) [])
      ∃ indices, indices.length ≤ queryClock ∧
        (prefixQuery tm layout).runBranch
          ⟨embed layout init ready.workTapes ready.workTapePos, pendingGateBits pending⟩
          indices = some ⟨embed layout done ready.workTapes ready.workTapePos,
            pendingGateBits pending⟩) :
    let parentWord := finWord parent
    let queryEntry (guess : List Bool) : AuxPDA.Cfg N Bool Bool _ input :=
      let pre := frame (encPair encBits encBits (parentWord, guess))
      let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
      ⟨embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input)))
        ready.workTapes ready.workTapePos, pendingGateBits pending⟩
    let reply (guess : List Bool) :=
      let pre := frame (encPair encBits encBits (parentWord, guess))
      let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
      let words := Function.update (fun _ => []) (Fin.last k)
        (encOption encBits (C.replayOrFrame parent guess))
      embed layout (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) words []))
        ready.workTapes ready.workTapePos
    let data := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], parentWord, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
    let start : AuxPDA.Cfg N Bool Bool Unit input :=
      ⟨(embed e data otherTapes otherHeads).withState (some ()), pendingGateBits pending⟩
    let check := packedOrCheck tm layout e
    let machine := gateVisitCase tapes check .or
    let entry := Sequential.left (check.seq (transferOrAnswer tapes)) start
    machine.HaltsWithin (31 * count.size + 47 + queryClock) entry ∧
      (∀ guess : List Bool, guess.length = count.size →
        let child := C.replayOrChild parent guess
        ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
          out.stack = pendingGateBits (child.toList ++ pending) ∧
          out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
          ∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
            target.Halted → js = tail) ∧
      (∀ indices out, machine.runBranch entry indices = some out → out.Halted →
        ∃ guess tail, guess.length = count.size ∧ indices = trace guess ++ tail ∧
          let child := C.replayOrChild parent guess
          out.stack = pendingGateBits (child.toList ++ pending) ∧
          out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
          out.tapes.workTapePos =
            (if child.isSome then Function.update (reply guess).workTapePos tapes.left
              (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
          out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
          (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i)) ∧
      let successes := (machine.branches (31 * count.size + 47 + queryClock) entry).filter
        fun indices => (machine.runBranch entry indices).any
          (fun out => out.tapes.workTapeSymbols tapes.status == some true)
      (∃ branches : {child : Fin count // C.orChild parent child} ≃ ↥successes,
        ∀ child, ∃ tail out, (branches child).val =
          trace (finWord child.val) ++ tail ∧
          machine.runBranch entry (branches child).val = some out ∧
          out.stack = pendingGateBits (child.val :: pending)) ∧
      ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ guess, guess.length = count.size → ∀ js out,
          (prefixQuery tm layout).runBranch (queryEntry guess) js = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ js out, machine.runBranch entry js = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (r + (28 * count.size + 41)) q + (count.size + 3) : ℕ) := by
  let parentWord := finWord parent
  let queryEntry (guess : List Bool) : AuxPDA.Cfg N Bool Bool _ input :=
    let pre := frame (encPair encBits encBits (parentWord, guess))
    let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
    ⟨embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input)))
      ready.workTapes ready.workTapePos, pendingGateBits pending⟩
  let reply (guess : List Bool) :=
    let pre := frame (encPair encBits encBits (parentWord, guess))
    let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
    let words := Function.update (fun _ => []) (Fin.last k)
      (encOption encBits (C.replayOrFrame parent guess))
    embed layout (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) words []))
      ready.workTapes ready.workTapePos
  let data := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], parentWord, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  let start : AuxPDA.Cfg N Bool Bool Unit input :=
    ⟨(embed e data otherTapes otherHeads).withState (some ()), pendingGateBits pending⟩
  let check := packedOrCheck tm layout e
  let machine := gateVisitCase tapes check .or
  let entry := Sequential.left (check.seq (transferOrAnswer tapes)) start
  let fuel := 30 * count.size + 46 + queryClock
  have hparent : parentWord.length = count.size :=
    length_finWord parent
  have hvisit (guess : List Bool) (hlen : guess.length = count.size) :
      let child := C.replayOrChild parent guess
      ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧ tail.length ≤ fuel ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update (reply guess).workTapePos tapes.left
            (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
        out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i) ∧
        (∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
          target.Halted → js = tail) ∧
        ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
          (∀ js out, (prefixQuery tm layout).runBranch (queryEntry guess) js = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
          ∀ js out, machine.runBranch entry (trace guess ++ js) = some out → ∀ i,
            |out.tapes.workTapePos i| ≤
            (max (r + (28 * count.size + 41)) q + (count.size + 3) : ℕ) := by
    let child := C.replayOrChild parent guess
    let answer := encOption encBits (C.replayOrFrame parent guess)
    let pre := frame (encPair encBits encBits (parentWord, guess))
    let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
    let answerCfg := wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) []
    let done := embed layout (InputPrefix.config pre answerCfg) ready.workTapes ready.workTapePos
    obtain ⟨indices, hindices, hrun⟩ := hquery guess hlen
    have hhalt : done.Halted := (InputPrefix.config_halted_iff pre answerCfg).mpr rfl
    obtain ⟨hc, ⟨_, ⟨checked, hcheck, hh, htapes, hp, hs, hpos, hout⟩, _⟩, hpackedSpace⟩ :=
      packedPrefixQuery_runBranch (input := input) tm layout e hshared hsep parentWord guess
        otherTapes otherHeads hblank hhead (pendingGateBits pending) hrun hhalt
    have hword (j : ℕ) : checked.tapes.workTapes tapes.left
        (checked.tapes.workTapePos tapes.left + (j : ℤ)) = answer[j]? := by
      rw [htapes, hp, hleft]
      change done.workTapes (layout (Fin.last k).castSucc)
        (done.workTapePos (layout (Fin.last k).castSucc) + (j : ℤ)) = _
      rw [embed_workTapes_embed, embed_workTapePos_embed, InputPrefix.config_workTapes,
        InputPrefix.config_workTapePos]
      simp only [answerCfg, wordsCfg, zero_add, Function.update_self, tapeOfList_ofNat]
    have ha : answer = encOption encBits (child.map fun g =>
        (finWord g).reverse) :=
      congrArg (encOption encBits) (C.replayOrFrame_eq_map_child parent guess)
    simp only [ha] at hword
    have hm : marks.length = guess.length := hmarks.trans hlen.symm
    obtain ⟨⟨tail, out, hr, ho, hs', hf, ht, hfheads, hfpos, hfout, hfwork, hu⟩, hspace⟩ :=
      gateVisitCase_or_packed_runBranch
      tm layout e tapes hguess hstatus parentWord marks guess hm child pending
      otherTapes otherHeads hcheck hh hs hword
    have hsteps := hc.length_le hcheck
    rw [length_encPair, length_frame, encBits_apply, encBits_apply, hparent, hlen] at hsteps
    have htail : tail.length ≤ fuel := by
      dsimp only [fuel]
      omega
    have hleftPos : done.workTapePos tapes.left = 0 := by
      rw [hleft, embed_workTapePos_embed, InputPrefix.config_workTapePos]
      rfl
    have hphysical := InputPrefix.config_wordsCfg (input := input) pre (frame_ne_nil _)
      (none : Option Q) (Function.update (fun _ => []) (Fin.last k) answer) []
    have hzero : done.inputPos = 0 := congrArg Cfg.inputPos hphysical
    have hnil : done.output = [] := congrArg Cfg.output hphysical
    refine ⟨tail, out, hr, ho, hs', hf, htail, ?_, hfpos.trans (hpos.trans hzero),
      hfout.trans (hout.trans hnil), fun i hi => (hfwork i hi).trans (congrFun htapes i), hu, ?_⟩
    · rw [hfheads, hp, hleftPos, zero_add]
      rfl
    · intro r q hstart hquerySpace js result hexec i
      have he : (encPair encBits encBits (parentWord, guess)).length = 3 * count.size + 1 := by
        rw [length_encPair, encBits_apply, encBits_apply, hparent, hlen]
        omega
      have hb := hspace hstart (hpackedSpace hstart hquerySpace) js result hexec i
      have hshift : (frame parentWord).length = 2 * count.size + 1 := by
        rw [length_frame, hparent]
      rw [he, hshift, hlen, hparent] at hb
      have hclock : r + (6 * count.size + 15 +
          (2 * count.size + 1 + 1 + (2 * count.size + 1 + 2))) +
          (6 * (3 * count.size + 1) + 15) = r + (28 * count.size + 41) := by omega
      rw [hclock, max_eq_right (le_trans (by omega : r + (2 * count.size + 3) ≤
        r + (28 * count.size + 41)) (le_max_left _ _))] at hb
      exact hb
  have hp : start.tapes.workTapePos tapes.guess = 0 := by
    rw [hguess]
    change (embed e data otherTapes otherHeads).workTapePos (e 3) = 0
    rw [embed_workTapePos_embed]
    rfl
  have hmarkers : start.tapes.workTapes tapes.guess = tapeOfList marks := by
    rw [hguess]
    change (embed e data otherTapes otherHeads).workTapes (e 3) = _
    rw [embed_workTapes_embed]
    simp [data, FreezeInput.atPos, tapesCfg]
  have hmarked (j : ℕ) (hj : j < count.size) : (start.tapes.workTapes tapes.guess
      (start.tapes.workTapePos tapes.guess + (j : ℤ))).isSome := by
    rw [hp, hmarkers, zero_add, tapeOfList_ofNat,
      List.getElem?_eq_getElem (hmarks.symm ▸ hj)]
    rfl
  have hend : start.tapes.workTapes tapes.guess
      (start.tapes.workTapePos tapes.guess + (count.size : ℤ)) = none := by
    rw [hp, hmarkers, zero_add, tapeOfList_ofNat, List.getElem?_eq_none_iff, hmarks]
  have hclock : machine.HaltsWithin (31 * count.size + 47 + queryClock) entry := by
    have hclock := gateVisitCase_or_haltsWithin tapes check
      (packedOrCheck_actions_length_le_one tm layout e) start count.size fuel rfl hmarked hend
      (fun word hlen => by
        obtain ⟨tail, out, hr, hh, _, _, htail, _, _, _, _, _, _⟩ := hvisit word hlen
        exact ⟨tail, out, htail, hr, hh⟩)
    exact hclock.mono (by dsimp only [fuel]; omega)
  have heach (guess : List Bool) (hlen : guess.length = count.size) :
      let child := C.replayOrChild parent guess
      ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        ∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
          target.Halted → js = tail := by
    obtain ⟨tail, out, hr, hh, hs, hf, _, _, _, _, _, hu, _⟩ := hvisit guess hlen
    exact ⟨tail, out, hr, hh, hs, hf, hu⟩
  have hclass {indices out} (hr : machine.runBranch entry indices = some out)
      (ho : out.Halted) :
      ∃ guess tail, guess.length = count.size ∧ indices = trace guess ++ tail ∧
        let child := C.replayOrChild parent guess
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update (reply guess).workTapePos tapes.left
            (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
        out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i) := by
    let guesser := guessWorkWord (StackSym := Bool) tapes.guess
    let continuation := check.seq (transferOrAnswer tapes)
    let halt {S : Type} (cfg : AuxPDA.Cfg N Bool Bool S input) :
        AuxPDA.Cfg N Bool Bool S input := ⟨cfg.tapes.withState none, cfg.stack⟩
    let final := halt (Sequential.start continuation out)
    have hright : Sequential.right (First := Unit) final = out := by
      have hstate : out.tapes.state = none := ho
      exact AuxPDA.Cfg.ext (Cfg.ext hstate.symm rfl rfl rfl rfl) rfl
    have hrun : (guesser.seq continuation).runBranch (Sequential.left continuation start)
          indices = some (Sequential.right final) := hr.trans (congrArg some hright.symm)
    obtain ⟨before, ⟨mid, after, rfl, hbefore, hmid, _⟩, _⟩ :=
      (Sequential.runBranch_eq_some_iff_unique_prefix guesser continuation start final
        rfl indices).mp hrun
    have hguessClock := guessWorkWord_haltsWithin tapes.guess start count.size rfl hmarked hend
    obtain ⟨guess, hlen, rfl⟩ := (guessWorkWord_mem_branches tapes.guess start count.size
      rfl hmarked hend before).mp ((mem_branches_iff _ _ _ _).mpr
        ⟨hguessClock.length_le hbefore, mid, hbefore, hmid⟩)
    obtain ⟨tail, final', hr', _, hs, hf, _, hheads, hpos, hout, hwork, hu, _⟩ :=
      hvisit guess hlen
    have he := hu after out hr ho
    subst after
    rw [hr', Option.some.injEq] at hr
    exact ⟨guess, tail, hlen, rfl, hr ▸ hs, hr ▸ hf, hr ▸ hheads, hr ▸ hpos, hr ▸ hout,
      hr ▸ hwork⟩
  refine ⟨hclock, heach, fun _ _ => hclass, ?_, ?_⟩
  · apply orVisitSuccessEquiv machine entry tapes.status C parent pending hclock heach
    intro indices out hr hh
    obtain ⟨guess, tail, hlen, htrace, _, hf, _, _, _, _⟩ := hclass hr hh
    exact ⟨guess, tail, hlen, htrace, hf⟩
  · intro r q hstart hquerySpace js result hr
    let guesser := guessWorkWord (StackSym := Bool) tapes.guess
    let continuation := check.seq (transferOrAnswer tapes)
    have hg := guessWorkWord_haltsWithin tapes.guess start count.size rfl hmarked hend
    apply Sequential.runBranch_workTapePos guesser continuation start
      (P := fun pos => ∀ i, |pos i| ≤
        (max (r + (28 * count.size + 41)) q + (count.size + 3) : ℕ)) _ _ hr
    · intro js mid h i
      have hb := abs_workTapePos_le_of_length_le h hstart (hg.length_le h) i
      have he : r + (count.size + 1) ≤ r + (28 * count.size + 41) := by omega
      exact hb.trans (Int.ofNat_le.mpr
        (he.trans ((le_max_left _ _).trans (Nat.le_add_right _ _))))
    · intro before mid hb hh after final hf
      obtain ⟨guess, hlen, rfl⟩ := (guessWorkWord_mem_branches tapes.guess start count.size
        rfl hmarked hend before).mp ((mem_branches_iff _ _ _ _).mpr
          ⟨hg.length_le hb, mid, hb, hh⟩)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hvisit guess hlen
      exact hpos hstart (hquerySpace guess hlen) after _
        (Sequential.runBranch_append guesser continuation hb hh hf)

/-- A deterministic inspection and case selection prepend the same trace to each
complete branch of the case. The case receives the full decoded tapes and stack. -/
theorem inspect_dispatch_branches {Inspect Check : Type} (tapes : GateVisitTapes k)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check)
    (hdet : ∀ c : AuxPDA.Cfg k Bool Bool Inspect input, (inspect.actions c).length ≤ 1)
    {cfg done : AuxPDA.Cfg k Bool Bool Inspect input} {preTrace : List ℕ}
    (hrun : inspect.runBranch cfg preTrace = some done) (hh : done.Halted)
    {kind : GateKind Unit}
    (hkind : gateVisitKind tapes done.tapes.inputSymbol done.tapes.workTapeSymbols
      done.topSym = kind) (fuel : ℕ) :
    let cases := gateVisitCase tapes orCheck
    let selection := dispatch cases (gateVisitKind tapes)
    let entry := Sequential.left selection cfg
    let caseStart := Dispatch.start cases kind done
    let machine := inspect.seq selection
    machine.branches (preTrace.length + (fuel + 1)) entry =
      ((cases kind).branches fuel caseStart).image (fun trace => preTrace ++ 0 :: trace) ∧
      ((cases kind).HaltsWithin fuel caseStart →
        machine.HaltsWithin (preTrace.length + (fuel + 1)) entry) := by
  let cases := gateVisitCase tapes orCheck
  let selection := dispatch cases (gateVisitKind tapes)
  have hu (indices : List ℕ) (out : AuxPDA.Cfg k Bool Bool Inspect input)
      (hr : inspect.runBranch cfg indices = some out) (ho : out.Halted) : indices = preTrace :=
    runBranch_unique_of_actions_length_le_one inspect hdet hr hrun ho hh
  have hentry : Sequential.start selection done = Dispatch.entry (GateCaseState Check) done := rfl
  have hk : Dispatch.selected (gateVisitKind tapes) done = kind := hkind
  dsimp only
  constructor
  · change (inspect.seq selection).branches _ _ = _
    rw [Sequential.branches_of_unique_first inspect selection hrun hh hu, hentry,
      Dispatch.branches_entry, hk, Finset.image_image]
    rfl
  · intro hcase
    have hclock := haltsWithin_of_runBranch_of_actions_length_le_one inspect hdet hrun hh
    apply Sequential.haltsWithin_left inspect selection hclock
    intro indices out hr ho
    rw [hu indices out hr ho, hrun, Option.some.injEq] at hr
    rw [← hr, hentry]
    exact Dispatch.haltsWithin_entry cases (gateVisitKind tapes) done fuel (hk.symm ▸ hcase)

/-- Leaves and AND cases have at most one transition occurrence at each configuration. -/
private theorem gateVisitCase_actions_length_le_one {Check : Type} (tapes : GateVisitTapes k)
    (orCheck : CountingAuxPDA k Bool Bool Check) (kind : GateKind Unit)
    (hne : kind ≠ .or) (cfg : AuxPDA.Cfg k Bool Bool (GateCaseState Check kind) input) :
    ((gateVisitCase tapes orCheck kind).actions cfg).length ≤ 1 := by
  cases kind with
  | leaf b => cases hs : cfg.tapes.state <;> simp [actions, hs, gateVisitCase, finishGateLeaf]
  | or => exact (hne rfl).elim
  | and children =>
    cases children with
    | unary _ => exact pushWorkWord_actions_length_le_one tapes.left cfg
    | binary _ _ =>
      exact seq_actions_length_le_one _ _ (pushWorkWord_actions_length_le_one tapes.right)
        (pushWorkWord_actions_length_le_one tapes.left) cfg

/-- A complete trace of the selected leaf or AND case gives the unique branch of the
decoder and dispatcher, with the selector's occurrence inserted after the decoder. -/
theorem decodeGateAnswer_dispatch_deterministic_runBranch {Check : Type}
    (tapes : GateVisitTapes k) (e : Fin 7 ↪ Fin k)
    (orCheck : CountingAuxPDA k Bool Bool Check)
    {cfg done : AuxPDA.Cfg k Bool Bool GateAnswerDecoderState input} {preTrace : List ℕ}
    (hrun : (decodeGateAnswerAux e).runBranch cfg preTrace = some done) (hh : done.Halted)
    {kind : GateKind Unit}
    (hkind : gateVisitKind tapes done.tapes.inputSymbol done.tapes.workTapeSymbols
      done.topSym = kind) (hne : kind ≠ .or)
    {suffix : List ℕ} {out : AuxPDA.Cfg k Bool Bool (GateCaseState Check kind) input}
    (hcase : (gateVisitCase tapes orCheck kind).runBranch
      (Dispatch.start (gateVisitCase tapes orCheck) kind done) suffix = some out)
    (hout : out.Halted) :
    let selection := dispatch (gateVisitCase tapes orCheck) (gateVisitKind tapes)
    let machine := (decodeGateAnswerAux e).seq selection
    let entry := Sequential.left selection cfg
    let trace := preTrace ++ 0 :: suffix
    machine.HaltsWithin trace.length entry ∧ machine.branches trace.length entry = {trace} ∧
      machine.runBranch entry trace =
        some (Sequential.right (Dispatch.embed (State := GateCaseState Check) kind out)) := by
  let cases := gateVisitCase tapes orCheck
  let selection := dispatch cases (gateVisitKind tapes)
  have hd := gateVisitCase_actions_length_le_one (input := input) tapes orCheck kind hne
  have hsingle := (cases kind).branches_eq_singleton_of_actions_length_le_one hd hcase hout
    (le_refl suffix.length)
  have hcaseClock := (cases kind).haltsWithin_of_runBranch_of_actions_length_le_one hd hcase hout
  obtain ⟨hb, hclock⟩ := inspect_dispatch_branches tapes (decodeGateAnswerAux e) orCheck
    (ofDeterministic_actions_length_le_one _) hrun hh hkind suffix.length
  have hsel : Dispatch.selected (gateVisitKind tapes) done = kind := hkind
  have hselection :
      selection.runBranch (Sequential.start selection done) (0 :: suffix) =
        some (Dispatch.embed (State := GateCaseState Check) kind out) := by
    change selection.runBranch (Dispatch.entry (GateCaseState Check) done) (0 :: suffix) = _
    rw [Dispatch.runBranch_entry, hsel]
    exact congrArg (Option.map (Dispatch.embed kind)) hcase
  change ((decodeGateAnswerAux e).seq selection).HaltsWithin (preTrace ++ 0 :: suffix).length
    (Sequential.left selection cfg) ∧ _
  rw [List.length_append, List.length_cons]
  refine ⟨hclock hcaseClock, ?_, Sequential.runBranch_append _ _ hrun hh hselection⟩
  rw [hb, hsingle, Finset.image_singleton]

/-- For prepared child buffers on distinct tapes, the binary case pushes both gate frames
in depth-first order. It moves just the two child heads to the ends of their words, preserving
the work contents and physical input and output. -/
theorem gateVisitCase_binary_runBranch (tapes : GateVisitTapes k) {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (l r : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending) (hdisjoint : tapes.left ≠ tapes.right)
    (hleft : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (finWord l).reverse[j]?)
    (hright : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.right (cfg.tapes.workTapePos tapes.right + (j : ℤ)) =
        (finWord r).reverse[j]?) :
    ∃ out, (gateVisitCase tapes orCheck (.and (.binary () ()))).runBranch
      (Sequential.left (pushWorkWord tapes.left) cfg)
      (List.replicate (N.size + 1) 0 ++ List.replicate (N.size + 1) 0) = some out ∧
        out.Halted ∧ out.stack = pendingGateBits (l :: r :: pending) ∧
        out.tapes.workTapes = cfg.tapes.workTapes ∧
        out.tapes.workTapePos = Function.update
          (Function.update cfg.tapes.workTapePos tapes.right
            (cfg.tapes.workTapePos tapes.right + (N.size : ℤ))) tapes.left
          (cfg.tapes.workTapePos tapes.left + (N.size : ℤ)) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output := by
  obtain ⟨middle, hr, hm, hmidStack, hmidWork, hmidPos, hmidInput, hmidOutput⟩ :=
    pushGateFrame_runBranch tapes.right cfg r pending hstate hstack hright
  let next := Sequential.start (pushWorkWord tapes.left) middle
  have hnextLeft : ∀ j ≤ N.size,
      next.tapes.workTapes tapes.left (next.tapes.workTapePos tapes.left + (j : ℤ)) =
        (finWord l).reverse[j]? := by
    intro j hj
    change middle.tapes.workTapes tapes.left (middle.tapes.workTapePos tapes.left + (j : ℤ)) = _
    rw [hmidWork, hmidPos, Function.update_of_ne hdisjoint]
    exact hleft j hj
  obtain ⟨out, hl, ho, hstack', hwork, hpos, hinput, houtput⟩ :=
    pushGateFrame_runBranch tapes.left next l (r :: pending) rfl hmidStack hnextLeft
  refine ⟨Sequential.right out, Sequential.runBranch_append _ _ hr hm hl,
    Option.map_eq_none_iff.mpr ho, hstack', hwork.trans hmidWork, ?_,
    hinput.trans hmidInput, houtput.trans hmidOutput⟩
  change out.tapes.workTapePos = _
  rw [hpos]
  change Function.update middle.tapes.workTapePos tapes.left
    (middle.tapes.workTapePos tapes.left + (N.size : ℤ)) = _
  rw [hmidPos, Function.update_of_ne hdisjoint]

/-- With decoded binary child words, dispatch has one complete trace and pushes the two
children in left-to-right replay order. The clock covers the decoder, selector, and both
stack transfers. -/
theorem decodeGateAnswer_dispatch_binary_runBranch {Check : Type}
    (tapes : GateVisitTapes k) (e : Fin 7 ↪ Fin k)
    (orCheck : CountingAuxPDA k Bool Bool Check)
    {cfg done : AuxPDA.Cfg k Bool Bool GateAnswerDecoderState input} {preTrace : List ℕ}
    (hrun : (decodeGateAnswerAux e).runBranch cfg preTrace = some done) (hh : done.Halted)
    (l r : Fin N) (pending : List (Fin N))
    (hkind : gateVisitKind tapes done.tapes.inputSymbol done.tapes.workTapeSymbols
      done.topSym = .and (.binary () ()))
    (hstack : done.stack = pendingGateBits pending) (hdisjoint : tapes.left ≠ tapes.right)
    (hleft : ∀ j ≤ N.size,
      done.tapes.workTapes tapes.left (done.tapes.workTapePos tapes.left + (j : ℤ)) =
        (finWord l).reverse[j]?)
    (hright : ∀ j ≤ N.size,
      done.tapes.workTapes tapes.right (done.tapes.workTapePos tapes.right + (j : ℤ)) =
        (finWord r).reverse[j]?) :
    let selection := dispatch (gateVisitCase tapes orCheck) (gateVisitKind tapes)
    let entry := Sequential.left selection cfg
    let machine := (decodeGateAnswerAux e).seq selection
    let trace := preTrace ++ 0 :: (List.replicate (N.size + 1) 0 ++
      List.replicate (N.size + 1) 0)
    machine.HaltsWithin trace.length entry ∧ machine.branches trace.length entry = {trace} ∧
      ∃ out, machine.runBranch entry trace = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (l :: r :: pending) ∧
        out.tapes.workTapes = done.tapes.workTapes ∧
        out.tapes.workTapePos = Function.update
          (Function.update done.tapes.workTapePos tapes.right
            (done.tapes.workTapePos tapes.right + (N.size : ℤ))) tapes.left
          (done.tapes.workTapePos tapes.left + (N.size : ℤ)) ∧
        out.tapes.inputPos = done.tapes.inputPos ∧ out.tapes.output = done.tapes.output := by
  let kind : GateKind Unit := .and (.binary () ())
  let cases := gateVisitCase tapes orCheck
  let base : AuxPDA.Cfg k Bool Bool Unit input := ⟨done.tapes.withState (some ()), done.stack⟩
  let suffix := List.replicate (N.size + 1) 0 ++ List.replicate (N.size + 1) 0
  obtain ⟨out, hr, ho, hstack', hwork, hpos, hinput, houtput⟩ :=
    gateVisitCase_binary_runBranch tapes orCheck base l r pending rfl hstack hdisjoint hleft hright
  have hstart : Sequential.left (pushWorkWord tapes.left) base =
      Dispatch.start cases kind done := by
    simp only [Sequential.left, Dispatch.start, base, cases, kind, gateVisitCase, Cfg.withState,
      Cfg.mapState, seq_q₀, Option.elim_some, pushWorkWord]
  change (cases kind).runBranch (Sequential.left (pushWorkWord tapes.left) base) suffix =
    some out at hr
  rw [hstart] at hr
  obtain ⟨hclock, hbranch, htrace⟩ := decodeGateAnswer_dispatch_deterministic_runBranch
    tapes e orCheck hrun hh hkind (by simp) hr ho
  exact ⟨hclock, hbranch, _, htrace,
    Option.map_eq_none_iff.mpr
      ((Dispatch.embed_halted_iff (State := GateCaseState Check) kind out).mpr ho),
    hstack', hwork, hpos, hinput, houtput⟩

open MultiTapeTM in
/-- Control states for popping and rewinding a gate, inspecting it, and dispatching to its case. -/
abbrev GateVisitState (Inspect Check : Type) :=
  (Unit ⊕ RewindWorkState) ⊕ (Inspect ⊕ Option (Σ kind : GateKind Unit, GateCaseState Check kind))

/-- Pop and rewind the current gate, inspect its register, and dispatch to its gate case.
Inspection starts with the gate word head at its first cell and prepares the gate-kind
bits and child intervals. The OR
check puts the optional reversed child frame on the left tape with the head at the tag.
The controller records the verdict and pushes a frame on success. -/
noncomputable def gateVisit (tapes : GateVisitTapes k) {Inspect Check : Type}
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check) :
    CountingAuxPDA k Bool Bool (GateVisitState Inspect Check) :=
  (popGateRegister tapes.frame).seq
    (inspect.seq (dispatch (gateVisitCase tapes orCheck) (gateVisitKind tapes)))

open MultiTapeTM in
/-- Popping the gate frame and performing its inspection prepend fixed traces to every branch
of the selected case. The case clock bounds the complete visit together with those two traces.
Each prefix stays within the inspection and case bound enlarged by the short pop phase. -/
theorem gateVisit_branches {Inspect Check : Type} (tapes : GateVisitTapes k)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check)
    (hdet : ∀ c : AuxPDA.Cfg k Bool Bool Inspect input, (inspect.actions c).length ≤ 1)
    {start popped : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input}
    {inspected : AuxPDA.Cfg k Bool Bool Inspect input} {popTrace queryTrace : List ℕ}
    (hpop : (popGateRegister tapes.frame).runBranch start popTrace = some popped)
    (hpopped : popped.Halted)
    (hquery : inspect.runBranch (Sequential.start inspect popped) queryTrace = some inspected)
    (hinspected : inspected.Halted) {kind : GateKind Unit}
    (hkind : gateVisitKind tapes inspected.tapes.inputSymbol inspected.tapes.workTapeSymbols
      inspected.topSym = kind) (fuel : ℕ) :
    let cases := gateVisitCase tapes orCheck
    let selection := dispatch cases (gateVisitKind tapes)
    let entry := Sequential.left (inspect.seq selection) start
    let target := Dispatch.start cases kind inspected
    let bound := popTrace.length + (queryTrace.length + (fuel + 1))
    (gateVisit tapes inspect orCheck).branches bound entry =
      ((cases kind).branches fuel target).image
        (fun trace => popTrace ++ queryTrace ++ 0 :: trace) ∧
      ((cases kind).HaltsWithin fuel target → (gateVisit tapes inspect orCheck).HaltsWithin
        bound entry) ∧
      ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ choices out, inspect.runBranch (Sequential.start inspect popped) choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        (∀ choices out, (cases kind).runBranch target choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ choices out, (gateVisit tapes inspect orCheck).runBranch entry choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (r + popTrace.length) q : ℕ) := by
  let pop := popGateRegister tapes.frame
  let cases := gateVisitCase tapes orCheck
  let selection := dispatch cases (gateVisitKind tapes)
  let afterPop := inspect.seq selection
  have hpopDet := popGateRegister_actions_length_le_one (input := input) tapes.frame
  have hu (indices) (out : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input)
      (hr : pop.runBranch start indices = some out) (hh : out.Halted) : indices = popTrace :=
    runBranch_unique_of_actions_length_le_one pop hpopDet hr hpop hh hpopped
  have hentry : Sequential.start afterPop popped =
      Sequential.left selection (Sequential.start inspect popped) := by
    simp only [afterPop, Sequential.start, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
      Option.elim_some]
  obtain ⟨hbranches, hclock⟩ :=
    inspect_dispatch_branches tapes inspect orCheck hdet hquery hinspected hkind fuel
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change (pop.seq afterPop).branches _ _ = _
    rw [Sequential.branches_of_unique_first pop afterPop hpop hpopped hu, hentry, hbranches,
      Finset.image_image]
    apply congrArg (fun f =>
      ((cases kind).branches fuel (Dispatch.start cases kind inspected)).image f)
    funext trace
    exact (List.append_assoc popTrace queryTrace (0 :: trace)).symm
  · intro hcase
    have hp := haltsWithin_of_runBranch_of_actions_length_le_one pop hpopDet hpop hpopped
    apply Sequential.haltsWithin_left pop afterPop hp
    intro indices out hr hh
    rw [hu indices out hr hh, hpop, Option.some.injEq] at hr
    rw [← hr, hentry]
    exact hclock hcase
  · intro r q hstart hinspect hcase choices out hr
    apply Sequential.abs_workTapePos_le_of_deterministic_first pop afterPop hpopDet hpop hpopped
      le_rfl hstart _ hr
    intro after final hrun
    rw [hentry] at hrun
    apply Sequential.runBranch_workTapePos inspect selection
      (P := fun pos => ∀ i, |pos i| ≤ (q : ℤ)) _ hinspect _ hrun
    intro before mid hb hm indices target ht
    have he := runBranch_unique_of_actions_length_le_one inspect hdet hb hquery hm hinspected
    rw [he, hquery, Option.some.injEq] at hb
    subst mid
    change selection.runBranch (Dispatch.entry _ inspected) indices = some target at ht
    cases indices with
    | nil =>
      obtain rfl := Option.some.inj ht
      exact hinspect queryTrace inspected hquery
    | cons j js =>
      rw [Dispatch.runBranch_entry, show Dispatch.selected (gateVisitKind tapes) inspected =
        kind from hkind] at ht
      cases j with
      | succ j => simp at ht
      | zero =>
        simp only [ite_true, Option.map_eq_some_iff] at ht
        obtain ⟨caseOut, hc, rfl⟩ := ht
        exact hcase js caseOut hc

open MultiTapeTM in
/-- Inspect the raw gate register and decode the buffered answer for the native dispatcher. -/
noncomputable def inspectGateAnswer {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (query : Fin (k + 1 + 1) ↪ Fin N) (framing : Fin 3 ↪ Fin N) (decoder : Fin 7 ↪ Fin N) :=
  ((ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
    (frameWorkWord.extendTapes framing))).seq (prefixQuery tm query)).seq
      (decodeGateAnswerAux decoder)

open MultiTapeTM in
/-- An inspection query returning an encoded gate kind can hand its buffered output directly
to the decoder. From a prepared raw register, the composed phase has a unique complete trace
and gives the dispatcher the selected tag and both child words at their first cells. -/
theorem inspectGateAnswer_runBranch {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (query : Fin (k + 1 + 1) ↪ Fin N) (framing : Fin 3 ↪ Fin N) (decoder : Fin 7 ↪ Fin N)
    (tapes : GateVisitTapes N)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (hsource : decoder 5 = query (Fin.last k).castSucc)
    (htag : ∀ i : Fin 3, tapes.tagBits i = decoder ((i.castAdd 2).castAdd 2))
    (hleft : tapes.left = decoder 3) (hright : tapes.right = decoder 4)
    (word : List Bool) (kind : GateKind (List Bool))
    (otherTapes : Fin N → ℤ → Option Bool) (heads : Fin N → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), otherTapes (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let pre := frame word
    let packed := embed framing
      ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) otherTapes heads
    let source := Function.update (fun _ => []) (Fin.last k) (encGateKind encBits kind)
    let initial := InputPrefix.config pre (tm.initCfg (pre ++ input))
    let queryEntry : AuxPDA.Cfg N Bool Bool _ input :=
      ⟨embed query initial packed.workTapes packed.workTapePos, stack⟩
    let answer := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) source [])
    let buffered := embed query answer packed.workTapes packed.workTapePos
    let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
    let decoded := embed decoder (wordsCfgAt input 0 (none : Option GateAnswerDecoderState)
      (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind
        (Function.update (fun _ => []) 5 (encGateKind encBits kind))) [])
      buffered.workTapes buffered.workTapePos
    let machine := inspectGateAnswer tm query framing decoder
    let cfg := ⟨(embed framing raw otherTapes heads).withState (some machine.q₀), stack⟩
    ∀ {indices},
      (prefixQuery tm query).runBranch queryEntry indices =
        some ⟨buffered, stack⟩ →
      (∀ i : Fin 7, i ≠ 5 → buffered.workTapes (decoder i) = fun _ => none) →
      (∀ i : Fin 7, buffered.workTapePos (decoder i) = 0) →
      machine.HaltsWithin
        (6 * word.length + 15 + indices.length + (30 * (encGateKind encBits kind).length + 80))
        cfg ∧
        (∃! trace, ∃ out, machine.runBranch cfg trace = some out ∧ out.Halted ∧
          out.stack = stack ∧ out.tapes.inputPos = 0 ∧
          gateVisitKind tapes out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
            kind.map (fun _ => ()) ∧
          out.tapes.workTapePos tapes.left = 0 ∧ out.tapes.workTapePos tapes.right = 0 ∧
          out.tapes.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
          out.tapes.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) kind) ∧
          out.tapes.workTapes = decoded.workTapes ∧ out.tapes.workTapePos = decoded.workTapePos ∧
          out.tapes.output = []) ∧
        ∀ {r q : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (r : ℤ)) →
          (∀ choices out, (prefixQuery tm query).runBranch queryEntry choices = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
          ∀ choices out, machine.runBranch cfg choices = some out → ∀ i,
            |out.tapes.workTapePos i| ≤
              (max (r + (6 * word.length + 15)) q +
                (30 * (encGateKind encBits kind).length + 80) : ℕ) := by
  dsimp only
  intro indices hquery hspare hheads
  let pre := frame word
  let packed := embed framing
    ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) otherTapes heads
  let source := Function.update (fun _ => []) (Fin.last k) (encGateKind encBits kind)
  let answer := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) source [])
  let buffered := embed query answer packed.workTapes packed.workTapePos
  let frameTM := frameWorkWord.extendTapes framing
  let prepare := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic frameTM)
  let inspect := prepare.seq (prefixQuery tm query)
  let decode := decodeGateAnswerAux decoder
  let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
  let start := embed framing raw otherTapes heads
  have hhalt : buffered.Halted := (InputPrefix.config_halted_iff pre _).mpr
    (show (wordsCfg (pre ++ input) (none : Option Q) source []).Halted from rfl)
  obtain ⟨hclock, ⟨queryTrace, hrun, _⟩, hquerySpace⟩ :=
    frameWorkWord_prefixQuery_runBranch tm query framing hshared hsep word 0
      otherTapes heads hblank hhead stack hquery hhalt
  have hqueryLen := hclock.length_le hrun
  let ws : Fin 7 → List Bool := Function.update (fun _ => []) 5 (encGateKind encBits kind)
  have hws (i : Fin 7) (hi : i ≠ 5) : ws i = [] := Function.update_of_ne hi _ _
  have hclear (i : Fin 5) : ws (i.castAdd 2) = [] := by
    apply hws
    intro he
    exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
  obtain ⟨_, _, ⟨decodeTrace, ⟨hdecodeLen, hdec⟩, _⟩, hkind, hl, hr⟩ :=
    decodeGateAnswerAux_runBranch (input := input) tapes decoder htag hleft hright kind 0 ws
      buffered.workTapes buffered.workTapePos stack []
      (Function.update_self _ _ _) (hws 6 (by decide)) hclear
  have htapes (i : Fin 7) :
      buffered.workTapes (decoder i) = (wordsCfgAt input 0 (some decode.q₀) ws []).workTapes i := by
    by_cases hi : i = 5
    · subst i
      rw [hsource, embed_workTapes_embed, InputPrefix.config_workTapes]
      simp [source, ws, wordsCfg, wordsCfgAt]
    · rw [hspare i hi]
      simp [wordsCfgAt, hws i hi]
  have hdata : embed decoder (wordsCfgAt input 0 (some decode.q₀) ws [])
      buffered.workTapes buffered.workTapePos = buffered.withState (some decode.q₀) := by
    rw [embed_eq_of_forall_embed decoder _ htapes hheads]
    have ha := InputPrefix.config_wordsCfg (input := input) pre
      (frame_ne_nil word) (none : Option Q) source []
    refine Cfg.ext rfl ?_ rfl rfl ?_
    · exact (congrArg Cfg.inputPos ha).symm
    · exact (congrArg Cfg.output ha).symm
  let ready := embed decoder (wordsCfgAt input 0 (none : Option GateAnswerDecoderState)
    (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind ws) [])
    buffered.workTapes buffered.workTapePos
  change decode.runBranch
    ⟨embed decoder (wordsCfgAt input 0 (some decode.q₀) ws [])
      buffered.workTapes buffered.workTapePos, stack⟩ decodeTrace = some ⟨ready, stack⟩ at hdec
  rw [hdata] at hdec
  have hmid {State : Type} : (Sequential.right (First := State) (⟨buffered, stack⟩ :
      AuxPDA.Cfg N Bool Bool _ input)).Halted := Option.map_eq_none_iff.mpr hhalt
  have hfull := Sequential.runBranch_append inspect decode hrun hmid hdec
  have hentry : Sequential.left decode (Sequential.left (prefixQuery tm query)
      ⟨start.withState (some prepare.q₀), stack⟩) =
      ⟨start.withState (some (inspectGateAnswer tm query framing decoder).q₀), stack⟩ := by
    simp only [Sequential.left, Cfg.withState, Cfg.mapState, Option.elim_some, inspectGateAnswer,
      seq_q₀, prepare, frameTM]
  rw [hentry] at hfull
  have hinspectDet : ∀ c : AuxPDA.Cfg N Bool Bool _ input, (inspect.actions c).length ≤ 1 :=
    seq_actions_length_le_one prepare (prefixQuery tm query)
      (ofDeterministic_actions_length_le_one frameTM)
      (prefixQuery_actions_length_le_one tm query)
  have hdecodeDet : ∀ c : AuxPDA.Cfg N Bool Bool _ input, (decode.actions c).length ≤ 1 :=
    ofDeterministic_actions_length_le_one _
  have hdet := seq_actions_length_le_one inspect decode hinspectDet hdecodeDet
  have hfinished {State : Type} : (Sequential.right (First := State)
      (⟨ready, stack⟩ : AuxPDA.Cfg N Bool Bool _ input)).Halted := rfl
  have hbound := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hfull hfinished
  refine ⟨hbound.mono ?_, ⟨queryTrace ++ decodeTrace, ⟨_, hfull, hfinished, rfl, rfl,
    hkind, ?_, ?_, hl, hr, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hqueryLen hdecodeLen
  · change ready.workTapePos tapes.left = 0
    rw [hleft, embed_workTapePos_embed]
    rfl
  · change ready.workTapePos tapes.right = 0
    rw [hright, embed_workTapePos_embed]
    rfl
  · rintro other ⟨out, hr, hh, _⟩
    exact runBranch_unique_of_actions_length_le_one _ hdet hr hfull hh hfinished
  · intro r q hstart hqueryPos trace out hrun'
    rw [← hentry] at hrun'
    have hd :=
      (haltsWithin_of_runBranch_of_actions_length_le_one _ hdecodeDet hdec rfl).mono hdecodeLen
    exact Sequential.abs_workTapePos_le_of_short_second inspect decode hinspectDet
      hrun hmid (hquerySpace hstart hqueryPos) hd hrun'

open MultiTapeTM in
/-- Unpack the guess after an OR query, or leave it in place for other gate kinds. -/
noncomputable def restoreGateGuess (tape : Fin k) (packed : Bool) :
    MultiTapeTM k Bool (if packed then EraseFrameState else Unit) :=
  match packed with
  | true => eraseFrame.freezeInput.extendTapes (tapeEmb tape)
  | false => nop k Bool

open MultiTapeTM in
/-- Restore the work tapes before the next visit. An OR case removes the framed parent
from its guess tape, then all cases clear the selected scratch tapes. -/
noncomputable def restoreGateScratch (tapes : GateVisitTapes k) (scratch : List (Fin k))
    (packed : Bool) : CountingAuxPDA k Bool Bool
      ((if packed then EraseFrameState else Unit) ⊕ ClearWorkTapesState scratch) :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic
    ((restoreGateGuess tapes.guess packed).seq (clearWorkTapes Bool scratch)))

/-- The data left after restoring a gate's scratch tapes and, when selected, unpacking
its guess. All selected scratch heads return to their original coordinates. -/
def restoredGateScratch {State : Type} (tapes : GateVisitTapes k)
    (scratch : List (Fin k)) (origins : Fin k → ℤ) (packed : Bool) (guess : List Bool)
    (cfg : Cfg k Bool State input) : Cfg k Bool Unit input :=
  { cfg.withState none with
    workTapes := fun i => if i ∈ scratch then fun _ => none
      else if packed ∧ i = tapes.guess then tapeOfList guess else cfg.workTapes i
    workTapePos := fun i => if i ∈ scratch then origins i
      else if packed ∧ i = tapes.guess then 0 else cfg.workTapePos i }

open MultiTapeTM in
private theorem runsBetween_restoreGateGuess (tape : Fin k) (c : Cfg k Bool Unit input)
    (parent : Option (List Bool)) (guess : List Bool)
    (hpacked : ∀ word, parent = some word →
      c.workTapes tape = (fun z => tapeOfList (frame word ++ guess) (z + (frame word).length)) ∧
      c.workTapePos tape = -(frame word).length) :
    let d : Cfg k Bool Unit input :=
      if parent.isSome then
        { c with workTapes := Function.update c.workTapes tape (tapeOfList guess)
                 workTapePos := Function.update c.workTapePos tape 0 }
      else c
    let cost := parent.elim 1 (fun word => 2 * word.length + 1)
    RunsBetween (restoreGateGuess tape parent.isSome) c d cost (k * (cost + 1)) := by
  cases parent with
  | none =>
    apply RunsBetween.of_runFrom
    change (nop k Bool).runFrom (c.withState (some ())) 1 = c.withState none
    exact runFrom_nop_withState c
  | some word =>
    obtain ⟨hw, hp⟩ := hpacked word rfl
    let o : ℤ := -(frame word).length
    have hz : o + (frame word).length = 0 := by simp [o]
    let start : Cfg 1 Bool Unit [] :=
      tapesCfg [] (fun _ => frame word ++ guess) (fun _ => o) (fun _ => o) c.output
    let stop : Cfg 1 Bool Unit [] :=
      tapesCfg [] (fun _ => guess) (fun _ => 0) (fun _ => 0) c.output
    have hview : viewCfg (tapeEmb tape) c =
        (FreezeInput.atPos c.inputPos start).withState c.state := by
      refine Cfg.ext rfl rfl (funext fun _ => ?_) (funext fun _ => hp) rfl
      change c.workTapes tape = _
      rw [hw]
      funext z
      change tapeOfList (frame word ++ guess) (z + (frame word).length) =
        tapeOfList (frame word ++ guess) (z - o)
      rw [show z - o = z + (frame word).length by exact sub_neg_eq_add _ _]
    have hsmall : RunsBetween eraseFrame.freezeInput (viewCfg (tapeEmb tape) c)
        (FreezeInput.atPos c.inputPos stop) (2 * word.length + 1) (1 * (2 * word.length + 1 + 1)) :=
      RunsBetween.of_runFrom (by
        rw [hview]
        change eraseFrame.freezeInput.runFrom (FreezeInput.atPos c.inputPos
          (start.withState (some eraseFrame.q₀))) _ = _
        rw [FreezeInput.runFrom_atPos]
        exact congrArg (FreezeInput.atPos c.inputPos) (by
          simpa only [start, stop, hz] using (runsBetween_eraseFrame word guess o c.output).1))
    have h := hsmall.extendTapes (tapeEmb tape) (c := c)
    apply RunsBetween.of_runFrom
    simp only [Option.isSome_some, Option.elim_some, restoreGateGuess]
    rw [h.1, embed_tapeEmb]
    refine Cfg.ext rfl rfl ?_ rfl rfl
    exact congrArg (Function.update c.workTapes tape) (funext fun z => by
      simp [stop, FreezeInput.atPos])

open MultiTapeTM in
/-- Replace a packed replay register by the buffered query answer. Tape `copy 0` holds
the packed old register, `copy 1` holds the answer, and `copy 2` is blank scratch. -/
noncomputable def commitReplayWeight (copy : Fin 3 ↪ Fin k) :=
  (restoreGateGuess (copy 0) true).seq (replaceWorkWord copy true)

open MultiTapeTM in
/-- An answer at cell zero replaces the packed register at cell zero. The source answer,
physical input head and other work tapes are retained. Both time and visited cells are
linear in the lengths of the gate word, old register and answer. -/
theorem runsBetween_commitReplayWeight (copy : Fin 3 ↪ Fin k) (c : Cfg k Bool Unit input)
    (gate old next : List Bool)
    (hpack : c.workTapes (copy 0) =
      fun z => tapeOfList (frame gate ++ old) (z + (frame gate).length))
    (hpackHead : c.workTapePos (copy 0) = -(frame gate).length)
    (hanswer : c.workTapes (copy 1) = tapeOfList next)
    (hscratch : c.workTapes (copy 2) = tapeOfList [])
    (hanswerHead : c.workTapePos (copy 1) = 0)
    (hscratchHead : c.workTapePos (copy 2) = 0) :
    let cost := (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
      (3 * next.length + 10))
    RunsBetween (commitReplayWeight copy) c
      { c with
        workTapes := Function.update c.workTapes (copy 0) (tapeOfList next)
        workTapePos := Function.update c.workTapePos (copy 0) 0 }
      cost (k * (cost + 1)) := by
  let tape := copy 0
  let unpacked : Cfg k Bool Unit input := { c with
    workTapes := Function.update c.workTapes tape (tapeOfList old)
    workTapePos := Function.update c.workTapePos tape 0 }
  have hunpack := runsBetween_restoreGateGuess tape c (some gate) old
    (fun _ h => Option.some.inj h ▸ ⟨hpack, hpackHead⟩)
  have ht (i : Fin 3) : unpacked.workTapes (copy i) = tapeOfList (![old, next, []] i) := by
    fin_cases i <;> simp [unpacked, tape, copy.injective.eq_iff, hanswer, hscratch]
  have hp (i : Fin 3) : unpacked.workTapePos (copy i) = 0 := by
    fin_cases i <;> simp [unpacked, tape, copy.injective.eq_iff, hanswerHead, hscratchHead]
  have hfull := hunpack.seq (runsBetween_replaceWorkWord copy true unpacked old next ht hp)
  simp only [unpacked, tape, Function.update_idem] at hfull
  apply RunsBetween.of_runFrom
  exact hfull.1

open MultiTapeTM in
/-- Apply the packed weight query and install its answer on the live accumulator tape. -/
noncomputable def advanceNativeReplayWeight {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (registers : Fin 4 ↪ Fin N) (copy : Fin 3 ↪ Fin N) :=
  (packedPrefixQuery tm layout registers Bool).seq
    (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (commitReplayWeight copy)))

open MultiTapeTM in
/-- Running a buffered weight query on the live gate and accumulator installs the exact
answer back at the accumulator's original head coordinate. The phases have a unique
complete trace and preserve the popped gate, physical input cursor and pending stack. -/
theorem advanceNativeReplayWeight_runBranch {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (registers : Fin 4 ↪ Fin N) (copy : Fin 3 ↪ Fin N)
    (hshared : registers 0 = layout (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), layout i.castSucc ∉ Set.range registers)
    (hstate : copy 0 = registers 3) (hanswer : copy 1 = layout (Fin.last k).castSucc)
    (hscratch : copy 2 = registers 2)
    (gate old next : List Bool) (tapes : Fin N → ℤ → Option Bool) (heads : Fin N → ℤ)
    (hblank : ∀ i : Fin (k + 1), tapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (layout i.castSucc) = 0) (stack : List Bool) :
    let word := encPair encBits encBits (gate, old)
    let pre := frame word
    let ready := packedPrefixQueryReady (input := input) registers gate old tapes heads
    let initial := InputPrefix.config pre (tm.initCfg (pre ++ input))
    let queryEntry : AuxPDA.Cfg N Bool Bool _ input :=
      ⟨embed layout initial ready.workTapes ready.workTapePos, stack⟩
    let reply := wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) next) []
    let done := embed layout (InputPrefix.config pre reply) ready.workTapes ready.workTapePos
    let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
    let raw := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], gate, [], old] origins origins [])
    let query := packedPrefixQuery tm layout registers Bool
    let store := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
      (commitReplayWeight copy))
    let entry := Sequential.left store
      ⟨(embed registers raw tapes heads).withState (some query.q₀), stack⟩
    let packSteps := 6 * gate.length + 15 + ((frame gate).length + 1 + ((frame gate).length + 2))
    let storeSteps := (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
      (3 * next.length + 10))
    ∀ {indices},
      (prefixQuery tm layout).runBranch queryEntry indices =
        some ⟨done, stack⟩ →
      (advanceNativeReplayWeight tm layout registers copy).HaltsWithin
        (packSteps + (6 * word.length + 15 + indices.length) + storeSteps) entry ∧
      (∃! trace, ∃ final,
        (advanceNativeReplayWeight tm layout registers copy).runBranch entry trace = some final ∧
        final.Halted ∧ final.stack = stack ∧ final.tapes.inputPos = 0 ∧ final.tapes.output = [] ∧
        final.tapes.workTapes = Function.update done.workTapes (copy 0) (tapeOfList next) ∧
        final.tapes.workTapePos = Function.update done.workTapePos (copy 0) 0 ∧
        final.tapes.workTapes (registers 1) = tapeOfList gate ∧
        final.tapes.workTapePos (registers 1) = 0) ∧
      ∀ {r q : ℕ}, (∀ i, |entry.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ choices out, (prefixQuery tm layout).runBranch queryEntry choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ choices out, (advanceNativeReplayWeight tm layout registers copy).runBranch
          entry choices = some out → ∀ i,
          |out.tapes.workTapePos i| ≤ (max (r + packSteps + (6 * word.length + 15)) q +
            storeSteps : ℕ) := by
  dsimp only
  intro indices hquery
  let word := encPair encBits encBits (gate, old)
  let pre := frame word
  let ready := packedPrefixQueryReady (input := input) registers gate old tapes heads
  let words := Function.update (fun _ => []) (Fin.last k) next
  let reply := wordsCfg (pre ++ input) (none : Option Q) words []
  let done := embed layout (InputPrefix.config pre reply) ready.workTapes ready.workTapePos
  let query := packedPrefixQuery tm layout registers Bool
  have hhalt : done.Halted := (InputPrefix.config_halted_iff pre reply).mpr rfl
  obtain ⟨hclock, ⟨trace, ⟨buffered, hr, hh, hw, hp, hs, hinput, hout⟩, _⟩, hquerySpace⟩ :=
    packedPrefixQuery_runBranch tm layout registers hshared hsep gate old tapes heads
      hblank hhead stack hquery hhalt
  have houtside {i : Fin 4} (hi : i ≠ 0) : registers i ∉ Set.range layout := by
    rintro ⟨j, hj⟩
    cases j using Fin.lastCases with
    | last => exact hi (registers.injective (hj.symm.trans hshared.symm))
    | cast j => exact hsep j ⟨i, hj.symm⟩
  have h3 := houtside (i := 3) (by decide)
  have h2 := houtside (i := 2) (by decide)
  have h1 := houtside (i := 1) (by decide)
  obtain ⟨hpacked, hpHead, hscratchBlank, hsHead, hgateWord, hgHead⟩ :=
    packedPrefixQueryReady_registers (input := input) registers gate old tapes heads
  let c := buffered.tapes.withState (none : Option Unit)
  have hdata : c.inputPos = 0 ∧ c.output = [] := by
    have hwords := InputPrefix.config_wordsCfg (input := input) pre
      (frame_ne_nil word) (none : Option Q) words []
    exact ⟨hinput.trans (congrArg Cfg.inputPos hwords),
      hout.trans (congrArg Cfg.output hwords)⟩
  let storeSteps := (2 * gate.length + 1) +
    ((0 + 2 + 3 * (old.length + 1) + 1) + (3 * next.length + 10))
  have hc : RunsBetween (commitReplayWeight copy) c
      { c with
        workTapes := Function.update c.workTapes (copy 0) (tapeOfList next)
        workTapePos := Function.update c.workTapePos (copy 0) 0 }
      storeSteps (N * (storeSteps + 1)) := by
    apply runsBetween_commitReplayWeight copy c gate old next
    · change buffered.tapes.workTapes (copy 0) = _
      rw [hstate, hw, embed_workTapes_of_notMem_range _ _ _ _ h3]
      exact hpacked
    · change buffered.tapes.workTapePos (copy 0) = _
      rw [hstate, hp, embed_workTapePos_of_notMem_range _ _ _ _ h3]
      exact hpHead
    · change buffered.tapes.workTapes (copy 1) = _
      rw [hanswer, hw, embed_workTapes_embed, InputPrefix.config_workTapes]
      simp [wordsCfg]
    · change buffered.tapes.workTapes (copy 2) = _
      rw [hscratch, hw, embed_workTapes_of_notMem_range _ _ _ _ h2]
      exact hscratchBlank
    · change buffered.tapes.workTapePos (copy 1) = 0
      rw [hanswer, hp, embed_workTapePos_embed, InputPrefix.config_workTapePos]
      rfl
    · change buffered.tapes.workTapePos (copy 2) = 0
      rw [hscratch, hp, embed_workTapePos_of_notMem_range _ _ _ _ h2]
      exact hsHead
  let storeTM := commitReplayWeight copy
  let store := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic storeTM)
  have hentry : Sequential.start store buffered =
      (⟨c.withState (some storeTM.q₀), buffered.stack⟩ : AuxPDA.Cfg N Bool Bool _ input) := rfl
  have hfinish :
      (storeTM.runFrom (Sequential.start store buffered).tapes storeSteps).Halted := by
    rw [hentry, hc.1]
    rfl
  obtain ⟨suffix, ⟨hlen, hstore⟩, _⟩ :=
    existsUnique_runBranch_ofDeterministic storeTM (Sequential.start store buffered) _ hfinish
  have hrun := Sequential.runBranch_append query store hr hh hstore
  rw [hentry, hc.1] at hrun
  have hdet (cfg : AuxPDA.Cfg N Bool Bool _ input) :
      ((query.seq store).actions cfg).length ≤ 1 :=
    seq_actions_length_le_one query store (packedPrefixQuery_actions_length_le_one tm layout _)
      (ofDeterministic_actions_length_le_one storeTM) cfg
  have hclock' := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hrun rfl
  have hgate : registers 1 ≠ copy 0 := by
    rw [hstate, registers.injective.ne_iff]
    decide
  refine ⟨hclock'.mono ?_, ⟨trace ++ suffix,
    ⟨_, hrun, rfl, hs, hdata.1, hdata.2, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add (hclock.length_le hr) hlen
  · exact congrArg (Function.update · (copy 0) (tapeOfList next)) hw
  · exact congrArg (Function.update · (copy 0) 0) hp
  · change Function.update buffered.tapes.workTapes (copy 0) (tapeOfList next)
      (registers 1) = _
    rw [Function.update_of_ne hgate, hw, embed_workTapes_of_notMem_range _ _ _ _ h1]
    exact hgateWord
  · change Function.update buffered.tapes.workTapePos (copy 0) 0 (registers 1) = _
    rw [Function.update_of_ne hgate, hp, embed_workTapePos_of_notMem_range _ _ _ _ h1]
    exact hgHead
  · rintro other ⟨out, ho, hhalted, _⟩
    exact runBranch_unique_of_actions_length_le_one _ hdet ho hrun hhalted rfl
  · intro r q hstart hqueryPos choices out ho
    have hstoreClock := (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic storeTM)
      storeSteps (Sequential.start store buffered).tapes buffered.stack).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff storeTM _ _).mpr hfinish)
    exact Sequential.abs_workTapePos_le_of_short_second query store
      (packedPrefixQuery_actions_length_le_one tm layout registers) hr hh
      (hquerySpace hstart hqueryPos) hstoreClock ho

open MultiTapeTM in
/-- Reusing a visit's scratch tapes adds one deterministic suffix. It returns each scratch head to
its original coordinate and, after an OR query, restores the original-width guess word at cell
zero. The pending stack, physical input and tapes outside the reset are preserved. -/
theorem restoreGateScratch_runBranch {State : Type} (tapes : GateVisitTapes k)
    (scratch : List (Fin k)) (hn : scratch.Nodup) (hguess : tapes.guess ∉ scratch)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (parent : Option (List Bool)) (guess : List Bool)
    (words : Fin k → List Bool) (origins : Fin k → ℤ) (offsets : Fin k → ℕ)
    (hpacked : ∀ word, parent = some word →
      cfg.tapes.workTapes tapes.guess =
        (fun z => tapeOfList (frame word ++ guess) (z + (frame word).length)) ∧
      cfg.tapes.workTapePos tapes.guess = -(frame word).length)
    (ht : ∀ i ∈ scratch, cfg.tapes.workTapes i = fun z => tapeOfList (words i) (z - origins i))
    (hh : ∀ i ∈ scratch, cfg.tapes.workTapePos i = (offsets i : ℤ) + origins i)
    (hb : ∀ i ∈ scratch, offsets i ≤ (words i).length) :
    let machine := restoreGateScratch tapes scratch parent.isSome
    let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
      ((scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
    let data := restoredGateScratch tapes scratch origins parent.isSome guess cfg.tapes
    let finish : AuxPDA.Cfg k Bool Bool _ input := ⟨data.withState none, cfg.stack⟩
    machine.HaltsWithin cost (Sequential.start machine cfg) ∧
      ∃! trace, machine.runBranch (Sequential.start machine cfg) trace = some finish := by
  let c := cfg.tapes.withState (none : Option Unit)
  let d : Cfg k Bool Unit input :=
    if parent.isSome then { c with
      workTapes := Function.update c.workTapes tapes.guess (tapeOfList guess)
      workTapePos := Function.update c.workTapePos tapes.guess 0 } else c
  have hfirst := runsBetween_restoreGateGuess tapes.guess c parent guess hpacked
  have hd (i : Fin k) (hi : i ≠ tapes.guess) :
      d.workTapes i = cfg.tapes.workTapes i ∧ d.workTapePos i = cfg.tapes.workTapePos i := by
    by_cases hp : parent.isSome <;> simp [d, c, hp, Cfg.withState, Function.update_of_ne hi]
  have hne (i : Fin k) (hi : i ∈ scratch) : i ≠ tapes.guess := fun he => hguess (he ▸ hi)
  have hclear := runsBetween_clearWorkTapes scratch hn d words origins offsets
    (fun i hi => (hd i (hne i hi)).1.trans (ht i hi))
    (fun i hi => (hd i (hne i hi)).2.trans (hh i hi)) hb
  let tm := (restoreGateGuess tapes.guess parent.isSome).seq (clearWorkTapes Bool scratch)
  let machine := restoreGateScratch tapes scratch parent.isSome
  have hentry : Sequential.start machine cfg =
      ⟨c.withState (some tm.q₀), cfg.stack⟩ := rfl
  have hrun := (hfirst.seq hclear).1
  have hhalt : (tm.runFrom (c.withState (some tm.q₀))
      (parent.elim 1 (fun word => 2 * word.length + 1) +
        ((scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1))).Halted := by
    rw [hrun]
    rfl
  obtain ⟨trace, ⟨hlen, hr⟩, _⟩ := existsUnique_runBranch_ofDeterministic tm
    (⟨c.withState (some tm.q₀), cfg.stack⟩ : AuxPDA.Cfg k Bool Bool _ input) _ hhalt
  have he : ∀ i, d.workTapes i =
        (if parent.isSome ∧ i = tapes.guess then tapeOfList guess else cfg.tapes.workTapes i) ∧
      d.workTapePos i =
        (if parent.isSome ∧ i = tapes.guess then 0 else cfg.tapes.workTapePos i) := by
    intro i
    by_cases hp : parent.isSome <;> by_cases hi : i = tapes.guess <;>
      simp [d, c, hp, hi, Cfg.withState]
  rw [hrun] at hr
  dsimp only
  rw [show Sequential.start (restoreGateScratch tapes scratch parent.isSome) cfg = _ from hentry]
  have hdata : d.inputPos = cfg.tapes.inputPos ∧ d.output = cfg.tapes.output := by
    by_cases hp : parent.isSome <;> simp [d, c, hp, Cfg.withState]
  have hf : ({ d with
      workTapes := fun i => if i ∈ scratch then fun _ => none else d.workTapes i
      workTapePos := fun i => if i ∈ scratch then origins i else d.workTapePos i } :
      Cfg k Bool Unit input).withState
        (none : Option ((if parent.isSome then EraseFrameState else Unit) ⊕
          ClearWorkTapesState scratch)) =
        (restoredGateScratch tapes scratch origins parent.isSome guess cfg.tapes).withState none :=
    Cfg.ext rfl hdata.1
      (funext fun i => by simp only [restoredGateScratch, Cfg.withState, (he i).1])
      (funext fun i => by simp only [restoredGateScratch, Cfg.withState, (he i).2]) hdata.2
  rw [hf] at hr
  have hdet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool) tm
  refine ⟨(haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hr rfl).mono hlen,
    trace, hr, ?_⟩
  exact fun other ho => runBranch_unique_of_actions_length_le_one _ hdet ho hr rfl rfl

/-- The mutable tape layout of a replay visit. The gate register, guess register, status,
and weight stay live across visits. The scratch tapes return to their specified origins. -/
structure ReplayVisitLayout (k : ℕ) where
  /-- The tapes read by the gate dispatcher and transfer cases. -/
  gate : GateVisitTapes k
  /-- The live seed and weight register. -/
  weight : Fin k
  /-- The finite list of tapes to clear after each visit. -/
  scratch : List (Fin k)
  /-- The coordinate where each scratch word starts. -/
  origin : Fin k → ℤ
  /-- Each scratch tape is cleared once. -/
  scratch_nodup : scratch.Nodup
  /-- The four retained registers have distinct tapes. -/
  registers_nodup : [gate.frame, gate.guess, gate.status, weight].Nodup
  /-- The scratch sweep cannot overwrite retained registers. -/
  scratch_separate : ∀ i ∈ [gate.frame, gate.guess, gate.status, weight], i ∉ scratch

/-- The live part of a successful visit, before or after the scratch reset. -/
structure ReplayLiveRegisters {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (weight : ReplayWeightState) : Prop where
  /-- The native stack holds the pending gates in visit order. -/
  stack_eq : cfg.stack = pendingGateBits pending
  /-- The visit still records success. -/
  success : cfg.tapes.workTapeSymbols layout.gate.status = some true
  /-- The input head is at the left boundary. -/
  input_pos : cfg.tapes.inputPos = 0
  /-- The visit has emitted no verdict. -/
  output_nil : cfg.tapes.output = []
  /-- The gate register still has a complete marked interval for the next pop. -/
  frame_word : ∃ word, word.length = N.size ∧
    cfg.tapes.workTapes layout.gate.frame = tapeOfList word
  /-- The gate register is at its first cell. -/
  frame_pos : cfg.tapes.workTapePos layout.gate.frame = 0
  /-- The encoded seed and total occupy the weight register from cell zero. -/
  weight_word : cfg.tapes.workTapes layout.weight = tapeOfList (encReplayWeightState weight)
  /-- The weight register is at its first cell. -/
  weight_pos : cfg.tapes.workTapePos layout.weight = 0
  /-- The head over the success flag stays at cell zero. -/
  status_pos : cfg.tapes.workTapePos layout.gate.status = 0

/-- The entry invariant for another visit. The guess register is marked, and the scratch
words are empty with their heads at their layout's origins. -/
structure ReplayVisitReady {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (weight : ReplayWeightState) : Prop
    extends ReplayLiveRegisters layout cfg pending weight where
  /-- Guessing can overwrite a complete fixed-width marked interval. -/
  guess_word : ∃ word, word.length = N.size ∧
    cfg.tapes.workTapes layout.gate.guess = tapeOfList word
  /-- The guess register is at its first cell. -/
  guess_pos : cfg.tapes.workTapePos layout.gate.guess = 0
  /-- All clearable scratch words are empty. -/
  scratch_blank : ∀ i ∈ layout.scratch, cfg.tapes.workTapes i = fun _ => none
  /-- All scratch heads are back at their initial positions. -/
  scratch_pos : ∀ i ∈ layout.scratch, cfg.tapes.workTapePos i = layout.origin i

private theorem ReplayVisitReady.withState {State State' : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (state : Option State') :
    ReplayVisitReady layout ⟨cfg.tapes.withState state, cfg.stack⟩ pending weight :=
  ⟨⟨ready.stack_eq, ready.success, ready.input_pos, ready.output_nil, ready.frame_word,
    ready.frame_pos, ready.weight_word, ready.weight_pos, ready.status_pos⟩,
    ready.guess_word, ready.guess_pos, ready.scratch_blank, ready.scratch_pos⟩


private theorem ReplayVisitLayout.retained_ne_frame (layout : ReplayVisitLayout k) {i : Fin k}
    (hi : i ∈ [layout.gate.guess, layout.gate.status, layout.weight]) :
    i ≠ layout.gate.frame := fun he => (List.nodup_cons.mp layout.registers_nodup).1 (he ▸ hi)

private theorem ReplayVisitReady.of_frame_replaced {First Second : Type}
    {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool First input} {out : AuxPDA.Cfg k Bool Bool Second input}
    {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (word : List Bool)
    (hlen : word.length = N.size)
    (hstack : out.stack = cfg.stack) (hinput : out.tapes.inputPos = cfg.tapes.inputPos)
    (houtput : out.tapes.output = cfg.tapes.output)
    (hheads : out.tapes.workTapePos = cfg.tapes.workTapePos)
    (hframe : out.tapes.workTapes layout.gate.frame = tapeOfList word)
    (hrest : ∀ i, i ≠ layout.gate.frame → out.tapes.workTapes i = cfg.tapes.workTapes i) :
    ReplayVisitReady layout out pending weight := by
  have hst : out.tapes.workTapeSymbols layout.gate.status = some true := by
    change out.tapes.workTapes layout.gate.status (out.tapes.workTapePos layout.gate.status) = _
    rw [hrest _ (layout.retained_ne_frame (by simp)), hheads]
    exact ready.success
  have hweight := (hrest _ (layout.retained_ne_frame (by simp))).trans ready.weight_word
  obtain ⟨guess, hguess, hgw⟩ := ready.guess_word
  refine ⟨⟨hstack.trans ready.stack_eq, hst, hinput.trans ready.input_pos,
    houtput.trans ready.output_nil, ⟨word, hlen, hframe⟩, ?_, hweight, ?_, ?_⟩,
    ⟨guess, hguess, (hrest _ (layout.retained_ne_frame (by simp))).trans hgw⟩, ?_, ?_, ?_⟩
  · rw [hheads]; exact ready.frame_pos
  · rw [hheads]; exact ready.weight_pos
  · rw [hheads]; exact ready.status_pos
  · rw [hheads]; exact ready.guess_pos
  · intro i hi
    have he : i ≠ layout.gate.frame := fun he =>
      (layout.scratch_separate _ (by simp)) (he ▸ hi)
    exact (hrest i he).trans (ready.scratch_blank i hi)
  · intro i hi
    rw [hheads]
    exact ready.scratch_pos i hi

open MultiTapeTM in
/-- Replacing the accumulator word preserves readiness for the same pending gates. -/
private theorem ReplayVisitReady.writeWeight {S : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool S input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (next : ReplayWeightState) :
    ReplayVisitReady layout
      { cfg with
        tapes := { cfg.tapes with
          workTapes := Function.update cfg.tapes.workTapes layout.weight
            (tapeOfList (encReplayWeightState next)) } }
      pending next := by
  have hframes := List.nodup_cons.mp layout.registers_nodup
  have hguesses := List.nodup_cons.mp hframes.2
  have hstatuses := List.nodup_cons.mp hguesses.2
  have hf : layout.gate.frame ≠ layout.weight := fun h => hframes.1 (by simp [h])
  have hg : layout.gate.guess ≠ layout.weight := fun h => hguesses.1 (by simp [h])
  have hs : layout.gate.status ≠ layout.weight := by
    simpa only [List.mem_singleton] using hstatuses.1
  obtain ⟨marks, hlen, hmark⟩ := ready.frame_word
  obtain ⟨guess, hguess, hguessWord⟩ := ready.guess_word
  refine ⟨⟨ready.stack_eq, ?_, ready.input_pos, ready.output_nil, ⟨marks, hlen, ?_⟩,
    ready.frame_pos, Function.update_self _ _ _, ready.weight_pos, ready.status_pos⟩,
    ⟨guess, hguess, ?_⟩, ready.guess_pos, ?_, ready.scratch_pos⟩
  · change Function.update cfg.tapes.workTapes layout.weight
      (tapeOfList (encReplayWeightState next)) layout.gate.status
      (cfg.tapes.workTapePos layout.gate.status) = _
    rw [Function.update_of_ne hs]
    exact ready.success
  · exact (Function.update_of_ne hf _ _).trans hmark
  · exact (Function.update_of_ne hg _ _).trans hguessWord
  · intro i hi
    have hne : i ≠ layout.weight := fun h => layout.scratch_separate _ (by simp) (h ▸ hi)
    exact (Function.update_of_ne hne _ _).trans (ready.scratch_blank i hi)

/-- The starting head bound of a ready visit comes from the scratch origins and the
zero coordinates of the four live registers. -/
theorem ReplayVisitReady.abs_workTapePos_le {State : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (radius : ℕ)
    (cover : ∀ i, i ∈ [layout.gate.frame, layout.gate.guess, layout.gate.status, layout.weight] ∨
      i ∈ layout.scratch)
    (horigin : ∀ i ∈ layout.scratch, |layout.origin i| ≤ (radius : ℤ)) :
    ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ) := by
  intro i
  rcases cover i with hi | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have hz : cfg.tapes.workTapePos i = 0 := by
      rcases hi with rfl | rfl | rfl | rfl
      · exact ready.frame_pos
      · exact ready.guess_pos
      · exact ready.status_pos
      · exact ready.weight_pos
    rw [hz, abs_zero]
    exact Int.natCast_nonneg _
  · rw [ready.scratch_pos i hi]
    exact horigin i hi

/-- The retained gate tag decides whether the guess on the OR tape must be unpacked. -/
def replayVisitWasOr (layout : ReplayVisitLayout k) (inp : Option Bool)
    (work : Fin k → Option Bool) (top : Option Bool) : Bool :=
  match gateVisitKind layout.gate inp work top with
  | .or => true
  | _ => false

/-- Select the unpacking sweep for an OR gate and the ordinary sweep for the other cases. -/
noncomputable def replayVisitReset (layout : ReplayVisitLayout k) :=
  dispatch (restoreGateScratch layout.gate layout.scratch) (replayVisitWasOr layout)

private theorem replayVisitReset_actions_length_le_one (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool _ input) :
    ((replayVisitReset layout).actions cfg).length ≤ 1 := by
  apply Dispatch.actions_length_le_one
  intro packed
  exact ofDeterministic_actions_length_le_one _

open MultiTapeTM in
/-- The selected cleanup sweep halts within the cost of erasing the allocated words and,
after an OR visit, unpacking the guess. This clock also applies when the visit rejected. -/
theorem replayVisitReset_runBranch {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (parent : Option (List Bool))
    (hmode : Dispatch.selected (replayVisitWasOr layout) cfg = parent.isSome)
    (guess : List Bool) (words : Fin k → List Bool) (offsets : Fin k → ℕ)
    (hpacked : ∀ word, parent = some word →
      cfg.tapes.workTapes layout.gate.guess =
        (fun z => tapeOfList (frame word ++ guess) (z + (frame word).length)) ∧
      cfg.tapes.workTapePos layout.gate.guess = -(frame word).length)
    (ht : ∀ i ∈ layout.scratch, cfg.tapes.workTapes i =
      fun z => tapeOfList (words i) (z - layout.origin i))
    (hh : ∀ i ∈ layout.scratch, cfg.tapes.workTapePos i = (offsets i : ℤ) + layout.origin i)
    (hb : ∀ i ∈ layout.scratch, offsets i ≤ (words i).length) :
    let machine := replayVisitReset layout
    let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
      ((layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
    let data := restoredGateScratch layout.gate layout.scratch layout.origin parent.isSome
      guess cfg.tapes
    let done := Dispatch.embed
      (State := fun packed => (if packed then EraseFrameState else Unit) ⊕
        ClearWorkTapesState layout.scratch) parent.isSome ⟨data.withState none, cfg.stack⟩
    machine.HaltsWithin (cost + 1) (Sequential.start machine cfg) ∧
      ∃ trace, machine.runBranch (Sequential.start machine cfg) trace = some done := by
  let tapes := layout.gate
  have hg : tapes.guess ∉ layout.scratch :=
    layout.scratch_separate _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hclock, trace, hrun, _⟩ := restoreGateScratch_runBranch tapes layout.scratch
    layout.scratch_nodup hg cfg parent guess words layout.origin offsets hpacked ht hh hb
  let phase := restoreGateScratch tapes layout.scratch
  let select := replayVisitWasOr layout
  let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
    ((layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
  have hc : (phase (Dispatch.selected select cfg)).HaltsWithin cost
      (Dispatch.start phase (Dispatch.selected select cfg) cfg) := by
    rw [show Dispatch.selected select cfg = parent.isSome from hmode]
    exact hclock
  refine ⟨Dispatch.haltsWithin_entry phase select cfg cost hc, 0 :: trace, ?_⟩
  change (dispatch phase (replayVisitWasOr layout)).runBranch (Dispatch.entry _ cfg) _ = _
  rw [Dispatch.runBranch_entry, hmode]
  let data := restoredGateScratch tapes layout.scratch layout.origin parent.isSome guess cfg.tapes
  have hs : (phase parent.isSome).runBranch (Dispatch.start phase parent.isSome cfg) trace =
      some ⟨data.withState none, cfg.stack⟩ := hrun
  rw [hs]
  rfl

open MultiTapeTM in
/-- A successful visit whose scratch words still occupy their allocated intervals can restore
the full entry invariant. In the OR case the guess interval is recovered by removing its packed
prefix, and in every case the seed and accumulated weight are retained. -/
theorem replayVisitReset_ready {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N)) (weight : ReplayWeightState)
    (live : ReplayLiveRegisters layout cfg pending weight)
    (parent : Option (List Bool))
    (hmode : Dispatch.selected (replayVisitWasOr layout) cfg = parent.isSome)
    (guess : List Bool) (hglen : guess.length = N.size)
    (hguess : cfg.tapes.workTapes layout.gate.guess = match parent with
      | none => tapeOfList guess
      | some word => fun z => tapeOfList (frame word ++ guess) (z + (frame word).length))
    (hguessPos : cfg.tapes.workTapePos layout.gate.guess = match parent with
      | none => 0
      | some word => -(frame word).length)
    (words : Fin k → List Bool) (offsets : Fin k → ℕ)
    (ht : ∀ i ∈ layout.scratch, cfg.tapes.workTapes i =
      fun z => tapeOfList (words i) (z - layout.origin i))
    (hh : ∀ i ∈ layout.scratch, cfg.tapes.workTapePos i = (offsets i : ℤ) + layout.origin i)
    (hb : ∀ i ∈ layout.scratch, offsets i ≤ (words i).length) :
    let machine := replayVisitReset layout
    let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
      ((layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
    machine.HaltsWithin (cost + 1) (Sequential.start machine cfg) ∧
      ∃ trace out, machine.runBranch (Sequential.start machine cfg) trace = some out ∧
        out.Halted ∧ ReplayVisitReady layout out pending weight := by
  let tapes := layout.gate
  let cores := [tapes.frame, tapes.guess, tapes.status, layout.weight]
  have hg : tapes.guess ∉ layout.scratch :=
    layout.scratch_separate _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpacked (word : List Bool) (he : parent = some word) :
      cfg.tapes.workTapes tapes.guess =
        (fun z => tapeOfList (frame word ++ guess) (z + (frame word).length)) ∧
      cfg.tapes.workTapePos tapes.guess = -(frame word).length := by
    subst parent
    exact ⟨hguess, hguessPos⟩
  obtain ⟨hclock, trace, hrun⟩ :=
    replayVisitReset_runBranch layout cfg parent hmode guess words offsets hpacked ht hh hb
  let data := restoredGateScratch tapes layout.scratch layout.origin parent.isSome guess cfg.tapes
  have hkeep (i : Fin k) (hi : i ∈ cores) (hne : i ≠ tapes.guess) :
      data.workTapes i = cfg.tapes.workTapes i ∧ data.workTapePos i = cfg.tapes.workTapePos i := by
    simp [data, restoredGateScratch, Cfg.withState, layout.scratch_separate i hi, hne]
  have hn : cores.Nodup := layout.registers_nodup
  have hfg : tapes.frame ≠ tapes.guess := fun he =>
    (List.nodup_cons.mp hn).1 (he ▸ List.mem_cons_self)
  have hgs := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  have hsg : tapes.status ≠ tapes.guess := fun he => hgs (he ▸ List.mem_cons_self)
  have hwg : layout.weight ≠ tapes.guess := fun he =>
    hgs (he ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hframe := hkeep tapes.frame (by simp [cores]) hfg
  have hstatus := hkeep tapes.status (by simp [cores]) hsg
  have hweight := hkeep layout.weight (by simp [cores]) hwg
  refine ⟨hclock, trace, _, hrun, rfl,
    ⟨⟨live.stack_eq, ?_, live.input_pos, live.output_nil, ?_, hframe.2.trans live.frame_pos,
      hweight.1.trans live.weight_word, hweight.2.trans live.weight_pos,
      hstatus.2.trans live.status_pos⟩,
      ⟨guess, hglen, ?_⟩, ?_, ?_, ?_⟩⟩
  · change data.workTapes tapes.status (data.workTapePos tapes.status) = some true
    rw [hstatus.1, hstatus.2]
    exact live.success
  · obtain ⟨word, hw, htape⟩ := live.frame_word
    exact ⟨word, hw, hframe.1.trans htape⟩
  · change data.workTapes tapes.guess = tapeOfList guess
    cases parent with
    | none => simpa [data, restoredGateScratch, Cfg.withState, tapes, hg] using hguess
    | some _ => simp [data, restoredGateScratch, Cfg.withState, hg]
  · change data.workTapePos tapes.guess = 0
    cases parent with
    | none => simpa [data, restoredGateScratch, Cfg.withState, tapes, hg] using hguessPos
    | some _ => simp [data, restoredGateScratch, Cfg.withState, hg]
  · intro i hi
    change data.workTapes i = _
    simp [data, restoredGateScratch, Cfg.withState, hi]
  · intro i hi
    change data.workTapePos i = _
    simp [data, restoredGateScratch, Cfg.withState, hi]

open MultiTapeTM in
/-- A scratch tape holds one contiguous word at its reset origin. Its head is on the word
or the blank cell immediately after it. -/
private def ReplayScratchWord (tape : ℤ → Option Bool) (head origin : ℤ) (width : ℕ) : Prop :=
  ∃ (word : List Bool) (offset : ℕ), word.length ≤ width ∧ offset ≤ word.length ∧
    tape = (fun z => tapeOfList word (z - origin)) ∧ head = (offset : ℤ) + origin

private theorem ReplayScratchWord.mono {tape : ℤ → Option Bool} {head origin : ℤ} {a b : ℕ}
    (h : ReplayScratchWord tape head origin a) (hle : a ≤ b) :
    ReplayScratchWord tape head origin b := by
  obtain ⟨word, offset, hlen, hpos, ht, hh⟩ := h
  exact ⟨word, offset, hlen.trans hle, hpos, ht, hh⟩

open MultiTapeTM in
private theorem replayScratchWord_atOrigin (word : List Bool) {origin : ℤ} {width : ℕ}
    (hwidth : word.length ≤ width) :
    ReplayScratchWord (fun z => tapeOfList word (z - origin)) origin origin width :=
  ⟨word, 0, hwidth, Nat.zero_le _, rfl, (zero_add _).symm⟩

private theorem replayScratchWord_blank (origin : ℤ) (width : ℕ) :
    ReplayScratchWord (fun _ => none) origin origin width := by
  simpa using replayScratchWord_atOrigin (origin := origin) [] (Nat.zero_le width)

private def ReplayScratchWithin {State : Type} (layout : ReplayVisitLayout k)
    (cfg : Cfg k Bool State input) (width : ℕ) : Prop :=
  ∀ i ∈ layout.scratch, ReplayScratchWord (cfg.workTapes i) (cfg.workTapePos i)
    (layout.origin i) width

open MultiTapeTM in
/-- A cap on each contiguous scratch word yields a uniform cleanup clock. On successful
branches, the same cleanup restores the full entry invariant for the next visit. -/
private theorem replayVisitReset_of_scratchWithin {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (parent : Option (List Bool))
    (hmode : Dispatch.selected (replayVisitWasOr layout) cfg = parent.isSome)
    (guess : List Bool) (hglen : guess.length = N.size)
    (hguess : cfg.tapes.workTapes layout.gate.guess = match parent with
      | none => tapeOfList guess
      | some word => fun z => tapeOfList (frame word ++ guess) (z + (frame word).length))
    (hguessPos : cfg.tapes.workTapePos layout.gate.guess = match parent with
      | none => 0
      | some word => -(frame word).length)
    (width : ℕ) (hscratch : ReplayScratchWithin layout cfg.tapes width) :
    let machine := replayVisitReset layout
    let entry := Sequential.start machine cfg
    let fuel := parent.elim 1 (fun word => 2 * word.length + 1) +
      (layout.scratch.length * (4 * width + 5) + 2)
    machine.HaltsWithin fuel entry ∧
      (∀ trace out, machine.runBranch entry trace = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status =
          cfg.tapes.workTapeSymbols layout.gate.status) ∧
      ∀ (pending : List (Fin N)) (weight : ReplayWeightState),
        ReplayLiveRegisters layout cfg pending weight →
        ∃ trace out, machine.runBranch entry trace = some out ∧
          out.Halted ∧ ReplayVisitReady layout out pending weight := by
  classical
  intro machine entry fuel
  have hw (i : Fin k) :
      ∃ (word : List Bool) (offset : ℕ), i ∈ layout.scratch →
        word.length ≤ width ∧ offset ≤ word.length ∧
        cfg.tapes.workTapes i = (fun z => tapeOfList word (z - layout.origin i)) ∧
        cfg.tapes.workTapePos i = (offset : ℤ) + layout.origin i := by
    by_cases hi : i ∈ layout.scratch
    · obtain ⟨word, offset, h⟩ := hscratch i hi
      exact ⟨word, offset, fun _ => h⟩
    · exact ⟨[], 0, fun hm => (hi hm).elim⟩
  choose words offsets hword using hw
  have hbuf (i) (hi : i ∈ layout.scratch) := hword i hi
  have hsum :
      (layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum ≤
        layout.scratch.length * (4 * width + 5) := by
    rw [← List.length_map (f := fun i => offsets i + 2 + 3 * ((words i).length + 1))]
    apply List.sum_le_length_nsmul
    rintro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hwidth, hoffset, _, _⟩ := hword i hi
    change offsets i + 2 + 3 * ((words i).length + 1) ≤ 4 * width + 5
    omega
  have hpacked (word : List Bool) (he : parent = some word) :
      cfg.tapes.workTapes layout.gate.guess =
        (fun z => tapeOfList (frame word ++ guess) (z + (frame word).length)) ∧
      cfg.tapes.workTapePos layout.gate.guess = -(frame word).length := by
    subst parent
    exact ⟨hguess, hguessPos⟩
  have ht (i) (hi : i ∈ layout.scratch) := (hbuf i hi).2.2.1
  have hp (i) (hi : i ∈ layout.scratch) := (hbuf i hi).2.2.2
  have hl (i) (hi : i ∈ layout.scratch) := (hbuf i hi).2.1
  obtain ⟨hclock, cleanupTrace, hcleanup⟩ :=
    replayVisitReset_runBranch layout cfg parent hmode guess words offsets
    hpacked ht hp hl
  refine ⟨hclock.mono ?_, ?_, fun pending weight live => ?_⟩
  · dsimp only [fuel]
    omega
  · intro trace out hr hh
    have htrace := runBranch_unique_of_actions_length_le_one machine
      (replayVisitReset_actions_length_le_one layout) hr hcleanup hh rfl
    rw [htrace, hcleanup, Option.some.injEq] at hr
    subst out
    have hstatus : layout.gate.status ∉ layout.scratch :=
      layout.scratch_separate _ (by simp)
    have hne : layout.gate.status ≠ layout.gate.guess := by
      have h := (List.nodup_cons.mp (List.nodup_cons.mp layout.registers_nodup).2).1
      intro he
      exact h (he ▸ List.mem_cons_self)
    change (restoredGateScratch layout.gate layout.scratch layout.origin parent.isSome
      guess cfg.tapes).workTapeSymbols layout.gate.status = _
    simp [Cfg.workTapeSymbols, restoredGateScratch, Cfg.withState, hstatus, hne]
  · exact (replayVisitReset_ready layout cfg pending weight live parent hmode guess hglen
      hguess hguessPos words offsets ht hp hl).2

open MultiTapeTM in
/-- Start the pending stack with the root by pushing its reversed frame, then rewind the
same register so it can receive the first popped gate. -/
noncomputable def startReplayStack (tape : Fin k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ RewindWorkState) :=
  (pushWorkWord tape).seq (rewindAuxWorkWord tape)

open MultiTapeTM in
private theorem startReplayStack_actions_length_le_one (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input) :
    ((startReplayStack tape).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (input := input) (pushWorkWord tape)
    (rewindAuxWorkWord tape) (pushWorkWord_actions_length_le_one tape)
    (rewindAuxWorkWord_actions_length_le_one tape) cfg

open MultiTapeTM in
/-- A ready setup with an empty stack and a reversed root word becomes ready for the first
visit. The start-up has one complete trace and keeps the seed, total, and scratch registers. -/
theorem startReplayStack_runBranch (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (root : Fin N) (weight : ReplayWeightState)
    (ready : ReplayVisitReady layout cfg ([] : List (Fin N)) weight)
    (hstate : cfg.tapes.state = some ())
    (hframe : cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse) :
    let machine := startReplayStack layout.gate.frame
    let entry := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let finish : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
    machine.HaltsWithin (2 * N.size + 3) entry ∧
      (∃! trace, machine.runBranch entry trace = some finish) ∧
      ReplayVisitReady layout finish [root] weight := by
  let tape := layout.gate.frame
  let word := (finWord root).reverse
  have hw : word.length = N.size := by simp [word]
  have hread (j : ℕ) (_ : j ≤ N.size) :
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) = word[j]? := by
    rw [show cfg.tapes.workTapePos tape = 0 from ready.frame_pos, hframe, zero_add,
      tapeOfList_ofNat]
  obtain ⟨mid, hpush, hhalt, hstack, hwork, hheads, hinput, houtput⟩ :=
    pushGateFrame_runBranch tape cfg root [] hstate ready.stack_eq hread
  have hmid : mid.tapes.workTapePos tape = (N.size : ℤ) := by
    rw [hheads, Function.update_self, show cfg.tapes.workTapePos tape = 0 from ready.frame_pos,
      zero_add]
  obtain ⟨after, ⟨ht, hrewind⟩, _⟩ := rewindAuxWorkWord_runBranch tape mid word N.size
    (congrFun hwork tape |>.trans hframe) hmid hw.ge
  have hcleanHeads : Function.update mid.tapes.workTapePos tape 0 = cfg.tapes.workTapePos := by
    rw [hheads, Function.update_idem, ← show cfg.tapes.workTapePos tape = 0 from ready.frame_pos,
      Function.update_eq_self]
  let finish : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
    ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
  have hr := Sequential.runBranch_append (pushWorkWord tape) (rewindAuxWorkWord tape)
    hpush hhalt hrewind
  have hs : (startReplayStack tape).runBranch (Sequential.left (rewindAuxWorkWord tape) cfg)
      (List.replicate (N.size + 1) 0 ++ after) = some finish := by
    refine hr.trans (congrArg some (AuxPDA.Cfg.ext ?_ hstack))
    exact Cfg.ext rfl hinput hwork hcleanHeads houtput
  have hdet := startReplayStack_actions_length_le_one (input := input) tape
  have hc := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hs rfl
  have hlen : (List.replicate (N.size + 1) (0 : ℕ) ++ after).length ≤ 2 * N.size + 3 := by
    simp only [List.length_append, List.length_replicate]
    omega
  refine ⟨hc.mono hlen, ⟨_, hs, ?_⟩,
    ⟨⟨rfl, ready.success, ready.input_pos, ready.output_nil, ready.frame_word, ready.frame_pos,
      ready.weight_word, ready.weight_pos, ready.status_pos⟩, ready.guess_word, ready.guess_pos,
      ready.scratch_blank, ready.scratch_pos⟩⟩
  exact fun _ hu => runBranch_unique_of_actions_length_le_one _ hdet hu hs rfl rfl

/-- One visit of the repeated controller. It pops the current gate, advances its weight
register, inspects the gate and runs its transfer, then cleans the scratch tapes. -/
noncomputable def nativeReplayVisit {Weight Inspect Check : Type} (layout : ReplayVisitLayout k)
    (weight : CountingAuxPDA k Bool Bool Weight) (inspect : CountingAuxPDA k Bool Bool Inspect)
    (check : CountingAuxPDA k Bool Bool Check) :=
  (gateVisit layout.gate (weight.seq inspect) check).seq (replayVisitReset layout)

/-- A bounded reset of the tapes left by each gate branch extends the same branch with a unique
suffix. Including the reset preserves the exact completed-branch multiplicity and adds at
most its clock to the time and head-position bounds. -/
theorem nativeReplayVisit_branches {Weight Inspect Check : Type} (layout : ReplayVisitLayout k)
    (weight : CountingAuxPDA k Bool Bool Weight) (inspect : CountingAuxPDA k Bool Bool Inspect)
    (check : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool (GateVisitState (Weight ⊕ Inspect) Check) input)
    {fuel bound : ℕ} :
    let visit := gateVisit layout.gate (weight.seq inspect) check
    let reset := replayVisitReset layout
    let entry := Sequential.left reset cfg
    visit.HaltsWithin fuel cfg →
    (∀ before mid, visit.runBranch cfg before = some mid → mid.Halted →
      reset.HaltsWithin bound (Sequential.start reset mid)) →
    (nativeReplayVisit layout weight inspect check).HaltsWithin (fuel + bound) entry ∧
      (∃ correspondence : ↥(visit.branches fuel cfg) ≃
          ↥((nativeReplayVisit layout weight inspect check).branches (fuel + bound) entry),
        ∀ before, ∃ mid after final,
          visit.runBranch cfg before.val = some mid ∧ mid.Halted ∧
          reset.runBranch (Sequential.start reset mid) after = some final ∧ final.Halted ∧
          (correspondence before).val = before.val ++ after) ∧
      ∀ {r : ℕ}, (∀ choices out, visit.runBranch cfg choices = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ)) →
        ∀ choices out, (nativeReplayVisit layout weight inspect check).runBranch
          entry choices = some out → ∀ i, |out.tapes.workTapePos i| ≤ (r + bound : ℕ) := by
  intro visit reset entry hvisit hreset
  refine ⟨Sequential.haltsWithin_left visit reset hvisit hreset,
    Sequential.branches_equiv_of_deterministic_second visit reset cfg hvisit
      (replayVisitReset_actions_length_le_one layout) hreset, ?_⟩
  intro r hwork choices out hrun
  apply Sequential.runBranch_workTapePos visit reset cfg
    (P := fun pos => ∀ i, |pos i| ≤ (r + bound : ℕ)) _ _ hrun
  · intro before mid hb i
    exact (hwork before mid hb i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))
  · intro before mid hb hh after final hf
    exact abs_workTapePos_le_of_length_le hf (hwork before mid hb)
      ((hreset before mid hb hh).length_le hf)

/-- A case trace first acquires the deterministic dispatcher prefix and then the reset
suffix. The correspondence tracks the resulting trace and its complete configuration. -/
private theorem nativeReplayVisit_case_equiv {Weight Inspect Check Case : Type}
    (layout : ReplayVisitLayout k) (weight : CountingAuxPDA k Bool Bool Weight)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (check : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool (GateVisitState (Weight ⊕ Inspect) Check) input)
    (caseMachine : CountingAuxPDA k Bool Bool Case) (caseStart : AuxPDA.Cfg k Bool Bool Case input)
    (prefixTrace : List ℕ → List ℕ) (hinj : Function.Injective prefixTrace)
    (tagged : AuxPDA.Cfg k Bool Bool Case input →
      AuxPDA.Cfg k Bool Bool (GateVisitState (Weight ⊕ Inspect) Check) input)
    (htagged : ∀ out, out.Halted → (tagged out).Halted)
    {fuel caseFuel bound radius : ℕ} :
    let visit := gateVisit layout.gate (weight.seq inspect) check
    let reset := replayVisitReset layout
    let body := nativeReplayVisit layout weight inspect check
    let entry := Sequential.left reset cfg
    visit.HaltsWithin fuel cfg →
    (∀ trace out, visit.runBranch cfg trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    visit.branches fuel cfg = (caseMachine.branches caseFuel caseStart).image prefixTrace →
    (∀ trace out, caseMachine.runBranch caseStart trace = some out →
      visit.runBranch cfg (prefixTrace trace) = some (tagged out)) →
    (∀ trace out, caseMachine.runBranch caseStart trace = some out → out.Halted →
      reset.HaltsWithin bound (Sequential.start reset (tagged out))) →
    body.HaltsWithin (fuel + bound) entry ∧
      (∀ trace out, body.runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius + bound : ℕ)) ∧
      ∃ traces : ↥(caseMachine.branches caseFuel caseStart) ≃ ↥(body.branches (fuel + bound) entry),
        ∀ before out, caseMachine.runBranch caseStart before.val = some out → out.Halted →
          ∃ after final, reset.runBranch (Sequential.start reset (tagged out)) after = some final ∧
            final.Halted ∧ (traces before).val = prefixTrace before.val ++ after ∧
            body.runBranch entry (traces before).val = some (Sequential.right final) := by
  intro visit reset body entry hc hpos hb happend hreset
  have hresetVisit (trace out) (hr : visit.runBranch cfg trace = some out) (hh : out.Halted) :
      reset.HaltsWithin bound (Sequential.start reset out) := by
    have hm := (visit.mem_branches_iff cfg fuel trace).mpr ⟨hc.length_le hr, out, hr, hh⟩
    rw [hb] at hm
    obtain ⟨suffix, hs, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_, done, hcase, hd⟩ :=
      (caseMachine.mem_branches_iff caseStart caseFuel suffix).mp hs
    rw [happend suffix done hcase, Option.some.injEq] at hr
    exact hr ▸ hreset suffix done hcase hd
  obtain ⟨hbody, ⟨clean, hclean⟩, hspace⟩ :=
    nativeReplayVisit_branches layout weight inspect check cfg hc hresetVisit
  let encode : ↥(caseMachine.branches caseFuel caseStart) → ↥(visit.branches fuel cfg) :=
    fun b => ⟨prefixTrace b.val, by rw [hb]; exact Finset.mem_image.mpr ⟨_, b.property, rfl⟩⟩
  have encode_bij : Function.Bijective encode := by
    constructor
    · intro a b h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    · intro b
      have hm := congrArg (fun ts : Finset (List ℕ) => b.val ∈ ts) hb
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp (hm.mp b.property)
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  let lift := Equiv.ofBijective encode encode_bij
  refine ⟨hbody, hspace hpos, lift.trans clean, ?_⟩
  intro before out hr hh
  obtain ⟨mid, after, final, hm, _, ha, hf, htrace⟩ := hclean (lift before)
  have hrun := happend before.val out hr
  change visit.runBranch cfg (prefixTrace before.val) = some mid at hm
  rw [hrun, Option.some.injEq] at hm
  subst mid
  refine ⟨after, final, ha, hf, htrace, ?_⟩
  change body.runBranch entry (clean (lift before)).val = _
  rw [htrace]
  exact Sequential.runBranch_append visit reset hrun (htagged out hh) ha

/-! ## Combined compiler-query workspace -/

/-- Four retained registers, eight local scratch registers, and a separate block for each
callback. Each callback's final tape supplies its stored input prefix. -/
private abbrev replayWorkTapes (kw ki ko : ℕ) :=
  12 + (kw + 1 + 1) + (ki + 1 + 1) + (ko + 1 + 1)

private def replayRegister (kw ki ko : ℕ) : Fin 12 ↪ Fin (replayWorkTapes kw ki ko) :=
  Fin.castLEEmb (by unfold replayWorkTapes; omega)

private def replayWeightQuery (kw ki ko : ℕ) :
    Fin (kw + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  ((Fin.natAddEmb 12).trans (Fin.castAddEmb (ki + 1 + 1))).trans (Fin.castAddEmb (ko + 1 + 1))

private def replayKindQuery (kw ki ko : ℕ) :
    Fin (ki + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  (Fin.natAddEmb (12 + (kw + 1 + 1))).trans (Fin.castAddEmb (ko + 1 + 1))

private def replayOrQuery (kw ki ko : ℕ) :
    Fin (ko + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  Fin.natAddEmb (12 + (kw + 1 + 1) + (ki + 1 + 1))

private def compiledReplayLayout (kw ki ko : ℕ) : ReplayVisitLayout (replayWorkTapes kw ki ko) where
  gate :=
    { frame := replayRegister kw ki ko 0
      guess := replayRegister kw ki ko 1
      status := replayRegister kw ki ko 2
      left := replayOrQuery kw ki ko (Fin.last ko).castSucc
      right := replayRegister kw ki ko 10
      tagBits := fun i => replayRegister kw ki ko ((Fin.natAdd 7 i).castAdd 2) }
  weight := replayRegister kw ki ko 3
  scratch := (List.finRange _).filter fun i => 4 ≤ i.val
  origin := fun i => if i = replayWeightQuery kw ki ko (Fin.last (kw + 1)) ∨
      i = replayKindQuery kw ki ko (Fin.last (ki + 1)) ∨
      i = replayOrQuery kw ki ko (Fin.last (ko + 1)) then 1 else 0
  scratch_nodup := (List.nodup_finRange _).filter _
  registers_nodup := by
    simp [replayRegister, List.nodup_cons, Fin.ext_iff]
  scratch_separate := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl) <;> simp [replayRegister]

private theorem compiledReplayLayout_cover (kw ki ko : ℕ) :
    let layout := compiledReplayLayout kw ki ko
    ∀ i, i ∈ [layout.gate.frame, layout.gate.guess, layout.gate.status, layout.weight] ∨
      i ∈ layout.scratch := by
  intro layout i
  simp only [layout, compiledReplayLayout, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, replayRegister, Fin.ext_iff,
    Fin.coe_castLEEmb, Fin.val_castLE]
  omega

private theorem compiledReplayLayout_origin_le (kw ki ko : ℕ)
    (i : Fin (replayWorkTapes kw ki ko)) :
    |(compiledReplayLayout kw ki ko).origin i| ≤ 1 := by
  unfold compiledReplayLayout
  dsimp only
  split <;> decide

private theorem compiledReplayLayout_ready_head_bound {kw ki ko count : ℕ}
    {State : Type} {input : List Bool}
    {c : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool State input}
    {pending : List (Fin count)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) c pending weight) :
    ∀ i, |c.tapes.workTapePos i| ≤ 1 :=
  ready.abs_workTapePos_le 1 (compiledReplayLayout_cover kw ki ko)
    fun i _ => compiledReplayLayout_origin_le kw ki ko i

private theorem compiledReplayLayout_query_scratch (kw ki ko : ℕ) :
    let layout := compiledReplayLayout kw ki ko
    (∀ i : Fin (kw + 1), replayWeightQuery kw ki ko i.castSucc ∈ layout.scratch ∧
      layout.origin (replayWeightQuery kw ki ko i.castSucc) = 0) ∧
    (∀ i : Fin (ki + 1), replayKindQuery kw ki ko i.castSucc ∈ layout.scratch ∧
      layout.origin (replayKindQuery kw ki ko i.castSucc) = 0) ∧
    (∀ i : Fin (ko + 1), replayOrQuery kw ki ko i.castSucc ∈ layout.scratch ∧
      layout.origin (replayOrQuery kw ki ko i.castSucc) = 0) := by
  dsimp only
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [compiledReplayLayout, replayWeightQuery, replayKindQuery, replayOrQuery,
      Fin.ext_iff] <;> omega

private def replayWeightInput (kw ki ko : ℕ) : Fin 4 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayWeightQuery kw ki ko (Fin.last (kw + 1)), replayRegister kw ki ko 0,
    replayRegister kw ki ko 4, replayRegister kw ki ko 3]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayWeightQuery] at h ⊢ <;> omega

private def replayWeightOutput (kw ki ko : ℕ) : Fin 3 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayRegister kw ki ko 3, replayWeightQuery kw ki ko (Fin.last kw).castSucc,
    replayRegister kw ki ko 4]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayWeightQuery] at h ⊢ <;> omega

private def replayKindInput (kw ki ko : ℕ) : Fin 3 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayKindQuery kw ki ko (Fin.last (ki + 1)), replayRegister kw ki ko 0,
    replayRegister kw ki ko 5]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayKindQuery] at h ⊢ <;> omega

private def replayKindOutput (kw ki ko : ℕ) : Fin 7 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayRegister kw ki ko 7, replayRegister kw ki ko 8, replayRegister kw ki ko 9,
    replayOrQuery kw ki ko (Fin.last ko).castSucc, replayRegister kw ki ko 10,
    replayKindQuery kw ki ko (Fin.last ki).castSucc, replayRegister kw ki ko 11]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayOrQuery, replayKindQuery] at h ⊢ <;> omega

private def replayOrInput (kw ki ko : ℕ) : Fin 4 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayOrQuery kw ki ko (Fin.last (ko + 1)), replayRegister kw ki ko 0,
    replayRegister kw ki ko 6, replayRegister kw ki ko 1]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayOrQuery] at h ⊢ <;> omega

private theorem replayWeightQuery_separate (kw ki ko : ℕ) (i : Fin (kw + 1)) :
    replayWeightQuery kw ki ko i.castSucc ∉ Set.range (replayWeightInput kw ki ko) := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp [replayWeightInput, replayWeightQuery, replayRegister, Fin.ext_iff] at hj <;>
    omega

private theorem replayKindQuery_separate (kw ki ko : ℕ) (i : Fin (ki + 1)) :
    replayKindQuery kw ki ko i.castSucc ∉ Set.range (replayKindInput kw ki ko) := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp [replayKindInput, replayKindQuery, replayRegister, Fin.ext_iff] at hj <;>
    omega

private theorem replayOrQuery_separate (kw ki ko : ℕ) (i : Fin (ko + 1)) :
    replayOrQuery kw ki ko i.castSucc ∉ Set.range (replayOrInput kw ki ko) := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp [replayOrInput, replayOrQuery, replayRegister, Fin.ext_iff] at hj <;> omega

private theorem replayKindOutput_tagBits (kw ki ko : ℕ) (i : Fin 3) :
    (compiledReplayLayout kw ki ko).gate.tagBits i =
      replayKindOutput kw ki ko ((i.castAdd 2).castAdd 2) := by
  fin_cases i <;> rfl

open MultiTapeTM in
/-- The three stored-prefix callbacks share the retained registers of one replay visit.
The OR callback's output tape doubles as the left child tape of the inspection phase. -/
private noncomputable def compiledReplayVisit {kw ki ko : ℕ} {Qw Qi Qo : Type}
    (weight : MultiTapeTM (kw + 1) Bool Qw) (kind : MultiTapeTM (ki + 1) Bool Qi)
    (orChild : MultiTapeTM (ko + 1) Bool Qo) :=
  nativeReplayVisit (compiledReplayLayout kw ki ko)
    (advanceNativeReplayWeight weight (replayWeightQuery kw ki ko)
      (replayWeightInput kw ki ko) (replayWeightOutput kw ki ko))
    (inspectGateAnswer kind (replayKindQuery kw ki ko) (replayKindInput kw ki ko)
      (replayKindOutput kw ki ko))
    (packedOrCheck orChild (replayOrQuery kw ki ko) (replayOrInput kw ki ko))

open MultiTapeTM in
private theorem compiledReplayVisit_finite {kw ki ko : ℕ} {Qw Qi Qo : Type}
    [Finite Qw] [Finite Qi] [Finite Qo]
    (weight : MultiTapeTM (kw + 1) Bool Qw) (kind : MultiTapeTM (ki + 1) Bool Qi)
    (orChild : MultiTapeTM (ko + 1) Bool Qo) :
    (fun {State : Type} (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool State) =>
      Finite State) (compiledReplayVisit weight kind orChild) := by
  let : Finite (GateKind Unit) := Finite.of_equiv _ (GateKind.equivSum Unit).symm
  let {Check : Type} [Finite Check] (tag : GateKind Unit) : Finite (GateCaseState Check tag) := by
    cases tag with
    | leaf => infer_instance
    | and inputs => cases inputs <;> infer_instance
    | or => infer_instance
  let (scratch : List (Fin (replayWorkTapes kw ki ko))) (packed : Bool) :
      Finite ((if packed then EraseFrameState else Unit) ⊕ ClearWorkTapesState scratch) := by
    cases packed
    · exact (inferInstance : Finite (Unit ⊕ ClearWorkTapesState scratch))
    · exact (inferInstance : Finite (EraseFrameState ⊕ ClearWorkTapesState scratch))
  simp only [ite_true]
  change Finite ((_ ⊕ (_ ⊕ Option (Σ tag : GateKind Unit, GateCaseState _ tag))) ⊕ _)
  repeat' first
    | exact inferInstance
    | refine @Finite.instSum _ _ ?_ ?_

open MultiTapeTM in
/-- A buffered deterministic callback can run with arbitrary surrounding tapes and stack.
The space bound includes one visited cell for each unselected tape. -/
private def ReplayBufferedQuery {k : ℕ} {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (input request answer : List Bool) (clock space : ℕ) : Prop :=
  ∀ {m : ℕ} (layout : Fin (k + 1 + 1) ↪ Fin m)
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool),
    let pre := frame request
    let cfg := embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input))) tapes heads
    let result := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) [])
    let query := prefixQuery tm layout (StackSym := Bool)
    ∃ fuel ≤ clock, query.HaltsWithin fuel ⟨cfg, stack⟩ ∧
      (MultiTapeNTM.RunPath.ofDeterministic ((InputPrefix.machine tm).extendTapes layout)
        cfg fuel).space ≤ space + (m - (k + 1 + 1)) ∧
      ∃ trace, query.runBranch ⟨cfg, stack⟩ trace = some ⟨embed layout result tapes heads, stack⟩

open MultiTapeTM in
private theorem ReplayBufferedQuery.mono {k : ℕ} {Q : Type}
    {tm : MultiTapeTM (k + 1) Bool Q} {request answer : List Bool} {clock space clock' space' : ℕ}
    (h : ReplayBufferedQuery tm input request answer clock space)
    (hc : clock ≤ clock') (hs : space ≤ space') :
    ReplayBufferedQuery tm input request answer clock' space' := by
  intro m layout tapes heads stack
  obtain ⟨fuel, hf, hhalt, hspace, trace, htrace⟩ := h layout tapes heads stack
  exact ⟨fuel, hf.trans hc, hhalt, hspace.trans (Nat.add_le_add_right hs _), trace, htrace⟩

open MultiTapeTM in
private noncomputable def frameReplayQuery {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing : Fin 3 ↪ Fin m) :=
  (ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
    (frameWorkWord.extendTapes framing))).seq (prefixQuery tm query)

open MultiTapeTM in
private theorem frameReplayQuery_actions_length_le_one {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing : Fin 3 ↪ Fin m) :
    ∀ cfg : AuxPDA.Cfg m Bool Bool _ input,
      ((frameReplayQuery tm query framing).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one _ _ (ofDeterministic_actions_length_le_one _)
    (prefixQuery_actions_length_le_one _ _)

open MultiTapeTM in
/-- Run a buffered query from its raw register word, preserving the surrounding tapes and
stack. The frame construction and the query both contribute to the work-head bound. -/
private theorem frameReplayQuery_runBranch {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing : Fin 3 ↪ Fin m) (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (word answer : List Bool) (clock space : ℕ)
    (hbuffered : ReplayBufferedQuery tm input word answer clock space)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let pre := frame word
    let raw := embed framing
      ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]) cells heads
    let packed := embed framing
      ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) cells heads
    let result := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) [])
    let buffered := embed query result packed.workTapes packed.workTapePos
    let machine := frameReplayQuery tm query framing
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let done := Sequential.right (First := _) (⟨buffered, stack⟩ : AuxPDA.Cfg m Bool Bool _ input)
    let packing := 6 * word.length + 15
    machine.HaltsWithin (packing + clock) start ∧ done.Halted ∧
      (∃! trace, machine.runBranch start trace = some done) ∧
      ∀ {radius : ℕ}, (∀ i, |raw.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + packing) (max 1 radius + (space + (m - (k + 1 + 1)))) : ℕ) := by
  intro pre raw packed result buffered machine start done packing
  obtain ⟨fuel, hfuel, hclock, hspace, queryTrace, hquery⟩ :=
    hbuffered query packed.workTapes packed.workTapePos stack
  have hhalt : buffered.Halted := (InputPrefix.config_halted_iff pre _).mpr
    (show (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) []).Halted from rfl)
  obtain ⟨hframe, htrace, hspace'⟩ := frameWorkWord_prefixQuery_runBranch tm query framing
    hshared hsep word 0 cells heads hblank hhead stack hquery hhalt
  let prep := ofMultiTapeCTM (StackSym := Bool)
    (MultiTapeCTM.ofDeterministic (frameWorkWord.extendTapes framing))
  have hstart : start = Sequential.left (prefixQuery tm query)
      (⟨raw.withState (some prep.q₀), stack⟩ : AuxPDA.Cfg m Bool Bool _ input) := by
    simp only [start, machine, frameReplayQuery, prep, Sequential.start, Sequential.left,
      seq_q₀, Cfg.withState, Cfg.mapState, Option.elim_some]
  rw [hstart]
  exact ⟨hframe.mono (Nat.add_le_add_left ((hclock.length_le hquery).trans hfuel) packing),
    Option.map_eq_none_iff.mpr hhalt, htrace, fun {_} hr trace out hrun i => by
      apply hspace' hr _ trace out hrun i
      intro choices final hfinal j
      apply prefixQuery_abs_workTapePos_le_of_space tm query hclock hspace hfinal j
      exact prefixQuery_initial_abs_workTapePos_le tm pre (frame_ne_nil word)
        query packed.workTapes packed.workTapePos hr j⟩

open MultiTapeTM in
private def clearedReplayReply {m : ℕ} {S : Type} (answerTape prefixTape : Fin m)
    (c : Cfg m Bool S input) : Cfg m Bool S input :=
  { c with workTapes := fun i =>
      if i ∈ [answerTape, prefixTape] then fun _ => none else c.workTapes i }

open MultiTapeTM in
/-- Clearing the two temporary words of a framed unary query restores the whole entry
configuration, with its original head coordinates. -/
private theorem clearedFramedQuery_eq {k m : ℕ} {Q : Type}
    (query : Fin (k + 1 + 1) ↪ Fin m) (framing : Fin 3 ↪ Fin m)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (word answer : List Bool)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let pre := frame word
    let raw := embed framing
      ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]) cells heads
    let packed := embed framing
      ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) cells heads
    let result := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) [])
    let buffered := embed query result packed.workTapes packed.workTapePos
    let cleared := clearedReplayReply (query (Fin.last k).castSucc) (query (Fin.last (k + 1)))
      buffered
    cleared.withState (some ()) = raw := by
  intro pre raw packed result buffered cleared
  let reply := query (Fin.last k).castSucc
  let preTape := query (Fin.last (k + 1))
  have hr : result = _ := InputPrefix.config_wordsCfg (input := input) pre (frame_ne_nil word)
    (none : Option Q) (Function.update (fun _ => []) (Fin.last k) answer) []
  have hin := congrArg (fun c => c.inputPos) hr
  have hout := congrArg (fun c => c.output) hr
  refine Cfg.ext rfl hin ?_ ?_ hout
  · funext i
    change (if i ∈ [reply, preTape] then fun _ => none else buffered.workTapes i) = raw.workTapes i
    by_cases hi : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hi
      cases j using Fin.lastCases with
      | last =>
        change (if preTape ∈ [reply, preTape] then fun _ => none else _) = raw.workTapes preTape
        rw [ite_eq_left (by simp), show preTape = framing 0 from hshared.symm,
          embed_workTapes_embed]
        simp [Cfg.shift, wordsCfgAt, tapeOfList_nil]
      | cast j =>
        rw [embed_workTapes_of_notMem_range _ _ _ _ (hsep j), hblank j]
        by_cases hj : j = Fin.last k
        · subst j
          exact ite_eq_left List.mem_cons_self
        · have hleft : query j.castSucc ≠ reply := fun he =>
            hj (Fin.castSucc_inj.mp (query.injective he))
          have hright : query j.castSucc ≠ preTape := fun he =>
            Fin.castSucc_ne_last _ (query.injective he)
          rw [ite_eq_right (by simp [hleft, hright]), embed_workTapes_embed, hr]
          simp [Function.update_of_ne hj, tapeOfList_nil]
    · have hr' : i ≠ reply := fun he => hi ⟨(Fin.last k).castSucc, he.symm⟩
      have hp' : i ≠ preTape := fun he => hi ⟨Fin.last (k + 1), he.symm⟩
      rw [ite_eq_right (by simp [hr', hp']), embed_workTapes_of_notMem_range _ _ _ _ hi]
      by_cases hj : i ∈ Set.range framing
      · obtain ⟨j, rfl⟩ := hj
        have hj' : j ≠ 0 := fun he => hp' ((congrArg framing he).trans hshared)
        rw [embed_workTapes_embed, embed_workTapes_embed]
        fin_cases j <;> first | rfl | exact (hj' rfl).elim
      · rw [embed_workTapes_of_notMem_range _ _ _ _ hj,
          embed_workTapes_of_notMem_range _ _ _ _ hj]
  · funext i
    change buffered.workTapePos i = raw.workTapePos i
    by_cases hi : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapePos_embed, hr]
      cases j using Fin.lastCases with
      | last =>
        rw [← hshared, embed_workTapePos_embed]
        simp [Cfg.shift, wordsCfgAt]
      | cast j =>
        rw [embed_workTapePos_of_notMem_range _ _ _ _ (hsep j), hhead j]
        simp
    · rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
      rfl

open MultiTapeTM in
/-- Clearing the buffered reply after installing it amounts to leaving the source tape
blank in the installed words. The input-prefix tape lies outside the installer. -/
private theorem clearedReplayReply_embedWords {p m : ℕ} {S T : Type}
    (e : Fin p ↪ Fin m) (source : Fin p) (prefixTape : Fin m) (hsep : prefixTape ∉ Set.range e)
    (cfg : Cfg m Bool T input) (pos : Fin (input.length + 2)) (state : Option S)
    (ws : Fin p → List Bool) (output : List Bool) :
    let background := clearedReplayReply (e source) prefixTape cfg
    clearedReplayReply (e source) prefixTape
      (embed e (wordsCfgAt input pos state ws output) cfg.workTapes cfg.workTapePos) =
      embed e (wordsCfgAt input pos state (Function.update ws source []) output)
        background.workTapes background.workTapePos := by
  intro background
  refine Cfg.ext rfl rfl ?_ rfl rfl
  funext i
  change (if i ∈ [e source, prefixTape] then fun _ => none else
      (embed e (wordsCfgAt input pos state ws output) cfg.workTapes
        cfg.workTapePos).workTapes i) = _
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [embed_workTapes_embed]
    have hp : e j ≠ prefixTape := fun he => hsep ⟨j, he⟩
    by_cases hj : j = source
    · subst j
      rw [ite_eq_left List.mem_cons_self]
      simp [wordsCfgAt]
    · have hn : e j ≠ e source := e.injective.ne hj
      rw [ite_eq_right (by simp [hp, hn]), embed_workTapes_embed]
      simp [wordsCfgAt, Function.update_of_ne hj]
  · rw [embed_workTapes_of_notMem_range _ _ _ _ hi,
      embed_workTapes_of_notMem_range _ _ _ _ hi]
    rfl

private def replayReplyClearClock (answer pre : List Bool) : ℕ :=
  (2 + 3 * (answer.length + 1)) + (2 + 3 * (pre.length + 1)) + 1

open MultiTapeTM in
/-- Erase the buffered answer at zero and the framed request at one, keeping the heads in place. -/
private theorem runsBetween_clearReplayReply {m : ℕ} (reply prefixTape : Fin m)
    (hne : reply ≠ prefixTape) (c : Cfg m Bool Unit input) (answer pre : List Bool)
    (hr : c.workTapes reply = tapeOfList answer)
    (hp : c.workTapes prefixTape = fun z => tapeOfList pre (z - 1))
    (hrPos : c.workTapePos reply = 0) (hpPos : c.workTapePos prefixTape = 1) :
    let cost := replayReplyClearClock answer pre
    RunsBetween (clearWorkTapes Bool [reply, prefixTape]) c
      { c with workTapes := fun i =>
          if i ∈ [reply, prefixTape] then fun _ => none else c.workTapes i }
      cost (m * (cost + 1)) := by
  let words (i : Fin m) := if i = prefixTape then pre else answer
  let origins (i : Fin m) : ℤ := if i = prefixTape then 1 else 0
  have hw (i : Fin m) (hi : i ∈ [reply, prefixTape]) :
      c.workTapes i = fun z => tapeOfList (words i) (z - origins i) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simpa [words, origins, hne] using hr
    · simpa [words, origins] using hp
  have hh (i : Fin m) (hi : i ∈ [reply, prefixTape]) :
      c.workTapePos i = ((0 : ℕ) : ℤ) + origins i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simpa [origins, hne] using hrPos
    · simpa [origins] using hpPos
  have hhead : (fun i => if i ∈ [reply, prefixTape] then origins i else c.workTapePos i) =
      c.workTapePos := by
    funext i
    by_cases hi : i ∈ [reply, prefixTape]
    · simpa only [hi, ite_true, Nat.cast_zero, zero_add] using (hh i hi).symm
    · exact ite_eq_right hi
  have hclean := runsBetween_clearWorkTapes [reply, prefixTape] (by simp [hne]) c
    words origins (fun _ => 0) hw hh (fun _ _ => Nat.zero_le _)
  rw [hhead] at hclean
  simpa [words, hne, replayReplyClearClock] using hclean

open MultiTapeTM in
private noncomputable def updateFramedReplayRegister {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing copy : Fin 3 ↪ Fin m) :=
  (frameReplayQuery tm query framing).seq
    (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic ((replaceWorkWord copy true).seq
      (clearWorkTapes Bool [copy 1, query (Fin.last (k + 1))]))))

open MultiTapeTM in
private theorem updateFramedReplayRegister_actions_length_le_one {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing copy : Fin 3 ↪ Fin m) :
    ∀ cfg : AuxPDA.Cfg m Bool Bool _ input,
      ((updateFramedReplayRegister tm query framing copy).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one _ _ (frameReplayQuery_actions_length_le_one tm query framing)
    (ofDeterministic_actions_length_le_one _)

open MultiTapeTM in
/-- Apply a unary query, write its answer to a retained register, then clear the answer
and input-prefix buffers at their respective origins. -/
private theorem updateFramedReplayRegister_runBranch {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing copy : Fin 3 ↪ Fin m)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (hregister : copy 0 ∉ Set.range query) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = framing 2)
    (word old answer : List Bool) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input word answer clock space)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let pre := frame word
    let raw := embed framing
      ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]) cells heads
    raw.workTapes (copy 0) = tapeOfList old → raw.workTapePos (copy 0) = 0 →
    let machine := updateFramedReplayRegister tm query framing copy
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let packCost := 6 * word.length + 15
    let commitCost := (2 + 3 * (old.length + 1) + 1) + (3 * answer.length + 10)
    let clearCost := (2 + 3 * (answer.length + 1)) + (2 + 3 * (pre.length + 1)) + 1
    machine.HaltsWithin (packCost + clock + (commitCost + clearCost)) start ∧
      (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
        out.stack = stack ∧ out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
        out.tapes.workTapePos = raw.workTapePos ∧
        out.tapes.workTapes = Function.update raw.workTapes (copy 0) (tapeOfList answer)) ∧
      ∀ {r : ℕ}, (∀ i, |raw.workTapePos i| ≤ (r : ℤ)) →
        ∀ indices out, machine.runBranch start indices = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (r + packCost) (max 1 r + (space + (m - (k + 1 + 1)))) +
              (commitCost + clearCost) : ℕ) := by
  intro pre raw hold hopos machine start packCost commitCost clearCost
  let prefixTape := query (Fin.last (k + 1))
  let packed := embed framing
    ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) cells heads
  let reply := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
    (Function.update (fun _ => []) (Fin.last k) answer) [])
  let buffered := embed query reply packed.workTapes packed.workTapePos
  let read := frameReplayQuery tm query framing
  let c := buffered.withState (none : Option Unit)
  let commit := replaceWorkWord copy true
  let clear := clearWorkTapes Bool [copy 1, prefixTape]
  let tm' := commit.seq clear
  let store := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm')
  obtain ⟨hclock, hdone, ⟨before, hbefore, _⟩, hspan⟩ :=
    frameReplayQuery_runBranch tm query framing hshared hsep word answer clock space
      hquery cells heads stack hblank hhead
  have hkeep (j : Fin 3) (hj : j ≠ 0) : framing j ∉ Set.range query := by
    rintro ⟨i, hi⟩
    cases i using Fin.lastCases with
    | last => exact hj (framing.injective (hi.symm.trans hshared.symm))
    | cast i => exact hsep i ⟨j, hi.symm⟩
  have hm : prefixTape ≠ copy 0 := fun he => hregister ⟨_, he⟩
  have hpacked (i : Fin m) (hi : i ≠ framing 0) : packed.workTapes i = raw.workTapes i := by
    by_cases hframe : i ∈ Set.range framing
    · obtain ⟨j, rfl⟩ := hframe
      have hj : j ≠ 0 := fun he => hi (congrArg framing he)
      rw [embed_workTapes_embed, embed_workTapes_embed]
      fin_cases j <;> first | rfl | exact (hj rfl).elim
    · rw [embed_workTapes_of_notMem_range _ _ _ _ hframe,
        embed_workTapes_of_notMem_range _ _ _ _ hframe]
  have hn : copy 1 ≠ prefixTape := fun he =>
    Fin.castSucc_ne_last _ (query.injective (hsource.symm.trans he))
  have hreply := InputPrefix.config_wordsCfg (input := input) pre (frame_ne_nil word)
    (none : Option Q) (Function.update (fun _ => []) (Fin.last k) answer) []
  have hword (i : Fin 3) : c.workTapes (copy i) = tapeOfList (![old, answer, []] i) := by
    change buffered.workTapes (copy i) = _
    fin_cases i
    · change buffered.workTapes (copy 0) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hregister,
        hpacked _ (fun he => hm (hshared.symm.trans he.symm))]
      exact hold
    · change buffered.workTapes (copy 1) = _
      rw [hsource, embed_workTapes_embed, InputPrefix.config_workTapes]
      simp [wordsCfg]
    · change buffered.workTapes (copy 2) = _
      rw [hscratch, embed_workTapes_of_notMem_range _ _ _ _ (hkeep 2 (by decide)),
        embed_workTapes_embed]
      simp [Cfg.shift, wordsCfgAt]
  have hpos (i : Fin 3) : c.workTapePos (copy i) = 0 := by
    change buffered.workTapePos (copy i) = _
    fin_cases i
    · change buffered.workTapePos (copy 0) = _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hregister]
      exact hopos
    · change buffered.workTapePos (copy 1) = _
      rw [hsource, embed_workTapePos_embed, InputPrefix.config_workTapePos]
      rfl
    · change buffered.workTapePos (copy 2) = _
      rw [hscratch, embed_workTapePos_of_notMem_range _ _ _ _ (hkeep 2 (by decide)),
        embed_workTapePos_embed]
      rfl
  have hprefix : c.workTapes prefixTape = fun z => tapeOfList pre (z - 1) := by
    change buffered.workTapes (query (Fin.last (k + 1))) = _
    rw [embed_workTapes_embed]
    dsimp only [reply]
    simp only [hreply, Fin.lastCases_last]
  have hprefixPos : c.workTapePos prefixTape = 1 := by
    change buffered.workTapePos (query (Fin.last (k + 1))) = _
    rw [embed_workTapePos_embed]
    dsimp only [reply]
    simp only [hreply, Fin.lastCases_last]
  let after := { c with workTapes := Function.update c.workTapes (copy 0) (tapeOfList answer) }
  have hclean := runsBetween_clearReplayReply (copy 1) prefixTape hn after answer pre
    (by simpa [after, copy.injective.eq_iff] using hword 1)
    (by simpa [after, hm] using hprefix) (hpos 1) hprefixPos
  let finish : Cfg m Bool Unit input := { after with
    workTapes := fun i => if i ∈ [copy 1, prefixTape] then fun _ => none else after.workTapes i }
  have hrestored : (clearedReplayReply (copy 1) prefixTape buffered).withState (some ()) = raw := by
    rw [hsource]
    exact clearedFramedQuery_eq (Q := Q) query framing hshared hsep word answer
      cells heads hblank hhead
  have hnormalHeads : buffered.workTapePos = raw.workTapePos := congrArg Cfg.workTapePos hrestored
  have hnormalTapes : finish.workTapes =
      Function.update raw.workTapes (copy 0) (tapeOfList answer) := by
    rw [← hrestored]
    funext i
    change (if i ∈ [copy 1, prefixTape] then fun _ => none
      else Function.update buffered.workTapes (copy 0) (tapeOfList answer) i) =
      Function.update (clearedReplayReply (copy 1) prefixTape buffered).workTapes
        (copy 0) (tapeOfList answer) i
    by_cases hi : i = copy 0
    · subst i
      have hne : copy 0 ≠ copy 1 := copy.injective.ne (by decide)
      rw [ite_eq_right (by simp [hne, hm.symm]), Function.update_self, Function.update_self]
    · simp only [Function.update_of_ne hi, clearedReplayReply]
  have hstore := (runsBetween_replaceWorkWord copy true c old answer hword hpos).seq hclean
  have hr : tm'.runFrom (c.withState (some tm'.q₀)) (commitCost + clearCost) =
      finish.withState none := hstore.1
  have hhalt : (tm'.runFrom (c.withState (some tm'.q₀)) (commitCost + clearCost)).Halted := by
    rw [hr]
    rfl
  obtain ⟨tail, ⟨_, htail⟩, _⟩ := existsUnique_runBranch_ofDeterministic tm'
    (⟨c.withState (some tm'.q₀), stack⟩ : AuxPDA.Cfg m Bool Bool _ input) _ hhalt
  rw [hr] at htail
  have hstart : start = Sequential.left store (Sequential.start read
      (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)) := by
    simp only [start, machine, read, store, tm', commit, clear, prefixTape,
      updateFramedReplayRegister, Sequential.start, Sequential.left, seq_q₀, Cfg.withState,
      Cfg.mapState, Option.elim_some]
  rw [hstart]
  have hdet := frameReplayQuery_actions_length_le_one (input := input) tm query framing
  have hstoreDet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool) tm'
  let readDone := Sequential.right
    (First := MarkWorkState ⊕ ((Unit × Option Bool × Bool ⊕ RewindState) ⊕ RewindWorkState) ⊕
      MarkWorkState) (⟨buffered, stack⟩ : AuxPDA.Cfg m Bool Bool _ input)
  have hlive : store.runBranch (Sequential.start store readDone) tail =
      some ⟨finish.withState none, stack⟩ := htail
  have hstoreClock :
      store.HaltsWithin (commitCost + clearCost) (Sequential.start store readDone) :=
    (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic tm') _ _ _).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff tm' _ _).mpr hhalt)
  refine ⟨?_, ?_, ?_⟩
  · apply Sequential.haltsWithin_left read store hclock
    intro indices mid hmid hh
    have he := runBranch_unique_of_actions_length_le_one read hdet hmid hbefore hh hdone
    rw [he, hbefore, Option.some.injEq] at hmid
    rwa [← hmid]
  · have htrace := Sequential.runBranch_append read store hbefore hdone hlive
    refine ⟨before ++ tail, ⟨_, htrace, rfl, rfl, ?_, ?_, hnormalHeads, hnormalTapes⟩, ?_⟩
    · exact congrArg Cfg.inputPos hreply
    · exact congrArg Cfg.output hreply
    · intro indices ⟨out, hout, hh, _⟩
      exact runBranch_unique_of_actions_length_le_one _ (seq_actions_length_le_one _ _
        hdet hstoreDet) hout htrace hh rfl
  · intro r hraw indices out hout
    exact Sequential.abs_workTapePos_le_of_short_second read store hdet hbefore hdone
      (hspan hraw) hstoreClock hout

open MultiTapeTM in
private def packedReplayRegistersAt {m : ℕ} (registers : Fin 4 ↪ Fin m)
    (first second : List Bool) (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) :
    Cfg m Bool Unit input :=
  let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
  embed registers (FreezeInput.atPos 0
    (tapesCfg [] ![[], first, [], second] origins origins [])) cells heads

open MultiTapeTM in
private theorem packedReplayRegistersAt_replaceSecond {m : ℕ} (registers : Fin 4 ↪ Fin m)
    (first old answer : List Bool) (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) :
    packedReplayRegistersAt (input := input) registers first answer cells heads =
      { packedReplayRegistersAt registers first old cells heads with
        workTapes := Function.update
          (packedReplayRegistersAt (input := input) registers first old cells heads).workTapes
          (registers 3) (tapeOfList answer) } := by
  refine Cfg.ext rfl rfl ?_ rfl rfl
  funext i
  dsimp only [packedReplayRegistersAt]
  by_cases hi : i ∈ Set.range registers
  · obtain ⟨j, rfl⟩ := hi
    fin_cases j <;>
      simp [embed_workTapes_embed, registers.injective.eq_iff, FreezeInput.atPos, tapesCfg]
  · have hne : i ≠ registers 3 := fun he => hi ⟨3, he.symm⟩
    rw [Function.update_of_ne hne, embed_workTapes_of_notMem_range _ _ _ _ hi,
      embed_workTapes_of_notMem_range _ _ _ _ hi]

open MultiTapeTM in
private noncomputable def updatePackedReplayRegister {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (registers : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m) :=
  (advanceNativeReplayWeight tm query registers copy).seq
    (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic
      (clearWorkTapes Bool [copy 1, query (Fin.last (k + 1))])))

private def layerQueryPadding (wordWidth : ℕ) : ℕ := 96 * (wordWidth + 1)

open MultiTapeTM in
private def packedLayerUpdateClock (first old answer : List Bool) (clock : ℕ) : ℕ :=
  let word := encPair encBits encBits (first, old)
  let packing := 6 * first.length + 15 + ((frame first).length + 1 + ((frame first).length + 2))
  let framing := 6 * word.length + 15
  let install := (2 * first.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
    (3 * answer.length + 10))
  packing + (framing + clock) + install + replayReplyClearClock answer (frame word)

open MultiTapeTM in
private def packedLayerUpdateRadius (first old answer : List Bool)
    (extra space radius : ℕ) : ℕ :=
  let word := encPair encBits encBits (first, old)
  let packing := 6 * first.length + 15 + ((frame first).length + 1 + ((frame first).length + 2))
  let framing := 6 * word.length + 15
  let install := (2 * first.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
    (3 * answer.length + 10))
  max (radius + packing + framing) (max 1 (max radius (frame first).length) + (space + extra)) +
    install + replayReplyClearClock answer (frame word)

open MultiTapeTM in
private theorem packedLayerUpdate_bounds (first old answer : List Bool)
    (width clock space extra radius : ℕ)
    (hf : first.length ≤ width) (ho : old.length ≤ width) (ha : answer.length ≤ width) :
    packedLayerUpdateClock first old answer clock ≤ clock + layerQueryPadding width ∧
      packedLayerUpdateRadius first old answer extra space radius ≤
        radius + space + extra + layerQueryPadding width := by
  simp only [packedLayerUpdateClock, packedLayerUpdateRadius, layerQueryPadding,
    replayReplyClearClock, length_frame, length_encPair, encBits_apply]
  omega

open MultiTapeTM in
/-- Read two retained work words, replace only the second word by the query's answer, and
clear the answer and input-prefix buffers. -/
private theorem updatePackedReplayRegister_runBranch {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (regs : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m)
    (hshared : regs 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range regs)
    (hstate : copy 0 = regs 3) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = regs 2)
    (first old answer : List Bool) (clock space : ℕ)
    (hbuffered : ReplayBufferedQuery tm input (encPair encBits encBits (first, old)) answer
      clock space)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let word := encPair encBits encBits (first, old)
    let pre := frame word
    let raw := packedReplayRegistersAt (input := input) regs first old cells heads
    let done := packedReplayRegistersAt (input := input) regs first answer cells heads
    let machine := updatePackedReplayRegister tm query regs copy
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let packing := 6 * first.length + 15 + ((frame first).length + 1 + ((frame first).length + 2))
    let framing := 6 * word.length + 15
    let install := (2 * first.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
      (3 * answer.length + 10))
    let clear := replayReplyClearClock answer pre
    machine.HaltsWithin (packing + (framing + clock) + install + clear) start ∧
      (∃ trace, machine.runBranch start trace = some ⟨done.withState none, stack⟩ ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = ⟨done.withState none, stack⟩) ∧
      ∀ {r : ℕ}, (∀ i, |raw.workTapePos i| ≤ (r : ℤ)) →
        (∀ i, |heads i| ≤ (r : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (r + packing + framing)
              (max 1 (max r (frame first).length) + (space + (m - (k + 1 + 1)))) +
                install + clear : ℕ) := by
  intro word pre raw done machine start packing framing install clear
  let ready := packedPrefixQueryReady (input := input) regs first old cells heads
  let reply := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
    (Function.update (fun _ => []) (Fin.last k) answer) [])
  let buffered := embed query reply ready.workTapes ready.workTapePos
  let read := advanceNativeReplayWeight tm query regs copy
  let prefixTape := query (Fin.last (k + 1))
  let clearTM := clearWorkTapes Bool [copy 1, prefixTape]
  let scrub := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic clearTM)
  obtain ⟨fuel, hfuel, hclock, hspace, queryTrace, hquery⟩ :=
    hbuffered query ready.workTapes ready.workTapePos stack
  obtain ⟨hread, ⟨before, ⟨mid, hbefore, hmh, hstack, hin, hout, ht, hp, _, _⟩, _⟩, hspan⟩ :=
    advanceNativeReplayWeight_runBranch tm query regs copy hshared hsep hstate hsource hscratch
      first old answer cells heads hblank hhead stack hquery
  have hdet : ∀ c : AuxPDA.Cfg m Bool Bool _ input, (read.actions c).length ≤ 1 :=
    seq_actions_length_le_one _ _ (packedPrefixQuery_actions_length_le_one tm query regs)
      (ofDeterministic_actions_length_le_one (commitReplayWeight copy))
  have hd : copy 1 ≠ prefixTape := fun he =>
    Fin.castSucc_ne_last _ (query.injective (hsource.symm.trans he))
  have hn : prefixTape ≠ copy 0 := by
    change query (Fin.last (k + 1)) ≠ copy 0
    rw [← hshared, hstate, regs.injective.ne_iff]
    decide
  have hreply := InputPrefix.config_wordsCfg (input := input) pre (frame_ne_nil word)
    (none : Option Q) (Function.update (fun _ => []) (Fin.last k) answer) []
  let c := mid.tapes.withState (none : Option Unit)
  have hsweep := runsBetween_clearReplayReply (copy 1) prefixTape hd c answer pre
    (by
      change mid.tapes.workTapes (copy 1) = _
      rw [ht, Function.update_of_ne (copy.injective.ne (by decide)), hsource, embed_workTapes_embed,
        InputPrefix.config_workTapes]
      simp [wordsCfg])
    (by
      change mid.tapes.workTapes prefixTape = _
      rw [ht, Function.update_of_ne hn, embed_workTapes_embed, hreply]
      simp)
    (by
      change mid.tapes.workTapePos (copy 1) = _
      rw [hp, Function.update_of_ne (copy.injective.ne (by decide)), hsource,
        embed_workTapePos_embed, InputPrefix.config_workTapePos]
      rfl)
    (by
      change mid.tapes.workTapePos prefixTape = _
      rw [hp, Function.update_of_ne hn, embed_workTapePos_embed, hreply]
      simp)
  have hoverlay (i : Fin m) :
      (if i ∈ [copy 1, prefixTape] then fun _ => none else c.workTapes i) = done.workTapes i ∧
      c.workTapePos i = done.workTapePos i := by
    change (if i ∈ [copy 1, prefixTape] then fun _ => none else mid.tapes.workTapes i) = _ ∧
      mid.tapes.workTapePos i = _
    rw [ht, hp]
    dsimp only [done, packedReplayRegistersAt]
    by_cases hq : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hq
      have hs : query j ≠ copy 0 := by
        intro he
        cases j using Fin.lastCases with
        | last => exact hn he
        | cast j => exact hsep j ⟨3, hstate.symm.trans he.symm⟩
      rw [Function.update_of_ne hs, Function.update_of_ne hs]
      cases j using Fin.lastCases with
      | last =>
        change (if prefixTape ∈ [copy 1, prefixTape] then fun _ => none else _) = _ ∧ _ = _
        rw [ite_eq_left (by simp)]
        constructor
        · rw [← hshared, embed_workTapes_embed]
          simp [FreezeInput.atPos, tapesCfg]
        · rw [embed_workTapePos_embed, hreply, ← hshared, embed_workTapePos_embed]
          simp [FreezeInput.atPos, tapesCfg]
      | cast j =>
        rw [embed_workTapes_of_notMem_range _ _ _ _ (hsep j), hblank j,
          embed_workTapePos_of_notMem_range _ _ _ _ (hsep j), hhead j,
          embed_workTapePos_embed, InputPrefix.config_workTapePos]
        refine ⟨?_, rfl⟩
        by_cases ha : j = Fin.last k
        · subst j
          rw [← hsource, ite_eq_left List.mem_cons_self]
        · have hne : query j.castSucc ≠ copy 1 := fun he =>
            ha (Fin.castSucc_inj.mp (query.injective (he.trans hsource)))
          have hnp : query j.castSucc ≠ prefixTape := fun he =>
            Fin.castSucc_ne_last _ (query.injective he)
          rw [ite_eq_right (by simp [hne, hnp]), embed_workTapes_embed,
            InputPrefix.config_workTapes]
          simp [wordsCfg, Function.update_of_ne ha, tapeOfList_nil]
    · have hne : i ≠ copy 1 := fun he => hq ⟨(Fin.last k).castSucc, hsource.symm.trans he.symm⟩
      have hnp : i ≠ prefixTape := fun he => hq ⟨Fin.last (k + 1), he.symm⟩
      rw [ite_eq_right (by simp [hne, hnp])]
      by_cases hi : i ∈ Set.range regs
      · obtain ⟨j, rfl⟩ := hi
        obtain ⟨_, _, hblank', hmark, hfirst, hfirstPos⟩ :=
          packedPrefixQueryReady_registers (input := input) regs first old cells heads
        rw [hstate, embed_workTapes_embed (e := regs), embed_workTapePos_embed (e := regs)]
        fin_cases j
        · exact (hnp hshared).elim
        · rw [Function.update_of_ne (regs.injective.ne (by decide)),
            Function.update_of_ne (regs.injective.ne (by decide)),
            embed_workTapes_of_notMem_range _ _ _ _ hq,
            embed_workTapePos_of_notMem_range _ _ _ _ hq]
          change ready.workTapes (regs 1) =
            (fun z => tapeOfList first (z - 0)) ∧
            ready.workTapePos (regs 1) = 0
          simpa only [sub_zero] using And.intro hfirst hfirstPos
        · rw [Function.update_of_ne (regs.injective.ne (by decide)),
            Function.update_of_ne (regs.injective.ne (by decide)),
            embed_workTapes_of_notMem_range _ _ _ _ hq,
            embed_workTapePos_of_notMem_range _ _ _ _ hq]
          change ready.workTapes (regs 2) =
            (fun z => tapeOfList [] (z - 0)) ∧
            ready.workTapePos (regs 2) = 0
          simpa only [sub_zero] using And.intro hblank' hmark
        · change Function.update buffered.workTapes (regs 3) (tapeOfList answer) (regs 3) =
              (fun z => tapeOfList answer (z - 0)) ∧
            Function.update buffered.workTapePos (regs 3) 0 (regs 3) = 0
          simp
      · have hns : i ≠ copy 0 := fun he => hi ⟨3, hstate.symm.trans he.symm⟩
        rw [Function.update_of_ne hns, Function.update_of_ne hns,
          embed_workTapes_of_notMem_range _ _ _ _ hq, embed_workTapePos_of_notMem_range _ _ _ _ hq,
          embed_workTapes_of_notMem_range _ _ _ _ hi, embed_workTapePos_of_notMem_range _ _ _ _ hi]
        exact packedPrefixQueryReady_preserves (input := input) regs first old cells heads hi
  have hfinish : clearTM.runFrom (c.withState (some clearTM.q₀)) clear = done.withState none := by
    rw [hsweep.1]
    exact Cfg.ext rfl hin (funext fun i => (hoverlay i).1) (funext fun i => (hoverlay i).2) hout
  have hc : (clearTM.runFrom (Sequential.start scrub mid).tapes clear).Halted := by
    change (clearTM.runFrom (c.withState (some clearTM.q₀)) clear).Halted
    rw [hfinish]
    rfl
  have hclear := (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic clearTM)
      clear (Sequential.start scrub mid).tapes mid.stack).mpr
    ((MultiTapeCTM.haltsWithin_ofDeterministic_iff clearTM _ _).mpr hc)
  obtain ⟨after, ⟨_, hafter⟩, _⟩ := existsUnique_runBranch_ofDeterministic clearTM
    (Sequential.start scrub mid) clear hc
  change scrub.runBranch (Sequential.start scrub mid) after =
    some ⟨clearTM.runFrom (c.withState (some clearTM.q₀)) clear, mid.stack⟩ at hafter
  rw [hfinish, hstack] at hafter
  have hlen := (hclock.length_le hquery).trans hfuel
  have hread' := hread.mono (show packing + (framing + queryTrace.length) + install ≤
    packing + (framing + clock) + install by omega)
  let pack := packedPrefixQuery tm query regs Bool
  let write := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
    (commitReplayWeight copy))
  let entry := Sequential.left write (⟨raw.withState (some pack.q₀), stack⟩ :
    AuxPDA.Cfg m Bool Bool _ input)
  have hstart : start = Sequential.left scrub entry := by
    simp only [start, machine, entry, pack, write, scrub, clearTM, prefixTape,
      updatePackedReplayRegister, advanceNativeReplayWeight, Sequential.start, Sequential.left,
      seq_q₀, Cfg.withState, Cfg.mapState, Option.elim_some]
  rw [hstart]
  refine ⟨?_, ?_, ?_⟩
  · apply Sequential.haltsWithin_left read scrub hread'
    intro trace other ho hh
    have he := runBranch_unique_of_actions_length_le_one read hdet ho hbefore hh hmh
    rw [he, hbefore, Option.some.injEq] at ho
    rwa [← ho]
  · have full := Sequential.runBranch_append read scrub hbefore hmh hafter
    refine ⟨before ++ after, full, ?_⟩
    intro other out ho hh
    have he := runBranch_unique_of_actions_length_le_one _ (seq_actions_length_le_one _ _ hdet
      (ofDeterministic_actions_length_le_one clearTM)) ho full hh rfl
    exact ⟨he, Option.some.inj ((he ▸ ho).symm.trans full)⟩
  · intro r hraw houter trace out hrun
    have hready := packedPrefixQueryReady_abs_workTapePos_le (input := input) regs first old
      cells heads houter
    have hqueryPos := prefixQuery_initial_abs_workTapePos_le (input := input) tm pre
      (frame_ne_nil word) query ready.workTapes ready.workTapePos hready
    apply Sequential.abs_workTapePos_le_of_short_second read scrub hdet hbefore hmh _ hclear hrun
    apply hspan hraw
    intro choices mid' hrun' i
    exact prefixQuery_abs_workTapePos_le_of_space tm query hclock hspace hrun' i (hqueryPos i)

open MultiTapeTM in
/-- A packed update spends only linear overhead in a common register width. -/
private theorem updatePackedReplayRegister_bounded {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (regs : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m)
    (hshared : regs 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range regs)
    (hstate : copy 0 = regs 3) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = regs 2)
    (first old answer : List Bool) (clock space width : ℕ)
    (hbuffered : ReplayBufferedQuery tm input (encPair encBits encBits (first, old)) answer
      clock space)
    (hfirst : first.length ≤ width) (hold : old.length ≤ width) (hanswer : answer.length ≤ width)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let raw := packedReplayRegistersAt (input := input) regs first old cells heads
    let done := packedReplayRegistersAt (input := input) regs first answer cells heads
    let machine := updatePackedReplayRegister tm query regs copy
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let final := ⟨done.withState none, stack⟩
    machine.HaltsWithin (clock + layerQueryPadding width) start ∧
      (∃ trace, machine.runBranch start trace = some final ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = final) ∧
      ∀ radius : ℕ, (∀ i, |raw.workTapePos i| ≤ (radius : ℤ)) →
        (∀ i, |heads i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (radius + space + (m - (k + 1 + 1)) + layerQueryPadding width : ℕ) := by
  intro raw done machine start final
  obtain ⟨ht, hrun, hs⟩ := updatePackedReplayRegister_runBranch tm query regs copy
    hshared hsep hstate hsource hscratch first old answer clock space hbuffered
    cells heads stack hblank hhead
  have bounds (r : ℕ) := packedLayerUpdate_bounds first old answer width clock space
    (m - (k + 1 + 1)) r hfirst hold hanswer
  refine ⟨ht.mono (bounds 0).1, hrun, ?_⟩
  intro radius hraw hheads trace out htrace i
  exact (hs hraw hheads trace out htrace i).trans (Int.ofNat_le.mpr (bounds radius).2)

private def replayQueryBudget {R A : Type} (encR : R ↪ List Bool) (encA : A ↪ List Bool)
    (p : R × A) : ℕ :=
  (encR p.1).length + ((encA p.2).length.log2 + 1)

open MultiTapeTM.ComputableInSpace in
private theorem replayQueryBudget_covers {R A : Type}
    (encR : R ↪ List Bool) (encA : A ↪ List Bool) :
    CoversContext encR encA (replayQueryBudget encR encA) :=
  .of_le fun p => Nat.add_le_add_left (Nat.le_succ _) (encR p.1).length

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem exists_replayBufferedQuery_of_inSpace {Register Input Answer : Type}
    {encR : Register ↪ List Bool} {encI : Input ↪ List Bool} {encA : Answer ↪ List Bool}
    {f : Register × Input → Answer} (live : Register × Input → Prop) (s : ℕ)
    (h : ComputableInSpace f (encPair encR encI) encA (replayQueryBudget encR encI))
    (hctx : CoversContext encR encI (replayQueryBudget encR encI))
    (hlive : ∀ p, live p → (encR p.1).length ≤ s * ((encI p.2).length.log2 + 1)) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (C d W : ℕ),
      ∀ p, live p → ReplayBufferedQuery tm (encI p.2) (encR p.1) (encA (f p))
        (C * ((encI p.2).length + 1) ^ d) (W * (Nat.log2 (encI p.2).length + 1)) := by
  have hbudget (p : Register × Input) (hp : live p) :
      replayQueryBudget encR encI p ≤ (s + 1) * ((encI p.2).length.log2 + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (hlive p hp) _
  obtain ⟨k, Q, hQ, tm, C, d, W, hrun⟩ :=
    exists_prefixQuery_of_inSpace live (s + 1) h hctx hbudget
  refine ⟨k, Q, hQ, tm, C, d, W, fun p hp _ layout tapes heads stack => ?_⟩
  obtain ⟨t, ht, h⟩ := hrun p hp
  obtain ⟨hs, hresult⟩ := h layout tapes heads
  obtain ⟨hc, ⟨trace, ⟨_, hr⟩, _⟩⟩ := hresult stack
  exact ⟨2 * t, ht, hc, hs, trace, hr⟩

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem exists_replayRegisterQuery {R O A : Type}
    {encR : R ↪ List Bool} {encO : O ↪ List Bool} {f : R → O}
    (encA : A ↪ List Bool) (factor : ℕ)
    (h : ComputableInSpace f encR encO (fun r => (encR r).length)) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (r : R) a, (encR r).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encR r) (encO (f r))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) := by
  let live (p : R × A) := (encR p.1).length ≤ factor * ((encA p.2).length.log2 + 1)
  have hctx := replayQueryBudget_covers encR encA
  have hf := budget_comp_linear h (budget_registers hctx)
  obtain ⟨k, Q, hQ, tm, B, D, W, hrun⟩ :=
    exists_replayBufferedQuery_of_inSpace live factor hf hctx (fun _ hp => hp)
  exact ⟨k, Q, hQ, tm, B, D, W, fun r a hl => @hrun (r, a) hl⟩

/-- Each gate replays the same seed from total zero. -/
private def ReplayWeightState.resetTotal (w : ReplayWeightState) : ReplayWeightState :=
  { w with total := 0 }

open MultiTapeTM in
private theorem ReplayWeightState.resetTotal_length_le (w : ReplayWeightState) :
    (encReplayWeightState w.resetTotal).length ≤ (encReplayWeightState w).length := by
  change (frame w.seed ++ encNat 0).length ≤ (frame w.seed ++ encNat w.total).length
  simpa only [List.length_append, encNat_apply, ← Nat.size_eq_bits_len] using
    Nat.add_le_add_left (Nat.size_le_size (Nat.zero_le w.total)) (frame w.seed).length

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem replayWeightReset_inSpace :
    ComputableInSpace ReplayWeightState.resetTotal encReplayWeightState encReplayWeightState
      (fun w => (encReplayWeightState w).length) := by
  have hw := budget_id (enc := encReplayWeightState) (.refl _)
  exact encReplayWeightState_mk_budget (encReplayWeightState_seed_budget hw) (budget_const 0)

open MultiTapeTM in
/-- Reset the total directly from the saved word, preserving the chosen seed. -/
private theorem exists_replayWeightResetQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (w : ReplayWeightState) a,
        (encReplayWeightState w).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encReplayWeightState w) (encReplayWeightState w.resetTotal)
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor replayWeightReset_inSpace

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- A query can use the compiler parameters computed on the original input. Its budget
adds the stored request length to the logarithmic budget of the input computations. -/
private theorem replayQuery_parameters {R A : Type}
    (encR : R ↪ List Bool) (encA : A ↪ List Bool) (s t : A → ℕ)
    (hs : ComputableInSpace s encA encNat (fun a => ((encA a).length.log2 + 1)))
    (ht : ComputableInSpace t encA encNat (fun a => ((encA a).length.log2 + 1)))
    (hradius : s ≼ fun a => ((encA a).length.log2 + 1)) :
    let budget := replayQueryBudget encR encA
    CoversContext encR encA budget ∧
      ComputableInSpace (fun p => s p.2) (encPair encR encA) encNat budget ∧
      (fun p : R × A => s p.2) ≼ budget ∧
      ComputableInSpace (fun p => t p.2) (encPair encR encA) encNat budget := by
  intro budget
  have hlog : (fun p : R × A => ((encA p.2).length.log2 + 1)) ≼ budget :=
    .of_le fun _ => Nat.le_add_left _ _
  have hcontext : CoversContext encR encA budget := replayQueryBudget_covers encR encA
  obtain ⟨r, hr⟩ := hradius
  exact ⟨hcontext, budget_ofInput hs hcontext hlog, .trans ⟨r, fun p => hr p.2⟩ hlog,
    budget_ofInput ht hcontext hlog⟩

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Realize native gate inspection with one deterministic query machine for the entire
compiled family, using only the popped gate ID and the original input. -/
private theorem exists_compiledReplayKindQuery {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (s t : A → ℕ)
    (hs : ComputableInSpace s encA encNat (fun a => ((encA a).length.log2 + 1)))
    (ht : ComputableInSpace t encA encNat (fun a => ((encA a).length.log2 + 1)))
    (hradius : s ≼ fun a => ((encA a).length.log2 + 1))
    (widthFactor : ℕ)
    (hwidth : ∀ a, (compiledGateCount mStack mState k (encA a).length (s a) (t a)).size ≤
      widthFactor * ((encA a).length.log2 + 1)) :
    ∃ (ki : ℕ) (Qi : Type) (_ : Finite Qi) (kindTM : MultiTapeTM (ki + 1) Bool Qi) (B d W : ℕ),
      ∀ a (g : Fin (compiledGateCount mStack mState k (encA a).length (s a) (t a))),
        let C := compileAuxPDA M eStack eState (encA a) (s a) (t a)
        ReplayBufferedQuery kindTM (encA a) (finWord g)
          (encGateKind encBits ((C.kind g).map fun child => (finWord child).reverse))
          (B * ((encA a).length + 1) ^ d) (W * ((encA a).length.log2 + 1)) := by
  let live (p : List Bool × A) := p.1.length ≤ widthFactor * ((encA p.2).length.log2 + 1)
  obtain ⟨hcontext, hs', hradius', ht'⟩ := replayQuery_parameters encBits encA s t hs ht hradius
  have hkind := compileAuxPDA_replayGateKind_inSpace M eStack eState hcontext hs' hradius' ht'
  obtain ⟨ki, Qi, hQi, tm, B, d, W, hRun⟩ :=
    exists_replayBufferedQuery_of_inSpace live widthFactor hkind hcontext (fun _ hp => hp)
  refine ⟨ki, Qi, hQi, tm, B, d, W, fun a g => ?_⟩
  have hreq : live (finWord g, a) := by simpa only [live, length_finWord] using hwidth a
  intro circuit m layout tapes heads stack
  simpa only [circuit, encBits_apply, replayGateKind_binaryWord] using
    hRun (finWord g, a) hreq (m := m) layout tapes heads stack

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- One query machine checks each guessed OR child in the compiled family. Both fixed-width
IDs enter as stored registers and the compiled input remains read-only. -/
private theorem exists_compiledReplayOrQuery {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (s t : A → ℕ)
    (hs : ComputableInSpace s encA encNat (fun a => (encA a).length.log2 + 1))
    (ht : ComputableInSpace t encA encNat (fun a => (encA a).length.log2 + 1))
    (hradius : s ≼ fun a => (encA a).length.log2 + 1)
    (widthFactor : ℕ)
    (hwidth : ∀ a, (compiledGateCount mStack mState k (encA a).length (s a) (t a)).size ≤
      widthFactor * ((encA a).length.log2 + 1)) :
    ∃ (ko : ℕ) (Qo : Type) (_ : Finite Qo) (orTM : MultiTapeTM (ko + 1) Bool Qo) (B d W : ℕ),
      ∀ a (g : Fin (compiledGateCount mStack mState k (encA a).length (s a) (t a)))
        (guess : List Bool), guess.length =
          (compiledGateCount mStack mState k (encA a).length (s a) (t a)).size →
        let C := compileAuxPDA M eStack eState (encA a) (s a) (t a)
        ReplayBufferedQuery orTM (encA a) (encPair encBits encBits (finWord g, guess))
          (encOption encBits (@replayOrFrame _ C (fun g c =>
            Classical.propDecidable (C.orChild g c)) g guess))
          (B * ((encA a).length + 1) ^ d) (W * ((encA a).length.log2 + 1)) := by
  let encR := encPair encBits encBits
  let live (p : (List Bool × List Bool) × A) :=
    (encR p.1).length ≤ (3 * widthFactor + 1) * ((encA p.2).length.log2 + 1)
  obtain ⟨hcontext, hs', hradius', ht'⟩ := replayQuery_parameters encR encA s t hs ht hradius
  have hor := compileAuxPDA_replayOrWords_inSpace M eStack eState hcontext hs' hradius' ht'
  obtain ⟨ko, Qo, hQo, tm, B, d, W, hRun⟩ :=
    exists_replayBufferedQuery_of_inSpace live (3 * widthFactor + 1) hor hcontext (fun _ hp => hp)
  refine ⟨ko, Qo, hQo, tm, B, d, W, fun a g guess hguess => ?_⟩
  have hreq : live ((finWord g, guess), a) := by
    dsimp only [live, encR, Prod.fst, Prod.snd]
    simp only [length_encPair, encBits_apply, length_finWord, hguess, Nat.add_mul, Nat.one_mul,
      Nat.mul_assoc]
    have := hwidth a
    omega
  intro circuit m layout tapes heads stack
  simpa only [circuit, replayOrWords_binaryWord] using
    hRun ((finWord g, guess), a) hreq (m := m) layout tapes heads stack

private def replayWeightWordWidth (count potential : ℕ) : ℕ :=
  2 * Cslib.Code.JustesenFamily.codeLength count 0 + 1 + potential.size

open MultiTapeTM in
private theorem length_encReplayWeightState_le {count total potential : ℕ}
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength count 0) → Bool) (h : total ≤ potential) :
    (encReplayWeightState ⟨List.ofFn seed, total⟩).length ≤
      replayWeightWordWidth count potential := by
  change (frame (List.ofFn seed) ++ encNat total).length ≤ _
  simpa only [List.length_append, length_frame, List.length_ofFn, encNat_apply,
    ← Nat.size_eq_bits_len, replayWeightWordWidth] using
    Nat.add_le_add_left (Nat.size_le_size h)
      (2 * Cslib.Code.JustesenFamily.codeLength count 0 + 1)

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- One query machine adds the generated gate weight on all live seed and total registers.
The request bound is on the pair encoding that the native visit packs on its query tape. -/
private theorem exists_compiledReplayWeightQuery {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (s t : A → ℕ)
    (hs : ComputableInSpace s encA encNat (fun a => (encA a).length.log2 + 1))
    (ht : ComputableInSpace t encA encNat (fun a => (encA a).length.log2 + 1))
    (hradius : s ≼ fun a => (encA a).length.log2 + 1)
    (potential : A → ℕ) (gateFactor wordFactor : ℕ)
    (hgateWidth : ∀ a, (compiledGateCount mStack mState k (encA a).length (s a) (t a)).size ≤
      gateFactor * ((encA a).length.log2 + 1))
    (hwordWidth : ∀ a, replayWeightWordWidth
        (compiledGateCount mStack mState k (encA a).length (s a) (t a)) (potential a) ≤
      wordFactor * ((encA a).length.log2 + 1)) :
    ∃ (kw : ℕ) (Qw : Type) (_ : Finite Qw) (weightTM : MultiTapeTM (kw + 1) Bool Qw) (B d W : ℕ),
      ∀ a (g : Fin (compiledGateCount mStack mState k (encA a).length (s a) (t a)))
        (seed : Fin (Cslib.Code.JustesenFamily.codeLength
          (compiledGateCount mStack mState k (encA a).length (s a) (t a)) 0) → Bool)
        (total : ℕ), total ≤ potential a →
        let C := compileAuxPDA M eStack eState (encA a) (s a) (t a)
        ReplayBufferedQuery weightTM (encA a)
          (encReplayWeightQuery (finWord g, ⟨List.ofFn seed, total⟩))
          (encReplayWeightState ⟨List.ofFn seed, total + C.generatedGateWeight seed g⟩)
          (B * ((encA a).length + 1) ^ d) (W * ((encA a).length.log2 + 1)) := by
  let widthFactor := 2 * gateFactor + wordFactor + 1
  let live (p : (List Bool × ReplayWeightState) × A) :=
    (encReplayWeightQuery p.1).length ≤ widthFactor * ((encA p.2).length.log2 + 1)
  obtain ⟨hcontext, hs', hradius', ht'⟩ :=
    replayQuery_parameters encReplayWeightQuery encA s t hs ht hradius
  have hweight := compileAuxPDA_replayWeightAdvance_inSpace M eStack eState
    hcontext hs' hradius' ht'
  obtain ⟨kw, Qw, hQw, tm, B, d, W, hRun⟩ :=
    exists_replayBufferedQuery_of_inSpace live widthFactor hweight hcontext (fun _ hp => hp)
  refine ⟨kw, Qw, hQw, tm, B, d, W, fun a g seed total htotal => ?_⟩
  have hreq : live ((finWord g, ⟨List.ofFn seed, total⟩), a) := by
    dsimp only [live, widthFactor, encReplayWeightQuery, Prod.fst, Prod.snd]
    simp only [length_encPair, encBits_apply, length_finWord, Nat.add_mul, Nat.one_mul,
      Nat.mul_assoc]
    have hgate := hgateWidth a
    have hweightWord := (length_encReplayWeightState_le seed htotal).trans (hwordWidth a)
    omega
  intro circuit m layout tapes heads stack
  simpa only [circuit, replayWeightAdvance_binaryWord] using
    hRun ((finWord g, ⟨List.ofFn seed, total⟩), a) hreq (m := m) layout tapes heads stack

open MultiTapeTM in
/-- The framed count and total followed by the optional distinguished weight. -/
private enc_structure encNativeLayerTally : LayerScanTally where
  count : encNat,
  total : encNat,
  targetWeight : (encOption encNat)

/-- Registers shared by the cursor query, both advance phases and the final tally. -/
private structure LayerScanRegisters where
  /-- The gate count, and the first cursor value past the scan. -/
  limit : ℕ
  /-- The current position in the indexed circuit. -/
  cursor : ℕ
  /-- The layer selected by the caller. -/
  layer : ℕ
  /-- The numeric ID whose weight the caller requests. -/
  target : ℕ
  /-- The counts and distinguished result accumulated so far. -/
  tally : LayerScanTally

open MultiTapeTM in
/-- Four framed binary registers followed by the running tally. -/
private enc_structure encLayerScanRegisters : LayerScanRegisters where
  limit : encNat, cursor : encNat, layer : encNat, target : encNat, tally : encNativeLayerTally

private def LayerScanRegisters.skip (r : LayerScanRegisters) : LayerScanRegisters :=
  { r with cursor := r.cursor + 1 }

private def LayerScanRegisters.record (r : LayerScanRegisters) (weight : ℕ) : LayerScanRegisters :=
  { r.skip with tally := r.tally.record weight (decide (r.cursor = r.target)) }

private theorem LayerScanRegisters.record_injective (r : LayerScanRegisters) :
    Function.Injective r.record := by
  intro first second h
  exact Nat.add_left_cancel (congrArg (fun registers => registers.tally.total) h)

private theorem LayerScanRegisters.record_ne_skip (r : LayerScanRegisters) (weight : ℕ) :
    r.record weight ≠ r.skip := by
  intro h
  exact Nat.succ_ne_self _ (congrArg (fun registers => registers.tally.count) h)

/-- The counters charge only processed gates and each selected tree weighs at most `bound`. -/
private def LayerScanRegisters.Bounded (r : LayerScanRegisters) (bound : ℕ) : Prop :=
  r.cursor ≤ r.limit ∧ r.tally.count ≤ r.cursor ∧ r.tally.total ≤ r.cursor * bound ∧
    ∀ weight ∈ r.tally.targetWeight, weight ≤ bound

private theorem LayerScanRegisters.Bounded.skip {r : LayerScanRegisters} {bound : ℕ}
    (h : r.Bounded bound) (hlive : r.cursor < r.limit) : r.skip.Bounded bound :=
  ⟨Nat.succ_le_of_lt hlive, h.2.1.trans (Nat.le_succ _),
    h.2.2.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), h.2.2.2⟩

private theorem LayerScanRegisters.Bounded.record {r : LayerScanRegisters} {bound weight : ℕ}
    (h : r.Bounded bound) (hlive : r.cursor < r.limit) (hw : weight ≤ bound) :
    (r.record weight).Bounded bound := by
  refine ⟨Nat.succ_le_of_lt hlive, Nat.succ_le_succ h.2.1, ?_, ?_⟩
  · exact (Nat.add_le_add h.2.2.1 hw).trans_eq (Nat.succ_mul _ _).symm
  · intro out hout
    by_cases he : r.cursor = r.target
    · have hoe : weight = out := by
        simpa [LayerScanRegisters.record, LayerScanTally.record, he] using hout
      exact hoe ▸ hw
    · exact h.2.2.2 out (by simpa [LayerScanRegisters.record, LayerScanTally.record, he] using hout)


open MultiTapeTM in
private theorem LayerScanRegisters.Bounded.length_le {r : LayerScanRegisters} {bound : ℕ}
    (h : r.Bounded bound) :
    (encLayerScanRegisters r).length ≤ 6 * r.limit.size + 2 * r.layer.size + 2 * r.target.size +
      2 * (r.limit * bound).size + bound.size + 7 := by
  have hcursor := Nat.size_le_size h.1
  have hcount := Nat.size_le_size (h.2.1.trans h.1)
  have htotal := Nat.size_le_size (h.2.2.1.trans (Nat.mul_le_mul_right bound h.1))
  have htarget : (encOption encNat r.tally.targetWeight).length ≤ bound.size + 1 := by
    cases he : r.tally.targetWeight with
    | none => simp [encOption_none]
    | some weight =>
      rw [encOption_some, List.length_cons, length_encNat_eq_size]
      exact Nat.succ_le_succ (Nat.size_le_size (h.2.2.2 weight (by simp [he])))
  change (encPair encNat (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat (encOption encNat))))))
    (r.limit, r.cursor, r.layer, r.target,
      r.tally.count, r.tally.total, r.tally.targetWeight)).length ≤ _
  simp only [length_encPair, length_encNat_eq_size]
  omega

open MultiTapeTM in
/-- The framed seed/total word left by replay, followed by the live scan registers. -/
private abbrev encLayerScanRecord :=
  encPair encReplayWeightState encLayerScanRegisters

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerSkip_inSpace :
    ComputableInSpace LayerScanRegisters.skip encLayerScanRegisters encLayerScanRegisters
      (fun r => (encLayerScanRegisters r).length) := by
  have hr := budget_id (enc := encLayerScanRegisters) (.refl _)
  exact encLayerScanRegisters_mk_budget (encLayerScanRegisters_limit_budget hr)
    (budget_natSucc (encLayerScanRegisters_cursor_budget hr))
    (encLayerScanRegisters_layer_budget hr) (encLayerScanRegisters_target_budget hr)
    (encLayerScanRegisters_tally_budget hr)

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerRecord_inSpace :
    ComputableInSpace (fun p : ReplayWeightState × LayerScanRegisters => p.2.record p.1.total)
      encLayerScanRecord encLayerScanRegisters (fun p => (encLayerScanRecord p).length) := by
  have hr := snd encReplayWeightState encLayerScanRegisters
  have hc := encLayerScanRegisters_cursor_budget hr
  have ht := encLayerScanRegisters_target_budget hr
  have hsum := encLayerScanRegisters_tally_budget hr
  have hw := encReplayWeightState_total_budget (fst encReplayWeightState encLayerScanRegisters)
  have hnew := encNativeLayerTally_mk_budget
    (budget_natSucc (encNativeLayerTally_count_budget hsum))
    (budget_natAdd (encNativeLayerTally_total_budget hsum) hw)
    (budget_ite (budget_natEq hc ht) (budget_optionSome hw)
      (encNativeLayerTally_targetWeight_budget hsum))
  have hupdate := encLayerScanRegisters_mk_budget (encLayerScanRegisters_limit_budget hr)
    (budget_natSucc hc) (encLayerScanRegisters_layer_budget hr) ht hnew
  exact hupdate

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerMore_inSpace :
    ComputableInSpace (fun r : LayerScanRegisters => decide (r.cursor < r.limit))
      encLayerScanRegisters encBool (fun r => (encLayerScanRegisters r).length) := by
  have hr := budget_id (enc := encLayerScanRegisters) (.refl _)
  exact budget_natLt (encLayerScanRegisters_cursor_budget hr)
    (encLayerScanRegisters_limit_budget hr)

open MultiTapeTM in
/-- The native guard bit depends on whether any indexed gates remain in the sweep. -/
private theorem exists_layerMoreQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (r : LayerScanRegisters) a,
        (encLayerScanRegisters r).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerScanRegisters r)
          (encBool (decide (r.cursor < r.limit)))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor layerMore_inSpace

open MultiTapeTM in
/-- The skip query advances the same encoded cursor that the gate query reads. -/
private theorem exists_layerSkipQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (r : LayerScanRegisters) a,
        (encLayerScanRegisters r).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerScanRegisters r) (encLayerScanRegisters r.skip)
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor layerSkip_inSpace

/-- The register, framing mark, input prefix, and answer have fixed locations.
A query's temporary tapes use the bank after those four registers. -/
private def layerQueryLayout (base capacity k : ℕ) (h : k ≤ capacity) :
    Fin (k + 1 + 1) ↪ Fin (base + 4 + capacity) where
  toFun := Fin.lastCases ⟨base + 2, by omega⟩
    (Fin.lastCases ⟨base + 3, by omega⟩ fun i => ⟨base + 4 + i.val, by have := i.isLt; omega⟩)
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j =>
        cases j using Fin.lastCases <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at he <;> omega
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        cases i using Fin.lastCases <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at he <;> omega
      | cast j =>
        congr 1
        cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at he
        · rfl
        · omega
        · omega
        · exact congrArg Fin.castSucc (Fin.ext (Nat.add_left_cancel he))

private theorem layerQueryLayout_prefix_val (base capacity k : ℕ) (h : k ≤ capacity) :
    (layerQueryLayout base capacity k h (Fin.last (k + 1))).val = base + 2 := by
  change ((layerQueryLayout base capacity k h).toFun (Fin.last (k + 1))).val = _
  dsimp only [layerQueryLayout]
  rw [Fin.lastCases_last]

private theorem layerQueryLayout_answer_val (base capacity k : ℕ) (h : k ≤ capacity) :
    (layerQueryLayout base capacity k h (Fin.last k).castSucc).val = base + 3 := by
  change ((layerQueryLayout base capacity k h).toFun (Fin.last k).castSucc).val = _
  dsimp only [layerQueryLayout]
  rw [Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem layerQueryLayout_val_ge (base capacity k : ℕ) (h : k ≤ capacity)
    (i : Fin (k + 1)) : base + 3 ≤ (layerQueryLayout base capacity k h i.castSucc).val := by
  change base + 3 ≤ ((layerQueryLayout base capacity k h).toFun i.castSucc).val
  dsimp only [layerQueryLayout]
  cases i using Fin.lastCases with
  | last => simp
  | cast j =>
    simp only [Fin.lastCases_castSucc]
    exact Nat.le_add_right_of_le (Nat.le_succ _)

/-- A unary callback can update any retained register, including the layer cursor at
the last retained tape. The prefix, buffer, and framing mark have fixed locations. -/
private def layerRegisterFrameLayout (base capacity : ℕ) (register : Fin (base + 1)) :
    Fin 3 ↪ Fin (base + 4 + capacity) :=
  ⟨![⟨base + 2, by omega⟩, ⟨register.val, by have := register.isLt; omega⟩,
    ⟨base + 1, by omega⟩], by
    intro i j he
    have hv := congrArg Fin.val he
    have h := register.isLt
    have h1 : register.val ≠ base + 1 := by omega
    have h2 : register.val ≠ base + 2 := by omega
    fin_cases i <;> fin_cases j <;> first | rfl | exact (by simp [h1, h2, h1.symm, h2.symm] at hv)⟩

private def layerRegisterStoreLayout (base capacity : ℕ) (register : Fin (base + 1)) :
    Fin 3 ↪ Fin (base + 4 + capacity) :=
  ⟨![⟨register.val, by have := register.isLt; omega⟩, ⟨base + 3, by omega⟩,
    ⟨base + 1, by omega⟩], by
    intro i j he
    have hv := congrArg Fin.val he
    have h := register.isLt
    have h1 : register.val ≠ base + 1 := by omega
    have h3 : register.val ≠ base + 3 := by omega
    fin_cases i <;> fin_cases j <;> first | rfl | exact (by simp [h1, h3, h1.symm, h3.symm] at hv)⟩

private abbrev layerFrameLayout (base capacity : ℕ) :=
  layerRegisterFrameLayout base capacity (Fin.last base)

private abbrev layerStoreLayout (base capacity : ℕ) :=
  layerRegisterStoreLayout base capacity (Fin.last base)

private theorem layerQueryLayout_target_outside (base capacity k : ℕ) (h : k ≤ capacity)
    (register : Fin (base + 1)) :
    layerRegisterStoreLayout base capacity register 0 ∉
      Set.range (layerQueryLayout base capacity k h) := by
  rintro ⟨j, he⟩
  have hv := congrArg Fin.val he
  change (layerQueryLayout base capacity k h j).val = register.val at hv
  have hlt := register.isLt
  cases j using Fin.lastCases with
  | last => rw [layerQueryLayout_prefix_val] at hv; omega
  | cast j => have hge := layerQueryLayout_val_ge base capacity k h j; omega

private theorem layerQueryLayout_separate (base capacity k : ℕ) (h : k ≤ capacity)
    (register : Fin (base + 1)) (i : Fin (k + 1)) :
    layerQueryLayout base capacity k h i.castSucc ∉
      Set.range (layerRegisterFrameLayout base capacity register) := by
  rintro ⟨j, he⟩
  have hv := congrArg Fin.val he.symm
  change ((layerQueryLayout base capacity k h).toFun i.castSucc).val =
    ((layerRegisterFrameLayout base capacity register).toFun j).val at hv
  have hreg := register.isLt
  dsimp only [layerQueryLayout, layerRegisterFrameLayout] at hv
  cases i using Fin.lastCases <;> fin_cases j <;> simp at hv <;> omega

open MultiTapeTM in
private noncomputable def updateNativeLayerRegister {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (register : Fin (base + 1)) :=
  updateFramedReplayRegister tm (layerQueryLayout base capacity k h)
    (layerRegisterFrameLayout base capacity register)
    (layerRegisterStoreLayout base capacity register)

open MultiTapeTM in
private noncomputable def skipNativeLayerSlot {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) :=
  updateNativeLayerRegister tm h (Fin.last base)

open MultiTapeTM in
/-- Run the shared register update from live tapes with the bank at its entry origins. -/
private theorem updateFramedReplayRegister_fromCfg {m k : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing copy : Fin 3 ↪ Fin m)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (hregister : copy 0 ∉ Set.range query) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = framing 2)
    (word old answer : List Bool) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input word answer clock space)
    (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hin : cfg.tapes.inputPos = 0) (hout : cfg.tapes.output = [])
    (hwords : ∀ i : Fin 3, cfg.tapes.workTapes (framing i) =
      fun z => tapeOfList (![[], word, []] i) (z - (![1, 0, 0] i : ℤ)))
    (hpos : ∀ i : Fin 3, cfg.tapes.workTapePos (framing i) = ![1, 0, 0] i)
    (hold : cfg.tapes.workTapes (copy 0) = tapeOfList old)
    (holdPos : cfg.tapes.workTapePos (copy 0) = 0)
    (hblank : ∀ i : Fin (k + 1), cfg.tapes.workTapes (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), cfg.tapes.workTapePos (query i.castSucc) = 0) :
    let machine := updateFramedReplayRegister tm query framing copy
    let start := Sequential.start machine cfg
    let data := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes (copy 0) (tapeOfList answer) }
    let done := ⟨data.withState none, cfg.stack⟩
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (old.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (frame word)
    machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃! trace, machine.runBranch start trace = some done) ∧
      ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ indices out, machine.runBranch start indices = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (m - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro machine start data done pack store clear
  let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
  let initial := embed framing raw cfg.tapes.workTapes cfg.tapes.workTapePos
  have hraw : initial = cfg.tapes.withState (some ()) := by
    dsimp only [initial]
    have hp (i : Fin 3) : cfg.tapes.workTapePos (framing i) = raw.workTapePos i := by
      simpa [raw, Cfg.shift, wordsCfgAt] using hpos i
    rw [embed_eq_of_forall_embed framing raw (fun i => hwords i) hp]
    exact Cfg.ext rfl hin.symm rfl rfl hout.symm
  have hw : initial.workTapes (copy 0) = tapeOfList old := by
    rw [hraw]
    exact hold
  have hp : initial.workTapePos (copy 0) = 0 := by
    rw [hraw]
    exact holdPos
  obtain ⟨hc, hrun, hs⟩ := updateFramedReplayRegister_runBranch tm query framing copy
    hshared hsep hregister hsource hscratch word old answer clock space hquery
    cfg.tapes.workTapes cfg.tapes.workTapePos cfg.stack hblank hhead hw hp
  have hstart : Sequential.start machine
      (⟨initial, cfg.stack⟩ : AuxPDA.Cfg _ Bool Bool Unit input) = start := by
    rw [hraw]
    rfl
  change machine.HaltsWithin _ (Sequential.start machine
    (⟨initial, cfg.stack⟩ : AuxPDA.Cfg _ Bool Bool Unit input)) at hc
  rw [hstart] at hc
  refine ⟨hc, ?_, ?_⟩
  · apply (existsUnique_congr (fun trace => ?_)).mp hrun
    change (∃ out, machine.runBranch (Sequential.start machine
      (⟨initial, cfg.stack⟩ : AuxPDA.Cfg _ Bool Bool Unit input)) trace = some out ∧
      out.Halted ∧ out.stack = cfg.stack ∧ out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
      out.tapes.workTapePos = initial.workTapePos ∧
      out.tapes.workTapes = Function.update initial.workTapes (copy 0) (tapeOfList answer)) ↔ _
    rw [hstart, hraw]
    constructor
    · rintro ⟨out, hr, hh, hstack, hi, ho, hp, hw⟩
      have he : out = done := AuxPDA.Cfg.ext
        (Cfg.ext hh (hi.trans hin.symm) hw hp (ho.trans hout.symm)) hstack
      exact he ▸ hr
    · intro hr
      exact ⟨done, hr, rfl, rfl, hin, hout, rfl, rfl⟩
  · intro radius hrad indices out hr
    have hinit : ∀ i, |initial.workTapePos i| ≤ (radius : ℤ) := by
      rw [hraw]
      exact hrad
    exact hs hinit indices out (hstart.symm ▸ hr)

open MultiTapeTM in
private noncomputable def resetNativeLayerReplayWeight {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (weight : Fin base) :=
  updateNativeLayerRegister tm h weight.castSucc

open MultiTapeTM in
/-- The weight reset changes the total on the retained replay tape, without changing
the prepared root or any other part of the live replay configuration. -/
private theorem resetNativeLayerReplayWeight_runBranch
    {core base capacity k count : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity)
    (kept : Fin core ↪ Fin base) (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg core Bool Bool S input) (weight : ReplayWeightState)
    (hready : ReplayVisitReady layout cfg ([] : List (Fin count)) weight)
    (cells : Fin (base + 4 + capacity) → ℤ → Option Bool)
    (heads : Fin (base + 4 + capacity) → ℤ)
    (hblank : ∀ i : Fin (k + 1), cells (layerQueryLayout base capacity k h i.castSucc) =
      fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (layerQueryLayout base capacity k h i.castSucc) = 0)
    (hclear : ∀ i : Fin 3, i ≠ 1 → cells (layerFrameLayout base capacity i) = fun _ => none)
    (hpos : ∀ i : Fin 3, i ≠ 1 → heads (layerFrameLayout base capacity i) = ![1, 0, 0] i)
    (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encReplayWeightState weight)
      (encReplayWeightState weight.resetTotal) clock space) :
    let lift : Fin core ↪ Fin (base + 4 + capacity) := kept.trans (Fin.castLEEmb (by omega))
    let before := cfg.embedTapes lift cells heads
    let next := { cfg with
      tapes := { cfg.tapes with
        workTapes := Function.update cfg.tapes.workTapes layout.weight
          (tapeOfList (encReplayWeightState weight.resetTotal)) } }
    let after := next.embedTapes lift cells heads
    let machine := resetNativeLayerReplayWeight tm h (kept layout.weight)
    let start := Sequential.start machine before
    let word := encReplayWeightState weight
    let answer := encReplayWeightState weight.resetTotal
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (word.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (frame word)
    ReplayVisitReady layout next ([] : List (Fin count)) weight.resetTotal ∧
      machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃! trace, machine.runBranch start trace = some ⟨after.tapes.withState none, after.stack⟩) ∧
      ∀ {radius : ℕ}, (∀ i, |before.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (base + 4 + capacity - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro lift before next after machine start word answer pack store clear
  let reg := (kept layout.weight).castSucc
  let framing := layerRegisterFrameLayout base capacity reg
  let query := layerQueryLayout base capacity k h
  let copy := layerRegisterStoreLayout base capacity reg
  have houtside (i : Fin (base + 4 + capacity)) (hi : base ≤ i.val) : i ∉ Set.range lift := by
    rintro ⟨j, rfl⟩
    exact (Nat.not_le_of_lt (kept j).isLt) hi
  have hqueryTape (i : Fin (k + 1)) : query i.castSucc ∉ Set.range lift :=
    houtside _ ((Nat.le_add_right base 3).trans (layerQueryLayout_val_ge base capacity k h i))
  have hblank' (i : Fin (k + 1)) : before.tapes.workTapes (query i.castSucc) = fun _ => none :=
    (embed_workTapes_of_notMem_range _ _ _ _ (hqueryTape i)).trans (hblank i)
  have hhead' (i : Fin (k + 1)) : before.tapes.workTapePos (query i.castSucc) = 0 :=
    (embed_workTapePos_of_notMem_range _ _ _ _ (hqueryTape i)).trans (hhead i)
  have hframe : framing 1 = lift layout.weight := rfl
  have hprefix : framing 0 = layerFrameLayout base capacity 0 := rfl
  have hmark : framing 2 = layerFrameLayout base capacity 2 := rfl
  have hframe0 : framing 0 ∉ Set.range lift := houtside _ (by change base ≤ base + 2; omega)
  have hframe2 : framing 2 ∉ Set.range lift := houtside _ (by change base ≤ base + 1; omega)
  have hw (i : Fin 3) : before.tapes.workTapes (framing i) =
      fun z => tapeOfList (![[], word, []] i) (z - (![1, 0, 0] i : ℤ)) := by
    change (embed lift cfg.tapes cells heads).workTapes (framing i) = _
    fin_cases i
    · change (embed lift cfg.tapes cells heads).workTapes (framing 0) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hframe0, hprefix, hclear 0 (by decide)]
      simp
    · change (embed lift cfg.tapes cells heads).workTapes (framing 1) = _
      rw [hframe, embed_workTapes_embed, hready.weight_word]
      change tapeOfList word = fun z => tapeOfList word (z - 0)
      simp
    · change (embed lift cfg.tapes cells heads).workTapes (framing 2) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hframe2, hmark, hclear 2 (by decide)]
      simp
  have hh (i : Fin 3) : before.tapes.workTapePos (framing i) = ![1, 0, 0] i := by
    change (embed lift cfg.tapes cells heads).workTapePos (framing i) = _
    fin_cases i
    · change (embed lift cfg.tapes cells heads).workTapePos (framing 0) = _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hframe0, hprefix]
      exact hpos 0 (by decide)
    · change (embed lift cfg.tapes cells heads).workTapePos (framing 1) = _
      rw [hframe, embed_workTapePos_embed]
      exact hready.weight_pos
    · change (embed lift cfg.tapes cells heads).workTapePos (framing 2) = _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hframe2, hmark]
      exact hpos 2 (by decide)
  have ht : Function.update before.tapes.workTapes (framing 1) (tapeOfList answer) =
      after.tapes.workTapes := by
    funext i
    rw [hframe]
    change Function.update (embed lift cfg.tapes cells heads).workTapes
      (lift layout.weight) (tapeOfList answer) i = (embed lift next.tapes cells heads).workTapes i
    by_cases hi : i ∈ Set.range lift
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapes_embed]
      by_cases he : j = layout.weight
      · subst j
        rw [Function.update_self]
        change tapeOfList answer = Function.update cfg.tapes.workTapes layout.weight
          (tapeOfList answer) layout.weight
        rw [Function.update_self]
      · rw [Function.update_of_ne (lift.injective.ne he), embed_workTapes_embed]
        exact (Function.update_of_ne he _ _).symm
    · rw [Function.update_of_ne (fun he => hi ⟨_, he.symm⟩),
        embed_workTapes_of_notMem_range _ _ _ _ hi, embed_workTapes_of_notMem_range _ _ _ _ hi]
  have hshared : framing 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val base capacity k h).symm
  have hsource : copy 1 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val base capacity k h).symm
  have hwgt : before.tapes.workTapes (copy 0) = tapeOfList word := by
    change (embed lift cfg.tapes cells heads).workTapes (lift layout.weight) = _
    rw [embed_workTapes_embed]
    exact hready.weight_word
  have hwp : before.tapes.workTapePos (copy 0) = 0 := by
    change (embed lift cfg.tapes cells heads).workTapePos (lift layout.weight) = _
    rw [embed_workTapePos_embed]
    exact hready.weight_pos
  obtain ⟨hc, hr, hs⟩ := updateFramedReplayRegister_fromCfg tm query framing copy hshared
    (layerQueryLayout_separate base capacity k h reg)
    (layerQueryLayout_target_outside base capacity k h reg) hsource rfl word word answer
    clock space hquery before hready.input_pos hready.output_nil hw hh hwgt hwp hblank' hhead'
  let written : Cfg _ Bool S input := { before.tapes with
    workTapes := Function.update before.tapes.workTapes (framing 1) (tapeOfList answer) }
  have he : written = after.tapes := Cfg.ext rfl rfl ht rfl rfl
  change (∃! trace, machine.runBranch start trace =
    some ⟨written.withState none, before.stack⟩) at hr
  rw [he] at hr
  exact ⟨hready.writeWeight weight.resetTotal, hc, hr, hs⟩

open MultiTapeTM in
/-- Compute the next loop test from the physical scan register, keeping the register intact. -/
private noncomputable def writeNativeLayerMore {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (flag : Fin base) :=
  updateFramedReplayRegister tm (layerQueryLayout base capacity k h)
    (layerFrameLayout base capacity) (layerRegisterStoreLayout base capacity flag.castSucc)

open MultiTapeTM in
/-- A guard refresh writes the single Boolean result on the flag tape. It restores
the bank without modifying the scan registers, replay tapes, or stack. -/
private theorem writeNativeLayerMore_runBranch {base capacity k : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (flag : Fin base)
    (r : LayerScanRegisters) (old : List Bool) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRegisters r)
      (encBool (decide (r.cursor < r.limit))) clock space)
    (cfg : AuxPDA.Cfg (base + 4 + capacity) Bool Bool S input)
    (hin : cfg.tapes.inputPos = 0) (hout : cfg.tapes.output = [])
    (hwords : ∀ i : Fin 3, cfg.tapes.workTapes (layerFrameLayout base capacity i) =
      fun z => tapeOfList (![[], encLayerScanRegisters r, []] i) (z - (![1, 0, 0] i : ℤ)))
    (hpos : ∀ i : Fin 3, cfg.tapes.workTapePos (layerFrameLayout base capacity i) = ![1, 0, 0] i)
    (hold : cfg.tapes.workTapes (layerRegisterStoreLayout base capacity flag.castSucc 0) =
      tapeOfList old)
    (holdPos : cfg.tapes.workTapePos (layerRegisterStoreLayout base capacity flag.castSucc 0) = 0)
    (hblank : ∀ i : Fin (k + 1),
      cfg.tapes.workTapes (layerQueryLayout base capacity k h i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1),
      cfg.tapes.workTapePos (layerQueryLayout base capacity k h i.castSucc) = 0) :
    let word := encLayerScanRegisters r
    let answer := encBool (decide (r.cursor < r.limit))
    let guardTape := layerRegisterStoreLayout base capacity flag.castSucc 0
    let machine := writeNativeLayerMore tm h flag
    let start := Sequential.start machine cfg
    let data := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes guardTape (tapeOfList answer) }
    let done := ⟨data.withState none, cfg.stack⟩
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (old.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (frame word)
    machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃! trace, machine.runBranch start trace = some done) ∧
      done.tapes.workTapeSymbols guardTape = some (decide (r.cursor < r.limit)) ∧
      ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (base + 4 + capacity - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro word answer guardTape machine start data done pack store clear
  let query := layerQueryLayout base capacity k h
  let framing := layerFrameLayout base capacity
  let copy := layerRegisterStoreLayout base capacity flag.castSucc
  have hshared : framing 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val base capacity k h).symm
  have hsource : copy 1 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val base capacity k h).symm
  obtain ⟨hc, hr, hs⟩ := updateFramedReplayRegister_fromCfg tm query framing copy hshared
    (layerQueryLayout_separate base capacity k h (Fin.last base))
    (layerQueryLayout_target_outside base capacity k h flag.castSucc) hsource rfl
    word old answer clock space hquery cfg hin hout hwords hpos hold holdPos hblank hhead
  refine ⟨hc, hr, ?_, hs⟩
  change Function.update cfg.tapes.workTapes guardTape (tapeOfList answer) guardTape
    (cfg.tapes.workTapePos guardTape) = _
  rw [Function.update_self, holdPos]
  simp [answer, encBool_apply, tapeOfList_zero]

open MultiTapeTM in
/-- The selected branch advances the cursor and records the weight straight from the final
replay word. The seed part is retained in the request. -/
private theorem exists_layerRecordQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (p : ReplayWeightState × LayerScanRegisters) a,
        (encLayerScanRecord p).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerScanRecord p)
          (encLayerScanRegisters (p.2.record p.1.total))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor layerRecord_inSpace


/-- The packed tally query adds the replay's retained weight tape to the framing layout. -/
private def layerRecordLayout {base capacity : ℕ} (weightTape : Fin base) :
    Fin 4 ↪ Fin (base + 4 + capacity) :=
  ⟨![⟨base + 2, by omega⟩, ⟨weightTape.val, by have := weightTape.isLt; omega⟩,
    ⟨base + 1, by omega⟩, ⟨base, by omega⟩], by
    intro i j he
    have hv := congrArg Fin.val he
    have hw := weightTape.isLt
    have h0 : weightTape.val ≠ base := by omega
    have h1 : weightTape.val ≠ base + 1 := by omega
    have h2 : weightTape.val ≠ base + 2 := by omega
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (by simp [h0, h1, h2, h0.symm, h1.symm, h2.symm] at hv)⟩

private theorem layerQueryLayout_separateRecord {base capacity k : ℕ} (weightTape : Fin base)
    (h : k ≤ capacity) (i : Fin (k + 1)) :
    layerQueryLayout base capacity k h i.castSucc ∉
      Set.range (layerRecordLayout (capacity := capacity) weightTape) := by
  rintro ⟨j, he⟩
  have hv := congrArg Fin.val he.symm
  have hw := weightTape.isLt
  change ((layerQueryLayout base capacity k h).toFun i.castSucc).val =
    ((layerRecordLayout (capacity := capacity) weightTape).toFun j).val at hv
  dsimp only [layerQueryLayout, layerRecordLayout] at hv
  cases i using Fin.lastCases <;> fin_cases j <;> simp at hv <;> omega

open MultiTapeTM in
private noncomputable def recordNativeLayerSlot {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (weightTape : Fin base) (h : k ≤ capacity) :=
  updatePackedReplayRegister tm (layerQueryLayout base capacity k h)
    (layerRecordLayout weightTape) (layerStoreLayout base capacity)

open MultiTapeTM in
/-- Record the weight on the completed replay's retained tape. The resulting scan registers
contain the next cursor, the updated count and sum, and the weight at the designated gate. -/
private theorem recordNativeLayerSlot_runBranch {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (weightTape : Fin base) (h : k ≤ capacity)
    (r : LayerScanRegisters) (weight : ReplayWeightState) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRecord (weight, r))
      (encLayerScanRegisters (r.record weight.total)) clock space)
    (cells : Fin (base + 4 + capacity) → ℤ → Option Bool)
    (heads : Fin (base + 4 + capacity) → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (layerQueryLayout base capacity k h i.castSucc) =
      fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (layerQueryLayout base capacity k h i.castSucc) = 0) :
    let first := encReplayWeightState weight
    let old := encLayerScanRegisters r
    let word := encLayerScanRecord (weight, r)
    let answer := encLayerScanRegisters (r.record weight.total)
    let layout := layerRecordLayout (capacity := capacity) weightTape
    let initial := packedReplayRegistersAt (input := input) layout first old cells heads
    let done := packedReplayRegistersAt (input := input) layout first answer cells heads
    let machine := recordNativeLayerSlot tm weightTape h
    let start := Sequential.start machine (⟨initial, stack⟩ : AuxPDA.Cfg _ Bool Bool Unit input)
    let packing := 6 * first.length + 15 + ((frame first).length + 1 + ((frame first).length + 2))
    let framing := 6 * word.length + 15
    let install := (2 * first.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
      (3 * answer.length + 10))
    let clear := replayReplyClearClock answer (frame word)
    machine.HaltsWithin (packing + (framing + clock) + install + clear) start ∧
      (∃ trace, machine.runBranch start trace = some ⟨done.withState none, stack⟩ ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = ⟨done.withState none, stack⟩) ∧
      ∀ {radius : ℕ}, (∀ i, |initial.workTapePos i| ≤ (radius : ℤ)) →
        (∀ i, |heads i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + packing + framing)
              (max 1 (max radius (frame first).length) +
                (space + (base + 4 + capacity - (k + 1 + 1)))) + install + clear : ℕ) := by
  intro first old word answer layout initial done machine start packing framing install clear
  let query := layerQueryLayout base capacity k h
  let copy := layerStoreLayout base capacity
  have hshared : layout 0 = query (Fin.last (k + 1)) := by
    apply Fin.ext
    change base + 2 = (query.toFun (Fin.last (k + 1))).val
    dsimp only [query, layerQueryLayout]
    rw [Fin.lastCases_last]
  have hsource : copy 1 = query (Fin.last k).castSucc := by
    apply Fin.ext
    change base + 3 = (query.toFun (Fin.last k).castSucc).val
    dsimp only [query, layerQueryLayout]
    rw [Fin.lastCases_castSucc, Fin.lastCases_last]
  exact updatePackedReplayRegister_runBranch tm query layout copy hshared
    (layerQueryLayout_separateRecord weightTape h) rfl hsource rfl first old answer
    clock space hquery cells heads stack hblank hhead

open MultiTapeTM in
/-- A halted successful replay supplies the first packed word directly from its weight
register. No caller-side decoding or re-encoding of the replay output is needed. -/
private theorem recordNativeLayerSlot_afterReplay {core base capacity k count : ℕ} {Q S : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity)
    (kept : Fin core ↪ Fin base) (layout : ReplayVisitLayout core) (r : LayerScanRegisters)
    (weight : ReplayWeightState)
    (cfg : AuxPDA.Cfg core Bool Bool S input)
    (ready : ReplayVisitReady layout cfg ([] : List (Fin count)) weight)
    (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRecord (weight, r))
      (encLayerScanRegisters (r.record weight.total)) clock space)
    (cells : Fin (base + 4 + capacity) → ℤ → Option Bool)
    (heads : Fin (base + 4 + capacity) → ℤ)
    (hblank : ∀ i : Fin (k + 1), cells (layerQueryLayout base capacity k h i.castSucc) =
      fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (layerQueryLayout base capacity k h i.castSucc) = 0)
    (hstate : cells (layerFrameLayout base capacity 1) = tapeOfList (encLayerScanRegisters r))
    (hclear : ∀ i : Fin 3, i ≠ 1 → cells (layerFrameLayout base capacity i) = fun _ => none)
    (hpos : ∀ i : Fin 3, heads (layerFrameLayout base capacity i) = ![1, 0, 0] i) :
    let extend : Fin core ↪ Fin (base + 4 + capacity) :=
      kept.trans (Fin.castLEEmb (by omega))
    let live := cfg.embedTapes extend cells heads
    let machine := recordNativeLayerSlot tm (kept layout.weight) h
    let start := Sequential.start machine live
    let first := encReplayWeightState weight
    let old := encLayerScanRegisters r
    let word := encLayerScanRecord (weight, r)
    let answer := encLayerScanRegisters (r.record weight.total)
    let done := { live.tapes with
      workTapes := Function.update live.tapes.workTapes (layerFrameLayout base capacity 1)
        (tapeOfList answer) }
    let packing := 6 * first.length + 15 + ((frame first).length + 1 + ((frame first).length + 2))
    let framing := 6 * word.length + 15
    let install := (2 * first.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
      (3 * answer.length + 10))
    let clear := replayReplyClearClock answer (frame word)
    machine.HaltsWithin (packing + (framing + clock) + install + clear) start ∧
      (∃ trace, machine.runBranch start trace = some ⟨done.withState none, live.stack⟩ ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = ⟨done.withState none, live.stack⟩) ∧
      ∀ {radius : ℕ}, (∀ i, |live.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + packing + framing)
              (max 1 (max radius (frame first).length) +
                (space + (base + 4 + capacity - (k + 1 + 1)))) + install + clear : ℕ) := by
  intro extend live machine start first old word answer done packing framing install clear
  let packed := layerRecordLayout (capacity := capacity) (kept layout.weight)
  let query := layerQueryLayout base capacity k h
  let frameTapes := layerFrameLayout base capacity
  have houtside {i : Fin (base + 4 + capacity)} (hi : base ≤ i.val) : i ∉ Set.range extend := by
    rintro ⟨j, rfl⟩
    exact (Nat.not_le_of_lt (kept j).isLt) hi
  have hqueryTape (i : Fin (k + 1)) : (query i.castSucc) ∉ Set.range extend := by
    apply houtside
    change base ≤ ((layerQueryLayout base capacity k h).toFun i.castSucc).val
    dsimp only [layerQueryLayout]
    cases i using Fin.lastCases with
    | last => simp
    | cast j =>
      simp only [Fin.lastCases_castSucc]
      exact Nat.le_add_right_of_le (Nat.le_add_right base 4)
  have hblank' (i : Fin (k + 1)) : live.tapes.workTapes (query i.castSucc) = fun _ => none := by
    change (embed extend cfg.tapes cells heads).workTapes (query i.castSucc) = _
    rw [embed_workTapes_of_notMem_range _ _ _ _ (hqueryTape i)]
    exact hblank i
  have hhead' (i : Fin (k + 1)) : live.tapes.workTapePos (query i.castSucc) = 0 := by
    change (embed extend cfg.tapes cells heads).workTapePos (query i.castSucc) = _
    rw [embed_workTapePos_of_notMem_range _ _ _ _ (hqueryTape i)]
    exact hhead i
  let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
  let raw := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], first, [], old] origins origins [])
  have hraw (i : Fin 4) : live.tapes.workTapes (packed i) = raw.workTapes i ∧
      live.tapes.workTapePos (packed i) = raw.workTapePos i := by
    change (embed extend cfg.tapes cells heads).workTapes (packed i) = _ ∧
      (embed extend cfg.tapes cells heads).workTapePos (packed i) = _
    fin_cases i
    · change (embed extend cfg.tapes cells heads).workTapes (frameTapes 0) = _ ∧
        (embed extend cfg.tapes cells heads).workTapePos (frameTapes 0) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ (houtside (by change base ≤ base + 2; omega)),
        embed_workTapePos_of_notMem_range _ _ _ _ (houtside (by change base ≤ base + 2; omega))]
      rw [hclear 0 (by decide), hpos 0]
      simp [raw, origins, FreezeInput.atPos, tapesCfg]
    · change (embed extend cfg.tapes cells heads).workTapes (extend layout.weight) = _ ∧
        (embed extend cfg.tapes cells heads).workTapePos (extend layout.weight) = _
      rw [embed_workTapes_embed, embed_workTapePos_embed, ready.weight_word, ready.weight_pos]
      simp [raw, origins, FreezeInput.atPos, tapesCfg, first]
    · change (embed extend cfg.tapes cells heads).workTapes (frameTapes 2) = _ ∧
        (embed extend cfg.tapes cells heads).workTapePos (frameTapes 2) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ (houtside (by change base ≤ base + 1; omega)),
        embed_workTapePos_of_notMem_range _ _ _ _ (houtside (by change base ≤ base + 1; omega))]
      rw [hclear 2 (by decide), hpos 2]
      simp [raw, origins, FreezeInput.atPos, tapesCfg]
    · change (embed extend cfg.tapes cells heads).workTapes (frameTapes 1) = _ ∧
        (embed extend cfg.tapes cells heads).workTapePos (frameTapes 1) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ (houtside (by change base ≤ base; omega)),
        embed_workTapePos_of_notMem_range _ _ _ _ (houtside (by change base ≤ base; omega))]
      rw [hstate, hpos 1]
      simp [raw, origins, FreezeInput.atPos, tapesCfg, old]
  have hrebuilt : embed packed raw live.tapes.workTapes live.tapes.workTapePos =
      live.tapes.withState (none : Option Unit) := by
    rw [embed_eq_of_forall_embed packed _ (fun i => (hraw i).1) (fun i => (hraw i).2)]
    exact Cfg.ext rfl ready.input_pos.symm rfl rfl ready.output_nil.symm
  have hdone : packedReplayRegistersAt packed first answer live.tapes.workTapes
      live.tapes.workTapePos = done.withState (none : Option Unit) := by
    rw [packedReplayRegistersAt_replaceSecond _ _ old]
    change { embed packed raw live.tapes.workTapes live.tapes.workTapePos with
      workTapes := Function.update
        (embed packed raw live.tapes.workTapes live.tapes.workTapePos).workTapes
        (packed 3) (tapeOfList answer) } = _
    rw [hrebuilt]
    rfl
  obtain ⟨hc, hr, hs⟩ := recordNativeLayerSlot_runBranch tm (kept layout.weight) h r weight
    clock space hquery live.tapes.workTapes live.tapes.workTapePos live.stack hblank' hhead'
  change machine.HaltsWithin _ (Sequential.start machine
    (⟨embed packed raw live.tapes.workTapes live.tapes.workTapePos, live.stack⟩ :
      AuxPDA.Cfg _ Bool Bool Unit input)) at hc
  rw [hrebuilt] at hc
  change machine.HaltsWithin _ (Sequential.start machine
    (⟨live.tapes.withState (none : Option Unit), live.stack⟩ :
      AuxPDA.Cfg _ Bool Bool Unit input)) at hc
  have he : Sequential.start machine
      (⟨embed packed raw live.tapes.workTapes live.tapes.workTapePos, live.stack⟩ :
        AuxPDA.Cfg _ Bool Bool Unit input) = start := by
    rw [hrebuilt]
    rfl
  refine ⟨hc, ?_, ?_⟩
  · let initial := packedReplayRegistersAt (input := input) packed first old live.tapes.workTapes
      live.tapes.workTapePos
    let final := packedReplayRegistersAt (input := input) packed first answer live.tapes.workTapes
      live.tapes.workTapePos
    let begin := Sequential.start machine (⟨initial, live.stack⟩ :
      AuxPDA.Cfg _ Bool Bool Unit input)
    change ∃ trace, machine.runBranch begin trace = some ⟨final.withState none, live.stack⟩ ∧
      ∀ other out, machine.runBranch begin other = some out → out.Halted →
        other = trace ∧ out = ⟨final.withState none, live.stack⟩ at hr
    change begin = start at he
    change final = _ at hdone
    rwa [he, hdone] at hr
  · intro radius hrad trace out hrun
    have hrawRad (i : Fin (base + 4 + capacity)) :
        |(embed packed raw live.tapes.workTapes live.tapes.workTapePos).workTapePos i| ≤
          (radius : ℤ) := by
      rw [hrebuilt]
      exact hrad i
    have hrun' : machine.runBranch (Sequential.start machine
        (⟨embed packed raw live.tapes.workTapes live.tapes.workTapePos, live.stack⟩ :
          AuxPDA.Cfg _ Bool Bool Unit input)) trace = some out := he.symm ▸ hrun
    exact hs hrawRad hrad trace out hrun'

private def LayerContinuationState (State : Type) : Bool → Type
  | false => Unit
  | true => State

open MultiTapeTM in
private noncomputable def layerContinuationCase {m : ℕ} {State : Type}
    (record : CountingAuxPDA m Bool Bool State) :
    (success : Bool) → CountingAuxPDA m Bool Bool (LayerContinuationState State success)
  | false => ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (nop m Bool))
  | true => record

private def layerSucceededChoice {m : ℕ} (status : Fin m) (_ : Option Bool)
    (work : Fin m → Option Bool) (_ : Option Bool) : Bool :=
  work status == some true

private noncomputable def runIfLayerStepSucceeded {m : ℕ} {State : Type}
    (status : Fin m) (record : CountingAuxPDA m Bool Bool State) :=
  dispatch (layerContinuationCase record) (layerSucceededChoice status)

open MultiTapeTM in
private theorem layerContinuationCase_rejected {m : ℕ} {State S : Type}
    (record : CountingAuxPDA m Bool Bool State) (cfg : AuxPDA.Cfg m Bool Bool S input) :
    let machine := layerContinuationCase record false
    let start := Dispatch.start (layerContinuationCase record) false cfg
    let stop := ⟨cfg.tapes.withState none, cfg.stack⟩
    machine.HaltsWithin 1 start ∧
      ∃ trace, machine.runBranch start trace = some stop ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = stop := by
  intro machine start stop
  let tm := nop m Bool
  have hr : tm.runFrom start.tapes 1 = stop.tapes := runFrom_nop_withState cfg.tapes
  have hh : (tm.runFrom start.tapes 1).Halted := by rw [hr]; rfl
  have hclock := (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic tm)
    1 start.tapes start.stack).mpr ((MultiTapeCTM.haltsWithin_ofDeterministic_iff tm _ _).mpr hh)
  obtain ⟨trace, ⟨_, htrace⟩, _⟩ := existsUnique_runBranch_ofDeterministic tm start 1 hh
  rw [hr] at htrace
  refine ⟨hclock, trace, htrace, ?_⟩
  intro other out ho hh
  have he := runBranch_unique_of_actions_length_le_one machine
    (ofDeterministic_actions_length_le_one tm) ho htrace hh rfl
  exact ⟨he, Option.some.inj ((he ▸ ho).symm.trans htrace)⟩

private theorem layerContinuation_haltsWithin {m : ℕ} {State S : Type}
    (select : Option Bool → (Fin m → Option Bool) → Option Bool → Bool)
    (record : CountingAuxPDA m Bool Bool State) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (bound : ℕ) (hbound : Dispatch.selected select cfg = true →
      record.HaltsWithin bound (Sequential.start record cfg)) :
    (dispatch (layerContinuationCase record) select).HaltsWithin (max bound 1 + 1)
      (Dispatch.entry _ cfg) := by
  apply Dispatch.haltsWithin_entry
  by_cases hb : Dispatch.selected select cfg
  · rw [hb]
    exact (hbound hb).mono (le_max_left _ _)
  · rw [Bool.eq_false_iff.mpr hb]
    exact (layerContinuationCase_rejected record cfg).1.mono (le_max_right _ _)

private theorem runIfLayerStepSucceeded_haltsWithin {m : ℕ} {State S : Type}
    (status : Fin m) (record : CountingAuxPDA m Bool Bool State)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (bound : ℕ)
    (hbound : cfg.tapes.workTapeSymbols status = some true →
      record.HaltsWithin bound (Sequential.start record cfg)) :
    (runIfLayerStepSucceeded status record).HaltsWithin (max bound 1 + 1)
      (Sequential.start (runIfLayerStepSucceeded status record) cfg) :=
  layerContinuation_haltsWithin (layerSucceededChoice status) record cfg bound
    (fun hs => hbound (beq_iff_eq.mp hs))

/-- A completed replay takes a deterministic continuation. On rejection the continuation
leaves the tally and all other machine data intact. -/
private noncomputable def finishLayerStepIfSuccessful {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay) (status : Fin m)
    (record : CountingAuxPDA m Bool Bool Record) :=
  replay.seq (runIfLayerStepSucceeded status record)

private theorem finishLayerStepIfSuccessful_haltsWithin {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay) (status : Fin m)
    (record : CountingAuxPDA m Bool Bool Record)
    (start : AuxPDA.Cfg m Bool Bool Replay input) (replayClock recordClock : ℕ)
    (hreplay : replay.HaltsWithin replayClock start)
    (hrecord : ∀ indices mid, replay.runBranch start indices = some mid → mid.Halted →
      mid.tapes.workTapeSymbols status = some true →
      record.HaltsWithin recordClock (Sequential.start record mid)) :
    (finishLayerStepIfSuccessful replay status record).HaltsWithin
      (replayClock + (max recordClock 1 + 1))
      (Sequential.left (runIfLayerStepSucceeded status record) start) := by
  apply Sequential.haltsWithin_left replay (runIfLayerStepSucceeded status record)
    hreplay
  intro indices mid hr hh
  exact runIfLayerStepSucceeded_haltsWithin status record mid recordClock
    (hrecord indices mid hr hh)

open MultiTapeTM in
/-- Prefixes of the conditional continuation stay within the replay or callback radius.
The rejecting continuation makes only one step. -/
private theorem finishLayerStepIfSuccessful_abs_workTapePos_le
    {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay) (status : Fin m)
    (record : CountingAuxPDA m Bool Bool Record)
    (start : AuxPDA.Cfg m Bool Bool Replay input) (before after : ℕ)
    (hreplay : ∀ trace out, replay.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (before : ℤ))
    (hrecord : ∀ trace mid, replay.runBranch start trace = some mid → mid.Halted →
      mid.tapes.workTapeSymbols status = some true →
      ∀ suffix out, record.runBranch (Sequential.start record mid) suffix = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (after : ℤ)) :
    let finish := runIfLayerStepSucceeded status record
    ∀ indices out, (finishLayerStepIfSuccessful replay status record).runBranch
      (Sequential.left finish start) indices = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (max (before + 1) after : ℕ) := by
  intro finish indices out hrun
  let phase := layerContinuationCase record
  let select := layerSucceededChoice status
  let bound := max (before + 1) after
  change ∀ i, |out.tapes.workTapePos i| ≤ (bound : ℤ)
  apply Sequential.runBranch_workTapePos replay finish start
    (P := fun pos => ∀ i, |pos i| ≤ (bound : ℤ)) _ _ hrun
  · intro trace out ho i
    exact (hreplay trace out ho i).trans (Int.ofNat_le.mpr
      ((Nat.le_succ _).trans (le_max_left _ _)))
  · intro trace mid hr hh tail out ho i
    change (dispatch phase select).runBranch (Dispatch.entry _ mid) tail = some out at ho
    cases tail with
    | nil =>
      obtain rfl := Option.some.inj ho
      exact (hreplay trace mid hr i).trans (Int.ofNat_le.mpr
        ((Nat.le_succ _).trans (le_max_left _ _)))
    | cons n tail =>
      rw [Dispatch.runBranch_entry] at ho
      have hn : n = 0 := by
        by_contra hne
        simp [hne] at ho
      rw [ite_eq_left hn] at ho
      have hselect : Dispatch.selected select mid = true ↔
          mid.tapes.workTapeSymbols status = some true := beq_iff_eq
      by_cases htag : Dispatch.selected select mid = true
      · rw [htag] at ho
        obtain ⟨stopped, hs, rfl⟩ := Option.map_eq_some_iff.mp ho
        exact (hrecord trace mid hr hh (hselect.mp htag) tail stopped hs i).trans
          (Int.ofNat_le.mpr (le_max_right _ _))
      · rw [Bool.eq_false_iff.mpr htag] at ho
        obtain ⟨stopped, hs, rfl⟩ := Option.map_eq_some_iff.mp ho
        have hlen := (layerContinuationCase_rejected record mid).1.length_le hs
        exact (abs_workTapePos_le_of_length_le hs (hreplay trace mid hr) hlen i).trans
          (Int.ofNat_le.mpr (le_max_left _ _))

/-- All complete traces run the replay first. The selector contributes one fixed occurrence
and allows the tally callback only when the replay's status is true. -/
private theorem finishLayerContinuation_runBranch_iff {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay)
    (select : Option Bool → (Fin m → Option Bool) → Option Bool → Bool)
    (record : CountingAuxPDA m Bool Bool Record)
    (start : AuxPDA.Cfg m Bool Bool Replay input)
    (final : AuxPDA.Cfg m Bool Bool (Option (Σ b : Bool, LayerContinuationState Record b)) input)
    (hf : final.Halted) (indices : List ℕ) :
    let finish := dispatch (layerContinuationCase record) select
    (replay.seq finish).runBranch (Sequential.left finish start)
      indices = some (Sequential.right final) ↔
      ∃ (before : List ℕ) (mid : AuxPDA.Cfg m Bool Bool Replay input) (after : List ℕ)
        (out : AuxPDA.Cfg m Bool Bool
          (LayerContinuationState Record (Dispatch.selected select mid))
          input),
        indices = before ++ (0 :: after) ∧
        replay.runBranch start before = some mid ∧ mid.Halted ∧
        (layerContinuationCase record
          (Dispatch.selected select mid)).runBranch
          (Dispatch.start (layerContinuationCase record)
            (Dispatch.selected select mid) mid) after = some out ∧
        Dispatch.embed (Dispatch.selected select mid) out = final := by
  intro finish
  let phase := layerContinuationCase record
  change (replay.seq finish).runBranch (Sequential.left finish start) indices =
    some (Sequential.right final) ↔ _
  rw [Sequential.runBranch_eq_some_iff_unique_prefix replay finish start final hf indices]
  constructor
  · rintro ⟨before, ⟨mid, suffix, rfl, hr, hm, hs⟩, _⟩
    cases suffix with
    | nil =>
      change some (Dispatch.entry _ mid) = some final at hs
      obtain rfl := Option.some.inj hs
      contradiction
    | cons i after =>
      change (dispatch phase select).runBranch (Dispatch.entry _ mid) (i :: after) =
        some final at hs
      rw [Dispatch.runBranch_entry] at hs
      cases i with
      | zero =>
        simp only [ite_true] at hs
        obtain ⟨out, htail, rfl⟩ := Option.map_eq_some_iff.mp hs
        exact ⟨before, mid, after, out, rfl, hr, hm, htail, rfl⟩
      | succ i => simp at hs
  · rintro ⟨before, mid, after, out, rfl, hr, hm, hrun, rfl⟩
    apply (Sequential.runBranch_eq_some_iff_unique_prefix replay finish start _ hf _).mp
    apply Sequential.runBranch_append replay finish hr hm
    change (dispatch phase select).runBranch (Dispatch.entry _ mid) (0 :: after) = _
    rw [Dispatch.runBranch_entry]
    change (phase (Dispatch.selected select mid)).runBranch
      (Dispatch.start phase (Dispatch.selected select mid) mid) after = some out at hrun
    simp only [ite_true, hrun, Option.map_some]

private theorem finishLayerStepIfSuccessful_runBranch_iff {m : ℕ} {Replay Record : Type}
    (replay : CountingAuxPDA m Bool Bool Replay) (status : Fin m)
    (record : CountingAuxPDA m Bool Bool Record)
    (start : AuxPDA.Cfg m Bool Bool Replay input)
    (final : AuxPDA.Cfg m Bool Bool (Option (Σ b : Bool, LayerContinuationState Record b)) input)
    (hf : final.Halted) (indices : List ℕ) :
    let finish := runIfLayerStepSucceeded status record
    (finishLayerStepIfSuccessful replay status record).runBranch (Sequential.left finish start)
      indices = some (Sequential.right final) ↔
      ∃ (before : List ℕ) (mid : AuxPDA.Cfg m Bool Bool Replay input) (after : List ℕ)
        (out : AuxPDA.Cfg m Bool Bool
          (LayerContinuationState Record (Dispatch.selected (layerSucceededChoice status) mid))
          input),
        indices = before ++ (0 :: after) ∧
        replay.runBranch start before = some mid ∧ mid.Halted ∧
        (layerContinuationCase record
          (Dispatch.selected (layerSucceededChoice status) mid)).runBranch
          (Dispatch.start (layerContinuationCase record)
            (Dispatch.selected (layerSucceededChoice status) mid) mid) after = some out ∧
        Dispatch.embed (Dispatch.selected (layerSucceededChoice status) mid) out = final :=
  finishLayerContinuation_runBranch_iff replay (layerSucceededChoice status) record
    start final hf indices

open MultiTapeTM in
private noncomputable def replayAndRecordNativeLayerSlot
    {core base capacity k : ℕ} {Replay Q : Type} (replay : CountingAuxPDA core Bool Bool Replay)
    (kept : Fin core ↪ Fin base) (status weightTape : Fin core)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) :=
  let lift : Fin core ↪ Fin (base + 4 + capacity) :=
    kept.trans (Fin.castLEEmb (by omega))
  finishLayerStepIfSuccessful (replay.extendTapes lift) (lift status)
    (recordNativeLayerSlot tm (kept weightTape) h)

private structure LayerTallyComparison where
  /-- The accumulated tally including the distinguished result. -/
  actual : LayerScanRegisters
  /-- The required number of selected gates. -/
  expectedCount : ℕ
  /-- The required sum of certificate weights. -/
  expectedTotal : ℕ

open MultiTapeTM in
/-- The framed actual tally and expected count followed by the binary expected total. -/
private enc_structure encLayerTallyComparison : LayerTallyComparison where
  actual : encLayerScanRegisters, expectedCount : encNat, expectedTotal : encNat

private def LayerTallyComparison.passes (r : LayerTallyComparison) : Bool :=
  decide (r.actual.tally.count = r.expectedCount) && decide (r.actual.tally.total = r.expectedTotal)

-- The outer option marks acceptance. A successful reply can carry an absent weight.
open MultiTapeTM in
private abbrev encLayerWeightReply := encOption (encOption encNat)

section NextLayerReply

open MultiTapeTM MultiTapeTM.ComputableInSpace

/-- The framed binary minimum followed by its tie bit. -/
private enc_structure encOrMinimum : OrMinimum where
  weight : encNat, tied : encBool

/-- The binary child cursor and parent weight are framed before the optional OR minimum. -/
private abbrev encNextLayerOrPayload := encPair encNat (encPair encNat (encOption encOrMinimum))

private abbrev NextLayerOrPayload := ℕ × ℕ × Option OrMinimum

private abbrev encNextLayerPhasePayload :=
  encSum encUnit (encSum (encPair encNat encNat) encNextLayerOrPayload)

private def nextLayerPhasePayload : NextLayerPhase ℕ ↪ Unit ⊕ ((ℕ × ℕ) ⊕ NextLayerOrPayload) :=
  ⟨(fun
    | .inspect => .inl ()
    | .andRight child weight => .inr (.inl (child, weight))
    | .orChildren cursor weight best => .inr (.inr (cursor, weight, best))),
    fun a b h => by cases a <;> cases b <;> cases h <;> rfl⟩

/-- Tag bits select inspection, the right AND child, or the OR cursor and minimum. -/
private def encNextLayerPhase : NextLayerPhase ℕ ↪ List Bool :=
  nextLayerPhasePayload.trans encNextLayerPhasePayload

/-- The framed binary parent and optional tally followed by the tagged phase. -/
private enc_structure encNextLayerState : NextLayerState ℕ where
  parent : encNat, tally : (encOption encNativeLayerTally), phase : encNextLayerPhase

private abbrev encNextLayerResumePayload :=
  encSum encNat (encSum (encPair encNat encNat) encNextLayerOrPayload)

private def nextLayerResumePayload : NextLayerResume ℕ ↪ ℕ ⊕ ((ℕ × ℕ) ⊕ NextLayerOrPayload) :=
  ⟨(fun
    | .record weight => .inl weight
    | .andFirst child weight => .inr (.inl (child, weight))
    | .orChild cursor weight best => .inr (.inr (cursor, weight, best))),
    fun a b h => by cases a <;> cases b <;> cases h <;> rfl⟩

/-- Tag bits select recording, the first AND reply, or an OR child reply. -/
private def encNextLayerResume : NextLayerResume ℕ ↪ List Bool :=
  nextLayerResumePayload.trans encNextLayerResumePayload

private structure LayerReplyContext where
  /-- The parent currently being evaluated. -/
  parent : ℕ
  /-- The tally before the current parent. -/
  tally : Option LayerScanTally
  /-- The suspended continuation for the pending child. -/
  resume : NextLayerResume ℕ

/-- The framed parent and optional tally followed by the suspended continuation. -/
private enc_structure encLayerReplyContext : LayerReplyContext where
  parent : encNat, tally : (encOption encNativeLayerTally), resume : encNextLayerResume

/-- The framed controller registers followed by the sweep's exact tagged reply word. -/
private abbrev encLayerReplyInput := encPair encLayerReplyContext encLayerWeightReply

private def LayerReplyContext.advance (ctx : LayerReplyContext) (answer : Option ℕ) :
    NextLayerState ℕ :=
  (⟨ctx.parent, ctx.tally, .inspect⟩ : NextLayerState ℕ).continueQuery ctx.resume answer

private def applyLayerReply (p : LayerReplyContext × Option (Option ℕ)) :
    Option (NextLayerState ℕ) :=
  p.2.map (p.1.advance ·)

private theorem applyLayerReply_of_indexed {N : ℕ}
    (state : NextLayerState (Fin N)) (resume : NextLayerResume (Fin N)) (answer : Option ℕ) :
    applyLayerReply (⟨state.parent, state.tally, resume.mapIndex Fin.val⟩, some answer) =
      some ((state.continueQuery resume answer).mapIndex Fin.val) := by
  rw [NextLayerState.mapIndex_continueQuery]
  cases resume <;> cases answer <;> rfl

private theorem nextOrMinimum_inSpace :
    ComputableInSpace (fun p : Option OrMinimum × Option ℕ => OrMinimum.step p.1 p.2)
      (encPair (encOption encOrMinimum) (encOption encNat)) (encOption encOrMinimum)
      (fun p => (encPair (encOption encOrMinimum) (encOption encNat) p).length) := by
  have h := budget_id (enc := encPair (encOption encOrMinimum) (encOption encNat)) (.refl _)
  have hm := h.fst'
  have hc := h.snd'
  have old := budget_optionGetD (⟨0, false⟩ : OrMinimum) hm
  have weight := budget_optionGetD 0 hc
  have oldWeight := encOrMinimum_weight_budget old
  have fresh := budget_optionSome (encOrMinimum_mk_budget weight (budget_const false))
  have tied := budget_optionSome (encOrMinimum_mk_budget weight (budget_const true))
  exact (budget_ite (budget_optionIsSome hc)
    (budget_ite (budget_optionIsSome hm)
      (budget_ite (budget_natLt weight oldWeight) fresh
        (budget_ite (budget_natEq weight oldWeight) tied hm))
      fresh) hm).of_enc_eq fun
    | ⟨none, none⟩ | ⟨some _, none⟩ | ⟨none, some _⟩ => rfl
    | ⟨some old, some w⟩ => by simp [OrMinimum.step]

private theorem nextLayerTallyAdd_inSpace :
    ComputableInSpace
      (fun p : Option LayerScanTally × Option ℕ => LayerScanTally.extendNext p.1 (some p.2))
      (encPair (encOption encNativeLayerTally) (encOption encNat)) (encOption encNativeLayerTally)
      (fun p => (encPair (encOption encNativeLayerTally) (encOption encNat) p).length) := by
  have h := budget_id (enc := encPair (encOption encNativeLayerTally) (encOption encNat)) (.refl _)
  have ht := h.fst'
  have hw := h.snd'
  have old := budget_optionGetD (⟨0, 0, none⟩ : LayerScanTally) ht
  have count := budget_natSucc (encNativeLayerTally_count_budget old)
  have total := budget_natAdd (encNativeLayerTally_total_budget old) (budget_optionGetD 0 hw)
  have updated := budget_optionSome
    (encNativeLayerTally_mk_budget count total (encNativeLayerTally_targetWeight_budget old))
  exact (budget_ite (budget_optionIsSome hw)
    (budget_ite (budget_optionIsSome ht) updated (budget_const none)) ht).of_enc_eq fun
    | ⟨none, none⟩ | ⟨some _, none⟩ | ⟨none, some _⟩ | ⟨some _, some _⟩ => rfl

private structure LayerReplyRegisters where
  parent : ℕ
  tally : Option LayerScanTally
  answer : Option ℕ

/-- The framed parent and optional tally followed by an admitted optional child weight. -/
private enc_structure encLayerReplyRegisters : LayerReplyRegisters where
  parent : encNat, tally : (encOption encNativeLayerTally), answer : (encOption encNat)

private def LayerReplyRegisters.advance (r : LayerReplyRegisters) (resume : NextLayerResume ℕ) :
    NextLayerState ℕ :=
  LayerReplyContext.advance ⟨r.parent, r.tally, resume⟩ r.answer

private theorem nextLayerAndRight_budget {A : Type} {enc : A ↪ List Bool} {B : A → ℕ}
    {child weight : A → ℕ}
    (hc : ComputableInSpace child enc encNat B) (hw : ComputableInSpace weight enc encNat B) :
    ComputableInSpace (fun p => NextLayerPhase.andRight (child p) (weight p))
      enc encNextLayerPhase B := by
  exact (budget_sumInr (encB := encUnit) (budget_sumInl (encC := encNextLayerOrPayload)
    (budget_prod hc hw))).of_enc_eq fun _ => rfl

private theorem nextLayerOrChildren_budget {A : Type} {enc : A ↪ List Bool} {B : A → ℕ}
    {cursor weight : A → ℕ} {best : A → Option OrMinimum}
    (hc : ComputableInSpace cursor enc encNat B) (hw : ComputableInSpace weight enc encNat B)
    (hb : ComputableInSpace best enc (encOption encOrMinimum) B) :
    ComputableInSpace
      (fun p => NextLayerPhase.orChildren (Index := ℕ) (cursor p) (weight p) (best p))
      enc encNextLayerPhase B := by
  exact (budget_sumInr (encB := encUnit) (budget_sumInr (encB := encPair encNat encNat)
    (budget_prod hc (budget_prod hw hb)))).of_enc_eq fun _ => rfl

private theorem recordNextLayerReply_inSpace :
    ComputableInSpace (fun p : LayerReplyRegisters × ℕ => p.1.advance (.record p.2))
      (encPair encLayerReplyRegisters encNat) encNextLayerState
      (fun p => (encPair encLayerReplyRegisters encNat p).length) := by
  have h := budget_id (enc := encPair encLayerReplyRegisters encNat) (.refl _)
  have hp := encLayerReplyRegisters_parent_budget h.fst'
  have ht := encLayerReplyRegisters_tally_budget h.fst'
  have ha := encLayerReplyRegisters_answer_budget h.fst'
  have weight := budget_natAdd h.snd' (budget_optionGetD 0 ha)
  have answer := budget_ite (budget_optionIsSome ha) (budget_optionSome weight) (budget_const none)
  have tally := budget_comp_linear nextLayerTallyAdd_inSpace (budget_prod ht answer)
  exact (encNextLayerState_mk_budget (budget_natSucc hp) tally
    (budget_const (.inspect : NextLayerPhase ℕ))).of_enc_eq fun p => by
    cases hanswer : p.1.answer <;>
      simp [LayerReplyRegisters.advance, LayerReplyContext.advance, NextLayerState.continueQuery,
        NextLayerState.finishGate, hanswer]

private theorem andNextLayerReply_inSpace :
    ComputableInSpace
      (fun p : LayerReplyRegisters × (ℕ × ℕ) => p.1.advance (.andFirst p.2.1 p.2.2))
      (encPair encLayerReplyRegisters (encPair encNat encNat)) encNextLayerState
      (fun p => (encPair encLayerReplyRegisters (encPair encNat encNat) p).length) := by
  have h := budget_id (enc := encPair encLayerReplyRegisters (encPair encNat encNat)) (.refl _)
  have hp := encLayerReplyRegisters_parent_budget h.fst'
  have ht := encLayerReplyRegisters_tally_budget h.fst'
  have ha := encLayerReplyRegisters_answer_budget h.fst'
  have weight := budget_natAdd h.snd'.snd' (budget_optionGetD 0 ha)
  have phase := nextLayerAndRight_budget h.snd'.fst' weight
  have keep := encNextLayerState_mk_budget hp ht phase
  have skip := encNextLayerState_mk_budget (budget_natSucc hp) ht
    (budget_const (.inspect : NextLayerPhase ℕ))
  exact (budget_ite (budget_optionIsSome ha) keep skip).of_enc_eq fun p => by
    cases hanswer : p.1.answer with
    | none =>
      cases htally : p.1.tally <;>
        simp [LayerReplyRegisters.advance, LayerReplyContext.advance, NextLayerState.continueQuery,
          NextLayerState.finishGate, LayerScanTally.extendNext, hanswer, htally]
    | some weight =>
      simp [LayerReplyRegisters.advance, LayerReplyContext.advance, NextLayerState.continueQuery,
        hanswer]

private theorem orNextLayerReply_inSpace :
    ComputableInSpace
      (fun p : LayerReplyRegisters × NextLayerOrPayload =>
        p.1.advance (.orChild p.2.1 p.2.2.1 p.2.2.2))
      (encPair encLayerReplyRegisters encNextLayerOrPayload) encNextLayerState
      (fun p => (encPair encLayerReplyRegisters encNextLayerOrPayload p).length) := by
  have h := budget_id (enc := encPair encLayerReplyRegisters encNextLayerOrPayload) (.refl _)
  have hp := encLayerReplyRegisters_parent_budget h.fst'
  have ht := encLayerReplyRegisters_tally_budget h.fst'
  have ha := encLayerReplyRegisters_answer_budget h.fst'
  have best := budget_comp_linear nextOrMinimum_inSpace (budget_prod h.snd'.snd'.snd' ha)
  exact (encNextLayerState_mk_budget hp ht
    (nextLayerOrChildren_budget (budget_natSucc h.snd'.fst') h.snd'.snd'.fst' best)).of_enc_eq
    fun _ => rfl

private theorem advanceLayerReply_inSpace :
    ComputableInSpace (fun p : LayerReplyContext × Option ℕ => p.1.advance p.2)
      (encPair encLayerReplyContext (encOption encNat)) encNextLayerState
      (fun p => (encPair encLayerReplyContext (encOption encNat) p).length) := by
  have branches : ComputableInSpace
      (fun p : LayerReplyRegisters × NextLayerResume ℕ => p.1.advance p.2)
      (encPair encLayerReplyRegisters encNextLayerResume) encNextLayerState
      (fun p => (encPair encLayerReplyRegisters encNextLayerResume p).length) := by
    refine ((sumElimSnd recordNextLayerReply_inSpace
      (sumElimSnd andNextLayerReply_inSpace orNextLayerReply_inSpace)).of_encIn_eq
      (fun p : LayerReplyRegisters × NextLayerResume ℕ => (p.1, nextLayerResumePayload p.2))
      (fun _ => rfl)).of_enc_eq ?_
    rintro ⟨_, resume⟩
    cases resume <;> rfl
  have h := budget_id (enc := encPair encLayerReplyContext (encOption encNat)) (.refl _)
  have registers := encLayerReplyRegisters_mk_budget
    (encLayerReplyContext_parent_budget h.fst') (encLayerReplyContext_tally_budget h.fst') h.snd'
  exact (budget_comp_linear branches
    (budget_prod registers (encLayerReplyContext_resume_budget h.fst'))).of_enc_eq fun _ => rfl

private theorem applyLayerReply_inSpace :
    ComputableInSpace applyLayerReply encLayerReplyInput (encOption encNextLayerState)
      (fun p => (encLayerReplyInput p).length) :=
  (optionElimSnd
    (budget_const (encIn := encLayerReplyContext) (encB := encOption encNextLayerState) none)
    (budget_optionSome advanceLayerReply_inSpace)).of_enc_eq fun
    | ⟨_, none⟩ | ⟨_, some _⟩ => rfl

/-- Consume the sweep's tagged answer and emit the next controller word in one buffered query. -/
private theorem exists_layerReplyQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (B D W : ℕ),
      ∀ (p : LayerReplyContext × Option (Option ℕ)) a,
        (encLayerReplyInput p).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerReplyInput p)
          (encOption encNextLayerState (applyLayerReply p))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor applyLayerReply_inSpace

/-- The next controller word is linear in the packed continuation and reply width. -/
private theorem layerReplyWord_length_le :
    (fun p => (encOption encNextLayerState (applyLayerReply p)).length) ≼
      (fun p => (encLayerReplyInput p).length) :=
  applyLayerReply_inSpace.length_le

/-- Read the retained continuation and the tagged sweep reply from separate tapes,
and replace the reply by the next controller word. The other tapes and stack are preserved
at the unique halting trace. -/
private theorem applyNativeLayerReply_runBranch {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (regs : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m)
    (hshared : regs 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range regs)
    (hstate : copy 0 = regs 3) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = regs 2)
    (p : LayerReplyContext × Option (Option ℕ)) (clock space width : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerReplyInput p)
      (encOption encNextLayerState (applyLayerReply p)) clock space)
    (hword : (encLayerReplyInput p).length ≤ width)
    (hanswer : (encOption encNextLayerState (applyLayerReply p)).length ≤ width)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let first := encLayerReplyContext p.1
    let old := encLayerWeightReply p.2
    let answer := encOption encNextLayerState (applyLayerReply p)
    let raw := packedReplayRegistersAt (input := input) regs first old cells heads
    let done : Cfg m Bool Unit input := { raw with
      workTapes := Function.update raw.workTapes (regs 3) (tapeOfList answer) }
    let machine := updatePackedReplayRegister tm query regs copy
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let final := ⟨done.withState none, stack⟩
    machine.HaltsWithin (clock + layerQueryPadding width) start ∧
      (∃ trace, machine.runBranch start trace = some final ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = final) ∧
      ∀ radius : ℕ, (∀ i, |raw.workTapePos i| ≤ (radius : ℤ)) →
        (∀ i, |heads i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (radius + space + (m - (k + 1 + 1)) + layerQueryPadding width : ℕ) := by
  intro first old answer raw done machine start final
  have hlength : 2 * first.length + 1 + old.length ≤ width := by
    simpa only [encLayerReplyInput, length_encPair] using hword
  have hfirst : first.length ≤ width := by omega
  have hold : old.length ≤ width := by omega
  have hquery' : ReplayBufferedQuery tm input (encPair encBits encBits (first, old))
      answer clock space := hquery
  have h := updatePackedReplayRegister_bounded tm query regs copy
    hshared hsep hstate hsource hscratch first old answer clock space width hquery'
    hfirst hold hanswer cells heads stack hblank hhead
  dsimp only at h
  rwa [packedReplayRegistersAt_replaceSecond regs first old answer cells heads] at h

end NextLayerReply

private def LayerTallyComparison.reply (r : LayerTallyComparison) : Option (Option ℕ) :=
  if r.passes then some r.actual.tally.targetWeight else none

open MultiTapeTM in
private abbrev LayerTallyComparison.replyWord (r : LayerTallyComparison) :=
  encLayerWeightReply r.reply

open MultiTapeTM in
private theorem LayerTallyComparison.reply_length_le (r : LayerTallyComparison) :
    (encLayerWeightReply r.reply).length ≤ (encLayerScanRegisters r.actual).length := by
  unfold LayerTallyComparison.reply
  split
  · change (true :: (encOption encNat) r.actual.tally.targetWeight).length ≤
      (encPair encNat (encPair encNat (encPair encNat (encPair encNat
        (encPair encNat (encPair encNat (encOption encNat))))))
        (r.actual.limit, r.actual.cursor, r.actual.layer, r.actual.target,
          r.actual.tally.count, r.actual.tally.total, r.actual.tally.targetWeight)).length
    simp only [List.length_cons, length_encPair]
    omega
  · simp [encLayerWeightReply]

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerTallyComparison_inSpace :
    ComputableInSpace LayerTallyComparison.reply encLayerTallyComparison encLayerWeightReply
      (fun r => (encLayerTallyComparison r).length) := by
  have hr := budget_id (enc := encLayerTallyComparison) (.refl _)
  have ha := encLayerScanRegisters_tally_budget (encLayerTallyComparison_actual_budget hr)
  have hpass := budget_boolAnd
    (budget_natEq (encNativeLayerTally_count_budget ha)
      (encLayerTallyComparison_expectedCount_budget hr))
    (budget_natEq (encNativeLayerTally_total_budget ha)
      (encLayerTallyComparison_expectedTotal_budget hr))
  exact budget_ite hpass (budget_optionSome (encNativeLayerTally_targetWeight_budget ha))
    (budget_const none)

open MultiTapeTM in
/-- One buffered query checks the tally and writes the requested weight with a success tag. -/
private theorem exists_layerTallyComparisonQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (r : LayerTallyComparison) a,
        (encLayerTallyComparison r).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerTallyComparison r) (encLayerWeightReply r.reply)
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) :=
  exists_replayRegisterQuery encA factor layerTallyComparison_inSpace

private theorem LayerTranscript.tally_bounds {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (t : LayerTranscript D level) (w : Fin N → ℕ) (bound : ℕ)
    (hweight : ∀ (g : {g : Fin N // D.layer g = level}) (p : ProofTree D g.val),
      p.weight w ≤ bound) :
    t.selected.card ≤ N ∧ ∑ g ∈ t.selected, t.weightAt w g ≤ N * bound := by
  classical
  have hcount : t.selected.card ≤ N :=
    (Finset.card_le_univ _).trans
      ((Fintype.card_subtype_le (fun g : Fin N => D.layer g = level)).trans_eq (Fintype.card_fin N))
  refine ⟨hcount, ?_⟩
  calc
    ∑ g ∈ t.selected, t.weightAt w g ≤ ∑ _ ∈ t.selected, bound := by
      apply Finset.sum_le_sum
      intro g _
      cases he : t g with
      | none => simp [LayerTranscript.weightAt, he]
      | some p => simpa [LayerTranscript.weightAt, he] using hweight g p
    _ = t.selected.card * bound := by simp
    _ ≤ N * bound := Nat.mul_le_mul_right bound hcount

open MultiTapeTM in
private theorem layerExpectedTally_length_le {count total countCap totalCap : ℕ}
    (hc : count ≤ countCap) (ht : total ≤ totalCap) :
    (encPair encNat encNat (count, total)).length ≤ 2 * countCap.size + totalCap.size + 1 := by
  have hc' := Nat.size_le_size hc
  have ht' := Nat.size_le_size ht
  simp only [length_encPair, length_encNat_eq_size]
  omega

open MultiTapeTM in
private theorem layerTallyComparison_word_bounds (request : LayerTallyComparison) (width : ℕ)
    (hactual : (encLayerScanRegisters request.actual).length ≤ width)
    (hexpected : (encPair encNat encNat (request.expectedCount, request.expectedTotal)).length ≤
      width) :
    (encLayerTallyComparison request).length ≤ 3 * width + 1 := by
  change (encPair encLayerScanRegisters (encPair encNat encNat)
    (request.actual, request.expectedCount, request.expectedTotal)).length ≤ _
  rw [length_encPair]
  change 2 * (encLayerScanRegisters request.actual).length + 1 +
    (encPair encNat encNat (request.expectedCount, request.expectedTotal)).length ≤ _
  omega

open MultiTapeTM in
/-- Closing a layer compares its actual count and sum with the supplied tally. The
packed update writes the tagged weight in place of the supplied tally word and keeps
the actual register on the first tape. -/
private theorem compareNativeLayerTally_runBranch {k m : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (regs : Fin 4 ↪ Fin m) (copy : Fin 3 ↪ Fin m)
    (hshared : regs 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range regs)
    (hstate : copy 0 = regs 3) (hsource : copy 1 = query (Fin.last k).castSucc)
    (hscratch : copy 2 = regs 2)
    (tally : LayerTallyComparison) (clock space width : ℕ)
    (hcheck : ReplayBufferedQuery tm input (encLayerTallyComparison tally)
      (encLayerWeightReply tally.reply) clock space)
    (hactual : (encLayerScanRegisters tally.actual).length ≤ width)
    (hexpected : (encPair encNat encNat (tally.expectedCount, tally.expectedTotal)).length ≤ width)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let actual := encLayerScanRegisters tally.actual
    let expected := encPair encNat encNat (tally.expectedCount, tally.expectedTotal)
    let answer := encLayerWeightReply tally.reply
    let raw := packedReplayRegistersAt (input := input) regs actual expected cells heads
    let done := packedReplayRegistersAt (input := input) regs actual answer cells heads
    let machine := updatePackedReplayRegister tm query regs copy
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let final := ⟨done.withState none, stack⟩
    machine.HaltsWithin (clock + layerQueryPadding width) start ∧
      (∃ trace, machine.runBranch start trace = some final ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = final) ∧
      final.tapes.workTapes (regs 1) = tapeOfList actual ∧
      final.tapes.workTapes (regs 3) = tapeOfList answer ∧
      ∀ radius : ℕ, (∀ i, |raw.workTapePos i| ≤ (radius : ℤ)) →
        (∀ i, |heads i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (radius + space + (m - (k + 1 + 1)) + layerQueryPadding width : ℕ) := by
  intro actual expected answer raw done machine start final
  have hp : encPair encBits encBits (actual, expected) = encLayerTallyComparison tally := rfl
  have ha : answer.length ≤ width := tally.reply_length_le.trans hactual
  obtain ⟨ht, hrun, hs⟩ := updatePackedReplayRegister_bounded tm query regs copy
    hshared hsep hstate hsource hscratch actual expected answer clock space width (hp.symm ▸ hcheck)
    hactual hexpected ha cells heads stack hblank hhead
  refine ⟨ht, hrun, ?_, ?_, hs⟩
  · change (packedReplayRegistersAt (input := input) regs actual answer cells heads).workTapes
      (regs 1) = _
    simp [packedReplayRegistersAt, embed_workTapes_embed, FreezeInput.atPos, tapesCfg]
  · change (packedReplayRegistersAt (input := input) regs actual answer cells heads).workTapes
      (regs 3) = _
    simp [packedReplayRegistersAt, embed_workTapes_embed, FreezeInput.atPos, tapesCfg]

private def LayerScanRegisters.prepare (C : LayeredSemiUnboundedCircuit (Fin N))
    (req : LayerScanRegisters) : Option (List Bool) :=
  if h : req.cursor < N then
    let g : Fin N := ⟨req.cursor, h⟩
    if C.layer g = req.layer then some (finWord g).reverse else none
  else none

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Decode a numeric cursor against the compiled gate count. The reply is blank outside the
requested layer, or contains the replay selector's true flag followed by the reversed root. -/
private theorem exists_layerGateQuery {A : Type} (encA : A ↪ List Bool)
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceFactor timeFactor timeDegree factor : ℕ) :
    let s (a : A) := spaceFactor * ((encA a).length.log2 + 1)
    let t (a : A) := timeFactor * ((encA a).length + 1) ^ timeDegree
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W : ℕ),
      ∀ (req : LayerScanRegisters) a,
        (encLayerScanRegisters req).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerScanRegisters req)
          (encOption encBits (req.prepare (compileAuxPDA M eStack eState (encA a) (s a) (t a))))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) := by
  intro s t
  obtain ⟨hs, ht⟩ := compileAuxPDA_window_clock_inSpace encA spaceFactor timeFactor timeDegree
  have hRadius : s ≼ fun a => (encA a).length.log2 + 1 :=
    .of_le_linear spaceFactor 0 fun _ => by simp [s]
  obtain ⟨hctx, hs', hRadius', ht'⟩ :=
    replayQuery_parameters encLayerScanRegisters encA s t hs ht hRadius
  let count (p : LayerScanRegisters × A) :=
    compiledGateCount mStack mState k (encA p.2).length (s p.2) (t p.2)
  let gate (p : LayerScanRegisters × A) : Fin (count p) :=
    if h : p.1.cursor < count p then ⟨p.1.cursor, h⟩ else ⟨0, Nat.zero_lt_succ _⟩
  let circuit (p : LayerScanRegisters × A) :=
    compileAuxPDA M eStack eState (encA p.2) (s p.2) (t p.2)
  let budget := replayQueryBudget encLayerScanRegisters encA
  have hn := budget_inputLength hctx
  have hcount := compiledGateCount_inSpace mStack mState k hn hs' hRadius' ht'
  have hr := budget_registers hctx
  have hi := encLayerScanRegisters_cursor_budget hr
  have hvalid := budget_natLt hi hcount
  have hgate : ComputableInSpace (fun p => (gate p).val) _ encNat budget :=
    (budget_ite hvalid hi (budget_const 0)).of_enc_eq fun p => congrArg encNat (by
      by_cases h : p.1.cursor < count p <;> simp [gate, count, h])
  have hl := compileAuxPDA_layer_inSpace M eStack eState hn hs' hRadius' ht' hgate
  have hword := reversedGateWord_budget hcount hi
  have hm : ComputableInSpace (fun p => p.1.prepare (circuit p))
      (encPair encLayerScanRegisters encA) (encOption encBits) budget := by
    apply (budget_ite hvalid (budget_ite (budget_natEq hl (encLayerScanRegisters_layer_budget hr))
      (budget_optionSome hword) (budget_const none)) (budget_const none)).of_enc_eq
    intro p
    apply congrArg (encOption encBits)
    by_cases h : p.1.cursor < count p
    · have hframe : (finWord (⟨p.1.cursor, h⟩ : Fin (count p))).reverse =
          Cslib.BitString.lowBits (count p).size p.1.cursor :=
        Cslib.BitString.binaryWord_reverse_eq_lowBits (h.trans (Nat.lt_size_self (count p)))
      simp [LayerScanRegisters.prepare, circuit, gate, count, h, hframe]
    · simp [LayerScanRegisters.prepare, count, h]
  let live (p : LayerScanRegisters × A) :=
    (encLayerScanRegisters p.1).length ≤ factor * ((encA p.2).length.log2 + 1)
  obtain ⟨d, Q, hQ, tm, B, D, W, h⟩ :=
    exists_replayBufferedQuery_of_inSpace live factor hm hctx (fun _ hp => hp)
  exact ⟨d, Q, hQ, tm, B, D, W, fun req a hw => @h (req, a) hw⟩

/-- Every indexed gate has one skip occurrence. The yes flag from the layer query enables
one additional occurrence for replaying a certificate at the current gate. -/
private def layerGateChoices {q : ℕ} (eligible : Fin q) (_ : Option Bool)
    (work : Fin q → Option Bool) (_ : Option Bool) : List Bool :=
  if work eligible = some true then [false, true] else [false]

private def layerGateVisit {q : ℕ} {State : Bool → Type} (eligible : Fin q)
    (phase : (choose : Bool) → CountingAuxPDA q Bool Bool (State choose)) :
    CountingAuxPDA q Bool Bool (Option (Σ choose, State choose)) :=
  dispatchMany phase (layerGateChoices eligible)

private theorem layerGateVisit_runBranch {q : ℕ} {State : Bool → Type} {First : Type}
    (eligible : Fin q) (phase : (choose : Bool) → CountingAuxPDA q Bool Bool (State choose))
    (cfg : AuxPDA.Cfg q Bool Bool First input) (index : ℕ) (rest : List ℕ) :
    (layerGateVisit eligible phase).runBranch (Dispatch.entry State cfg) (index :: rest) =
      match index with
      | 0 => ((phase false).runBranch (Dispatch.start phase false cfg) rest).map
        (Dispatch.embed false)
      | 1 => if cfg.tapes.workTapeSymbols eligible = some true then
          ((phase true).runBranch (Dispatch.start phase true cfg) rest).map (Dispatch.embed true)
        else none
      | _ + 2 => none := by
  unfold layerGateVisit
  rw [Dispatch.runBranch_many_entry]
  cases index with
  | zero => by_cases h : cfg.tapes.workTapeSymbols eligible = some true <;>
      simp [layerGateChoices, h]
  | succ index =>
    cases index with
    | zero => by_cases h : cfg.tapes.workTapeSymbols eligible = some true <;>
        simp [layerGateChoices, h]
    | succ index => by_cases h : cfg.tapes.workTapeSymbols eligible = some true <;>
        simp [layerGateChoices, h]

private theorem layerGateVisit_runBranch_cons_iff {q : ℕ} {State : Bool → Type} {First : Type}
    (eligible : Fin q) (phase : (choose : Bool) → CountingAuxPDA q Bool Bool (State choose))
    (cfg : AuxPDA.Cfg q Bool Bool First input) (after : List ℕ) (hne : after ≠ [])
    (final : AuxPDA.Cfg q Bool Bool (Option (Σ choose, State choose)) input) :
    (layerGateVisit eligible phase).runBranch (Dispatch.entry State cfg) after = some final ↔
      ∃ (take : Bool) (rest : List ℕ) (out : AuxPDA.Cfg q Bool Bool (State take) input),
        (take = true → cfg.tapes.workTapeSymbols eligible = some true) ∧
        after = (if take then 1 else 0) :: rest ∧
        (phase take).runBranch (Dispatch.start phase take cfg) rest = some out ∧
        Dispatch.embed take out = final := by
  constructor
  · intro hr
    cases after with
    | nil => exact (hne rfl).elim
    | cons index rest =>
      rw [layerGateVisit_runBranch] at hr
      cases index with
      | zero =>
        obtain ⟨out, hp, he⟩ := Option.map_eq_some_iff.mp hr
        exact ⟨false, rest, out, by intro h; contradiction, rfl, hp, he⟩
      | succ index =>
        cases index with
        | zero =>
          by_cases h : cfg.tapes.workTapeSymbols eligible = some true
          · rw [ite_eq_left h] at hr
            obtain ⟨out, hp, he⟩ := Option.map_eq_some_iff.mp hr
            exact ⟨true, rest, out, fun _ => h, rfl, hp, he⟩
          · rw [ite_eq_right h] at hr
            contradiction
        | succ index => contradiction
  · rintro ⟨take, rest, out, ht, rfl, hr, rfl⟩
    cases take with
    | false =>
      change (layerGateVisit eligible phase).runBranch (Dispatch.entry State cfg)
        (0 :: rest) = some (Dispatch.embed false out)
      rw [layerGateVisit_runBranch, hr]
      rfl
    | true =>
      change (layerGateVisit eligible phase).runBranch (Dispatch.entry State cfg)
        (1 :: rest) = some (Dispatch.embed true out)
      rw [layerGateVisit_runBranch]
      simp only [ht rfl, ite_true, hr, Option.map_some]

private theorem layerGateVisit_haltsWithin {q : ℕ} {State : Bool → Type} {First : Type}
    (eligible : Fin q) (phase : (choose : Bool) → CountingAuxPDA q Bool Bool (State choose))
    (cfg : AuxPDA.Cfg q Bool Bool First input) (clock : ℕ)
    (hskip : (phase false).HaltsWithin clock (Dispatch.start phase false cfg))
    (hreplay : cfg.tapes.workTapeSymbols eligible = some true →
      (phase true).HaltsWithin clock (Dispatch.start phase true cfg)) :
    (layerGateVisit eligible phase).HaltsWithin (clock + 1) (Dispatch.entry State cfg) := by
  unfold layerGateVisit
  apply Dispatch.haltsWithin_many_entry
  · by_cases h : cfg.tapes.workTapeSymbols eligible = some true <;> simp [layerGateChoices, h]
  · intro choice hm
    cases choice with
    | false => exact hskip
    | true =>
      apply hreplay
      by_contra h
      simp [layerGateChoices, h] at hm

open MultiTapeTM in
private theorem runsBetween_of_wordsAt {m : ℕ} {S : Type}
    {tm : MultiTapeTM m Bool S} {pos : Fin (input.length + 2)} {ws ws' : Fin m → List Bool}
    {clock space : ℕ} (output : List Bool)
    (h : TransformsWordsAt tm input pos.val pos.val ws ws' [] clock space) :
    RunsBetween tm (wordsCfgAt input pos (some ()) ws output)
      (wordsCfgAt input pos (some ()) ws' output) clock space := by
  obtain ⟨p', _, _, hr, ⟨_, hp, rfl, rfl⟩, hs⟩ :=
    h input pos ws output ⟨rfl, rfl, rfl⟩
  have he : p' = pos := Fin.ext hp
  rw [he, List.append_nil] at hr
  exact ⟨hr, hs⟩

private def rootFlagProjectionTapes : Fin 3 ↪ Fin 4 := Fin.succEmb 3

private def rootPayloadProjectionTapes : Fin 3 ↪ Fin 4 :=
  ⟨![0, 2, 3], by decide⟩

open MultiTapeTM in
private abbrev InstallLayerReplyState :=
  ClearWorkTapesState ([0, 1] : List (Fin 4)) ⊕
    (WorkWordProjectionState Bool Bool ⊕ WorkWordProjectionState Bool Bool)

open MultiTapeTM in
/-- The tapes hold a reusable root register, an eligibility flag, the buffered
cursor reply, and scratch. The installer replaces the first two from the reply. -/
private noncomputable def installLayerReply : MultiTapeTM 4 Bool InstallLayerReplyState :=
  (clearWorkTapes Bool [0, 1]).seq
    (((Encodings.headT (some true)).projectWorkWord true rootFlagProjectionTapes).seq
      ((Encodings.headT (some false)).projectWorkWord true rootPayloadProjectionTapes))

private def installedLayerReplyWords (ws : Fin 4 → List Bool) : Fin 4 → List Bool :=
  Function.update (Function.update ws 1 ((ws 2).take 1)) 0 (ws 2).tail

private def installLayerReplyClock (ws : Fin 4 → List Bool) : ℕ :=
  (3 * (ws 0).length + 3 * (ws 1).length + 11) +
    ((4 * (ws 2).length + ((ws 2).take 1).length + 14) +
      (4 * (ws 2).length + (ws 2).tail.length + 14))

private theorem installLayerReplyClock_le (ws : Fin 4 → List Bool) (width : ℕ)
    (hroot : (ws 0).length ≤ width) (hflag : (ws 1).length ≤ 1)
    (hanswer : (ws 2).length ≤ width + 1) :
    installLayerReplyClock ws ≤ 12 * width + 53 := by
  have htag : ((ws 2).take 1).length ≤ 1 := by rw [List.length_take]; exact min_le_left _ _
  have htail : (ws 2).tail.length ≤ (ws 2).length := by
    rw [List.length_tail]
    exact Nat.sub_le _ _
  unfold installLayerReplyClock
  omega

open MultiTapeTM in
private theorem runsBetween_installLayerReply
    (pos : Fin (input.length + 2)) (ws : Fin 4 → List Bool) (output : List Bool)
    (hscratch : ws 3 = []) :
    RunsBetween installLayerReply (wordsCfgAt input pos (some ()) ws output)
      (wordsCfgAt input pos (some ()) (installedLayerReplyWords ws) output)
      (installLayerReplyClock ws) (4 * (installLayerReplyClock ws + 1)) := by
  let start := wordsCfgAt input pos (some ()) ws output
  let blank := Function.update (Function.update ws 0 []) 1 []
  let tagged := Function.update blank 1 ((ws 2).take 1)
  let done := installedLayerReplyWords ws
  let clock := installLayerReplyClock ws
  have hclear := runsBetween_clearWorkTapes ([0, 1] : List (Fin 4)) (by decide)
    start ws (fun _ => 0) (fun _ => 0) (by intro i hi; simp [start, wordsCfgAt])
    (by intro i hi; rfl) (by intro i hi; exact Nat.zero_le _)
  have hclearTime :
      (([0, 1] : List (Fin 4)).map fun i => 0 + 2 + 3 * ((ws i).length + 1)).sum + 1 =
        3 * (ws 0).length + 3 * (ws 1).length + 11 := by simp; omega
  have hcleared : ({ start with
      workTapes := fun i => if i ∈ ([0, 1] : List (Fin 4)) then fun _ => none else start.workTapes i
      workTapePos := fun i => if i ∈ ([0, 1] : List (Fin 4)) then 0 else start.workTapePos i } :
        Cfg 4 Bool Unit input) = wordsCfgAt input pos (some ()) blank output := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      fin_cases i <;> simp [start, wordsCfgAt, blank]
  dsimp only at hclear
  rw [hcleared, hclearTime] at hclear
  have hFlag := (Encodings.headT (some true)).transformsWordsAt_projectWorkWord true
    rootFlagProjectionTapes input pos.val blank
    (by change blank 1 = []; simp [blank]) (by change blank 3 = []; simp [blank, hscratch])
  have hFlag' :
      TransformsWordsAt ((Encodings.headT (some true)).projectWorkWord true rootFlagProjectionTapes)
        input pos.val pos.val blank tagged []
        (4 * (ws 2).length + ((ws 2).take 1).length + 14)
        (2 * (ws 2).length + 2 * ((ws 2).take 1).length + 18 + (4 - 3)) := by
    have hsrc : blank (rootFlagProjectionTapes 1) = ws 2 := by
      change blank 2 = ws 2
      simp [blank]
    dsimp only at hFlag
    rw [hsrc, Encodings.headT_some_true_run] at hFlag
    exact hFlag
  have hTail := (Encodings.headT (some false)).transformsWordsAt_projectWorkWord true
    rootPayloadProjectionTapes input pos.val tagged
    (by change tagged 0 = []; simp [tagged, blank])
    (by change tagged 3 = []; simp [tagged, blank, hscratch])
  have hTail' :
      TransformsWordsAt
        ((Encodings.headT (some false)).projectWorkWord true rootPayloadProjectionTapes)
        input pos.val pos.val tagged done []
        (4 * (ws 2).length + (ws 2).tail.length + 14)
        (2 * (ws 2).length + 2 * (ws 2).tail.length + 18 + (4 - 3)) := by
    have hsrc : tagged (rootPayloadProjectionTapes 1) = ws 2 := by
      change tagged 2 = ws 2
      simp [tagged, blank]
    dsimp only at hTail
    rw [hsrc, Encodings.headT_some_false_run] at hTail
    have he : Function.update tagged (rootPayloadProjectionTapes 0) (ws 2).tail = done := by
      change Function.update tagged 0 (ws 2).tail = done
      funext i
      fin_cases i <;> simp [done, installedLayerReplyWords, tagged, blank]
    rw [he] at hTail
    exact hTail
  have hfull := hclear.seq
    ((runsBetween_of_wordsAt output hFlag').seq (runsBetween_of_wordsAt output hTail'))
  exact RunsBetween.of_runFrom hfull.1

open MultiTapeTM in
private noncomputable def installLayerReplyAux {m : ℕ} (e : Fin 4 ↪ Fin m) :
    CountingAuxPDA m Bool Bool InstallLayerReplyState :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (installLayerReply.extendTapes e))

open MultiTapeTM in
/-- Install the optional reply without touching the stack, the input cursor or any unselected
tape. A present reply yields a true eligibility cell and stores just the reversed root word. -/
private theorem installLayerReplyAux_runBranch {m : ℕ} (e : Fin 4 ↪ Fin m)
    (pos : Fin (input.length + 2)) (ws : Fin 4 → List Bool)
    (output stack : List Bool) (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (answer : Option (List Bool)) (hreply : ws 2 = encOption encBits answer)
    (hscratch : ws 3 = []) :
    let machine := installLayerReplyAux e
    let start := embed e (wordsCfgAt input pos (some machine.q₀) ws output) cells heads
    let finish := embed e (wordsCfgAt input pos (none : Option InstallLayerReplyState)
      (installedLayerReplyWords ws) output) cells heads
    machine.HaltsWithin (installLayerReplyClock ws) ⟨start, stack⟩ ∧
      (∃! trace, trace.length ≤ installLayerReplyClock ws ∧
        machine.runBranch ⟨start, stack⟩ trace = some ⟨finish, stack⟩) ∧
      finish.workTapeSymbols (e 1) = (if answer.isSome then some true else none) ∧
      finish.workTapes (e 0) = tapeOfList (answer.getD []) := by
  intro machine start finish
  let clk := installLayerReplyClock ws
  let tm := installLayerReply.extendTapes e
  let before := wordsCfgAt input pos (some installLayerReply.q₀) ws output
  let after := wordsCfgAt input pos (none : Option InstallLayerReplyState)
    (installedLayerReplyWords ws) output
  have hm : machine.q₀ = installLayerReply.q₀ := by
    simp [machine, installLayerReplyAux, ofMultiTapeCTM, MultiTapeCTM.ofDeterministic,
      MultiTapeTM.extendTapes, MultiTapeTM.adapt]
  have hrun : tm.runFrom start clk = finish := by
    change tm.runFrom
      (embed e (wordsCfgAt input pos (some machine.q₀) ws output) cells heads) clk = _
    rw [hm]
    change tm.runFrom (embed e before cells heads) clk = embed e after cells heads
    rw [← embedHom_apply installLayerReply, runFrom_map, embedHom_apply]
    exact congrArg (fun c => embed e c cells heads)
      (runsBetween_installLayerReply pos ws output hscratch).1
  have hh : (tm.runFrom start clk).Halted := by rw [hrun]; rfl
  have hc := (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic tm) clk start stack).mpr
    ((MultiTapeCTM.haltsWithin_ofDeterministic_iff tm clk start).mpr hh)
  have hb := existsUnique_runBranch_ofDeterministic tm
    (⟨start, stack⟩ : AuxPDA.Cfg m Bool Bool _ input) clk hh
  rw [hrun] at hb
  refine ⟨hc, hb, ?_, ?_⟩
  · change (embed e after cells heads).workTapeSymbols (e 1) = _
    rw [embed_workTapeSymbols_embed]
    change tapeOfList (installedLayerReplyWords ws 1) 0 = _
    cases answer <;> simp [installedLayerReplyWords, hreply, tapeOfList_zero, encBits_apply]
  · change (embed e after cells heads).workTapes (e 0) = _
    rw [embed_workTapes_embed]
    change tapeOfList (installedLayerReplyWords ws 0) = _
    cases answer <;> simp [installedLayerReplyWords, hreply, encBits_apply]

open MultiTapeTM in
private noncomputable def clearReplayReplyAux {m : ℕ} (answerTape prefixTape : Fin m) :=
  ofMultiTapeCTM (StackSym := Bool)
    (MultiTapeCTM.ofDeterministic (clearWorkTapes Bool [answerTape, prefixTape]))

open MultiTapeTM in
private theorem clearReplayReplyAux_runBranch {m : ℕ} {S : Type}
    (reply prefixTape : Fin m) (hne : reply ≠ prefixTape)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (answer pre : List Bool)
    (hr : cfg.tapes.workTapes reply = tapeOfList answer)
    (hp : cfg.tapes.workTapes prefixTape = fun z => tapeOfList pre (z - 1))
    (hrPos : cfg.tapes.workTapePos reply = 0) (hpPos : cfg.tapes.workTapePos prefixTape = 1) :
    let clock := replayReplyClearClock answer pre
    let clear := clearReplayReplyAux reply prefixTape
    let entry := Sequential.start clear cfg
    let finish := ⟨(clearedReplayReply reply prefixTape cfg.tapes).withState none, cfg.stack⟩
    clear.HaltsWithin clock entry ∧ ∃! trace, clear.runBranch entry trace = some finish := by
  intro clock clear entry finish
  let tm := clearWorkTapes Bool [reply, prefixTape]
  have hruns := runsBetween_clearReplayReply reply prefixTape hne
    (cfg.tapes.withState (none : Option Unit)) answer pre hr hp hrPos hpPos
  have hrun : tm.runFrom entry.tapes clock = finish.tapes := hruns.1
  have hh : (tm.runFrom entry.tapes clock).Halted := by rw [hrun]; rfl
  have hc := (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic tm)
    clock entry.tapes entry.stack).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff tm _ _).mpr hh)
  obtain ⟨trace, ⟨_, htrace⟩, _⟩ := existsUnique_runBranch_ofDeterministic tm entry clock hh
  rw [hrun] at htrace
  have hdet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool) tm
  exact ⟨hc, trace, htrace, fun other ho =>
    runBranch_unique_of_actions_length_le_one clear hdet ho htrace rfl rfl⟩

private noncomputable def prepareLayerReply {m : ℕ} (e : Fin 4 ↪ Fin m) (prefixTape : Fin m) :=
  (installLayerReplyAux e).seq (clearReplayReplyAux (e 2) prefixTape)

open MultiTapeTM in
/-- Copy the eligibility flag and root from the buffer, then return the callback's scratch
tapes to their entry contents and head positions. -/
private theorem prepareLayerReply_runBranch {m : ℕ} (e : Fin 4 ↪ Fin m)
    (prefixTape : Fin m) (pre : List Bool) (hsep : prefixTape ∉ Set.range e)
    (pos : Fin (input.length + 2)) (ws : Fin 4 → List Bool)
    (output stack : List Bool) (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hpre : cells prefixTape = fun z => tapeOfList pre (z - 1))
    (hprePos : heads prefixTape = 1)
    (answer : Option (List Bool)) (hreply : ws 2 = encOption encBits answer)
    (hscratch : ws 3 = []) :
    let machine := prepareLayerReply e prefixTape
    let raw := embed e (wordsCfgAt input pos (some ()) ws output) cells heads
    let installed := embed e (wordsCfgAt input pos (none : Option InstallLayerReplyState)
      (installedLayerReplyWords ws) output) cells heads
    let entry := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let finish := ⟨(clearedReplayReply (e 2) prefixTape installed).withState none, stack⟩
    let clock := installLayerReplyClock ws + replayReplyClearClock (ws 2) pre
    machine.HaltsWithin clock entry ∧
      (∃! trace, machine.runBranch entry trace = some finish) ∧
      finish.tapes.workTapeSymbols (e 1) = (if answer.isSome then some true else none) := by
  intro machine raw installed entry finish clock
  let install := installLayerReplyAux e
  let scrub := clearReplayReplyAux (e 2) prefixTape
  let start : AuxPDA.Cfg m Bool Bool _ input := ⟨raw.withState (some install.q₀), stack⟩
  let middle : AuxPDA.Cfg m Bool Bool _ input := ⟨installed, stack⟩
  obtain ⟨hc, ⟨before, ⟨_, hb⟩, _⟩, hflag, _⟩ := installLayerReplyAux_runBranch
    e pos ws output stack cells heads answer hreply hscratch
  have hb' : install.runBranch start before = some middle := hb
  have hh : middle.Halted := rfl
  have hdet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool)
    (installLayerReply.extendTapes e)
  have hne : e 2 ≠ prefixTape := fun he => hsep ⟨2, he⟩
  obtain ⟨hclear, ⟨after, ha, _⟩⟩ := clearReplayReplyAux_runBranch (e 2) prefixTape hne
    middle (ws 2) pre
    (by
      change installed.workTapes (e 2) = _
      rw [embed_workTapes_embed]
      change tapeOfList (installedLayerReplyWords ws 2) = _
      simp [installedLayerReplyWords])
    (by
      change installed.workTapes prefixTape = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hsep]
      exact hpre)
    (by
      change installed.workTapePos (e 2) = _
      rw [embed_workTapePos_embed]
      rfl)
    (by
      change installed.workTapePos prefixTape = _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hsep]
      exact hprePos)
  have he : entry = Sequential.left scrub start := by
    simp only [entry, machine, start, install, scrub, prepareLayerReply, Sequential.start,
      Sequential.left, seq_q₀, Cfg.mapState, Cfg.withState, Option.elim_some]
  rw [he]
  have hrun := Sequential.runBranch_append install scrub hb' hh ha
  have hfull : machine.runBranch (Sequential.left scrub start) (before ++ after) =
      some finish := hrun
  refine ⟨?_, ⟨before ++ after, hfull, ?_⟩, ?_⟩
  · change install.HaltsWithin (installLayerReplyClock ws) start at hc
    apply Sequential.haltsWithin_left install scrub hc
    intro indices other ho halt
    have heq := runBranch_unique_of_actions_length_le_one install hdet ho hb' halt hh
    rw [heq, hb', Option.some.injEq] at ho
    rwa [← ho]
  · intro other hother
    exact runBranch_unique_of_actions_length_le_one _ (seq_actions_length_le_one _ _ hdet
      (ofDeterministic_actions_length_le_one _)) hother hfull rfl rfl
  · have hne' : e 1 ≠ prefixTape := fun he => hsep ⟨1, he⟩
    have hi : e 1 ∉ [e 2, prefixTape] := by
      simp [e.injective.ne (by decide : (1 : Fin 4) ≠ 2), hne']
    change (if e 1 ∈ [e 2, prefixTape] then fun _ => none else installed.workTapes (e 1))
      (installed.workTapePos (e 1)) = _
    rw [ite_eq_right hi]
    exact hflag

private noncomputable def installAndChooseLayerGate {m : ℕ} {Phase : Bool → Type}
    (e : Fin 4 ↪ Fin m) (prefixTape : Fin m)
    (phase : (choose : Bool) → CountingAuxPDA m Bool Bool (Phase choose)) :=
  (prepareLayerReply e prefixTape).seq (layerGateVisit (e 1) phase)

open MultiTapeTM in
/-- The cursor reply is installed before an occurrence can select a phase. The installation
is a fixed deterministic prefix, and only a present reply enables the replay phase. -/
private theorem installAndChooseLayerGate_correct {m : ℕ} {Phase : Bool → Type}
    (e : Fin 4 ↪ Fin m) (prefixTape : Fin m)
    (pre : List Bool) (hsep : prefixTape ∉ Set.range e)
    (phase : (choose : Bool) → CountingAuxPDA m Bool Bool (Phase choose))
    (pos : Fin (input.length + 2)) (ws : Fin 4 → List Bool)
    (output stack : List Bool) (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hpre : cells prefixTape = fun z => tapeOfList pre (z - 1))
    (hprePos : heads prefixTape = 1)
    (answer : Option (List Bool)) (hreply : ws 2 = encOption encBits answer)
    (hscratch : ws 3 = []) (phaseClock : ℕ) :
    let install := prepareLayerReply e prefixTape
    let select := layerGateVisit (e 1) phase
    let raw := embed e (wordsCfgAt input pos (some ()) ws output) cells heads
    let entry := Sequential.start install (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let installed := embed e (wordsCfgAt input pos (none : Option InstallLayerReplyState)
      (installedLayerReplyWords ws) output) cells heads
    let middle := ⟨(clearedReplayReply (e 2) prefixTape installed).withState
      (none : Option (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape])), stack⟩
    let cost := installLayerReplyClock ws + replayReplyClearClock (ws 2) pre
    let machine := installAndChooseLayerGate e prefixTape phase
    let start := Sequential.left select entry
    ∃ beforeTrace,
      ((phase false).HaltsWithin phaseClock (Dispatch.start phase false middle) →
        (answer.isSome = true → (phase true).HaltsWithin phaseClock
          (Dispatch.start phase true middle)) →
        machine.HaltsWithin (cost + (phaseClock + 1)) start) ∧
      (∀ trace (final : AuxPDA.Cfg m Bool Bool (Option (Σ choose, Phase choose)) input),
        final.Halted →
        (machine.runBranch start trace = some (Sequential.right final) ↔
          ∃ (take : Bool) (rest : List ℕ) (out : AuxPDA.Cfg m Bool Bool (Phase take) input),
            (take = true → answer.isSome = true) ∧
            trace = beforeTrace ++ ((if take then 1 else 0) :: rest) ∧
            (phase take).runBranch (Dispatch.start phase take middle) rest = some out ∧
            Dispatch.embed take out = final)) ∧
      ∀ {r q : ℕ}, (∀ i, |entry.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ take, (take = true → answer.isSome = true) →
          ∀ trace out, (phase take).runBranch (Dispatch.start phase take middle) trace =
            some out → ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (r + cost) q : ℕ) := by
  intro install select raw entry installed middle cost machine start
  obtain ⟨hc, ⟨beforeTrace, hrun, _⟩, hflag⟩ :=
    prepareLayerReply_runBranch e prefixTape pre hsep pos ws output stack cells heads
      hpre hprePos answer hreply hscratch
  have hdet : ∀ c : AuxPDA.Cfg m Bool Bool _ input, (install.actions c).length ≤ 1 :=
    seq_actions_length_le_one _ _
      (ofDeterministic_actions_length_le_one (installLayerReply.extendTapes e))
      (ofDeterministic_actions_length_le_one (clearWorkTapes Bool [e 2, prefixTape]))
  have hmid : middle.Halted := rfl
  change install.runBranch entry beforeTrace = some middle at hrun
  have hlen := hc.length_le hrun
  have hflag' : middle.tapes.workTapeSymbols (e 1) = some true ↔ answer.isSome = true := by
    change (clearedReplayReply (e 2) prefixTape installed).workTapeSymbols (e 1) =
      (if answer.isSome then some true else none) at hflag
    change (clearedReplayReply (e 2) prefixTape installed).workTapeSymbols (e 1) = some true ↔ _
    rw [hflag]
    cases answer <;> simp
  refine ⟨beforeTrace, ?_, ?_, ?_⟩
  · intro hskip hreplay
    have hselect : select.HaltsWithin (phaseClock + 1) (Sequential.start select middle) :=
      layerGateVisit_haltsWithin (e 1) phase middle phaseClock hskip
        (fun hf => hreplay (hflag'.mp hf))
    apply Sequential.haltsWithin_left install select hc
    intro indices other hr hh
    have he := runBranch_unique_of_actions_length_le_one install hdet hr hrun hh hmid
    subst indices
    have he := Option.some.inj (hr.symm.trans hrun)
    subst other
    exact hselect
  · intro trace final hf
    change (install.seq select).runBranch (Sequential.left select entry) trace =
      some (Sequential.right final) ↔ _
    rw [Sequential.runBranch_eq_some_iff_after_deterministic_first install select hdet
      hrun hmid final hf trace]
    constructor
    · rintro ⟨after, rfl, hs⟩
      cases after with
      | nil =>
        have he : Sequential.start select middle = final := Option.some.inj hs
        subst final
        contradiction
      | cons index rest =>
        obtain ⟨take, tail, out, ht, he, hr, rfl⟩ :=
          (layerGateVisit_runBranch_cons_iff (e 1) phase middle (index :: rest)
            (List.cons_ne_nil _ _) final).mp hs
        exact ⟨take, tail, out, fun h => hflag'.mp (ht h),
          congrArg (beforeTrace ++ ·) he, hr, rfl⟩
    · rintro ⟨take, rest, out, ht, rfl, hr, rfl⟩
      refine ⟨_, rfl, (layerGateVisit_runBranch_cons_iff (e 1) phase middle _
        (List.cons_ne_nil _ _) _).mpr ?_⟩
      exact ⟨take, rest, out, fun h => hflag'.mpr (ht h), rfl, hr, rfl⟩
  · intro r q hr hphase trace final htrace
    apply Sequential.runBranch_workTapePos install select entry
      (P := fun pos => ∀ i, |pos i| ≤ (max (r + cost) q : ℕ)) _ _ htrace
    · intro indices out h i
      exact (abs_workTapePos_le_of_length_le h hr (hc.length_le h) i).trans
        (Int.ofNat_le.mpr (le_max_left _ _))
    · intro indices other hother hhalt after out hafter i
      have he := runBranch_unique_of_actions_length_le_one install hdet hother hrun hhalt hmid
      rw [he, hrun, Option.some.injEq] at hother
      subst other
      cases after with
      | nil =>
        obtain rfl := Option.some.inj hafter
        exact (abs_workTapePos_le_of_length_le hrun hr hlen i).trans
          (Int.ofNat_le.mpr (le_max_left _ _))
      | cons index rest =>
        obtain ⟨take, tail, done, ht, _, hrunPhase, rfl⟩ :=
          (layerGateVisit_runBranch_cons_iff (e 1) phase middle (index :: rest)
            (List.cons_ne_nil _ _) out).mp hafter
        exact (hphase take (fun h => hflag'.mp (ht h)) tail done hrunPhase i).trans
          (Int.ofNat_le.mpr (le_max_right _ _))

open MultiTapeTM in
private noncomputable def queryAndChooseLayerGate {k m : ℕ} {Q : Type} {Phase : Bool → Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing : Fin 3 ↪ Fin m) (install : Fin 4 ↪ Fin m)
    (phase : (choose : Bool) → CountingAuxPDA m Bool Bool (Phase choose)) :=
  (frameReplayQuery tm query framing).seq
    (installAndChooseLayerGate install (query (Fin.last (k + 1))) phase)

open MultiTapeTM in
/-- Running the cursor query from the retained registers prefixes the same deterministic
trace to every visit. The only available steps after it are the certified skip and replay
steps for the queried gate. -/
private theorem queryAndChooseLayerGate_correct {k m : ℕ} {Q : Type} {Phase : Bool → Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (query : Fin (k + 1 + 1) ↪ Fin m)
    (framing : Fin 3 ↪ Fin m) (e : Fin 4 ↪ Fin m)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (hsource : e 2 = query (Fin.last k).castSucc)
    (hdisjoint : ∀ i : Fin 4, i ≠ 2 → e i ∉ Set.range query ∧ e i ∉ Set.range framing)
    (phase : (choose : Bool) → CountingAuxPDA m Bool Bool (Phase choose))
    (registers : LayerScanRegisters) (answer : Option (List Bool)) (clock space phaseClock : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRegisters registers)
      (encOption encBits answer) clock space)
    (ws : Fin 4 → List Bool) (hanswer : ws 2 = encOption encBits answer) (hscratch : ws 3 = [])
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), cells (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0)
    (hcells : ∀ i : Fin 4, i ≠ 2 → cells (e i) = tapeOfList (ws i))
    (hheads : ∀ i : Fin 4, i ≠ 2 → heads (e i) = 0) :
    let word := encLayerScanRegisters registers
    let pre := frame word
    let raw := embed framing
      ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]) cells heads
    let prefixTape := query (Fin.last (k + 1))
    let middle := ⟨embed e (wordsCfgAt input 0
      (none : Option (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]))
      (Function.update (installedLayerReplyWords ws) 2 []) []) raw.workTapes raw.workTapePos, stack⟩
    let cost := installLayerReplyClock ws + replayReplyClearClock (ws 2) pre
    let machine := queryAndChooseLayerGate tm query framing e phase
    let start := Sequential.start machine (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    let queryRadius (r : ℕ) := max (r + (6 * word.length + 15))
      (max 1 r + (space + (m - (k + 1 + 1))))
    ∃ beforeTrace,
      ((phase false).HaltsWithin phaseClock (Dispatch.start phase false middle) →
        (answer.isSome = true → (phase true).HaltsWithin phaseClock
          (Dispatch.start phase true middle)) →
        machine.HaltsWithin
          ((6 * word.length + 15 + clock) + (cost + (phaseClock + 1))) start) ∧
      (∀ trace (final : AuxPDA.Cfg m Bool Bool (Option (Σ choose, Phase choose)) input),
        final.Halted →
        (machine.runBranch start trace = some (Sequential.right (Sequential.right final)) ↔
          ∃ (take : Bool) (rest : List ℕ) (out : AuxPDA.Cfg m Bool Bool (Phase take) input),
            (take = true → answer.isSome = true) ∧
            trace = beforeTrace ++ ((if take then 1 else 0) :: rest) ∧
            (phase take).runBranch (Dispatch.start phase take middle) rest = some out ∧
            Dispatch.embed take out = final)) ∧
      ∀ {r q : ℕ}, (∀ i, |raw.workTapePos i| ≤ (r : ℤ)) →
        (∀ take, (take = true → answer.isSome = true) →
          ∀ trace out, (phase take).runBranch (Dispatch.start phase take middle) trace =
            some out → ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤ (max (queryRadius r + cost) q : ℕ) := by
  intro word pre raw prefixTape middle cost machine start queryRadius
  let packed := embed framing
    ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) cells heads
  let result := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
    (Function.update (fun _ => []) (Fin.last k) (encOption encBits answer)) [])
  let buffered := embed query result packed.workTapes packed.workTapePos
  let choose := installAndChooseLayerGate e prefixTape phase
  let read := frameReplayQuery tm query framing
  obtain ⟨hclock, hdone, ⟨queryTrace, hrun, _⟩, hspan⟩ :=
    frameReplayQuery_runBranch tm query framing hshared hsep word (encOption encBits answer)
      clock space hquery cells heads stack hblank hhead
  let readDone := Sequential.right
    (First := MarkWorkState ⊕ ((Unit × Option Bool × Bool ⊕ RewindState) ⊕ RewindWorkState) ⊕
      MarkWorkState) (⟨buffered, stack⟩ : AuxPDA.Cfg m Bool Bool _ input)
  let install := prepareLayerReply e prefixTape
  let selector := layerGateVisit (e 1) phase
  let ready := wordsCfgAt input 0 (some install.q₀) ws []
  have hcells' (i : Fin 4) : buffered.workTapes (e i) = ready.workTapes i := by
    change _ = tapeOfList (ws i)
    by_cases hi : i = 2
    · subst i
      rw [hsource, embed_workTapes_embed, InputPrefix.config_workTapes]
      simp [hanswer, wordsCfg]
    · rw [embed_workTapes_of_notMem_range _ _ _ _ (hdisjoint i hi).1,
        embed_workTapes_of_notMem_range _ _ _ _ (hdisjoint i hi).2]
      exact hcells i hi
  have hheads' (i : Fin 4) : buffered.workTapePos (e i) = ready.workTapePos i := by
    change _ = 0
    by_cases hi : i = 2
    · subst i
      rw [hsource, embed_workTapePos_embed, InputPrefix.config_workTapePos]
      rfl
    · rw [embed_workTapePos_of_notMem_range _ _ _ _ (hdisjoint i hi).1,
        embed_workTapePos_of_notMem_range _ _ _ _ (hdisjoint i hi).2]
      exact hheads i hi
  have hdata : embed e ready buffered.workTapes buffered.workTapePos =
      buffered.withState (some install.q₀) := by
    rw [embed_eq_of_forall_embed e _ hcells' hheads']
    have he := InputPrefix.config_wordsCfg (input := input) pre (frame_ne_nil word)
      (none : Option Q) (Function.update (fun _ => []) (Fin.last k) (encOption encBits answer)) []
    refine Cfg.ext rfl ?_ rfl rfl ?_
    · exact (congrArg Cfg.inputPos he).symm
    · exact (congrArg Cfg.output he).symm
  have hentry : Sequential.left selector
      (⟨embed e ready buffered.workTapes buffered.workTapePos, stack⟩ :
        AuxPDA.Cfg m Bool Bool _ input) = Sequential.start choose readDone := by
    rw [hdata]
    simp only [choose, selector, install, readDone, installAndChooseLayerGate, Sequential.left,
      Sequential.start, Sequential.right, seq_q₀, Cfg.withState, Cfg.mapState, Option.elim_some]
  have hpreSep : prefixTape ∉ Set.range e := by
    rintro ⟨i, hi⟩
    by_cases he : i = 2
    · subst i
      exact Fin.castSucc_ne_last _ (query.injective (hsource.symm.trans hi))
    · exact (hdisjoint i he).1 ⟨_, hi.symm⟩
  have hnormalized := InputPrefix.config_wordsCfg (input := input) pre (frame_ne_nil word)
    (none : Option Q) (Function.update (fun _ => []) (Fin.last k) (encOption encBits answer)) []
  have hpre : buffered.workTapes prefixTape = fun z => tapeOfList pre (z - 1) := by
    change buffered.workTapes (query (Fin.last (k + 1))) = _
    rw [embed_workTapes_embed]
    dsimp only [result]
    simp only [hnormalized, Fin.lastCases_last]
  have hprePos : buffered.workTapePos prefixTape = 1 := by
    change buffered.workTapePos (query (Fin.last (k + 1))) = _
    rw [embed_workTapePos_embed]
    dsimp only [result]
    simp only [hnormalized, Fin.lastCases_last]
  have hrestored : (clearedReplayReply (e 2) prefixTape buffered).withState (some ()) = raw := by
    rw [hsource]
    exact clearedFramedQuery_eq (Q := Q) query framing hshared hsep word (encOption encBits answer)
      cells heads hblank hhead
  have hmiddle :
      (⟨(clearedReplayReply (e 2) prefixTape (embed e (wordsCfgAt input 0
        (none : Option InstallLayerReplyState) (installedLayerReplyWords ws) [])
        buffered.workTapes buffered.workTapePos)).withState none, stack⟩ : AuxPDA.Cfg _ Bool Bool
          (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]) input) = middle := by
    unfold middle
    congr 1
    rw [clearedReplayReply_embedWords _ _ _ hpreSep]
    rw [← hrestored]
    rfl
  obtain ⟨installTrace, hchoose, hselect, hchooseSpace⟩ :=
    installAndChooseLayerGate_correct e prefixTape pre hpreSep phase 0 ws [] stack
      buffered.workTapes buffered.workTapePos hpre hprePos answer hanswer hscratch phaseClock
  rw [hmiddle] at hselect hchooseSpace
  have hstart : start = Sequential.left choose (Sequential.start read
      (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)) := by
    simp only [start, machine, read, choose, queryAndChooseLayerGate, Sequential.start,
      Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState, Option.elim_some]
  rw [hstart]
  have hdet := frameReplayQuery_actions_length_le_one (input := input) tm query framing
  refine ⟨queryTrace ++ installTrace, ?_, ?_, ?_⟩
  · intro hskip hreplay
    have hbound := hchoose (hmiddle ▸ hskip) (hmiddle ▸ hreplay)
    change choose.HaltsWithin _ (Sequential.left selector
      (⟨embed e ready buffered.workTapes buffered.workTapePos, stack⟩ :
        AuxPDA.Cfg m Bool Bool _ input)) at hbound
    rw [hentry] at hbound
    apply Sequential.haltsWithin_left read choose hclock
    intro indices other hother hhalt
    have he := runBranch_unique_of_actions_length_le_one read hdet hother hrun hhalt hdone
    rw [he, hrun, Option.some.injEq] at hother
    rw [← hother]
    exact hbound
  · intro trace final hf
    change (read.seq choose).runBranch (Sequential.left choose (Sequential.start read
      (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input))) trace =
      some (Sequential.right (Sequential.right final)) ↔ _
    have hfinal : (Sequential.right
        (First := InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]) final).Halted :=
      Option.map_eq_none_iff.mpr hf
    rw [Sequential.runBranch_eq_some_iff_after_deterministic_first read choose hdet
      hrun hdone _ hfinal]
    constructor
    · rintro ⟨after, rfl, hafter⟩
      have hr := (hselect after final hf).mp (hentry.symm ▸ hafter)
      obtain ⟨take, rest, out, ht, rfl, hp, he⟩ := hr
      exact ⟨take, rest, out, ht, List.append_assoc _ _ _ |>.symm, hp, he⟩
    · rintro ⟨take, rest, out, ht, rfl, hp, he⟩
      refine ⟨installTrace ++ ((if take then 1 else 0) :: rest), List.append_assoc _ _ _, ?_⟩
      have hr := (hselect _ final hf).mpr ⟨take, rest, out, ht, rfl, hp, he⟩
      exact hentry ▸ hr
  · intro r q hraw hphase trace out htrace
    have hread := hspan hraw
    apply Sequential.runBranch_workTapePos read choose
      (Sequential.start read (⟨raw, stack⟩ : AuxPDA.Cfg m Bool Bool Unit input))
      (P := fun pos => ∀ i, |pos i| ≤ (max (queryRadius r + cost) q : ℕ))
      _ _ htrace
    · intro indices other hother i
      exact (hread indices other hother i).trans (Int.ofNat_le.mpr
        ((Nat.le_add_right _ _).trans (le_max_left _ _)))
    · intro indices other hother hhalt after final hafter
      have he := runBranch_unique_of_actions_length_le_one read hdet hother hrun hhalt hdone
      rw [he, hrun, Option.some.injEq] at hother
      subst other
      change choose.runBranch (Sequential.start choose readDone) after = some final at hafter
      rw [← hentry] at hafter
      have hready (i : Fin m) :
          |(embed e ready buffered.workTapes buffered.workTapePos).workTapePos i| ≤
            (queryRadius r : ℤ) := by
        rw [hdata]
        exact hread queryTrace readDone hrun i
      exact hchooseSpace hready hphase after final hafter

/-- The layer reserves an eligibility cell and installation scratch after the replay tapes.
The buffered query's answer supplies the flag and the root word. -/
private def layerGateInstallLayout {core capacity : ℕ} (root : Fin core) :
    Fin 4 ↪ Fin (core + 2 + 4 + capacity) :=
  ⟨![⟨root.val, by have := root.isLt; omega⟩, ⟨core, by omega⟩,
    ⟨core + 5, by omega⟩, ⟨core + 1, by omega⟩], by
    intro i j he
    have hv := congrArg Fin.val he
    have h0 : root.val ≠ core := Nat.ne_of_lt root.isLt
    have h1 : root.val ≠ core + 1 := by have := root.isLt; omega
    have h5 : root.val ≠ core + 5 := by have := root.isLt; omega
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (by simp [h0, h1, h5, h0.symm, h1.symm, h5.symm] at hv)⟩

private abbrev layerMachineState {q : ℕ} {S : Type} (_ : CountingAuxPDA q Bool Bool S) :=
  S

private def layerScanPhase {q : ℕ} {Skip Visit : Type}
    (skip : CountingAuxPDA q Bool Bool Skip) (visit : CountingAuxPDA q Bool Bool Visit) :
    (take : Bool) → CountingAuxPDA q Bool Bool (if take then Visit else Skip)
  | false => skip
  | true => visit

open MultiTapeTM in
/-- A native layer step reads the current cursor, prepares the reply, and selects a skip
or a fresh root replay followed by conditional tallying. All callbacks share the scratch bank. -/
private noncomputable def nativeLayerScanGate
    {core capacity kc ks kz kr : ℕ} {Qc Qs Qz Qr Replay : Type}
    (replay : CountingAuxPDA core Bool Bool Replay) (layout : ReplayVisitLayout core)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity) (hz : kz ≤ capacity) (hr : kr ≤ capacity) :
    Σ State : Type, CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool State :=
  let kept : Fin core ↪ Fin (core + 2) := Fin.castLEEmb (by omega)
  let reset := resetNativeLayerReplayWeight resetTM hz (kept layout.weight)
  let visit := reset.seq (replayAndRecordNativeLayerSlot replay kept layout.gate.status
    layout.weight recordTM hr)
  let skip := skipNativeLayerSlot (base := core + 2) skipTM hs
  let machine := queryAndChooseLayerGate
    (Phase := fun take => if take then layerMachineState visit else layerMachineState skip)
    cursorTM (layerQueryLayout (core + 2) capacity kc hc)
    (layerFrameLayout (core + 2) capacity) (layerGateInstallLayout layout.gate.frame)
    (@layerScanPhase _ (layerMachineState skip) (layerMachineState visit) skip visit)
  ⟨_, machine⟩

private def layerScanFlag {core : ℕ} : Fin (core + 2) :=
  ⟨core, by omega⟩

private def nativeLayerScanGuard {m : ℕ} (status more : Fin m) (_ : Option Bool)
    (work : Fin m → Option Bool) (_ : Option Bool) : Bool :=
  (work status == some true) && (work more == some true)

private theorem nativeLayerScanGuard_test {m : ℕ} {S : Type} (status more : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) :
    Loop.test (nativeLayerScanGuard status more) cfg = true ↔
      cfg.tapes.workTapeSymbols status = some true ∧
        cfg.tapes.workTapeSymbols more = some true := by
  simp [Loop.test, nativeLayerScanGuard]

open MultiTapeTM in
/-- Refresh the numeric cursor's guard only after a successful gate step. A failed replay
closes the guard through its status, independently of the cursor. -/
private noncomputable def nativeLayerScanBody {core capacity km : ℕ} {GateStep Qm : Type}
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep) (status : Fin core)
    (moreTM : MultiTapeTM (km + 1) Bool Qm) (hm : km ≤ capacity) :=
  let lift : Fin core ↪ Fin (core + 2 + 4 + capacity) := Fin.castLEEmb (by omega)
  finishLayerStepIfSuccessful gate (lift status)
    (writeNativeLayerMore moreTM hm (layerScanFlag (core := core)))

open MultiTapeTM in
/-- The repeated scan visits indexed slots until the cursor reaches the gate count or a
replay rejects. The caller prepares the initial scan register and its guard bit. -/
private noncomputable def runNativeLayerScan {core capacity km : ℕ} {GateStep Qm : Type}
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep) (status : Fin core)
    (moreTM : MultiTapeTM (km + 1) Bool Qm) (hm : km ≤ capacity) :=
  let lift : Fin core ↪ Fin (core + 2 + 4 + capacity) := Fin.castLEEmb (by omega)
  let more := layerRegisterStoreLayout (core + 2) capacity (layerScanFlag (core := core)).castSucc 0
  (nativeLayerScanBody gate status moreTM hm).repeatWhile (nativeLayerScanGuard (lift status) more)

open MultiTapeTM in
/-- Assemble the cursor, skip, reset, record, and guard callbacks into the repeated scan. -/
private noncomputable def nativeLayerScan {core capacity kc ks kz kr km : ℕ}
    {Replay Qc Qs Qz Qr Qm : Type}
    (replay : CountingAuxPDA core Bool Bool Replay) (layout : ReplayVisitLayout core)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
    (moreTM : MultiTapeTM (km + 1) Bool Qm)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity) (hz : kz ≤ capacity) (hr : kr ≤ capacity)
    (hm : km ≤ capacity) :
    Σ State : Type, CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool State :=
  let gate := nativeLayerScanGate replay layout cursorTM skipTM resetTM recordTM hc hs hz hr
  let scan := runNativeLayerScan gate.2 layout.gate.status moreTM hm
  ⟨_, scan⟩

open MultiTapeTM in
private theorem nativeLayerScan_finite {core capacity kc ks kz kr km : ℕ}
    {Replay Qc Qs Qz Qr Qm : Type}
    [Finite Replay] [Finite Qc] [Finite Qs] [Finite Qz] [Finite Qr] [Finite Qm]
    (replay : CountingAuxPDA core Bool Bool Replay) (layout : ReplayVisitLayout core)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
    (moreTM : MultiTapeTM (km + 1) Bool Qm)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity) (hz : kz ≤ capacity) (hr : kr ≤ capacity)
    (hm : km ≤ capacity) :
    Finite
      (nativeLayerScan replay layout cursorTM skipTM resetTM recordTM moreTM hc hs hz hr hm).1 := by
  let finiteOption {A : Type} (h : Finite A) : Finite (Option A) := by
    let := h
    infer_instance
  change Finite (Option (_ ⊕ Option (Σ b : Bool, LayerContinuationState _ b)))
  dsimp only [nativeLayerScanGate, layerMachineState]
  simp only [ite_true]
  repeat' first
    | exact inferInstance
    | apply finiteOption
    | refine @Finite.instSum _ _ ?_ ?_
    | refine @Finite.instSigma Bool _ inferInstance ?_
      intro b
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, LayerContinuationState]

open MultiTapeTM in
/-- The reply installer shares only its root destination with the replay machine.
Consequently its installed root can start a replay with the same seed and other registers. -/
private theorem installedLayerReply_ready {m : ℕ}
    (e : Fin 4 ↪ Fin m) (replay : Fin k ↪ Fin m) (layout : ReplayVisitLayout k)
    (hroot : replay layout.gate.frame = e 0)
    (hprivate : ∀ i, i ≠ layout.gate.frame → replay i ∉ Set.range e)
    (pos : Fin (input.length + 2)) (ws : Fin 4 → List Bool) (output : List Bool)
    (cells : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (root : Fin N) (weight : ReplayWeightState) (hreply : ws 2 = true :: (finWord root).reverse) :
    let before := embed e (wordsCfgAt input pos (some ()) ws output) cells heads
    let after := embed e (wordsCfgAt input pos (some ()) (installedLayerReplyWords ws) output)
      cells heads
    let old : AuxPDA.Cfg k Bool Bool Unit input := ⟨viewCfg replay before, []⟩
    let new : AuxPDA.Cfg k Bool Bool Unit input := ⟨viewCfg replay after, []⟩
    ReplayVisitReady layout old ([] : List (Fin N)) weight →
      ReplayVisitReady layout new ([] : List (Fin N)) weight ∧
        new.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse := by
  intro before after old new ready
  have hf : new.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse := by
    change after.workTapes (replay layout.gate.frame) = _
    rw [hroot]
    change (embed e (wordsCfgAt input pos (some ()) (installedLayerReplyWords ws) output)
      cells heads).workTapes (e 0) = _
    rw [embed_workTapes_embed]
    change tapeOfList (installedLayerReplyWords ws 0) = _
    simp [installedLayerReplyWords, hreply]
  have hpos : new.tapes.workTapePos = old.tapes.workTapePos := by
    funext i
    change after.workTapePos (replay i) = before.workTapePos (replay i)
    by_cases hi : i = layout.gate.frame
    · subst i
      rw [hroot]
      dsimp only [after, before]
      rw [embed_workTapePos_embed, embed_workTapePos_embed]
      rfl
    · dsimp only [after, before]
      rw [embed_workTapePos_of_notMem_range _ _ _ _ (hprivate i hi),
        embed_workTapePos_of_notMem_range _ _ _ _ (hprivate i hi)]
  have hother (i) (hi : i ≠ layout.gate.frame) :
      new.tapes.workTapes i = old.tapes.workTapes i := by
    change after.workTapes (replay i) = before.workTapes (replay i)
    dsimp only [after, before]
    rw [embed_workTapes_of_notMem_range _ _ _ _ (hprivate i hi),
      embed_workTapes_of_notMem_range _ _ _ _ (hprivate i hi)]
  exact ⟨ready.of_frame_replaced _ (by simp) rfl rfl rfl hpos hf hother, hf⟩

open MultiTapeTM in
private def replayWeightPreparationSteps (gate old : List Bool) : ℕ :=
  6 * gate.length + 15 + ((frame gate).length + 1 + ((frame gate).length + 2)) +
    (6 * (encPair encBits encBits (gate, old)).length + 15)

private def replayWeightInstallationSteps (gate old next : List Bool) : ℕ :=
  (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) + (3 * next.length + 10))

open MultiTapeTM in
private def replayWeightHeadBound (gate old next : List Bool) (querySpace : ℕ) : ℕ :=
  max (1 + replayWeightPreparationSteps gate old) (max 1 (frame gate).length + querySpace) +
    replayWeightInstallationSteps gate old next

open MultiTapeTM in
private def replayInspectionHeadBound (gate : List Bool) (kind : GateKind (List Bool))
    (radius querySpace : ℕ) : ℕ :=
  max (radius + (6 * gate.length + 15)) (max 1 radius + querySpace) +
    (30 * (encGateKind encBits kind).length + 80)

open MultiTapeTM in
/-- A normalized query reply leaves its stored prefix at cell one and its buffered answer
at cell zero. The remaining selected tapes hold the empty word. -/
private theorem replayQuery_scratchWord {m d : ℕ} {Q : Type}
    (e : Fin (d + 1 + 1) ↪ Fin m) (origins : Fin m → ℤ)
    (hp : origins (e (Fin.last (d + 1))) = 1)
    (hw : ∀ j : Fin (d + 1), origins (e j.castSucc) = 0)
    (pre answer : List Bool) (hne : pre ≠ [])
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (width : ℕ)
    (hpre : pre.length ≤ width) (hanswer : answer.length ≤ width)
    (j : Fin (d + 1 + 1)) :
    let words := Function.update (fun _ => []) (Fin.last d) answer
    let c := embed e (InputPrefix.config pre
      (wordsCfg (pre ++ input) (none : Option Q) words [])) tapes heads
    ReplayScratchWord (c.workTapes (e j)) (c.workTapePos (e j)) (origins (e j)) width := by
  dsimp only
  rw [embed_workTapes_embed, embed_workTapePos_embed, InputPrefix.config_wordsCfg pre hne]
  cases j using Fin.lastCases with
  | last =>
    rw [hp]
    change ReplayScratchWord (Fin.lastCases (fun z => tapeOfList pre (z - 1)) _
      (Fin.last (d + 1))) (Fin.lastCases (motive := fun _ => ℤ) 1 _
        (Fin.last (d + 1))) 1 width
    rw [Fin.lastCases_last, Fin.lastCases_last]
    exact replayScratchWord_atOrigin pre hpre
  | cast j =>
    rw [hw j]
    change ReplayScratchWord (Fin.lastCases (fun z => tapeOfList pre (z - 1))
      (fun i => tapeOfList (Function.update (fun _ => []) (Fin.last d) answer i)) j.castSucc)
      (Fin.lastCases (motive := fun _ => ℤ) 1 (fun _ => 0) j.castSucc) 0 width
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    by_cases hj : j = Fin.last d
    · rw [hj, Function.update_self]
      simpa only [sub_zero] using replayScratchWord_atOrigin (origin := 0) answer hanswer
    · rw [Function.update_of_ne hj, tapeOfList_nil]
      exact replayScratchWord_blank 0 width

open MultiTapeTM in
/-- The weight callback runs directly after popping a marked gate. It updates the live
accumulator, preserves the other retained registers, and leaves the inspection workspace
untouched. Its bound charges the stored query's visited cells and the short tape sweeps. -/
private theorem compiledReplayVisit_weight_part {kw ki ko count : ℕ} {Q : Type}
    (tm : MultiTapeTM (kw + 1) Bool Q) (g : Fin count) (pending : List (Fin count))
    (old next : ReplayWeightState) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input
      (encPair encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clock space)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayWeightQuery kw ki ko
    let registers := replayWeightInput kw ki ko
    let weight := advanceNativeReplayWeight tm query registers (replayWeightOutput kw ki ko)
    let pop := popGateRegister layout.gate.frame
    let start := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let pack := replayWeightPreparationSteps gate oldWord
    let store := replayWeightInstallationSteps gate oldWord newWord
    let scratchWidth := (frame (encPair encBits encBits (gate, oldWord))).length + newWord.length
    let popClock := 2 * count.size + 3
    let radius := replayWeightHeadBound gate oldWord newWord
      (space + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    pop.HaltsWithin popClock start ∧
      ∃ popTrace popped weightTrace after, pop.runBranch start popTrace = some popped ∧
        popped.Halted ∧
        weight.HaltsWithin (pack + clock + store) (Sequential.start weight popped) ∧
        weight.runBranch (Sequential.start weight popped) weightTrace = some after ∧ after.Halted ∧
        (∀ trace out, weight.runBranch (Sequential.start weight popped) trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
        ReplayLiveRegisters layout after pending next ∧
        ReplayScratchWithin layout after.tapes scratchWidth ∧
        after.tapes.workTapes layout.gate.frame = tapeOfList (finWord g) ∧
        ∀ i, i ∉ Set.range registers → i ∉ Set.range query →
          after.tapes.workTapes i = cfg.tapes.workTapes i ∧
          after.tapes.workTapePos i = cfg.tapes.workTapePos i := by
  intro layout query registers weight pop start gate oldWord newWord pack store scratchWidth
    popClock radius
  let copy := replayWeightOutput kw ki ko
  obtain ⟨marks, hmarks, hframe⟩ := ready.frame_word
  obtain ⟨hpopClock, ⟨popTrace, hpop, _⟩⟩ := popGateRegister_runBranch layout.gate.frame cfg
    g pending marks hmarks hstate ready.stack_eq hframe ready.frame_pos
  let popped : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool (Unit ⊕ RewindWorkState) input :=
    ⟨{ cfg.tapes.withState none with
        workTapes := Function.update cfg.tapes.workTapes layout.gate.frame (tapeOfList gate) },
      pendingGateBits pending⟩
  have hpopHalted : popped.Halted := rfl
  let tapes := popped.tapes.workTapes
  let heads := popped.tapes.workTapePos
  have hheads : ∀ i, |heads i| ≤ (1 : ℤ) :=
    fun i => compiledReplayLayout_ready_head_bound (c := cfg) ready i
  have hbackground (i : Fin (kw + 1)) :
      tapes (query i.castSucc) = (fun _ => none) ∧ heads (query i.castSucc) = 0 := by
    obtain ⟨hm, hz⟩ := (compiledReplayLayout_query_scratch kw ki ko).1 i
    have hne : query i.castSucc ≠ layout.gate.frame := by
      intro he
      exact layout.scratch_separate _ List.mem_cons_self (he ▸ hm)
    exact ⟨(Function.update_of_ne hne _ _).trans (ready.scratch_blank _ hm),
      (ready.scratch_pos _ hm).trans hz⟩
  have hprefixMem : registers 0 ∈ layout.scratch := by
    change replayWeightQuery kw ki ko (Fin.last (kw + 1)) ∈ layout.scratch
    simp [layout, compiledReplayLayout, replayWeightQuery]
    omega
  have hprefixPos : layout.origin (registers 0) = 1 := by
    change layout.origin (replayWeightQuery kw ki ko (Fin.last (kw + 1))) = 1
    simp [layout, compiledReplayLayout]
  have hscratchMem : registers 2 ∈ layout.scratch := by
    simp [layout, compiledReplayLayout, registers, replayWeightInput, replayRegister]
  have hscratchPos : layout.origin (registers 2) = 0 := by
    simp [layout, compiledReplayLayout, registers, replayWeightInput, replayRegister,
      replayWeightQuery, replayKindQuery, replayOrQuery, Fin.ext_iff]
    omega
  have hgate : registers 1 = layout.gate.frame := rfl
  have hretained (i) (hi : i ≠ layout.gate.frame) : tapes i = cfg.tapes.workTapes i :=
    Function.update_of_ne hi (tapeOfList gate) cfg.tapes.workTapes
  have hdata (j : Fin 4) :
      tapes (registers j) = tapeOfList (![[], gate, [], oldWord] j) ∧
      heads (registers j) = (![1, 0, 0, 0] : Fin 4 → ℤ) j := by
    have hp : registers 0 ≠ layout.gate.frame :=
      hgate ▸ registers.injective.ne (by decide : (0 : Fin 4) ≠ 1)
    have hs : registers 2 ≠ layout.gate.frame :=
      hgate ▸ registers.injective.ne (by decide : (2 : Fin 4) ≠ 1)
    have ha : registers 3 ≠ layout.gate.frame :=
      hgate ▸ registers.injective.ne (by decide : (3 : Fin 4) ≠ 1)
    fin_cases j
    · change tapes (registers 0) = tapeOfList [] ∧ heads (registers 0) = 1
      refine ⟨(hretained _ hp).trans ((ready.scratch_blank _ hprefixMem).trans
        tapeOfList_nil.symm), (ready.scratch_pos _ hprefixMem).trans hprefixPos⟩
    · change tapes (registers 1) = tapeOfList gate ∧ heads (registers 1) = 0
      rw [hgate]
      refine ⟨?_, ready.frame_pos⟩
      change Function.update cfg.tapes.workTapes layout.gate.frame (tapeOfList gate)
        layout.gate.frame = tapeOfList gate
      exact Function.update_self _ _ _
    · change tapes (registers 2) = tapeOfList [] ∧ heads (registers 2) = 0
      refine ⟨(hretained _ hs).trans ((ready.scratch_blank _ hscratchMem).trans
        tapeOfList_nil.symm), (ready.scratch_pos _ hscratchMem).trans hscratchPos⟩
    · change tapes (registers 3) = tapeOfList oldWord ∧ heads (registers 3) = 0
      exact ⟨(hretained _ ha).trans ready.weight_word, ready.weight_pos⟩
  let packed := packedPrefixQueryReady (input := input) registers gate oldWord tapes heads
  obtain ⟨fuel, hfuel, hqueryClock, hspace, queryTrace, hrun⟩ :=
    hquery query packed.workTapes packed.workTapePos popped.stack
  have hqueryLen := (hqueryClock.length_le hrun).trans hfuel
  obtain ⟨hwClock, ⟨weightTrace, ⟨after, hw, hh, hstack, hinput, houtput, htapes, hpos, hg, hp⟩, _⟩,
    hwork⟩ := advanceNativeReplayWeight_runBranch (input := input) tm query registers copy
      rfl (replayWeightQuery_separate kw ki ko) rfl rfl rfl gate oldWord newWord tapes heads
      (fun i => (hbackground i).1) (fun i => (hbackground i).2) popped.stack hrun
  let raw := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], gate, [], oldWord] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  have hraw :
      embed registers raw tapes heads = popped.tapes.withState raw.state := by
    have hw (j : Fin 4) : tapes (registers j) = raw.workTapes j := by
      rw [(hdata j).1]
      funext z
      fin_cases j <;> simp [raw, FreezeInput.atPos, tapesCfg]
    have hp (j : Fin 4) : heads (registers j) = raw.workTapePos j := (hdata j).2
    rw [embed_eq_of_forall_embed registers raw hw hp]
    exact Cfg.ext rfl ready.input_pos.symm rfl rfl ready.output_nil.symm
  have hwStart :
      Sequential.left (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (commitReplayWeight copy)))
        ⟨(embed registers raw tapes heads).withState
          (some (packedPrefixQuery tm query registers Bool).q₀), popped.stack⟩ =
        Sequential.start weight popped := by
    rw [hraw]
    simp only [weight, advanceNativeReplayWeight, Sequential.left, Sequential.start, seq_q₀,
      Cfg.withState, Cfg.mapState, Option.elim_some]
  rw [hwStart] at hw hwork hwClock
  have hwClock' : weight.HaltsWithin (pack + clock + store) (Sequential.start weight popped) :=
    hwClock.mono (by
      dsimp only [pack, store, replayWeightPreparationSteps, replayWeightInstallationSteps]
      omega)
  have hkeep (i) (hr : i ∉ Set.range registers) (hq : i ∉ Set.range query) :
      after.tapes.workTapes i = cfg.tapes.workTapes i ∧
        after.tapes.workTapePos i = cfg.tapes.workTapePos i := by
    have hnc : i ≠ copy 0 := fun he => hr ⟨3, he.symm⟩
    have hnf : i ≠ layout.gate.frame := fun he => hr ⟨1, he.symm⟩
    have hd := packedPrefixQueryReady_preserves (input := input)
      registers gate oldWord tapes heads hr
    constructor
    · rw [htapes, Function.update_of_ne hnc, embed_workTapes_of_notMem_range _ _ _ _ hq, hd.1]
      exact Function.update_of_ne hnf _ _
    · rw [hpos, Function.update_of_ne hnc, embed_workTapePos_of_notMem_range _ _ _ _ hq, hd.2]
      rfl
  have hstatusR : layout.gate.status ∉ Set.range registers := by
    rintro ⟨j, h⟩
    fin_cases j <;>
      simp [layout, compiledReplayLayout, registers, replayWeightInput, replayRegister,
        replayWeightQuery, Fin.ext_iff] at h
    omega
  have hstatusQ : layout.gate.status ∉ Set.range query := by
    rintro ⟨j, h⟩
    simp [layout, compiledReplayLayout, query, replayRegister, replayWeightQuery, Fin.ext_iff] at h
    omega
  have hbound (trace) (out) (hrun : weight.runBranch (Sequential.start weight popped) trace =
      some out) (i) :
      |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
    let q := max 1 (frame gate).length + (space + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    have hpacked := packedPrefixQueryReady_abs_workTapePos_le (input := input)
      registers gate oldWord tapes heads hheads
    let pre := frame (encPair encBits encBits (gate, oldWord))
    have hinit := prefixQuery_initial_abs_workTapePos_le (input := input)
      tm pre (frame_ne_nil _) query packed.workTapes packed.workTapePos hpacked
    have hpos' := hwork (r := 1) (q := q) hheads (fun js out hj j =>
      prefixQuery_abs_workTapePos_le_of_space tm query hqueryClock hspace hj j (by
        simpa only [← max_assoc, max_self] using hinit j)) trace out hrun i
    simpa only [q, radius, replayWeightHeadBound, replayWeightPreparationSteps,
      replayWeightInstallationSteps, Nat.add_assoc] using hpos'
  have hstatus := hkeep _ hstatusR hstatusQ
  have hlive : ReplayLiveRegisters layout after pending next := by
    refine ⟨hstack, ?_, hinput, houtput, ⟨gate, length_finWord g, hg⟩, hp, ?_, ?_,
      hstatus.2.trans ready.status_pos⟩
    · change after.tapes.workTapes layout.gate.status (after.tapes.workTapePos layout.gate.status) =
        some true
      rw [hstatus.1, hstatus.2]
      exact ready.success
    · change after.tapes.workTapes (copy 0) = tapeOfList newWord
      rw [htapes, Function.update_self]
    · change after.tapes.workTapePos (copy 0) = 0
      rw [hpos, Function.update_self]
  have hscratch : ReplayScratchWithin layout after.tapes scratchWidth := by
    intro i hi
    have hcopy : i ≠ copy 0 := by
      intro he
      have hweight : i = layout.weight := he
      exact layout.scratch_separate _ (by simp) (hweight ▸ hi)
    by_cases hq : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hq
      rw [htapes, hpos, Function.update_of_ne hcopy, Function.update_of_ne hcopy]
      exact replayQuery_scratchWord (Q := Q) query layout.origin hprefixPos
        (fun j => ((compiledReplayLayout_query_scratch kw ki ko).1 j).2)
        (frame (encPair encBits encBits (gate, oldWord))) newWord (frame_ne_nil _)
        packed.workTapes packed.workTapePos scratchWidth
        (Nat.le_add_right _ _) (Nat.le_add_left _ _) j
    by_cases he : i ∈ Set.range registers
    · obtain ⟨j, rfl⟩ := he
      have hj : j = 2 := by
        fin_cases j
        · exact (hq ⟨Fin.last (kw + 1), rfl⟩).elim
        · exact (layout.scratch_separate layout.gate.frame List.mem_cons_self hi).elim
        · rfl
        · exact (layout.scratch_separate layout.weight (by simp) hi).elim
      subst j
      have hpacked := packedPrefixQueryReady_registers (input := input)
        registers gate oldWord tapes heads
      rw [htapes, hpos, Function.update_of_ne hcopy, Function.update_of_ne hcopy,
        embed_workTapes_of_notMem_range _ _ _ _ hq, embed_workTapePos_of_notMem_range _ _ _ _ hq]
      change ReplayScratchWord
        ((packedPrefixQueryReady (input := input) registers gate oldWord tapes heads).workTapes
          (registers 2))
        ((packedPrefixQueryReady (input := input) registers gate oldWord tapes heads).workTapePos
          (registers 2)) (layout.origin (registers 2)) scratchWidth
      rw [hpacked.2.2.1, hpacked.2.2.2.1, hscratchPos, tapeOfList_nil]
      exact replayScratchWord_blank 0 scratchWidth
    · obtain ⟨hw, hp⟩ := hkeep i he hq
      rw [hw, hp, ready.scratch_blank i hi, ready.scratch_pos i hi]
      exact replayScratchWord_blank (layout.origin i) scratchWidth
  exact ⟨hpopClock, popTrace, popped, weightTrace, after, hpop, hpopHalted, hwClock', hw, hh,
    hbound, hlive, hscratch, hg, hkeep⟩

open MultiTapeTM in
private def replayGateAnswerScratchWidth (kind : GateKind (List Bool)) : ℕ :=
  1 + (encGateKind encBits kind).length + (gateAnswerWord (.inr true) kind).length +
    (gateAnswerWord (.inr false) kind).length

open MultiTapeTM in
private theorem decodedGateAnswerWords_length_le_scratchWidth (kind : GateKind (List Bool))
    (j : Fin 7) :
    let ws : Fin 7 → List Bool :=
      Function.update (fun _ => []) 5 (encGateKind encBits kind)
    (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind ws j).length ≤
      replayGateAnswerScratchWidth kind := by
  intro ws
  let e := Function.Embedding.refl (Fin 7)
  change (decodedGateAnswerWords e kind ws j).length ≤ _
  by_cases hj : j.val < 5
  · let part : Fin 5 := ⟨j.val, hj⟩
    have he : e (part.castAdd 2) = j := Fin.ext rfl
    rw [← he, decodedGateAnswerWords_destination]
    generalize gateAnswerPartAt part = part'
    cases part' with
    | inl i =>
      have htag : (gateAnswerWord (.inl i) kind).length ≤ 1 := by
        simp only [gateAnswerWord]
        cases (encGateKind encBits kind)[i.val]? <;> simp
      dsimp only [replayGateAnswerScratchWidth]
      omega
    | inr left =>
      cases left <;> dsimp only [replayGateAnswerScratchWidth] <;> omega
  · rw [decodedGateAnswerWords_of_outside e kind ws
      (fun i he => hj (show j.val < 5 from (congrArg Fin.val he).symm ▸ i.isLt))]
    simp only [ws, Function.update_apply]
    split_ifs <;> simp only [List.length_nil, replayGateAnswerScratchWidth] <;> omega

open MultiTapeTM in
/-- The preserved inspection tapes suffice to run the compiled kind query immediately
after the weight update. The decoder installs the tag and child words and leaves the live
accumulator and the other retained registers available to the gate transfer. -/
private theorem compiledReplayVisit_inspection_part {kw ki ko count : ℕ} {Q S : Type}
    (tm : MultiTapeTM (ki + 1) Bool Q) (g : Fin count) (pending : List (Fin count))
    (old next : ReplayWeightState) (kind : GateKind (List Bool)) (clock space radius : ℕ)
    (hquery : ReplayBufferedQuery tm input (finWord g) (encGateKind encBits kind) clock space)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (weighted : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) weighted pending next)
    (hframe : weighted.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame =
      tapeOfList (finWord g))
    (hkeep : ∀ i, i ∉ Set.range (replayWeightInput kw ki ko) →
      i ∉ Set.range (replayWeightQuery kw ki ko) →
      weighted.tapes.workTapes i = cfg.tapes.workTapes i ∧
      weighted.tapes.workTapePos i = cfg.tapes.workTapePos i)
    (hheads : ∀ i, |weighted.tapes.workTapePos i| ≤ (radius : ℤ))
    (width : ℕ) (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko)
      weighted.tapes width) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayKindQuery kw ki ko
    let framing := replayKindInput kw ki ko
    let decoder := replayKindOutput kw ki ko
    let inspect := inspectGateAnswer tm query framing decoder
    let start := Sequential.start inspect weighted
    let prepare := 6 * (finWord g).length + 15
    let decode := 30 * (encGateKind encBits kind).length + 80
    let scratchWidth := width + (frame (finWord g)).length + replayGateAnswerScratchWidth kind
    let bound := replayInspectionHeadBound (finWord g) kind radius
      (space + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
    inspect.HaltsWithin (prepare + clock + decode) start ∧
      (∀ trace out, inspect.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (bound : ℤ)) ∧
      ∃ trace out, inspect.runBranch start trace = some out ∧ out.Halted ∧
        gateVisitKind layout.gate out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
          kind.map (fun _ => ()) ∧
        out.tapes.workTapePos layout.gate.left = 0 ∧
        out.tapes.workTapePos layout.gate.right = 0 ∧
        out.tapes.workTapes layout.gate.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
        out.tapes.workTapes layout.gate.right = tapeOfList (gateAnswerWord (.inr false) kind) ∧
        ReplayLiveRegisters layout out pending next ∧
        ReplayScratchWithin layout out.tapes scratchWidth ∧
        out.tapes.workTapes layout.gate.frame = tapeOfList (finWord g) ∧
        ∀ i, i ∉ Set.range framing → i ∉ Set.range query → i ∉ Set.range decoder →
          out.tapes.workTapes i = weighted.tapes.workTapes i ∧
          out.tapes.workTapePos i = weighted.tapes.workTapePos i := by
  intro layout query framing decoder inspect start prepare decode scratchWidth bound
  let word := finWord g
  let tapes := weighted.tapes.workTapes
  let heads := weighted.tapes.workTapePos
  change tapes layout.gate.frame = tapeOfList word at hframe
  have hclean (i : Fin (replayWorkTapes kw ki ko)) (hi : 5 ≤ i.val)
      (hfar : i.val < 12 ∨ 12 + (kw + 1 + 1) ≤ i.val) :
      tapes i = (fun _ => none) ∧ heads i = layout.origin i := by
    have hr : i ∉ Set.range (replayWeightInput kw ki ko) := by
      rintro ⟨j, hj⟩
      fin_cases j <;> simp [replayWeightInput, replayWeightQuery, replayRegister,
        Fin.ext_iff] at hj <;> omega
    have hq : i ∉ Set.range (replayWeightQuery kw ki ko) := by
      rintro ⟨j, hj⟩
      have := j.isLt
      simp [replayWeightQuery, Fin.ext_iff] at hj
      omega
    have hm : i ∈ layout.scratch := by
      simp only [layout, compiledReplayLayout, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      omega
    obtain ⟨ht, hp⟩ := hkeep i hr hq
    exact ⟨ht.trans (ready.scratch_blank i hm), hp.trans (ready.scratch_pos i hm)⟩
  have hqueryClean (i : Fin (ki + 1)) :
      tapes (query i.castSucc) = (fun _ => none) ∧ heads (query i.castSucc) = 0 := by
    have hc := hclean (query i.castSucc) (by simp [query, replayKindQuery]; omega)
      (Or.inr (by simp [query, replayKindQuery]))
    exact ⟨hc.1, hc.2.trans ((compiledReplayLayout_query_scratch kw ki ko).2.1 i).2⟩
  have hpreClean : tapes (framing 0) = (fun _ => none) ∧ heads (framing 0) = 1 := by
    change tapes (query (Fin.last (ki + 1))) = _ ∧ heads (query (Fin.last (ki + 1))) = _
    have hc := hclean (query (Fin.last (ki + 1))) (by simp [query, replayKindQuery]; omega)
      (Or.inr (by simp [query, replayKindQuery]))
    exact ⟨hc.1, hc.2.trans (by simp [query, layout, compiledReplayLayout])⟩
  have hsweepOrigin : layout.origin (framing 2) = 0 := by
    change layout.origin (replayRegister kw ki ko 5) = 0
    simp [layout, compiledReplayLayout, replayRegister, replayWeightQuery, replayKindQuery,
      replayOrQuery, Fin.ext_iff]
    omega
  have hsweepClean : tapes (framing 2) = (fun _ => none) ∧ heads (framing 2) = 0 := by
    change tapes (replayRegister kw ki ko 5) = _ ∧ heads (replayRegister kw ki ko 5) = _
    have hc := hclean (replayRegister kw ki ko 5) (by simp [replayRegister])
      (Or.inl (by simp [replayRegister]))
    exact ⟨hc.1, hc.2.trans hsweepOrigin⟩
  let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
  have hraw : embed framing raw tapes heads = weighted.tapes.withState raw.state := by
    have ht (i : Fin 3) : tapes (framing i) = raw.workTapes i := by
      funext z
      fin_cases i
      · change tapes (framing 0) z = tapeOfList [] (z - 1)
        rw [hpreClean.1, tapeOfList_nil]
      · change tapes layout.gate.frame z = tapeOfList word (z - 0)
        rw [hframe, sub_zero]
      · change tapes (framing 2) z = tapeOfList [] (z - 0)
        rw [hsweepClean.1, tapeOfList_nil]
    have hp (i : Fin 3) : heads (framing i) = raw.workTapePos i := by
      fin_cases i
      · exact hpreClean.2
      · exact live.frame_pos
      · exact hsweepClean.2
    rw [embed_eq_of_forall_embed framing raw ht hp]
    exact Cfg.ext rfl live.input_pos.symm rfl rfl live.output_nil.symm
  let pre := frame word
  let prepareCfg := (wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]
  let prepared := embed framing prepareCfg tapes heads
  obtain ⟨fuel, hfuel, hqueryClock, hspace, queryTrace, hrun⟩ :=
    hquery query prepared.workTapes prepared.workTapePos weighted.stack
  let source := Function.update (fun _ => []) (Fin.last ki) (encGateKind encBits kind)
  let answer := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) source [])
  let buffered := embed query answer prepared.workTapes prepared.workTapePos
  have hdecoderClean (i : Fin 7) (hi : i ≠ 5) :
      buffered.workTapes (decoder i) = (fun _ => none) ∧ buffered.workTapePos (decoder i) = 0 := by
    have hfar : 5 ≤ (decoder i).val ∧
        ((decoder i).val < 12 ∨ 12 + (kw + 1 + 1) ≤ (decoder i).val) := by
      fin_cases i <;>
        simp [decoder, replayKindOutput, replayRegister, replayOrQuery, replayKindQuery]
      all_goals omega
    have hqr : decoder i ∉ Set.range query := by
      rintro ⟨j, hj⟩
      have := j.isLt
      fin_cases i <;>
        simp [decoder, replayKindOutput, query, replayKindQuery, replayRegister, replayOrQuery,
          Fin.ext_iff] at hj hi
      all_goals omega
    have hfr : decoder i ∉ Set.range framing := by
      rintro ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;>
        simp [decoder, replayKindOutput, framing, replayKindInput, replayKindQuery, replayRegister,
          replayOrQuery, Fin.ext_iff] at hj hi
      all_goals omega
    have hc := hclean (decoder i) hfar.1 hfar.2
    have hz : layout.origin (decoder i) = 0 := by
      fin_cases i <;>
        simp [decoder, replayKindOutput, layout, compiledReplayLayout, replayRegister,
          replayWeightQuery, replayKindQuery, replayOrQuery, Fin.ext_iff] at hi ⊢
      all_goals omega
    constructor
    · rw [show buffered.workTapes (decoder i) = _ from
          embed_workTapes_of_notMem_range _ _ _ _ hqr,
        show prepared.workTapes (decoder i) = _ from
          embed_workTapes_of_notMem_range _ _ _ _ hfr]
      exact hc.1
    · rw [show buffered.workTapePos (decoder i) = _ from
          embed_workTapePos_of_notMem_range _ _ _ _ hqr,
        show prepared.workTapePos (decoder i) = _ from
          embed_workTapePos_of_notMem_range _ _ _ _ hfr]
      exact hc.2.trans hz
  have hsource : buffered.workTapePos (decoder 5) = 0 := by
    change buffered.workTapePos (query (Fin.last ki).castSucc) = 0
    dsimp only [buffered, answer]
    rw [embed_workTapePos_embed, InputPrefix.config_wordsCfg pre (frame_ne_nil word)]
    change Fin.lastCases (motive := fun _ : Fin (ki + 1 + 1) => ℤ) 1
      (fun _ => 0) (Fin.last ki).castSucc = 0
    exact Fin.lastCases_castSucc _
  obtain ⟨hclock, ⟨trace, ⟨out, hout, hhalt, hstack, hinput, hkind, hlp, hrp, hl, hr,
    htapes, hpositions, houtput⟩, _⟩, hwork⟩ :=
    inspectGateAnswer_runBranch (input := input) tm query framing decoder layout.gate rfl
      (replayKindQuery_separate kw ki ko) rfl (replayKindOutput_tagBits kw ki ko) rfl rfl word kind
      tapes heads weighted.stack (fun i => (hqueryClean i).1) (fun i => (hqueryClean i).2)
      hrun (fun i hi => (hdecoderClean i hi).1) (fun i => by
        by_cases hi : i = 5
        · rwa [hi]
        · exact (hdecoderClean i hi).2)
  have hstart : (⟨(embed framing raw tapes heads).withState (some inspect.q₀), weighted.stack⟩ :
      AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool _ input) = start := by
    rw [hraw]
    rfl
  rw [hstart] at hclock hout hwork
  have hpreserve (i) (hfr : i ∉ Set.range framing) (hqr : i ∉ Set.range query)
      (hdr : i ∉ Set.range decoder) :
      out.tapes.workTapes i = tapes i ∧ out.tapes.workTapePos i = heads i := by
    constructor
    · rw [htapes, embed_workTapes_of_notMem_range _ _ _ _ hdr,
        embed_workTapes_of_notMem_range _ _ _ _ hqr, embed_workTapes_of_notMem_range _ _ _ _ hfr]
    · rw [hpositions, embed_workTapePos_of_notMem_range _ _ _ _ hdr,
        embed_workTapePos_of_notMem_range _ _ _ _ hqr,
        embed_workTapePos_of_notMem_range _ _ _ _ hfr]
  have hpersist (i : Fin (replayWorkTapes kw ki ko)) (hlo : 0 < i.val) (hhi : i.val < 4) :
      out.tapes.workTapes i = tapes i ∧ out.tapes.workTapePos i = heads i := by
    apply hpreserve
    · rintro ⟨j, hj⟩
      fin_cases j <;>
        simp [framing, replayKindInput, replayKindQuery, replayRegister, Fin.ext_iff] at hj <;>
        omega
    · rintro ⟨j, hj⟩
      simp [query, replayKindQuery, Fin.ext_iff] at hj
      omega
    · rintro ⟨j, hj⟩
      fin_cases j <;>
        simp [decoder, replayKindOutput, replayKindQuery, replayOrQuery, replayRegister,
          Fin.ext_iff] at hj <;> omega
  have hframeData : out.tapes.workTapes layout.gate.frame = tapeOfList word ∧
      out.tapes.workTapePos layout.gate.frame = 0 := by
    have hqr : layout.gate.frame ∉ Set.range query := by
      rintro ⟨j, hj⟩
      have h := congrArg Fin.val hj
      change 12 + (kw + 1 + 1) + j.val = 0 at h
      omega
    have hdr : layout.gate.frame ∉ Set.range decoder := by
      rintro ⟨j, hj⟩
      change decoder j = replayRegister kw ki ko 0 at hj
      fin_cases j <;>
        simp [decoder, replayKindOutput, replayKindQuery, replayOrQuery, replayRegister,
          Fin.ext_iff] at hj
    have hfr : layout.gate.frame = framing 1 := rfl
    constructor
    · rw [htapes, embed_workTapes_of_notMem_range _ _ _ _ hdr,
        embed_workTapes_of_notMem_range _ _ _ _ hqr, hfr, embed_workTapes_embed]
      funext z
      change tapeOfList word (z - 0) = tapeOfList word z
      rw [sub_zero]
    · rw [hpositions, embed_workTapePos_of_notMem_range _ _ _ _ hdr,
        embed_workTapePos_of_notMem_range _ _ _ _ hqr, hfr, embed_workTapePos_embed]
      rfl
  have hstatus := hpersist layout.gate.status
    (by simp [layout, compiledReplayLayout, replayRegister])
    (by simp [layout, compiledReplayLayout, replayRegister])
  have hweight := hpersist layout.weight
    (by simp [layout, compiledReplayLayout, replayRegister])
    (by simp [layout, compiledReplayLayout, replayRegister])
  have hnext : ReplayLiveRegisters layout out pending next := by
    refine ⟨hstack.trans live.stack_eq, ?_, hinput, houtput,
      ⟨word, length_finWord g, hframeData.1⟩, hframeData.2, hweight.1.trans live.weight_word,
      hweight.2.trans live.weight_pos, hstatus.2.trans live.status_pos⟩
    change out.tapes.workTapes layout.gate.status (out.tapes.workTapePos layout.gate.status) =
      some true
    rw [hstatus.1, hstatus.2]
    exact live.success
  have houtScratch : ReplayScratchWithin layout out.tapes scratchWidth := by
    intro i hi
    by_cases hd : i ∈ Set.range decoder
    · obtain ⟨j, rfl⟩ := hd
      have horigin : layout.origin (decoder j) = 0 := by
        fin_cases j <;>
          simp [layout, compiledReplayLayout, decoder, replayKindOutput, replayRegister,
            replayWeightQuery, replayKindQuery, replayOrQuery, Fin.ext_iff]
        all_goals omega
      have hlen := decodedGateAnswerWords_length_le_scratchWidth kind j
      let ws : Fin 7 → List Bool :=
        Function.update (fun _ => []) 5 (encGateKind encBits kind)
      have hw : out.tapes.workTapes (decoder j) =
          tapeOfList (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind ws j) := by
        rw [htapes, embed_workTapes_embed]
        rfl
      have hp : out.tapes.workTapePos (decoder j) = 0 := by
        rw [hpositions, embed_workTapePos_embed]
        rfl
      rw [hw, hp, horigin]
      have hb : replayGateAnswerScratchWidth kind ≤ scratchWidth := by
        dsimp only [scratchWidth]
        omega
      simpa only [sub_zero] using
        replayScratchWord_atOrigin (origin := 0) _ (hlen.trans hb)
    by_cases hq : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hq
      rw [htapes, hpositions, embed_workTapes_of_notMem_range _ _ _ _ hd,
        embed_workTapePos_of_notMem_range _ _ _ _ hd]
      have hp : layout.origin (query (Fin.last (ki + 1))) = 1 := by
        simp [layout, compiledReplayLayout, query]
      have hl : pre.length ≤ scratchWidth := by
        dsimp only [scratchWidth, pre, word]
        omega
      have ha : (encGateKind encBits kind).length ≤ scratchWidth := by
        dsimp only [scratchWidth, replayGateAnswerScratchWidth]
        omega
      exact replayQuery_scratchWord (Q := Q) query layout.origin hp
        (fun i => ((compiledReplayLayout_query_scratch kw ki ko).2.1 i).2)
        pre (encGateKind encBits kind) (frame_ne_nil word)
        prepared.workTapes prepared.workTapePos scratchWidth hl ha j
    by_cases hfr : i ∈ Set.range framing
    · obtain ⟨j, rfl⟩ := hfr
      have hj : j = 2 := by
        fin_cases j
        · exact (hq ⟨Fin.last (ki + 1), rfl⟩).elim
        · exact (layout.scratch_separate layout.gate.frame List.mem_cons_self hi).elim
        · rfl
      subst j
      rw [htapes, hpositions, embed_workTapes_of_notMem_range _ _ _ _ hd,
        embed_workTapePos_of_notMem_range _ _ _ _ hd,
        embed_workTapes_of_notMem_range _ _ _ _ hq,
        embed_workTapePos_of_notMem_range _ _ _ _ hq, embed_workTapes_embed,
        embed_workTapePos_embed, hsweepOrigin]
      change ReplayScratchWord (fun z => tapeOfList ([] : List Bool) (z - 0)) 0 0 scratchWidth
      exact replayScratchWord_atOrigin [] (Nat.zero_le _)
    · obtain ⟨ht, hp⟩ := hpreserve i hfr hq hd
      rw [ht, hp]
      exact (hScratch i hi).mono (by dsimp only [scratchWidth]; omega)
  have htraceLen := (hqueryClock.length_le hrun).trans hfuel
  refine ⟨hclock.mono ?_, ?_, trace, out, hout, hhalt, hkind, hlp, hrp, hl, hr, ?_, ?_, ?_, ?_⟩
  · dsimp only [prepare, decode, word]
    omega
  · have hprepared (i : Fin (replayWorkTapes kw ki ko)) :
        |prepared.workTapePos i| ≤ (max 1 radius : ℕ) := by
      by_cases hi : i ∈ Set.range framing
      · obtain ⟨j, rfl⟩ := hi
        change |(embed framing prepareCfg tapes heads).workTapePos (framing j)| ≤ _
        rw [embed_workTapePos_embed]
        fin_cases j <;> simp [prepareCfg, Cfg.shift, wordsCfgAt]
      · change |(embed framing prepareCfg tapes heads).workTapePos i| ≤ _
        rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
        exact (hheads i).trans (Int.ofNat_le.mpr (le_max_right _ _))
    have hstartHeads : ∀ i, |start.tapes.workTapePos i| ≤ (radius : ℤ) := hheads
    have hqStart := prefixQuery_initial_abs_workTapePos_le (input := input)
      tm pre (frame_ne_nil word) query prepared.workTapes prepared.workTapePos hprepared
    have hq {outTrace out} (hrun' : (prefixQuery tm query).runBranch
        ⟨embed query (InputPrefix.config pre (tm.initCfg (pre ++ input)))
          prepared.workTapes prepared.workTapePos, weighted.stack⟩ outTrace = some out) (i) :
        |out.tapes.workTapePos i| ≤
          (max 1 radius + (space + (replayWorkTapes kw ki ko - (ki + 1 + 1))) : ℕ) :=
      prefixQuery_abs_workTapePos_le_of_space tm query hqueryClock hspace hrun' i (by
        simpa only [← max_assoc, max_self] using hqStart i)
    exact hwork hstartHeads (fun _ _ h i => hq h i)
  · exact hnext
  · exact houtScratch
  · exact hframeData.1
  · exact hpreserve

private theorem compiledReplayLayout_guess_separate (kw ki ko : ℕ) :
    let guess := (compiledReplayLayout kw ki ko).gate.guess
    guess ∉ Set.range (replayWeightInput kw ki ko) ∧
      guess ∉ Set.range (replayWeightQuery kw ki ko) ∧
      guess ∉ Set.range (replayKindInput kw ki ko) ∧
      guess ∉ Set.range (replayKindQuery kw ki ko) ∧
      guess ∉ Set.range (replayKindOutput kw ki ko) := by
  intro guess
  have hval : guess.val = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    have hv := (congrArg Fin.val hj).trans hval
    fin_cases j <;> simp [replayWeightInput, replayWeightQuery, replayRegister] at hv
    omega
  · rintro ⟨j, hj⟩
    have hv := (congrArg Fin.val hj).trans hval
    change 12 + j.val = 1 at hv
    omega
  · rintro ⟨j, hj⟩
    have hv := (congrArg Fin.val hj).trans hval
    fin_cases j <;> simp [replayKindInput, replayKindQuery, replayRegister] at hv
    omega
  · rintro ⟨j, hj⟩
    have hv := (congrArg Fin.val hj).trans hval
    change 12 + (kw + 1 + 1) + j.val = 1 at hv
    omega
  · rintro ⟨j, hj⟩
    have hv := (congrArg Fin.val hj).trans hval
    fin_cases j <;>
      simp [replayKindOutput, replayKindQuery, replayOrQuery, replayRegister] at hv
    all_goals omega

open MultiTapeTM in
/-- The compiled prelude reaches the actual case dispatcher. The selector's occurrence
follows the pop, weight, and inspection traces and precedes every case trace. The resulting
case configuration retains the advanced accumulator and the native pending stack. -/
private theorem compiledReplayVisit_dispatch {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo) (g : Fin count) (pending : List (Fin count))
    (old next : ReplayWeightState) (kind : GateKind (List Bool)) (clockW spaceW clockI spaceI : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encPair encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g) (encGateKind encBits kind) clockI spaceI)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let registersW := replayWeightInput kw ki ko
    let queryW := replayWeightQuery kw ki ko
    let weight := advanceNativeReplayWeight weightTM queryW registersW (replayWeightOutput kw ki ko)
    let framingI := replayKindInput kw ki ko
    let queryI := replayKindQuery kw ki ko
    let decoder := replayKindOutput kw ki ko
    let inspect := inspectGateAnswer kindTM queryI framingI decoder
    let prelude := weight.seq inspect
    let check := packedOrCheck orTM (replayOrQuery kw ki ko) (replayOrInput kw ki ko)
    let tag := kind.map (fun _ => ())
    let cases := gateVisitCase layout.gate check
    let selection := dispatch cases (gateVisitKind layout.gate)
    let visit := gateVisit layout.gate prelude check
    let popStart := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let visitStart := Sequential.left (prelude.seq selection) popStart
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let clock := replayWeightPreparationSteps gate oldWord + clockW +
      replayWeightInstallationSteps gate oldWord newWord +
      (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits kind).length + 80))
    let radiusW := replayWeightHeadBound gate oldWord newWord
      (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    let radius := replayInspectionHeadBound gate kind radiusW
      (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
    let scratchWidth := (frame (encPair encBits encBits (gate, oldWord))).length + newWord.length +
      (frame gate).length + replayGateAnswerScratchWidth kind
    let config := (fun {State : Type} (_ : CountingAuxPDA _ Bool Bool State) =>
      AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool State input) prelude
    ∃ (popTrace preTrace : List ℕ) (inspected : config),
      let caseStart := Dispatch.start cases tag inspected
      popTrace.length ≤ 2 * count.size + 3 ∧ preTrace.length ≤ clock ∧
      gateVisitKind layout.gate inspected.tapes.inputSymbol inspected.tapes.workTapeSymbols
        inspected.topSym = tag ∧
      ReplayLiveRegisters layout inspected pending next ∧
      ReplayScratchWithin layout inspected.tapes scratchWidth ∧
      inspected.tapes.workTapes layout.gate.frame = tapeOfList gate ∧
      inspected.tapes.workTapePos layout.gate.left = 0 ∧
      inspected.tapes.workTapePos layout.gate.right = 0 ∧
      inspected.tapes.workTapes layout.gate.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
      inspected.tapes.workTapes layout.gate.right = tapeOfList (gateAnswerWord (.inr false) kind) ∧
      (∀ i, |inspected.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      (∃ guess : List Bool, guess.length = count.size ∧
        inspected.tapes.workTapes layout.gate.guess = tapeOfList guess ∧
        inspected.tapes.workTapePos layout.gate.guess = 0) ∧
      (∀ i, i ∉ Set.range registersW → i ∉ Set.range queryW → i ∉ Set.range framingI →
        i ∉ Set.range queryI → i ∉ Set.range decoder →
        inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
        inspected.tapes.workTapePos i = cfg.tapes.workTapePos i) ∧
      (∀ suffix out, (cases tag).runBranch caseStart suffix = some out →
        visit.runBranch visitStart (popTrace ++ preTrace ++ 0 :: suffix) =
          some (Sequential.right (Sequential.right (Dispatch.embed tag out)))) ∧
      ∀ fuel, let fuel' := popTrace.length + (preTrace.length + (fuel + 1))
        visit.branches fuel' visitStart =
          ((cases tag).branches fuel caseStart).image
            (fun suffix => popTrace ++ preTrace ++ 0 :: suffix) ∧
        ((cases tag).HaltsWithin fuel caseStart → visit.HaltsWithin fuel' visitStart) ∧
        ∀ {r : ℕ}, radius ≤ r →
          (∀ trace out, (cases tag).runBranch caseStart trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ)) →
          ∀ trace out, visit.runBranch visitStart trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (max (1 + popTrace.length) r : ℕ) := by
  intro layout registersW queryW weight framingI queryI decoder inspect prelude check tag
    cases selection visit popStart visitStart gate oldWord newWord clock radiusW radius
      scratchWidth config
  obtain ⟨hpopClock, popTrace, popped, weightTrace, weighted, hpop, hpopped, hweightClock, hw,
    hweighted, hweightPos, hlive, hweightScratch, hframe, hweightKeep⟩ :=
    compiledReplayVisit_weight_part weightTM g pending old next clockW spaceW hweight cfg ready
      hstate
  obtain ⟨hinspectClock, hinspectPos, inspectTrace, final, hi, hf, htag, hlp, hrp, hl, hr,
    hfinalLive, hfinalScratch, hfinalFrame, hinspectKeep⟩ :=
    compiledReplayVisit_inspection_part kindTM g pending old next kind clockI spaceI radiusW
      hkind cfg ready weighted hlive hframe hweightKeep (hweightPos weightTrace weighted hw)
      _ hweightScratch
  have hdWeight (c : AuxPDA.Cfg _ Bool Bool _ input) : (weight.actions c).length ≤ 1 :=
    seq_actions_length_le_one _ _
      (packedPrefixQuery_actions_length_le_one weightTM queryW registersW)
      (ofDeterministic_actions_length_le_one (commitReplayWeight (replayWeightOutput kw ki ko))) c
  have hdInspect (c : AuxPDA.Cfg _ Bool Bool _ input) : (inspect.actions c).length ≤ 1 := by
    change ((((ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
      (frameWorkWord.extendTapes framingI))).seq (prefixQuery kindTM queryI)).seq
        (decodeGateAnswerAux decoder)).actions c).length ≤ 1
    exact seq_actions_length_le_one _ _ (seq_actions_length_le_one _ _
      (ofDeterministic_actions_length_le_one (frameWorkWord.extendTapes framingI))
      (prefixQuery_actions_length_le_one kindTM queryI))
      (ofDeterministic_actions_length_le_one _) c
  have hdPrelude := seq_actions_length_le_one weight inspect hdWeight hdInspect
  let inspected := (fun {S : Type} (_ : CountingAuxPDA _ Bool Bool S) =>
    Sequential.right (First := S) final) weight
  have hentry : Sequential.left inspect (Sequential.start weight popped) =
      Sequential.start prelude popped := by
    simp only [prelude, Sequential.left, Sequential.start, seq_q₀, Cfg.withState, Cfg.mapState,
      Option.elim_some]
  have hpre : prelude.runBranch (Sequential.start prelude popped) (weightTrace ++ inspectTrace) =
      some inspected := by
    rw [← hentry]
    exact Sequential.runBranch_append weight inspect hw hweighted hi
  have hinspected : inspected.Halted := Option.map_eq_none_iff.mpr hf
  have hprePos (trace out) (ht : prelude.runBranch (Sequential.start prelude popped) trace =
      some out) (i) : |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
    suffices hall : ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) from hall i
    rw [← hentry] at ht
    apply Sequential.runBranch_workTapePos weight inspect (Sequential.start weight popped)
      (P := fun pos => ∀ j, |pos j| ≤ (radius : ℤ)) _ _ ht
    · intro js mid hj j
      have hle : radiusW ≤ radius := by
        dsimp only [radius, replayInspectionHeadBound]
        omega
      exact (hweightPos js mid hj j).trans (Int.ofNat_le.mpr hle)
    · intro js mid hj hm suffix target ht
      have he := runBranch_unique_of_actions_length_le_one weight hdWeight hj hw hm hweighted
      rw [he, hw, Option.some.injEq] at hj
      subst mid
      exact hinspectPos suffix target ht
  have hinspectedLive : ReplayLiveRegisters layout inspected pending next :=
    ⟨hfinalLive.stack_eq, hfinalLive.success, hfinalLive.input_pos, hfinalLive.output_nil,
      hfinalLive.frame_word, hfinalLive.frame_pos, hfinalLive.weight_word, hfinalLive.weight_pos,
      hfinalLive.status_pos⟩
  have hkeep (i) (hrw : i ∉ Set.range registersW) (hqw : i ∉ Set.range queryW)
      (hfi : i ∉ Set.range framingI) (hqi : i ∉ Set.range queryI) (hdi : i ∉ Set.range decoder) :
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
        inspected.tapes.workTapePos i = cfg.tapes.workTapePos i := by
    obtain ⟨ht, hp⟩ := hweightKeep i hrw hqw
    obtain ⟨ht', hp'⟩ := hinspectKeep i hfi hqi hdi
    exact ⟨ht'.trans ht, hp'.trans hp⟩
  have hguess : ∃ guess : List Bool, guess.length = count.size ∧
      inspected.tapes.workTapes layout.gate.guess = tapeOfList guess ∧
      inspected.tapes.workTapePos layout.gate.guess = 0 := by
    obtain ⟨hrw, hqw, hfi, hqi, hdi⟩ := compiledReplayLayout_guess_separate kw ki ko
    obtain ⟨hw, hp⟩ := hkeep layout.gate.guess hrw hqw hfi hqi hdi
    obtain ⟨guess, hlen, hword⟩ := ready.guess_word
    exact ⟨guess, hlen, hw.trans hword, hp.trans ready.guess_pos⟩
  refine ⟨popTrace, weightTrace ++ inspectTrace, inspected, hpopClock.length_le hpop, ?_,
    htag, hinspectedLive, hfinalScratch, hfinalFrame, hlp, hrp, hl, hr, hprePos _ _ hpre,
    hguess, hkeep, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add (hweightClock.length_le hw) (hinspectClock.length_le hi)
  · intro suffix out hcase
    have hselect : selection.runBranch (Sequential.start selection inspected) (0 :: suffix) =
        some (Dispatch.embed (State := GateCaseState _) tag out) := by
      change selection.runBranch (Dispatch.entry (GateCaseState _) inspected) (0 :: suffix) = _
      rw [Dispatch.runBranch_entry, show Dispatch.selected (gateVisitKind layout.gate) inspected =
        tag from htag]
      exact congrArg (Option.map (Dispatch.embed tag)) hcase
    have hseq := Sequential.runBranch_append prelude selection hpre hinspected hselect
    have hp : Sequential.start (prelude.seq selection) popped =
        Sequential.left selection (Sequential.start prelude popped) := by
      simp only [Sequential.start, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
        Option.elim_some]
    rw [← hp] at hseq
    rw [List.append_assoc]
    exact Sequential.runBranch_append (popGateRegister layout.gate.frame) _ hpop hpopped hseq
  · intro fuel
    obtain ⟨hb, hc, hs⟩ := gateVisit_branches layout.gate prelude check hdPrelude hpop hpopped
      hpre hinspected htag fuel
    refine ⟨hb, hc, ?_⟩
    intro r hle hcase
    have hstart : ∀ i, |popStart.tapes.workTapePos i| ≤ (1 : ℤ) :=
      fun i => compiledReplayLayout_ready_head_bound (c := cfg) ready i
    exact hs hstart
      (fun trace out ht i => (hprePos trace out ht i).trans (Int.ofNat_le.mpr hle)) hcase

open MultiTapeTM in
/-- On the OR tag, decoding leaves the shared child buffer blank. The other OR tapes still
have their entry values, including the marked guess word and the blank, shifted prefix tape. -/
private theorem compiledReplayVisit_or_entry {kw ki ko count : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) inspected pending next)
    (hframe : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame =
      tapeOfList (finWord g))
    (hleft : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.left = fun _ => none)
    (hleftPos : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.left = 0)
    (hkeep : ∀ i, i ∉ Set.range (replayWeightInput kw ki ko) →
      i ∉ Set.range (replayWeightQuery kw ki ko) → i ∉ Set.range (replayKindInput kw ki ko) →
      i ∉ Set.range (replayKindQuery kw ki ko) → i ∉ Set.range (replayKindOutput kw ki ko) →
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
      inspected.tapes.workTapePos i = cfg.tapes.workTapePos i) :
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    (∀ i : Fin (ko + 1), inspected.tapes.workTapes (query i.castSucc) = fun _ => none) ∧
    (∀ i : Fin (ko + 1), inspected.tapes.workTapePos (query i.castSucc) = 0) ∧
    ∃ marks : List Bool, marks.length = count.size ∧
      let raw := FreezeInput.atPos (input := input) 0
        (tapesCfg [] ![[], finWord g, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
      embed registers raw inspected.tapes.workTapes inspected.tapes.workTapePos =
        inspected.tapes.withState (none : Option Unit) := by
  intro query registers
  let layout := compiledReplayLayout kw ki ko
  let start := 12 + (kw + 1 + 1) + (ki + 1 + 1)
  have hkeepOR (i : Fin (replayWorkTapes kw ki ko))
      (hi : i.val = 1 ∨ i.val = 6 ∨ start ≤ i.val)
      (hLeft : i ≠ layout.gate.left) :
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
        inspected.tapes.workTapePos i = cfg.tapes.workTapePos i := by
    apply hkeep i
    · rintro ⟨j, hj⟩
      fin_cases j <;>
        simp [replayWeightInput, replayWeightQuery, replayRegister, Fin.ext_iff] at hj
      all_goals dsimp only [start] at hi
      all_goals omega
    · rintro ⟨j, hj⟩
      have hj' := congrArg Fin.val hj
      change 12 + j.val = i.val at hj'
      have := j.isLt
      dsimp only [start] at hi
      omega
    · rintro ⟨j, hj⟩
      fin_cases j <;>
        simp [replayKindInput, replayKindQuery, replayRegister, Fin.ext_iff] at hj
      all_goals dsimp only [start] at hi
      all_goals omega
    · rintro ⟨j, hj⟩
      have hj' := congrArg Fin.val hj
      change 12 + (kw + 1 + 1) + j.val = i.val at hj'
      have := j.isLt
      dsimp only [start] at hi
      omega
    · rintro ⟨j, hj⟩
      dsimp only [start] at hi
      fin_cases j <;> first
        | exact hLeft hj.symm
        | (simp [replayKindOutput, replayRegister, replayKindQuery, replayOrQuery,
            Fin.ext_iff] at hj; omega)
  have hclean (i : Fin (ko + 1)) :
      inspected.tapes.workTapes (query i.castSucc) = (fun _ => none) ∧
      inspected.tapes.workTapePos (query i.castSucc) = 0 := by
    by_cases hi : query i.castSucc = layout.gate.left
    · rw [hi]
      exact ⟨hleft, hleftPos⟩
    obtain ⟨hm, hz⟩ := (compiledReplayLayout_query_scratch kw ki ko).2.2 i
    have hnum : start ≤ (query i.castSucc).val := by
      change start ≤ start + i.val
      omega
    obtain ⟨ht, hp⟩ := hkeepOR (query i.castSucc) (Or.inr (Or.inr hnum)) hi
    exact ⟨ht.trans (ready.scratch_blank _ hm), hp.trans ((ready.scratch_pos _ hm).trans hz)⟩
  have hPrefixClean : inspected.tapes.workTapes (registers 0) = (fun _ => none) ∧
      inspected.tapes.workTapePos (registers 0) = 1 := by
    let i := query (Fin.last (ko + 1))
    change inspected.tapes.workTapes i = _ ∧ inspected.tapes.workTapePos i = _
    have hne : i ≠ layout.gate.left := by
      intro h
      have h' := congrArg Fin.val h
      change start + (ko + 1) = start + ko at h'
      omega
    have hm : i ∈ layout.scratch := by
      simp [i, layout, query, compiledReplayLayout, replayOrQuery]
      omega
    obtain ⟨ht, hp⟩ := hkeepOR i (Or.inr (Or.inr (by change start ≤ start + (ko + 1); omega))) hne
    have hp' : layout.origin i = 1 := by simp [layout, compiledReplayLayout, i, query]
    exact ⟨ht.trans (ready.scratch_blank _ hm), hp.trans ((ready.scratch_pos _ hm).trans hp')⟩
  have hSweepClean : inspected.tapes.workTapes (registers 2) = (fun _ => none) ∧
      inspected.tapes.workTapePos (registers 2) = 0 := by
    let i := replayRegister kw ki ko 6
    change inspected.tapes.workTapes i = _ ∧ inspected.tapes.workTapePos i = _
    have hne : i ≠ layout.gate.left := by
      intro h
      have h' := congrArg Fin.val h
      change 6 = start + ko at h'
      dsimp only [start] at h'
      omega
    have hm : i ∈ layout.scratch := by simp [i, layout, compiledReplayLayout, replayRegister]
    obtain ⟨ht, hp⟩ := hkeepOR i (Or.inr (Or.inl rfl)) hne
    have hp' : layout.origin i = 0 := by
      simp [layout, compiledReplayLayout, i, replayRegister, replayWeightQuery, replayKindQuery,
        replayOrQuery, Fin.ext_iff]
      omega
    exact ⟨ht.trans (ready.scratch_blank _ hm), hp.trans ((ready.scratch_pos _ hm).trans hp')⟩
  obtain ⟨marks, hmarks, hguess⟩ := ready.guess_word
  have hguessNe : layout.gate.guess ≠ layout.gate.left := by
    intro h
    have h' := congrArg Fin.val h
    change 1 = start + ko at h'
    dsimp only [start] at h'
    omega
  obtain ⟨ht, hp⟩ := hkeepOR layout.gate.guess (Or.inl rfl) hguessNe
  let raw := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], finWord g, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  refine ⟨fun i => (hclean i).1, fun i => (hclean i).2, marks, hmarks, ?_⟩
  change embed registers raw inspected.tapes.workTapes inspected.tapes.workTapePos = _
  have htapes (i : Fin 4) : inspected.tapes.workTapes (registers i) = raw.workTapes i := by
    funext z
    fin_cases i
    · change inspected.tapes.workTapes (registers 0) z = tapeOfList [] (z - 1)
      rw [hPrefixClean.1, tapeOfList_nil]
    · change inspected.tapes.workTapes layout.gate.frame z = tapeOfList (finWord g) (z - 0)
      rw [hframe, sub_zero]
    · change inspected.tapes.workTapes (registers 2) z = tapeOfList [] (z - 0)
      rw [hSweepClean.1, tapeOfList_nil]
    · change inspected.tapes.workTapes layout.gate.guess z = tapeOfList marks (z - 0)
      rw [ht, hguess, sub_zero]
  have hheads (i : Fin 4) : inspected.tapes.workTapePos (registers i) = raw.workTapePos i := by
    fin_cases i
    · exact hPrefixClean.2
    · exact live.frame_pos
    · exact hSweepClean.2
    · exact hp.trans ready.guess_pos
  rw [embed_eq_of_forall_embed registers raw htapes hheads]
  exact Cfg.ext rfl live.input_pos.symm rfl rfl live.output_nil.symm

/-- The OR prefix has length `6 * count.size + 3`, and its child answer has at most
`count.size + 1` bits. The incoming bound covers the other scratch tapes. -/
private def replayOrScratchWidth (count width : ℕ) : ℕ :=
  width + (6 * count.size + 3) + (count.size + 1)

open MultiTapeTM in
private theorem compiledReplayVisit_or_reply_scratch {kw ki ko count : ℕ} {Q S T : Type}
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (guess : List Bool) (hguess : guess.length = count.size)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (out : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool T input)
    (width : ℕ)
    (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) inspected.tapes width) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    let child := C.replayOrChild g guess
    let packed := packedPrefixQueryReady (input := input) registers (finWord g) guess
      inspected.tapes.workTapes inspected.tapes.workTapePos
    let pre := frame (encPair encBits encBits (finWord g, guess))
    let answer := encOption encBits (C.replayOrFrame g guess)
    let work := Function.update (fun _ => []) (Fin.last ko) answer
    let reply := embed query (InputPrefix.config pre
      (wordsCfg (pre ++ input) (none : Option Q) work [])) packed.workTapes packed.workTapePos
    out.tapes.workTapePos = (if child.isSome then Function.update reply.workTapePos layout.gate.left
        (count.size + 1 : ℕ) else reply.workTapePos) →
    (∀ i, i ≠ layout.gate.status → out.tapes.workTapes i = reply.workTapes i) →
    ReplayScratchWithin layout out.tapes (replayOrScratchWidth count width) ∧
      out.tapes.workTapes layout.gate.guess =
        (fun z => tapeOfList (frame (finWord g) ++ guess) (z + (frame (finWord g)).length)) ∧
      out.tapes.workTapePos layout.gate.guess = -(frame (finWord g)).length := by
  intro layout query registers child packed pre answer work reply hpositions hwords
  let cap := replayOrScratchWidth count width
  have hposKeep (i) (hi : i ≠ layout.gate.left) :
      out.tapes.workTapePos i = reply.workTapePos i := by
    rw [hpositions]
    split_ifs with h <;> simp [Function.update_of_ne hi]
  have hleft : layout.gate.left = query (Fin.last ko).castSucc := rfl
  have hpre : pre.length ≤ cap := by
    have he : pre.length = 6 * count.size + 3 := by
      dsimp only [pre]
      rw [length_frame, length_encPair]
      simp only [encBits, Function.Embedding.refl_apply, length_finWord, hguess]
      omega
    dsimp only [cap, replayOrScratchWidth]
    omega
  have hanswer :
      answer.length = if child.isSome then count.size + 1 else 0 := by
    cases h : child with
    | none =>
      simp [answer, replayOrFrame, show C.replayOrChild g guess = none from h]
    | some _ =>
      simp [answer, replayOrFrame, show C.replayOrChild g guess = some _ from h, hguess]
  have ha : answer.length ≤ cap := by
    rw [hanswer]
    dsimp only [cap, replayOrScratchWidth]
    split <;> omega
  have hpack := packedPrefixQueryReady_registers (input := input)
    registers (finWord g) guess inspected.tapes.workTapes inspected.tapes.workTapePos
  have hblankOr (i) (hi : i ∈ layout.scratch) : i ≠ layout.gate.status := by
    intro he
    exact layout.scratch_separate _ (by simp) (he ▸ hi)
  constructor
  · intro i hi
    have hstatus := hblankOr i hi
    by_cases he : i = layout.gate.left
    · subst i
      have horigin : layout.origin layout.gate.left = 0 :=
        ((compiledReplayLayout_query_scratch kw ki ko).2.2 (Fin.last ko)).2
      have houtPos : out.tapes.workTapePos layout.gate.left = (answer.length : ℤ) := by
        rw [hpositions, hanswer]
        split_ifs with hs
        · rw [Function.update_self]
        · rw [hleft]
          dsimp only [reply]
          rw [embed_workTapePos_embed, InputPrefix.config_wordsCfg pre (frame_ne_nil _)]
          change Fin.lastCases (motive := fun _ : Fin (ko + 1 + 1) => ℤ) 1
            (fun _ => 0) (Fin.last ko).castSucc = 0
          exact Fin.lastCases_castSucc _
      have houtWord : out.tapes.workTapes layout.gate.left = tapeOfList answer := by
        rw [hwords _ hstatus, hleft]
        dsimp only [reply]
        rw [embed_workTapes_embed, InputPrefix.config_wordsCfg pre (frame_ne_nil _)]
        change Fin.lastCases (motive := fun _ : Fin (ko + 1 + 1) => ℤ → Option Bool)
          (fun z => tapeOfList pre (z - 1)) (fun j => tapeOfList (work j))
          (Fin.last ko).castSucc = tapeOfList answer
        rw [Fin.lastCases_castSucc]
        exact congrArg tapeOfList (Function.update_self _ _ _)
      rw [houtWord, houtPos, horigin]
      exact ⟨answer, answer.length, ha, le_rfl, by simp, by simp⟩
    rw [hwords i hstatus, hposKeep i he]
    by_cases hq : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hq
      have hp : layout.origin (query (Fin.last (ko + 1))) = 1 := by
        simp [layout, compiledReplayLayout, query]
      exact replayQuery_scratchWord (Q := Q) query layout.origin hp
        (fun j => ((compiledReplayLayout_query_scratch kw ki ko).2.2 j).2)
        pre answer (frame_ne_nil _) packed.workTapes packed.workTapePos cap hpre ha j
    rw [show reply.workTapes i = packed.workTapes i from
      embed_workTapes_of_notMem_range _ _ _ _ hq,
      show reply.workTapePos i = packed.workTapePos i from
        embed_workTapePos_of_notMem_range _ _ _ _ hq]
    by_cases hreg : i ∈ Set.range registers
    · obtain ⟨j, rfl⟩ := hreg
      have hj : j = 2 := by
        fin_cases j
        · exact (hq ⟨Fin.last (ko + 1), rfl⟩).elim
        · exact (layout.scratch_separate layout.gate.frame List.mem_cons_self hi).elim
        · rfl
        · exact (layout.scratch_separate layout.gate.guess
            (List.mem_cons_of_mem _ List.mem_cons_self) hi).elim
      subst j
      have ho : layout.origin (registers 2) = 0 := by
        change layout.origin (replayRegister kw ki ko 6) = 0
        simp [layout, compiledReplayLayout, replayRegister, replayWeightQuery, replayKindQuery,
          replayOrQuery, Fin.ext_iff]
        omega
      change ReplayScratchWord
        ((packedPrefixQueryReady (input := input) registers (finWord g) guess
          inspected.tapes.workTapes inspected.tapes.workTapePos).workTapes (registers 2))
        ((packedPrefixQueryReady (input := input) registers (finWord g) guess
          inspected.tapes.workTapes inspected.tapes.workTapePos).workTapePos (registers 2))
        (layout.origin (registers 2)) cap
      rw [hpack.2.2.1, hpack.2.2.2.1, ho, tapeOfList_nil]
      exact replayScratchWord_blank 0 cap
    · have hp := packedPrefixQueryReady_preserves (input := input) registers (finWord g) guess
        inspected.tapes.workTapes inspected.tapes.workTapePos hreg
      have ht : packed.workTapes i = inspected.tapes.workTapes i := hp.1
      have hh : packed.workTapePos i = inspected.tapes.workTapePos i := hp.2
      rw [ht, hh]
      apply (hScratch i hi).mono
      change width ≤ width + (6 * count.size + 3) + (count.size + 1)
      omega
  · have hq : layout.gate.guess ∉ Set.range query := by
      rintro ⟨j, h⟩
      have he := congrArg Fin.val h
      change 12 + (kw + 1 + 1) + (ki + 1 + 1) + j.val = 1 at he
      omega
    have hleftNe : layout.gate.guess ≠ layout.gate.left := fun e => hq ⟨_, hleft.symm.trans e.symm⟩
    have hstatusNe : layout.gate.guess ≠ layout.gate.status := by
      intro h
      have he := congrArg Fin.val h
      change 1 = 2 at he
      contradiction
    rw [hwords _ hstatusNe, hposKeep _ hleftNe]
    change (embed query _ packed.workTapes packed.workTapePos).workTapes layout.gate.guess = _ ∧
      (embed query _ packed.workTapes packed.workTapePos).workTapePos layout.gate.guess = _
    rw [embed_workTapes_of_notMem_range _ _ _ _ hq, embed_workTapePos_of_notMem_range _ _ _ _ hq]
    exact ⟨hpack.1, hpack.2.1⟩

open MultiTapeTM in
/-- The OR tag survives the transfer, so every completed case can reset its scratch.
A successful case restores the marked guess and the retained accumulator. -/
private theorem compiledReplayVisit_or_reset {kw ki ko count : ℕ} {Q S T : Type}
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (guess : List Bool) (hguess : guess.length = count.size)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (out : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool T input)
    (width : ℕ) (pending : List (Fin count)) (next : ReplayWeightState)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) inspected pending next)
    (tagged : gateVisitKind (compiledReplayLayout kw ki ko).gate inspected.tapes.inputSymbol
      inspected.tapes.workTapeSymbols inspected.topSym = .or)
    (hscratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) out.tapes
      (replayOrScratchWidth count width))
    (hguessWord : out.tapes.workTapes (compiledReplayLayout kw ki ko).gate.guess =
      (fun z => tapeOfList (frame (finWord g) ++ guess) (z + (frame (finWord g)).length)))
    (hguessHead : out.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.guess =
      -(frame (finWord g)).length) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    let child := C.replayOrChild g guess
    let packed := packedPrefixQueryReady (input := input) registers (finWord g) guess
      inspected.tapes.workTapes inspected.tapes.workTapePos
    let pre := frame (encPair encBits encBits (finWord g, guess))
    let answer := encOption encBits (C.replayOrFrame g guess)
    let work := Function.update (fun _ => []) (Fin.last ko) answer
    let reply := embed query (InputPrefix.config pre
      (wordsCfg (pre ++ input) (none : Option Q) work [])) packed.workTapes packed.workTapePos
    out.tapes.workTapePos = (if child.isSome then Function.update reply.workTapePos layout.gate.left
        (count.size + 1 : ℕ) else reply.workTapePos) →
    (∀ i, i ≠ layout.gate.status → out.tapes.workTapes i = reply.workTapes i) →
    out.stack = pendingGateBits (child.toList ++ pending) →
    out.tapes.workTapeSymbols layout.gate.status = some child.isSome →
    out.tapes.inputPos = 0 → out.tapes.output = [] →
    let reset := replayVisitReset layout
    let resetClock := 2 * count.size + 1 +
      (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
    reset.HaltsWithin resetClock (Sequential.start reset out) ∧
      (∀ trace cleaned, reset.runBranch (Sequential.start reset out) trace = some cleaned →
        cleaned.Halted → cleaned.tapes.workTapeSymbols layout.gate.status = some child.isSome) ∧
      (child.isSome = true → ∃ trace cleaned,
        reset.runBranch (Sequential.start reset out) trace = some cleaned ∧ cleaned.Halted ∧
        ReplayVisitReady layout cleaned (child.toList ++ pending) next) := by
  intro layout query registers child packed pre answer work reply hpositions hwords
    hstack hflag hin hout reset resetClock
  let cap := replayOrScratchWidth count width
  have hposKeep (i) (hi : i ≠ layout.gate.left) :
      out.tapes.workTapePos i = reply.workTapePos i := by
    rw [hpositions]
    split_ifs with h <;> simp [Function.update_of_ne hi]
  have hleft : layout.gate.left = query (Fin.last ko).castSucc := rfl
  have hpack := packedPrefixQueryReady_registers (input := input)
    registers (finWord g) guess inspected.tapes.workTapes inspected.tapes.workTapePos
  have hretained (i : Fin (replayWorkTapes kw ki ko))
      (hi : i.val = 2 ∨ i.val = 3 ∨ (7 ≤ i.val ∧ i.val < 10)) :
      reply.workTapes i = inspected.tapes.workTapes i ∧
      out.tapes.workTapePos i = inspected.tapes.workTapePos i := by
    have hq : i ∉ Set.range query := by
      rintro ⟨j, hj⟩
      have he := congrArg Fin.val hj
      change 12 + (kw + 1 + 1) + (ki + 1 + 1) + j.val = i.val at he
      omega
    have he : i ∉ Set.range registers := by
      rintro ⟨j, hj⟩
      fin_cases j <;>
        simp [registers, replayOrInput, replayRegister, replayOrQuery, Fin.ext_iff] at hj <;> omega
    have hl : i ≠ layout.gate.left := fun h => hq ⟨_, hleft.symm.trans h.symm⟩
    have hp := packedPrefixQueryReady_preserves (input := input) registers (finWord g) guess
      inspected.tapes.workTapes inspected.tapes.workTapePos he
    refine ⟨?_, ?_⟩
    · rw [show reply.workTapes i = packed.workTapes i from
          embed_workTapes_of_notMem_range _ _ _ _ hq]
      exact hp.1
    · rw [hposKeep i hl, show reply.workTapePos i = packed.workTapePos i from
          embed_workTapePos_of_notMem_range _ _ _ _ hq]
      exact hp.2
  have htags (i : Fin 3) :
      out.tapes.workTapeSymbols (layout.gate.tagBits i) =
        inspected.tapes.workTapeSymbols (layout.gate.tagBits i) := by
    have hval : (layout.gate.tagBits i).val = 7 + i.val := rfl
    have hne : layout.gate.tagBits i ≠ layout.gate.status := by
      intro he
      have h := congrArg Fin.val he
      change (layout.gate.tagBits i).val = 2 at h
      omega
    obtain ⟨ht, hp⟩ := hretained (layout.gate.tagBits i) (Or.inr (Or.inr (by omega)))
    change out.tapes.workTapes (layout.gate.tagBits i) (out.tapes.workTapePos _) = _
    rw [hwords _ hne, ht, hp]
    rfl
  have hmode : Dispatch.selected (replayVisitWasOr layout) out = true := by
    have htag :
        gateVisitKind layout.gate out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
          .or := by
      unfold gateVisitKind at tagged ⊢
      rw [htags 0, htags 1, htags 2]
      exact tagged
    change (match gateVisitKind layout.gate out.tapes.inputSymbol out.tapes.workTapeSymbols
        out.topSym with | .or => true | _ => false) = true
    rw [htag]
  obtain ⟨hreset, hstatus, hready⟩ := replayVisitReset_of_scratchWithin layout out
    (some (finWord g)) hmode guess hguess hguessWord hguessHead cap hscratch
  refine ⟨hreset.mono ?_, ?_, ?_⟩
  · change 2 * (finWord g).length + 1 + (layout.scratch.length * (4 * cap + 5) + 2) ≤ _
    rw [length_finWord]
  · exact fun trace cleaned hr hh => (hstatus trace cleaned hr hh).trans hflag
  intro hs
  apply hready (child.toList ++ pending) next
  have hframeQuery : layout.gate.frame ∉ Set.range query := by
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val hj
    change 12 + (kw + 1 + 1) + (ki + 1 + 1) + j.val = 0 at h
    omega
  have hframeLeft : layout.gate.frame ≠ layout.gate.left :=
    fun h => hframeQuery ⟨_, hleft.symm.trans h.symm⟩
  have hframeStatus : layout.gate.frame ≠ layout.gate.status := by
    intro h
    have he := congrArg Fin.val h
    change 0 = 2 at he
    contradiction
  have hframeWord : out.tapes.workTapes layout.gate.frame = tapeOfList (finWord g) := by
    rw [hwords _ hframeStatus, show reply.workTapes layout.gate.frame =
      packed.workTapes layout.gate.frame from embed_workTapes_of_notMem_range _ _ _ _ hframeQuery]
    exact hpack.2.2.2.2.1
  have hframePos : out.tapes.workTapePos layout.gate.frame = 0 := by
    rw [hposKeep _ hframeLeft, show reply.workTapePos layout.gate.frame =
      packed.workTapePos layout.gate.frame from embed_workTapePos_of_notMem_range _ _ _ _
        hframeQuery]
    exact hpack.2.2.2.2.2
  have hweightStatus : layout.weight ≠ layout.gate.status := by
    intro h
    have he := congrArg Fin.val h
    change 3 = 2 at he
    contradiction
  obtain ⟨hwt, hwp⟩ := hretained layout.weight (Or.inr (Or.inl rfl))
  have hsp := (hretained layout.gate.status (Or.inl rfl)).2
  exact ⟨hstack, hflag.trans (congrArg some hs), hin, hout,
    ⟨finWord g, length_finWord g, hframeWord⟩, hframePos,
    (hwords _ hweightStatus).trans (hwt.trans live.weight_word), hwp.trans live.weight_pos,
    hsp.trans live.status_pos⟩

open MultiTapeTM MultiTapeCTM.GuessMachine in
/-- The compiled OR case runs from the configuration built by the dispatcher. Successful
occurrence traces correspond to actual children, while every rejected trace has a checked
guess and leaves the data needed by the scratch reset. -/
private theorem compiledReplayVisit_or_case {kw ki ko count : ℕ} {Q S : Type}
    (tm : MultiTapeTM (ko + 1) Bool Q)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (clock space radius : ℕ)
    (hquery : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery tm input (encPair encBits encBits (finWord g, guess))
        (encOption encBits (C.replayOrFrame g guess)) clock space)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) inspected pending next)
    (hframe : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame =
      tapeOfList (finWord g))
    (hleft : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.left = fun _ => none)
    (hleftPos : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.left = 0)
    (hkeep : ∀ i, i ∉ Set.range (replayWeightInput kw ki ko) →
      i ∉ Set.range (replayWeightQuery kw ki ko) → i ∉ Set.range (replayKindInput kw ki ko) →
      i ∉ Set.range (replayKindQuery kw ki ko) → i ∉ Set.range (replayKindOutput kw ki ko) →
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
      inspected.tapes.workTapePos i = cfg.tapes.workTapePos i)
    (hheads : ∀ i, |inspected.tapes.workTapePos i| ≤ (radius : ℤ))
    (width : ℕ) (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko)
      inspected.tapes width)
    (tagged : gateVisitKind (compiledReplayLayout kw ki ko).gate inspected.tapes.inputSymbol
      inspected.tapes.workTapeSymbols inspected.topSym = .or) :
    let layout := compiledReplayLayout kw ki ko
    let tapes := layout.gate
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    let check := packedOrCheck tm query registers
    let machine := gateVisitCase tapes check .or
    let entry := Dispatch.start (gateVisitCase tapes check) .or inspected
    let fuel := 31 * count.size + 47 + clock
    let rest (guess : List Bool) := packedPrefixQueryReady (input := input) registers
      (finWord g) guess inspected.tapes.workTapes inspected.tapes.workTapePos
    let reply (guess : List Bool) :=
      let pre := frame (encPair encBits encBits (finWord g, guess))
      let words := Function.update (fun _ => []) (Fin.last ko)
        (encOption encBits (C.replayOrFrame g guess))
      embed query (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) words []))
        (rest guess).workTapes (rest guess).workTapePos
    let queryRadius := max 1 (max radius (frame (finWord g)).length) +
      (space + (replayWorkTapes kw ki ko - (ko + 1 + 1)))
    let bound := max (radius + (28 * count.size + 41)) queryRadius + (count.size + 3)
    let reset := replayVisitReset layout
    let resetClock := 2 * count.size + 1 +
      (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
    machine.HaltsWithin fuel entry ∧
      (∀ indices out, machine.runBranch entry indices = some out → out.Halted →
        ∃ guess suffix, guess.length = count.size ∧ indices = trace guess ++ suffix ∧
          let child := C.replayOrChild g guess
          out.stack = pendingGateBits (child.toList ++ pending) ∧
          out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
          out.tapes.workTapePos =
            (if child.isSome then Function.update (reply guess).workTapePos tapes.left
              (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
          out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
          (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i) ∧
          ReplayScratchWithin (compiledReplayLayout kw ki ko) out.tapes
            (replayOrScratchWidth count width) ∧
          out.tapes.workTapes tapes.guess =
            (fun z => tapeOfList (frame (finWord g) ++ guess) (z + (frame (finWord g)).length)) ∧
          out.tapes.workTapePos tapes.guess = -(frame (finWord g)).length ∧
          reset.HaltsWithin resetClock (Sequential.start reset out) ∧
          (∀ trace cleaned, reset.runBranch (Sequential.start reset out) trace = some cleaned →
            cleaned.Halted → cleaned.tapes.workTapeSymbols tapes.status = some child.isSome) ∧
          (child.isSome = true → ∃ trace cleaned,
            reset.runBranch (Sequential.start reset out) trace = some cleaned ∧ cleaned.Halted ∧
            ReplayVisitReady layout cleaned (child.toList ++ pending) next)) ∧
      (let successes := (machine.branches fuel entry).filter
        fun indices => (machine.runBranch entry indices).any
          (fun out => out.tapes.workTapeSymbols tapes.status == some true)
       ∃ branches : {child : Fin count // C.orChild g child} ≃ ↥successes,
        ∀ child, ∃ suffix out, (branches child).val = trace (finWord child.val) ++ suffix ∧
          machine.runBranch entry (branches child).val = some out ∧
          out.stack = pendingGateBits (child.val :: pending)) ∧
      ∀ trace out, machine.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (bound : ℤ) := by
  intro layout tapes query registers check machine entry fuel rest reply queryRadius bound
    reset resetClock
  obtain ⟨hblank, hzero, marks, hmarks, hraw⟩ :=
    compiledReplayVisit_or_entry cfg inspected g pending old next ready live hframe hleft hleftPos
      hkeep
  have hstatus : tapes.left ≠ tapes.status := by
    intro he
    have h := congrArg Fin.val he
    change 12 + (kw + 1 + 1) + (ki + 1 + 1) + ko = 2 at h
    omega
  have hqueryTrace (guess : List Bool) (hlen : guess.length = count.size) :
      let pre := frame (encPair encBits encBits (finWord g, guess))
      let init := InputPrefix.config pre (tm.initCfg (pre ++ input))
      let start : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool _ input :=
        ⟨embed query init (rest guess).workTapes (rest guess).workTapePos, pendingGateBits pending⟩
      ∃ trace, trace.length ≤ clock ∧
        (prefixQuery tm query).runBranch start trace =
          some ⟨reply guess, pendingGateBits pending⟩ := by
      dsimp only
      obtain ⟨_, hfuel, hc, _, trace, hr⟩ :=
        hquery guess hlen query (rest guess).workTapes (rest guess).workTapePos
          (pendingGateBits pending)
      exact ⟨trace, (hc.length_le hr).trans hfuel, hr⟩
  obtain ⟨hc, _, heffect, hbranches, hwork⟩ :=
    gateVisitCase_or_of_prefixQuery (input := input) tm query registers tapes rfl
      (replayOrQuery_separate kw ki ko) rfl rfl hstatus C g pending marks hmarks
      inspected.tapes.workTapes inspected.tapes.workTapePos hblank hzero clock hqueryTrace
  let raw := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], finWord g, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  let start : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input :=
    ⟨(embed registers raw inspected.tapes.workTapes inspected.tapes.workTapePos).withState
      (some ()), pendingGateBits pending⟩
  have hentry : Sequential.left (check.seq (transferOrAnswer tapes)) start = entry := by
    dsimp only [start]
    rw [← live.stack_eq, show embed registers raw _ _ = _ from hraw]
    simp only [Sequential.left, entry, Dispatch.start, gateVisitCase, seq_q₀,
      Cfg.mapState, Cfg.withState, Option.elim_some]
  change machine.HaltsWithin fuel (Sequential.left (check.seq (transferOrAnswer tapes)) start) at hc
  rw [hentry] at hc heffect hbranches hwork
  refine ⟨hc, ?_, hbranches, ?_⟩
  · intro indices out hr hh
    obtain ⟨guess, suffix, hlen, htrace, hstack, hflag, hpos, hinput, houtput, hwords⟩ :=
      heffect indices out hr hh
    obtain ⟨hscratch, hgWord, hgHead⟩ :=
      compiledReplayVisit_or_reply_scratch (Q := Q) C g guess hlen inspected out width hScratch
        hpos hwords
    have hreset := compiledReplayVisit_or_reset (Q := Q) C g guess hlen inspected out
      width pending next live tagged hscratch hgWord hgHead hpos hwords hstack hflag hinput houtput
    exact ⟨guess, suffix, hlen, htrace, hstack, hflag, hpos, hinput, houtput, hwords,
      hscratch, hgWord, hgHead, hreset⟩
  · have hs : ∀ i, |start.tapes.workTapePos i| ≤ (radius : ℤ) := by
      intro i
      change |(embed registers raw inspected.tapes.workTapes
        inspected.tapes.workTapePos).workTapePos i| ≤ _
      rw [show embed registers raw _ _ = _ from hraw]
      exact hheads i
    apply hwork (r := radius) (q := queryRadius) hs
    intro guess hlen indices out hr i
    let pre := frame (encPair encBits encBits (finWord g, guess))
    obtain ⟨_, _, hclock, hspace, _, _⟩ :=
      hquery guess hlen query (rest guess).workTapes (rest guess).workTapePos
        (pendingGateBits pending)
    have hpacked := packedPrefixQueryReady_abs_workTapePos_le (input := input)
      registers (finWord g) guess inspected.tapes.workTapes inspected.tapes.workTapePos hheads
    have hpos := prefixQuery_initial_abs_workTapePos_le (input := input)
      tm pre (frame_ne_nil _) query (rest guess).workTapes (rest guess).workTapePos hpacked
    exact prefixQuery_abs_workTapePos_le_of_space tm query hclock hspace hr i (hpos i)

private def replayNonOrHeads {G : Type} (tapes : GateVisitTapes k) (width : ℕ)
    (kind : GateKind G) (heads : Fin k → ℤ) : Fin k → ℤ :=
  match kind with
  | .and (.unary _) => Function.update heads tapes.left (width : ℤ)
  | .and (.binary _ _) =>
    Function.update (Function.update heads tapes.right (width : ℤ)) tapes.left (width : ℤ)
  | _ => heads

open MultiTapeTM in
/-- A leaf or AND case implements the deterministic online stack update. It changes
only the rejection flag and the head coordinates of the child frames it pushes. -/
private theorem gateVisitCase_nonOr_runBranch {Check S : Type} (tapes : GateVisitTapes k)
    (orCheck : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool S input) (kind : GateKind (Fin N)) (pending : List (Fin N))
    (hne : kind ≠ .or) (hstack : cfg.stack = pendingGateBits pending)
    (hflag : cfg.tapes.workTapeSymbols tapes.status = some true)
    (hsep : tapes.left ≠ tapes.right) (hsl : tapes.status ≠ tapes.left)
    (hsr : tapes.status ≠ tapes.right)
    (hlp : cfg.tapes.workTapePos tapes.left = 0) (hrp : cfg.tapes.workTapePos tapes.right = 0)
    (hl : cfg.tapes.workTapes tapes.left =
      tapeOfList (gateAnswerWord (.inr true) (kind.map fun c => (finWord c).reverse)))
    (hr : cfg.tapes.workTapes tapes.right =
      tapeOfList (gateAnswerWord (.inr false) (kind.map fun c => (finWord c).reverse))) :
    let tag := kind.map (fun _ => ())
    let machine := gateVisitCase tapes orCheck tag
    let entry := Dispatch.start (gateVisitCase tapes orCheck) tag cfg
    let result := replayGate kind (fun _ => false) none pending
    ∃ trace out, trace.length ≤ 2 * (N.size + 1) ∧
      machine.runBranch entry trace = some out ∧ out.Halted ∧
      out.stack = pendingGateBits (result.getD pending) ∧
      out.tapes.workTapeSymbols tapes.status = some result.isSome ∧
      out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
      (∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i) ∧
      out.tapes.workTapePos = replayNonOrHeads tapes N.size kind cfg.tapes.workTapePos := by
  let base : AuxPDA.Cfg k Bool Bool Unit input := ⟨cfg.tapes.withState (some ()), cfg.stack⟩
  have hread (tape : Fin k) (child : Fin N) (hp : cfg.tapes.workTapePos tape = 0)
      (hw : cfg.tapes.workTapes tape = tapeOfList (finWord child).reverse) :
      ∀ j ≤ N.size, base.tapes.workTapes tape (base.tapes.workTapePos tape + (j : ℤ)) =
        (finWord child).reverse[j]? := by
    intro j _
    change cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) = _
    rw [hp, hw, zero_add, tapeOfList_ofNat]
  cases kind with
  | or => exact (hne rfl).elim
  | leaf b =>
    obtain ⟨out, hrun, hhalt, hs, hf, hp, hin, hout, hw⟩ :=
      finishGateLeaf_runBranch tapes base b rfl
    refine ⟨[0], out, by change 1 ≤ _; omega, hrun, hhalt, ?_, ?_, hin, hout,
      fun i hi => hw i (Or.inr hi), hp⟩
    · cases b <;> simpa [replayGate] using hs.trans hstack
    · cases b
      · change out.tapes.workTapeSymbols tapes.status = some false
        simpa using hf
      · change out.tapes.workTapeSymbols tapes.status = some true
        have hb : base.tapes.workTapeSymbols tapes.status = some true := hflag
        simpa [hb] using hf
  | and children =>
    cases children with
    | unary child =>
      have hleft : cfg.tapes.workTapes tapes.left = tapeOfList (finWord child).reverse := hl
      obtain ⟨out, hrun, hhalt, hs, hw, hp, hin, hout⟩ :=
        pushGateFrame_runBranch tapes.left base child pending rfl hstack
          (hread tapes.left child hlp hleft)
      have hpos : out.tapes.workTapePos =
          Function.update cfg.tapes.workTapePos tapes.left (N.size : ℤ) := by
        simpa only [base, Cfg.withState, hlp, zero_add] using hp
      have hflag' : out.tapes.workTapeSymbols tapes.status = some true := by
        change out.tapes.workTapes tapes.status (out.tapes.workTapePos tapes.status) = _
        rw [hw, hpos, Function.update_of_ne hsl]
        exact hflag
      exact ⟨_, out, by simp, hrun, hhalt, hs, hflag', hin, hout,
        fun i _ => congrFun hw i, hpos⟩
    | binary left right =>
      have hleft : cfg.tapes.workTapes tapes.left = tapeOfList (finWord left).reverse := hl
      have hright : cfg.tapes.workTapes tapes.right = tapeOfList (finWord right).reverse := hr
      obtain ⟨out, hrun, hhalt, hs, hw, hp, hin, hout⟩ :=
        gateVisitCase_binary_runBranch tapes orCheck base left right pending rfl hstack hsep
          (hread tapes.left left hlp hleft) (hread tapes.right right hrp hright)
      have hpos : out.tapes.workTapePos =
          Function.update (Function.update cfg.tapes.workTapePos tapes.right (N.size : ℤ))
            tapes.left (N.size : ℤ) := by
        simpa only [base, Cfg.withState, hlp, hrp, zero_add] using hp
      have hflag' : out.tapes.workTapeSymbols tapes.status = some true := by
        change out.tapes.workTapes tapes.status (out.tapes.workTapePos tapes.status) = _
        rw [hw, hpos, Function.update_of_ne hsl, Function.update_of_ne hsr]
        exact hflag
      let trace := List.replicate (N.size + 1) 0 ++ List.replicate (N.size + 1) 0
      refine ⟨trace, out, by simp [trace, Nat.two_mul], ?_, hhalt, hs, hflag', hin, hout,
        fun i _ => congrFun hw i, hpos⟩
      have hentry : Dispatch.start (gateVisitCase tapes orCheck) (.and (.binary () ())) cfg =
          Sequential.left (pushWorkWord tapes.left) base := by
        simp only [Dispatch.start, gateVisitCase, seq_q₀, Sequential.left, base, Cfg.withState,
          Cfg.mapState, Option.elim_some]
      change (gateVisitCase tapes orCheck (.and (.binary () ()))).runBranch
        (Dispatch.start (gateVisitCase tapes orCheck) (.and (.binary () ())) cfg) trace = some out
      rw [hentry]
      exact hrun

open MultiTapeTM in
/-- Pushing a word leaves the head at its right boundary, where the reset sweep can start. -/
private theorem ReplayScratchWithin.moveHeadToEnd {State : Type}
    {layout : ReplayVisitLayout k} {cfg : Cfg k Bool State input}
    {width : ℕ} (h : ReplayScratchWithin layout cfg width)
    (i : Fin k) (word : List Bool) (hlen : word.length ≤ width)
    (ht : cfg.workTapes i = (fun z => tapeOfList word (z - layout.origin i))) :
    ReplayScratchWithin layout
      { cfg with workTapePos := (Function.update cfg.workTapePos i
          ((word.length : ℤ) + layout.origin i)) } width := by
  intro j hj
  change ReplayScratchWord (cfg.workTapes j) (Function.update cfg.workTapePos i
    ((word.length : ℤ) + layout.origin i) j) (layout.origin j) width
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    exact ⟨word, word.length, hlen, le_rfl, ht, rfl⟩
  · rw [Function.update_of_ne he]
    exact h j hj

open MultiTapeTM in
private theorem compiledReplayVisit_nonOr_scratch {kw ki ko count : ℕ} {State S : Type}
    (kind : GateKind (Fin count))
    (cfg : Cfg (replayWorkTapes kw ki ko) Bool State input)
    (out : Cfg (replayWorkTapes kw ki ko) Bool S input) (width : ℕ)
    (hscratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) cfg width) :
    let layout := compiledReplayLayout kw ki ko
    let tapes := layout.gate
    let words := kind.map (fun c => (finWord c).reverse)
    cfg.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) words) →
    cfg.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) words) →
    (∀ i, i ≠ tapes.status → out.workTapes i = cfg.workTapes i) →
    out.workTapePos = replayNonOrHeads tapes count.size kind cfg.workTapePos →
    ReplayScratchWithin layout out (max width count.size) := by
  intro layout tapes words hl hr hwork hpos
  let cap := max width count.size
  have hs : ReplayScratchWithin layout cfg cap :=
    fun i hi => (hscratch i hi).mono (le_max_left _ _)
  have hlOrigin : layout.origin tapes.left = 0 :=
    ((compiledReplayLayout_query_scratch kw ki ko).2.2 (Fin.last ko)).2
  have hrOrigin : layout.origin tapes.right = 0 := by
    change layout.origin (replayRegister kw ki ko 10) = 0
    simp [layout, compiledReplayLayout, replayRegister, replayWeightQuery, replayKindQuery,
      replayOrQuery, Fin.ext_iff]
    omega
  have hleft (c : Fin count) (ht : cfg.workTapes tapes.left = tapeOfList (finWord c).reverse) :
      ReplayScratchWithin layout
        { cfg with workTapePos := Function.update cfg.workTapePos tapes.left (count.size : ℤ) }
        cap := by
    have hw : cfg.workTapes tapes.left =
        (fun z => tapeOfList (finWord c).reverse (z - layout.origin tapes.left)) := by
      rw [hlOrigin]
      simpa only [sub_zero] using ht
    simpa only [List.length_reverse, length_finWord, hlOrigin, add_zero] using
      hs.moveHeadToEnd tapes.left (finWord c).reverse
        (by rw [List.length_reverse, length_finWord]; exact le_max_right _ _) hw
  have hheads : ReplayScratchWithin layout
      { cfg with workTapePos := replayNonOrHeads tapes count.size kind cfg.workTapePos } cap := by
    cases kind with
    | leaf _ => exact hs
    | or => exact hs
    | and children =>
      cases children with
      | unary c => exact hleft c hl
      | binary l r =>
        have hw : cfg.workTapes tapes.right =
            (fun z => tapeOfList (finWord r).reverse (z - layout.origin tapes.right)) := by
          rw [hrOrigin]
          have ht : cfg.workTapes tapes.right = tapeOfList (finWord r).reverse := hr
          simpa only [sub_zero] using ht
        let moved : Cfg (replayWorkTapes kw ki ko) Bool State input :=
          { cfg with workTapePos := Function.update cfg.workTapePos tapes.right (count.size : ℤ) }
        have hm : ReplayScratchWithin layout moved cap := by
          simpa only [moved, List.length_reverse, length_finWord, hrOrigin, add_zero] using
            hs.moveHeadToEnd tapes.right (finWord r).reverse
              (by rw [List.length_reverse, length_finWord]; exact le_max_right _ _) hw
        have hleft' : moved.workTapes tapes.left =
            (fun z => tapeOfList (finWord l).reverse (z - layout.origin tapes.left)) := by
          rw [hlOrigin]
          have h : moved.workTapes tapes.left = tapeOfList (finWord l).reverse := hl
          simpa only [sub_zero] using h
        simpa only [replayNonOrHeads, moved, List.length_reverse, length_finWord,
          hlOrigin, add_zero] using hm.moveHeadToEnd tapes.left (finWord l).reverse
            (by rw [List.length_reverse, length_finWord]; exact le_max_right _ _) hleft'
  intro i hi
  have hstatus : i ≠ tapes.status := by
    intro h
    exact layout.scratch_separate _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (h ▸ hi)
  change ReplayScratchWord (out.workTapes i) (out.workTapePos i) (layout.origin i) cap
  rw [hwork i hstatus, hpos]
  exact hheads i hi

private theorem replayNonOrHeads_apply_of_ne {G : Type} (tapes : GateVisitTapes k) (width : ℕ)
    (kind : GateKind G) (heads : Fin k → ℤ) (i : Fin k)
    (hl : i ≠ tapes.left) (hr : i ≠ tapes.right) :
    replayNonOrHeads tapes width kind heads i = heads i := by
  cases kind with
  | leaf _ => rfl
  | or => rfl
  | and children =>
    cases children with
    | unary _ => exact Function.update_of_ne hl _ _
    | binary _ _ => simp only [replayNonOrHeads, Function.update_of_ne hl,
        Function.update_of_ne hr]

open MultiTapeTM in
/-- The deterministic cases push their children in the online replay order, preserve the
guess word, and clear their scratch with the same reset used after an OR case. -/
private theorem compiledReplayVisit_nonOr_case {kw ki ko count : ℕ} {Check S : Type}
    (check : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool Check)
    (kind : GateKind (Fin count)) (hne : kind ≠ .or) (pending : List (Fin count))
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (next : ReplayWeightState) (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko)
      inspected pending next)
    (tagged : gateVisitKind (compiledReplayLayout kw ki ko).gate inspected.tapes.inputSymbol
      inspected.tapes.workTapeSymbols inspected.topSym = kind.map (fun _ => ()))
    (hlp : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.left = 0)
    (hrp : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.right = 0)
    (hl : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.left =
      tapeOfList (gateAnswerWord (.inr true) (kind.map fun c => (finWord c).reverse)))
    (hr : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.right =
      tapeOfList (gateAnswerWord (.inr false) (kind.map fun c => (finWord c).reverse)))
    (guess : List Bool) (hglen : guess.length = count.size)
    (hguess : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.guess =
      tapeOfList guess)
    (hguessPos : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.guess = 0)
    (width radius : ℕ)
    (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) inspected.tapes width)
    (hheads : ∀ i, |inspected.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let layout := compiledReplayLayout kw ki ko
    let tapes := layout.gate
    let tag := kind.map (fun _ => ())
    let cases := gateVisitCase tapes check
    let machine := cases tag
    let entry := Dispatch.start cases tag inspected
    let result := replayGate kind (fun _ => false) none pending
    let fuel := 2 * (count.size + 1)
    let reset := replayVisitReset layout
    let resetClock := 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2)
    machine.HaltsWithin fuel entry ∧
      (∀ trace out, machine.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius + fuel : ℕ)) ∧
      ∃ trace out, machine.branches fuel entry = {trace} ∧
        machine.runBranch entry trace = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (result.getD pending) ∧
        out.tapes.workTapeSymbols tapes.status = some result.isSome ∧
        reset.HaltsWithin resetClock (Sequential.start reset out) ∧
        (∀ indices cleaned, reset.runBranch (Sequential.start reset out) indices = some cleaned →
          cleaned.Halted → cleaned.tapes.workTapeSymbols tapes.status = some result.isSome) ∧
        ∀ carried, result = some carried →
          ∃ indices cleaned,
            reset.runBranch (Sequential.start reset out) indices = some cleaned ∧ cleaned.Halted ∧
            ReplayVisitReady layout cleaned carried next := by
  intro layout tapes tag cases machine entry result fuel reset resetClock
  have ho : 12 ≤ tapes.left.val := by
    change 12 ≤ 12 + (kw + 1 + 1) + (ki + 1 + 1) + ko
    omega
  have hor : tapes.right.val = 10 := rfl
  have hflag : tapes.status.val = 2 := rfl
  have hneChild (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 10) :
      i ≠ tapes.left ∧ i ≠ tapes.right := by
    constructor <;> intro h <;> have ht := congrArg Fin.val h <;> omega
  have hsep : tapes.left ≠ tapes.right := by
    intro h
    have ht := congrArg Fin.val h
    omega
  obtain ⟨hsL, hsR⟩ := hneChild tapes.status (by omega)
  obtain ⟨trace, out, hlen, hrun, hh, hstack, hoflag, hp, hout, hwork, hpos⟩ :=
    gateVisitCase_nonOr_runBranch tapes check inspected kind pending hne live.stack_eq live.success
      hsep hsL hsR hlp hrp hl hr
  have hneTag : tag ≠ .or := by
    intro he
    cases kind with
    | leaf _ => contradiction
    | and _ => contradiction
    | or => exact hne rfl
  have hd := gateVisitCase_actions_length_le_one (input := input) tapes check tag hneTag
  have hc := (machine.haltsWithin_of_runBranch_of_actions_length_le_one hd hrun hh).mono hlen
  have hhead (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 10) :
      out.tapes.workTapePos i = inspected.tapes.workTapePos i := by
    obtain ⟨hL, hR⟩ := hneChild i hi
    rw [hpos, replayNonOrHeads_apply_of_ne tapes count.size kind _ i hL hR]
  have ht (i : Fin 3) :
      out.tapes.workTapeSymbols (tapes.tagBits i) =
        inspected.tapes.workTapeSymbols (tapes.tagBits i) := by
    have hv : (tapes.tagBits i).val = 7 + i.val := rfl
    have hneFlag : tapes.tagBits i ≠ tapes.status := by
      intro h
      have he := congrArg Fin.val h
      omega
    change out.tapes.workTapes (tapes.tagBits i) (out.tapes.workTapePos _) = _
    rw [hwork _ hneFlag, hhead _ (by omega)]
    rfl
  have hmode : Dispatch.selected (replayVisitWasOr layout) out = false := by
    have he : gateVisitKind tapes out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
        tag := by
      change gateVisitKind tapes inspected.tapes.inputSymbol inspected.tapes.workTapeSymbols
        inspected.topSym = tag at tagged
      unfold gateVisitKind at tagged ⊢
      rw [ht 0, ht 1, ht 2]
      exact tagged
    change (match gateVisitKind tapes out.tapes.inputSymbol out.tapes.workTapeSymbols
        out.topSym with | .or => true | _ => false) = false
    rw [he]
    cases htag : tag with
    | leaf _ => rfl
    | and _ => rfl
    | or => exact (hneTag htag).elim
  have hguessDone : out.tapes.workTapes tapes.guess = tapeOfList guess := by
    have he : tapes.guess ≠ tapes.status := by
      intro h
      have h' := congrArg Fin.val h
      change 1 = 2 at h'
      contradiction
    exact (hwork _ he).trans hguess
  have hguessDonePos : out.tapes.workTapePos tapes.guess = 0 :=
    (hhead _ (show (1 : ℕ) < 10 by decide)).trans hguessPos
  have houtScratch := compiledReplayVisit_nonOr_scratch kind inspected.tapes out.tapes width
    hScratch hl hr hwork hpos
  obtain ⟨hreset, hstatus, hready⟩ := replayVisitReset_of_scratchWithin layout out none
    hmode guess hglen hguessDone hguessDonePos (max width count.size) houtScratch
  refine ⟨hc, fun js target hrun' i =>
    abs_workTapePos_le_of_length_le hrun' hheads (hc.length_le hrun') i, trace, out, ?_,
    hrun, hh, hstack, hoflag, hreset, ?_, ?_⟩
  · exact machine.branches_eq_singleton_of_actions_length_le_one hd hrun hh hlen
  · exact fun indices cleaned ht hh' => (hstatus indices cleaned ht hh').trans hoflag
  · intro carried hcarried
    apply hready carried next
    have hframeNe : tapes.frame ≠ tapes.status := by
      intro h
      have he := congrArg Fin.val h
      change 0 = 2 at he
      contradiction
    have hweightNe : layout.weight ≠ tapes.status := by
      intro h
      have he := congrArg Fin.val h
      change 3 = 2 at he
      contradiction
    obtain ⟨word, hlenWord, hw⟩ := live.frame_word
    refine ⟨?_, ?_, hp.trans live.input_pos, hout.trans live.output_nil,
      ⟨word, hlenWord, (hwork _ hframeNe).trans hw⟩,
      (hhead _ (show (0 : ℕ) < 10 by decide)).trans live.frame_pos,
      (hwork _ hweightNe).trans live.weight_word,
      (hhead _ (show (3 : ℕ) < 10 by decide)).trans live.weight_pos,
      (hhead tapes.status (by omega)).trans live.status_pos⟩
    · change out.stack = pendingGateBits (result.getD pending) at hstack
      rw [hcarried] at hstack
      exact hstack
    · change out.tapes.workTapeSymbols tapes.status = some result.isSome at hoflag
      rw [hcarried] at hoflag
      exact hoflag

open MultiTapeTM in
/-- Popping, querying, dispatching, and resetting a deterministic gate gives one complete
native visit. The final flag agrees with the online step, and an accepted step is ready
to replay the new pending stack. -/
private theorem compiledReplayVisit_nonOr_runBranch {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo) (g : Fin count) (pending : List (Fin count))
    (kind : GateKind (Fin count)) (hne : kind ≠ .or)
    (old next : ReplayWeightState) (clockW spaceW clockI spaceI : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encPair encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits (kind.map fun child => (finWord child).reverse)) clockI spaceI)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let result := replayGate kind (fun _ => false) none pending
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let answer := kind.map fun child => (finWord child).reverse
    let width := (frame (encPair encBits encBits (gate, oldWord))).length + newWord.length +
      (frame gate).length + replayGateAnswerScratchWidth answer
    let popClock := 2 * count.size + 3
    let preludeClock := replayWeightPreparationSteps gate oldWord + clockW +
      replayWeightInstallationSteps gate oldWord newWord +
      (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits answer).length + 80))
    let caseClock := 2 * (count.size + 1)
    let resetClock := 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2)
    let time := popClock + (preludeClock + (caseClock + 1)) + resetClock
    let radiusW := replayWeightHeadBound gate oldWord newWord
      (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    let radiusI := replayInspectionHeadBound gate answer radiusW
      (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
    let radius := max (1 + popClock) (radiusI + caseClock) + resetClock
    body.HaltsWithin time entry ∧
      (∀ trace out, body.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ∃ trace out, body.branches time entry = {trace} ∧ body.runBranch entry trace = some out ∧
        out.Halted ∧ out.tapes.workTapeSymbols layout.gate.status = some result.isSome ∧
        ∀ carried, result = some carried → ReplayVisitReady layout out carried next := by
  intro layout body entry result gate oldWord newWord answer width popClock preludeClock caseClock
    resetClock time radiusW radiusI radius
  obtain ⟨popTrace, preTrace, inspected, hpopLen, hpreLen, htag, hlive, hScratch, _,
    hlp, hrp, hl, hr, hheads, ⟨guess, hguessLen, hguess, hguessPos⟩, _, happend, hcases⟩ :=
    compiledReplayVisit_dispatch weightTM kindTM orTM g pending old next answer clockW spaceW
      clockI spaceI hweight hkind cfg ready hstate
  have htagMap : answer.map (fun _ => ()) = kind.map (fun _ => ()) := by
    cases kind with
    | leaf _ => rfl
    | or => rfl
    | and c => cases c <;> rfl
  rw [htagMap] at htag happend hcases
  let weight := advanceNativeReplayWeight weightTM (replayWeightQuery kw ki ko)
    (replayWeightInput kw ki ko) (replayWeightOutput kw ki ko)
  let inspect := inspectGateAnswer kindTM (replayKindQuery kw ki ko) (replayKindInput kw ki ko)
    (replayKindOutput kw ki ko)
  let check := packedOrCheck orTM (replayOrQuery kw ki ko) (replayOrInput kw ki ko)
  let reset := replayVisitReset layout
  let visit := gateVisit layout.gate (weight.seq inspect) check
  let visitStart := Sequential.left ((weight.seq inspect).seq
    (dispatch (gateVisitCase layout.gate check) (gateVisitKind layout.gate)))
      (Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg)
  obtain ⟨hcase, hcasePos, suffix, done, hsingle, hrun, hhalt, _, hflag, hreset,
    hresetFlag, hresetReady⟩ :=
    compiledReplayVisit_nonOr_case check kind hne pending inspected next hlive htag
      hlp hrp hl hr guess hguessLen hguess hguessPos width radiusI hScratch hheads
  obtain ⟨hbranches, hvisit, hvisitPos⟩ := hcases caseClock
  let fuel := popTrace.length + (preTrace.length + (caseClock + 1))
  let before := popTrace ++ preTrace ++ 0 :: suffix
  let mid := Sequential.right
    (First := Unit ⊕ RewindWorkState)
    (Sequential.right (First := (fun {State : Type} (_ : CountingAuxPDA _ Bool Bool State) =>
      State) (weight.seq inspect)) (Dispatch.embed (kind.map (fun _ => ())) done))
  have hmid : mid.Halted :=
    Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr hhalt))
  have hrunVisit : visit.runBranch visitStart before = some mid := happend suffix done hrun
  have hvisitClock : visit.HaltsWithin fuel visitStart := hvisit hcase
  have hb : visit.branches fuel visitStart = {before} := by
    change visit.branches (popTrace.length + (preTrace.length + (caseClock + 1))) visitStart = _
    rw [hbranches, hsingle, Finset.image_singleton]
  have hvisitReset (js out) (hx : visit.runBranch visitStart js = some out)
      (ho : out.Halted) : reset.HaltsWithin resetClock (Sequential.start reset out) := by
    have hmem := (visit.mem_branches_iff visitStart fuel js).mpr
      ⟨hvisitClock.length_le hx, out, hx, ho⟩
    rw [hb, Finset.mem_singleton] at hmem
    rw [hmem, hrunVisit, Option.some.injEq] at hx
    subst out
    exact hreset
  obtain ⟨hclock, ⟨e, he⟩, hspace⟩ := nativeReplayVisit_branches layout weight inspect check
    visitStart hvisitClock hvisitReset
  have hentry : Sequential.left reset visitStart = entry := by
    simp only [visitStart, entry, body, compiledReplayVisit, nativeReplayVisit, gateVisit,
      popGateRegister, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState, hstate,
      Option.elim_some]
  let base : ↥(visit.branches fuel visitStart) := ⟨before, by rw [hb]; simp⟩
  obtain ⟨m, after, final, hm, hmh, ha, hf, hconcat⟩ := he base
  change visit.runBranch visitStart before = some m at hm
  rw [hrunVisit, Option.some.injEq] at hm
  subst m
  have hrunFull : body.runBranch entry (e base).val = some (Sequential.right final) := by
    rw [← hentry, hconcat]
    exact Sequential.runBranch_append visit reset hrunVisit hmid ha
  have hclockBound : fuel + resetClock ≤ time := by
    dsimp only [fuel, time]
    exact Nat.add_le_add_right
      (Nat.add_le_add hpopLen (Nat.add_le_add_right hpreLen _)) _
  have hbranchesFull : body.branches (fuel + resetClock) entry = {(e base).val} := by
    rw [← hentry]
    ext js
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      let b := e.symm ⟨js, hj⟩
      have hb' : b = base := by
        apply Subtype.ext
        have h := congrArg (fun set : Finset (List ℕ) => b.val ∈ set) hb
        exact Finset.mem_singleton.mp (h.mp b.property)
      exact congrArg Subtype.val ((e.apply_symm_apply ⟨js, hj⟩).symm.trans (congrArg e hb'))
    · rintro rfl
      exact (e base).property
  rw [hentry] at hclock hspace
  refine ⟨hclock.mono hclockBound, ?_, (e base).val, Sequential.right final,
    (hclock.branches_eq hclockBound).trans hbranchesFull, hrunFull,
    Option.map_eq_none_iff.mpr hf,
    hresetFlag after final ha hf, ?_⟩
  · intro trace out hrun i
    have hb := hspace (hvisitPos (Nat.le_add_right radiusI caseClock) hcasePos) trace out hrun i
    have hle := Nat.add_le_add_right
      (max_le_max (Nat.add_le_add_left hpopLen 1) (le_refl (radiusI + caseClock))) resetClock
    exact hb.trans (Int.ofNat_le.mpr hle)
  · intro carried hresult
    obtain ⟨indices, cleaned, hr, hh, hready⟩ := hresetReady carried hresult
    change reset.runBranch (Sequential.start reset mid) indices = some cleaned at hr
    have heq := runBranch_unique_of_actions_length_le_one reset
      (replayVisitReset_actions_length_le_one layout) hr ha hh hf
    rw [heq, ha, Option.some.injEq] at hr
    subst cleaned
    exact ⟨⟨hready.stack_eq, hready.success, hready.input_pos, hready.output_nil, hready.frame_word,
      hready.frame_pos, hready.weight_word, hready.weight_pos, hready.status_pos⟩,
      hready.guess_word, hready.guess_pos, hready.scratch_blank, hready.scratch_pos⟩

/-- The successful branches of a visit realize exactly the online stack update. For a legal
choice, the resulting pending stack identifies a unique native occurrence trace. -/
private structure ReplayVisitCorrect {State : Type} (layout : ReplayVisitLayout k)
    (body : CountingAuxPDA k Bool Bool State) (entry : AuxPDA.Cfg k Bool Bool State input)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (g : Fin N) (pending : List (Fin N)) (weight : ReplayWeightState) : Prop where
  sound : ∀ trace out, body.runBranch entry trace = some out → out.Halted →
    out.tapes.workTapeSymbols layout.gate.status = some true →
    ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
      some next ∧ ReplayVisitReady layout out next weight
  complete : ∀ choice next,
    replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
    ∃! trace, ∃ out, body.runBranch entry trace = some out ∧ out.Halted ∧
      ReplayVisitReady layout out next weight

private theorem replayVisitCorrect_of_traceEquiv {State A : Type} (layout : ReplayVisitLayout k)
    (body : CountingAuxPDA k Bool Bool State) (entry : AuxPDA.Cfg k Bool Bool State input)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (g : Fin N) (pending : List (Fin N)) (weight : ReplayWeightState)
    {fuel : ℕ} (hclock : body.HaltsWithin fuel entry)
    (target : A → List (Fin N)) (hinj : Function.Injective target)
    (hlegal : ∀ a, ∃ choice, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice
      pending = some (target a))
    (hcover : ∀ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice
      pending = some next → ∃ a, target a = next) :
    let successes := (body.branches fuel entry).filter fun trace =>
      (body.runBranch entry trace).any (fun out =>
        out.tapes.workTapeSymbols layout.gate.status == some true)
    ∀ e : A ≃ ↥successes,
      (∀ a, ∃ out, body.runBranch entry (e a).val = some out ∧ out.Halted ∧
        ReplayVisitReady layout out (target a) weight) →
      ReplayVisitCorrect layout body entry C g pending weight := by
  intro successes e he
  have recover (trace out) (hr : body.runBranch entry trace = some out) (hh : out.Halted)
      (hf : out.tapes.workTapeSymbols layout.gate.status = some true) :
      ∃ a, (e a).val = trace ∧ ReplayVisitReady layout out (target a) weight := by
    have hm : trace ∈ successes := by
      apply Finset.mem_filter.mpr
      refine ⟨(body.mem_branches_iff entry fuel trace).mpr
        ⟨hclock.length_le hr, out, hr, hh⟩, ?_⟩
      simp [hr, hf]
    let a := e.symm ⟨trace, hm⟩
    have htrace : (e a).val = trace :=
      congrArg (fun b : ↥successes => b.val) (e.apply_symm_apply ⟨trace, hm⟩)
    obtain ⟨final, ht, _, hready⟩ := he a
    rw [htrace, hr, Option.some.injEq] at ht
    subst final
    exact ⟨a, htrace, hready⟩
  constructor
  · intro trace out hr hh hf
    obtain ⟨a, _, hrdy⟩ := recover trace out hr hh hf
    obtain ⟨c, hc⟩ := hlegal a
    exact ⟨c, target a, hc, hrdy⟩
  · intro choice next hstep
    obtain ⟨a, ha⟩ := hcover choice next hstep
    obtain ⟨out, hr, hh, hrdy⟩ := he a
    refine ⟨(e a).val, ⟨out, hr, hh, ha ▸ hrdy⟩, ?_⟩
    rintro other ⟨out', hr', hh', hrdy'⟩
    obtain ⟨b, hb, hready⟩ := recover other out' hr' hh' hrdy'.success
    have heq := pendingGateBits_injective (hready.stack_eq.symm.trans hrdy'.stack_eq)
    have hba : b = a := hinj (heq.trans ha.symm)
    simpa only [hba] using hb.symm

private theorem replayGate_nonOr_eq {G : Type} (kind : GateKind G) (hne : kind ≠ .or)
    (allow : G → Bool) (choice : Option G) (pending : List G) :
    replayGate kind allow choice pending =
      if choice.isSome then none else replayGate kind (fun _ => false) none pending := by
  cases kind with
  | or => exact (hne rfl).elim
  | leaf b => cases b <;> cases choice <;> rfl
  | and children => cases children <;> cases choice <;> rfl

private theorem replayVisitCorrect_of_singleTrace {State : Type} (layout : ReplayVisitLayout k)
    (body : CountingAuxPDA k Bool Bool State) (entry : AuxPDA.Cfg k Bool Bool State input)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (g : Fin N) (pending : List (Fin N)) (weight : ReplayWeightState)
    (hne : C.kind g ≠ .or) {fuel : ℕ} (hclock : body.HaltsWithin fuel entry) :
    let result := replayGate (C.kind g) (fun _ => false) none pending
    (∃ trace out, body.branches fuel entry = {trace} ∧ body.runBranch entry trace = some out ∧
      out.Halted ∧ out.tapes.workTapeSymbols layout.gate.status = some result.isSome ∧
      ∀ carried, result = some carried → ReplayVisitReady layout out carried weight) →
    ReplayVisitCorrect layout body entry C g pending weight := by
  intro result h
  obtain ⟨trace, out, hb, hr, hh, hf, hready⟩ := h
  have onlyTrace (other final) (hr' : body.runBranch entry other = some final)
      (hf' : final.Halted) : other = trace := by
    have hm := (body.mem_branches_iff entry fuel other).mpr
      ⟨hclock.length_le hr', final, hr', hf'⟩
    rwa [hb, Finset.mem_singleton] at hm
  constructor
  · intro other final ht hh' hflag
    obtain rfl := onlyTrace other final ht hh'
    rw [hr, Option.some.injEq] at ht
    subst final
    have hv : result.isSome = true := Option.some.inj (hf.symm.trans hflag)
    cases hsome : result with
    | none => simp [hsome] at hv
    | some next =>
      refine ⟨none, next, ?_, hready next hsome⟩
      rw [replayGate_nonOr_eq (C.kind g) hne]
      exact hsome
  · intro choice next hstep
    rw [replayGate_nonOr_eq (C.kind g) hne] at hstep
    have hsome : result = some next := by
      split at hstep
      · contradiction
      · exact hstep
    exact ⟨trace, ⟨out, hr, hh, hready next hsome⟩, fun other ⟨final, ht, hh', _⟩ =>
      onlyTrace other final ht hh'⟩

private noncomputable def replayFilterEquiv {α β : Type} {s : Finset α} {t : Finset β}
    (e : ↥s ≃ ↥t) (p : α → Bool) (q : β → Bool)
    (h : ∀ x : ↥s, p x.val = q (e x).val) :
    ↥(s.filter fun x => p x) ≃ ↥(t.filter fun y => q y) := by
  let source (x : ↥(s.filter fun x => p x)) : ↥s :=
    ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
  refine Equiv.ofBijective (fun x => ⟨(e (source x)).val, Finset.mem_filter.mpr
    ⟨(e (source x)).property, (h (source x)) ▸ (Finset.mem_filter.mp x.property).2⟩⟩) ?_
  constructor
  · intro x y hxy
    have he : e (source x) = e (source y) :=
      Subtype.ext (congrArg (fun z : ↥(t.filter fun y => q y) => z.val) hxy)
    exact Subtype.ext (congrArg (fun z : ↥s => z.val) (e.injective he))
  · intro y
    let b : ↥t := ⟨y.val, (Finset.mem_filter.mp y.property).1⟩
    let a := e.symm b
    have hab : e a = b := e.apply_symm_apply b
    have hp : p a.val := by
      rw [h a, hab]
      exact (Finset.mem_filter.mp y.property).2
    refine ⟨⟨a.val, Finset.mem_filter.mpr ⟨a.property, hp⟩⟩, Subtype.ext ?_⟩
    exact congrArg (fun z : ↥t => z.val) hab

open MultiTapeTM in
/-- The full compiled OR visit has one successful occurrence trace per actual child.
Its prelude, dispatch, and cleanup retain the choice and restore readiness on that child. -/
private theorem compiledReplayVisit_or_runBranches {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encPair encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits .or) clockI spaceI)
    (hor : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery orTM input (encPair encBits encBits (finWord g, guess))
        (encOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let answer : GateKind (List Bool) := .or
    let width := (frame (encPair encBits encBits (gate, oldWord))).length + newWord.length +
      (frame gate).length + replayGateAnswerScratchWidth answer
    let popClock := 2 * count.size + 3
    let preludeClock := replayWeightPreparationSteps gate oldWord + clockW +
      replayWeightInstallationSteps gate oldWord newWord +
      (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits answer).length + 80))
    let caseClock := 31 * count.size + 47 + clockO
    let resetClock := 2 * count.size + 1 +
      (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
    let time := popClock + (preludeClock + (caseClock + 1)) + resetClock
    let radiusW := replayWeightHeadBound gate oldWord newWord
      (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    let radiusI := replayInspectionHeadBound gate answer radiusW
      (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
    let queryRadius := max 1 (max radiusI (frame gate).length) +
      (spaceO + (replayWorkTapes kw ki ko - (ko + 1 + 1)))
    let radiusO := max (radiusI + (28 * count.size + 41)) queryRadius + (count.size + 3)
    let radius := max (1 + popClock) radiusO + resetClock
    let successes := (body.branches time entry).filter fun trace =>
      (body.runBranch entry trace).any (fun out =>
        out.tapes.workTapeSymbols layout.gate.status == some true)
    body.HaltsWithin time entry ∧
      (∀ trace out, body.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ∃ traces : {child : Fin count // C.orChild g child} ≃ ↥successes,
        ∀ child, ∃ out, body.runBranch entry (traces child).val = some out ∧
          out.Halted ∧ ReplayVisitReady layout out (child.val :: pending) next := by
  intro layout body entry gate oldWord newWord answer width popClock preludeClock caseClock
    resetClock time radiusW radiusI queryRadius radiusO radius successes
  obtain ⟨popTrace, preTrace, inspected, hpopLen, hpreLen, htag, hlive, hScratch, hframe,
    hlp, _, hl, _, hheads, _, hkeep, happend, hcases⟩ :=
    compiledReplayVisit_dispatch weightTM kindTM orTM g pending old next answer clockW spaceW
      clockI spaceI hweight hkind cfg ready hstate
  let weight := advanceNativeReplayWeight weightTM (replayWeightQuery kw ki ko)
    (replayWeightInput kw ki ko) (replayWeightOutput kw ki ko)
  let inspect := inspectGateAnswer kindTM (replayKindQuery kw ki ko) (replayKindInput kw ki ko)
    (replayKindOutput kw ki ko)
  let check := packedOrCheck orTM (replayOrQuery kw ki ko) (replayOrInput kw ki ko)
  let reset := replayVisitReset layout
  let visit := gateVisit layout.gate (weight.seq inspect) check
  let visitStart := Sequential.left ((weight.seq inspect).seq
    (dispatch (gateVisitCase layout.gate check) (gateVisitKind layout.gate)))
      (Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg)
  let visitEntry := Sequential.left reset visitStart
  let caseMachine := gateVisitCase layout.gate check .or
  let caseStart := Dispatch.start (gateVisitCase layout.gate check) .or inspected
  have hlBlank : inspected.tapes.workTapes layout.gate.left = fun _ => none := by
    simpa only [answer, gateAnswerWord, tapeOfList_nil] using hl
  obtain ⟨hcase, heffect, ⟨childrenToCase, hchildren⟩, hcasePos⟩ :=
    compiledReplayVisit_or_case orTM C g pending old next clockO spaceO radiusI hor cfg inspected
      ready hlive hframe hlBlank hlp hkeep hheads width hScratch htag
  obtain ⟨hbranches, hvisit, hvisitPos⟩ := hcases caseClock
  let fuel := popTrace.length + (preTrace.length + (caseClock + 1))
  let prefixTrace (suffix : List ℕ) := popTrace ++ preTrace ++ 0 :: suffix
  have hpref : Function.Injective prefixTrace := by
    intro a b h
    change (popTrace ++ preTrace) ++ 0 :: a = (popTrace ++ preTrace) ++ 0 :: b at h
    exact List.cons.inj (List.append_cancel_left h) |>.2
  let tagCase (done : (fun {S : Type}
      (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool S) =>
      AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input) caseMachine) :=
    Sequential.right (First := Unit ⊕ RewindWorkState)
      (Sequential.right (First := (fun {State : Type} (_ : CountingAuxPDA _ Bool Bool State) =>
        State) (weight.seq inspect)) (Dispatch.embed (State := GateCaseState _) .or done))
  have htagCase (out) (h : out.Halted) : (tagCase out).Halted :=
    Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr h))
  have hvisitReset (js out) (hx : caseMachine.runBranch caseStart js = some out)
      (ho : out.Halted) :
      reset.HaltsWithin resetClock (Sequential.start reset (tagCase out)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hreset, _, _⟩ := heffect js out hx ho
    exact hreset
  have hradius : radiusI ≤ radiusO := by
    dsimp only [radiusO]
    omega
  obtain ⟨hclock, hspace, traceEquiv, htrace⟩ := nativeReplayVisit_case_equiv
    layout weight inspect check visitStart caseMachine caseStart prefixTrace hpref tagCase
      htagCase (hvisit hcase) (hvisitPos hradius hcasePos) hbranches happend hvisitReset
  have hentry : visitEntry = entry := by
    simp only [visitEntry, visitStart, entry, body, compiledReplayVisit, nativeReplayVisit,
      gateVisit, popGateRegister, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
      hstate, Option.elim_some]
  have hclockBound : fuel + resetClock ≤ time := by
    dsimp only [fuel, time]
    exact Nat.add_le_add_right
      (Nat.add_le_add hpopLen (Nat.add_le_add_right hpreLen _)) _
  let acceptsCase (js : List ℕ) := (caseMachine.runBranch caseStart js).any
    (fun out => out.tapes.workTapeSymbols layout.gate.status == some true)
  let acceptsVisit (js : List ℕ) := (body.runBranch visitEntry js).any
    (fun out => out.tapes.workTapeSymbols layout.gate.status == some true)
  have hcorrespond (b : ↥(caseMachine.branches caseClock caseStart)) :
      acceptsCase b.val = acceptsVisit (traceEquiv b).val := by
    obtain ⟨_, out, hr, hh⟩ := (caseMachine.mem_branches_iff _ _ _).mp b.property
    obtain ⟨_, _, _, _, _, hflag, _, _, _, _, _, _, _, _, hresetFlag, _⟩ :=
      heffect b.val out hr hh
    obtain ⟨after, final, hclean, hfinal, _, hf⟩ := htrace b out hr hh
    change body.runBranch visitEntry (traceEquiv b).val = some (Sequential.right final) at hf
    dsimp only [acceptsCase, acceptsVisit]
    rw [hr, hf, Option.any_some, Option.any_some]
    change (out.tapes.workTapeSymbols layout.gate.status == some true) =
      (final.tapes.workTapeSymbols layout.gate.status == some true)
    rw [hflag, hresetFlag after final hclean hfinal]
  let lift := replayFilterEquiv traceEquiv acceptsCase acceptsVisit hcorrespond
  let childrenToVisit := childrenToCase.trans lift
  have haligned (child : {child : Fin count // C.orChild g child}) :
      ∃ out, body.runBranch visitEntry (childrenToVisit child).val = some out ∧ out.Halted ∧
        ReplayVisitReady layout out (child.val :: pending) next := by
    let b := childrenToCase child
    let source : ↥(caseMachine.branches caseClock caseStart) :=
      ⟨b.val, (Finset.mem_filter.mp b.property).1⟩
    obtain ⟨_, out, hr, hh⟩ := (caseMachine.mem_branches_iff _ _ _).mp source.property
    obtain ⟨_, caseOut, _, hc, hs⟩ := hchildren child
    change caseMachine.runBranch caseStart b.val = some caseOut at hc
    change caseMachine.runBranch caseStart b.val = some out at hr
    rw [hr, Option.some.injEq] at hc
    subst caseOut
    obtain ⟨guess, _, _, _, hstack, _, _, _, _, _, _, _, _, _, _, hready⟩ :=
      heffect b.val out hr hh
    have hchild : C.replayOrChild g guess = some child.val := by
      have he := pendingGateBits_injective (hstack.symm.trans hs)
      cases h : C.replayOrChild g guess with
      | none =>
        simp only [h, Option.toList_none, List.nil_append] at he
        have hv := congrArg List.length he
        simp at hv
      | some c => simpa only [h, Option.toList_some, List.singleton_append,
          List.cons.injEq, and_true, Option.some.injEq] using he
    obtain ⟨after, final, ha, hf, _, hfull⟩ := htrace source out hr hh
    obtain ⟨after', other, ha', hf', hready'⟩ := hready (by simp [hchild])
    change reset.runBranch (Sequential.start reset (tagCase out)) after' = some other at ha'
    have he := runBranch_unique_of_actions_length_le_one reset
      (replayVisitReset_actions_length_le_one layout) ha' ha hf' hf
    rw [he, ha, Option.some.injEq] at ha'
    subst other
    have hreadyFinal : ReplayVisitReady layout final (child.val :: pending) next := by
      simpa only [hchild, Option.toList_some, List.singleton_append] using hready'
    refine ⟨Sequential.right final, hfull, Option.map_eq_none_iff.mpr hf,
      ⟨⟨hreadyFinal.stack_eq, hreadyFinal.success, hreadyFinal.input_pos, hreadyFinal.output_nil,
        hreadyFinal.frame_word, hreadyFinal.frame_pos, hreadyFinal.weight_word,
        hreadyFinal.weight_pos, hreadyFinal.status_pos⟩, hreadyFinal.guess_word,
        hreadyFinal.guess_pos, hreadyFinal.scratch_blank, hreadyFinal.scratch_pos⟩⟩
  let Accepting (start : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool _ input)
      (branches : Finset (List ℕ)) : Prop :=
    ∃ traces : {child : Fin count // C.orChild g child} ≃ ↥(branches.filter fun trace =>
        (body.runBranch start trace).any (fun out =>
          out.tapes.workTapeSymbols layout.gate.status == some true)),
      ∀ child, ∃ out, body.runBranch start (traces child).val = some out ∧ out.Halted ∧
        ReplayVisitReady layout out (child.val :: pending) next
  have haccept : Accepting visitEntry (body.branches (fuel + resetClock) visitEntry) :=
    ⟨childrenToVisit, haligned⟩
  have hlarge : Accepting visitEntry (body.branches time visitEntry) :=
    (congrArg (Accepting visitEntry) (hclock.branches_eq hclockBound)).mpr haccept
  refine ⟨hentry ▸ hclock.mono hclockBound, ?_, ?_⟩
  · intro trace out hr i
    rw [← hentry] at hr
    have hle := Nat.add_le_add_right
      (max_le_max (Nat.add_le_add_left hpopLen 1) (le_refl radiusO)) resetClock
    exact (hspace trace out hr i).trans (Int.ofNat_le.mpr hle)
  · exact (congrArg (fun start => Accepting start (body.branches time start)) hentry).mp hlarge

private structure ReplayVisitBounds where
  scratchWidth : ℕ
  popClock : ℕ
  preludeClock : ℕ
  caseClock : ℕ
  resetClock : ℕ
  inspectionRadius : ℕ
  caseRadius : ℕ

private def ReplayVisitBounds.clock (b : ReplayVisitBounds) : ℕ :=
  b.popClock + (b.preludeClock + (b.caseClock + 1)) + b.resetClock

private def ReplayVisitBounds.radius (b : ReplayVisitBounds) : ℕ :=
  max (1 + b.popClock) b.caseRadius + b.resetClock

open MultiTapeTM in
private def compiledReplayVisitBounds (kw ki ko count : ℕ) (gate oldWord newWord : List Bool)
    (answer : GateKind (List Bool)) (clockW spaceW clockI spaceI clockO spaceO : ℕ) :
    ReplayVisitBounds :=
  let layout := compiledReplayLayout kw ki ko
  let width := (frame (encPair encBits encBits (gate, oldWord))).length + newWord.length +
    (frame gate).length + replayGateAnswerScratchWidth answer
  let popClock := 2 * count.size + 3
  let preludeClock := replayWeightPreparationSteps gate oldWord + clockW +
    replayWeightInstallationSteps gate oldWord newWord +
    (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits answer).length + 80))
  let caseClock := 31 * count.size + 47 + clockO
  let resetClock := 2 * count.size + 1 +
    (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
  let radiusW := replayWeightHeadBound gate oldWord newWord
    (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
  let radiusI := replayInspectionHeadBound gate answer radiusW
    (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
  let queryRadius := max 1 (max radiusI (frame gate).length) +
    (spaceO + (replayWorkTapes kw ki ko - (ko + 1 + 1)))
  let radiusO := max (radiusI + (28 * count.size + 41)) queryRadius + (count.size + 3)
  ⟨width, popClock, preludeClock, caseClock, resetClock, radiusI, radiusO⟩

private def replayVisitOverhead (kw ki ko count width : ℕ) : ℕ :=
  (350 + (compiledReplayLayout kw ki ko).scratch.length * 75 +
    replayWorkTapes kw ki ko * 3) * (count.size + width + 1)

open MultiTapeTM in
/-- Fixed-width identifiers and a common accumulator word width give one overhead bound
for all visits, independently of the visited gate and of the current total. -/
private theorem compiledReplayVisitBounds_le {kw ki ko count width : ℕ}
    (g : Fin count) (kind : GateKind (Fin count)) (oldWord newWord : List Bool)
    (hold : oldWord.length ≤ width) (hnew : newWord.length ≤ width)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ) :
    let bounds := compiledReplayVisitBounds kw ki ko count (finWord g) oldWord newWord
      (kind.map fun child => (finWord child).reverse) clockW spaceW clockI spaceI clockO spaceO
    let overhead := replayVisitOverhead kw ki ko count width
    bounds.clock ≤ clockW + clockI + clockO + overhead ∧
      bounds.radius ≤ spaceW + spaceI + spaceO + overhead := by
  intro bounds overhead
  let gate := finWord g
  let answer := kind.map fun child => (finWord child).reverse
  let digits := count.size
  let tapes := replayWorkTapes kw ki ko
  let scratch := (compiledReplayLayout kw ki ko).scratch.length
  let span := digits + width + 1
  have he : overhead = 350 * span + scratch * (75 * span) + tapes * (3 * span) := by
    change (350 + scratch * 75 + tapes * 3) * span = _
    simp only [Nat.add_mul, Nat.mul_assoc]
  have hgate : gate.length = digits := length_finWord g
  have hframe : (frame gate).length = 2 * digits + 1 := by rw [length_frame, hgate]
  have hpair :
      (encPair encBits encBits (gate, oldWord)).length = 2 * digits + 1 + oldWord.length := by
    rw [length_encPair, encBits_apply, encBits_apply, hgate]
  have hanswer : (encGateKind encBits answer).length ≤ 3 * digits + 4 := by
    cases kind with
    | leaf b => change 2 ≤ _; omega
    | or => change 2 ≤ _; omega
    | and xs =>
      cases xs with
      | unary child =>
        change (finWord child).reverse.length + 1 + 1 + 1 ≤ _
        rw [List.length_reverse, length_finWord]
        omega
      | binary left right =>
        change (encPair encBits encBits ((finWord left).reverse, (finWord right).reverse)).length
          + 1 + 1 + 1 ≤ _
        simp only [length_encPair, encBits_apply, List.length_reverse, length_finWord]
        omega
  have hpart (left : Bool) : (gateAnswerWord (.inr left) answer).length ≤ digits := by
    cases kind with
    | leaf b => exact Nat.zero_le _
    | or => exact Nat.zero_le _
    | and xs =>
      cases xs <;> cases left <;>
        simp only [answer, GateKind.map, AndInputs.map, gateAnswerWord, Bool.false_eq_true,
          ite_false, ite_true, List.length_reverse, length_finWord, List.length_nil, Nat.zero_le,
          digits, le_refl]
  have hscratch : bounds.scratchWidth ≤ 11 * digits + 3 * width + 9 := by
    change (frame (encPair encBits encBits (gate, oldWord))).length + newWord.length +
      (frame gate).length + replayGateAnswerScratchWidth answer ≤ _
    rw [length_frame, hpair, hframe]
    unfold replayGateAnswerScratchWidth
    have := hpart true
    have := hpart false
    omega
  have hreset : bounds.resetClock ≤ 2 * digits + 3 + scratch * (75 * span) := by
    have hw : 4 * replayOrScratchWidth count bounds.scratchWidth + 5 ≤ 75 * span := by
      change 4 * (bounds.scratchWidth + (6 * digits + 3) + (digits + 1)) + 5 ≤ _
      dsimp only [span]
      omega
    have hm := Nat.mul_le_mul_left scratch hw
    change 2 * digits + 1 + (scratch * (4 * replayOrScratchWidth count bounds.scratchWidth + 5)
      + 2) ≤ _
    omega
  have hprepare : replayWeightPreparationSteps gate oldWord ≤ 22 * digits + 6 * width + 41 := by
    unfold replayWeightPreparationSteps
    rw [hgate, hframe, hpair]
    omega
  have hinstall : replayWeightInstallationSteps gate oldWord newWord ≤
      2 * digits + 6 * width + 17 := by
    unfold replayWeightInstallationSteps
    rw [hgate]
    omega
  have hprelude : bounds.preludeClock ≤ clockW + clockI + 120 * digits + 12 * width + 273 := by
    change replayWeightPreparationSteps gate oldWord + clockW +
      replayWeightInstallationSteps gate oldWord newWord +
      (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits answer).length + 80)) ≤ _
    rw [hgate]
    omega
  have hqueryW : spaceW + (tapes - (kw + 1 + 1)) ≤ spaceW + tapes :=
    Nat.add_le_add_left (Nat.sub_le _ _) _
  have hqueryI : spaceI + (tapes - (ki + 1 + 1)) ≤ spaceI + tapes :=
    Nat.add_le_add_left (Nat.sub_le _ _) _
  have hqueryO : spaceO + (tapes - (ko + 1 + 1)) ≤ spaceO + tapes :=
    Nat.add_le_add_left (Nat.sub_le _ _) _
  let radiusW := replayWeightHeadBound gate oldWord newWord (spaceW + (tapes - (kw + 1 + 1)))
  have hW : radiusW ≤ 24 * digits + 12 * width + 60 + spaceW + tapes := by
    unfold radiusW replayWeightHeadBound
    rw [hframe]
    omega
  have hI : bounds.inspectionRadius ≤ 120 * digits + 12 * width + 276 + spaceW + spaceI +
      2 * tapes := by
    change replayInspectionHeadBound gate answer radiusW (spaceI + (tapes - (ki + 1 + 1))) ≤ _
    unfold replayInspectionHeadBound
    rw [hgate]
    omega
  have hO : bounds.caseRadius ≤ 149 * digits + 12 * width + 320 + spaceW + spaceI +
      spaceO + 3 * tapes := by
    change max (bounds.inspectionRadius + (28 * digits + 41))
      (max 1 (max bounds.inspectionRadius (frame gate).length) +
        (spaceO + (tapes - (ko + 1 + 1)))) + (digits + 3) ≤ _
    rw [hframe]
    omega
  have hpop : bounds.popClock = 2 * digits + 3 := rfl
  have hcase : bounds.caseClock = 31 * digits + 47 + clockO := rfl
  have htapes : 3 * tapes ≤ tapes * (3 * span) := by
    have hspan : 3 ≤ 3 * span := by dsimp only [span]; omega
    simpa only [Nat.mul_comm 3 tapes] using Nat.mul_le_mul_left tapes hspan
  rw [he]
  constructor
  · unfold ReplayVisitBounds.clock
    dsimp only [span] at *
    omega
  · unfold ReplayVisitBounds.radius
    dsimp only [span] at *
    omega

open MultiTapeTM in
/-- A compiled visit realizes the online stack step for the actual gate kind. One clock
and one head bound cover the deterministic and nondeterministic cases. -/
private theorem compiledReplayVisit_correct {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encPair encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits ((C.kind g).map fun child => (finWord child).reverse)) clockI spaceI)
    (hor : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery orTM input (encPair encBits encBits (finWord g, guess))
        (encOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let answer := (C.kind g).map fun child => (finWord child).reverse
    let bounds := compiledReplayVisitBounds kw ki ko count gate oldWord newWord answer
      clockW spaceW clockI spaceI clockO spaceO
    body.HaltsWithin bounds.clock entry ∧
      (∀ trace out, body.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (bounds.radius : ℤ)) ∧
      ReplayVisitCorrect layout body entry C g pending next := by
  intro layout body entry gate oldWord newWord answer bounds
  by_cases hk : C.kind g = .or
  · have hkind' : ReplayBufferedQuery kindTM input (finWord g)
        (encGateKind encBits .or) clockI spaceI := by
      rw [hk] at hkind
      exact hkind
    obtain ⟨hc, hp, e, he⟩ := compiledReplayVisit_or_runBranches weightTM kindTM orTM C g pending
      old next clockW spaceW clockI spaceI clockO spaceO hweight hkind' hor cfg ready hstate
    refine ⟨?_, ?_, ?_⟩
    · simpa only [bounds, compiledReplayVisitBounds, ReplayVisitBounds.clock, answer, hk,
        GateKind.map] using hc
    · simpa only [bounds, compiledReplayVisitBounds, ReplayVisitBounds.radius, answer, hk,
        GateKind.map] using hp
    · let target (child : {child : Fin count // C.orChild g child}) := child.val :: pending
      refine replayVisitCorrect_of_traceEquiv layout body entry C g pending next hc target
        ?_ ?_ ?_ e he
      · intro a b h
        exact Subtype.ext (List.cons.inj h).1
      · intro child
        exact ⟨some child.val, by simp [hk, replayGate, child.property, target]⟩
      · intro choice carried hs
        rw [hk] at hs
        cases choice with
        | none => simp [replayGate] at hs
        | some child =>
          by_cases h : C.orChild g child
          · exact ⟨⟨child, h⟩, by simpa [replayGate, h, target] using hs⟩
          · simp [replayGate, h] at hs
  · obtain ⟨hc, hp, hsingle⟩ := compiledReplayVisit_nonOr_runBranch weightTM kindTM orTM g
      pending (C.kind g) hk old next clockW spaceW clockI spaceI hweight hkind cfg ready hstate
    let width := bounds.scratchWidth
    let detReset := 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2)
    have hwidth : max width count.size ≤ replayOrScratchWidth count width := by
      unfold replayOrScratchWidth
      exact max_le (by omega) (by omega)
    have hreset : detReset ≤ bounds.resetClock := by
      have hu : 4 * max width count.size + 5 ≤ 4 * replayOrScratchWidth count width + 5 := by
        omega
      have hm := Nat.mul_le_mul_left layout.scratch.length hu
      change 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2) ≤
        2 * count.size + 1 +
          (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
      omega
    have hfuel : 2 * (count.size + 1) ≤ bounds.caseClock := by
      change _ ≤ 31 * count.size + 47 + clockO
      omega
    have hspace : bounds.inspectionRadius + 2 * (count.size + 1) ≤ bounds.caseRadius := by
      change _ ≤ max (bounds.inspectionRadius + (28 * count.size + 41)) _ + (count.size + 3)
      omega
    have ht : bounds.popClock + (bounds.preludeClock + (2 * (count.size + 1) + 1)) +
        detReset ≤ bounds.clock :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add_right hfuel 1) bounds.preludeClock) bounds.popClock) hreset
    have hr : max (1 + bounds.popClock) (bounds.inspectionRadius + 2 * (count.size + 1)) +
        detReset ≤ bounds.radius :=
      Nat.add_le_add (max_le_max le_rfl hspace) hreset
    exact ⟨hc.mono ht, fun trace out h i =>
      (hp trace out h i).trans (Int.ofNat_le.mpr hr),
      replayVisitCorrect_of_singleTrace layout body entry C g pending next hk hc hsingle⟩

/-- Continue depth-first replay while the pending stack is nonempty and the status tape
still records success. Rejection stops the loop even when frames remain on the stack. -/
def replayLoopGuard (tapes : GateVisitTapes k) (_ : Option Bool)
    (work : Fin k → Option Bool) (top : Option Bool) : Bool :=
  (work tapes.status == some true) && top.isSome

private theorem replayLoopGuard_test_eq_true {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) :
    Loop.test (replayLoopGuard tapes) cfg = true ↔
      cfg.tapes.workTapeSymbols tapes.status = some true ∧ cfg.stack ≠ [] := by
  unfold Loop.test replayLoopGuard
  cases h : cfg.stack <;> simp [AuxPDA.Cfg.topSym, h]

/-- A replay loop with a verified per-visit clock is bounded by the total unfolding bound of its
initial pending stack. A successful visit must implement the online stack update and restore
the ready invariant. A rejecting visit needs no further stack invariant. -/
theorem replayLoop_haltsWithin {State : Type} (body : CountingAuxPDA k Bool Bool State)
    (tapes : GateVisitTapes k) (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → Prop)
    (hready : ∀ cfg pending, ready cfg pending →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (visitClock : ℕ)
    (hbody : ∀ cfg g pending, ready cfg (g :: pending) →
      body.HaltsWithin visitClock (Loop.enter body cfg))
    (hvisit : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
        out.tapes.workTapeSymbols tapes.status ≠ some true ∨
          ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
            some next ∧ ready out next)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (hcfg : ready cfg pending) :
    (body.repeatWhile (replayLoopGuard tapes)).HaltsWithin
      (C.pendingVisitBound pending * (visitClock + 1) + 1) (Loop.check cfg) := by
  classical
  let recover := Function.invFun (pendingGateBits (N := N))
  let valid (c : AuxPDA.Cfg k Bool Bool State input) :=
    c.tapes.workTapeSymbols tapes.status ≠ some true ∨ ready c (recover c.stack)
  let rank (c : AuxPDA.Cfg k Bool Bool State input) :=
    if c.tapes.workTapeSymbols tapes.status = some true then
      C.pendingVisitBound (recover c.stack) else 0
  have hrecover (c) (stack) (hr : ready c stack) : recover c.stack = stack := by
    rw [(hready c stack hr).1]
    exact Function.leftInverse_invFun pendingGateBits_injective stack
  have hrank (c) (stack) (hr : ready c stack) : rank c = C.pendingVisitBound stack := by
    simp only [rank, (hready c stack hr).2, ite_true, hrecover c stack hr]
  have hnonempty (c) (hv : valid c) (ht : Loop.test (replayLoopGuard tapes) c = true) :
      ∃ g rest, ready c (g :: rest) := by
    obtain ⟨hf, hs⟩ := (replayLoopGuard_test_eq_true tapes c).mp ht
    rcases hv with he | hv
    · exact (he hf).elim
    · cases h : recover c.stack with
      | nil =>
        rw [h] at hv
        exact (hs (hready c [] hv).1).elim
      | cons g rest =>
        exact ⟨g, rest, h ▸ hv⟩
  have hin : valid cfg := Or.inr ((hrecover cfg pending hcfg).symm ▸ hcfg)
  suffices (body.repeatWhile (replayLoopGuard tapes)).HaltsWithin
      (rank cfg * (visitClock + 1) + 1) (Loop.check cfg) by
    simpa only [hrank cfg pending hcfg] using this
  apply Loop.haltsWithin_of_rank body (replayLoopGuard tapes) valid rank visitClock _ _ cfg hin
  · intro c hc ht
    obtain ⟨g, rest, hr⟩ := hnonempty c hc ht
    rw [hrank c (g :: rest) hr]
    exact ⟨C.pendingVisitBound_pos_cons g rest, hbody c g rest hr⟩
  · intro c hc ht indices out hrun hout
    obtain ⟨g, rest, hr⟩ := hnonempty c hc ht
    rw [hrank c (g :: rest) hr]
    rcases hvisit c g rest hr indices out hrun hout with stop | ⟨choice, next, hstep, hn⟩
    · refine ⟨Or.inl stop, ?_⟩
      simpa only [rank, stop, ite_false] using C.pendingVisitBound_pos_cons g rest
    · refine ⟨Or.inr ((hrecover out next hn).symm ▸ hn), ?_⟩
      rw [hrank out next hn]
      exact C.pendingVisitBound_lt_of_replayGate hstep

/-- A common symmetric work-head bound for the visits bounds the space of the whole replay.
A rejecting exit can leave pending frames because the flag closes the loop. -/
theorem replayLoop_space_le {State : Type} (body : CountingAuxPDA k Bool Bool State)
    (tapes : GateVisitTapes k) (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → Prop)
    (radius : ℕ)
    (hready : ∀ cfg pending, ready cfg pending →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hentry : ∀ cfg pending, ready cfg pending →
      ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hprefix : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ))
    (hnext : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
        out.tapes.workTapeSymbols tapes.status ≠ some true ∨ ∃ next, ready out next)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N)) (hcfg : ready cfg pending)
    (p : (body.repeatWhile (replayLoopGuard tapes)).toAuxPDA.RunPath input)
    (hhead : p.head = Loop.check cfg) : p.space ≤ k * (2 * radius + 1) := by
  let cells : Fin k → Finset ℤ := fun _ => Finset.Icc (-(radius : ℤ)) (radius : ℤ)
  let valid (c : AuxPDA.Cfg k Bool Bool State input) :=
    (∃ pending, ready c pending) ∨
      (c.tapes.workTapeSymbols tapes.status ≠ some true ∧
        ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ))
  have hbound (c) (hv : valid c) : ∀ i, c.tapes.workTapePos i ∈ cells i := by
    intro i
    rcases hv with ⟨pending, hr⟩ | ⟨_, hr⟩
    · exact Finset.mem_Icc.mpr (abs_le.mp (hentry c pending hr i))
    · exact Finset.mem_Icc.mpr (abs_le.mp (hr i))
  have hactive (c) (hv : valid c) (ht : Loop.test (replayLoopGuard tapes) c = true) :
      ∃ g pending, ready c (g :: pending) := by
    obtain ⟨hflag, hstack⟩ := (replayLoopGuard_test_eq_true tapes c).mp ht
    rcases hv with ⟨pending, hr⟩ | ⟨hreject, _⟩
    · cases pending with
      | nil => exact (hstack (hready c [] hr).1).elim
      | cons g rest => exact ⟨g, rest, hr⟩
    · exact (hreject hflag).elim
  have hs := Loop.space_le_of_invariant body (replayLoopGuard tapes) valid cells hbound
    (fun c hv ht indices out hr i => by
      obtain ⟨g, rest, hg⟩ := hactive c hv ht
      exact Finset.mem_Icc.mpr (abs_le.mp (hprefix c g rest hg indices out hr i)))
    (fun c hv ht indices out hr hh => by
      obtain ⟨g, rest, hg⟩ := hactive c hv ht
      rcases hnext c g rest hg indices out hr hh with hn | hh'
      · exact Or.inr ⟨hn, hprefix c g rest hg indices out hr⟩
      · exact Or.inl hh')
    cfg (Or.inl ⟨pending, hcfg⟩) p hhead
  have hcard : (Finset.Icc (-(radius : ℤ)) (radius : ℤ)).card = 2 * radius + 1 := by
    rw [Int.card_Icc]
    omega
  simpa [cells, hcard, Nat.mul_comm] using hs

open MultiTapeTM in
/-- Read the little-endian total from the accumulator after skipping its framed seed.
Only the first `width` cells of the allocated word can contribute to the readout. -/
private def replayReadTotal {State : Type} (layout : ReplayVisitLayout k) (width : ℕ)
    (cfg : AuxPDA.Cfg k Bool Bool State input) : ℕ :=
  ofBits (dropFrame ((List.range width).filterMap fun (i : ℕ) =>
    cfg.tapes.workTapes layout.weight (i : ℤ)))

open MultiTapeTM in
private theorem replayReadTotal_of_weightWord {State : Type}
    (layout : ReplayVisitLayout k) (width : ℕ) (cfg : AuxPDA.Cfg k Bool Bool State input)
    (weight : ReplayWeightState)
    (ht : cfg.tapes.workTapes layout.weight = tapeOfList (encReplayWeightState weight))
    (hw : (encReplayWeightState weight).length ≤ width) :
    replayReadTotal layout width cfg = weight.total := by
  let bits := encReplayWeightState weight
  have hword : ((List.range width).filterMap fun (i : ℕ) => tapeOfList bits (i : ℤ)) = bits := by
    have hcell : (fun i : ℕ => tapeOfList bits (i : ℤ)) = fun i => bits[i]? :=
      funext fun i => tapeOfList_ofNat bits i
    rw [hcell, show width = bits.length + (width - bits.length) from (Nat.add_sub_of_le hw).symm,
      List.range_add, List.filterMap_append, List.filterMap_range_getElem?]
    have hblank : (((List.range (width - bits.length)).map (bits.length + ·)).filterMap
        fun i => bits[i]?) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact List.getElem?_eq_none_iff.mpr (Nat.le_add_right _ _)
    rw [hblank, List.append_nil]
  rw [replayReadTotal, ht, hword]
  change ofBits (dropFrame (frame weight.seed ++ encNat weight.total)) = weight.total
  rw [dropFrame_frame_append, ofBits_encNat]

private def replayReports {State : Type} (layout : ReplayVisitLayout k) (width : ℕ)
    (machine : CountingAuxPDA k Bool Bool State) (start : AuxPDA.Cfg k Bool Bool State input)
    (target : ℕ) (indices : List ℕ) : Prop :=
  ∃ out, machine.runBranch start indices = some out ∧ out.Halted ∧
    out.tapes.workTapeSymbols layout.gate.status = some true ∧
    replayReadTotal layout width out = target

section ReplayTrace

variable {State : Type} {body : CountingAuxPDA k Bool Bool State} {tapes : GateVisitTapes k}
  {C : LayeredSemiUnboundedCircuit (Fin N)} [DecidableRel C.orChild] {w : Fin N → ℕ}
  {ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop}

-- Record the exact splitting of a successful native loop trace into the online visits.
private inductive NativeReplayTrace (body : CountingAuxPDA k Bool Bool State)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (w : Fin N → ℕ)
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop) :
    AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → List (Option (Fin N)) → List ℕ →
      AuxPDA.Cfg k Bool Bool State input → ℕ → Prop
  | done {cfg weight} (h : ready cfg [] weight) :
      NativeReplayTrace body C w ready cfg [] weight [] [0] cfg weight
  | visit {cfg mid final g pending next weight total choice rest before after}
      (h : ready cfg (g :: pending) weight)
      (hstep : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next)
      (hrun : body.runBranch (Loop.enter body cfg) before = some mid) (hh : mid.Halted)
      (tail : NativeReplayTrace body C w ready mid next (weight + w g) rest after final total) :
      NativeReplayTrace body C w ready cfg (g :: pending) weight (choice :: rest)
        (0 :: (before ++ after)) final total

private theorem NativeReplayTrace.of_online
    (hvisit : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
        ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
          out.Halted ∧ ready out next (weight + w g))
    {cfg pending visits fuel weight total} (hcfg : ready cfg pending weight)
    (htrace : C.replayOnlineFrom w fuel pending visits weight = some total) :
    ∃ indices final, NativeReplayTrace body C w ready cfg pending weight visits indices
      final total := by
  have hdone (budget c choices value) (hc : ready c [] value)
      (ht : C.replayOnlineFrom w budget [] choices value = some total) :
      ∃ indices final, NativeReplayTrace body C w ready c [] value choices indices final total := by
    cases choices with
    | nil =>
      have he : value = total := by cases budget <;> simpa [replayOnlineFrom] using ht
      subst total
      exact ⟨[0], c, .done hc⟩
    | cons choice rest => cases budget <;> simp [replayOnlineFrom] at ht
  induction fuel generalizing cfg pending visits weight with
  | zero =>
    cases pending with
    | nil => exact hdone 0 cfg visits weight hcfg htrace
    | cons g rest => cases visits <;> simp [replayOnlineFrom] at htrace
  | succ fuel ih =>
    cases pending with
    | nil => exact hdone _ cfg visits weight hcfg htrace
    | cons g pending =>
      obtain ⟨choice, rest, next, rfl, hstep, htail⟩ := replayOnlineFrom_cons_some w htrace
      obtain ⟨before, mid, hr, hh, hmid⟩ := hvisit cfg g pending weight choice next hcfg hstep
      obtain ⟨after, final, h⟩ := ih hmid htail
      exact ⟨0 :: (before ++ after), final, .visit hcfg hstep hr hh h⟩

private theorem NativeReplayTrace.runBranch
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    {cfg pending weight visits indices final total}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total) :
    (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg) indices =
      some (Loop.finish final) ∧ ready final [] total := by
  induction h with
  | @done cfg weight h =>
    have hs : Loop.test (replayLoopGuard tapes) cfg = false := Bool.eq_false_iff.mpr fun ht =>
      ((replayLoopGuard_test_eq_true tapes cfg).mp ht).2 (hready cfg [] weight h).1
    exact ⟨Loop.runBranch_done body (replayLoopGuard tapes) cfg hs, h⟩
  | @visit cfg mid final g pending next weight total choice rest before after h _ hr hh _ ih =>
    obtain ⟨hs, hf⟩ := hready cfg (g :: pending) weight h
    have hg : Loop.test (replayLoopGuard tapes) cfg = true :=
      (replayLoopGuard_test_eq_true tapes cfg).mpr ⟨hf, by simp [hs]⟩
    exact ⟨(Loop.runBranch_iteration body (replayLoopGuard tapes) hg hr hh after).trans ih.1,
      ih.2⟩

private theorem NativeReplayTrace.of_success
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hsound : ∀ cfg g pending weight, ready cfg (g :: pending) weight → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
      out.tapes.workTapeSymbols tapes.status = some true →
        ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
          some next ∧ ready out next (weight + w g))
    {cfg pending weight indices out} (hcfg : ready cfg pending weight)
    (hr : (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg) indices = some out)
    (hh : out.Halted) (hflag : out.tapes.workTapeSymbols tapes.status = some true) :
    ∃ visits final total, NativeReplayTrace body C w ready cfg pending weight visits indices
      final total ∧ Loop.finish final = out := by
  generalize hn : indices.length = n
  induction n using Nat.strong_induction_on generalizing cfg pending weight indices with
  | ind n ih =>
    cases pending with
    | nil =>
      have hs : Loop.test (replayLoopGuard tapes) cfg = false := Bool.eq_false_iff.mpr fun ht =>
        ((replayLoopGuard_test_eq_true tapes cfg).mp ht).2 (hready cfg [] weight hcfg).1
      obtain ⟨rfl, hf⟩ := (Loop.runBranch_eq_some_iff_of_test_false body (replayLoopGuard tapes)
        cfg out hh indices hs).mp hr
      exact ⟨[], cfg, weight, .done hcfg, hf.symm⟩
    | cons g pending =>
      obtain ⟨hs, hf⟩ := hready cfg (g :: pending) weight hcfg
      have ht : Loop.test (replayLoopGuard tapes) cfg = true :=
        (replayLoopGuard_test_eq_true tapes cfg).mpr ⟨hf, by simp [hs]⟩
      obtain ⟨before, ⟨mid, after, rfl, hfirst, hhalt, hrest⟩, _⟩ :=
        (Loop.runBranch_eq_some_iff_of_test_true body (replayLoopGuard tapes)
          cfg out hh indices ht).mp hr
      have hm : mid.tapes.workTapeSymbols tapes.status = some true := by
        by_contra hbad
        have hf : Loop.test (replayLoopGuard tapes) mid = false := Bool.eq_false_iff.mpr fun ht =>
          hbad ((replayLoopGuard_test_eq_true tapes mid).mp ht).1
        obtain ⟨_, he⟩ := (Loop.runBranch_eq_some_iff_of_test_false body (replayLoopGuard tapes)
          mid out hh after hf).mp hrest
        rw [he] at hflag
        exact hbad hflag
      obtain ⟨choice, next, hstep, hnext⟩ := hsound cfg g pending weight hcfg before mid
        hfirst hhalt hm
      have hlt : after.length < n := by
        simp only [List.length_cons, List.length_append] at hn
        omega
      obtain ⟨visits, final, total, htail, he⟩ := ih after.length hlt hnext hrest rfl
      exact ⟨choice :: visits, final, total, .visit hcfg hstep hfirst hhalt htail, he⟩

private theorem NativeReplayTrace.online {cfg pending weight visits indices final total}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total)
    {fuel : ℕ} (hbound : C.pendingVisitBound pending ≤ fuel) :
    C.replayOnlineFrom w fuel pending visits weight = some total := by
  induction h generalizing fuel with
  | done => cases fuel <;> rfl
  | @visit cfg mid final g pending next weight total choice rest before after _ hstep _ _ _ ih =>
    cases fuel with
    | zero => exact ((C.pendingVisitBound_pos_cons g pending).not_ge hbound).elim
    | succ fuel =>
      simp only [replayOnlineFrom, hstep]
      exact ih (Nat.lt_succ_iff.mp ((C.pendingVisitBound_lt_of_replayGate hstep).trans_le hbound))

private theorem NativeReplayTrace.trace_eq
    (hunique : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
      ∀ before other mid mid',
        body.runBranch (Loop.enter body cfg) before = some mid → mid.Halted →
        ready mid next (weight + w g) →
        body.runBranch (Loop.enter body cfg) other = some mid' → mid'.Halted →
        ready mid' next (weight + w g) → other = before)
    {cfg pending weight visits indices other final final' total total'}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total)
    (h' : NativeReplayTrace body C w ready cfg pending weight visits other final' total') :
    other = indices := by
  have beginReady {cfg pending weight visits indices final total}
      (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total) :
      ready cfg pending weight := by cases h <;> assumption
  induction h generalizing other final' total' with
  | done => cases h'; rfl
  | @visit cfg mid final g pending next weight total choice rest before after hc hs hr hh tail ih =>
    cases h' with
    | @visit _ mid' _ _ _ next' _ _ _ _ before' after' _ hs' hr' hh' tail' =>
      have he := Option.some.inj (hs'.symm.trans hs)
      subst next'
      have ht := hunique cfg g pending weight choice next hc hs before before' mid mid'
        hr hh (beginReady tail) hr' hh' (beginReady tail')
      subst before'
      have hm := Option.some.inj (hr'.symm.trans hr)
      subst mid'
      rw [ih tail']

end ReplayTrace

/-- Lift a successful online proof-tree replay to a native loop trace. The per-visit certificate
accounts for the stack update and addition of the gate weight to the live total. -/
theorem replayLoop_runBranch_of_online {State : Type}
    (body : CountingAuxPDA k Bool Bool State) (tapes : GateVisitTapes k)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (w : Fin N → ℕ)
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop)
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hvisit : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
        ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
          out.Halted ∧ ready out next (weight + w g))
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)}
    {visits : List (Option (Fin N))} {fuel weight total : ℕ}
    (hcfg : ready cfg pending weight)
    (htrace : C.replayOnlineFrom w fuel pending visits weight = some total) :
    ∃ indices final, (body.repeatWhile (replayLoopGuard tapes)).runBranch
      (Loop.check cfg) indices = some (Loop.finish final) ∧ ready final [] total := by
  obtain ⟨indices, final, h⟩ := NativeReplayTrace.of_online hvisit hcfg htrace
  exact ⟨indices, final, h.runBranch hready⟩

/-- If a weight has just one online transcript, a replay loop with sound and complete
per-visit certificates has just one successful native trace returning that weight.
Each legal visit must have a unique native trace for its stack update, and the terminal
readout must agree with the accumulated weight in the ready invariant. -/
theorem replayLoop_existsUnique_at_weight {State : Type}
    (body : CountingAuxPDA k Bool Bool State) (tapes : GateVisitTapes k)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (w : Fin N → ℕ)
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop)
    (readTotal : AuxPDA.Cfg k Bool Bool (Option State) input → ℕ)
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hread : ∀ cfg weight, ready cfg [] weight → readTotal (Loop.finish cfg) = weight)
    (hvisit : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
        ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
          out.Halted ∧ ready out next (weight + w g))
    (hsound : ∀ cfg g pending weight, ready cfg (g :: pending) weight → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
      out.tapes.workTapeSymbols tapes.status = some true →
        ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
          some next ∧ ready out next (weight + w g))
    (hunique : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
      ∀ before other mid mid',
        body.runBranch (Loop.enter body cfg) before = some mid → mid.Halted →
        ready mid next (weight + w g) →
        body.runBranch (Loop.enter body cfg) other = some mid' → mid'.Halted →
        ready mid' next (weight + w g) → other = before)
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight target : ℕ}
    (hcfg : ready cfg pending weight)
    (hOnline : ∃! visits, C.replayOnlineFrom w (C.pendingVisitBound pending)
      pending visits weight = some target) :
    ∃! indices, ∃ out, (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg)
        indices = some out ∧ out.Halted ∧ out.tapes.workTapeSymbols tapes.status = some true ∧
        readTotal out = target := by
  obtain ⟨visits, hv, huniqOnline⟩ := hOnline
  obtain ⟨indices, final, htrace⟩ := NativeReplayTrace.of_online hvisit hcfg hv
  obtain ⟨hr, hf⟩ := htrace.runBranch hready
  refine ⟨indices, ⟨Loop.finish final, hr, rfl, (hready final [] target hf).2,
    hread final target hf⟩, ?_⟩
  rintro other ⟨out, hrun, hh, hflag, htotal⟩
  obtain ⟨visits', final', total', htrace', he⟩ :=
    NativeReplayTrace.of_success hready hsound hcfg hrun hh hflag
  have hweight := hread final' total' (htrace'.runBranch hready).2
  rw [he, htotal] at hweight
  have honline := htrace'.online le_rfl
  rw [← hweight] at honline
  have hsame := huniqOnline visits' honline
  subst visits'
  exact htrace.trace_eq hunique htrace'

open MultiTapeTM in
/-- The native loop preserves the replay potential, runs within the common visit bounds,
and realizes the proof-tree weights from a single root. A unique minimum-weight tree
gives a unique successful native trace at its weight. -/
private theorem compiledReplayLoop_correct {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (seed : List Bool) (w : Fin count → ℕ) (weightBound potential width : ℕ)
    (hweightBound : ∀ g, w g ≤ weightBound)
    (hwidth : ∀ n ≤ potential, (encReplayWeightState ⟨seed, n⟩).length ≤ width)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (hweight : ∀ g n, n ≤ potential → n + w g ≤ potential →
      ReplayBufferedQuery weightTM input
        (encPair encBits encBits (finWord g, encReplayWeightState ⟨seed, n⟩))
        (encReplayWeightState ⟨seed, n + w g⟩) clockW spaceW)
    (hkind : ∀ g, ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits ((C.kind g).map fun child => (finWord child).reverse)) clockI spaceI)
    (hor : ∀ g (guess : List Bool), guess.length = count.size →
      ReplayBufferedQuery orTM input (encPair encBits encBits (finWord g, guess))
        (encOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (pending : List (Fin count)) (initialWeight : ℕ)
    (hcfg : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg pending ⟨seed, initialWeight⟩)
    (hpotential : initialWeight + C.pendingVisitBound pending * weightBound ≤ potential) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let start := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let loop := body.repeatWhile (replayLoopGuard layout.gate)
    let overhead := replayVisitOverhead kw ki ko count width
    let visitClock := clockW + clockI + clockO + overhead
    let radius := spaceW + spaceI + spaceO + overhead + 1
    let clock := C.pendingVisitBound pending * (visitClock + 1) + 1
    let success := replayReports layout width loop (Loop.check start)
    loop.HaltsWithin clock (Loop.check start) ∧
      (∀ p : loop.toAuxPDA.RunPath input, p.head = Loop.check start →
        p.space ≤ replayWorkTapes kw ki ko * (2 * radius + 1)) ∧
      (∀ indices out, loop.runBranch (Loop.check start) indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin count))
          ⟨seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) ∧
      (∀ root, pending = [root] → initialWeight = 0 → ∀ target,
        (∃ p : ProofTree C root, p.weight w = target) ↔ ∃ indices, success target indices) ∧
      (∀ root, pending = [root] → initialWeight = 0 → ∀ p : ProofTree C root,
        IsMinOn (ProofTree.weight w) Set.univ p →
        (∀ q : ProofTree C root, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
        ∃! indices, success (p.weight w) indices) := by
  intro layout body start loop overhead visitClock radius clock success
  let online (target : ℕ) (visits : List (Option (Fin count))) :=
    C.replayOnlineFrom w (C.pendingVisitBound pending) pending visits initialWeight = some target
  let ready := (fun {S : Type} (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool S) =>
    fun (c : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input) p n =>
      ReplayVisitReady layout c p ⟨seed, n⟩ ∧
        n + C.pendingVisitBound p * weightBound ≤ potential) body
  let stateReady c p := ∃ n, ready c p n
  have hstart : ready start pending initialWeight := ⟨hcfg.withState _, hpotential⟩
  have hradius : 1 ≤ radius := Nat.le_add_left 1 _
  have hready c p n (h : ready c p n) :=
    And.intro h.1.stack_eq h.1.success
  have hread c n (h : ready c [] n) : replayReadTotal layout width (Loop.finish c) = n :=
    replayReadTotal_of_weightWord layout width (Loop.finish c) ⟨seed, n⟩ h.1.weight_word
      (hwidth n (by have := h.2; omega))
  have hvisit c g p n (h : ready c (g :: p) n) :
      body.HaltsWithin visitClock (Loop.enter body c) ∧
      (∀ indices out, body.runBranch (Loop.enter body c) indices = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ReplayVisitCorrect layout body (Loop.enter body c) C g p ⟨seed, n + w g⟩ := by
    let unit : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input :=
      ⟨c.tapes.withState (some ()), c.stack⟩
    have hunit : ReplayVisitReady layout unit (g :: p) ⟨seed, n⟩ := h.1.withState _
    have hn : n ≤ potential := by have := h.2; omega
    have hw : n + w g ≤ potential := by
      have hpositive := C.pendingVisitBound_pos_cons g p
      have hcost := Nat.mul_le_mul_right weightBound (show 1 ≤ C.pendingVisitBound (g :: p)
        from hpositive)
      rw [Nat.one_mul] at hcost
      have := hweightBound g
      have := h.2
      omega
    obtain ⟨ht, hp, hc⟩ := compiledReplayVisit_correct weightTM kindTM orTM C g p
      ⟨seed, n⟩ ⟨seed, n + w g⟩ clockW spaceW clockI spaceI clockO spaceO
      (hweight g n hn hw) (hkind g) (hor g) unit hunit rfl
    obtain ⟨hclock, hspace⟩ := compiledReplayVisitBounds_le (kw := kw) (ki := ki) (ko := ko)
      g (C.kind g) _ _ (hwidth n hn) (hwidth (n + w g) hw)
      clockW spaceW clockI spaceI clockO spaceO
    exact ⟨ht.mono hclock, fun indices out hr i =>
      (hp indices out hr i).trans (Int.ofNat_le.mpr (hspace.trans (Nat.le_succ _))), hc⟩
  have hnext g p n (h : n + C.pendingVisitBound (g :: p) * weightBound ≤ potential)
      choice next
      (hstep : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next) :
      n + w g + C.pendingVisitBound next * weightBound ≤ potential :=
    (C.replayWeightPotential_le_of_replayGate hstep n (w g) weightBound (hweightBound g)).trans h
  have hsound c g p n (h : ready c (g :: p) n) indices out
      (hr : body.runBranch (Loop.enter body c) indices = some out) (hh : out.Halted)
      (hf : out.tapes.workTapeSymbols layout.gate.status = some true) :
      ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p =
        some next ∧ ready out next (n + w g) := by
    obtain ⟨choice, next, hs, hv⟩ := (hvisit c g p n h).2.2.sound indices out hr hh hf
    exact ⟨choice, next, hs, hv, hnext g p n h.2 choice next hs⟩
  have hcomplete c g p n choice next (h : ready c (g :: p) n)
      (hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next) :
      ∃! indices, ∃ out, body.runBranch (Loop.enter body c) indices = some out ∧
        out.Halted ∧ ready out next (n + w g) := by
    obtain ⟨indices, ⟨out, hr, hh, hv⟩, hu⟩ := (hvisit c g p n h).2.2.complete choice next hs
    refine ⟨indices, ⟨out, hr, hh, hv, hnext g p n h.2 choice next hs⟩, ?_⟩
    rintro other ⟨endCfg, hrun, hhalt, hvalid⟩
    exact hu other ⟨endCfg, hrun, hhalt, hvalid.1⟩
  have hfull c g p n choice next (h : ready c (g :: p) n)
      (hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next) :=
    (hcomplete c g p n choice next h hs).exists
  have huniq c g p n choice next (h : ready c (g :: p) n)
      (hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next)
      before other mid mid'
      (hb : body.runBranch (Loop.enter body c) before = some mid) (hh : mid.Halted)
      (hm : ready mid next (n + w g))
      (ho : body.runBranch (Loop.enter body c) other = some mid') (hh' : mid'.Halted)
      (hm' : ready mid' next (n + w g)) :=
    (hcomplete c g p n choice next h hs).unique ⟨mid', ho, hh', hm'⟩ ⟨mid, hb, hh, hm⟩
  have hstate c p (h : stateReady c p) :
      c.stack = pendingGateBits p ∧ c.tapes.workTapeSymbols layout.gate.status = some true := by
    obtain ⟨n, hn⟩ := h
    exact hready c p n hn
  have hstateStep c g p (h : stateReady c (g :: p)) indices out
      (hr : body.runBranch (Loop.enter body c) indices = some out) (hh : out.Halted) :
      out.tapes.workTapeSymbols layout.gate.status ≠ some true ∨
        ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p =
          some next ∧ stateReady out next := by
    by_cases hf : out.tapes.workTapeSymbols layout.gate.status = some true
    · obtain ⟨n, hn⟩ := h
      obtain ⟨choice, next, hs, hv⟩ := hsound c g p n hn indices out hr hh hf
      exact Or.inr ⟨choice, next, hs, n + w g, hv⟩
    · exact Or.inl hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact replayLoop_haltsWithin body layout.gate C stateReady hstate visitClock
      (fun c g p ⟨n, hn⟩ => (hvisit c g p n hn).1) hstateStep start pending
      ⟨initialWeight, hstart⟩
  · intro path hhead
    apply replayLoop_space_le body layout.gate stateReady radius hstate _ _ _ start pending
      ⟨initialWeight, hstart⟩ path hhead
    · intro c p ⟨n, hn⟩ i
      exact (compiledReplayLayout_ready_head_bound hn.1 i).trans (Int.ofNat_le.mpr hradius)
    · intro c g p ⟨n, hn⟩ indices out hr i
      exact (hvisit c g p n hn).2.1 indices out hr i
    · intro c g p h indices out hr hh
      rcases hstateStep c g p h indices out hr hh with he | ⟨_, next, _, hv⟩
      · exact Or.inl he
      · exact Or.inr ⟨next, hv⟩
  · intro indices out hr hh hf
    obtain ⟨visits, final, total, htrace, he⟩ :=
      NativeReplayTrace.of_success hready hsound hstart hr hh hf
    have hfinal := (htrace.runBranch hready).2
    have htotal := hread final total hfinal
    rw [← he, htotal]
    exact ⟨hfinal.1.withState _, (Nat.le_add_right _ _).trans hfinal.2⟩
  · intro root hroot hzero target
    have hproof : (∃ visits, online target visits) ↔
        ∃ p : ProofTree C root, p.weight w = target := by
      simpa only [online, hroot, hzero] using C.exists_replayOnlineFrom_singleton_iff w root target
    refine hproof.symm.trans ?_
    constructor
    · rintro ⟨visits, hv⟩
      obtain ⟨indices, final, hr, hf⟩ := replayLoop_runBranch_of_online
        body layout.gate C w ready hready hfull hstart hv
      exact ⟨indices, Loop.finish final, hr, rfl, (hready final [] target hf).2,
        hread final target hf⟩
    · rintro ⟨indices, out, hr, hh, hf, ht⟩
      obtain ⟨visits, final, total, htrace, he⟩ :=
        NativeReplayTrace.of_success hready hsound hstart hr hh hf
      have htotal := hread final total (htrace.runBranch hready).2
      rw [he, ht] at htotal
      exact ⟨visits, htotal ▸ htrace.online le_rfl⟩
  · intro root hroot hzero p hp hu
    have hOnline : ∃! visits, online (p.weight w) visits := by
      simpa only [online, hroot, hzero] using p.existsUnique_online_min w hp hu
    exact replayLoop_existsUnique_at_weight body layout.gate C w ready
      (replayReadTotal layout width) hready hread hfull hsound huniq hstart hOnline

open MultiTapeTM in
/-- Push the root from its prepared word before replay. This deterministic prefix preserves
each successful trace of the loop and adds only the cost of pushing and rewinding the word. -/
private theorem startReplayStack_seq_correct {State : Type}
    (layout : ReplayVisitLayout k) (width : ℕ)
    (loop : CountingAuxPDA k Bool Bool State)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (root : Fin N) (weight : ReplayWeightState)
    (ready : ReplayVisitReady layout cfg ([] : List (Fin N)) weight)
    (hstate : cfg.tapes.state = some ())
    (hframe : cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse)
    (hentry : ∀ i, |cfg.tapes.workTapePos i| ≤ 1)
    (clock space potential : ℕ) :
    let prep := startReplayStack layout.gate.frame
    let first := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let middle : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
    let loopEntry := Sequential.start loop middle
    let prepClock := 2 * N.size + 3
    let whole := prep.seq loop
    let start := Sequential.left loop first
    loop.HaltsWithin clock loopEntry →
    (∀ p : loop.toAuxPDA.RunPath input, p.head = loopEntry → p.space ≤ space) →
    (∀ indices out, loop.runBranch loopEntry indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin N))
          ⟨weight.seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) →
    ∃ before, whole.HaltsWithin (prepClock + clock) start ∧
      (∀ p : whole.toAuxPDA.RunPath input, p.head = start →
        p.space ≤ k * (2 * max (1 + prepClock) (1 + space) + 1)) ∧
      (∀ indices out, whole.runBranch start indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin N))
          ⟨weight.seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) ∧
      ∀ target indices, replayReports layout width whole start target indices ↔
        ∃ after, indices = before ++ after ∧ replayReports layout width loop loopEntry target after
    := by
  intro prep first middle loopEntry prepClock whole start hclock hspace hready
  obtain ⟨hc, ⟨before, hrun, hu⟩, _⟩ :=
    startReplayStack_runBranch layout cfg root weight ready hstate hframe
  change prep.runBranch first before = some middle at hrun
  change prep.HaltsWithin prepClock first at hc
  have hhalt : middle.Halted := rfl
  have hdet := startReplayStack_actions_length_le_one (input := input) layout.gate.frame
  have hprefix indices out (hr : prep.runBranch first indices = some out) (hh : out.Halted) :
      indices = before ∧ out = middle := by
    have he := runBranch_unique_of_actions_length_le_one prep hdet hr hrun hh hhalt
    exact ⟨he, Option.some.inj ((he ▸ hr).symm.trans hrun)⟩
  have hloopPos indices out (hr : loop.runBranch loopEntry indices = some out) (i : Fin k) :
      |out.tapes.workTapePos i| ≤ ((1 + space : ℕ) : ℤ) := by
    have hmove := loop.abs_workTapePos_sub_le_of_space_le hspace hr i
    have htriangle := abs_add_le (out.tapes.workTapePos i - loopEntry.tapes.workTapePos i)
      (loopEntry.tapes.workTapePos i)
    rw [sub_add_cancel] at htriangle
    have hstart : |loopEntry.tapes.workTapePos i| ≤ 1 := hentry i
    push_cast
    omega
  let radius := max (1 + prepClock) (1 + space)
  have hsplit indices out (hr : whole.runBranch start indices = some out) (hh : out.Halted) :
      ∃ after final, indices = before ++ after ∧ loop.runBranch loopEntry after = some final ∧
        final.Halted ∧ Sequential.right final = out := by
    let final : AuxPDA.Cfg k Bool Bool State input := ⟨out.tapes.withState none, out.stack⟩
    have he : Sequential.right (First := Unit ⊕ RewindWorkState) final = out := by
      have hs : out.tapes.state = none := hh
      exact AuxPDA.Cfg.ext (Cfg.ext hs.symm rfl rfl rfl rfl) rfl
    rw [← he] at hr
    obtain ⟨after, heq, hs⟩ :=
      (Sequential.runBranch_eq_some_iff_after_deterministic_first prep loop hdet
        hrun hhalt final rfl indices).mp hr
    exact ⟨after, final, heq, hs, rfl, he⟩
  refine ⟨before, ?_, ?_, ?_, ?_⟩
  · apply Sequential.haltsWithin_left prep loop hc
    intro indices out hr hh
    rw [(hprefix indices out hr hh).2]
    exact hclock
  · intro path hhead
    apply whole.space_le_of_runBranch_headRadius path (fun _ => 0) radius
    intro indices out hr i
    rw [hhead] at hr
    simpa only [sub_zero] using
      Sequential.abs_workTapePos_le_of_deterministic_first prep loop hdet hrun hhalt
        (hc.length_le hrun) hentry hloopPos hr i
  · intro indices out hr hh hf
    obtain ⟨after, final, _, hrun, hhalt, rfl⟩ := hsplit indices out hr hh
    have h := hready after final hrun hhalt hf
    exact ⟨h.1.withState _, h.2⟩
  · intro target indices
    constructor
    · rintro ⟨out, hr, hh, hflag, htotal⟩
      obtain ⟨after, final, heq, hrun, hhalt, rfl⟩ := hsplit indices out hr hh
      exact ⟨after, heq, final, hrun, hhalt, hflag, htotal⟩
    · rintro ⟨after, rfl, final, hr, hh, hf, ht⟩
      refine ⟨Sequential.right final, Sequential.runBranch_append prep loop hrun hhalt hr,
        ?_, hf, ht⟩
      change (Sequential.right (First := Unit ⊕ RewindWorkState) final).tapes.state = none
      simp only [Sequential.right, Cfg.mapState, show final.tapes.state = none from hh,
        Option.map_none]

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- The compiler's logarithmic window and polynomial clock give one finite replay machine
for the family. The machine pushes the prepared root onto an empty stack. Its successful
traces give exactly the proof-tree weights, with one trace at a unique minimum. -/
private theorem exists_compiledReplayRoot {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    let depth := depthConstant timeFactor timeDegree
    let visits (n : ℕ) := (2 * (count n + 1)) ^ (2 * depth + 2)
    let weightBound (n : ℕ) := generatedGateWeightBound (count n) (depth * ((count n).log2 + 1))
    let potential (n : ℕ) := visits n * weightBound n
    let width (n : ℕ) := replayWeightWordWidth (count n) (potential n)
    ∃ (kw ki ko : ℕ) (Qw Qi Qo : Type) (_ : Finite Qw) (_ : Finite Qi) (_ : Finite Qo)
      (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
      (orTM : MultiTapeTM (ko + 1) Bool Qo) (clock : ℕ → ℕ) (spaceFactor : ℕ),
      Cslib.PolynomiallyBounded clock ∧
      let layout := compiledReplayLayout kw ki ko
      let body := compiledReplayVisit weightTM kindTM orTM
      let loop := body.repeatWhile (replayLoopGuard layout.gate)
      let machine := (startReplayStack layout.gate.frame).seq loop
      ∀ a (root : Fin (count (n a)))
        (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool)
        (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit (encA a)),
        ReplayVisitReady layout cfg ([] : List (Fin (count (n a)))) ⟨List.ofFn seed, 0⟩ →
        cfg.tapes.state = some () →
        cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse →
        let first := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
        let start := Sequential.left loop first
        let w := (C a).generatedGateWeight seed
        let success := replayReports layout (width (n a)) machine start
        machine.HaltsWithin (clock (n a)) start ∧
          (∀ path : machine.toAuxPDA.RunPath (encA a), path.head = start →
            path.space ≤ spaceFactor * ((n a).log2 + 1)) ∧
          (∀ indices out, machine.runBranch start indices = some out → out.Halted →
            out.tapes.workTapeSymbols layout.gate.status = some true →
            ReplayVisitReady layout out ([] : List (Fin (count (n a))))
              ⟨List.ofFn seed, replayReadTotal layout (width (n a)) out⟩ ∧
              replayReadTotal layout (width (n a)) out ≤ potential (n a)) ∧
          (∀ target, (∃ p : ProofTree (C a) root, p.weight w = target) ↔
            ∃ indices, success target indices) ∧
          (∀ p : ProofTree (C a) root, IsMinOn (ProofTree.weight w) Set.univ p →
            (∀ q : ProofTree (C a) root, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
            ∃! indices, success (p.weight w) indices) := by
  classical
  intro n s t count C depth visits weightBound potential width
  obtain ⟨hs, ht⟩ := compileAuxPDA_window_clock_inSpace encA spaceWindow timeFactor timeDegree
  have hradius : (fun a => s (n a)) ≼ (fun a => (n a).log2 + 1) :=
    .of_le_linear spaceWindow 0 fun _ => by simp [s]
  let const := Cslib.PolynomiallyBounded.const
  have hcount : Cslib.PolynomiallyBounded count :=
    compileAuxPDA_gateCount_polynomiallyBounded mStack mState k spaceWindow timeFactor timeDegree
  have hbase : Cslib.PolynomiallyBounded (fun n => 2 * (count n + 1)) :=
    (const 2).mul (hcount.add (const 1))
  have hV : Cslib.PolynomiallyBounded visits := hbase.pow _
  have hdepth (a : A) (g : Fin (count (n a))) :
      (C a).andLevel g ≤ depth * ((count (n a)).log2 + 1) :=
    compileAuxPDA_andLevel_le_log_gateCount M eStack eState (encA a) _ _ timeFactor timeDegree
      le_rfl g
  have hvisits (a : A) (g : Fin (count (n a))) : (C a).pendingVisitBound [g] ≤ visits (n a) :=
    (C a).pendingVisitBound_singleton_le_of_andLevel_le g (count (n a)) depth (hdepth a g)
  have hweight (a : A) (seed) (g : Fin (count (n a))) :
      (C a).generatedGateWeight seed g ≤ weightBound (n a) :=
    ((C a).generatedGateWeight_lt_bound seed g (hdepth a g)).le
  obtain ⟨D, hD⟩ := generatedGateWeightBound_le_poly depth
  have hWeightPoly : Cslib.PolynomiallyBounded weightBound :=
    (hbase.pow D).mono_of_le fun n => hD (count n) _
      (by rw [← Nat.log2_eq_log_two])
  have hPotentialPoly : Cslib.PolynomiallyBounded potential := hV.mul hWeightPoly
  obtain ⟨gateLog, hgateLog⟩ := hcount.exists_clog_le_mul_log
  obtain ⟨potentialLog, hpotentialLog⟩ := hPotentialPoly.exists_clog_le_mul_log
  have sizeBound (f : ℕ → ℕ) (d : ℕ) (hf : ∀ n, Nat.clog 2 (f n) ≤ d * (Nat.log 2 n + 1))
      (n : ℕ) : (f n).log2 + 1 ≤ (d + 1) * (n.log2 + 1) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ((Nat.log_le_clog 2 (f n)).trans (hf n)) (Nat.succ_pos _)
  let gateFactor := gateLog + 1
  let seedFactor := 268435456 * gateFactor
  let wordFactor := 2 * seedFactor + 1 + (potentialLog + 1)
  have hgate (a : A) : (count (n a)).size ≤ gateFactor * ((n a).log2 + 1) := by
    have h := Nat.size_le_log_two_add_one (count (n a))
    rw [← Nat.log2_eq_log_two] at h
    exact h.trans (sizeBound count gateLog hgateLog (n a))
  have hwidth (a : A) : width (n a) ≤ wordFactor * ((n a).log2 + 1) := by
    let L := (n a).log2 + 1
    let seedLength := Cslib.Code.JustesenFamily.codeLength (count (n a)) 0
    have hseedLength : seedLength ≤ 268435456 * ((count (n a)).log2 + 1) := by
      simpa only [seedLength, Nat.zero_add, Nat.mul_one, ← Nat.log2_eq_log_two] using
        (Cslib.Code.JustesenFamily.codeLength_bounds (count (n a)) 0).2
    have hseed : seedLength ≤ seedFactor * L := by
      simpa only [seedFactor, Nat.mul_assoc] using
        hseedLength.trans (Nat.mul_le_mul_left _ (sizeBound count gateLog hgateLog (n a)))
    have htotalWidth := Nat.size_le_log_two_add_one (potential (n a))
    rw [← Nat.log2_eq_log_two] at htotalWidth
    have htotal : (potential (n a)).size ≤ (potentialLog + 1) * L :=
      htotalWidth.trans (sizeBound potential potentialLog hpotentialLog (n a))
    change 2 * seedLength + 1 + (potential (n a)).size ≤ wordFactor * L
    simpa only [wordFactor, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] using
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hseed) (Nat.succ_pos _)) htotal
  obtain ⟨kw, Qw, fQw, weightTM, Bw, dw, Ww, runW⟩ :=
    exists_compiledReplayWeightQuery M eStack eState (s ∘ n) (t ∘ n) hs ht hradius (potential ∘ n)
      gateFactor wordFactor hgate hwidth
  obtain ⟨ki, Qi, fQi, kindTM, Bi, di, Wi, runI⟩ :=
    exists_compiledReplayKindQuery M eStack eState (s ∘ n) (t ∘ n) hs ht hradius gateFactor hgate
  obtain ⟨ko, Qo, fQo, orTM, Bo, dO, Wo, runO⟩ :=
    exists_compiledReplayOrQuery M eStack eState (s ∘ n) (t ∘ n) hs ht hradius gateFactor hgate
  let cap := (350 + (compiledReplayLayout kw ki ko).scratch.length * 75 +
    replayWorkTapes kw ki ko * 3) * (gateFactor + wordFactor + 1)
  let clockW (n : ℕ) := Bw * (n + 1) ^ dw
  let clockI (n : ℕ) := Bi * (n + 1) ^ di
  let clockO (n : ℕ) := Bo * (n + 1) ^ dO
  let visitClock (n : ℕ) := clockW n + clockI n + clockO n + cap * (n.log2 + 1)
  let rootFactor := 2 * gateFactor + 3
  let loopClock (n : ℕ) := visits n * (visitClock n + 1) + 1
  let clock (n : ℕ) := rootFactor * (n.log2 + 1) + loopClock n
  let visitSpace := Ww + Wi + Wo + cap + 1
  let loopSpace := replayWorkTapes kw ki ko * (2 * visitSpace + 1)
  let rootRadius := 1 + max rootFactor loopSpace
  let spaceFactor := replayWorkTapes kw ki ko * (2 * rootRadius + 1)
  have hVisitClock : Cslib.PolynomiallyBounded visitClock :=
    (((const Bw).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow dw)).add
      ((const Bi).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow di))).add
      ((const Bo).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow dO)) |>.add
        (Cslib.polynomiallyBounded_mul_log2_add_one cap)
  have hclock : Cslib.PolynomiallyBounded clock :=
    (Cslib.polynomiallyBounded_mul_log2_add_one rootFactor).add
      ((hV.mul (hVisitClock.add (const 1))).add (const 1))
  refine ⟨kw, ki, ko, Qw, Qi, Qo, fQw, fQi, fQo, weightTM, kindTM, orTM, clock, spaceFactor,
    hclock, ?_⟩
  intro layout body loop machine a root seed cfg hcfg hstate hframe first start w success
  let L := (n a).log2 + 1
  let overhead := replayVisitOverhead kw ki ko (count (n a)) (width (n a))
  have hOverhead : overhead ≤ cap * L := by
    rw [show cap * L = (350 + (compiledReplayLayout kw ki ko).scratch.length * 75 +
        replayWorkTapes kw ki ko * 3) * ((gateFactor + wordFactor + 1) * L) by
      simp only [cap, Nat.mul_assoc]]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hg := hgate a
    have hw := hwidth a
    have hL : 1 ≤ L := Nat.succ_pos _
    change (count (n a)).size ≤ gateFactor * L at hg
    change width (n a) ≤ wordFactor * L at hw
    omega
  have hPotential : 0 + (C a).pendingVisitBound [root] * weightBound (n a) ≤ potential (n a) :=
    (Nat.zero_add _).symm ▸ Nat.mul_le_mul_right (weightBound (n a)) (hvisits a root)
  let weight : ReplayWeightState := ⟨List.ofFn seed, 0⟩
  let middle : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool (Unit ⊕ RewindWorkState) (encA a) :=
    ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
  let loopCfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit (encA a) :=
    ⟨middle.tapes.withState (some ()), middle.stack⟩
  have hmiddle : ReplayVisitReady layout middle [root] weight :=
    (startReplayStack_runBranch layout cfg root weight hcfg hstate hframe).2.2
  have hloopCfg : ReplayVisitReady layout loopCfg [root] weight := hmiddle.withState _
  let loopEntry := Sequential.start loop middle
  obtain ⟨halt, space, readyOut, reports, unique⟩ := compiledReplayLoop_correct weightTM kindTM orTM
    (C a) (List.ofFn seed) w (weightBound (n a)) (potential (n a)) (width (n a)) (hweight a seed)
    (fun _ h => length_encReplayWeightState_le seed h)
    (clockW (n a)) (Ww * L) (clockI (n a)) (Wi * L) (clockO (n a)) (Wo * L)
    (fun g total ht₀ _ => @runW a g seed total ht₀)
    (fun g => @runI a g) (fun g guess hlen => @runO a g guess hlen)
    loopCfg [root] 0 hloopCfg hPotential
  have hloopClock : loop.HaltsWithin (loopClock (n a)) loopEntry := by
    apply halt.mono
    have hle : clockW (n a) + clockI (n a) + clockO (n a) + overhead ≤ visitClock (n a) :=
      Nat.add_le_add_left hOverhead _
    exact Nat.add_le_add_right
      (Nat.mul_le_mul (hvisits a root) (Nat.add_le_add_right hle 1)) 1
  have hloopSpace (path : loop.toAuxPDA.RunPath (encA a)) (hhead : path.head = loopEntry) :
      path.space ≤ loopSpace * L := by
    apply (space path hhead).trans
    have hr : Ww * L + Wi * L + Wo * L + overhead + 1 ≤ visitSpace * L := by
      simp only [visitSpace, Nat.add_mul, Nat.one_mul]
      have hL : 1 ≤ L := Nat.succ_pos _
      omega
    change replayWorkTapes kw ki ko * (2 * (Ww * L + Wi * L + Wo * L + overhead + 1) + 1)
      ≤ loopSpace * L
    rw [show loopSpace * L = replayWorkTapes kw ki ko * ((2 * visitSpace + 1) * L) by
      simp only [loopSpace, Nat.mul_assoc]]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    have hL : 1 ≤ L := Nat.succ_pos _
    omega

  obtain ⟨before, hwholeClock, hwholeSpace, hwholeReady, htrace⟩ := startReplayStack_seq_correct
    layout (width (n a)) loop cfg root weight hcfg hstate hframe
    (compiledReplayLayout_ready_head_bound hcfg) (loopClock (n a)) (loopSpace * L)
    (potential (n a)) hloopClock hloopSpace readyOut
  have hstartClock : 2 * (count (n a)).size + 3 ≤ rootFactor * L := by
    have hL : 1 ≤ L := Nat.succ_pos _
    have hg := hgate a
    change (count (n a)).size ≤ gateFactor * L at hg
    simp only [rootFactor, Nat.add_mul, Nat.mul_assoc]
    omega
  refine ⟨hwholeClock.mono (Nat.add_le_add_right hstartClock _), ?_, hwholeReady, ?_, ?_⟩
  · intro path hhead
    apply (hwholeSpace path hhead).trans
    have hr : max (1 + (2 * (count (n a)).size + 3)) (1 + loopSpace * L) ≤ rootRadius * L := by
      rw [Nat.add_mul, Nat.one_mul]
      have hL : 1 ≤ L := Nat.succ_pos _
      have hm := Nat.mul_le_mul_right L (le_max_left rootFactor loopSpace)
      have hm' := Nat.mul_le_mul_right L (le_max_right rootFactor loopSpace)
      omega
    change replayWorkTapes kw ki ko *
          (2 * max (1 + (2 * (count (n a)).size + 3)) (1 + loopSpace * L) + 1) ≤ spaceFactor * L
    rw [show spaceFactor * L = replayWorkTapes kw ki ko * ((2 * rootRadius + 1) * L) by
      simp only [spaceFactor, Nat.mul_assoc]]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, Nat.mul_assoc 2 rootRadius, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hr) (Nat.succ_pos _)
  · intro target
    refine (reports root rfl rfl target).trans ⟨?_, ?_⟩
    · rintro ⟨indices, hi⟩
      exact ⟨before ++ indices, (htrace target _).mpr ⟨indices, rfl, hi⟩⟩
    · rintro ⟨indices, hi⟩
      obtain ⟨rest, _, hr⟩ := (htrace target indices).mp hi
      exact ⟨rest, hr⟩
  · intro p hp hu
    obtain ⟨indices, hi, huniq⟩ := unique root rfl rfl p hp hu
    let target := p.weight w
    refine ⟨before ++ indices, (htrace target _).mpr ⟨indices, rfl, hi⟩, ?_⟩
    intro other ho
    obtain ⟨rest, rfl, hr⟩ := (htrace target other).mp ho
    exact congrArg (before ++ ·) (huniq rest hr)

section LayerExecution

variable {q level : ℕ} {State : Type} {D : LayeredSemiUnboundedCircuit (Fin N)}

private abbrev LayerGate (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) :=
  {g : Fin N // D.layer g = level}

-- The physical scan advances through every gate ID. An out-of-layer slot has only skip.
private abbrev LayerSlot (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) :=
  Option (LayerGate D level)

private def layerSlotOfGate (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) (g : Fin N) :
    LayerSlot D level :=
  if h : D.layer g = level then some ⟨g, h⟩ else none

private theorem layerSlotOfGate_eq_some_iff (D : LayeredSemiUnboundedCircuit (Fin N))
    (level : ℕ) (a : Fin N) (g : LayerGate D level) :
    layerSlotOfGate D level a = some g ↔ a = g.val := by
  constructor
  · intro h
    by_cases ha : D.layer a = level
    · rw [layerSlotOfGate, dite_eq_left ha] at h
      exact congrArg Subtype.val (Option.some.inj h)
    · rw [layerSlotOfGate, dite_eq_right ha] at h
      contradiction
  · rintro rfl
    simp [layerSlotOfGate, g.property]

private def indexedLayerSlots (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) :
    List (LayerSlot D level) :=
  (List.finRange N).map (layerSlotOfGate D level)

private abbrev layerReplayTapes (core capacity : ℕ) :
    Fin core ↪ Fin (core + 2 + 4 + capacity) :=
  Fin.castLEEmb (by omega)

open MultiTapeTM in
/-- Only the live registers other than the root matter when no gate is being replayed. -/
private def maskIdleReplayFrame {core : ℕ} {S : Type} (layout : ReplayVisitLayout core)
    (count : ℕ) (cfg : AuxPDA.Cfg core Bool Bool S input) : AuxPDA.Cfg core Bool Bool S input :=
  { cfg with
    tapes := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes layout.gate.frame
        (tapeOfList (List.replicate count.size true)) } }

open MultiTapeTM in
/-- Reusable scan tapes between callbacks. The saved seed is fixed, the accumulator may hold
the last tree's weight, and an absent cursor reply can leave the idle root word empty. -/
private structure NativeLayerScanData {core capacity N : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (r : LayerScanRegisters) (seed flag : List Bool) where
  replay : ∃ total, ReplayVisitReady layout
    (maskIdleReplayFrame layout N ⟨viewCfg (layerReplayTapes core capacity) cfg.tapes, cfg.stack⟩)
    ([] : List (Fin N)) ⟨seed, total⟩
  frame_word : ∃ word : List Bool, word.length ≤ N.size ∧
    cfg.tapes.workTapes (layerReplayTapes core capacity layout.gate.frame) = tapeOfList word
  cursor_word : cfg.tapes.workTapes (layerFrameLayout (core + 2) capacity 1) =
    tapeOfList (encLayerScanRegisters r)
  cursor_pos : cfg.tapes.workTapePos (layerFrameLayout (core + 2) capacity 1) = 0
  flag_word : cfg.tapes.workTapes
    (layerRegisterStoreLayout (core + 2) capacity (layerScanFlag (core := core)).castSucc 0) =
      tapeOfList flag
  flag_pos : cfg.tapes.workTapePos
    (layerRegisterStoreLayout (core + 2) capacity (layerScanFlag (core := core)).castSucc 0) = 0
  scratch : ∀ i, core + 1 ≤ i.val → i ≠ layerFrameLayout (core + 2) capacity 1 →
    cfg.tapes.workTapes i = (fun _ => none) ∧
      cfg.tapes.workTapePos i = if i = layerFrameLayout (core + 2) capacity 0 then 1 else 0

open MultiTapeTM in
private abbrev nativeLayerHasWeight {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (seed : List Bool) (total : ℕ) : Prop :=
  cfg.tapes.workTapes (layerReplayTapes core capacity layout.weight) =
    tapeOfList (encReplayWeightState ⟨seed, total⟩)

open MultiTapeTM in
private abbrev NativeLayerScanReady {core capacity N : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (r : LayerScanRegisters) (seed : List Bool) :=
  NativeLayerScanData (N := N) layout cfg r seed (encBool (decide (r.cursor < r.limit)))

open MultiTapeTM in
/-- A full-width prepared root restores the replay invariant on the actual work tapes. -/
private theorem NativeLayerScanData.replay_ready {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag word : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (hlen : word.length = N.size)
    (hword : cfg.tapes.workTapes (layerReplayTapes core capacity layout.gate.frame) =
      tapeOfList word) :
    ∃ total, ReplayVisitReady layout
      (⟨viewCfg (layerReplayTapes core capacity) cfg.tapes, cfg.stack⟩ :
        AuxPDA.Cfg core Bool Bool S input) ([] : List (Fin N)) ⟨seed, total⟩ := by
  obtain ⟨total, hready⟩ := ready.replay
  refine ⟨total, hready.of_frame_replaced word hlen rfl rfl rfl rfl hword ?_⟩
  intro i hi
  exact (Function.update_of_ne hi _ _).symm

private def preparedLayerReplyWords (answer : Option (List Bool)) : Fin 4 → List Bool :=
  ![answer.getD [], (if answer.isSome then [true] else []), [], []]

open MultiTapeTM in
private theorem preparedLayerReplyWords_eq (ws : Fin 4 → List Bool) (answer : Option (List Bool))
    (hanswer : ws 2 = encOption encBits answer) (hblank : ws 3 = []) :
    Function.update (installedLayerReplyWords ws) 2 [] = preparedLayerReplyWords answer := by
  funext i
  fin_cases i <;> cases answer <;>
    simp [installedLayerReplyWords, preparedLayerReplyWords, hanswer, hblank, encBits_apply]

private theorem layerGateInstallLayout_replay_separate {core capacity : ℕ}
    (root i : Fin core) (hi : i ≠ root) :
    layerReplayTapes core capacity i ∉
      Set.range (layerGateInstallLayout (capacity := capacity) root) := by
  rintro ⟨j, he⟩
  have hv := congrArg Fin.val he
  have hlt := i.isLt
  fin_cases j
  · exact hi (Fin.ext hv.symm)
  · change core = i.val at hv
    omega
  · change core + 5 = i.val at hv
    omega
  · change core + 1 = i.val at hv
    omega

open MultiTapeTM in
/-- Installing a cursor reply preserves the normalized scan data and only changes the idle
root and eligibility flag. A present reply gives a full-width word on the actual root tape. -/
private theorem NativeLayerScanData.prepare {core capacity : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (answer : Option (List Bool))
    (hwidth : ∀ word, answer = some word → word.length = N.size) (state : Option T) :
    let e := layerGateInstallLayout (capacity := capacity) layout.gate.frame
    let prepared := ⟨embed e (wordsCfgAt input 0 state (preparedLayerReplyWords answer) [])
      cfg.tapes.workTapes cfg.tapes.workTapePos, cfg.stack⟩
    NativeLayerScanData (N := N) layout prepared r seed (if answer.isSome then [true] else []) ∧
      ∀ word, answer = some word →
        ∃ total, ReplayVisitReady layout
          (⟨viewCfg (layerReplayTapes core capacity) prepared.tapes, prepared.stack⟩ :
            AuxPDA.Cfg core Bool Bool T input) ([] : List (Fin N)) ⟨seed, total⟩ ∧
          prepared.tapes.workTapes (layerReplayTapes core capacity layout.gate.frame) =
            tapeOfList word := by
  intro e prepared
  let lift := layerReplayTapes core capacity
  let cursor := layerFrameLayout (core + 2) capacity 1
  let preTape := layerFrameLayout (core + 2) capacity 0
  have hzero : e 0 = lift layout.gate.frame := rfl
  have hnear {i : Fin (core + 2 + 4 + capacity)} (hi : core + 2 ≤ i.val) (hne : i ≠ e 2) :
      i ∉ Set.range e := by
    rintro ⟨j, rfl⟩
    fin_cases j
    · change core + 2 ≤ layout.gate.frame.val at hi
      have hlt := layout.gate.frame.isLt
      omega
    · change core + 2 ≤ core at hi
      omega
    · exact hne rfl
    · change core + 2 ≤ core + 1 at hi
      omega
  have hcursor : cursor ∉ Set.range e := hnear (by change core + 2 ≤ core + 2; omega)
    (by
      intro he
      have hv := congrArg Fin.val he
      change core + 2 = core + 5 at hv
      omega)
  obtain ⟨total, hreplay⟩ := ready.replay
  have hcore : ReplayVisitReady layout
      (maskIdleReplayFrame layout N ⟨viewCfg lift prepared.tapes, prepared.stack⟩)
      ([] : List (Fin N)) ⟨seed, total⟩ := by
    let old : AuxPDA.Cfg core Bool Bool S input :=
      maskIdleReplayFrame layout N ⟨viewCfg lift cfg.tapes, cfg.stack⟩
    let new : AuxPDA.Cfg core Bool Bool T input :=
      maskIdleReplayFrame layout N ⟨viewCfg lift prepared.tapes, prepared.stack⟩
    have he : new = ⟨old.tapes.withState state, old.stack⟩ := by
      refine AuxPDA.Cfg.ext (Cfg.ext rfl hreplay.input_pos.symm ?_ ?_ hreplay.output_nil.symm) rfl
      · funext i
        change Function.update (fun j => prepared.tapes.workTapes (lift j)) layout.gate.frame
            (tapeOfList (List.replicate N.size true)) i =
          Function.update (fun j => cfg.tapes.workTapes (lift j)) layout.gate.frame
            (tapeOfList (List.replicate N.size true)) i
        by_cases hi : i = layout.gate.frame
        · subst i
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          change (embed e _ cfg.tapes.workTapes cfg.tapes.workTapePos).workTapes (lift i) = _
          rw [embed_workTapes_of_notMem_range _ _ _ _
            (layerGateInstallLayout_replay_separate _ _ hi)]
      · funext i
        change prepared.tapes.workTapePos (lift i) = cfg.tapes.workTapePos (lift i)
        by_cases hi : i = layout.gate.frame
        · subst i
          rw [← hzero, embed_workTapePos_embed]
          exact hreplay.frame_pos.symm
        · rw [embed_workTapePos_of_notMem_range _ _ _ _
            (layerGateInstallLayout_replay_separate _ _ hi)]
    change ReplayVisitReady layout new _ _
    rw [he]
    exact hreplay.withState state
  have hroot : prepared.tapes.workTapes (lift layout.gate.frame) =
      tapeOfList (answer.getD []) := by
    change (embed e _ cfg.tapes.workTapes cfg.tapes.workTapePos).workTapes
      (lift layout.gate.frame) = _
    rw [← hzero, embed_workTapes_embed]
    rfl
  have hlen : (answer.getD []).length ≤ N.size := by
    cases ha : answer with
    | none => simp
    | some word => exact (hwidth word ha).le
  have hflag :
      e 1 = layerRegisterStoreLayout (core + 2) capacity
        (layerScanFlag (core := core)).castSucc 0 := rfl
  have hd : NativeLayerScanData (N := N) layout prepared r seed
      (if answer.isSome then [true] else []) := by
    refine ⟨⟨total, hcore⟩, ⟨_, hlen, hroot⟩, ?_, ?_, ?_, ?_, ?_⟩
    · change (embed e _ cfg.tapes.workTapes cfg.tapes.workTapePos).workTapes cursor = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hcursor]
      exact ready.cursor_word
    · change (embed e _ cfg.tapes.workTapes cfg.tapes.workTapePos).workTapePos cursor = _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hcursor]
      exact ready.cursor_pos
    · rw [← hflag, embed_workTapes_embed]
      rfl
    · rw [← hflag, embed_workTapePos_embed]
      rfl
    · intro i hi hcur
      by_cases he : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := he
        rw [embed_workTapes_embed, embed_workTapePos_embed]
        fin_cases j
        · change core + 1 ≤ layout.gate.frame.val at hi
          have hlt := layout.gate.frame.isLt
          omega
        · change core + 1 ≤ core at hi
          omega
        · have hp : e 2 ≠ preTape := by
            intro he
            have hv := congrArg Fin.val he
            change core + 5 = core + 2 + 2 at hv
            omega
          simpa [preparedLayerReplyWords, wordsCfgAt] using hp
        · have hp : e 3 ≠ preTape := by
            intro he
            have hv := congrArg Fin.val he
            change core + 1 = core + 2 + 2 at hv
            omega
          simpa [preparedLayerReplyWords, wordsCfgAt] using hp
      · rw [embed_workTapes_of_notMem_range _ _ _ _ he,
          embed_workTapePos_of_notMem_range _ _ _ _ he]
        exact ready.scratch i hi hcur
  refine ⟨hd, ?_⟩
  intro word hw
  have ht : prepared.tapes.workTapes (lift layout.gate.frame) = tapeOfList word := by
    rw [hroot, hw]
    rfl
  obtain ⟨t, ht'⟩ := hd.replay_ready (hwidth word hw) ht
  exact ⟨t, ht', ht⟩

/-- Every unary callback can run in the same bank at an iteration boundary. -/
private theorem NativeLayerScanData.query_bank {core capacity k : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (h : k ≤ capacity)
    (i : Fin (k + 1)) :
    let tape := layerQueryLayout (core + 2) capacity k h i.castSucc
    cfg.tapes.workTapes tape = (fun _ => none) ∧ cfg.tapes.workTapePos tape = 0 := by
  intro tape
  have hge : core + 2 + 3 ≤ tape.val := layerQueryLayout_val_ge (core + 2) capacity k h i
  have hstate : tape ≠ layerFrameLayout (core + 2) capacity 1 := by
    intro he
    have hv := congrArg Fin.val he
    change tape.val = core + 2 at hv
    omega
  have hprefix : tape ≠ layerFrameLayout (core + 2) capacity 0 := by
    intro he
    have hv := congrArg Fin.val he
    change tape.val = core + 2 + 2 at hv
    omega
  simpa only [ite_eq_right hprefix] using ready.scratch tape (by omega) hstate

open MultiTapeTM in
/-- The raw cursor word and both framing tapes have the data and origins required by
the framed callback. -/
private theorem NativeLayerScanData.framing {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (i : Fin 3) :
    let framing := layerFrameLayout (core + 2) capacity
    cfg.tapes.workTapes (framing i) =
      (fun z => tapeOfList (![[], encLayerScanRegisters r, []] i) (z - (![1, 0, 0] i : ℤ))) ∧
      cfg.tapes.workTapePos (framing i) = ![1, 0, 0] i := by
  intro framing
  fin_cases i
  · have hs := ready.scratch (framing 0) (by change core + 1 ≤ core + 2 + 2; omega)
      (framing.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    have hp := hs.2
    change cfg.tapes.workTapePos (framing 0) = (if framing 0 = framing 0 then 1 else 0) at hp
    exact ⟨by simpa using hs.1, hp.trans (ite_eq_left rfl)⟩
  · change cfg.tapes.workTapes (framing 1) =
      (fun z => tapeOfList (encLayerScanRegisters r) (z - 0)) ∧
        cfg.tapes.workTapePos (framing 1) = 0
    simpa only [sub_zero] using And.intro ready.cursor_word ready.cursor_pos
  · have hs := ready.scratch (framing 2) (by change core + 1 ≤ core + 2 + 1; omega)
      (framing.injective.ne (by decide : (2 : Fin 3) ≠ 1))
    have hp := hs.2
    change cfg.tapes.workTapePos (framing 2) = (if framing 2 = framing 0 then 1 else 0) at hp
    exact ⟨by simpa using hs.1, hp.trans (ite_eq_right
      (framing.injective.ne (by decide : (2 : Fin 3) ≠ 0)))⟩

open MultiTapeTM in
private theorem NativeLayerScanData.framing_blank {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (i : Fin 3) (hi : i ≠ 1) :
    cfg.tapes.workTapes (layerFrameLayout (core + 2) capacity i) = fun _ => none := by
  let frames := layerFrameLayout (core + 2) capacity
  apply (ready.scratch (frames i) ?_ (frames.injective.ne hi)).1
  fin_cases i
  · change core + 1 ≤ core + 2 + 2
    omega
  · exact False.elim (hi rfl)
  · change core + 1 ≤ core + 2 + 1
    omega

open MultiTapeTM in
/-- The encoded cursor tape determines the numeric registers. -/
private theorem NativeLayerScanData.register_eq {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r s : LayerScanRegisters} {seed otherSeed flag otherFlag : List Bool}
    (first : NativeLayerScanData (N := N) layout cfg r seed flag)
    (second : NativeLayerScanData (N := N) layout cfg s otherSeed otherFlag) : r = s :=
  encLayerScanRegisters.injective (tapeOfList_injective
    (first.cursor_word.symm.trans second.cursor_word))

open MultiTapeTM in
/-- The compiled replay and the idle scan both start their work heads within one cell
of the origin. -/
private theorem NativeLayerScanData.compiled_head_bound {kw ki ko capacity : ℕ} {S : Type}
    {cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) (compiledReplayLayout kw ki ko) cfg r seed flag) :
    ∀ i, |cfg.tapes.workTapePos i| ≤ 1 := by
  intro i
  let core := replayWorkTapes kw ki ko
  let lift := layerReplayTapes core capacity
  by_cases hi : i.val < core
  · obtain ⟨_, hr⟩ := ready.replay
    let j : Fin core := ⟨i.val, hi⟩
    have hj : lift j = i := Fin.ext rfl
    rw [← hj]
    exact compiledReplayLayout_ready_head_bound hr j
  · let flagTape := layerRegisterStoreLayout (core + 2) capacity
      (layerScanFlag (core := core)).castSucc 0
    by_cases he : i.val = core
    · have heq : i = flagTape := Fin.ext he
      rw [heq, ready.flag_pos]
      decide
    · have hge : core + 1 ≤ i.val := by omega
      by_cases hc : i = layerFrameLayout (core + 2) capacity 1
      · rw [hc, ready.cursor_pos]
        decide
      · rw [(ready.scratch i hge hc).2]
        split <;> decide

open MultiTapeTM in
/-- The idle scan invariant certifies the physical replay status register. -/
private theorem NativeLayerScanData.success {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) :
    cfg.tapes.workTapeSymbols (layerReplayTapes core capacity layout.gate.status) = some true := by
  obtain ⟨_, replayed⟩ := ready.replay
  let lift := layerReplayTapes core capacity
  have hs := replayed.success
  change Function.update (fun i => cfg.tapes.workTapes (lift i)) layout.gate.frame
    (tapeOfList (List.replicate N.size true)) layout.gate.status
    (cfg.tapes.workTapePos (lift layout.gate.status)) = some true at hs
  rwa [Function.update_of_ne (layout.retained_ne_frame (by simp))] at hs

open MultiTapeTM in
private theorem NativeLayerScanData.withState {core capacity : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag) (state : Option T) :
    NativeLayerScanData (N := N) layout ⟨cfg.tapes.withState state, cfg.stack⟩ r seed flag := by
  obtain ⟨t, hreplay⟩ := ready.replay
  exact ⟨⟨t, hreplay.withState state⟩, ready.frame_word, ready.cursor_word, ready.cursor_pos,
    ready.flag_word, ready.flag_pos, ready.scratch⟩

open MultiTapeTM in
/-- A completed replay replaces its own tapes and keeps the outer scanner's registers. -/
private theorem NativeLayerScanData.embedReplay {core capacity : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {mid : AuxPDA.Cfg core Bool Bool T input}
    {r : LayerScanRegisters} {seed flag : List Bool} {total : ℕ}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (replayed : ReplayVisitReady layout mid ([] : List (Fin N)) ⟨seed, total⟩) :
    NativeLayerScanData (N := N) layout
      (mid.embedTapes (layerReplayTapes core capacity) cfg.tapes.workTapes cfg.tapes.workTapePos)
      r seed flag := by
  let lift := layerReplayTapes core capacity
  let out := mid.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos
  change NativeLayerScanData layout out r seed flag
  have houtside (i : Fin (core + 2 + 4 + capacity)) (hi : core ≤ i.val) :
      i ∉ Set.range lift := by
    rintro ⟨j, rfl⟩
    exact (Nat.not_le_of_lt j.isLt) hi
  have hwords (i : Fin (core + 2 + 4 + capacity)) (hi : core ≤ i.val) :
      out.tapes.workTapes i = cfg.tapes.workTapes i :=
    embed_workTapes_of_notMem_range _ _ _ _ (houtside i hi)
  have hheads (i : Fin (core + 2 + 4 + capacity)) (hi : core ≤ i.val) :
      out.tapes.workTapePos i = cfg.tapes.workTapePos i :=
    embed_workTapePos_of_notMem_range _ _ _ _ (houtside i hi)
  have hview : viewCfg lift out.tapes = mid.tapes :=
    viewCfg_embed lift mid.tapes cfg.tapes.workTapes cfg.tapes.workTapePos
  obtain ⟨word, hlen, hw⟩ := replayed.frame_word
  refine ⟨?_, ⟨word, hlen.le, (embed_workTapes_embed lift _ _ _ _).trans hw⟩,
    (hwords _ (by change core ≤ core + 2; omega)).trans ready.cursor_word,
    (hheads _ (by change core ≤ core + 2; omega)).trans ready.cursor_pos,
    (hwords _ (Nat.le_refl core)).trans ready.flag_word,
    (hheads _ (Nat.le_refl core)).trans ready.flag_pos, ?_⟩
  · rw [hview]
    refine ⟨total, replayed.of_frame_replaced _ (List.length_replicate) rfl rfl rfl rfl
      (Function.update_self _ _ _) ?_⟩
    intro i hi
    exact Function.update_of_ne hi _ _
  · intro i hi hc
    obtain ⟨hw, hh⟩ := ready.scratch i hi hc
    exact ⟨(hwords i (by omega)).trans hw, (hheads i (by omega)).trans hh⟩

open MultiTapeTM in
/-- Updating the cursor or the loop flag leaves the saved root, seed, and bank intact. -/
private theorem NativeLayerScanData.writeRegisters {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (next : LayerScanRegisters) (nextFlag : List Bool) :
    let cursor := layerFrameLayout (core + 2) capacity 1
    let guard := layerRegisterStoreLayout (core + 2) capacity
      (layerScanFlag (core := core)).castSucc 0
    let out := { cfg with
      tapes := { cfg.tapes with
        workTapes := Function.update
          (Function.update cfg.tapes.workTapes cursor (tapeOfList (encLayerScanRegisters next)))
          guard (tapeOfList nextFlag) } }
    NativeLayerScanData (N := N) layout out next seed nextFlag := by
  intro cursor guard out
  let lift := layerReplayTapes core capacity
  have hcg : cursor ≠ guard := by
    intro he
    have hv := congrArg Fin.val he
    change core + 2 = core at hv
    omega
  have hkeep (i : Fin (core + 2 + 4 + capacity)) (hc : i ≠ cursor) (hg : i ≠ guard) :
      out.tapes.workTapes i = cfg.tapes.workTapes i := by
    change Function.update (Function.update cfg.tapes.workTapes cursor
      (tapeOfList (encLayerScanRegisters next))) guard (tapeOfList nextFlag) i = _
    rw [Function.update_of_ne hg, Function.update_of_ne hc]
  have hcore (i : Fin core) :
      out.tapes.workTapes (lift i) = cfg.tapes.workTapes (lift i) := by
    apply hkeep
    · intro he
      have hv := congrArg Fin.val he
      change i.val = core + 2 at hv
      have := i.isLt
      omega
    · intro he
      exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
  have hv : viewCfg lift out.tapes = viewCfg lift cfg.tapes :=
    Cfg.ext rfl rfl (funext hcore) rfl rfl
  obtain ⟨word, hlen, hword⟩ := ready.frame_word
  refine ⟨?_, ⟨word, hlen, (hcore _).trans hword⟩, ?_, ready.cursor_pos, ?_,
    ready.flag_pos, ?_⟩
  · change ∃ total, ReplayVisitReady layout
      (maskIdleReplayFrame layout N ⟨viewCfg lift out.tapes, cfg.stack⟩)
      ([] : List (Fin N)) ⟨seed, total⟩
    rw [hv]
    exact ready.replay
  · change Function.update (Function.update cfg.tapes.workTapes cursor
      (tapeOfList (encLayerScanRegisters next))) guard (tapeOfList nextFlag) cursor = _
    rw [Function.update_of_ne hcg, Function.update_self]
  · exact Function.update_self _ _ _
  · intro i hi hcur
    have hguard : i ≠ guard := by
      intro he
      rw [he] at hi
      change core + 1 ≤ core at hi
      omega
    obtain ⟨hw, hp⟩ := ready.scratch i hi hcur
    exact ⟨(hkeep i hcur hguard).trans hw, hp⟩

open MultiTapeTM in
/-- Writing just the cursor preserves the idle root, flag, and callback workspace. -/
private theorem NativeLayerScanData.writeCursor {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (next : LayerScanRegisters) :
    let cursor := layerFrameLayout (core + 2) capacity 1
    let data := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes cursor
        (tapeOfList (encLayerScanRegisters next)) }
    NativeLayerScanData (N := N) layout ⟨data, cfg.stack⟩ next seed flag := by
  intro cursor data
  let guard :=
    layerRegisterStoreLayout (core + 2) capacity (layerScanFlag (core := core)).castSucc 0
  have hg : guard ≠ cursor := by
    intro he
    have hv := congrArg Fin.val he
    change core = core + 2 at hv
    omega
  have hsame : data.workTapes guard = tapeOfList flag :=
    (Function.update_of_ne hg _ _).trans ready.flag_word
  have hdata := ready.writeRegisters next flag
  change NativeLayerScanData (N := N) layout
    ⟨{ data with workTapes := Function.update data.workTapes guard (tapeOfList flag) }, cfg.stack⟩
    next seed flag at hdata
  rwa [← hsame, Function.update_eq_self] at hdata

open MultiTapeTM in
/-- The successful tally update restores the scanner invariant at the recorded cursor. -/
private theorem NativeLayerScanData.recordReplay {core capacity : ℕ} {S T U : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {mid : AuxPDA.Cfg core Bool Bool T input}
    {r : LayerScanRegisters} {seed flag : List Bool} {total : ℕ}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (replayed : ReplayVisitReady layout mid ([] : List (Fin N)) ⟨seed, total⟩)
    (state : Option U) :
    let embedded := mid.embedTapes (layerReplayTapes core capacity)
      cfg.tapes.workTapes cfg.tapes.workTapePos
    let done := { embedded.tapes with
      workTapes := Function.update embedded.tapes.workTapes (layerFrameLayout (core + 2) capacity 1)
        (tapeOfList (encLayerScanRegisters (r.record total))) }
    let out := ⟨done.withState state, embedded.stack⟩
    NativeLayerScanData (N := N) layout out (r.record total) seed flag ∧
      nativeLayerHasWeight layout out seed total := by
  intro embedded done out
  refine ⟨((ready.embedReplay replayed).writeCursor (r.record total)).withState state, ?_⟩
  let lift := layerReplayTapes core capacity
  let cursor := layerFrameLayout (core + 2) capacity 1
  have hne : lift layout.weight ≠ cursor := by
    intro he
    have hv := congrArg Fin.val he
    change layout.weight.val = core + 2 at hv
    have hi := layout.weight.isLt
    omega
  change Function.update embedded.tapes.workTapes cursor
    (tapeOfList (encLayerScanRegisters (r.record total))) (lift layout.weight) = _
  rw [Function.update_of_ne hne]
  change (embed lift mid.tapes cfg.tapes.workTapes cfg.tapes.workTapePos).workTapes
    (lift layout.weight) = _
  rw [embed_workTapes_embed]
  exact replayed.weight_word

open MultiTapeTM in
/-- Reset the weight on the actual prepared tapes. The unique complete trace produces the
zero-total core configuration used to start the selected root replay. -/
private theorem NativeLayerScanData.reset_runBranch {core capacity k : ℕ} {S Q : Type}
    {layout : ReplayVisitLayout core} {r : LayerScanRegisters} {seed flag : List Bool} {total : ℕ}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (prepared : ReplayVisitReady layout
      ⟨viewCfg (layerReplayTapes core capacity) cfg.tapes, cfg.stack⟩
      ([] : List (Fin N)) ⟨seed, total⟩)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encReplayWeightState ⟨seed, total⟩)
      (encReplayWeightState ⟨seed, 0⟩) clock space) :
    let kept : Fin core ↪ Fin (core + 2) := Fin.castLEEmb (by omega)
    let lift := layerReplayTapes core capacity
    let current : AuxPDA.Cfg core Bool Bool S input := ⟨viewCfg lift cfg.tapes, cfg.stack⟩
    let next := { current with
      tapes := { current.tapes with
        workTapes := Function.update current.tapes.workTapes layout.weight
          (tapeOfList (encReplayWeightState ⟨seed, 0⟩)) } }
    let embedded := next.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos
    let machine := resetNativeLayerReplayWeight tm h (kept layout.weight)
    let start := Sequential.start machine cfg
    let done := ⟨embedded.tapes.withState none, embedded.stack⟩
    let word := encReplayWeightState ⟨seed, total⟩
    let answer := encReplayWeightState ⟨seed, 0⟩
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (word.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (frame word)
    ReplayVisitReady layout next ([] : List (Fin N)) ⟨seed, 0⟩ ∧
      machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃ trace, machine.runBranch start trace = some done ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = done) ∧
      ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (core + 2 + 4 + capacity - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro kept lift current next embedded machine start done word answer pack store clear
  have he : current.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos = cfg :=
    AuxPDA.Cfg.ext (embed_viewCfg lift cfg.tapes) rfl
  obtain ⟨hn, hc, ⟨trace, ht, _⟩, hs⟩ :=
    resetNativeLayerReplayWeight_runBranch tm h kept layout current ⟨seed, total⟩ prepared
      cfg.tapes.workTapes cfg.tapes.workTapePos
      (fun i => (ready.query_bank h i).1) (fun i => (ready.query_bank h i).2)
      ready.framing_blank (fun i _ => (ready.framing i).2) clock space hquery
  change machine.HaltsWithin _ (Sequential.start machine
    (current.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos)) at hc
  change machine.runBranch (Sequential.start machine
    (current.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos)) trace = some done at ht
  rw [he] at hc ht
  refine ⟨hn, hc, ⟨trace, ht, ?_⟩, ?_⟩
  · intro other out hr hh
    let reg := (kept layout.weight).castSucc
    let query := layerQueryLayout (core + 2) capacity k h
    let framing := layerRegisterFrameLayout (core + 2) capacity reg
    let copy := layerRegisterStoreLayout (core + 2) capacity reg
    have hi := runBranch_unique_of_actions_length_le_one machine
      (updateFramedReplayRegister_actions_length_le_one tm query framing copy) hr ht hh rfl
    exact ⟨hi, Option.some.inj ((hi ▸ hr).symm.trans ht)⟩
  · intro radius hrad trace out hr
    have hrad' : ∀ i, |(current.embedTapes lift cfg.tapes.workTapes
        cfg.tapes.workTapePos).tapes.workTapePos i| ≤ (radius : ℤ) := by
      rw [he]
      exact hrad
    exact hs hrad' trace out ((congrArg (Sequential.start machine) he).symm ▸ hr)

open MultiTapeTM in
private def layerRecordClock (weight : ReplayWeightState) (r : LayerScanRegisters) (clock : ℕ) :
    ℕ :=
  packedLayerUpdateClock (encReplayWeightState weight) (encLayerScanRegisters r)
    (encLayerScanRegisters (r.record weight.total)) clock

open MultiTapeTM in
private def layerRecordRadius (weight : ReplayWeightState) (r : LayerScanRegisters)
    (extra space radius : ℕ) : ℕ :=
  packedLayerUpdateRadius (encReplayWeightState weight) (encLayerScanRegisters r)
    (encLayerScanRegisters (r.record weight.total)) extra space radius

open MultiTapeTM in
/-- On the physical scan layout, a successful root replay is followed by exactly one tally
update. Rejected root traces bypass the update, and the clock covers both outcomes. -/
private theorem NativeLayerScanData.replayAndRecord_runBranch
    {core capacity k : ℕ} {S Replay Q : Type}
    {layout : ReplayVisitLayout core} {r : LayerScanRegisters} {seed flag : List Bool}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (replay : CountingAuxPDA core Bool Bool Replay)
    (root : AuxPDA.Cfg core Bool Bool Replay input)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity)
    (replayClock clock space updateClock : ℕ) (hreplay : replay.HaltsWithin replayClock root)
    (totalAt : AuxPDA.Cfg core Bool Bool Replay input → ℕ)
    (hready : ∀ trace out, replay.runBranch root trace = some out → out.Halted →
      out.tapes.workTapeSymbols layout.gate.status = some true →
      ReplayVisitReady layout out ([] : List (Fin N)) ⟨seed, totalAt out⟩)
    (hcallback : ∀ trace out, replay.runBranch root trace = some out → out.Halted →
      out.tapes.workTapeSymbols layout.gate.status = some true →
      let weight : ReplayWeightState := ⟨seed, totalAt out⟩
      ReplayBufferedQuery tm input (encLayerScanRecord (weight, r))
          (encLayerScanRegisters (r.record weight.total)) clock space ∧
        layerRecordClock weight r clock ≤ updateClock) :
    let kept : Fin core ↪ Fin (core + 2) := Fin.castLEEmb (by omega)
    let lift := layerReplayTapes core capacity
    let cells := cfg.tapes.workTapes
    let heads := cfg.tapes.workTapePos
    let record := recordNativeLayerSlot tm (kept layout.weight) h
    let finish := runIfLayerStepSucceeded (lift layout.gate.status) record
    let machine := replayAndRecordNativeLayerSlot replay kept layout.gate.status layout.weight tm h
    let start := Sequential.left finish (root.embedTapes lift cells heads)
    machine.HaltsWithin (replayClock + (max updateClock 1 + 1)) start ∧
      (∀ trace mid, replay.runBranch root trace = some mid → mid.Halted →
        mid.tapes.workTapeSymbols layout.gate.status = some true →
        ∃ out, out.Halted ∧
          NativeLayerScanData (N := N) layout (Sequential.right (First := Replay) out)
            (r.record (totalAt mid)) seed flag ∧
          ∃ after, machine.runBranch start (trace ++ (0 :: after)) =
            some (Sequential.right out) ∧
            ∀ other stopped, machine.runBranch start (trace ++ (0 :: other)) = some stopped →
              stopped.Halted → other = after ∧ stopped = Sequential.right out) ∧
      (∀ trace out, out.Halted →
        out.tapes.workTapeSymbols (lift layout.gate.status) = some true →
        machine.runBranch start trace = some (Sequential.right out) →
        ∃ before mid after, trace = before ++ (0 :: after) ∧
          replay.runBranch root before = some mid ∧ mid.Halted ∧
          mid.tapes.workTapeSymbols layout.gate.status = some true ∧
          NativeLayerScanData (N := N) layout (Sequential.right (First := Replay) out)
            (r.record (totalAt mid)) seed flag ∧
          nativeLayerHasWeight layout (Sequential.right (First := Replay) out)
            seed (totalAt mid)) ∧
      ∀ replayRadius recordRadius : ℕ,
        (∀ i, |heads i| ≤ (replayRadius : ℤ)) →
        (∀ trace out, replay.runBranch root trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (replayRadius : ℤ)) →
        (∀ trace out, replay.runBranch root trace = some out → out.Halted →
          out.tapes.workTapeSymbols layout.gate.status = some true →
          layerRecordRadius ⟨seed, totalAt out⟩ r
            (core + 2 + 4 + capacity - (k + 1 + 1)) space replayRadius ≤ recordRadius) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (replayRadius + 1) recordRadius : ℕ) := by
  intro kept lift cells heads record finish machine start
  let final (mid : AuxPDA.Cfg core Bool Bool Replay input) :=
    let embedded := mid.embedTapes lift cells heads
    let done := { embedded.tapes with
      workTapes := Function.update embedded.tapes.workTapes
        (layerFrameLayout (core + 2) capacity 1)
        (tapeOfList (encLayerScanRegisters (r.record (totalAt mid)))) }
    Dispatch.embed (State := LayerContinuationState (layerMachineState record)) true
      ⟨done.withState none, embedded.stack⟩
  have hblank (i : Fin (k + 1)) : cells (layerQueryLayout (core + 2) capacity k h i.castSucc) =
      fun _ => none := (ready.query_bank h i).1
  have hhead (i : Fin (k + 1)) : heads (layerQueryLayout (core + 2) capacity k h i.castSucc) =
      0 := (ready.query_bank h i).2
  have hpos (i : Fin 3) : heads (layerFrameLayout (core + 2) capacity i) = ![1, 0, 0] i :=
    (ready.framing i).2
  let extended := replay.extendTapes lift
  let status := lift layout.gate.status
  have hstatus (mid : AuxPDA.Cfg core Bool Bool Replay input) :
      (mid.embedTapes lift cells heads).tapes.workTapeSymbols status =
        mid.tapes.workTapeSymbols layout.gate.status :=
    embed_workTapeSymbols_embed lift mid.tapes cells heads layout.gate.status
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (finishLayerStepIfSuccessful extended status record).HaltsWithin _ _
    apply finishLayerStepIfSuccessful_haltsWithin extended status record _ replayClock updateClock
      (hreplay.embedTapes lift cells heads)
    intro trace out hr hh hf
    change (replay.extendTapes lift).runBranch (root.embedTapes lift cells heads) trace =
      some out at hr
    rw [runBranch_embedTapes] at hr
    obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp hr
    have hmid : mid.Halted := hh
    have hsuccess := (hstatus mid).symm.trans hf
    obtain ⟨hc, hb⟩ := hcallback trace mid hm hmid hsuccess
    obtain ⟨hclock, _, _⟩ := recordNativeLayerSlot_afterReplay tm h kept layout r
      ⟨seed, totalAt mid⟩ mid (hready trace mid hm hmid hsuccess) clock space hc cells heads
      hblank hhead ready.cursor_word ready.framing_blank hpos
    exact hclock.mono hb
  · intro trace mid hr hh success
    let embedded := mid.embedTapes lift cells heads
    obtain ⟨hc, _⟩ := hcallback trace mid hr hh success
    obtain ⟨_, ⟨after, hafter, hu⟩, _⟩ := recordNativeLayerSlot_afterReplay tm h kept layout r
      ⟨seed, totalAt mid⟩ mid (hready trace mid hr hh success) clock space hc cells heads
      hblank hhead ready.cursor_word ready.framing_blank hpos
    have he : extended.runBranch (root.embedTapes lift cells heads) trace = some embedded := by
      change (replay.extendTapes lift).runBranch _ trace = _
      rw [runBranch_embedTapes, hr]
      rfl
    have hhalt : embedded.Halted := hh
    have htag : Dispatch.selected (layerSucceededChoice status) embedded = true := by
      change (embedded.tapes.workTapeSymbols status == some true) = true
      exact beq_iff_eq.mpr ((hstatus mid).trans success)
    have htail (indices : List ℕ) :
        finish.runBranch (Sequential.start finish embedded) (0 :: indices) =
          (record.runBranch (Sequential.start record embedded) indices).map
            (Dispatch.embed (State := LayerContinuationState _) true) := by
      change (dispatch (layerContinuationCase record) (layerSucceededChoice status)).runBranch
        (Dispatch.entry _ embedded) (0 :: indices) = _
      rw [Dispatch.runBranch_entry, htag, ite_eq_left (show (0 : ℕ) = 0 from rfl)]
      rfl
    refine ⟨final mid, rfl, (ready.recordReplay (hready trace mid hr hh success) none).1,
      after, ?_, ?_⟩
    · apply Sequential.runBranch_append extended finish he hhalt
      rw [htail]
      exact congrArg (Option.map (Dispatch.embed (State := LayerContinuationState _) true))
        hafter
    · intro other stopped ho hstop
      change (extended.seq finish).runBranch (Sequential.left finish
        (root.embedTapes lift cells heads)) (trace ++ (0 :: other)) = some stopped at ho
      rw [Sequential.runBranch_suffix extended finish he hhalt, htail] at ho
      obtain ⟨outer, houter, rfl⟩ := Option.map_eq_some_iff.mp ho
      obtain ⟨out, hrun, rfl⟩ := Option.map_eq_some_iff.mp houter
      have hh' : (Dispatch.embed (State := LayerContinuationState _) true out).Halted :=
        Option.map_eq_none_iff.mp hstop
      obtain ⟨heq, rfl⟩ := hu other out hrun ((Dispatch.embed_halted_iff true out).mp hh')
      exact ⟨heq, rfl⟩
  · intro trace out hout hsuccess hrun
    obtain ⟨before, embedded, after, ended, htrace, hb, hh, ht, he⟩ :=
      (finishLayerStepIfSuccessful_runBranch_iff extended status record
        (root.embedTapes lift cells heads) out hout trace).mp hrun
    change (replay.extendTapes lift).runBranch (root.embedTapes lift cells heads) before =
      some embedded at hb
    rw [runBranch_embedTapes] at hb
    obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp hb
    have hhalt : mid.Halted := hh
    let embedded := mid.embedTapes lift cells heads
    let tag := Dispatch.selected (layerSucceededChoice status) embedded
    change AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool (LayerContinuationState _ tag)
      input at ended
    change (layerContinuationCase record tag).runBranch
      (Dispatch.start (layerContinuationCase record) tag embedded) after = some ended at ht
    change Dispatch.embed tag ended = out at he
    have heq : tag = (embedded.tapes.workTapeSymbols status == some true) := rfl
    revert he ht ended
    generalize htag : tag = selected
    intro ended ht he
    cases selected with
    | false =>
      have hend : ended.Halted := (Dispatch.embed_halted_iff false ended).mp (he ▸ hout)
      obtain ⟨_, _, _, hall⟩ := layerContinuationCase_rejected record embedded
      obtain ⟨_, rfl⟩ := hall after ended ht hend
      rw [← he] at hsuccess
      have hs : embedded.tapes.workTapeSymbols status = some true := hsuccess
      exact False.elim (Bool.false_ne_true (htag.symm.trans
        (heq.trans (beq_iff_eq.mpr hs))))
    | true =>
      have hmid : mid.tapes.workTapeSymbols layout.gate.status = some true :=
        (hstatus mid).symm.trans (beq_iff_eq.mp (heq.symm.trans htag))
      have hend : ended.Halted := (Dispatch.embed_halted_iff true ended).mp (he ▸ hout)
      obtain ⟨hc, _⟩ := hcallback before mid hm hhalt hmid
      obtain ⟨_, ⟨_, _, hall⟩, _⟩ := recordNativeLayerSlot_afterReplay tm h kept layout r
        ⟨seed, totalAt mid⟩ mid (hready before mid hm hhalt hmid) clock space hc cells heads
        hblank hhead ready.cursor_word ready.framing_blank hpos
      obtain ⟨_, rfl⟩ := hall after ended ht hend
      refine ⟨before, mid, after, htrace, hm, hhalt, hmid, ?_⟩
      rw [← he]
      exact ready.recordReplay (hready before mid hm hhalt hmid) none
  · intro replayRadius recordRadius hheads hreplayPos hrecordPos
    have hextended (trace : List ℕ) out
        (hrun : extended.runBranch (root.embedTapes lift cells heads) trace = some out)
        (i : Fin (core + 2 + 4 + capacity)) :
        |out.tapes.workTapePos i| ≤ (replayRadius : ℤ) := by
      change (replay.extendTapes lift).runBranch (root.embedTapes lift cells heads) trace =
        some out at hrun
      rw [runBranch_embedTapes] at hrun
      obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp hrun
      change |(embed lift mid.tapes cells heads).workTapePos i| ≤ (replayRadius : ℤ)
      by_cases hi : i ∈ Set.range lift
      · obtain ⟨j, rfl⟩ := hi
        rw [embed_workTapePos_embed]
        exact hreplayPos trace mid hm j
      · rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
        exact hheads i
    apply finishLayerStepIfSuccessful_abs_workTapePos_le extended status record
      (root.embedTapes lift cells heads) replayRadius recordRadius hextended
    intro trace out hrun hhalt hsuccess suffix next hnext i
    have hposOut := hextended trace out hrun
    change (replay.extendTapes lift).runBranch (root.embedTapes lift cells heads) trace =
      some out at hrun
    rw [runBranch_embedTapes] at hrun
    obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp hrun
    have hmid : mid.Halted := hhalt
    have hstatusMid := (hstatus mid).symm.trans hsuccess
    obtain ⟨hc, _⟩ := hcallback trace mid hm hmid hstatusMid
    obtain ⟨_, _, hspace⟩ := recordNativeLayerSlot_afterReplay tm h kept layout r
      ⟨seed, totalAt mid⟩ mid (hready trace mid hm hmid hstatusMid) clock space hc cells heads
      hblank hhead ready.cursor_word ready.framing_blank hpos
    exact (hspace hposOut suffix next hnext i).trans
      (Int.ofNat_le.mpr (hrecordPos trace mid hm hmid hstatusMid))

open MultiTapeTM in
private def layerResetClock (weight : ReplayWeightState) (clock : ℕ) : ℕ :=
  let word := encReplayWeightState weight
  let answer := encReplayWeightState weight.resetTotal
  6 * word.length + 15 + clock +
    ((2 + 3 * (word.length + 1) + 1) + (3 * answer.length + 10) +
      replayReplyClearClock answer (frame word))

open MultiTapeTM in
private def layerResetRadius (weight : ReplayWeightState) (extra space radius : ℕ) : ℕ :=
  let word := encReplayWeightState weight
  let answer := encReplayWeightState weight.resetTotal
  max (radius + (6 * word.length + 15)) (max 1 radius + (space + extra)) +
    ((2 + 3 * (word.length + 1) + 1) + (3 * answer.length + 10) +
      replayReplyClearClock answer (frame word))

open MultiTapeTM in
private abbrev nativePreparedReplayRoot {core capacity : ℕ} {S Replay : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input) (seed : List Bool)
    (replay : CountingAuxPDA core Bool Bool Replay) : AuxPDA.Cfg core Bool Bool Replay input :=
  let view := viewCfg (layerReplayTapes core capacity) cfg.tapes
  ⟨{ view.withState (some replay.q₀) with
    workTapes := Function.update view.workTapes layout.weight
      (tapeOfList (encReplayWeightState ⟨seed, 0⟩)) }, cfg.stack⟩

open MultiTapeTM in
/-- On the selected branch, reset the replay total before visiting the prepared root.
Each successful root trace has one complete tally suffix, and every successful completion
records the weight of its root trace. -/
private theorem NativeLayerScanData.visit_runBranch
    {core capacity kz kr : ℕ} {S Replay Qz Qr : Type}
    {layout : ReplayVisitLayout core} {r : LayerScanRegisters} {seed flag : List Bool} {total : ℕ}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (prepared : ReplayVisitReady layout
      ⟨viewCfg (layerReplayTapes core capacity) cfg.tapes, cfg.stack⟩
      ([] : List (Fin N)) ⟨seed, total⟩)
    (replay : CountingAuxPDA core Bool Bool Replay)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (hz : kz ≤ capacity)
    (recordTM : MultiTapeTM (kr + 1) Bool Qr) (hr : kr ≤ capacity)
    (resetClock resetSpace : ℕ)
    (hreset : ReplayBufferedQuery resetTM input (encReplayWeightState ⟨seed, total⟩)
      (encReplayWeightState ⟨seed, 0⟩) resetClock resetSpace) :
    let kept : Fin core ↪ Fin (core + 2) := Fin.castLEEmb (by omega)
    let lift := layerReplayTapes core capacity
    let reset := resetNativeLayerReplayWeight resetTM hz (kept layout.weight)
    let act := replayAndRecordNativeLayerSlot replay kept layout.gate.status layout.weight
      recordTM hr
    let machine := reset.seq act
    let start := Sequential.start machine cfg
    let root := nativePreparedReplayRoot layout cfg seed replay
    let resetCost := layerResetClock ⟨seed, total⟩ resetClock
    let resetRadius := layerResetRadius ⟨seed, total⟩
      (core + 2 + 4 + capacity - (kz + 1 + 1)) resetSpace
    ∀ (replayClock recordClock recordSpace updateClock : ℕ)
      (totalAt : AuxPDA.Cfg core Bool Bool Replay input → ℕ),
      replay.HaltsWithin replayClock root →
      (∀ trace out, replay.runBranch root trace = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin N)) ⟨seed, totalAt out⟩) →
      (∀ trace out, replay.runBranch root trace = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        let weight : ReplayWeightState := ⟨seed, totalAt out⟩
        ReplayBufferedQuery recordTM input (encLayerScanRecord (weight, r))
            (encLayerScanRegisters (r.record weight.total)) recordClock recordSpace ∧
          layerRecordClock weight r recordClock ≤ updateClock) →
      ReplayVisitReady layout root ([] : List (Fin N)) ⟨seed, 0⟩ ∧
        machine.HaltsWithin (resetCost + (replayClock + (max updateClock 1 + 1))) start ∧
        (∃ resetTrace,
          (∀ before mid, replay.runBranch root before = some mid → mid.Halted →
            mid.tapes.workTapeSymbols layout.gate.status = some true →
            ∃ out, out.Halted ∧ NativeLayerScanData (N := N) layout out
              (r.record (totalAt mid)) seed flag ∧
              ∃ after, machine.runBranch start (resetTrace ++ (before ++ (0 :: after))) =
                some out ∧
                ∀ other stopped,
                  machine.runBranch start (resetTrace ++ (before ++ (0 :: other))) =
                    some stopped →
                  stopped.Halted → other = after ∧ stopped = out) ∧
          ∀ trace out, out.Halted →
            out.tapes.workTapeSymbols (lift layout.gate.status) = some true →
            machine.runBranch start trace = some out →
            ∃ before mid after, trace = resetTrace ++ (before ++ (0 :: after)) ∧
              replay.runBranch root before = some mid ∧ mid.Halted ∧
              mid.tapes.workTapeSymbols layout.gate.status = some true ∧
              NativeLayerScanData (N := N) layout out (r.record (totalAt mid)) seed flag ∧
              nativeLayerHasWeight layout out seed (totalAt mid)) ∧
        ∀ startRadius replayRadius recordRadius : ℕ,
          (∀ i, |cfg.tapes.workTapePos i| ≤ (startRadius : ℤ)) →
          startRadius ≤ replayRadius →
          (∀ trace out, replay.runBranch root trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (replayRadius : ℤ)) →
          (∀ trace out, replay.runBranch root trace = some out → out.Halted →
            out.tapes.workTapeSymbols layout.gate.status = some true →
            layerRecordRadius ⟨seed, totalAt out⟩ r
              (core + 2 + 4 + capacity - (kr + 1 + 1)) recordSpace replayRadius ≤
                recordRadius) →
          ∀ trace out, machine.runBranch start trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤
              (max (resetRadius startRadius) (max (replayRadius + 1) recordRadius) : ℕ) := by
  intro kept lift reset act machine start root resetCost resetRadius
    replayClock recordClock recordSpace updateClock totalAt hclock hready hcallback
  obtain ⟨hroot, hresetClock, ⟨resetTrace, hprefix, hall⟩, hresetPos⟩ :=
    ready.reset_runBranch prepared resetTM hz resetClock resetSpace hreset
  obtain ⟨hact, happend, hsplit, hactPos⟩ := ready.replayAndRecord_runBranch replay root recordTM hr
    replayClock recordClock recordSpace updateClock hclock totalAt hready hcallback
  let view := viewCfg lift cfg.tapes
  let answer := encReplayWeightState ⟨seed, 0⟩
  let next := { view with
    workTapes := Function.update view.workTapes layout.weight (tapeOfList answer) }
  let middle : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool (layerMachineState reset) input :=
    ⟨(embed lift next cfg.tapes.workTapes cfg.tapes.workTapePos).withState none, cfg.stack⟩
  let first := Sequential.start reset cfg
  change reset.runBranch first resetTrace = some middle at hprefix
  have hstart : start = Sequential.left act first := by
    simp only [start, machine, first, Sequential.start, Sequential.left, seq_q₀, Cfg.withState,
      Cfg.mapState, Option.elim_some]
  have hentry : Sequential.start act middle =
      Sequential.left
        (runIfLayerStepSucceeded (lift layout.gate.status) (recordNativeLayerSlot recordTM
          (kept layout.weight) hr))
        (root.embedTapes lift cfg.tapes.workTapes cfg.tapes.workTapePos) := by
    simp only [act, replayAndRecordNativeLayerSlot, finishLayerStepIfSuccessful, seq_q₀,
      Sequential.start, Sequential.left, Cfg.withState, Cfg.mapState]
    rfl
  have hphase : act.HaltsWithin (replayClock + (max updateClock 1 + 1))
      (Sequential.start act middle) := hentry.symm ▸ hact
  refine ⟨hroot.withState (some replay.q₀), ?_, ⟨resetTrace, ?_, ?_⟩, ?_⟩
  · rw [hstart]
    apply Sequential.haltsWithin_left reset act hresetClock
    intro trace out hrun hh
    obtain ⟨_, rfl⟩ := hall trace out hrun hh
    exact hphase
  · intro before mid hb hh hs
    obtain ⟨out, hhalt, hdata, after, hafter, hu⟩ := happend before mid hb hh hs
    let final := Sequential.right (First := Replay) out
    have hfinal : final.Halted := Option.map_eq_none_iff.mpr hhalt
    have hdone : (Sequential.right (First := layerMachineState reset) final).Halted :=
      Option.map_eq_none_iff.mpr hfinal
    have hd : Sequential.right (First := layerMachineState reset) final =
        ⟨final.tapes.withState none, final.stack⟩ :=
      AuxPDA.Cfg.ext (Cfg.ext hdone rfl rfl rfl rfl) rfl
    refine ⟨Sequential.right final, hdone, ?_, after, ?_, ?_⟩
    · rw [hd]
      exact hdata.withState none
    · rw [hstart]
      exact Sequential.runBranch_append reset act hprefix rfl (hentry.symm ▸ hafter)
    · intro other stopped ho hstop
      rw [hstart,
        Sequential.runBranch_suffix reset act hprefix (show middle.Halted from rfl)] at ho
      obtain ⟨settled, hsettled, rfl⟩ := Option.map_eq_some_iff.mp ho
      rw [hentry] at hsettled
      obtain ⟨heq, rfl⟩ := hu other settled hsettled (Option.map_eq_none_iff.mp hstop)
      exact ⟨heq, rfl⟩
  · intro trace out hh hs hrun
    let final : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool (layerMachineState act) input :=
      ⟨out.tapes.withState none, out.stack⟩
    have hout : Sequential.right (First := layerMachineState reset) final = out :=
      AuxPDA.Cfg.ext (Cfg.ext hh.symm rfl rfl rfl rfl) rfl
    rw [hstart, ← hout] at hrun
    obtain ⟨initialTrace, ⟨mid, tail, ht, hb, hm, htail⟩, _⟩ :=
      (Sequential.runBranch_eq_some_iff_unique_prefix reset act first final rfl trace).mp hrun
    obtain ⟨rfl, rfl⟩ := hall initialTrace mid hb hm
    let finish := runIfLayerStepSucceeded (lift layout.gate.status)
      (recordNativeLayerSlot recordTM (kept layout.weight) hr)
    let last : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool (layerMachineState finish) input :=
      ⟨final.tapes.withState none, final.stack⟩
    have hfinal : final = Sequential.right (First := Replay) last := rfl
    rw [hfinal] at htail
    obtain ⟨before, out, after, hsuffix, hrunRoot, hhalt, hsuccess, hdata, hweight⟩ :=
      hsplit tail last rfl hs (hentry ▸ htail)
    refine ⟨before, out, after, ?_, hrunRoot, hhalt, hsuccess, ?_⟩
    · rw [ht, hsuffix]
    · rw [← hout, hfinal]
      exact ⟨hdata.withState none, hweight⟩

  · intro startRadius replayRadius recordRadius hstartPos hrad hreplayPos hrecordPos
      trace out hrun
    rw [hstart] at hrun
    let bound := max (resetRadius startRadius) (max (replayRadius + 1) recordRadius)
    apply Sequential.runBranch_workTapePos reset act first
      (P := fun pos => ∀ i, |pos i| ≤ (bound : ℤ)) _ _ hrun
    · intro trace out hrun i
      exact (hresetPos hstartPos trace out hrun i).trans (Int.ofNat_le.mpr (le_max_left _ _))
    · intro trace out hrun hh suffix last hs i
      obtain ⟨_, rfl⟩ := hall trace out hrun hh
      change act.runBranch (Sequential.start act middle) suffix = some last at hs
      rw [hentry] at hs
      have hheads i : |cfg.tapes.workTapePos i| ≤ (replayRadius : ℤ) :=
        (hstartPos i).trans (Int.ofNat_le.mpr hrad)
      exact (hactPos replayRadius recordRadius hheads hreplayPos hrecordPos suffix last hs i).trans
        (Int.ofNat_le.mpr (le_max_right _ _))

open MultiTapeTM in
private theorem NativeLayerScanData.skip_runBranch {core capacity k : ℕ} {S Q : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRegisters r)
      (encLayerScanRegisters r.skip) clock space) :
    let word := encLayerScanRegisters r
    let answer := encLayerScanRegisters r.skip
    let cursor := layerFrameLayout (core + 2) capacity 1
    let machine := skipNativeLayerSlot (base := core + 2) tm h
    let start := Sequential.start machine cfg
    let data := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes cursor (tapeOfList answer) }
    let done := ⟨data.withState none, cfg.stack⟩
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (word.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (frame word)
    machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃! trace, machine.runBranch start trace = some done) ∧
      NativeLayerScanData (N := N) layout done r.skip seed flag ∧
      ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (core + 2 + 4 + capacity - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro word answer cursor machine start data done pack store clear
  let query := layerQueryLayout (core + 2) capacity k h
  let framing := layerFrameLayout (core + 2) capacity
  let copy := layerStoreLayout (core + 2) capacity
  have hshared : framing 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val _ _ _ h).symm
  have hsource : copy 1 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val _ _ _ h).symm
  obtain ⟨_, hreplay⟩ := ready.replay
  obtain ⟨hc, hr, hw⟩ := updateFramedReplayRegister_fromCfg tm query framing copy hshared
    (layerQueryLayout_separate _ _ _ h (Fin.last (core + 2)))
    (layerQueryLayout_target_outside _ _ _ h (Fin.last (core + 2))) hsource rfl
    word word answer clock space hquery cfg hreplay.input_pos hreplay.output_nil
    (fun i => (ready.framing i).1) (fun i => (ready.framing i).2)
    ready.cursor_word ready.cursor_pos (fun i => (ready.query_bank h i).1)
    (fun i => (ready.query_bank h i).2)
  exact ⟨hc, hr, (ready.writeCursor r.skip).withState none, hw⟩

open MultiTapeTM in
private theorem NativeLayerScanData.refresh_guard_runBranch {core capacity k : ℕ} {S Q : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRegisters r)
      (encBool (decide (r.cursor < r.limit))) clock space) :
    let word := encLayerScanRegisters r
    let answer := encBool (decide (r.cursor < r.limit))
    let more := layerScanFlag (core := core)
    let guard := layerRegisterStoreLayout (core + 2) capacity more.castSucc 0
    let machine := writeNativeLayerMore tm h more
    let start := Sequential.start machine cfg
    let data := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes guard (tapeOfList answer) }
    let done := ⟨data.withState none, cfg.stack⟩
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (flag.length + 1) + 1) + (3 * answer.length + 10)
    let clear := replayReplyClearClock answer (frame word)
    machine.HaltsWithin (pack + clock + (store + clear)) start ∧
      (∃ trace, machine.runBranch start trace = some done ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = done) ∧
      NativeLayerScanReady (N := N) layout done r seed ∧
      done.tapes.workTapes (layerReplayTapes core capacity layout.weight) =
        cfg.tapes.workTapes (layerReplayTapes core capacity layout.weight) ∧
      ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (radius + pack)
              (max 1 radius + (space + (core + 2 + 4 + capacity - (k + 1 + 1)))) +
              (store + clear) : ℕ) := by
  intro word answer more guard machine start data done pack store clear
  obtain ⟨_, hreplay⟩ := ready.replay
  obtain ⟨hc, ⟨trace, hr, _⟩, _, hw⟩ :=
    writeNativeLayerMore_runBranch tm h more r flag clock space hquery
      cfg hreplay.input_pos hreplay.output_nil (fun i => (ready.framing i).1)
      (fun i => (ready.framing i).2) ready.flag_word ready.flag_pos
      (fun i => (ready.query_bank h i).1) (fun i => (ready.query_bank h i).2)
  refine ⟨hc, ⟨trace, hr, ?_⟩, ?_, ?_, hw⟩
  · intro other out hrun hhalt
    have hdet := updateFramedReplayRegister_actions_length_le_one (input := input) tm
      (layerQueryLayout (core + 2) capacity k h) (layerFrameLayout (core + 2) capacity)
      (layerRegisterStoreLayout (core + 2) capacity more.castSucc)
    have he := runBranch_unique_of_actions_length_le_one machine hdet hrun hr hhalt rfl
    exact ⟨he, Option.some.inj ((he ▸ hrun).symm.trans hr)⟩
  · have hdata := ready.writeRegisters r answer
    have hsame : Function.update cfg.tapes.workTapes (layerFrameLayout (core + 2) capacity 1)
        (tapeOfList (encLayerScanRegisters r)) = cfg.tapes.workTapes := by
      rw [← ready.cursor_word, Function.update_eq_self]
    dsimp only at hdata
    rw [hsame] at hdata
    exact hdata.withState none
  · let weight := layerReplayTapes core capacity layout.weight
    have hne : weight ≠ guard := by
      intro he
      exact (Nat.ne_of_lt layout.weight.isLt) (congrArg Fin.val he)
    exact Function.update_of_ne hne _ _

open MultiTapeTM in
private def layerGuardClock (r : LayerScanRegisters) (flag : List Bool) (clock : ℕ) : ℕ :=
  let word := encLayerScanRegisters r
  let answer := encBool (decide (r.cursor < r.limit))
  let store := (2 + 3 * (flag.length + 1) + 1) + (3 * answer.length + 10)
  6 * word.length + 15 + clock + (store + replayReplyClearClock answer (frame word))

open MultiTapeTM in
private def layerGuardRadius (r : LayerScanRegisters) (flag : List Bool)
    (extra space radius : ℕ) : ℕ :=
  let word := encLayerScanRegisters r
  let answer := encBool (decide (r.cursor < r.limit))
  let store := (2 + 3 * (flag.length + 1) + 1) + (3 * answer.length + 10)
  max (radius + (6 * word.length + 15)) (max 1 radius + (space + extra)) +
    (store + replayReplyClearClock answer (frame word))

open MultiTapeTM in
/-- Compose a native gate visit with the guard refresh. A successful gate trace has
exactly one completed refresh and retains its replay weight. A rejected gate closes
the physical loop guard. -/
private theorem nativeLayerScanBody_runBranch
    {core capacity km : ℕ} {S GateStep Qm : Type}
    (layout : ReplayVisitLayout core)
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep)
    (moreTM : MultiTapeTM (km + 1) Bool Qm) (hm : km ≤ capacity)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input) (seed flag : List Bool)
    (gateClock gateRadius moreClock moreSpace moreLimit moreRadius : ℕ)
    (hclock : gate.HaltsWithin gateClock (Sequential.start gate cfg))
    (hspace : ∀ trace out, gate.runBranch (Sequential.start gate cfg) trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (gateRadius : ℤ)) :
    let m := core + 2 + 4 + capacity
    let lift := layerReplayTapes core capacity
    let status := lift layout.gate.status
    let more := layerScanFlag (core := core)
    let guardTape := layerRegisterStoreLayout (core + 2) capacity more.castSucc 0
    let guard := nativeLayerScanGuard status guardTape
    let body := nativeLayerScanBody gate layout.gate.status moreTM hm
    let entry := Sequential.start gate cfg
    let start := Sequential.start body cfg
    let gateReport (r : LayerScanRegisters) (trace : List ℕ) :=
      ∃ out, gate.runBranch entry trace = some out ∧ out.Halted ∧
        NativeLayerScanData (N := N) layout out r seed flag
    let report (r : LayerScanRegisters) (trace : List ℕ) :=
      ∃ out, body.runBranch start trace = some out ∧ out.Halted ∧
        NativeLayerScanReady (N := N) layout out r seed
    (∀ trace mid, gate.runBranch entry trace = some mid → mid.Halted →
      mid.tapes.workTapeSymbols status = some true →
      ∃ r, NativeLayerScanData (N := N) layout mid r seed flag) →
    (∀ r trace, gateReport r trace →
      ReplayBufferedQuery moreTM input (encLayerScanRegisters r)
          (encBool (decide (r.cursor < r.limit))) moreClock moreSpace ∧
        layerGuardClock r flag moreClock ≤ moreLimit ∧
        layerGuardRadius r flag (m - (km + 1 + 1)) moreSpace gateRadius ≤ moreRadius) →
    body.HaltsWithin (gateClock + (max moreLimit 1 + 1)) start ∧
      (∀ trace out, body.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (max (gateRadius + 1) moreRadius : ℕ)) ∧
      (∀ trace out, body.runBranch start trace = some out → out.Halted →
        (out.tapes.workTapeSymbols status ≠ some true ∧ Loop.test guard out = false) ∨
        ∃ (before : List ℕ) (mid : AuxPDA.Cfg m Bool Bool GateStep input)
            (r : LayerScanRegisters),
          gate.runBranch entry before = some mid ∧ mid.Halted ∧
          NativeLayerScanData (N := N) layout mid r seed flag ∧
          NativeLayerScanReady (N := N) layout out r seed ∧
          out.tapes.workTapes (lift layout.weight) = mid.tapes.workTapes (lift layout.weight)) ∧
      (∀ r before, gateReport r before → ∃ trace, report r trace) ∧
      ∀ r, (∃! before, gateReport r before) → ∃! trace, report r trace := by
  intro m lift status more guardTape guard body entry start gateReport report hready hquery
  let record := writeNativeLayerMore moreTM hm more
  let finish := runIfLayerStepSucceeded status record
  let CaseState := LayerContinuationState (layerMachineState record)
  let wrap (out : AuxPDA.Cfg m Bool Bool (layerMachineState record) input) :
      AuxPDA.Cfg m Bool Bool (layerMachineState body) input :=
    Sequential.right (Dispatch.embed (State := CaseState) true out)
  have hbody : start = Sequential.left finish entry := by
    simp only [start, body, nativeLayerScanBody, finishLayerStepIfSuccessful, finish, record,
      Sequential.start, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState]
    rfl
  have hwrapHalted (out) (hh : out.Halted) : (wrap out).Halted :=
    Option.map_eq_none_iff.mpr ((Dispatch.embed_halted_iff (State := CaseState) true out).mpr hh)
  have hwrap (out) (hh : out.Halted) :
      wrap out = ⟨out.tapes.withState none, out.stack⟩ :=
    AuxPDA.Cfg.ext (Cfg.ext (show (wrap out).tapes.state = none from hwrapHalted out hh)
      rfl rfl rfl rfl) rfl
  have hbuild {before mid after out} (hr : gate.runBranch entry before = some mid)
      (hh : mid.Halted) (hs : mid.tapes.workTapeSymbols status = some true)
      (ht : record.runBranch (Sequential.start record mid) after = some out)
      (ho : out.Halted) : body.runBranch start (before ++ (0 :: after)) = some (wrap out) := by
    rw [hbody]
    let last := Dispatch.embed (State := CaseState) true out
    have hlast : last.Halted := (Dispatch.embed_halted_iff true (State := CaseState) out).mpr ho
    apply (finishLayerStepIfSuccessful_runBranch_iff gate status record entry last hlast _).mpr
    refine ⟨before, mid, after, ?_⟩
    have htag : Dispatch.selected (layerSucceededChoice status) mid = true := beq_iff_eq.mpr hs
    rw [htag]
    exact ⟨out, rfl, hr, hh, ht, rfl⟩
  have hcases (trace : List ℕ) (out) (ho : out.Halted)
      (hrun : body.runBranch start trace = some out) :
      out.tapes.workTapeSymbols status ≠ some true ∨
      ∃ before mid after last, trace = before ++ (0 :: after) ∧
        gate.runBranch entry before = some mid ∧ mid.Halted ∧
        mid.tapes.workTapeSymbols status = some true ∧
        record.runBranch (Sequential.start record mid) after = some last ∧
        last.Halted ∧ out = wrap last := by
    let final : AuxPDA.Cfg m Bool Bool (Option (Σ b : Bool, CaseState b)) input :=
      ⟨out.tapes.withState none, out.stack⟩
    have hout : Sequential.right (First := GateStep) final = out :=
      AuxPDA.Cfg.ext (Cfg.ext ho.symm rfl rfl rfl rfl) rfl
    rw [hbody, ← hout] at hrun
    obtain ⟨before, mid, after, ended, htrace, hm', hh, ht, he⟩ :=
      (finishLayerStepIfSuccessful_runBranch_iff gate status record entry final rfl trace).mp hrun
    let phase := layerContinuationCase record
    let tag := Dispatch.selected (layerSucceededChoice status) mid
    change AuxPDA.Cfg m Bool Bool (CaseState tag) input at ended
    change (phase tag).runBranch (Dispatch.start phase tag mid) after = some ended at ht
    change Dispatch.embed (State := CaseState) tag ended = final at he
    have htagValue : tag = (mid.tapes.workTapeSymbols status == some true) := rfl
    revert he ht ended
    generalize htag : tag = selected
    intro ended ht he
    cases selected with
    | false =>
      have heh := (Dispatch.embed_halted_iff (State := CaseState) false ended).mp
        (he ▸ (show final.Halted from rfl))
      obtain ⟨_, _, _, hall⟩ := layerContinuationCase_rejected record mid
      obtain ⟨_, rfl⟩ := hall after ended ht heh
      apply Or.inl
      intro hs
      rw [← hout, ← he] at hs
      exact Bool.false_ne_true (htag.symm.trans (htagValue.trans (beq_iff_eq.mpr hs)))
    | true =>
      have heh := (Dispatch.embed_halted_iff (State := CaseState) true ended).mp
        (he ▸ (show final.Halted from rfl))
      have hs := beq_iff_eq.mp (htagValue.symm.trans htag)
      exact Or.inr ⟨before, mid, after, ended, htrace, hm', hh, hs, ht, heh,
        hout.symm.trans (congrArg (Sequential.right (First := GateStep)) he.symm)⟩
  have hsound (trace : List ℕ) (out) (hrun : body.runBranch start trace = some out)
      (hh : out.Halted) :
      out.tapes.workTapeSymbols status ≠ some true ∨
      ∃ before mid after last r, trace = before ++ (0 :: after) ∧
        gate.runBranch entry before = some mid ∧ mid.Halted ∧
        NativeLayerScanData (N := N) layout mid r seed flag ∧
        NativeLayerScanReady (N := N) layout out r seed ∧
        out.tapes.workTapes (lift layout.weight) = mid.tapes.workTapes (lift layout.weight) ∧
        record.runBranch (Sequential.start record mid) after = some last ∧ last.Halted ∧
        ∀ other stopped, record.runBranch (Sequential.start record mid) other = some stopped →
          stopped.Halted → other = after := by
    rcases hcases trace out hh hrun with bad |
      ⟨before, mid, after, last, ht, hr, hm', hs, hu, hl, rfl⟩
    · exact Or.inl bad
    obtain ⟨r, hd⟩ := hready before mid hr hm' hs
    obtain ⟨hq, _, _⟩ := hquery r before ⟨mid, hr, hm', hd⟩
    obtain ⟨_, ⟨refresh, _, hall⟩, hguard, hweight, _⟩ :=
      hd.refresh_guard_runBranch moreTM hm moreClock moreSpace hq
    obtain ⟨ha, rfl⟩ := hall after last hu hl
    refine Or.inr ⟨before, mid, after, _, r, ht, hr, hm', hd, ?_, hweight, hu, hl, ?_⟩
    · rw [hwrap _ rfl]
      exact hguard.withState none
    · intro other stopped hrun hhalt
      exact (hall other stopped hrun hhalt).1.trans ha.symm
  have hcomplete (r : LayerScanRegisters) (before : List ℕ) (hr : gateReport r before) :
      ∃ trace, report r trace := by
    obtain ⟨mid, hmid, hh, hd⟩ := hr
    obtain ⟨hq, _, _⟩ := hquery r before ⟨mid, hmid, hh, hd⟩
    obtain ⟨_, ⟨after, hafter, _⟩, hguard, _, _⟩ :=
      hd.refresh_guard_runBranch moreTM hm moreClock moreSpace hq
    refine ⟨before ++ (0 :: after), wrap _, hbuild hmid hh hd.success hafter rfl,
      hwrapHalted _ rfl, ?_⟩
    rw [hwrap _ rfl]
    exact hguard.withState none
  refine ⟨?_, ?_, ?_, hcomplete, ?_⟩
  · rw [hbody]
    apply finishLayerStepIfSuccessful_haltsWithin gate status record entry gateClock moreLimit
      hclock
    intro before mid hrun hh hs
    obtain ⟨r, hd⟩ := hready before mid hrun hh hs
    obtain ⟨hq, ht, _⟩ := hquery r before ⟨mid, hrun, hh, hd⟩
    exact (hd.refresh_guard_runBranch moreTM hm moreClock moreSpace hq).1.mono ht
  · rw [hbody]
    apply finishLayerStepIfSuccessful_abs_workTapePos_le gate status record entry
      gateRadius moreRadius hspace
    intro before mid hrun hh hs after out hr i
    obtain ⟨r, hd⟩ := hready before mid hrun hh hs
    obtain ⟨hq, _, hb⟩ := hquery r before ⟨mid, hrun, hh, hd⟩
    obtain ⟨_, _, _, _, hprefix⟩ := hd.refresh_guard_runBranch moreTM hm moreClock moreSpace hq
    exact (hprefix (hspace before mid hrun) after out hr i).trans (Int.ofNat_le.mpr hb)
  · intro trace out hrun hh
    rcases hsound trace out hrun hh with bad |
      ⟨before, mid, _, _, r, _, hr, hm', hd, hn, hw, _, _, _⟩
    · refine Or.inl ⟨bad, Bool.eq_false_iff.mpr ?_⟩
      exact fun hg => bad ((nativeLayerScanGuard_test status guardTape out).mp hg).1
    · exact Or.inr ⟨before, mid, r, hr, hm', hd, hn, hw⟩
  · rintro r ⟨selected, hg, hunique⟩
    obtain ⟨trace, ht⟩ := hcomplete r selected hg
    refine ⟨trace, ht, ?_⟩
    rintro other ⟨out, ho, hh, hr⟩
    obtain ⟨last, hl, hlast, hs⟩ := ht
    rcases hsound trace last hl hlast with bad | ⟨before, mid, after, _, r', ht', hmid, hm',
      hd, hn, _, _, _, hall⟩
    · exact (bad hs.success).elim
    rcases hsound other out ho hh with bad | ⟨before', mid', after', ended, r'', ho', hmid', hm'',
      hd', hn', _, hrecord, hend, _⟩
    · exact (bad hr.success).elim
    have he : r' = r := hn.register_eq hs
    have he' : r'' = r := hn'.register_eq hr
    subst r'
    subst r''
    have hb := (hunique before' ⟨mid', hmid', hm'', hd'⟩).trans
      (hunique before ⟨mid, hmid, hm', hd⟩).symm
    subst before'
    have hsame : mid' = mid := Option.some.inj (hmid'.symm.trans hmid)
    subst mid'
    have htail := hall after' ended hrecord hend
    rw [ho', htail, ← ht']

open MultiTapeTM in
/-- The physical guard is true exactly while the indexed sweep has an unvisited slot. -/
private theorem NativeLayerScanReady.guard_test {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed : List Bool}
    (ready : NativeLayerScanReady (N := N) layout cfg r seed)
    (D : LayeredSemiUnboundedCircuit (Fin N)) (hlimit : r.limit = N) :
    let lift : Fin core ↪ Fin (core + 2 + 4 + capacity) := Fin.castLEEmb (by omega)
    let more := layerRegisterStoreLayout (core + 2) capacity
      (layerScanFlag (core := core)).castSucc 0
    Loop.test (nativeLayerScanGuard (lift layout.gate.status) more) cfg =
      !((indexedLayerSlots D r.layer).drop r.cursor).isEmpty := by
  intro lift more
  have hs : cfg.tapes.workTapeSymbols (lift layout.gate.status) = some true := ready.success
  have hm : cfg.tapes.workTapeSymbols more = some (decide (r.cursor < r.limit)) := by
    change cfg.tapes.workTapes more (cfg.tapes.workTapePos more) = _
    rw [ready.flag_word, ready.flag_pos]
    simp [encBool_apply, tapeOfList_zero]
  apply Bool.eq_iff_iff.mpr
  rw [nativeLayerScanGuard_test, hs, hm]
  simp [List.drop_eq_nil_iff, indexedLayerSlots, hlimit]

private theorem indexedLayerSlots_spec (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) :
    ((indexedLayerSlots D level).filterMap id).Nodup ∧
      ∀ g : LayerGate D level, g ∈ (indexedLayerSlots D level).filterMap id := by
  classical
  unfold indexedLayerSlots
  rw [List.filterMap_map]
  refine ⟨(List.nodup_finRange _).filterMap ?_, ?_⟩
  · intro a b g ha hb
    exact ((layerSlotOfGate_eq_some_iff D level a g).mp ha).trans
      ((layerSlotOfGate_eq_some_iff D level b g).mp hb).symm
  · intro g
    apply List.mem_filterMap.mpr
    exact ⟨g.val, by simp, (layerSlotOfGate_eq_some_iff D level g.val g).mpr rfl⟩

/-- The cursor query prepares the next indexed slot and advances by one position whether the
slot belongs to the scanned layer or not. -/
private theorem indexedLayerSlots_at_cursor (D : LayeredSemiUnboundedCircuit (Fin N))
    (r : LayerScanRegisters) (h : r.cursor < N) :
    let slot := layerSlotOfGate D r.layer ⟨r.cursor, h⟩
    let slots := indexedLayerSlots D r.layer
    slots.drop r.cursor = slot :: slots.drop r.skip.cursor ∧
      r.prepare D = slot.map (fun g => (finWord g.val).reverse) := by
  intro slot slots
  have hi : r.cursor < slots.length := by simpa [slots, indexedLayerSlots] using h
  constructor
  · rw [List.drop_eq_getElem_cons hi]
    have hs : (slots[r.cursor]'hi) = slot := by
      simp [slots, slot, indexedLayerSlots, List.getElem_finRange]
    rw [hs]
    rfl
  · dsimp only [slot]
    by_cases hl : D.layer ⟨r.cursor, h⟩ = r.layer <;>
      simp [LayerScanRegisters.prepare, layerSlotOfGate, h, hl]

open MultiTapeTM in
private abbrev nativeLayerPreparedCfg {m : ℕ} {S : Type} (e : Fin 4 ↪ Fin m)
    (prefixTape : Fin m) (answer : Option (List Bool)) (cfg : AuxPDA.Cfg m Bool Bool S input) :
    AuxPDA.Cfg m Bool Bool (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]) input :=
  ⟨embed e (wordsCfgAt input 0 none (preparedLayerReplyWords answer) [])
    cfg.tapes.workTapes cfg.tapes.workTapePos, cfg.stack⟩

open MultiTapeTM in
private theorem nativeLayerPreparedCfg_weight {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (prefixTape : Fin (core + 2 + 4 + capacity)) (answer : Option (List Bool)) :
    let e := layerGateInstallLayout (capacity := capacity) layout.gate.frame
    let weight := layerReplayTapes core capacity layout.weight
    (nativeLayerPreparedCfg e prefixTape answer cfg).tapes.workTapes weight =
      cfg.tapes.workTapes weight :=
  embed_workTapes_of_notMem_range _ _ _ _
    (layerGateInstallLayout_replay_separate _ _ (layout.retained_ne_frame (by simp)))

open MultiTapeTM in
/-- From the physical scan invariant, the cursor query prepares exactly the indexed
gate for this iteration. The common query prefix preserves the normalized workspace. -/
private theorem NativeLayerScanReady.cursor_runBranch
    {core capacity k : ℕ} {S Q : Type} {Phase : Bool → Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed : List Bool}
    (ready : NativeLayerScanReady (N := N) layout cfg r seed)
    (D : LayeredSemiUnboundedCircuit (Fin N)) (hcursor : r.cursor < N)
    (tm : MultiTapeTM (k + 1) Bool Q) (hk : k ≤ capacity)
    (phase : (take : Bool) → CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool (Phase take))
    (clock space phaseClock : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerScanRegisters r)
      (encOption encBits (r.prepare D)) clock space) :
    let m := core + 2 + 4 + capacity
    let word := encLayerScanRegisters r
    let answer := r.prepare D
    let framing := layerFrameLayout (core + 2) capacity
    let query := layerQueryLayout (core + 2) capacity k hk
    let e := layerGateInstallLayout (capacity := capacity) layout.gate.frame
    let prefixTape := query (Fin.last (k + 1))
    let prepared := nativeLayerPreparedCfg e prefixTape answer cfg
    let machine := queryAndChooseLayerGate tm query framing e phase
    let start := Sequential.start machine cfg
    let cost := 12 * N.size + 53 + replayReplyClearClock (encOption encBits answer) (frame word)
    let queryRadius (r : ℕ) := max (r + (6 * word.length + 15))
      (max 1 r + (space + (m - (k + 1 + 1))))
    prepared.tapes.workTapePos = cfg.tapes.workTapePos ∧
    (NativeLayerScanData (N := N) layout prepared r seed (if answer.isSome then [true] else []) ∧
      ∀ root, answer = some root →
        ∃ total, ReplayVisitReady layout
          (⟨viewCfg (layerReplayTapes core capacity) prepared.tapes, prepared.stack⟩ :
            AuxPDA.Cfg core Bool Bool _ input) ([] : List (Fin N)) ⟨seed, total⟩ ∧
          prepared.tapes.workTapes (layerReplayTapes core capacity layout.gate.frame) =
            tapeOfList root) ∧
    ∃ before,
      ((phase false).HaltsWithin phaseClock (Dispatch.start phase false prepared) →
        (answer.isSome = true → (phase true).HaltsWithin phaseClock
          (Dispatch.start phase true prepared)) →
        machine.HaltsWithin ((6 * word.length + 15 + clock) + (cost + (phaseClock + 1))) start) ∧
      (∀ trace (final : AuxPDA.Cfg m Bool Bool (Option (Σ take, Phase take)) input),
        final.Halted →
        (machine.runBranch start trace = some (Sequential.right (Sequential.right final)) ↔
          ∃ (take : Bool) (rest : List ℕ) (out : AuxPDA.Cfg m Bool Bool (Phase take) input),
            (take = true → answer.isSome = true) ∧
            trace = before ++ ((if take then 1 else 0) :: rest) ∧
            (phase take).runBranch (Dispatch.start phase take prepared) rest = some out ∧
            Dispatch.embed take out = final)) ∧
      ∀ {radius q : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        (∀ take, (take = true → answer.isSome = true) →
          ∀ trace out, (phase take).runBranch (Dispatch.start phase take prepared) trace =
            some out → ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (queryRadius radius + cost) q : ℕ) := by
  intro m word answer framing query e prefixTape prepared machine start cost queryRadius
  have hwidth (root : List Bool) (hr : answer = some root) : root.length = N.size := by
    have ha : answer = (layerSlotOfGate D r.layer ⟨r.cursor, hcursor⟩).map
        (fun g => (finWord g.val).reverse) := (indexedLayerSlots_at_cursor D r hcursor).2
    rw [ha] at hr
    cases hs : layerSlotOfGate D r.layer ⟨r.cursor, hcursor⟩ with
    | none => rw [hs] at hr; contradiction
    | some g =>
      rw [hs] at hr
      have he : (finWord g.val).reverse = root := Option.some.inj hr
      rw [← he, List.length_reverse, length_finWord]
  obtain ⟨oldRoot, hrootLen, hroot⟩ := ready.frame_word
  obtain ⟨_, hreplay⟩ := ready.replay
  let flag := encBool (decide (r.cursor < r.limit))
  let ws : Fin 4 → List Bool := ![oldRoot, flag, encOption encBits answer, []]
  have hshared : framing 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val _ _ _ hk).symm
  have hsrc : e 2 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val _ _ _ hk).symm
  have hdisjoint (i : Fin 4) (hi : i ≠ 2) : e i ∉ Set.range query ∧ e i ∉ Set.range framing := by
    have hval : (e i).val < core + 2 := by
      fin_cases i
      · change layout.gate.frame.val < core + 2
        exact layout.gate.frame.isLt.trans (by omega)
      · change core < core + 2
        omega
      · exact (hi rfl).elim
      · change core + 1 < core + 2
        omega
    constructor
    · rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      cases j using Fin.lastCases with
      | last =>
        change (query (Fin.last (k + 1))).val = _ at hv
        rw [layerQueryLayout_prefix_val] at hv
        omega
      | cast j =>
        have hge := layerQueryLayout_val_ge (core + 2) capacity k hk j
        change (layerQueryLayout (core + 2) capacity k hk j.castSucc).val = _ at hv
        omega
    · rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      fin_cases j
      · change core + 2 + 2 = _ at hv
        omega
      · change core + 2 = _ at hv
        omega
      · change core + 2 + 1 = _ at hv
        omega
  have hscratch : cfg.tapes.workTapes (e 3) = (fun _ => none) ∧
      cfg.tapes.workTapePos (e 3) = 0 := by
    have hge : core + 1 ≤ (e 3).val := le_rfl
    have hne : e 3 ≠ framing 1 := by
      intro he
      have hv := congrArg Fin.val he
      change core + 1 = core + 2 at hv
      omega
    have hpre : e 3 ≠ framing 0 := by
      intro he
      have hv := congrArg Fin.val he
      change core + 1 = core + 2 + 2 at hv
      omega
    obtain ⟨hw, hp⟩ := ready.scratch (e 3) hge hne
    change cfg.tapes.workTapePos (e 3) = (if e 3 = framing 0 then 1 else 0) at hp
    exact ⟨hw, hp.trans (ite_eq_right hpre)⟩
  have ht (i : Fin 4) (hi : i ≠ 2) : cfg.tapes.workTapes (e i) = tapeOfList (ws i) := by
    fin_cases i
    · exact hroot
    · exact ready.flag_word
    · exact (hi rfl).elim
    · simpa [ws] using hscratch.1
  have hp (i : Fin 4) (hi : i ≠ 2) : cfg.tapes.workTapePos (e i) = 0 := by
    fin_cases i
    · exact hreplay.frame_pos
    · exact ready.flag_pos
    · exact (hi rfl).elim
    · exact hscratch.2
  refine ⟨?_, ready.prepare answer hwidth none, ?_⟩
  · funext i
    change (embed e (wordsCfgAt input 0
      (none : Option (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]))
      (preparedLayerReplyWords answer) []) cfg.tapes.workTapes cfg.tapes.workTapePos).workTapePos
      i = _
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapePos_embed]
      change 0 = cfg.tapes.workTapePos (e j)
      by_cases hj : j = 2
      · rw [hj, hsrc]
        exact (ready.query_bank hk (Fin.last k)).2.symm
      · exact (hp j hj).symm
    · exact embed_workTapePos_of_notMem_range _ _ _ _ hi
  · let raw := embed framing
      ((wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0])
      cfg.tapes.workTapes cfg.tapes.workTapePos
    have hraw : raw = cfg.tapes.withState (some ()) := by
      dsimp only [raw]
      rw [embed_eq_of_forall_embed framing _ (fun i => (ready.framing i).1)
        (fun i => by simpa [Cfg.shift, wordsCfgAt] using (ready.framing i).2)]
      exact Cfg.ext rfl hreplay.input_pos.symm rfl rfl hreplay.output_nil.symm
    have hwords := preparedLayerReplyWords_eq ws answer rfl rfl
    obtain ⟨before, hc, hr, hs⟩ := queryAndChooseLayerGate_correct tm query framing e hshared
      (layerQueryLayout_separate _ _ _ hk (Fin.last (core + 2))) hsrc hdisjoint phase
      r answer clock space phaseClock hquery ws rfl rfl cfg.tapes.workTapes cfg.tapes.workTapePos
      cfg.stack (fun i => (ready.query_bank hk i).1) (fun i => (ready.query_bank hk i).2) ht hp
    have heq : (⟨embed e (wordsCfgAt input 0 none
        (Function.update (installedLayerReplyWords ws) 2 []) []) raw.workTapes raw.workTapePos,
        cfg.stack⟩ : AuxPDA.Cfg m Bool Bool
          (InstallLayerReplyState ⊕ ClearWorkTapesState [e 2, prefixTape]) input) = prepared := by
      rw [hwords, hraw]
      rfl
    have hstart : Sequential.start machine
        (⟨raw, cfg.stack⟩ : AuxPDA.Cfg m Bool Bool Unit input) = start := by rw [hraw]; rfl
    have hanswerLen : (encOption encBits answer).length ≤ N.size + 1 := by
      cases ha : answer with
      | none => simp
      | some root => simp [encOption_some, encBits_apply, hwidth root ha]
    have hi := installLayerReplyClock_le ws N.size hrootLen
      (by simp [ws, flag, encBool_apply]) hanswerLen
    have hcost : installLayerReplyClock ws + replayReplyClearClock (ws 2) (frame word) ≤ cost :=
      Nat.add_le_add_right hi _
    refine ⟨before, ?_, ?_, ?_⟩
    · intro hskip htake
      have hh := hc (heq ▸ hskip) (heq ▸ htake)
      change machine.HaltsWithin _ (Sequential.start machine
        (⟨raw, cfg.stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)) at hh
      rw [hstart] at hh
      exact hh.mono (Nat.add_le_add_left (Nat.add_le_add_right hcost _) _)
    · intro trace final hh
      have he := hr trace final hh
      rw [heq, hstart] at he
      exact he
    · intro radius q hrad hphase trace out hrun i
      have hrad' : ∀ j, |raw.workTapePos j| ≤ (radius : ℤ) := by rw [hraw]; exact hrad
      have hh := hs hrad' (heq ▸ hphase) trace out (hstart.symm ▸ hrun) i
      exact hh.trans (Int.ofNat_le.mpr (max_le_max_right _ (Nat.add_le_add_left hcost _)))

open MultiTapeTM in
/-- The cursor dispatch has one skip trace and enables a visit only for a present root.
The same prepared configuration serves the trace, clock and work-head proofs. -/
private theorem NativeLayerScanReady.gate_runBranch
    {core capacity kc ks : ℕ} {S Qc Qs Visit : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed : List Bool}
    (ready : NativeLayerScanReady (N := N) layout cfg r seed)
    (D : LayeredSemiUnboundedCircuit (Fin N)) (hcursor : r.cursor < N)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity)
    (visit : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool Visit)
    (cursorClock cursorSpace skipClock skipSpace visitClock : ℕ)
    (hquery : ReplayBufferedQuery cursorTM input (encLayerScanRegisters r)
      (encOption encBits (r.prepare D)) cursorClock cursorSpace)
    (hskip : ReplayBufferedQuery skipTM input (encLayerScanRegisters r)
      (encLayerScanRegisters r.skip) skipClock skipSpace) :
    let m := core + 2 + 4 + capacity
    let word := encLayerScanRegisters r
    let answer := r.prepare D
    let after := encLayerScanRegisters r.skip
    let framing := layerFrameLayout (core + 2) capacity
    let query := layerQueryLayout (core + 2) capacity kc hc
    let e := layerGateInstallLayout (capacity := capacity) layout.gate.frame
    let prefixTape := query (Fin.last (kc + 1))
    let prepared := nativeLayerPreparedCfg e prefixTape answer cfg
    let skip := skipNativeLayerSlot (base := core + 2) skipTM hs
    let phase := @layerScanPhase m (layerMachineState skip) Visit skip visit
    let machine := queryAndChooseLayerGate
      (Phase := fun take => if take then Visit else layerMachineState skip)
      cursorTM query framing e phase
    let start := Sequential.start machine cfg
    let data := { prepared.tapes with
      workTapes := Function.update prepared.tapes.workTapes (framing 1) (tapeOfList after) }
    let done : AuxPDA.Cfg m Bool Bool (layerMachineState skip) input :=
      ⟨data.withState none, prepared.stack⟩
    let outcome (take : Bool) (out : AuxPDA.Cfg m Bool Bool
        (if take then Visit else layerMachineState skip) input) :=
      (Sequential.right (Sequential.right (Dispatch.embed
        (State := fun take => if take then Visit else layerMachineState skip) take out)) :
        AuxPDA.Cfg m Bool Bool (layerMachineState machine) input)
    let cost := 12 * N.size + 53 + replayReplyClearClock (encOption encBits answer) (frame word)
    let pack := 6 * word.length + 15
    let store := (2 + 3 * (word.length + 1) + 1) + (3 * after.length + 10)
    let clear := replayReplyClearClock after (frame word)
    let advanceClock := pack + skipClock + (store + clear)
    let queryRadius (radius : ℕ) := max (radius + pack)
      (max 1 radius + (cursorSpace + (m - (kc + 1 + 1))))
    let skipRadius (radius : ℕ) := max (radius + pack)
      (max 1 radius + (skipSpace + (m - (ks + 1 + 1)))) + (store + clear)
    let result := outcome false done
    prepared.tapes.workTapePos = cfg.tapes.workTapePos ∧
      NativeLayerScanData (N := N) layout prepared r seed (if answer.isSome then [true] else []) ∧
      (∀ root, answer = some root →
        ∃ total, ReplayVisitReady layout
          (⟨viewCfg (layerReplayTapes core capacity) prepared.tapes, prepared.stack⟩ :
            AuxPDA.Cfg core Bool Bool _ input) ([] : List (Fin N)) ⟨seed, total⟩ ∧
          prepared.tapes.workTapes (layerReplayTapes core capacity layout.gate.frame) =
            tapeOfList root) ∧
      (NativeLayerScanData (N := N) layout result r.skip seed
        (if answer.isSome then [true] else [])) ∧
      result.tapes.workTapes (layerReplayTapes core capacity layout.weight) =
        cfg.tapes.workTapes (layerReplayTapes core capacity layout.weight) ∧
      ((answer.isSome = true → visit.HaltsWithin visitClock (Dispatch.start phase true prepared)) →
        machine.HaltsWithin ((pack + cursorClock) + (cost + (max advanceClock visitClock + 1)))
          start) ∧
      (∃ before tail, ∀ trace out, out.Halted →
        (machine.runBranch start trace = some out ↔
          (trace = before ++ (0 :: tail) ∧ out = result) ∨
          ∃ rest visited, answer.isSome = true ∧ trace = before ++ (1 :: rest) ∧
            visit.runBranch (Dispatch.start phase true prepared) rest = some visited ∧
            visited.Halted ∧ out = outcome true visited)) ∧
      ∀ radius visitRadius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        (answer.isSome = true → ∀ trace out, visit.runBranch (Dispatch.start phase true prepared)
          trace = some out → ∀ i, |out.tapes.workTapePos i| ≤ (visitRadius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (max (queryRadius radius + cost) (max (skipRadius radius) visitRadius) : ℕ) := by
  intro m word answer after framing query e prefixTape prepared skip phase machine start data done
    outcome cost pack store clear advanceClock queryRadius skipRadius result
  obtain ⟨hheads, ⟨hdata, hroot⟩, before, hclock, htrace, hspace⟩ :=
    ready.cursor_runBranch (Phase := fun take => if take then Visit else layerMachineState skip)
      D hcursor cursorTM hc phase cursorClock cursorSpace (max advanceClock visitClock) hquery
  obtain ⟨hc', ⟨tail, htail, _⟩, hafter, hskipSpace⟩ :=
    hdata.skip_runBranch skipTM hs skipClock skipSpace hskip
  have hdet : ∀ c : AuxPDA.Cfg m Bool Bool (layerMachineState skip) input,
      (skip.actions c).length ≤ 1 :=
    updateFramedReplayRegister_actions_length_le_one skipTM
      (layerQueryLayout (core + 2) capacity ks hs) framing (layerStoreLayout (core + 2) capacity)
  refine ⟨hheads, hdata, hroot, hafter.withState none, ?_, ?_, ⟨before, tail, ?_⟩, ?_⟩
  · let weight := layerReplayTapes core capacity layout.weight
    have hne : weight ≠ framing 1 := by
      intro he
      have hv := congrArg Fin.val he
      change layout.weight.val = core + 2 at hv
      have hi := layout.weight.isLt
      omega
    change Function.update prepared.tapes.workTapes (framing 1) (tapeOfList after) weight = _
    rw [Function.update_of_ne hne]
    exact nativeLayerPreparedCfg_weight layout cfg prefixTape answer
  · intro hvisit
    exact hclock (hc'.mono (le_max_left _ _)) (fun h => (hvisit h).mono (le_max_right _ _))
  · intro trace out hhalt
    let TagState (take : Bool) := if take then Visit else layerMachineState skip
    let last : AuxPDA.Cfg m Bool Bool (Option (Σ take : Bool,
      if take then Visit else layerMachineState skip)) input :=
        ⟨out.tapes.withState none, out.stack⟩
    have hlast : Sequential.right (Sequential.right last) = out :=
      AuxPDA.Cfg.ext (Cfg.ext hhalt.symm rfl rfl rfl rfl) rfl
    constructor
    · intro hrun
      obtain ⟨take, rest, stopped, heligible, ht, hstop, he⟩ :=
        (htrace trace last rfl).mp (hlast.symm ▸ hrun)
      have hh : stopped.Halted := (Dispatch.embed_halted_iff (State := TagState) take stopped).mp
        (he.symm ▸ (show last.Halted from rfl))
      cases take with
      | false =>
        have hr := runBranch_unique_of_actions_length_le_one skip hdet hstop htail hh rfl
        subst rest
        have hs : stopped = done := Option.some.inj (hstop.symm.trans htail)
        exact Or.inl ⟨ht, hlast.symm.trans (congrArg
          (fun d => Sequential.right (Sequential.right d)) he.symm |>.trans
            (congrArg (outcome false) hs))⟩
      | true =>
        exact Or.inr ⟨rest, stopped, heligible rfl, ht, hstop, hh,
          hlast.symm.trans (congrArg (fun d => Sequential.right (Sequential.right d)) he.symm)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rest, visited, heligible, rfl, hvisit, hh, rfl⟩)
      · exact (htrace _ (Dispatch.embed false done) rfl).mpr
          ⟨false, tail, done, by intro h; contradiction, rfl, htail, rfl⟩
      · exact (htrace _ (Dispatch.embed true visited)
          ((Dispatch.embed_halted_iff (State := TagState) true visited).mpr hh)).mpr
          ⟨true, rest, visited, fun _ => heligible, rfl, hvisit, rfl⟩
  · intro radius visitRadius hrad hvisit
    apply hspace hrad
    intro take heligible trace out hrun i
    cases take with
    | false =>
      have hp i : |prepared.tapes.workTapePos i| ≤ (radius : ℤ) := by
        rw [hheads]
        exact hrad i
      exact (hskipSpace hp trace out hrun i).trans (Int.ofNat_le.mpr (le_max_left _ _))
    | true =>
      exact (hvisit (heligible rfl) trace out hrun i).trans (Int.ofNat_le.mpr (le_max_right _ _))

private def LayerSlot.Tree (slot : LayerSlot D level) : Type :=
  match slot with
  | none => Empty
  | some g => ProofTree D g.val

private def LayerSlot.HasUniqueMinimum (w : Fin N → ℕ) :
    (slot : LayerSlot D level) → Option slot.Tree → Prop
  | none, _ => True
  | some _, choice => ∀ p, choice = some p → IsMinOn (ProofTree.weight w) Set.univ p ∧
      ∀ p', IsMinOn (ProofTree.weight w) Set.univ p' → p' = p

/-- The numeric update corresponding to an indexed slot's selected certificate. -/
private def LayerScanRegisters.nextFor (r : LayerScanRegisters) (w : Fin N → ℕ) :
    (slot : LayerSlot D level) → Option slot.Tree → LayerScanRegisters
  | none, _ => r.skip
  | some _, choice => choice.elim r.skip fun p => r.record (p.weight w)

open MultiTapeTM in
/-- A gate certificate at a fixed cursor, in terms of its proof trees and the encoded totals. -/
private structure NativeLayerGateAt {core capacity : ℕ} {GateStep : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core)
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep)
    (start : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool GateStep input)
    (r : LayerScanRegisters) (w : Fin N → ℕ) (slot : LayerSlot D level)
    (seed flag : List Bool) (bound clock radius : ℕ) : Prop where
  halts : gate.HaltsWithin clock start
  space : ∀ trace out, gate.runBranch start trace = some out →
    ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)
  sound : ∀ trace out, gate.runBranch start trace = some out → out.Halted →
    out.tapes.workTapeSymbols (layerReplayTapes core capacity layout.gate.status) = some true →
    ∃ choice : Option slot.Tree,
      NativeLayerScanData (N := N) layout out (r.nextFor w slot choice) seed flag ∧
      ∃ weight ≤ bound, nativeLayerHasWeight layout out seed weight
  complete : ∀ choice : Option slot.Tree, ∃ trace out,
    gate.runBranch start trace = some out ∧ out.Halted ∧
    NativeLayerScanData (N := N) layout out (r.nextFor w slot choice) seed flag
  unique : ∀ choice : Option slot.Tree, LayerSlot.HasUniqueMinimum w slot choice →
    ∃! trace, ∃ out, gate.runBranch start trace = some out ∧ out.Halted ∧
      NativeLayerScanData (N := N) layout out (r.nextFor w slot choice) seed flag

private theorem LayerScanRegisters.nextFor_none (r : LayerScanRegisters) (w : Fin N → ℕ)
    (slot : LayerSlot D level) : r.nextFor w slot none = r.skip := by
  cases slot <;> rfl

open MultiTapeTM in
/-- Convert a native gate's numeric reports to indexed proof-tree reports. The replay
specification for the selected root supplies the tree weights and minimum-trace uniqueness. -/
private theorem NativeLayerGateAt.ofReports
    {core capacity : ℕ} {S GateStep : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core)
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (r : LayerScanRegisters) (w : Fin N → ℕ) (slot : LayerSlot D level)
    (seed flag : List Bool) (bound clock radius : ℕ)
    (replayed : List ℕ → ℕ → Prop)
    (hsaved : ∃ weight ≤ bound, nativeLayerHasWeight layout cfg seed weight)
    (hbounded : slot.isSome = true → ∀ trace weight, replayed trace weight → weight ≤ bound)
    (hweights : ∀ (g : LayerGate D level), slot = some g → ∀ weight,
      (∃ p : ProofTree D g.val, p.weight w = weight) ↔ ∃ before, replayed before weight)
    (hminimum : ∀ (g : LayerGate D level), slot = some g →
      ∀ p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p →
      (∀ q : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
      ∃! before, replayed before (p.weight w)) :
    let lift := layerReplayTapes core capacity
    let start := Sequential.start gate cfg
    let report (next : LayerScanRegisters) (trace : List ℕ) :=
      ∃ out, gate.runBranch start trace = some out ∧ out.Halted ∧
        NativeLayerScanData (N := N) layout out next seed flag
    gate.HaltsWithin clock start →
    (∀ trace out, gate.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    (∃ skipTrace skipped, gate.runBranch start skipTrace = some skipped ∧ skipped.Halted ∧
      NativeLayerScanData (N := N) layout skipped r.skip seed flag ∧
      skipped.tapes.workTapes (lift layout.weight) = cfg.tapes.workTapes (lift layout.weight) ∧
      ∀ trace out, gate.runBranch start trace = some out → out.Halted →
        out.tapes.workTapeSymbols (lift layout.gate.status) = some true →
        (trace = skipTrace ∧ out = skipped) ∨
        (slot.isSome = true ∧ ∃ before weight, replayed before weight ∧
          NativeLayerScanData (N := N) layout out (r.record weight) seed flag ∧
          nativeLayerHasWeight layout out seed weight)) →
    (∀ before weight, slot.isSome = true → replayed before weight →
      ∃ trace, report (r.record weight) trace) →
    (∃! trace, report r.skip trace) →
    (∀ weight, slot.isSome = true → (∃! before, replayed before weight) →
      ∃! trace, report (r.record weight) trace) →
    NativeLayerGateAt layout gate start r w slot seed flag bound clock radius := by
  intro lift start report hclock hspace hresult hcomplete hskipUnique hvisitUnique
  obtain ⟨skipTrace, skipped, hskip, hh, hskipData, hskipWeight, hall⟩ := hresult
  refine ⟨hclock, hspace, ?_, ?_, ?_⟩
  · intro trace out hrun hhalt hs
    rcases hall trace out hrun hhalt hs with ⟨_, rfl⟩ |
      ⟨heligible, before, weight, hrep, hrecord, hword⟩
    · obtain ⟨weight, hw, hsave⟩ := hsaved
      refine ⟨none, ?_, weight, hw, hskipWeight.trans hsave⟩
      rwa [LayerScanRegisters.nextFor_none]
    · obtain ⟨g, rfl⟩ := Option.isSome_iff_exists.mp heligible
      obtain ⟨p, rfl⟩ := (hweights g rfl weight).mpr ⟨before, hrep⟩
      exact ⟨some p, hrecord, p.weight w, hbounded rfl before _ hrep, hword⟩
  · intro choice
    cases choice with
    | none =>
      rw [LayerScanRegisters.nextFor_none]
      exact ⟨skipTrace, skipped, hskip, hh, hskipData⟩
    | some p =>
      cases slot with
      | none => cases p
      | some g =>
        obtain ⟨before, hb⟩ := (hweights g rfl (p.weight w)).mp ⟨p, rfl⟩
        exact hcomplete before (p.weight w) rfl hb
  · intro choice hmin
    cases choice with
    | none =>
      rwa [LayerScanRegisters.nextFor_none]
    | some p =>
      cases slot with
      | none => cases p
      | some g =>
        obtain ⟨hp, huniq⟩ := hmin p rfl
        exact hvisitUnique (p.weight w) rfl (hminimum g rfl p hp huniq)

open MultiTapeTM in
/-- The certified replay from one installed root, with sizes measured in the caller's bounds. -/
private structure NativeLayerRootAt {core : ℕ} {Replay : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)}
    (layout : ReplayVisitLayout core) (replay : CountingAuxPDA core Bool Bool Replay)
    (root : AuxPDA.Cfg core Bool Bool Replay input) (g : Fin N) (w : Fin N → ℕ)
    (seed : List Bool) (bound clock radius : ℕ)
    (totalAt : AuxPDA.Cfg core Bool Bool Replay input → ℕ) : Prop where
  halts : replay.HaltsWithin clock root
  space : ∀ trace out, replay.runBranch root trace = some out →
    ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)
  ready : ∀ trace out, replay.runBranch root trace = some out → out.Halted →
    out.tapes.workTapeSymbols layout.gate.status = some true →
    ReplayVisitReady layout out ([] : List (Fin N)) ⟨seed, totalAt out⟩
  bounded : ∀ trace out, replay.runBranch root trace = some out → out.Halted →
    out.tapes.workTapeSymbols layout.gate.status = some true → totalAt out ≤ bound
  weights : ∀ weight, (∃ p : ProofTree D g, p.weight w = weight) ↔
    ∃ trace out, replay.runBranch root trace = some out ∧ out.Halted ∧
      out.tapes.workTapeSymbols layout.gate.status = some true ∧ totalAt out = weight
  unique : ∀ p : ProofTree D g, IsMinOn (ProofTree.weight w) Set.univ p →
    (∀ q : ProofTree D g, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
    ∃! trace, ∃ out, replay.runBranch root trace = some out ∧ out.Halted ∧
      out.tapes.workTapeSymbols layout.gate.status = some true ∧ totalAt out = p.weight w

open MultiTapeTM in
/-- Reuse the compiled root replay contract at the concrete entry used by the layer
gate. The run-path space bound bounds each prefix's head displacement. -/
private theorem compiledLayerRoot_at_entry {kw ki ko : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw)
    (kindTM : MultiTapeTM (ki + 1) Bool Qi) (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (D : LayeredSemiUnboundedCircuit (Fin N)) (g : Fin N) (w : Fin N → ℕ)
    (seed : List Bool) (bound width clock space : ℕ) :
    let core := replayWorkTapes kw ki ko
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let loop := body.repeatWhile (replayLoopGuard layout.gate)
    let replay := (startReplayStack layout.gate.frame).seq loop
    (∀ cfg : AuxPDA.Cfg core Bool Bool Unit input,
      ReplayVisitReady layout cfg ([] : List (Fin N)) ⟨seed, 0⟩ →
      cfg.tapes.state = some () →
      cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord g).reverse →
      let entry := Sequential.left loop (Sequential.left (rewindAuxWorkWord layout.gate.frame)
        cfg)
      let reports := replayReports layout width replay entry
      replay.HaltsWithin clock entry ∧
        (∀ path : replay.toAuxPDA.RunPath input, path.head = entry → path.space ≤ space) ∧
        (∀ indices out, replay.runBranch entry indices = some out → out.Halted →
          out.tapes.workTapeSymbols layout.gate.status = some true →
          ReplayVisitReady layout out ([] : List (Fin N))
            ⟨seed, replayReadTotal layout width out⟩ ∧ replayReadTotal layout width out ≤ bound) ∧
        (∀ weight, (∃ p : ProofTree D g, p.weight w = weight) ↔ ∃ trace, reports weight trace) ∧
        ∀ p : ProofTree D g, IsMinOn (ProofTree.weight w) Set.univ p →
          (∀ q : ProofTree D g, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
          ∃! trace, reports (p.weight w) trace) →
    ∀ root : AuxPDA.Cfg core Bool Bool (layerMachineState replay) input,
      ReplayVisitReady layout root ([] : List (Fin N)) ⟨seed, 0⟩ →
      root.tapes.state = some replay.q₀ →
      root.tapes.workTapes layout.gate.frame = tapeOfList (finWord g).reverse →
      NativeLayerRootAt (D := D) layout replay root g w seed bound clock (1 + space)
        (replayReadTotal layout width) := by
  intro core layout body loop replay hcontract root hr hs hw
  let raw : AuxPDA.Cfg core Bool Bool Unit input :=
    ⟨root.tapes.withState (some ()), root.stack⟩
  have he : Sequential.left loop (Sequential.left (rewindAuxWorkWord layout.gate.frame) raw) =
      root := by
    refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
    rw [hs]
    simp only [replay, startReplayStack, seq_q₀, Sequential.left, raw, Cfg.mapState, Cfg.withState]
    rfl
  obtain ⟨hclock, hspace, hready, hweights, hunique⟩ :=
    hcontract raw (hr.withState (some ())) rfl hw
  change replay.HaltsWithin clock
    (Sequential.left loop (Sequential.left (rewindAuxWorkWord layout.gate.frame) raw)) at hclock
  rw [he] at hclock hspace hready hweights hunique
  refine ⟨hclock, ?_, ?_, ?_, hweights, hunique⟩
  · intro trace out hrun i
    have hmove := replay.abs_workTapePos_sub_le_of_space_le hspace hrun i
    have hpos := compiledReplayLayout_ready_head_bound hr i
    have ht := abs_add_le (out.tapes.workTapePos i - root.tapes.workTapePos i)
      (root.tapes.workTapePos i)
    rw [sub_add_cancel] at ht
    exact ht.trans (by push_cast; omega)
  · intro indices out hrun hh hstatus
    exact (hready indices out hrun hh hstatus).1
  · intro indices out hrun hh hstatus
    exact (hready indices out hrun hh hstatus).2

open MultiTapeTM in
private def layerCursorCost (word : List Bool) (answer : Option (List Bool)) (count : ℕ) : ℕ :=
  12 * count.size + 53 + replayReplyClearClock (encOption encBits answer) (frame word)

open MultiTapeTM in
private def layerSkipCost (word skipWord : List Bool) : ℕ :=
  ((2 + 3 * (word.length + 1) + 1) + (3 * skipWord.length + 10)) +
    replayReplyClearClock skipWord (frame word)

open MultiTapeTM in
private def layerGateClock (r : LayerScanRegisters) (answer : Option (List Bool))
    (count cursorClock skipClock visitClock : ℕ) : ℕ :=
  let word := encLayerScanRegisters r
  let skipWord := encLayerScanRegisters r.skip
  let pack := 6 * word.length + 15
  (pack + cursorClock) +
    (layerCursorCost word answer count + (max (pack + skipClock + layerSkipCost word skipWord)
      visitClock + 1))

open MultiTapeTM in
private def layerGateRadius (r : LayerScanRegisters) (answer : Option (List Bool))
    (count radius cursorSpace skipSpace cursorExtra skipExtra visitRadius : ℕ) : ℕ :=
  let word := encLayerScanRegisters r
  let skipWord := encLayerScanRegisters r.skip
  let pack := 6 * word.length + 15
  let queryRadius := max (radius + pack) (max 1 radius + (cursorSpace + cursorExtra))
  let skipRadius := max (radius + pack) (max 1 radius + (skipSpace + skipExtra)) +
    layerSkipCost word skipWord
  max (queryRadius + layerCursorCost word answer count) (max skipRadius visitRadius)

open MultiTapeTM in
private theorem layerReset_bounds (weight : ReplayWeightState) (width clock space extra : ℕ)
    (hw : (encReplayWeightState weight).length ≤ width) :
    layerResetClock weight clock ≤ clock + layerQueryPadding width ∧
      layerResetRadius weight extra space 1 ≤ 1 + space + extra + layerQueryPadding width := by
  have ha := weight.resetTotal_length_le.trans hw
  simp only [layerResetClock, layerResetRadius, layerQueryPadding, replayReplyClearClock,
    length_frame, max_self]
  omega

open MultiTapeTM in
private theorem layerRecord_bounds (weight : ReplayWeightState) (r : LayerScanRegisters)
    (width clock space extra radius : ℕ)
    (hw : (encReplayWeightState weight).length ≤ width)
    (hr : (encLayerScanRegisters r).length ≤ width)
    (ha : (encLayerScanRegisters (r.record weight.total)).length ≤ width) :
    layerRecordClock weight r clock ≤ clock + layerQueryPadding width ∧
      layerRecordRadius weight r extra space radius ≤
        radius + space + extra + layerQueryPadding width :=
  packedLayerUpdate_bounds _ _ _ width clock space extra radius hw hr ha

open MultiTapeTM in
private theorem layerGuard_bounds (r : LayerScanRegisters) (flag : List Bool)
    (width clock space extra radius : ℕ) (hr : (encLayerScanRegisters r).length ≤ width)
    (hf : flag.length ≤ 1) :
    layerGuardClock r flag clock ≤ clock + layerQueryPadding width ∧
      layerGuardRadius r flag extra space radius ≤
        radius + space + extra + layerQueryPadding width := by
  simp only [layerGuardClock, layerGuardRadius, layerQueryPadding, replayReplyClearClock,
    length_frame, encBool_apply, List.length_singleton]
  omega

open MultiTapeTM in
private theorem LayerScanRegisters.prepare_length_le (r : LayerScanRegisters)
    (D : LayeredSemiUnboundedCircuit (Fin N)) :
    (encOption encBits (r.prepare D)).length ≤ N.size + 1 := by
  by_cases h : r.cursor < N
  · by_cases hl : D.layer ⟨r.cursor, h⟩ = r.layer <;>
      simp [LayerScanRegisters.prepare, h, hl, length_finWord, encBits_apply]
  · simp [LayerScanRegisters.prepare, h]

open MultiTapeTM in
private theorem layerGate_bounds (r : LayerScanRegisters) (D : LayeredSemiUnboundedCircuit (Fin N))
    (width queryClock querySpace replayClock replaySpace m cursorExtra skipExtra : ℕ)
    (hc : cursorExtra ≤ m) (hs : skipExtra ≤ m) (hn : N.size ≤ width)
    (hr : (encLayerScanRegisters r).length ≤ width)
    (hskip : (encLayerScanRegisters r.skip).length ≤ width) :
    let pad := layerQueryPadding width
    let queryLimit := queryClock + pad
    let replayRadius := 1 + replaySpace
    let visitClock := queryLimit + (replayClock + (max queryLimit 1 + 1))
    let visitRadius := replayRadius + querySpace + m + pad
    let gateClock := 3 * queryClock + replayClock + 4 * pad + 3
    let gateRadius := replayRadius + querySpace + m + 2 * pad + 1
    layerGateClock r (r.prepare D) N queryClock queryClock visitClock ≤ gateClock ∧
      layerGateRadius r (r.prepare D) N 1 querySpace querySpace cursorExtra skipExtra
        (max visitRadius (max (replayRadius + 1) visitRadius)) ≤ gateRadius := by
  have hanswer := r.prepare_length_le D
  simp only [layerGateClock, layerGateRadius, layerCursorCost, layerSkipCost, layerQueryPadding,
    replayReplyClearClock, length_frame, max_self]
  omega

open MultiTapeTM in
/-- Certify the actual gate machine from its buffered queries and the root replay
contract. Both the replay clock and its prefix-space bound apply to the root
installed by this cursor, and each accepted visit records the decoded replay weight. -/
private theorem NativeLayerScanReady.nativeGate_runBranch
    {core capacity kc ks kz kr : ℕ} {S Qc Qs Qz Qr Replay : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed : List Bool}
    (ready : NativeLayerScanReady (N := N) layout cfg r seed)
    (D : LayeredSemiUnboundedCircuit (Fin N)) (hcursor : r.cursor < N)
    (replay : CountingAuxPDA core Bool Bool Replay)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity) (hz : kz ≤ capacity) (hr : kr ≤ capacity)
    (cursorClock cursorSpace skipClock skipSpace : ℕ)
    (hcursorQuery : ReplayBufferedQuery cursorTM input (encLayerScanRegisters r)
      (encOption encBits (r.prepare D)) cursorClock cursorSpace)
    (hskipQuery : ReplayBufferedQuery skipTM input (encLayerScanRegisters r)
      (encLayerScanRegisters r.skip) skipClock skipSpace)
    (resetClock resetSpace resetLimit resetRadius : ℕ)
    (replayClock replayRadius recordClock recordSpace updateClock recordRadius : ℕ)
    (radius : ℕ) (hpos : ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hrad : radius ≤ replayRadius) (totalAt : AuxPDA.Cfg core Bool Bool Replay input → ℕ)
    (w : Fin N → ℕ) (bound : ℕ)
    (hsaved : ∃ weight ≤ bound, nativeLayerHasWeight layout cfg seed weight) :
    let m := core + 2 + 4 + capacity
    let answer := r.prepare D
    let slot := layerSlotOfGate D r.layer ⟨r.cursor, hcursor⟩
    let query := layerQueryLayout (core + 2) capacity kc hc
    let e := layerGateInstallLayout (capacity := capacity) layout.gate.frame
    let prepared := nativeLayerPreparedCfg e (query (Fin.last (kc + 1))) answer cfg
    let root := nativePreparedReplayRoot layout prepared seed replay
    let gate := (nativeLayerScanGate replay layout cursorTM skipTM resetTM recordTM hc hs hz hr).2
    let start := Sequential.start gate cfg
    let flag := if answer.isSome then [true] else []
    let visitClock := resetLimit + (replayClock + (max updateClock 1 + 1))
    let visitRadius := max resetRadius (max (replayRadius + 1) recordRadius)
    let gateClock := layerGateClock r answer N cursorClock skipClock visitClock
    let gateRadius := layerGateRadius r answer N radius cursorSpace skipSpace
      (m - (kc + 1 + 1)) (m - (ks + 1 + 1)) visitRadius
    (∀ total, nativeLayerHasWeight layout cfg seed total →
      ReplayBufferedQuery resetTM input (encReplayWeightState ⟨seed, total⟩)
          (encReplayWeightState ⟨seed, 0⟩) resetClock resetSpace ∧
        layerResetClock ⟨seed, total⟩ resetClock ≤ resetLimit ∧
        layerResetRadius ⟨seed, total⟩ (m - (kz + 1 + 1)) resetSpace radius ≤ resetRadius) →
    (∀ (g : LayerGate D r.layer), slot = some g →
      ReplayVisitReady layout root ([] : List (Fin N)) ⟨seed, 0⟩ →
      root.tapes.workTapes layout.gate.frame = tapeOfList (finWord g.val).reverse →
      NativeLayerRootAt (D := D) layout replay root g.val w seed bound replayClock
        replayRadius totalAt) →
    (∀ trace out, replay.runBranch root trace = some out → out.Halted →
      out.tapes.workTapeSymbols layout.gate.status = some true → totalAt out ≤ bound →
      let weight : ReplayWeightState := ⟨seed, totalAt out⟩
      ReplayBufferedQuery recordTM input (encLayerScanRecord (weight, r))
          (encLayerScanRegisters (r.record weight.total)) recordClock recordSpace ∧
        layerRecordClock weight r recordClock ≤ updateClock ∧
        layerRecordRadius weight r (m - (kr + 1 + 1)) recordSpace replayRadius ≤ recordRadius) →
    NativeLayerGateAt layout gate start r w slot seed flag bound gateClock gateRadius := by
  intro m answer slot query e prepared root gate start flag
    visitClock visitRadius gateClock gateRadius
    hreset hcore hrecord
  let replayed (trace : List ℕ) (weight : ℕ) :=
    ∃ out, replay.runBranch root trace = some out ∧ out.Halted ∧
      out.tapes.workTapeSymbols layout.gate.status = some true ∧ totalAt out = weight
  let lift := layerReplayTapes core capacity
  let status := lift layout.gate.status
  have hanswer : answer = slot.map (fun g => (finWord g.val).reverse) :=
    (indexedLayerSlots_at_cursor D r hcursor).2
  have heligibility : answer.isSome = slot.isSome := by
    rw [hanswer]
    cases slot <;> rfl
  let kept : Fin core ↪ Fin (core + 2) := Fin.castLEEmb (by omega)
  let reset := resetNativeLayerReplayWeight resetTM hz (kept layout.weight)
  let visit := reset.seq (replayAndRecordNativeLayerSlot replay kept layout.gate.status
    layout.weight recordTM hr)
  let entry := Sequential.start visit prepared
  obtain ⟨hheads, hdata, hroot, hskipData, hskipWeight, hgateClock,
      ⟨before, tail, hgateRun⟩, hgateSpace⟩ :=
    ready.gate_runBranch D hcursor cursorTM skipTM hc hs visit cursorClock cursorSpace
      skipClock skipSpace visitClock hcursorQuery hskipQuery
  let skip := skipNativeLayerSlot (base := core + 2) skipTM hs
  let TagState (take : Bool) := if take then layerMachineState visit else layerMachineState skip
  let embedVisit (out : AuxPDA.Cfg m Bool Bool (layerMachineState visit) input) :
      AuxPDA.Cfg m Bool Bool (layerMachineState gate) input :=
    Sequential.right (Sequential.right (Dispatch.embed (State := TagState) true out))
  have hhalted (out) (hh : out.Halted) : (embedVisit out).Halted :=
    Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr
      ((Dispatch.embed_halted_iff (State := TagState) true out).mpr hh))
  have hembed (out) (hh : out.Halted) :
      embedVisit out = ⟨out.tapes.withState none, out.stack⟩ :=
    AuxPDA.Cfg.ext (Cfg.ext (show (embedVisit out).tapes.state = none from hhalted out hh)
      rfl rfl rfl rfl) rfl
  have hproject (out) (hh : out.Halted) (registers : LayerScanRegisters)
      (ready : NativeLayerScanData (N := N) layout (embedVisit out) registers seed flag) :
      NativeLayerScanData (N := N) layout out registers seed flag := by
    rw [hembed out hh] at ready
    exact ready.withState out.tapes.state
  let visitReports (weight : ℕ) (trace : List ℕ) :=
    ∃ out, visit.runBranch entry trace = some out ∧ out.Halted ∧
      NativeLayerScanData (N := N) layout out (r.record weight) seed flag
  have hinstalled (g : LayerGate D r.layer) (hg : slot = some g) :
      (∃ total, ReplayVisitReady layout
        ⟨viewCfg lift prepared.tapes, prepared.stack⟩ ([] : List (Fin N)) ⟨seed, total⟩) ∧
        NativeLayerRootAt (D := D) layout replay root g.val w seed bound replayClock
          replayRadius totalAt := by
    have hword : answer = some (finWord g.val).reverse := by rw [hanswer, hg]; rfl
    obtain ⟨total, hprepared, hframe⟩ := hroot _ hword
    have hstartReady : ReplayVisitReady layout root ([] : List (Fin N)) ⟨seed, 0⟩ :=
      (hprepared.writeWeight ⟨seed, 0⟩).withState (some replay.q₀)
    have hstartWord : root.tapes.workTapes layout.gate.frame =
        tapeOfList (finWord g.val).reverse := by
      change Function.update (fun i => prepared.tapes.workTapes (lift i)) layout.weight
        (tapeOfList (encReplayWeightState ⟨seed, 0⟩)) layout.gate.frame = _
      rw [Function.update_of_ne (layout.retained_ne_frame (by simp)).symm]
      exact hframe
    exact ⟨⟨total, hprepared⟩, hcore g hg hstartReady hstartWord⟩
  have hvisit (heligible : answer.isSome = true) :
      visit.HaltsWithin visitClock entry ∧
        (∀ trace out, visit.runBranch entry trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (visitRadius : ℤ)) ∧
        (∀ trace out, visit.runBranch entry trace = some out → out.Halted →
          out.tapes.workTapeSymbols status = some true →
          ∃ before weight, replayed before weight ∧
            NativeLayerScanData (N := N) layout out (r.record weight) seed flag ∧
            nativeLayerHasWeight layout out seed weight) ∧
        (∀ before weight, replayed before weight →
          ∃ trace, visitReports weight trace) ∧
        ∀ weight, (∃! before, replayed before weight) →
          ∃! trace, visitReports weight trace := by
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (heligibility.symm.trans heligible)
    obtain ⟨⟨total, hprepared⟩, checked⟩ := hinstalled g hg
    have hweight : prepared.tapes.workTapes (lift layout.weight) =
        cfg.tapes.workTapes (lift layout.weight) :=
      nativeLayerPreparedCfg_weight layout cfg (query (Fin.last (kc + 1))) answer
    obtain ⟨hq, ht, hw⟩ := hreset total (hweight.symm.trans hprepared.weight_word)
    have hrecordBounded trace out hrun hh hs :=
      hrecord trace out hrun hh hs (checked.bounded trace out hrun hh hs)
    obtain ⟨_, hvClock, ⟨resetTrace, hvComplete, hvSound⟩, hvSpace⟩ :=
      hdata.visit_runBranch hprepared replay resetTM hz recordTM hr resetClock resetSpace hq
        replayClock recordClock recordSpace updateClock totalAt checked.halts checked.ready
        (fun trace out hrun hh hs => ⟨(hrecordBounded trace out hrun hh hs).1,
          (hrecordBounded trace out hrun hh hs).2.1⟩)
    refine ⟨hvClock.mono (Nat.add_le_add_right ht _), ?_, ?_, ?_, ?_⟩
    · intro trace out hrun i
      have hp j : |prepared.tapes.workTapePos j| ≤ (radius : ℤ) := by
        rw [hheads]
        exact hpos j
      exact (hvSpace radius replayRadius recordRadius hp hrad checked.space
        (fun trace out hrun hh hs => (hrecordBounded trace out hrun hh hs).2.2)
          trace out hrun i).trans
        (Int.ofNat_le.mpr (max_le_max_right _ hw))
    · intro trace out hrun hh hs
      obtain ⟨before, mid, _, _, hb, hm, hj, hv, hw⟩ := hvSound trace out hh hs hrun
      exact ⟨before, totalAt mid, ⟨mid, hb, hm, hj, rfl⟩, hv, hw⟩
    · rintro before weight ⟨mid, hb, hm, hj, rfl⟩
      obtain ⟨out, ho, hv, after, ha, _⟩ := hvComplete before mid hb hm hj
      exact ⟨resetTrace ++ (before ++ (0 :: after)), out, ha, ho, hv⟩
    · rintro weight ⟨kernel, ⟨mid, hr, hh, hs, rfl⟩, hkernel⟩
      obtain ⟨canonical, hcanonical, hdata, suffix, hrun, hunique⟩ := hvComplete kernel mid hr hh hs
      refine ⟨resetTrace ++ (kernel ++ (0 :: suffix)), ⟨canonical, hrun, hcanonical, hdata⟩, ?_⟩
      rintro other ⟨out, ho, hhalt, hrecorded⟩
      obtain ⟨branch, result, after, hsplit, hb, hhalted, hstatus, hresult, _⟩ :=
        hvSound other out hhalt hrecorded.success ho
      have hweight := r.record_injective (hresult.register_eq hrecorded)
      have htrace := hkernel branch ⟨result, hb, hhalted, hstatus, hweight⟩
      subst branch
      rw [hsplit] at ho
      exact hsplit.trans (congrArg
        (fun rest => resetTrace ++ (kernel ++ (0 :: rest))) (hunique after out ho hhalt).1)
  have hbounded (heligible : slot.isSome = true) (trace : List ℕ) (weight : ℕ)
      (ht : replayed trace weight) : weight ≤ bound := by
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp heligible
    obtain ⟨out, hrun, hh, hs, rfl⟩ := ht
    exact (hinstalled g hg).2.bounded trace out hrun hh hs
  refine NativeLayerGateAt.ofReports layout gate cfg r w slot seed flag bound gateClock
    gateRadius replayed hsaved hbounded
    (fun g hg => (hinstalled g hg).2.weights) (fun g hg => (hinstalled g hg).2.unique)
    (hgateClock (fun he => (hvisit he).1)) ?_ ?_ ?_ ?_ ?_
  · exact hgateSpace radius visitRadius hpos (fun he => (hvisit he).2.1)
  · refine ⟨before ++ (0 :: tail), _, ?_, rfl, hskipData, hskipWeight, ?_⟩
    · exact (hgateRun _ _ rfl).mpr (Or.inl ⟨rfl, rfl⟩)
    · intro trace out hrun hh hsuccess
      rcases (hgateRun trace out hh).mp hrun with hskip | ⟨rest, visited, he, _, hv, hhalt, rfl⟩
      · exact Or.inl hskip
      · obtain ⟨first, weight, hrep, hvalid, hw⟩ :=
          (hvisit he).2.2.1 rest visited hv hhalt hsuccess
        refine Or.inr ⟨heligibility.symm.trans he, first, weight, hrep, ?_, hw⟩
        change NativeLayerScanData (N := N) layout (embedVisit visited) (r.record weight)
          seed flag
        rw [hembed visited hhalt]
        exact hvalid.withState none
  · intro first weight hsome hrep
    have he := heligibility.trans hsome
    obtain ⟨rest, visited, hv, hh, hvalid⟩ := (hvisit he).2.2.2.1 first weight hrep
    refine ⟨before ++ (1 :: rest), embedVisit visited, ?_, hhalted visited hh, ?_⟩
    · exact (hgateRun _ _ (hhalted visited hh)).mpr
        (Or.inr ⟨rest, visited, he, rfl, hv, hh, rfl⟩)
    · rw [hembed visited hh]
      exact hvalid.withState none
  · refine ⟨before ++ (0 :: tail), ⟨_, (hgateRun _ _ rfl).mpr (Or.inl ⟨rfl, rfl⟩),
      rfl, hskipData⟩, ?_⟩
    rintro other ⟨out, hrun, hh, hregisters⟩
    rcases (hgateRun other out hh).mp hrun with hskip | ⟨rest, visited, he, _, hv, hhalt, rfl⟩
    · exact hskip.1
    · obtain ⟨first, weight, hrep, hvalid, _⟩ :=
        (hvisit he).2.2.1 rest visited hv hhalt hregisters.success
      exact (r.record_ne_skip weight
        (hvalid.register_eq (hproject visited hhalt r.skip hregisters))).elim
  · intro weight hsome hrootUnique
    have he := heligibility.trans hsome
    obtain ⟨rest, ⟨visited, hv, hh, hvalid⟩, hchosen⟩ := (hvisit he).2.2.2.2 weight hrootUnique
    refine ⟨before ++ (1 :: rest), ⟨embedVisit visited, ?_, hhalted visited hh, ?_⟩, ?_⟩
    · exact (hgateRun _ _ (hhalted visited hh)).mpr
        (Or.inr ⟨rest, visited, he, rfl, hv, hh, rfl⟩)
    · rw [hembed visited hh]
      exact hvalid.withState none
    · rintro other ⟨out, ho, halt, hon⟩
      rcases (hgateRun other out halt).mp ho with ⟨_, rfl⟩ |
        ⟨suffix, traveled, _, ht, hs, hhalt, rfl⟩
      · exact (r.record_ne_skip weight (hon.register_eq hskipData)).elim
      · rw [ht, hchosen suffix ⟨traveled, hs, hhalt,
          hproject traveled hhalt (r.record weight) hon⟩]

private def LayerSlot.selection (t : LayerTranscript D level) :
    (slot : LayerSlot D level) → Option slot.Tree
  | none => none
  | some g => t g

private def recordLayerTree (w : Fin N → ℕ) (target : LayerGate D level)
    (tally : LayerScanTally) : (slot : LayerSlot D level) → Option slot.Tree → LayerScanTally
  | none, _ => tally
  | some g, choice =>
    choice.elim tally fun p => tally.record (p.weight w) (decide (some g = some target))

/-- The numeric cursor records the same target weight as the indexed proof-tree tally. -/
private theorem LayerScanRegisters.record_tally_at_slot {D : LayeredSemiUnboundedCircuit (Fin N)}
    (r : LayerScanRegisters) (w : Fin N → ℕ) (target g : LayerGate D r.layer)
    (hcursor : r.cursor < N) (hslot : layerSlotOfGate D r.layer ⟨r.cursor, hcursor⟩ = some g)
    (htarget : r.target = target.val.val) (p : ProofTree D g.val) :
    (r.record (p.weight w)).tally = recordLayerTree w target r.tally (some g) (some p) := by
  have hindex : r.cursor = g.val.val := congrArg Fin.val
    ((layerSlotOfGate_eq_some_iff D r.layer ⟨r.cursor, hcursor⟩ g).mp hslot)
  have he : r.cursor = r.target ↔ some g = some target := by
    rw [hindex, htarget, Option.some.injEq]
    exact ⟨fun h => Subtype.ext (Fin.ext h),
      congrArg (fun x : LayerGate D r.layer => x.val.val)⟩
  change r.tally.record (p.weight w) (decide (r.cursor = r.target)) =
    r.tally.record (p.weight w) (decide (some g = some target))
  rw [Bool.decide_congr he]

/-- Per-iteration facts used to compose the native layer scan. A successful iteration
advances the gate cursor and records a proved weight or skips. A rejection closes the guard. -/
private structure LayerIteration (body : CountingAuxPDA q Bool Bool State)
    (guard : Option Bool → (Fin q → Option Bool) → Option Bool → Bool)
    (status : Fin q) (w : Fin N → ℕ) (target : LayerGate D level) where
  ready : AuxPDA.Cfg q Bool Bool State input → List (LayerSlot D level) → LayerScanTally → Prop
  flag : ∀ cfg gates tally, ready cfg gates tally →
    cfg.tapes.workTapeSymbols status = some true
  test : ∀ cfg gates tally, ready cfg gates tally → Loop.test guard cfg = !gates.isEmpty
  sound : ∀ cfg g rest tally, ready cfg (g :: rest) tally → ∀ indices out,
    body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
    (out.tapes.workTapeSymbols status ≠ some true ∧ Loop.test guard out = false) ∨
      ∃ choice : Option (LayerSlot.Tree g),
        ready out rest (recordLayerTree w target tally g choice)
  complete : ∀ cfg g rest tally, ready cfg (g :: rest) tally →
    ∀ choice : Option (LayerSlot.Tree g), ∃ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out ∧ out.Halted ∧
      ready out rest (recordLayerTree w target tally g choice)
  unique : ∀ cfg g rest tally, ready cfg (g :: rest) tally →
    ∀ choice : Option (LayerSlot.Tree g),
    LayerSlot.HasUniqueMinimum w g choice →
    ∀ (indices other : List ℕ) out out',
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
      ready out rest (recordLayerTree w target tally g choice) →
      body.runBranch (Loop.enter body cfg) other = some out' → out'.Halted →
      ready out' rest (recordLayerTree w target tally g choice) → other = indices

private theorem LayerScanRegisters.nextFor_indices (r : LayerScanRegisters)
    (w : Fin N → ℕ) (slot : LayerSlot D level) (choice : Option slot.Tree) :
    let next := r.nextFor w slot choice
    next.limit = r.limit ∧ next.layer = r.layer ∧ next.target = r.target ∧
      next.cursor = r.skip.cursor := by
  cases slot with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some g => cases choice <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem LayerScanRegisters.nextFor_tally (r : LayerScanRegisters) (w : Fin N → ℕ)
    (target : LayerGate D level) (slot : LayerSlot D level) (choice : Option slot.Tree)
    (hcursor : r.cursor < N) (hlayer : r.layer = level) (htarget : r.target = target.val.val)
    (hslot : layerSlotOfGate D level ⟨r.cursor, hcursor⟩ = slot) :
    (r.nextFor w slot choice).tally = recordLayerTree w target r.tally slot choice := by
  subst level
  cases slot with
  | none => rfl
  | some g =>
    cases choice with
    | none => rfl
    | some p => exact r.record_tally_at_slot w target g hcursor hslot htarget p

private theorem LayerScanRegisters.Bounded.nextFor {r : LayerScanRegisters} {bound : ℕ}
    (hr : r.Bounded bound) (hlt : r.cursor < r.limit) (w : Fin N → ℕ)
    (hweight : ∀ (g : LayerGate D level) (p : ProofTree D g.val), p.weight w ≤ bound)
    (slot : LayerSlot D level) (choice : Option slot.Tree) :
    (r.nextFor w slot choice).Bounded bound := by
  cases slot with
  | none => exact hr.skip hlt
  | some g =>
    cases choice with
    | none => exact hr.skip hlt
    | some p => exact hr.record hlt (hweight g p)

open MultiTapeTM in
/-- The physical and numeric invariants of a scan of one fixed layer and target. -/
private structure NativeLayerIndexedReady {core capacity : ℕ} {S : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input)
    (target : LayerGate D level) (seed : List Bool) (bound : ℕ)
    (r : LayerScanRegisters) : Prop where
  tapes : NativeLayerScanReady (N := N) layout cfg r seed
  limit : r.limit = N
  layer : r.layer = level
  target_eq : r.target = target.val.val
  bounded : r.Bounded bound
  saved : ∃ weight ≤ bound, nativeLayerHasWeight layout cfg seed weight

private def initialLayerScanRegisters (limit level target : ℕ) : LayerScanRegisters :=
  ⟨limit, 0, level, target, ⟨0, 0, none⟩⟩

open MultiTapeTM in
/-- The persistent replay tapes start with two marked gate words, a success bit and
the requested seed with a zero weight total. -/
private def initialReplayCfg {core : ℕ} {S : Type}
    (layout : ReplayVisitLayout core) (count : ℕ) (seed : List Bool) :
    AuxPDA.Cfg core Bool Bool S input :=
  let words (i : Fin core) :=
    if i = layout.gate.frame ∨ i = layout.gate.guess then List.replicate count.size true
    else if i = layout.gate.status then encBool true
    else if i = layout.weight then encReplayWeightState ⟨seed, 0⟩
    else []
  let heads (i : Fin core) := if i ∈ layout.scratch then layout.origin i else 0
  ⟨⟨none, 0, fun i => tapeOfList (words i), heads, []⟩, []⟩

open MultiTapeTM in
private theorem initialReplayCfg_ready {core : ℕ} {S : Type}
    (layout : ReplayVisitLayout core) (count : ℕ) (seed : List Bool) :
    ReplayVisitReady layout (initialReplayCfg (input := input) (S := S) layout count seed)
      ([] : List (Fin count)) ⟨seed, 0⟩ := by
  let c := initialReplayCfg (input := input) (S := S) layout count seed
  have hnodup := layout.registers_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup
  obtain ⟨hf, hg, hs, _⟩ := hnodup
  have hframe : layout.gate.frame ∉ layout.scratch := layout.scratch_separate _ (by simp)
  have hguess : layout.gate.guess ∉ layout.scratch := layout.scratch_separate _ (by simp)
  have hstatus : layout.gate.status ∉ layout.scratch := layout.scratch_separate _ (by simp)
  have hweight : layout.weight ∉ layout.scratch := layout.scratch_separate _ (by simp)
  have hstatusWord : c.tapes.workTapes layout.gate.status = tapeOfList (encBool true) := by
    have hne : layout.gate.status ≠ layout.gate.frame ∧ layout.gate.status ≠ layout.gate.guess :=
      ⟨fun e => hf (Or.inr (Or.inl e.symm)), fun e => hg (Or.inl e.symm)⟩
    simp [c, initialReplayCfg, hne.1, hne.2]
  have hstatusPos : c.tapes.workTapePos layout.gate.status = 0 := by
    simp [c, initialReplayCfg, hstatus]
  refine ⟨⟨rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, hstatusPos⟩, ?_, ?_, ?_, ?_⟩
  · change c.tapes.workTapes layout.gate.status (c.tapes.workTapePos layout.gate.status) = _
    rw [hstatusPos, hstatusWord]
    simp [encBool_apply, tapeOfList_zero]
  · exact ⟨List.replicate count.size true, List.length_replicate, by simp [initialReplayCfg]⟩
  · simp [initialReplayCfg, hframe]
  · have hne : layout.weight ≠ layout.gate.frame ∧ layout.weight ≠ layout.gate.guess :=
      ⟨fun e => hf (Or.inr (Or.inr e.symm)), fun e => hg (Or.inr e.symm)⟩
    simp [initialReplayCfg, hne.1, hne.2, Ne.symm hs]
  · simp [initialReplayCfg, hweight]
  · exact ⟨List.replicate count.size true, List.length_replicate, by simp [initialReplayCfg]⟩
  · simp [initialReplayCfg, hguess]
  · intro i hi
    have hne : ∀ j ∈ [layout.gate.frame, layout.gate.guess, layout.gate.status, layout.weight],
        i ≠ j := fun j hj he => layout.scratch_separate j hj (he ▸ hi)
    simp [initialReplayCfg, hne layout.gate.frame (by simp), hne layout.gate.guess (by simp),
      hne layout.gate.status (by simp), hne layout.weight (by simp)]
  · intro i hi
    simp [initialReplayCfg, hi]

open MultiTapeTM in
/-- The sweep's initial cursor, its loop guard, and all framing origins, on top of the
initial replay workspace. -/
private def initialNativeLayerScan {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core) (limit level target : ℕ) (seed : List Bool) :
    AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input :=
  let base := core + 2
  let cursor := layerFrameLayout base capacity 1
  let framingTape := layerFrameLayout base capacity 0
  let guard := layerRegisterStoreLayout base capacity (layerScanFlag (core := core)).castSucc 0
  let words (i : Fin (base + 4 + capacity)) :=
    if i = cursor then encLayerScanRegisters (initialLayerScanRegisters limit level target)
    else if i = guard then encBool (decide (0 < limit))
    else []
  (initialReplayCfg layout limit seed).embedTapes (layerReplayTapes core capacity)
    (fun i => tapeOfList (words i)) (fun i => if i = framingTape then 1 else 0)

open MultiTapeTM in
private theorem initialNativeLayerScan_ready {core capacity : ℕ} {S : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core) (target : LayerGate D level) (seed : List Bool)
    (bound : ℕ) :
    NativeLayerIndexedReady layout
      (initialNativeLayerScan (input := input) (capacity := capacity) (S := S)
        layout N level target.val.val seed) target seed bound
      (initialLayerScanRegisters N level target.val.val) := by
  let base := core + 2
  let m := base + 4 + capacity
  let lift := layerReplayTapes core capacity
  let cursor := layerFrameLayout base capacity 1
  let framingTape := layerFrameLayout base capacity 0
  let guard := layerRegisterStoreLayout base capacity (layerScanFlag (core := core)).castSucc 0
  let init := initialLayerScanRegisters N level target.val.val
  let c := initialReplayCfg (input := input) (S := S) layout N seed
  let out := initialNativeLayerScan (input := input) (capacity := capacity) (S := S)
    layout N level target.val.val seed
  let words (i : Fin m) :=
    if i = cursor then encLayerScanRegisters init
    else if i = guard then encBool (decide (0 < N))
    else []
  let heads (i : Fin m) : ℤ := if i = framingTape then 1 else 0
  have hge {i : Fin m} (hi : core ≤ i.val) : i ∉ Set.range lift := by
    rintro ⟨j, rfl⟩
    exact (Nat.not_le_of_lt j.isLt) hi
  have hword {i : Fin m} (hi : core ≤ i.val) : out.tapes.workTapes i = tapeOfList (words i) :=
    embed_workTapes_of_notMem_range _ _ _ _ (hge hi)
  have hpos {i : Fin m} (hi : core ≤ i.val) : out.tapes.workTapePos i = heads i :=
    embed_workTapePos_of_notMem_range _ _ _ _ (hge hi)
  have hc : core ≤ cursor.val := by change core ≤ core + 2; omega
  have hg : core ≤ guard.val := le_rfl
  have hgc : guard ≠ cursor := by
    intro he
    have hv := congrArg Fin.val he
    change core = core + 2 at hv
    omega
  have hgp : guard ≠ framingTape := by
    intro he
    have hv := congrArg Fin.val he
    change core = core + 2 + 2 at hv
    omega
  have hcp : cursor ≠ framingTape :=
    (layerFrameLayout base capacity).injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hinit := initialReplayCfg_ready (input := input) (S := S) layout N seed
  have hv : viewCfg lift out.tapes = c.tapes :=
    viewCfg_embed lift c.tapes (fun i => tapeOfList (words i)) heads
  let mark := List.replicate N.size true
  have hmark : c.tapes.workTapes layout.gate.frame = tapeOfList mark := by
    simp [c, initialReplayCfg, mark]
  have hcore : maskIdleReplayFrame layout N
      ⟨viewCfg lift out.tapes, out.stack⟩ = c := by
    rw [hv]
    refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl ?_ rfl rfl) rfl
    change Function.update c.tapes.workTapes layout.gate.frame (tapeOfList mark) = _
    rw [← hmark, Function.update_eq_self]
  refine ⟨?_, rfl, rfl, rfl, ?_, ⟨0, Nat.zero_le _, ?_⟩⟩
  · refine ⟨⟨0, hcore ▸ hinit⟩,
      ⟨mark, by simp [mark], (embed_workTapes_embed lift c.tapes _ _ _).trans hmark⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · simpa [words] using hword hc
    · simpa [heads, hcp] using hpos hc
    · change out.tapes.workTapes guard = tapeOfList (encBool (decide (0 < N)))
      rw [hword hg]
      simp only [words, ite_eq_right hgc, ite_true]
    · simpa [heads, hgp] using hpos hg
    · intro i hi hic
      have hig : i ≠ guard := by
        intro he
        change core + 1 ≤ i.val at hi
        rw [he] at hi
        exact (Nat.not_succ_le_self core) hi
      refine ⟨?_, hpos (Nat.le_of_succ_le hi)⟩
      change i ≠ cursor at hic
      change out.tapes.workTapes i = _
      rw [hword (Nat.le_of_succ_le hi)]
      simp only [words, ite_eq_right hic, ite_eq_right hig, tapeOfList_nil]
  · simp [LayerScanRegisters.Bounded, initialLayerScanRegisters]
  · exact (embed_workTapes_embed lift c.tapes _ _ _).trans hinit.weight_word

private structure LayerSweepRequest where
  /-- Number of gate IDs in the compiled circuit. -/
  limit : ℕ
  /-- Layer to sweep. -/
  level : ℕ
  /-- Gate in that layer whose minimum weight is requested. -/
  target : ℕ
  /-- The retained isolation seed. -/
  seed : List Bool
  /-- Number of true gates expected in the layer. -/
  expectedCount : ℕ
  /-- Sum of minimum weights expected in the layer. -/
  expectedTotal : ℕ

open MultiTapeTM in
/-- The gate count, layer, gate ID, seed and count are framed before the binary weight sum. -/
private enc_structure encLayerSweepRequest : LayerSweepRequest where
  limit : encNat, level : encNat, target : encNat, seed : encBits,
  expectedCount : encNat, expectedTotal : encNat

/-- Select the next child while retaining the layer, seed and expected tally. -/
private def LayerSweepRequest.retarget (r : LayerSweepRequest) (child : ℕ) : LayerSweepRequest :=
  { r with target := child }

open MultiTapeTM in
/-- The controller word contains the framed binary child ID followed by the
previous-layer context. -/
private abbrev encLayerSweepRetarget :=
  encPair encNat encLayerSweepRequest

open MultiTapeTM in
private theorem LayerSweepRequest.retarget_length_le (r : LayerSweepRequest) (child : ℕ) :
    (encLayerSweepRequest (r.retarget child)).length ≤
      (encLayerSweepRetarget (child, r)).length := by
  let encFields := encPair encNat (encPair encNat (encPair encNat (encPair encBits
    (encPair encNat encNat))))
  change (encFields (r.limit, r.level, child, r.seed, r.expectedCount, r.expectedTotal)).length ≤
    (encPair encNat encFields
      (child, r.limit, r.level, r.target, r.seed, r.expectedCount, r.expectedTotal)).length
  simp only [encFields, length_encPair]
  omega

open MultiTapeTM in
private theorem LayerSweepRequest.retarget_input_length_le (r : LayerSweepRequest) :
    (encLayerSweepRetarget (r.target, r.retarget 0)).length ≤
      3 * (encLayerSweepRequest r).length + 1 := by
  let encFields := encPair encNat (encPair encNat (encPair encNat (encPair encBits
    (encPair encNat encNat))))
  have hZero := length_encNat_mono (Nat.zero_le r.target)
  change (encPair encNat encFields
    (r.target, r.limit, r.level, 0, r.seed, r.expectedCount, r.expectedTotal)).length ≤
    3 * (encFields (r.limit, r.level, r.target, r.seed, r.expectedCount, r.expectedTotal)).length
      + 1
  simp only [encFields, length_encPair]
  omega

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerSweepRetarget_inSpace :
    ComputableInSpace (fun p : ℕ × LayerSweepRequest => p.2.retarget p.1)
      encLayerSweepRetarget encLayerSweepRequest (fun p => (encLayerSweepRetarget p).length) := by
  have hp := budget_id (enc := encLayerSweepRetarget) (.refl _)
  have hr := hp.snd'
  exact encLayerSweepRequest_mk_budget (encLayerSweepRequest_limit_budget hr)
    (encLayerSweepRequest_level_budget hr) hp.fst' (encLayerSweepRequest_seed_budget hr)
    (encLayerSweepRequest_expectedCount_budget hr) (encLayerSweepRequest_expectedTotal_budget hr)

open MultiTapeTM in
/-- Compile one deterministic request query, uniformly in the child and retained context. -/
private theorem exists_layerSweepRetargetQuery {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (B D W : ℕ),
      ∀ (r : LayerSweepRequest) (child : ℕ) (a : A),
        (encLayerSweepRetarget (child, r)).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerSweepRetarget (child, r))
          (encLayerSweepRequest (r.retarget child))
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) := by
  obtain ⟨k, Q, hQ, tm, B, D, W, hrun⟩ :=
    exists_replayRegisterQuery encA factor layerSweepRetarget_inSpace
  exact ⟨k, Q, hQ, tm, B, D, W, fun r child a h => hrun (child, r) a h⟩

/-- Writable words of the layer call. One mark word initializes both replay frames. -/
private inductive LayerSweepEntryWord where
  | mark | replayWeight | cursor | guard | expectedTally

open MultiTapeTM in
private def LayerSweepRequest.entryWord (r : LayerSweepRequest) : LayerSweepEntryWord → List Bool
  | .mark => List.replicate r.limit.size true
  | .replayWeight => encReplayWeightState ⟨r.seed, 0⟩
  | .cursor => encLayerScanRegisters (initialLayerScanRegisters r.limit r.level r.target)
  | .guard => encBool (decide (0 < r.limit))
  | .expectedTally => encPair encNat encNat (r.expectedCount, r.expectedTotal)

open MultiTapeTM in
private theorem LayerSweepRequest.length_le (r : LayerSweepRequest) :
    (encLayerSweepRequest r).length ≤
      (encLayerScanRegisters (initialLayerScanRegisters r.limit r.level r.target)).length +
        (encReplayWeightState ⟨r.seed, 0⟩).length +
        (encPair encNat encNat (r.expectedCount, r.expectedTotal)).length := by
  change (encPair encNat (encPair encNat (encPair encNat (encPair encBits
      (encPair encNat encNat))))
      (r.limit, r.level, r.target, r.seed, r.expectedCount, r.expectedTotal)).length ≤
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat
      (encPair encNat (encPair encNat (encOption encNat))))))
      (r.limit, 0, r.level, r.target, 0, 0, none)).length +
    (encPair encBits encNat (r.seed, 0)).length +
    (encPair encNat encNat (r.expectedCount, r.expectedTotal)).length
  simp only [length_encPair]
  omega

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerSweepEntryWord_inSpace (word : LayerSweepEntryWord) :
    ComputableInSpace (fun r => r.entryWord word) encLayerSweepRequest encBits
      (fun r => (encLayerSweepRequest r).length) := by
  have hr := budget_id (enc := encLayerSweepRequest) (.refl _)
  have hn := encLayerSweepRequest_limit_budget hr
  cases word
  · exact budget_bitsReplicate true (budget_comp_linear natSizeUnary hn)
  · exact (encReplayWeightState_mk_budget (encLayerSweepRequest_seed_budget hr)
      (budget_const 0)).of_enc_eq fun _ => rfl
  · exact (encLayerScanRegisters_mk_budget hn (budget_const 0)
      (encLayerSweepRequest_level_budget hr) (encLayerSweepRequest_target_budget hr)
      (budget_const (⟨0, 0, none⟩ : LayerScanTally))).of_enc_eq fun _ => rfl
  · exact (budget_natLt (budget_const 0) hn).of_enc_eq fun _ => rfl
  · exact (budget_prod (encLayerSweepRequest_expectedCount_budget hr)
      (encLayerSweepRequest_expectedTotal_budget hr)).of_enc_eq fun _ => rfl

open MultiTapeTM in
/-- Each of the words for the layer call is available by a deterministic buffered query.
All words come from the same retained request. -/
private theorem exists_layerSweepEntryQuery {A : Type} (encA : A ↪ List Bool)
    (word : LayerSweepEntryWord) (factor : ℕ) :
    ∃ (d : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (d + 1) Bool Q) (B D W outputFactor : ℕ),
      ∀ (r : LayerSweepRequest) a,
        (encLayerSweepRequest r).length ≤ factor * ((encA a).length.log2 + 1) →
        ReplayBufferedQuery tm (encA a) (encLayerSweepRequest r) (r.entryWord word)
          (B * ((encA a).length + 1) ^ D) (W * ((encA a).length.log2 + 1)) ∧
        (r.entryWord word).length ≤ outputFactor * ((encA a).length.log2 + 1) := by
  have hf := layerSweepEntryWord_inSpace word
  obtain ⟨C, hC⟩ := hf.length_le
  obtain ⟨d, Q, hQ, tm, B, D, W, hrun⟩ := exists_replayRegisterQuery encA factor hf
  refine ⟨d, Q, hQ, tm, B, D, W, C * (factor + 1), fun r a hr => ⟨hrun r a hr, ?_⟩⟩
  let L := (encA a).length.log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hOut : (r.entryWord word).length ≤ C * ((encLayerSweepRequest r).length + 1) := by
    simpa only [encBits_apply] using hC r
  refine hOut.trans ?_
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  exact Nat.mul_le_mul_left C (Nat.add_le_add hr hL)

open MultiTapeTM in
/-- A certified indexed gate and the buffered guard query give an iteration of the actual
layer scan, with a uniform clock and a bound on every prefix. -/
private theorem exists_nativeLayerIteration
    {core capacity km : ℕ} {GateStep Qm : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core)
    (gate : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool GateStep)
    (moreTM : MultiTapeTM (km + 1) Bool Qm) (hm : km ≤ capacity)
    (w : Fin N → ℕ) (target : LayerGate D level) (seed : List Bool) (bound : ℕ)
    (hweight : ∀ (g : LayerGate D level) (p : ProofTree D g.val), p.weight w ≤ bound)
    (gateClock gateRadius moreClock moreSpace moreLimit moreRadius : ℕ) :
    let m := core + 2 + 4 + capacity
    let status := layerReplayTapes core capacity layout.gate.status
    let guardTape := layerRegisterStoreLayout (core + 2) capacity
      (layerScanFlag (core := core)).castSucc 0
    let guard := nativeLayerScanGuard status guardTape
    let body := nativeLayerScanBody gate layout.gate.status moreTM hm
    let ready (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) input)
        (gates : List (LayerSlot D level)) (tally : LayerScanTally) :=
      ∃ r, NativeLayerIndexedReady layout cfg target seed bound r ∧
        (indexedLayerSlots D level).drop r.cursor = gates ∧ r.tally = tally
    (∀ (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) input) r,
      NativeLayerIndexedReady layout cfg target seed bound r → ∀ hcursor : r.cursor < N,
      NativeLayerGateAt layout gate (Sequential.start gate cfg) r w
        (layerSlotOfGate D level ⟨r.cursor, hcursor⟩) seed
        (if (r.prepare D).isSome then [true] else []) bound gateClock gateRadius) →
    (∀ (r : LayerScanRegisters) (flag : List Bool), r.limit = N → r.layer = level →
      r.target = target.val.val → r.Bounded bound → flag.length ≤ 1 →
      ReplayBufferedQuery moreTM input (encLayerScanRegisters r)
          (encBool (decide (r.cursor < r.limit))) moreClock moreSpace ∧
        layerGuardClock r flag moreClock ≤ moreLimit ∧
        layerGuardRadius r flag (m - (km + 1 + 1)) moreSpace gateRadius ≤ moreRadius) →
    ∃ step : LayerIteration (input := input) (D := D) (level := level) body guard status w target,
      step.ready = ready ∧
      ∀ cfg g rest tally, step.ready cfg (g :: rest) tally →
        body.HaltsWithin (gateClock + (max moreLimit 1 + 1)) (Loop.enter body cfg) ∧
        ∀ trace out, body.runBranch (Loop.enter body cfg) trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (gateRadius + 1) moreRadius : ℕ) := by
  intro m status guardTape guard body ready hgate hmore
  let CfgBody := AuxPDA.Cfg m Bool Bool (layerMachineState body) input
  have hcursor {r : LayerScanRegisters} {g : LayerSlot D level} {rest : List (LayerSlot D level)}
      (hg : (indexedLayerSlots D level).drop r.cursor = g :: rest) : r.cursor < N := by
    by_contra h
    have hn : (indexedLayerSlots D level).length ≤ r.cursor := by
      simpa [indexedLayerSlots] using Nat.le_of_not_gt h
    rw [List.drop_eq_nil_of_le hn] at hg
    contradiction
  have hslots {cfg : CfgBody} {r : LayerScanRegisters}
      (hr : NativeLayerIndexedReady layout cfg target seed bound r)
      (hlt : r.cursor < N) {g : LayerSlot D level} {rest : List (LayerSlot D level)}
      (hg : (indexedLayerSlots D level).drop r.cursor = g :: rest) :
      g = layerSlotOfGate D level ⟨r.cursor, hlt⟩ ∧
        (indexedLayerSlots D level).drop r.skip.cursor = rest := by
    have he := (indexedLayerSlots_at_cursor D r hlt).1
    rw [hr.layer] at he
    obtain ⟨hg', ht⟩ := List.cons.inj (hg.symm.trans he)
    exact ⟨hg', ht.symm⟩
  let checkedBody (cfg : CfgBody) (r : LayerScanRegisters)
      (hr : NativeLayerIndexedReady layout cfg target seed bound r) (hlt : r.cursor < N) :=
    let checked := hgate cfg r hr hlt
    nativeLayerScanBody_runBranch (N := N) layout gate moreTM hm cfg seed
      (if (r.prepare D).isSome then [true] else []) gateClock gateRadius
      moreClock moreSpace moreLimit moreRadius checked.halts checked.space
      (fun trace mid hrun hh hs => by
        obtain ⟨choice, hd, _⟩ := checked.sound trace mid hrun hh hs
        exact ⟨_, hd⟩)
      (by
        rintro registers trace ⟨mid, hrun, hh, hd⟩
        obtain ⟨choice, hn, _⟩ := checked.sound trace mid hrun hh hd.success
        obtain rfl := hd.register_eq hn
        obtain ⟨hlimit, hlayer, htarget, _⟩ :=
          r.nextFor_indices w (layerSlotOfGate D level ⟨r.cursor, hlt⟩) choice
        exact hmore _ _ (hlimit.trans hr.limit) (hlayer.trans hr.layer)
          (htarget.trans hr.target_eq) (hr.bounded.nextFor (hr.limit ▸ hlt) w hweight _ choice)
          (by split <;> decide))
  have hnext {cfg out : CfgBody} {r : LayerScanRegisters}
      (hr : NativeLayerIndexedReady layout cfg target seed bound r)
      (hlt : r.cursor < N) {g : LayerSlot D level} {rest : List (LayerSlot D level)}
      (hg : (indexedLayerSlots D level).drop r.cursor = g :: rest)
      (choice : Option g.Tree)
      (htapes : NativeLayerScanReady (N := N) layout out (r.nextFor w g choice) seed)
      (hweightOut : ∃ weight ≤ bound, nativeLayerHasWeight layout out seed weight) :
      ready out rest (recordLayerTree w target r.tally g choice) := by
    obtain ⟨hlimit, hlayer, htarget, hcur⟩ := r.nextFor_indices w g choice
    have hs := hslots hr hlt hg
    exact ⟨_, ⟨htapes, hlimit.trans hr.limit, hlayer.trans hr.layer,
      htarget.trans hr.target_eq, hr.bounded.nextFor (hr.limit ▸ hlt) w hweight g choice,
      hweightOut⟩, hcur ▸ hs.2,
      r.nextFor_tally w target g choice hlt hr.layer hr.target_eq hs.1.symm⟩
  have hsame {out : CfgBody} {r s : LayerScanRegisters}
      (hr : NativeLayerIndexedReady layout out target seed bound r)
      (hl : s.limit = N) (hlayer : s.layer = level) (ht : s.target = target.val.val)
      (hb : s.Bounded bound)
      (hslots : (indexedLayerSlots D level).drop r.cursor =
        (indexedLayerSlots D level).drop s.cursor) (htally : r.tally = s.tally) : r = s := by
    have hlen := congrArg List.length hslots
    simp only [List.length_drop, indexedLayerSlots, List.length_map, List.length_finRange] at hlen
    have hc₁ : r.cursor ≤ N := hr.limit ▸ hr.bounded.1
    have hc₂ : s.cursor ≤ N := hl ▸ hb.1
    have hc : r.cursor = s.cursor := by omega
    have hl' := hr.limit.trans hl.symm
    have hd' := hr.layer.trans hlayer.symm
    have ht' := hr.target_eq.trans ht.symm
    cases r
    cases s
    simp_all
  refine ⟨⟨ready, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · rintro cfg gates tally ⟨r, hr, _, _⟩
    exact hr.tapes.success
  · rintro cfg gates tally ⟨r, hr, hg, _⟩
    have ht := hr.tapes.guard_test D hr.limit
    rw [hr.layer, hg] at ht
    exact ht
  · rintro cfg g rest tally ⟨r, hr, hg, rfl⟩ trace out hrun hh
    have hlt : r.cursor < N := hcursor hg
    obtain ⟨rfl, _⟩ := hslots hr hlt hg
    obtain ⟨_, _, hs, _, _⟩ := checkedBody cfg r hr hlt
    rcases hs trace out hrun hh with bad | ⟨before, mid, registers, hb, hm', hp, hd, he⟩
    · exact Or.inl bad
    · obtain ⟨choice, hnextData, weight, hw, hword⟩ :=
        (hgate cfg r hr hlt).sound before mid hb hm' hp.success
      obtain rfl := hp.register_eq hnextData
      exact Or.inr ⟨choice, hnext hr hlt hg choice hd ⟨weight, hw, he.trans hword⟩⟩
  · rintro cfg g rest tally ⟨r, hr, hg, rfl⟩ choice
    have hlt : r.cursor < N := hcursor hg
    obtain ⟨rfl, _⟩ := hslots hr hlt hg
    obtain ⟨_, _, hs, hc, _⟩ := checkedBody cfg r hr hlt
    obtain ⟨before, mid, hb, hm', hd⟩ := (hgate cfg r hr hlt).complete choice
    obtain ⟨trace, out, ht, hh, hready⟩ := hc _ before ⟨mid, hb, hm', hd⟩
    rcases hs trace out ht hh with bad | ⟨initial, stopped, registers, hs', hh', hp, hn, he⟩
    · exact (bad.1 hready.success).elim
    · obtain ⟨other, hother, weight, hw, hword⟩ :=
        (hgate cfg r hr hlt).sound initial stopped hs' hh' hp.success
      exact ⟨trace, out, ht, hh, hnext hr hlt hg choice hready
        ⟨weight, hw, he.trans hword⟩⟩
  · rintro cfg g rest tally ⟨r, hr, hg, rfl⟩ choice hmin indices other out out'
      hrun hh ⟨s, hs, hsr, hst⟩ hrun' hh' ⟨t, ht, htr, htt⟩
    have hlt : r.cursor < N := hcursor hg
    obtain ⟨rfl, hrest⟩ := hslots hr hlt hg
    let next := r.nextFor w _ choice
    obtain ⟨hl, hla, hta, hcu⟩ := r.nextFor_indices w _ choice
    have hbound := hr.bounded.nextFor (hr.limit ▸ hlt) w hweight _ choice
    have hdrop : (indexedLayerSlots D level).drop next.cursor = rest := hcu ▸ hrest
    have htally := r.nextFor_tally w target _ choice hlt hr.layer hr.target_eq rfl
    have hes := hsame hs (hl.trans hr.limit) (hla.trans hr.layer) (hta.trans hr.target_eq)
      hbound (hsr.trans hdrop.symm) (hst.trans htally.symm)
    have het := hsame ht (hl.trans hr.limit) (hla.trans hr.layer) (hta.trans hr.target_eq)
      hbound (htr.trans hdrop.symm) (htt.trans htally.symm)
    obtain ⟨_, _, _, _, hu⟩ := checkedBody cfg r hr hlt
    obtain ⟨trace, _, hunique⟩ := hu next ((hgate cfg r hr hlt).unique choice hmin)
    have hs' : NativeLayerScanReady (N := N) layout out next seed := by
      change s = next at hes
      rw [← hes]
      exact hs.tapes
    have ht' : NativeLayerScanReady (N := N) layout out' next seed := by
      change t = next at het
      rw [← het]
      exact ht.tapes
    exact (hunique other ⟨out', hrun', hh', ht'⟩).trans
      (hunique indices ⟨out, hrun, hh, hs'⟩).symm
  · rintro cfg g rest tally ⟨r, hr, hg, _⟩
    obtain ⟨hclock, hspace, _, _, _⟩ := checkedBody cfg r hr (hcursor hg)
    exact ⟨hclock, hspace⟩

variable {body : CountingAuxPDA q Bool Bool State}
  {guard : Option Bool → (Fin q → Option Bool) → Option Bool → Bool}
  {status : Fin q} {w : Fin N → ℕ} {target : {g : Fin N // D.layer g = level}}

private inductive NativeLayerTrace
    (step : LayerIteration (input := input) (D := D) (level := level) body guard status w target)
    (t : LayerTranscript D level) : AuxPDA.Cfg q Bool Bool State input →
      List (LayerSlot D level) → LayerScanTally → List ℕ →
        AuxPDA.Cfg q Bool Bool State input → LayerScanTally → Prop
  | done {cfg tally} (hr : step.ready cfg [] tally) :
      NativeLayerTrace step t cfg [] tally [0] cfg tally
  | visit {cfg middle final g rest tally result before after}
      (ready : step.ready cfg (g :: rest) tally)
      (hr : body.runBranch (Loop.enter body cfg) before = some middle) (hh : middle.Halted)
      (tail : NativeLayerTrace step t middle rest
        (recordLayerTree w target tally g (LayerSlot.selection t g)) after final result) :
      NativeLayerTrace step t cfg (g :: rest) tally (0 :: (before ++ after)) final result

private theorem NativeLayerTrace.entry_ready
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result) :
    step.ready cfg gates tally := by
  cases h with
  | done hr => exact hr
  | visit hr _ _ _ => exact hr

private theorem NativeLayerTrace.exit_ready
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result) :
    step.ready final [] result := by
  induction h with
  | done hr => exact hr
  | visit _ _ _ _ ih => exact ih

private theorem NativeLayerTrace.congr
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t u : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result)
    (he : ∀ g ∈ gates.filterMap id, t g = u g) :
    NativeLayerTrace step u cfg gates tally indices final result := by
  induction h with
  | done hr => exact .done hr
  | @visit cfg mid out g rest tally result before after hs hr hh tail ih =>
    have hsel : LayerSlot.selection t g = LayerSlot.selection u g := by
      cases g with
      | none => rfl
      | some g => exact he g (List.mem_cons_self (l := rest.filterMap id))
    refine .visit hs hr hh ?_
    rw [← hsel]
    apply ih
    intro a ha
    apply he a
    cases g with
    | none => exact ha
    | some g => exact List.mem_cons_of_mem _ ha

private theorem NativeLayerTrace.runBranch
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result) :
    (body.repeatWhile guard).runBranch (Loop.check cfg) indices = some (Loop.finish final) := by
  induction h with
  | done hr =>
    exact Loop.runBranch_done body guard _ (step.test _ [] _ hr)
  | visit hs hr hh tail ih =>
    exact (Loop.runBranch_iteration body guard (step.test _ (_ :: _) _ hs) hr hh _).trans ih

private theorem NativeLayerTrace.scan
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result) :
    t.scan w target (gates.filterMap id) tally = some result := by
  induction h with
  | done => rfl
  | @visit cfg mid out slot rest tally result before after hs hr hh tail ih =>
    cases slot with
    | none => exact ih
    | some g =>
      change t.scan w target (g :: rest.filterMap id) tally = _
      cases hchoice : t g <;>
        simpa only [LayerTranscript.scan, scanWeights, hchoice, Option.map_none,
          Option.map_some, LayerSlot.selection, recordLayerTree, Option.elim] using ih

private theorem NativeLayerTrace.realizes
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    (t : LayerTranscript D level)
    (cfg : AuxPDA.Cfg q Bool Bool State input) (gates : List (LayerSlot D level))
    (tally : LayerScanTally) (h : step.ready cfg gates tally) :
    ∃ indices final result, NativeLayerTrace step t cfg gates tally indices final result := by
  induction gates generalizing cfg tally with
  | nil => exact ⟨[0], cfg, tally, .done h⟩
  | cons g rest ih =>
    obtain ⟨before, mid, hr, hh, hm⟩ :=
      step.complete cfg g rest tally h (LayerSlot.selection t g)
    obtain ⟨after, final, result, ht⟩ := ih mid _ hm
    exact ⟨0 :: (before ++ after), final, result, .visit h hr hh ht⟩

private theorem NativeLayerTrace.of_success
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    (cfg : AuxPDA.Cfg q Bool Bool State input) (gates : List (LayerSlot D level))
    (tally : LayerScanTally) (hready : step.ready cfg gates tally)
    (hn : (gates.filterMap id).Nodup)
    {indices : List ℕ} {out : AuxPDA.Cfg q Bool Bool (Option State) input}
    (hr : (body.repeatWhile guard).runBranch (Loop.check cfg) indices = some out)
    (hh : out.Halted) (hf : out.tapes.workTapeSymbols status = some true) :
    ∃ t final result, NativeLayerTrace step t cfg gates tally indices final result ∧
      Loop.finish final = out := by
  induction gates generalizing cfg tally indices with
  | nil =>
    obtain ⟨rfl, he⟩ :=
      (Loop.runBranch_eq_some_iff_of_test_false body guard cfg out hh indices
        (step.test cfg [] tally hready)).mp hr
    exact ⟨fun _ => none, cfg, tally, .done hready, he.symm⟩
  | cons g rest ih =>
    obtain ⟨before, ⟨middle, after, rfl, hb, hm, ha⟩, _⟩ :=
      (Loop.runBranch_eq_some_iff_of_test_true body guard cfg out hh indices
        (step.test cfg (g :: rest) tally hready)).mp hr
    rcases step.sound cfg g rest tally hready before middle hb hm with he | ⟨choice, hs⟩
    · have he' := (Loop.runBranch_eq_some_iff_of_test_false body guard middle out hh after
        he.2).mp ha
      rw [he'.2] at hf
      exact (he.1 hf).elim
    · cases g with
      | none =>
        obtain ⟨t, final, result, ht, he⟩ := ih middle tally hs hn ha
        exact ⟨t, final, result, .visit hready hb hm ht, he⟩
      | some g =>
        change (g :: rest.filterMap id).Nodup at hn
        obtain ⟨t, final, result, ht, he⟩ := ih middle _ hs (List.nodup_cons.mp hn).2 ha
        let sel : Option (ProofTree D g.val) := choice
        let t' := Function.update t g sel
        have hg : LayerSlot.selection t' (some g) = choice := by
          change t' g = sel
          exact Function.update_self g sel t
        have ht' :
            NativeLayerTrace step t' middle rest (recordLayerTree w target tally (some g) choice)
              after final result := ht.congr fun a ha => by
          have hne : a ≠ g := fun he => (List.nodup_cons.mp hn).1 (he ▸ ha)
          exact (Function.update_of_ne hne sel t).symm
        rw [← hg] at ht'
        exact ⟨t', final, result, .visit hready hb hm ht', he⟩

private theorem NativeLayerTrace.indices_eq
    {step : LayerIteration (input := input) (D := D) (level := level) body guard status w target}
    {t : LayerTranscript D level}
    {cfg final : AuxPDA.Cfg q Bool Bool State input} {gates : List (LayerSlot D level)}
    {tally result : LayerScanTally} {indices : List ℕ}
    (h : NativeLayerTrace step t cfg gates tally indices final result)
    {other : List ℕ} {final' : AuxPDA.Cfg q Bool Bool State input} {result' : LayerScanTally}
    (h' : NativeLayerTrace step t cfg gates tally other final' result')
    (hmin : ∀ g p, t g = some p → IsMinOn (ProofTree.weight w) Set.univ p ∧
      ∀ p', IsMinOn (ProofTree.weight w) Set.univ p' → p' = p) :
    other = indices := by
  induction h generalizing other final' result' with
  | done hr =>
    cases h'
    rfl
  | @visit cfg mid final g rest tally result before after hready hr hh tail ih =>
    cases h' with
    | @visit _ mid' _ _ _ _ _ before' after' hready' hr' hh' tail' =>
      have hs : LayerSlot.HasUniqueMinimum w g (LayerSlot.selection t g) := by
        cases g with
        | none => trivial
        | some g => exact hmin g
      have he := step.unique cfg g rest tally hready (LayerSlot.selection t g) hs
        before before' mid mid' hr hh tail.entry_ready hr' hh' tail'.entry_ready
      subst before'
      have hmid := Option.some.inj (hr.symm.trans hr')
      subst mid'
      rw [ih tail']

/-- Collecting one branch per gate preserves the layer's exact accepting trace count.
This composes the per-iteration certificates. The circuit queries and physical cursor implement
those certificates separately. -/
private theorem LayerIteration.existsUnique_passing_trace
    (step : LayerIteration (input := input) (D := D) (level := level) body guard status w target)
    (readTally : (Fin q → ℤ → Option Bool) → LayerScanTally)
    (hread : ∀ cfg gates tally, step.ready cfg gates tally → readTally cfg.tapes.workTapes = tally)
    (cfg : AuxPDA.Cfg q Bool Bool State input) (gates : List (LayerSlot D level))
    (hcfg : step.ready cfg gates ⟨0, 0, none⟩)
    (hn : (gates.filterMap id).Nodup) (hall : ∀ g, g ∈ gates.filterMap id)
    (hisolated : ∀ g : LayerGate D level, D.Eval g.val →
      ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p) :
    let reference := LayerTranscript.minimum D level w
    let passes (out : AuxPDA.Cfg q Bool Bool (Option State) input) :=
      (readTally out.tapes.workTapes).count = reference.selected.card ∧
      (readTally out.tapes.workTapes).total = ∑ g ∈ reference.selected, reference.weightAt w g
    let result (indices : List ℕ) (out : AuxPDA.Cfg q Bool Bool (Option State) input) :=
      (body.repeatWhile guard).runBranch (Loop.check cfg) indices = some out ∧ out.Halted ∧
      out.tapes.workTapeSymbols status = some true ∧ passes out
    (∃! indices, ∃ out, result indices out) ∧
      (∀ indices out, result indices out →
        (readTally out.tapes.workTapes).targetWeight =
          (reference target).map (ProofTree.weight w)) := by
  classical
  intro reference passes result
  obtain ⟨t, ht, hu⟩ := existsUnique_layerTranscript_of_min_isolation D level w hisolated
  have he : t = reference := (hu reference ⟨rfl, rfl⟩).symm
  subst t
  have hmin (g : LayerGate D level) (p : ProofTree D g.val) (hp : reference g = some p) :
      IsMinOn (ProofTree.weight w) Set.univ p ∧
        ∀ p', IsMinOn (ProofTree.weight w) Set.univ p' → p' = p := by
    have hw : (reference g).map (ProofTree.weight w) = some (p.weight w) := by rw [hp]; rfl
    obtain ⟨r, hr, he⟩ := (LayerTranscript.minimum_map_weight_eq_some_iff w g _).mp hw
    have hmp : IsMinOn (ProofTree.weight w) Set.univ p :=
      isMinOn_univ_iff.mpr fun q => he ▸ isMinOn_univ_iff.mp hr q
    obtain ⟨r, -, hr⟩ := hisolated g ((D.eval_iff_nonempty_proofTree _).mpr ⟨p⟩)
    exact ⟨hmp, fun p' h => (hr p' h).trans (hr p hmp).symm⟩
  have analyse (indices out) (h : result indices out) :
      ∃ final tally, NativeLayerTrace step reference cfg gates ⟨0, 0, none⟩ indices final tally ∧
        (readTally out.tapes.workTapes).targetWeight =
          (reference target).map (ProofTree.weight w) := by
    obtain ⟨hr, hh, hf, hc, hs⟩ := h
    obtain ⟨t, final, tally, trace, rfl⟩ :=
      NativeLayerTrace.of_success cfg gates _ hcfg hn hr hh hf
    obtain ⟨hcount, hsum, htarget⟩ :=
      (LayerTranscript.scan_eq_some_iff t w target (gates.filterMap id) hn hall tally).mp trace.scan
    have hread' : readTally (Loop.finish final).tapes.workTapes = tally :=
      hread final [] tally trace.exit_ready
    rw [hread'] at hc hs
    have he := hu t ⟨hcount.symm.trans hc, hsum.symm.trans hs⟩
    subst t
    exact ⟨final, tally, trace, hread'.symm ▸ htarget⟩
  obtain ⟨indices, final, tally, trace⟩ := NativeLayerTrace.realizes reference cfg gates _ hcfg
  have hf := step.flag final [] tally trace.exit_ready
  have hread' : readTally (Loop.finish final).tapes.workTapes = tally :=
    hread final [] tally trace.exit_ready
  obtain ⟨hcount, hsum, _⟩ :=
    (LayerTranscript.scan_eq_some_iff reference w target (gates.filterMap id) hn hall tally).mp
      trace.scan
  refine ⟨⟨indices, ⟨Loop.finish final, trace.runBranch, rfl, hf, ?_⟩, ?_⟩, ?_⟩
  · change (readTally (Loop.finish final).tapes.workTapes).count = _ ∧
      (readTally (Loop.finish final).tapes.workTapes).total = _
    rw [hread']
    exact ⟨hcount, hsum⟩
  · rintro other ⟨out, ho⟩
    obtain ⟨_, _, htrace, _⟩ := analyse other out ho
    exact trace.indices_eq htrace hmin
  · intro other out ho
    exact (analyse other out ho).choose_spec.choose_spec.2

/-- The layer cursor is a decreasing rank. The head bound is shared by all iteration prefixes,
including prefixes on branches that reject before reaching the end of the layer. -/
private theorem LayerIteration.bounds
    (step : LayerIteration (input := input) (D := D) (level := level) body guard status w target)
    (remaining : (Fin q → ℤ → Option Bool) → ℕ) (clock radius : ℕ)
    (hremain : ∀ cfg gates tally, step.ready cfg gates tally →
      remaining cfg.tapes.workTapes = gates.length)
    (hentry : ∀ cfg gates tally, step.ready cfg gates tally →
      ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hbody : ∀ cfg g rest tally, step.ready cfg (g :: rest) tally →
      body.HaltsWithin clock (Loop.enter body cfg))
    (hprefix : ∀ cfg g rest tally, step.ready cfg (g :: rest) tally → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ))
    (cfg : AuxPDA.Cfg q Bool Bool State input) (gates : List (LayerSlot D level))
    (tally : LayerScanTally) (hcfg : step.ready cfg gates tally) :
    (body.repeatWhile guard).HaltsWithin (gates.length * (clock + 1) + 1) (Loop.check cfg) ∧
      ∀ trace out, (body.repeatWhile guard).runBranch (Loop.check cfg) trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
  let valid (c : AuxPDA.Cfg q Bool Bool State input) :=
    (∃ pending sum, step.ready c pending sum) ∨
      (c.tapes.workTapeSymbols status ≠ some true ∧ Loop.test guard c = false ∧
        ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ))
  let rank (c : AuxPDA.Cfg q Bool Bool State input) :=
    if c.tapes.workTapeSymbols status = some true then remaining c.tapes.workTapes else 0
  have hRank c pending sum (h : step.ready c pending sum) :
      rank c = pending.length := by
    unfold rank
    rw [step.flag c pending sum h]
    exact hremain c pending sum h
  have hactive c (h : valid c) (ht : Loop.test guard c = true) :
      ∃ g rest sum, step.ready c (g :: rest) sum := by
    rcases h with ⟨pending, sum, hp⟩ | ⟨_, hf, _⟩
    · cases pending with
      | nil =>
        rw [step.test c [] sum hp] at ht
        contradiction
      | cons g rest => exact ⟨g, rest, sum, hp⟩
    · rw [hf] at ht
      contradiction
  have hnext c (h : valid c) (ht : Loop.test guard c = true) indices out
      (hr : body.runBranch (Loop.enter body c) indices = some out) (hh : out.Halted) :
      valid out ∧ rank out < rank c := by
    obtain ⟨g, rest, sum, hs⟩ := hactive c h ht
    rw [hRank c (g :: rest) sum hs, List.length_cons]
    rcases step.sound c g rest sum hs indices out hr hh with ⟨hf, ht'⟩ | ⟨choice, ho⟩
    · exact ⟨Or.inr ⟨hf, ht', hprefix c g rest sum hs indices out hr⟩,
        by simp only [rank, hf, ite_false, Nat.zero_lt_succ]⟩
    · exact ⟨Or.inl ⟨rest, _, ho⟩, (hRank out rest _ ho).symm ▸ Nat.lt_succ_self _⟩
  have hin : valid cfg := Or.inl ⟨gates, tally, hcfg⟩
  refine ⟨?_, ?_⟩
  · have hclock := Loop.haltsWithin_of_rank body guard valid rank clock (fun c h ht => by
      obtain ⟨g, rest, sum, hs⟩ := hactive c h ht
      exact ⟨hRank c (g :: rest) sum hs ▸ Nat.zero_lt_succ _, hbody c g rest sum hs⟩)
      hnext cfg hin
    simpa only [hRank cfg gates tally hcfg] using hclock
  · have hpos c (hc : valid c) : ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ) := by
      rcases hc with ⟨pending, sum, h⟩ | ⟨_, _, h⟩
      · exact hentry c pending sum h
      · exact h
    intro trace out hrun
    exact Loop.runBranch_workTapePos_of_invariant body guard valid
      (P := fun _ z => |z| ≤ (radius : ℤ)) hpos
      (fun c h ht indices out hr => by
        obtain ⟨g, rest, sum, hs⟩ := hactive c h ht
        exact hprefix c g rest sum hs indices out hr)
      (fun c h ht indices out hr hh => (hnext c h ht indices out hr hh).1) cfg hin hrun

open MultiTapeTM in
/-- Interpret the cursor tape for the trace specification. The machine's buffered guard
and tally queries operate on the encoded word. -/
private noncomputable def layerRegistersOnTape (tape : ℤ → Option Bool) :
    Option LayerScanRegisters := by
  classical
  exact if h : ∃ r, tape = tapeOfList (encLayerScanRegisters r) then
    some (Classical.choose h)
  else none

open MultiTapeTM in
private theorem layerRegistersOnTape_eq (r : LayerScanRegisters) :
    layerRegistersOnTape (tapeOfList (encLayerScanRegisters r)) = some r := by
  let tape := tapeOfList (encLayerScanRegisters r)
  have he : ∃ registers, tape = tapeOfList (encLayerScanRegisters registers) := ⟨r, rfl⟩
  unfold layerRegistersOnTape
  rw [dite_eq_left he, Option.some.injEq]
  exact encLayerScanRegisters.injective (tapeOfList_injective (Classical.choose_spec he).symm)

open MultiTapeTM in
/-- The actual compiled layer sweep runs within the sum of its iteration clocks. For
an isolating seed, its unique passing trace carries the distinguished gate's minimum
weight on the cursor tape. -/
private theorem nativeLayerScan_correct
    {kw ki ko capacity km : ℕ} {GateStep Qm : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (gate : CountingAuxPDA (replayWorkTapes kw ki ko + 2 + 4 + capacity) Bool Bool GateStep)
    (moreTM : MultiTapeTM (km + 1) Bool Qm) (hm : km ≤ capacity)
    (w : Fin N → ℕ) (target : LayerGate D level) (seed : List Bool) (bound : ℕ)
    (hweight : ∀ (g : LayerGate D level) (p : ProofTree D g.val), p.weight w ≤ bound)
    (gateClock gateRadius moreClock moreSpace moreLimit moreRadius : ℕ) :
    let core := replayWorkTapes kw ki ko
    let m := core + 2 + 4 + capacity
    let layout := compiledReplayLayout kw ki ko
    let status := layerReplayTapes core capacity layout.gate.status
    let clock := gateClock + (max moreLimit 1 + 1)
    let radius := max (gateRadius + 1) moreRadius
    let body := nativeLayerScanBody gate layout.gate.status moreTM hm
    let scan := runNativeLayerScan gate layout.gate.status moreTM hm
    let cursor := layerFrameLayout (core + 2) capacity 1
    let readTally (tapes : Fin m → ℤ → Option Bool) :=
      (layerRegistersOnTape (tapes cursor)).elim ⟨0, 0, none⟩ LayerScanRegisters.tally
    let reference := LayerTranscript.minimum D level w
    ∀ (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) input),
      NativeLayerIndexedReady layout cfg target seed bound
        (initialLayerScanRegisters N level target.val.val) →
      (∀ (c : AuxPDA.Cfg m Bool Bool (layerMachineState body) input) r,
        NativeLayerIndexedReady layout c target seed bound r → ∀ hcursor : r.cursor < N,
        NativeLayerGateAt layout gate (Sequential.start gate c) r w
          (layerSlotOfGate D level ⟨r.cursor, hcursor⟩) seed
          (if (r.prepare D).isSome then [true] else []) bound gateClock gateRadius) →
      (∀ (r : LayerScanRegisters) (flag : List Bool), r.limit = N → r.layer = level →
        r.target = target.val.val → r.Bounded bound → flag.length ≤ 1 →
        ReplayBufferedQuery moreTM input (encLayerScanRegisters r)
            (encBool (decide (r.cursor < r.limit))) moreClock moreSpace ∧
          layerGuardClock r flag moreClock ≤ moreLimit ∧
          layerGuardRadius r flag (m - (km + 1 + 1)) moreSpace gateRadius ≤ moreRadius) →
      let result (indices : List ℕ)
          (out : AuxPDA.Cfg m Bool Bool (layerMachineState scan) input) :=
        scan.runBranch (Loop.check cfg) indices = some out ∧ out.Halted ∧
        out.tapes.workTapeSymbols status = some true ∧
        (readTally out.tapes.workTapes).count = reference.selected.card ∧
        (readTally out.tapes.workTapes).total = ∑ g ∈ reference.selected, reference.weightAt w g
      scan.HaltsWithin (N * (clock + 1) + 1) (Loop.check cfg) ∧
        (∀ trace out, scan.runBranch (Loop.check cfg) trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
        (∀ trace out, scan.runBranch (Loop.check cfg) trace = some out → out.Halted →
          out.tapes.workTapeSymbols status = some true →
          ∃ final r, out = Loop.finish final ∧
            NativeLayerIndexedReady layout final target seed bound r ∧ r.cursor = N) ∧
        ((∀ g : LayerGate D level, D.Eval g.val →
          ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
          (∃! trace, ∃ out, result trace out) ∧
          ∀ trace out, result trace out →
            (readTally out.tapes.workTapes).targetWeight =
              (reference target).map (ProofTree.weight w)) := by
  classical
  intro core m layout status clock radius body scan cursor readTally reference
    cfg hcfg hgate hmore result
  obtain ⟨step, he, hbody⟩ := exists_nativeLayerIteration layout gate moreTM hm w target seed
    bound hweight gateClock gateRadius moreClock moreSpace moreLimit moreRadius hgate hmore
  have hready (state : AuxPDA.Cfg m Bool Bool (layerMachineState body) input)
      (gates : List (LayerSlot D level)) (tally : LayerScanTally) :
      step.ready state gates tally ↔
        ∃ r, NativeLayerIndexedReady layout state target seed bound r ∧
          (indexedLayerSlots D level).drop r.cursor = gates ∧ r.tally = tally := by
    rw [he]
  have hrad : 1 ≤ radius := (Nat.le_add_left 1 gateRadius).trans (le_max_left _ _)
  let gates := indexedLayerSlots D level
  let initial := initialLayerScanRegisters N level target.val.val
  have hstart : step.ready cfg gates ⟨0, 0, none⟩ :=
    (hready cfg gates _).mpr ⟨initial, hcfg, rfl, rfl⟩
  have hread (state) (remaining : List (LayerSlot D level)) (tally : LayerScanTally)
      (hr : step.ready state remaining tally) : readTally state.tapes.workTapes = tally := by
    obtain ⟨r, h, _, ht⟩ := (hready _ _ _).mp hr
    change (layerRegistersOnTape (state.tapes.workTapes cursor)).elim _ _ = tally
    rw [h.tapes.cursor_word, layerRegistersOnTape_eq]
    exact ht
  let remaining (tapes : Fin m → ℤ → Option Bool) :=
    (layerRegistersOnTape (tapes cursor)).elim 0 fun r => r.limit - r.cursor
  have hremain (state) (slots : List (LayerSlot D level)) (tally : LayerScanTally)
      (hr : step.ready state slots tally) : remaining state.tapes.workTapes = slots.length := by
    obtain ⟨r, h, hs, _⟩ := (hready _ _ _).mp hr
    change (layerRegistersOnTape (state.tapes.workTapes cursor)).elim _ _ = slots.length
    rw [h.tapes.cursor_word, layerRegistersOnTape_eq, ← hs, List.length_drop]
    simp [indexedLayerSlots, h.limit]
  have hposition (state) (slots : List (LayerSlot D level)) (tally : LayerScanTally)
      (hr : step.ready state slots tally) (i : Fin m) :
      |state.tapes.workTapePos i| ≤ (radius : ℤ) := by
    obtain ⟨r, hi, _⟩ := (hready _ _ _).mp hr
    exact (hi.tapes.compiled_head_bound i).trans (Int.ofNat_le.mpr hrad)
  obtain ⟨ht, hs⟩ := step.bounds remaining clock radius hremain hposition
    (fun c g rest tally h => (hbody c g rest tally h).1)
    (fun c g rest tally h => (hbody c g rest tally h).2) cfg gates _ hstart
  have hlen : gates.length = N := by simp [gates, indexedLayerSlots]
  rw [hlen] at ht
  obtain ⟨hn, hall⟩ := indexedLayerSlots_spec D level
  refine ⟨ht, hs, ?_, ?_⟩
  · intro trace out hrun hhalt hstatus
    obtain ⟨_, final, tally, htrace, heq⟩ :=
      NativeLayerTrace.of_success (step := step) cfg gates _ hstart hn hrun hhalt hstatus
    obtain ⟨r, h, hrest, _⟩ := (hready final [] tally).mp htrace.exit_ready
    have hlen := congrArg List.length hrest
    simp only [List.length_drop, indexedLayerSlots, List.length_map, List.length_finRange,
      List.length_nil] at hlen
    have hle : r.cursor ≤ N := h.limit ▸ h.bounded.1
    exact ⟨final, r, heq.symm, h, by omega⟩
  · intro hisolated
    exact step.existsUnique_passing_trace readTally hread cfg gates hstart hn hall hisolated

private def compiledLayerClock (count width queryClock replayClock : ℕ) : ℕ :=
  let pad := layerQueryPadding width
  let gateClock := 3 * queryClock + replayClock + 4 * pad + 3
  let moreLimit := queryClock + pad
  count * (gateClock + (max moreLimit 1 + 1) + 1) + 1

private def compiledLayerRadius (width querySpace replaySpace tapes : ℕ) : ℕ :=
  let pad := layerQueryPadding width
  let gateRadius := (1 + replaySpace) + querySpace + tapes + 2 * pad + 1
  let moreRadius := gateRadius + querySpace + tapes + pad
  max (gateRadius + 1) moreRadius

open MultiTapeTM in
/-- A width bound for the live registers suffices for all five buffered callbacks of the
compiled layer sweep. Its clock and space bounds hold for every seed; isolation gives the
unique passing trace at the end. -/
private theorem compiledLayerScan_of_width
    {kw ki ko capacity kc ks kz kr km : ℕ} {Qw Qi Qo Qc Qs Qz Qr Qm : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw)
    (kindTM : MultiTapeTM (ki + 1) Bool Qi) (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
    (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
    (moreTM : MultiTapeTM (km + 1) Bool Qm)
    (hc : kc ≤ capacity) (hs : ks ≤ capacity) (hz : kz ≤ capacity)
    (hr : kr ≤ capacity) (hm : km ≤ capacity)
    (D : LayeredSemiUnboundedCircuit (Fin N)) {level : ℕ}
    (w : Fin N → ℕ) (target : LayerGate D level) (seed : List Bool)
    (bound readWidth width queryClock querySpace replayClock replaySpace : ℕ)
    (hsize : N.size ≤ width)
    (hweight : ∀ (g : LayerGate D level) (p : ProofTree D g.val), p.weight w ≤ bound)
    (hreg : ∀ r : LayerScanRegisters, r.limit = N → r.layer = level →
      r.target = target.val.val → r.Bounded bound → (encLayerScanRegisters r).length ≤ width)
    (hweightWord : ∀ total ≤ bound, (encReplayWeightState ⟨seed, total⟩).length ≤ width)
    (hcursor : ∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width →
      ReplayBufferedQuery cursorTM input (encLayerScanRegisters r)
        (encOption encBits (r.prepare D)) queryClock querySpace)
    (hskip : ∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width →
      ReplayBufferedQuery skipTM input (encLayerScanRegisters r)
        (encLayerScanRegisters r.skip) queryClock querySpace)
    (hreset : ∀ weight : ReplayWeightState, (encReplayWeightState weight).length ≤ width →
      ReplayBufferedQuery resetTM input (encReplayWeightState weight)
        (encReplayWeightState weight.resetTotal) queryClock querySpace)
    (hrecord : ∀ p : ReplayWeightState × LayerScanRegisters,
      (encLayerScanRecord p).length ≤ 3 * width + 1 →
      ReplayBufferedQuery recordTM input (encLayerScanRecord p)
        (encLayerScanRegisters (p.2.record p.1.total)) queryClock querySpace)
    (hmore : ∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width →
      ReplayBufferedQuery moreTM input (encLayerScanRegisters r)
        (encBool (decide (r.cursor < r.limit))) queryClock querySpace) :
    let core := replayWorkTapes kw ki ko
    let m := core + 2 + 4 + capacity
    let layout := compiledReplayLayout kw ki ko
    let replay := (startReplayStack layout.gate.frame).seq
      ((compiledReplayVisit weightTM kindTM orTM).repeatWhile (replayLoopGuard layout.gate))
    let gate := (nativeLayerScanGate replay layout cursorTM skipTM resetTM recordTM hc hs hz hr).2
    let body := nativeLayerScanBody gate layout.gate.status moreTM hm
    let scan := nativeLayerScan replay layout cursorTM skipTM resetTM recordTM moreTM
      hc hs hz hr hm
    let status := layerReplayTapes core capacity layout.gate.status
    let cursor := layerFrameLayout (core + 2) capacity 1
    let readTally (tapes : Fin m → ℤ → Option Bool) :=
      (layerRegistersOnTape (tapes cursor)).elim ⟨0, 0, none⟩ LayerScanRegisters.tally
    let reference := LayerTranscript.minimum D level w
    (∀ g (root : AuxPDA.Cfg core Bool Bool (layerMachineState replay) input),
      ReplayVisitReady layout root ([] : List (Fin N)) ⟨seed, 0⟩ →
      root.tapes.state = some replay.q₀ →
      root.tapes.workTapes layout.gate.frame = tapeOfList (finWord g).reverse →
      NativeLayerRootAt (D := D) layout replay root g w seed bound replayClock
        (1 + replaySpace) (replayReadTotal layout readWidth)) →
    ∀ (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) input),
      NativeLayerIndexedReady layout cfg target seed bound
        (initialLayerScanRegisters N level target.val.val) →
      let result (indices : List ℕ) (out : AuxPDA.Cfg m Bool Bool scan.1 input) :=
        scan.2.runBranch (Loop.check cfg) indices = some out ∧ out.Halted ∧
        out.tapes.workTapeSymbols status = some true ∧
        (readTally out.tapes.workTapes).count = reference.selected.card ∧
        (readTally out.tapes.workTapes).total = ∑ g ∈ reference.selected, reference.weightAt w g
      scan.2.HaltsWithin (compiledLayerClock N width queryClock replayClock) (Loop.check cfg) ∧
        (∀ trace out, scan.2.runBranch (Loop.check cfg) trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (compiledLayerRadius width querySpace replaySpace m : ℤ)) ∧
        (∀ trace out, scan.2.runBranch (Loop.check cfg) trace = some out → out.Halted →
          out.tapes.workTapeSymbols status = some true →
          ∃ final r, out = Loop.finish final ∧
            NativeLayerIndexedReady layout final target seed bound r ∧ r.cursor = N) ∧
        ((∀ g : LayerGate D level, D.Eval g.val →
          ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
          (∃! trace, ∃ out, result trace out) ∧
          ∀ trace out, result trace out →
            (readTally out.tapes.workTapes).targetWeight =
              (reference target).map (ProofTree.weight w)) := by
  intro core m layout replay gate body scan status cursor readTally reference hroot cfg hcfg result
  let pad := layerQueryPadding width
  let queryLimit := queryClock + pad
  let replayRadius := 1 + replaySpace
  let visitRadius := replayRadius + querySpace + m + pad
  let gateClock := 3 * queryClock + replayClock + 4 * pad + 3
  let gateRadius := replayRadius + querySpace + m + 2 * pad + 1
  let moreRadius := gateRadius + querySpace + m + pad
  have hcheckedGate (c : AuxPDA.Cfg m Bool Bool (layerMachineState body) input)
      (r : LayerScanRegisters) (h : NativeLayerIndexedReady layout c target seed bound r)
      (hlive : r.cursor < N) :
      NativeLayerGateAt layout gate (Sequential.start gate c) r w
        (layerSlotOfGate D level ⟨r.cursor, hlive⟩) seed
        (if (r.prepare D).isSome then [true] else []) bound gateClock gateRadius := by
    have hlt : r.cursor < r.limit := h.limit ▸ hlive
    have hw := hreg r h.limit h.layer h.target_eq h.bounded
    have hskipWord := hreg r.skip h.limit h.layer h.target_eq (h.bounded.skip hlt)
    have hchecked := h.tapes.nativeGate_runBranch D hlive replay cursorTM skipTM resetTM recordTM
      hc hs hz hr queryClock querySpace queryClock querySpace (hcursor r hw) (hskip r hw)
      queryClock querySpace queryLimit visitRadius replayClock replayRadius queryClock querySpace
      queryLimit visitRadius 1 h.tapes.compiled_head_bound (Nat.le_add_right 1 replaySpace)
      (replayReadTotal layout readWidth) w bound h.saved
      (by
        intro total htotal
        obtain ⟨saved, hb, hsave⟩ := h.saved
        have he : total = saved := congrArg ReplayWeightState.total
          (encReplayWeightState.injective (tapeOfList_injective (htotal.symm.trans hsave)))
        have hw := hweightWord total (he ▸ hb)
        obtain ⟨ht, hp⟩ := layerReset_bounds ⟨seed, total⟩ width queryClock querySpace
          (m - (kz + 1 + 1)) hw
        refine ⟨hreset _ hw, ht, hp.trans ?_⟩
        exact Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add_right (Nat.le_add_right 1 replaySpace) querySpace)
            (Nat.sub_le _ _)) pad)
      (fun g _ hready hword => hroot g.val _ hready rfl hword)
      (by
        intro trace out hrun hh hstatus htotal
        let weight : ReplayWeightState := ⟨seed, replayReadTotal layout readWidth out⟩
        have hl := hweightWord weight.total htotal
        have ha := hreg (r.record weight.total) h.limit h.layer h.target_eq
          (h.bounded.record hlt htotal)
        have hpair : (encLayerScanRecord (weight, r)).length ≤ 3 * width + 1 := by
          change (encReplayWeightState weight).length ≤ width at hl
          simp only [encLayerScanRecord, length_encPair]
          omega
        obtain ⟨ht, hp⟩ := layerRecord_bounds weight r width queryClock querySpace
          (m - (kr + 1 + 1)) replayRadius hl hw ha
        exact ⟨hrecord _ hpair, ht, hp.trans (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.sub_le _ _) (replayRadius + querySpace)) pad)⟩)
    have hbounds := layerGate_bounds r D width queryClock querySpace replayClock replaySpace m
      (m - (kc + 1 + 1)) (m - (ks + 1 + 1)) (Nat.sub_le _ _) (Nat.sub_le _ _) hsize hw hskipWord
    rw [h.layer] at hchecked
    exact ⟨hchecked.halts.mono hbounds.1,
      fun trace out hrun i => (hchecked.space trace out hrun i).trans (Int.ofNat_le.mpr hbounds.2),
      hchecked.sound, hchecked.complete, hchecked.unique⟩
  apply nativeLayerScan_correct gate moreTM hm w target seed bound hweight gateClock gateRadius
    queryClock querySpace queryLimit moreRadius cfg hcfg hcheckedGate
  intro r flag hlimit hlayer htarget hb hflag
  have hw := hreg r hlimit hlayer htarget hb
  obtain ⟨hc, hs⟩ := layerGuard_bounds r flag width queryClock querySpace
    (m - (km + 1 + 1)) gateRadius hw hflag
  exact ⟨hmore r hw, hc, hs.trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.sub_le _ _) (gateRadius + querySpace)) pad)⟩

open AuxPDA AuxPDACompiler MultiTapeTM in
/-- Synthesize the five buffered layer callbacks once for the compiled circuit family.
A common polynomial clock and logarithmic space bound cover all five machines. -/
private theorem exists_compiledLayerQueries {A : Type} (encA : A ↪ List Bool)
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree factor : ℕ) :
    let n (a : A) := (encA a).length
    let width (a : A) := factor * ((n a).log2 + 1)
    let C (a : A) := compileAuxPDA M eStack eState (encA a)
      (spaceWindow * ((n a).log2 + 1)) (timeFactor * (n a + 1) ^ timeDegree)
    ∃ (kc ks kz kr km : ℕ) (Qc Qs Qz Qr Qm : Type)
      (_ : Finite Qc) (_ : Finite Qs) (_ : Finite Qz) (_ : Finite Qr) (_ : Finite Qm)
      (cursorTM : MultiTapeTM (kc + 1) Bool Qc) (skipTM : MultiTapeTM (ks + 1) Bool Qs)
      (resetTM : MultiTapeTM (kz + 1) Bool Qz) (recordTM : MultiTapeTM (kr + 1) Bool Qr)
      (moreTM : MultiTapeTM (km + 1) Bool Qm) (clock : ℕ → ℕ) (spaceFactor : ℕ),
      Cslib.PolynomiallyBounded clock ∧
      ∀ a,
        let q := clock (n a)
        let s := spaceFactor * ((n a).log2 + 1)
        (∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width a →
          ReplayBufferedQuery cursorTM (encA a) (encLayerScanRegisters r)
            (encOption encBits (r.prepare (C a))) q s) ∧
        (∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width a →
          ReplayBufferedQuery skipTM (encA a) (encLayerScanRegisters r)
            (encLayerScanRegisters r.skip) q s) ∧
        (∀ weight : ReplayWeightState, (encReplayWeightState weight).length ≤ width a →
          ReplayBufferedQuery resetTM (encA a) (encReplayWeightState weight)
            (encReplayWeightState weight.resetTotal) q s) ∧
        (∀ p : ReplayWeightState × LayerScanRegisters,
          (encLayerScanRecord p).length ≤ 3 * width a + 1 →
          ReplayBufferedQuery recordTM (encA a) (encLayerScanRecord p)
            (encLayerScanRegisters (p.2.record p.1.total)) q s) ∧
        ∀ r : LayerScanRegisters, (encLayerScanRegisters r).length ≤ width a →
          ReplayBufferedQuery moreTM (encA a) (encLayerScanRegisters r)
            (encBool (decide (r.cursor < r.limit))) q s := by
  intro n width C
  obtain ⟨kc, Qc, fc, cursorTM, Bc, dc, Wc, runC⟩ :=
    exists_layerGateQuery encA M eStack eState spaceWindow timeFactor timeDegree factor
  obtain ⟨ks, Qs, fs, skipTM, Bs, ds, Ws, runS⟩ := exists_layerSkipQuery encA factor
  obtain ⟨kz, Qz, fz, resetTM, Bz, dz, Wz, runZ⟩ := exists_replayWeightResetQuery encA factor
  obtain ⟨kr, Qr, fr, recordTM, Br, dr, Wr, runR⟩ :=
    exists_layerRecordQuery encA (3 * factor + 1)
  obtain ⟨km, Qm, fm, moreTM, Bm, dm, Wm, runM⟩ := exists_layerMoreQuery encA factor
  let time (b d n : ℕ) := b * (n + 1) ^ d
  let clock (n : ℕ) := time Bc dc n + time Bs ds n + time Bz dz n + time Br dr n + time Bm dm n
  let spaceFactor := Wc + Ws + Wz + Wr + Wm
  have htime (b d : ℕ) : Cslib.PolynomiallyBounded (time b d) :=
    (Cslib.PolynomiallyBounded.const b).mul
      ((Cslib.PolynomiallyBounded.id.add (Cslib.PolynomiallyBounded.const 1)).pow d)
  have hclock := ((((htime Bc dc).add (htime Bs ds)).add (htime Bz dz)).add
    (htime Br dr)).add (htime Bm dm)
  refine ⟨kc, ks, kz, kr, km, Qc, Qs, Qz, Qr, Qm, fc, fs, fz, fr, fm,
    cursorTM, skipTM, resetTM, recordTM, moreTM, clock, spaceFactor, hclock, ?_⟩
  intro a q s
  have hrecordWidth (p : ReplayWeightState × LayerScanRegisters)
      (hp : (encLayerScanRecord p).length ≤ 3 * width a + 1) :
      (encLayerScanRecord p).length ≤ (3 * factor + 1) * ((n a).log2 + 1) := by
    apply hp.trans
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le (n a).log2)) _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact ReplayBufferedQuery.mono (runC r a hr)
      (by change time Bc dc (n a) ≤ q; dsimp only [q, clock]; omega)
      (Nat.mul_le_mul_right _ (by dsimp only [spaceFactor]; omega))
  · intro r hr
    exact ReplayBufferedQuery.mono (runS r a hr)
      (by change time Bs ds (n a) ≤ q; dsimp only [q, clock]; omega)
      (Nat.mul_le_mul_right _ (by dsimp only [spaceFactor]; omega))
  · intro weight hw
    exact ReplayBufferedQuery.mono (runZ weight a hw)
      (by change time Bz dz (n a) ≤ q; dsimp only [q, clock]; omega)
      (Nat.mul_le_mul_right _ (by dsimp only [spaceFactor]; omega))
  · intro p hp
    exact ReplayBufferedQuery.mono (runR p a (hrecordWidth p hp))
      (by change time Br dr (n a) ≤ q; dsimp only [q, clock]; omega)
      (Nat.mul_le_mul_right _ (by dsimp only [spaceFactor]; omega))
  · intro r hr
    exact ReplayBufferedQuery.mono (runM r a hr)
      (by change time Bm dm (n a) ≤ q; dsimp only [q, clock]; omega)
      (Nat.mul_le_mul_right _ (by dsimp only [spaceFactor]; omega))

private theorem exists_log2_size_factor {f : ℕ → ℕ} (hf : Cslib.PolynomiallyBounded f) :
    ∃ factor, ∀ n, (f n).log2 + 1 ≤ factor * (n.log2 + 1) := by
  obtain ⟨d, hd⟩ := hf.exists_clog_le_mul_log
  refine ⟨d + 1, fun n => ?_⟩
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add ((Nat.log_le_clog 2 (f n)).trans (hd n)) (Nat.succ_pos _)

private theorem size_le_log2_add_one (n : ℕ) : n.size ≤ n.log2 + 1 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.size_le_log_two_add_one n

open MultiTapeTM in
/-- A single logarithmic width covers the gate index, retained seed and total, and live
cursor registers throughout the layer sweep. -/
private theorem exists_compiledLayerWordFactor (count bound layers : ℕ → ℕ)
    (hc : Cslib.PolynomiallyBounded count) (hb : Cslib.PolynomiallyBounded bound)
    (hl : Cslib.PolynomiallyBounded layers) :
    ∃ factor, ∀ n,
      (count n).size ≤ factor * (n.log2 + 1) ∧
      replayWeightWordWidth (count n) (bound n) ≤ factor * (n.log2 + 1) ∧
      2 * (count n).size + (count n * bound n).size + 1 ≤ factor * (n.log2 + 1) ∧
      ∀ r : LayerScanRegisters, r.limit = count n → r.layer ≤ layers n → r.target < count n →
        r.Bounded (bound n) → (encLayerScanRegisters r).length ≤ factor * (n.log2 + 1) := by
  obtain ⟨cf, hcf⟩ := exists_log2_size_factor hc
  obtain ⟨bf, hbf⟩ := exists_log2_size_factor hb
  obtain ⟨lf, hlf⟩ := exists_log2_size_factor hl
  obtain ⟨sf, hsf⟩ := exists_log2_size_factor (hc.mul hb)
  let seedFactor := 268435456 * cf
  let factor := 8 * cf + 2 * lf + 2 * sf + bf + 7 + 2 * seedFactor + bf + 1
  refine ⟨factor, fun n => ?_⟩
  let L := n.log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hsize : (count n).size ≤ cf * L := (size_le_log2_add_one _).trans (hcf n)
  have hbound : (bound n).size ≤ bf * L := (size_le_log2_add_one _).trans (hbf n)
  have hlayer : (layers n).size ≤ lf * L := (size_le_log2_add_one _).trans (hlf n)
  have hsum : (count n * bound n).size ≤ sf * L :=
    (size_le_log2_add_one _).trans (hsf n)
  have hseed : Cslib.Code.JustesenFamily.codeLength (count n) 0 ≤ seedFactor * L := by
    have h := (Cslib.Code.JustesenFamily.codeLength_bounds (count n) 0).2
    rw [Nat.zero_add, Nat.mul_one, ← Nat.log2_eq_log_two] at h
    exact h.trans (by
      rw [show seedFactor * L = 268435456 * (cf * L) from Nat.mul_assoc _ _ _]
      exact Nat.mul_le_mul_left _ (hcf n))
  have hf : factor * L =
      8 * (cf * L) + 2 * (lf * L) + 2 * (sf * L) + bf * L + 7 * L +
        2 * (seedFactor * L) + bf * L + L := by
    simp only [factor, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (count n).size ≤ factor * L
    rw [hf]
    omega
  · change replayWeightWordWidth (count n) (bound n) ≤ factor * L
    rw [hf]
    unfold replayWeightWordWidth
    omega
  · change 2 * (count n).size + (count n * bound n).size + 1 ≤ factor * L
    rw [hf]
    omega
  · intro r hlimit hlevel htarget hr
    have hlen := hr.length_le
    rw [hlimit] at hlen
    have hl := (Nat.size_le_size hlevel).trans hlayer
    have ht := (Nat.size_le_size htarget.le).trans hsize
    change (encLayerScanRegisters r).length ≤ factor * L
    rw [hf]
    omega

open AuxPDA AuxPDACompiler in
private theorem compiledLayer_index_le
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (word : List Bool) (s t : ℕ)
    (g : Fin (compiledGateCount mStack mState k word.length s t)) :
    (compileAuxPDA M eStack eState word s t).layer g ≤ 2 * compiledRounds t + 4 := by
  change ((balancedGateEquivFin (compiledSurfaceCount mStack mState k word.length s)
    (compiledRounds t)).symm g).layer ≤ _
  cases (balancedGateEquivFin (compiledSurfaceCount mStack mState k word.length s)
    (compiledRounds t)).symm g <;> simp only [BalancedGate.layer] <;> omega

private def compiledLayerWeightBound (count depth : ℕ) : ℕ :=
  (2 * (count + 1)) ^ (2 * depth + 2) *
    generatedGateWeightBound count (depth * (count.log2 + 1))

private theorem compiledLayerWeightBound_poly {count : ℕ → ℕ}
    (hc : Cslib.PolynomiallyBounded count) (depth : ℕ) :
    Cslib.PolynomiallyBounded (fun n => compiledLayerWeightBound (count n) depth) := by
  let const := Cslib.PolynomiallyBounded.const
  have hbase := (const 2).mul (hc.add (const 1))
  obtain ⟨D, hD⟩ := generatedGateWeightBound_le_poly depth
  apply (hbase.pow _).mul
  exact (hbase.pow D).mono_of_le fun n => hD (count n) _
    (by rw [← Nat.log2_eq_log_two])

private theorem generatedProofTree_weight_le
    (D : LayeredSemiUnboundedCircuit (Fin N)) (depth : ℕ)
    (hdepth : ∀ g, D.andLevel g ≤ depth * (N.log2 + 1))
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool)
    {g : Fin N} (p : ProofTree D g) :
    p.weight (D.generatedGateWeight seed) ≤ compiledLayerWeightBound N depth := by
  classical
  let cap := generatedGateWeightBound N (depth * (N.log2 + 1))
  have hweights (i) : D.generatedGateWeight seed i ≤ cap :=
    (D.generatedGateWeight_lt_bound seed i (hdepth i)).le
  have hr := replayProofTreeFrom_weight_le hweights
    (p.replay_choices_of_layer (D.generatedGateWeight seed))
  have hvisits : 2 ^ (D.layer g + 1) - 1 ≤ (2 * (N + 1)) ^ (2 * depth + 2) := by
    simpa [pendingVisitBound] using D.pendingVisitBound_singleton_le_of_andLevel_le g N depth
      (hdepth g)
  exact (Nat.zero_add _ ▸ hr).trans (Nat.mul_le_mul_right cap hvisits)

private abbrev layerAppendEmbedding (m : ℕ) : Fin m ↪ Fin (m + 1) :=
  Fin.castLEEmb (Nat.le_succ m)

private theorem layerAppend_last_notMem (m : ℕ) :
    Fin.last m ∉ Set.range (layerAppendEmbedding m) := by
  rintro ⟨i, hi⟩
  exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val hi)

open MultiTapeTM in
private def appendLayerTallyTape {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) :
    AuxPDA.Cfg (m + 1) Bool Bool S input :=
  cfg.embedTapes (layerAppendEmbedding m) (fun _ => tapeOfList word) (fun _ => 0)

open MultiTapeTM in
private theorem appendLayerTallyTape_abs_workTapePos_le {m radius : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool)
    (h : ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) (i : Fin (m + 1)) :
    |(appendLayerTallyTape cfg word).tapes.workTapePos i| ≤ (radius : ℤ) := by
  let lift := layerAppendEmbedding m
  change |(embed lift cfg.tapes (fun _ => tapeOfList word) (fun _ => 0)).workTapePos i| ≤ _
  by_cases hi : i ∈ Set.range lift
  · obtain ⟨j, rfl⟩ := hi
    rw [embed_workTapePos_embed]
    exact h j
  · rw [embed_workTapePos_of_notMem_range _ _ _ _ hi, abs_zero]
    exact Int.natCast_nonneg _

private def layerComparisonRegisters (base capacity : ℕ) :
    Fin 4 ↪ Fin (base + 4 + capacity + 1) :=
  let m := base + 4 + capacity
  let lift := layerAppendEmbedding m
  let frame := layerFrameLayout base capacity
  ⟨Fin.lastCases (Fin.last m) (lift ∘ frame), by
    intro i j he
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · rfl
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at he
      exact ((layerAppend_last_notMem m) ⟨_, he.symm⟩).elim
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] at he
      exact ((layerAppend_last_notMem m) ⟨_, he⟩).elim
    · simp only [Fin.lastCases_castSucc, Function.comp_apply] at he
      exact congrArg Fin.castSucc (frame.injective (lift.injective he))⟩

private def layerComparisonCopy (base capacity : ℕ) :
    Fin 3 ↪ Fin (base + 4 + capacity + 1) :=
  let m := base + 4 + capacity
  let lift := layerAppendEmbedding m
  let store := layerStoreLayout base capacity
  ⟨Fin.cases (Fin.last m) (fun i : Fin 2 => lift (store i.succ)), by
    intro i j he
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ] at he
      exact ((layerAppend_last_notMem m) ⟨_, he.symm⟩).elim
    · simp only [Fin.cases_zero, Fin.cases_succ] at he
      exact ((layerAppend_last_notMem m) ⟨_, he⟩).elim
    · simp only [Fin.cases_succ] at he
      exact store.injective (lift.injective he)⟩

private abbrev layerComparisonQuery (base capacity k : ℕ) (h : k ≤ capacity) :
    Fin (k + 1 + 1) ↪ Fin (base + 4 + capacity + 1) :=
  (layerQueryLayout base capacity k h).trans (layerAppendEmbedding _)

/-- The cursor is written last because it initially contains the saved request. -/
private def layerSweepEntryWord (slot : Fin 6) : LayerSweepEntryWord :=
  ![.mark, .mark, .replayWeight, .guard, .expectedTally, .cursor] slot

private def layerSweepEntryRegister {core : ℕ} (layout : ReplayVisitLayout core)
    (slot : Fin 6) : Option (Fin (core + 2 + 1)) :=
  let keep : Fin core ↪ Fin (core + 2 + 1) := Fin.castLEEmb (Nat.le_add_right core 3)
  ![some (keep layout.gate.frame), some (keep layout.gate.guess), some (keep layout.weight),
    some (layerScanFlag (core := core)).castSucc, none, some (Fin.last (core + 2))] slot

private def layerSweepEntryCopy (base capacity : ℕ) :
    Option (Fin (base + 1)) → Fin 3 ↪ Fin (base + 4 + capacity + 1)
  | some i => (layerRegisterStoreLayout base capacity i).trans (layerAppendEmbedding _)
  | none => layerComparisonCopy base capacity

private abbrev layerSweepEntryDestination {core : ℕ}
    (layout : ReplayVisitLayout core) (capacity : ℕ) (slot : Fin 6) :=
  layerSweepEntryCopy (core + 2) capacity (layerSweepEntryRegister layout slot) 0

open MultiTapeTM in
private noncomputable def writeLayerSweepEntry {core capacity k : ℕ} {Q : Type}
    (layout : ReplayVisitLayout core) (slot : Fin 6)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) :=
  updateFramedReplayRegister tm (layerComparisonQuery (core + 2) capacity k h)
    ((layerFrameLayout (core + 2) capacity).trans (layerAppendEmbedding _))
    (layerSweepEntryCopy (core + 2) capacity (layerSweepEntryRegister layout slot))

open MultiTapeTM in
/-- Write one sweep-entry word from the retained request, leaving all other work tapes,
heads, and input data intact. The ordered last write may replace the request itself. -/
private theorem writeLayerSweepEntry_runBranch {core capacity k : ℕ} {S Q : Type}
    (layout : ReplayVisitLayout core) (slot : Fin 6)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity)
    (request : LayerSweepRequest) (old : List Bool) (clock space width : ℕ)
    (hquery : ReplayBufferedQuery tm input (encLayerSweepRequest request)
      (request.entryWord (layerSweepEntryWord slot)) clock space)
    (hrequest : (encLayerSweepRequest request).length ≤ width) (hold : old.length ≤ width)
    (hanswer : (request.entryWord (layerSweepEntryWord slot)).length ≤ width) :
    let base := core + 2
    let m := base + 4 + capacity
    let lift := layerAppendEmbedding m
    let query := layerComparisonQuery base capacity k h
    let framing := (layerFrameLayout base capacity).trans lift
    let copy := layerSweepEntryCopy base capacity (layerSweepEntryRegister layout slot)
    let raw := encLayerSweepRequest request
    let answer := request.entryWord (layerSweepEntryWord slot)
    ∀ (cfg : AuxPDA.Cfg (m + 1) Bool Bool S input),
      cfg.tapes.inputPos = 0 → cfg.tapes.output = [] →
      (∀ i : Fin 3, cfg.tapes.workTapes (framing i) =
        (fun z => tapeOfList (![[], raw, []] i) (z - (![1, 0, 0] i : ℤ))) ∧
          cfg.tapes.workTapePos (framing i) = ![1, 0, 0] i) →
      (∀ i : Fin (k + 1), cfg.tapes.workTapes (query i.castSucc) = (fun _ => none) ∧
        cfg.tapes.workTapePos (query i.castSucc) = 0) →
      cfg.tapes.workTapes (copy 0) = tapeOfList old → cfg.tapes.workTapePos (copy 0) = 0 →
      let writer := writeLayerSweepEntry layout slot tm h
      let entry := Sequential.start writer cfg
      let data := { cfg.tapes with
        workTapes := Function.update cfg.tapes.workTapes (copy 0) (tapeOfList answer) }
      let done := ⟨data.withState none, cfg.stack⟩
      writer.HaltsWithin (clock + layerQueryPadding width) entry ∧
        (∃ trace, writer.runBranch entry trace = some done ∧
          ∀ other out, writer.runBranch entry other = some out → out.Halted →
            other = trace ∧ out = done) ∧
        ∀ {radius : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
          ∀ trace out, writer.runBranch entry trace = some out → ∀ i,
            |out.tapes.workTapePos i| ≤
              (radius + space + (m + 1 - (k + 1 + 1)) + layerQueryPadding width : ℕ) := by
  intro base m lift query framing copy raw answer cfg hin hout hframing hblank hword hpos
    writer entry done
  let register := layerSweepEntryRegister layout slot
  have hshared : framing 0 = query (Fin.last (k + 1)) := congrArg lift
    (Fin.ext (layerQueryLayout_prefix_val base capacity k h).symm)
  have hsep (i : Fin (k + 1)) : query i.castSucc ∉ Set.range framing := by
    rintro ⟨j, hj⟩
    exact layerQueryLayout_separate base capacity k h (Fin.last base) i ⟨j, lift.injective hj⟩
  have hreg : copy 0 ∉ Set.range query := by
    change layerSweepEntryCopy base capacity register 0 ∉ Set.range query
    cases register with
    | none =>
      rintro ⟨j, hj⟩
      exact layerAppend_last_notMem m ⟨_, hj⟩
    | some reg =>
      rintro ⟨j, hj⟩
      exact layerQueryLayout_target_outside base capacity k h reg ⟨j, lift.injective hj⟩
  have hsource : copy 1 = query (Fin.last k).castSucc := by
    change layerSweepEntryCopy base capacity register 1 = _
    cases register <;> exact congrArg lift
      (Fin.ext (layerQueryLayout_answer_val base capacity k h).symm)
  have hscratch : copy 2 = framing 2 := by
    change layerSweepEntryCopy base capacity register 2 = _
    cases register <;> rfl
  obtain ⟨ht, ⟨trace, htrace, _⟩, hp⟩ := updateFramedReplayRegister_fromCfg tm query framing copy
    hshared hsep hreg hsource hscratch raw old answer clock space hquery cfg hin hout
    (fun i => (hframing i).1) (fun i => (hframing i).2) hword hpos (fun i => (hblank i).1)
    (fun i => (hblank i).2)
  change raw.length ≤ width at hrequest
  change answer.length ≤ width at hanswer
  have hTime : (6 * raw.length + 15) + clock +
      ((2 + 3 * (old.length + 1) + 1) + (3 * answer.length + 10) +
        replayReplyClearClock answer (frame raw)) ≤ clock + layerQueryPadding width := by
    simp only [layerQueryPadding, replayReplyClearClock, length_frame]
    omega
  refine ⟨ht.mono hTime, ⟨trace, htrace, ?_⟩, ?_⟩
  · intro other out ho hh
    have he := runBranch_unique_of_actions_length_le_one writer
      (updateFramedReplayRegister_actions_length_le_one tm query framing copy) ho htrace hh rfl
    exact ⟨he, Option.some.inj ((he ▸ ho).symm.trans htrace)⟩
  · intro radius hrad trace out hr i
    have hi := hp hrad trace out hr i
    change |out.tapes.workTapePos i| ≤ ((max (radius + (6 * raw.length + 15))
      (max 1 radius + (space + (m + 1 - (k + 1 + 1)))) +
      ((2 + 3 * (old.length + 1) + 1) + (3 * answer.length + 10) +
        replayReplyClearClock answer (frame raw)) : ℕ) : ℤ) at hi
    refine hi.trans (Int.ofNat_le.mpr ?_)
    simp only [layerQueryPadding, replayReplyClearClock, length_frame]
    omega

open MultiTapeTM in
private noncomputable def closeNativeLayerScan {base capacity k : ℕ} {Q : Type}
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity) :=
  updatePackedReplayRegister tm (layerComparisonQuery base capacity k h)
    (layerComparisonRegisters base capacity) (layerComparisonCopy base capacity)

open MultiTapeTM in
/-- Run the closing comparison on the actual sweep configuration. The extra tape
contains the expected tally on entry and the tagged weight reply on exit. -/
private theorem NativeLayerScanData.close_runBranch
    {core capacity k : ℕ} {S Q : Type} {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (tm : MultiTapeTM (k + 1) Bool Q) (h : k ≤ capacity)
    (expectedCount expectedTotal clock space width : ℕ)
    (hcheck : ReplayBufferedQuery tm input
      (encLayerTallyComparison ⟨r, expectedCount, expectedTotal⟩)
      (LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩) clock space)
    (hactual : (encLayerScanRegisters r).length ≤ width)
    (hexpected : (encPair encNat encNat (expectedCount, expectedTotal)).length ≤ width) :
    let base := core + 2
    let m := base + 4 + capacity
    let expected := encPair encNat encNat (expectedCount, expectedTotal)
    let answer := LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩
    let live := appendLayerTallyTape cfg expected
    let machine := closeNativeLayerScan (base := base) tm h
    let start := Sequential.start machine live
    let done : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState machine) input :=
      appendLayerTallyTape ⟨cfg.tapes.withState none, cfg.stack⟩ answer
    machine.HaltsWithin (clock + layerQueryPadding width) start ∧
      (∃ trace, machine.runBranch start trace = some done ∧
        ∀ other out, machine.runBranch start other = some out → out.Halted →
          other = trace ∧ out = done) ∧
      ∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (radius + space + (m + 1 - (k + 1 + 1)) + layerQueryPadding width : ℕ) := by
  intro base m expected answer live machine start done
  let lift := layerAppendEmbedding m
  let query := layerComparisonQuery base capacity k h
  let regs := layerComparisonRegisters base capacity
  let copy := layerComparisonCopy base capacity
  let frame := layerFrameLayout base capacity
  let actual := encLayerScanRegisters r
  let pre : Cfg 4 Bool Unit input :=
    FreezeInput.atPos 0 (tapesCfg [] ![[], actual, [], expected] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  have hregister (i : Fin 3) : regs i.castSucc = lift (frame i) := by
    change Fin.lastCases (motive := fun _ => Fin (m + 1))
      (Fin.last m) (lift ∘ frame) i.castSucc = _
    rw [Fin.lastCases_castSucc]
    rfl
  have hrawPart (i : Fin 4) : live.tapes.workTapes (regs i) = pre.workTapes i ∧
      live.tapes.workTapePos (regs i) = pre.workTapePos i := by
    change (embed lift cfg.tapes (fun _ => tapeOfList expected) (fun _ => 0)).workTapes
        (regs i) = _ ∧
      (embed lift cfg.tapes (fun _ => tapeOfList expected) (fun _ => 0)).workTapePos
        (regs i) = _
    cases i using Fin.lastCases with
    | last =>
      constructor
      · change (embed lift cfg.tapes (fun _ => tapeOfList expected) (fun _ => 0)).workTapes
          (Fin.last m) = _
        rw [embed_workTapes_of_notMem_range _ _ _ _ (layerAppend_last_notMem m)]
        funext z
        simp [pre, FreezeInput.atPos, tapesCfg]
      · exact embed_workTapePos_of_notMem_range _ _ _ _ (layerAppend_last_notMem m)
    | cast i =>
      rw [hregister i, embed_workTapes_embed, embed_workTapePos_embed]
      fin_cases i
      · simpa [pre, FreezeInput.atPos, tapesCfg] using ready.framing 0
      · simpa [pre, actual, FreezeInput.atPos, tapesCfg] using ready.framing 1
      · simpa [pre, FreezeInput.atPos, tapesCfg] using ready.framing 2
  have hraw : packedReplayRegistersAt regs actual expected live.tapes.workTapes
      live.tapes.workTapePos = live.tapes.withState (none : Option Unit) := by
    change embed regs pre live.tapes.workTapes live.tapes.workTapePos = _
    rw [embed_eq_of_forall_embed regs _ (fun i => (hrawPart i).1) (fun i => (hrawPart i).2)]
    obtain ⟨_, hr⟩ := ready.replay
    exact Cfg.ext rfl hr.input_pos.symm rfl rfl hr.output_nil.symm
  have hdone : packedReplayRegistersAt regs actual answer live.tapes.workTapes
      live.tapes.workTapePos = done.tapes.withState (none : Option Unit) := by
    rw [packedReplayRegistersAt_replaceSecond _ _ expected, hraw]
    refine Cfg.ext rfl rfl ?_ rfl rfl
    funext i
    change Function.update (embed lift cfg.tapes (fun _ => tapeOfList expected)
      (fun _ => 0)).workTapes (Fin.last m) (tapeOfList answer) i =
        (embed lift (cfg.tapes.withState none) (fun _ => tapeOfList answer)
          (fun _ => 0)).workTapes i
    by_cases hi : i = Fin.last m
    · rw [hi, Function.update_self,
        embed_workTapes_of_notMem_range _ _ _ _ (layerAppend_last_notMem m)]
    · rw [Function.update_of_ne hi]
      have hv : i.val < m := by
        have := i.isLt
        have hn : i.val ≠ m := fun he => hi (Fin.ext he)
        omega
      have he : i = lift ⟨i.val, hv⟩ := Fin.ext rfl
      rw [he, embed_workTapes_embed, embed_workTapes_embed]
      rfl
  have hshared : regs 0 = query (Fin.last (k + 1)) :=
    Fin.ext (layerQueryLayout_prefix_val base capacity k h).symm
  have hsource : copy 1 = query (Fin.last k).castSucc :=
    Fin.ext (layerQueryLayout_answer_val base capacity k h).symm
  have hsep (i : Fin (k + 1)) : query i.castSucc ∉ Set.range regs := by
    rintro ⟨j, he⟩
    cases j using Fin.lastCases with
    | last => exact layerAppend_last_notMem m ⟨_, he.symm⟩
    | cast j =>
      rw [hregister j] at he
      exact layerQueryLayout_separate base capacity k h (Fin.last base) i
        ⟨j, lift.injective he⟩
  have hblank (i : Fin (k + 1)) : live.tapes.workTapes (query i.castSucc) = fun _ => none :=
    (embed_workTapes_embed lift cfg.tapes _ _ _).trans (ready.query_bank h i).1
  have hhead (i : Fin (k + 1)) : live.tapes.workTapePos (query i.castSucc) = 0 :=
    (embed_workTapePos_embed lift cfg.tapes _ _ _).trans (ready.query_bank h i).2
  obtain ⟨hc, ⟨trace, hrun, hall⟩, _, _, hprefix⟩ := compareNativeLayerTally_runBranch
    tm query regs copy hshared hsep rfl hsource rfl ⟨r, expectedCount, expectedTotal⟩
    clock space width hcheck hactual hexpected
    live.tapes.workTapes live.tapes.workTapePos live.stack hblank hhead
  let raw := packedReplayRegistersAt (input := input) regs actual expected
    live.tapes.workTapes live.tapes.workTapePos
  let source := Sequential.start machine (⟨raw, live.stack⟩ : AuxPDA.Cfg _ Bool Bool Unit input)
  let stopped : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState machine) input :=
    ⟨(packedReplayRegistersAt regs actual answer live.tapes.workTapes
      live.tapes.workTapePos).withState none, live.stack⟩
  have hstart : source = start := by dsimp only [source, raw]; rw [hraw]; rfl
  have hfinished : stopped = done := by dsimp only [stopped]; rw [hdone]; rfl
  change machine.HaltsWithin _ source at hc
  change machine.runBranch source trace = some stopped at hrun
  change ∀ other out, machine.runBranch source other = some out → out.Halted →
    other = trace ∧ out = stopped at hall
  rw [hstart, hfinished] at hrun hall
  refine ⟨hstart ▸ hc, ⟨trace, hrun, hall⟩, ?_⟩
  · intro radius hrad indices out hrun
    have hlive := appendLayerTallyTape_abs_workTapePos_le cfg expected hrad
    have hr (i : Fin (m + 1)) : |raw.workTapePos i| ≤ (radius : ℤ) := by
      change |(packedReplayRegistersAt (input := input) regs actual expected
        live.tapes.workTapes live.tapes.workTapePos).workTapePos i| ≤ _
      rw [hraw]
      exact hlive i
    have he : machine.runBranch source indices = some out := hstart.symm ▸ hrun
    exact hprefix radius hr hlive indices out he

open MultiTapeTM in
private theorem appendLayerTallyTape_symbol {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) (i : Fin m) :
    (appendLayerTallyTape cfg word).tapes.workTapeSymbols (layerAppendEmbedding m i) =
      cfg.tapes.workTapeSymbols i := by
  change (embed (layerAppendEmbedding m) cfg.tapes (fun _ => tapeOfList word)
    (fun _ => 0)).workTapeSymbols (layerAppendEmbedding m i) = _
  simp only [Cfg.workTapeSymbols, embed_workTapes_embed, embed_workTapePos_embed]

open MultiTapeTM in
private theorem appendLayerTallyTape_last {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) :
    let out := appendLayerTallyTape cfg word
    out.tapes.workTapes (Fin.last m) = tapeOfList word ∧
      out.tapes.workTapePos (Fin.last m) = 0 := by
  intro out
  let lift := layerAppendEmbedding m
  change (embed lift cfg.tapes (fun _ => tapeOfList word) (fun _ => 0)).workTapes
      (Fin.last m) = _ ∧
    (embed lift cfg.tapes (fun _ => tapeOfList word) (fun _ => 0)).workTapePos
      (Fin.last m) = 0
  exact ⟨embed_workTapes_of_notMem_range _ _ _ _ (layerAppend_last_notMem m),
    embed_workTapePos_of_notMem_range _ _ _ _ (layerAppend_last_notMem m)⟩

open MultiTapeTM in
private theorem appendLayerTallyTape_reply_accepts {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (tally : LayerTallyComparison) :
    (appendLayerTallyTape cfg (encLayerWeightReply tally.reply)).tapes.workTapeSymbols
      (Fin.last m) = some true ↔ tally.passes = true := by
  have hb := appendLayerTallyTape_last cfg (encLayerWeightReply tally.reply)
  change _ = _ ∧ _ = _ at hb
  rw [Cfg.workTapeSymbols, hb.2, hb.1, tapeOfList_zero]
  cases h : tally.passes <;> simp [LayerTallyComparison.reply, encLayerWeightReply, h]

open MultiTapeTM in
/-- The entry configuration expected after the six request-dependent writes.
The auxiliary stack and output tape are empty at this boundary. -/
private def LayerSweepRequest.initialCfg {core capacity : ℕ} {S : Type}
    (r : LayerSweepRequest) (layout : ReplayVisitLayout core) :
    AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input :=
  appendLayerTallyTape
    (initialNativeLayerScan layout r.limit r.level r.target r.seed)
    (r.entryWord .expectedTally)

open MultiTapeTM in
/-- The native entry queries compute exactly the words on the six initialized tapes. -/
private theorem LayerSweepRequest.initialCfg_words
    {core capacity : ℕ} {S : Type} (r : LayerSweepRequest) (layout : ReplayVisitLayout core) :
    let cfg := r.initialCfg (input := input) (capacity := capacity) (S := S) layout
    let destination (slot : Fin 6) :=
      layerSweepEntryCopy (core + 2) capacity (layerSweepEntryRegister layout slot) 0
    ∀ slot, cfg.tapes.workTapes (destination slot) =
      tapeOfList (r.entryWord (layerSweepEntryWord slot)) := by
  intro cfg destination slot
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := (layerReplayTapes core capacity).trans lift
  let c := initialReplayCfg (input := input) (S := S) layout r.limit r.seed
  let scan := initialNativeLayerScan (input := input) (capacity := capacity) (S := S)
    layout r.limit r.level r.target r.seed
  let base := core + 2
  let cursor := layerFrameLayout base capacity 1
  let guard := layerRegisterStoreLayout base capacity (layerScanFlag (core := core)).castSucc 0
  let words (i : Fin m) :=
    if i = cursor then r.entryWord .cursor else if i = guard then r.entryWord .guard else []
  have hguard : guard ≠ cursor := by
    intro he
    have hv := congrArg Fin.val he
    change core = core + 2 at hv
    omega
  have hcore (i : Fin core) : cfg.tapes.workTapes (keep i) = c.tapes.workTapes i :=
    (embed_workTapes_embed lift scan.tapes _ _ _).trans
      (embed_workTapes_embed (layerReplayTapes core capacity) c.tapes _ _ _)
  have hextra {i : Fin m} (hi : core ≤ i.val) :
      cfg.tapes.workTapes (lift i) = tapeOfList (words i) := by
    have ho : i ∉ Set.range (layerReplayTapes core capacity) := by
      rintro ⟨j, rfl⟩
      exact (Nat.not_le_of_lt j.isLt) hi
    exact (embed_workTapes_embed lift scan.tapes _ _ _).trans
      (embed_workTapes_of_notMem_range _ _ _ _ ho)
  have hb := initialReplayCfg_ready (input := input) (S := S) layout r.limit r.seed
  fin_cases slot
  · change cfg.tapes.workTapes (keep layout.gate.frame) = tapeOfList (r.entryWord .mark)
    refine (hcore _).trans ?_
    simp [c, initialReplayCfg, LayerSweepRequest.entryWord]
  · change cfg.tapes.workTapes (keep layout.gate.guess) = tapeOfList (r.entryWord .mark)
    refine (hcore _).trans ?_
    simp [c, initialReplayCfg, LayerSweepRequest.entryWord]
  · exact (hcore _).trans hb.weight_word
  · change cfg.tapes.workTapes (lift guard) = tapeOfList (r.entryWord .guard)
    rw [hextra (show core ≤ guard.val from le_rfl)]
    simp only [words, ite_eq_right hguard, ite_true]
  · exact embed_workTapes_of_notMem_range _ _ _ _ (layerAppend_last_notMem m)
  · change cfg.tapes.workTapes (lift cursor) = tapeOfList (r.entryWord .cursor)
    rw [hextra (show core ≤ cursor.val by change core ≤ core + 2; omega)]
    simp [words]

private theorem layerSweepEntry_destination_injective {core capacity : ℕ}
    (layout : ReplayVisitLayout core) :
    Function.Injective (layerSweepEntryDestination layout capacity) := by
  let indices := [layout.gate.frame.val, layout.gate.guess.val, layout.weight.val,
    core, core + 2 + 4 + capacity, core + 2]
  have hn := layout.registers_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨hf, hg, _⟩ := hn
  have hfg : layout.gate.frame.val ≠ layout.gate.guess.val := fun h => hf (Or.inl (Fin.ext h))
  have hfw : layout.gate.frame.val ≠ layout.weight.val :=
    fun h => hf (Or.inr (Or.inr (Fin.ext h)))
  have hgw : layout.gate.guess.val ≠ layout.weight.val := fun h => hg (Or.inr (Fin.ext h))
  have hfLt := layout.gate.frame.isLt
  have hgLt := layout.gate.guess.isLt
  have hwLt := layout.weight.isLt
  have hd : indices.Nodup := by
    simp [indices, List.nodup_cons]
    omega
  have hget (slot : Fin 6) :
      (layerSweepEntryCopy (core + 2) capacity (layerSweepEntryRegister layout slot) 0).val =
        indices[slot.val]'slot.isLt := by
    fin_cases slot <;> rfl
  intro i j he
  exact Fin.ext (hd.getElem_inj_iff.mp
    ((hget i).symm.trans ((congrArg Fin.val he).trans (hget j))))

private theorem layerSweepEntry_keepsRequest {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (slot : Fin 6) (hslot : slot ≠ 5) :
    layerSweepEntryDestination layout capacity slot ≠
      layerAppendEmbedding (core + 2 + 4 + capacity) (layerFrameLayout (core + 2) capacity 1) :=
  fun he => hslot (layerSweepEntry_destination_injective layout he)

private theorem layerSweepEntry_outsideBank {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (tape : Fin (core + 2 + 4 + capacity + 1))
    (hlo : core + 2 < tape.val) (hhi : tape.val < core + 2 + 4 + capacity) :
    tape ∉ Set.range (layerSweepEntryDestination layout capacity) := by
  rintro ⟨slot, he⟩
  have hv := congrArg Fin.val he
  fin_cases slot
  · change layout.gate.frame.val = tape.val at hv
    have := layout.gate.frame.isLt
    omega
  · change layout.gate.guess.val = tape.val at hv
    have := layout.gate.guess.isLt
    omega
  · change layout.weight.val = tape.val at hv
    have := layout.weight.isLt
    omega
  · change core = tape.val at hv
    omega
  · change core + 2 + 4 + capacity = tape.val at hv
    omega
  · change core + 2 = tape.val at hv
    omega

open MultiTapeTM in
/-- The configuration after a prefix of the entry writes. Unwritten destinations still
hold their incoming words. Scratch tapes and heads already have their entry origins. -/
private noncomputable def LayerSweepRequest.loadingCfg
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core)
    (incoming : Fin 6 → List Bool) (written : ℕ) :
    AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool Unit input := by
  classical
  let ready := r.initialCfg (input := input) (capacity := capacity) (S := Unit) layout
  let words (tape : Fin (core + 2 + 4 + capacity + 1)) :=
    if h : ∃ slot, layerSweepEntryDestination layout capacity slot = tape ∧ written ≤ slot.val
    then tapeOfList (incoming h.choose) else ready.tapes.workTapes tape
  exact { ready with tapes := { ready.tapes with workTapes := words } }

open MultiTapeTM in
private theorem LayerSweepRequest.loadingCfg_pending
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core)
    (incoming : Fin 6 → List Bool) {written : ℕ} (slot : Fin 6) (h : written ≤ slot.val) :
    (r.loadingCfg (input := input) layout incoming written).tapes.workTapes
      (layerSweepEntryDestination layout capacity slot) = tapeOfList (incoming slot) := by
  classical
  let dest := layerSweepEntryDestination layout capacity
  have hex : ∃ j, dest j = dest slot ∧ written ≤ j.val := ⟨slot, rfl, h⟩
  change (if hx : ∃ j, dest j = dest slot ∧ written ≤ j.val
    then tapeOfList (incoming hx.choose) else _) = _
  rw [dite_eq_left hex]
  exact congrArg (fun i => tapeOfList (incoming i))
    (layerSweepEntry_destination_injective layout hex.choose_spec.1)

open MultiTapeTM in
private theorem LayerSweepRequest.loadingCfg_preserves
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core)
    (incoming : Fin 6 → List Bool) (written : ℕ)
    (tape : Fin (core + 2 + 4 + capacity + 1))
    (ht : tape ∉ Set.range (layerSweepEntryDestination layout capacity)) :
    (r.loadingCfg (input := input) layout incoming written).tapes.workTapes tape =
      (r.initialCfg (input := input) (S := Unit) layout).tapes.workTapes tape := by
  classical
  change (if h : ∃ j, layerSweepEntryDestination layout capacity j = tape ∧ written ≤ j.val
    then _ else _) = _
  exact dite_eq_right (fun ⟨j, he, _⟩ => ht ⟨j, he⟩)

open MultiTapeTM in
/-- Before the first write, the caller's six words and the fixed tape layout determine
the entire configuration. The request parameters enter the machine only as tape data. -/
private theorem LayerSweepRequest.loadingCfg_entry_eq {core capacity : ℕ}
    (r s : LayerSweepRequest) (layout : ReplayVisitLayout core) (incoming : Fin 6 → List Bool) :
    r.loadingCfg (input := input) (capacity := capacity) layout incoming 0 =
      s.loadingCfg layout incoming 0 := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  let frame := layerFrameLayout (core + 2) capacity
  let guard := layerRegisterStoreLayout (core + 2) capacity
    (layerScanFlag (core := core)).castSucc 0
  let dest := layerSweepEntryDestination layout capacity
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun tape => ?_) rfl rfl) rfl
  by_cases ht : tape ∈ Set.range dest
  · obtain ⟨slot, rfl⟩ := ht
    exact (r.loadingCfg_pending layout incoming slot (Nat.zero_le _)).trans
      (s.loadingCfg_pending layout incoming slot (Nat.zero_le _)).symm
  rw [r.loadingCfg_preserves layout incoming 0 tape ht,
    s.loadingCfg_preserves layout incoming 0 tape ht]
  cases tape using Fin.lastCases with
  | last => exact (ht ⟨4, rfl⟩).elim
  | cast j =>
    change (r.initialCfg layout).tapes.workTapes (lift j) =
      (s.initialCfg layout).tapes.workTapes (lift j)
    have hLift (q : LayerSweepRequest) :
        (q.initialCfg (input := input) (capacity := capacity) (S := Unit) layout).tapes.workTapes
          (lift j) =
        (initialNativeLayerScan (input := input) (capacity := capacity) (S := Unit) layout
          q.limit q.level q.target q.seed).tapes.workTapes j :=
      embed_workTapes_embed lift _ _ _ _
    rw [hLift r, hLift s]
    by_cases hj : j ∈ Set.range keep
    · obtain ⟨i, rfl⟩ := hj
      have hf : i ≠ layout.gate.frame := fun h => ht ⟨0, congrArg (lift ∘ keep) h.symm⟩
      have hg : i ≠ layout.gate.guess := fun h => ht ⟨1, congrArg (lift ∘ keep) h.symm⟩
      have hw : i ≠ layout.weight := fun h => ht ⟨2, congrArg (lift ∘ keep) h.symm⟩
      change (embed keep _ _ _).workTapes (keep i) = (embed keep _ _ _).workTapes (keep i)
      rw [embed_workTapes_embed, embed_workTapes_embed]
      simp only [initialReplayCfg, hf, hg, hw, or_self, ite_false]
    · have hc : j ≠ frame 1 := fun h => ht ⟨5, congrArg lift h.symm⟩
      have hg : j ≠ guard := fun h => ht ⟨3, congrArg lift h.symm⟩
      change (embed keep _ _ _).workTapes j = (embed keep _ _ _).workTapes j
      rw [embed_workTapes_of_notMem_range _ _ _ _ hj, embed_workTapes_of_notMem_range _ _ _ _ hj]
      change j ≠ layerFrameLayout (core + 2) capacity 1 at hc
      change j ≠ (layerRegisterStoreLayout (core + 2) capacity
        (layerScanFlag (core := core)).castSucc) 0 at hg
      simp only [ite_eq_right hc, ite_eq_right hg]

/-- The caller supplies the words on the reusable registers. The other tapes and
head positions are fixed by the entry layout. -/
private noncomputable def layerSweepLoadEntry {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (incoming : Fin 6 → List Bool) :
    AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool Unit input :=
  (⟨0, 0, 0, [], 0, 0⟩ : LayerSweepRequest).loadingCfg layout incoming 0

open MultiTapeTM in
private theorem LayerSweepRequest.loadingCfg_step
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core)
    (incoming : Fin 6 → List Bool) (slot : Fin 6) :
    let dest := layerSweepEntryDestination layout capacity
    let prev := r.loadingCfg (input := input) layout incoming slot.val
    let next := r.loadingCfg (input := input) layout incoming (slot.val + 1)
    next.tapes.workTapes = Function.update prev.tapes.workTapes (dest slot)
      (tapeOfList (r.entryWord (layerSweepEntryWord slot))) := by
  classical
  intro dest prev next
  funext tape
  let lookup (n : ℕ) := ∃ j, dest j = tape ∧ n ≤ j.val
  let ready := r.initialCfg (input := input) (capacity := capacity) (S := Unit) layout
  have hnext : next.tapes.workTapes tape =
      if h : lookup (slot.val + 1) then tapeOfList (incoming h.choose)
      else ready.tapes.workTapes tape := rfl
  have hprev : prev.tapes.workTapes tape =
      if h : lookup slot.val then tapeOfList (incoming h.choose)
      else ready.tapes.workTapes tape := rfl
  rw [hnext]
  by_cases hTape : tape = dest slot
  · have hnone : ¬ lookup (slot.val + 1) := by
      rintro ⟨j, he, hj⟩
      have heq := layerSweepEntry_destination_injective layout (he.trans hTape)
      exact (Nat.not_succ_le_self _) (heq ▸ hj)
    rw [dite_eq_right hnone, hTape, Function.update_self]
    exact r.initialCfg_words layout slot
  · rw [Function.update_of_ne hTape, hprev]
    by_cases hn : lookup (slot.val + 1)
    · have ho : lookup slot.val :=
        ⟨hn.choose, hn.choose_spec.1, Nat.le_of_succ_le hn.choose_spec.2⟩
      rw [dite_eq_left hn, dite_eq_left ho]
      exact congrArg (fun j => tapeOfList (incoming j))
        (layerSweepEntry_destination_injective layout
          (hn.choose_spec.1.trans ho.choose_spec.1.symm))
    · have ho : ¬ lookup slot.val := by
        rintro ⟨j, he, hj⟩
        have hne : j.val ≠ slot.val := fun hv => hTape (he.symm.trans (congrArg dest (Fin.ext hv)))
        exact hn ⟨j, he, by omega⟩
      rw [dite_eq_right hn, dite_eq_right ho]

open MultiTapeTM in
private theorem LayerSweepRequest.loadingCfg_done
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core)
    (incoming : Fin 6 → List Bool) :
    r.loadingCfg (input := input) (capacity := capacity) layout incoming 6 =
      r.initialCfg (S := Unit) layout := by
  classical
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun tape => ?_) rfl rfl) rfl
  change (if h : ∃ j, layerSweepEntryDestination layout capacity j = tape ∧ 6 ≤ j.val
    then _ else _) = _
  exact dite_eq_right (fun ⟨j, _, hj⟩ => (Nat.not_le_of_lt j.isLt) hj)

open MultiTapeTM in
/-- Execute finitely many counting AuxPDA phases in increasing index order. -/
private noncomputable def sequenceAuxPhases {m : ℕ} :
    (n : ℕ) → (Fin n → Σ Q : Type, CountingAuxPDA m Bool Bool Q) →
      Σ Q : Type, CountingAuxPDA m Bool Bool Q
  | 0, _ => ⟨Unit, ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (nop m Bool))⟩
  | n + 1, phase =>
    let prefixPhase := sequenceAuxPhases n (fun i => phase i.castSucc)
    let lastPhase := phase (Fin.last n)
    ⟨_, prefixPhase.2.seq lastPhase.2⟩

private theorem sequenceAuxPhases_finite {m n : ℕ}
    (phase : Fin n → Σ Q : Type, CountingAuxPDA m Bool Bool Q)
    (hphase : ∀ slot, Finite (phase slot).1) : Finite (sequenceAuxPhases n phase).1 := by
  induction n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n ih =>
    let F := sequenceAuxPhases n (fun i => phase i.castSucc)
    let _ : Finite F.1 := ih _ (fun i => hphase i.castSucc)
    let _ : Finite (phase (Fin.last n)).1 := hphase _
    change Finite (F.1 ⊕ (phase (Fin.last n)).1)
    infer_instance

open MultiTapeTM in
/-- Fixed deterministic phases preserve their entry data at each handoff. Their clocks
add, and a common bound on work heads in each phase also bounds the sequence. -/
private theorem sequenceAuxPhases_correct {m n : ℕ}
    (phase : Fin n → Σ Q : Type, CountingAuxPDA m Bool Bool Q)
    (cfg : Fin (n + 1) → AuxPDA.Cfg m Bool Bool Unit input) (clock radius : ℕ)
    (hstart : ∀ j i, |(cfg j).tapes.workTapePos i| ≤ (radius : ℤ))
    (hdet : ∀ j (c : AuxPDA.Cfg m Bool Bool (phase j).1 input),
      ((phase j).2.actions c).length ≤ 1)
    (hclock : ∀ j, (phase j).2.HaltsWithin clock (Sequential.start (phase j).2 (cfg j.castSucc)))
    (htrace : ∀ j, ∃ trace, (phase j).2.runBranch (Sequential.start (phase j).2 (cfg j.castSucc))
      trace = some ⟨(cfg j.succ).tapes.withState none, (cfg j.succ).stack⟩)
    (hprefix : ∀ j trace c,
      (phase j).2.runBranch (Sequential.start (phase j).2 (cfg j.castSucc)) trace = some c →
      ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let chain := sequenceAuxPhases n phase
    let entry := Sequential.start chain.2 (cfg 0)
    (∀ c : AuxPDA.Cfg m Bool Bool chain.1 input, (chain.2.actions c).length ≤ 1) ∧
      chain.2.HaltsWithin (n * clock + 1) entry ∧
      (∃ trace, chain.2.runBranch entry trace =
        some ⟨(cfg (Fin.last n)).tapes.withState none, (cfg (Fin.last n)).stack⟩) ∧
      ∀ trace c, chain.2.runBranch entry trace = some c →
        ∀ i, |c.tapes.workTapePos i| ≤ ((radius + 1 : ℕ) : ℤ) := by
  induction n with
  | zero =>
    simp only [sequenceAuxPhases]
    let idle := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic (nop m Bool))
    have hIdle := layerContinuationCase_rejected idle (cfg 0)
    change idle.HaltsWithin 1 (Sequential.start idle (cfg 0)) ∧ _ at hIdle
    obtain ⟨ht, trace, hr, _⟩ := hIdle
    have hd := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool) (nop m Bool)
    refine ⟨hd, by simpa only [Nat.zero_mul, Nat.zero_add] using ht, ⟨trace, hr⟩, ?_⟩
    intro other out ho i
    exact abs_workTapePos_le_of_length_le ho (hstart 0) (ht.length_le ho) i
  | succ n ih =>
    simp only [sequenceAuxPhases]
    let past (j : Fin n) := phase j.castSucc
    let data (j : Fin (n + 1)) := cfg j.castSucc
    let first := sequenceAuxPhases n past
    let last := phase (Fin.last n)
    let mid : AuxPDA.Cfg m Bool Bool first.1 input :=
      ⟨(data (Fin.last n)).tapes.withState none, (data (Fin.last n)).stack⟩
    have hclock' (j : Fin n) :
        (past j).2.HaltsWithin clock (Sequential.start (past j).2 (data j.castSucc)) :=
      hclock j.castSucc
    have htrace' (j : Fin n) :
        ∃ trace, (past j).2.runBranch (Sequential.start (past j).2 (data j.castSucc)) trace =
          some ⟨(data j.succ).tapes.withState none, (data j.succ).stack⟩ :=
      htrace j.castSucc
    obtain ⟨hd, ht, ⟨before, hr⟩, hp⟩ := ih past data
      (fun j => hstart j.castSucc) (fun j => hdet j.castSucc) hclock' htrace'
      (fun j => hprefix j.castSucc)
    change first.2.runBranch (Sequential.start first.2 (cfg 0)) before = some mid at hr
    have hmid : mid.Halted := rfl
    have hlastClock : last.2.HaltsWithin clock (Sequential.start last.2 mid) :=
      hclock (Fin.last n)
    obtain ⟨after, ha⟩ := htrace (Fin.last n)
    let final : AuxPDA.Cfg m Bool Bool last.1 input :=
      ⟨(cfg (Fin.last (n + 1))).tapes.withState none, (cfg (Fin.last (n + 1))).stack⟩
    change last.2.runBranch (Sequential.start last.2 mid) after = some final at ha
    have hentry : Sequential.start (first.2.seq last.2) (cfg 0) =
        Sequential.left last.2 (Sequential.start first.2 (cfg 0)) := by
      refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
      exact congrArg some (seq_q₀ first.2 last.2)
    have hfinish : Sequential.right (First := first.1) final =
        ⟨(cfg (Fin.last (n + 1))).tapes.withState none, (cfg (Fin.last (n + 1))).stack⟩ := rfl
    have hdone (indices out) (hu : first.2.runBranch (Sequential.start first.2 (cfg 0))
        indices = some out) (hf : out.Halted) : out = mid := by
      have he := runBranch_unique_of_actions_length_le_one first.2 hd hu hr hf hmid
      rw [he] at hu
      exact Option.some.inj (hu.symm.trans hr)
    change (∀ c, ((first.2.seq last.2).actions c).length ≤ 1) ∧ _
    refine ⟨seq_actions_length_le_one first.2 last.2 hd (hdet (Fin.last n)), ?_, ?_, ?_⟩
    · rw [hentry, Nat.succ_mul, Nat.add_right_comm _ clock 1]
      exact Sequential.haltsWithin_left first.2 last.2 ht
        (fun trace out hu hf => (hdone trace out hu hf).symm ▸ hlastClock)
    · rw [hentry]
      exact ⟨before ++ after, hfinish ▸ Sequential.runBranch_append first.2 last.2 hr hmid ha⟩
    · intro trace c hc
      rw [hentry] at hc
      exact Sequential.runBranch_workTapePos first.2 last.2 (Sequential.start first.2 (cfg 0))
        (fun heads => ∀ i, |heads i| ≤ ((radius + 1 : ℕ) : ℤ))
        (fun indices out ho => hp indices out ho)
        (fun indices out hu hf after done hd' i => by
          obtain rfl := hdone indices out hu hf
          exact (hprefix (Fin.last n) after done hd' i).trans
            (Int.ofNat_le.mpr (Nat.le_succ _))) hc

open MultiTapeTM in
private theorem LayerSweepRequest.initialCfg_targetHead
    {core capacity : ℕ} (r : LayerSweepRequest) (layout : ReplayVisitLayout core) (slot : Fin 6) :
    (r.initialCfg (input := input) (S := Unit) layout).tapes.workTapePos
      (layerSweepEntryDestination layout capacity slot) = 0 := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  let c := initialReplayCfg (input := input) (S := Unit) layout r.limit r.seed
  let scan := initialNativeLayerScan (input := input) (capacity := capacity) (S := Unit)
    layout r.limit r.level r.target r.seed
  let out := r.initialCfg (input := input) (capacity := capacity) (S := Unit) layout
  let fr := layerFrameLayout (core + 2) capacity
  let guard := layerRegisterStoreLayout (core + 2) capacity layerScanFlag.castSucc 0
  have hb := initialReplayCfg_ready (input := input) (S := Unit) layout r.limit r.seed
  have hcore (i : Fin core) : out.tapes.workTapePos (lift (keep i)) = c.tapes.workTapePos i :=
    (embed_workTapePos_embed lift scan.tapes _ _ _).trans
      (embed_workTapePos_embed keep c.tapes _ _ _)
  have houter (i : Fin m) (hi : core ≤ i.val) : out.tapes.workTapePos (lift i) =
      if i = fr 0 then 1 else 0 := by
    have hs : i ∉ Set.range keep := by
      rintro ⟨j, rfl⟩
      exact (Nat.not_le_of_lt j.isLt) hi
    exact (embed_workTapePos_embed lift scan.tapes _ _ _).trans
      (embed_workTapePos_of_notMem_range _ _ _ _ hs)
  fin_cases slot
  · exact (hcore _).trans hb.frame_pos
  · exact (hcore _).trans hb.guess_pos
  · exact (hcore _).trans hb.weight_pos
  · have hs : guard ≠ fr 0 := by
      intro he
      have hv := congrArg Fin.val he
      change core = core + 2 + 2 at hv
      omega
    exact (houter guard le_rfl).trans (ite_eq_right hs)
  · exact (appendLayerTallyTape_last scan (r.entryWord .expectedTally)).2
  · exact (houter (fr 1) (by change core ≤ core + 2; omega)).trans
      (ite_eq_right (fr.injective.ne (by decide : (1 : Fin 3) ≠ 0)))

open MultiTapeTM in
private structure LayerSweepEntryQuery (capacity : ℕ) where
  work : ℕ
  Control : Type
  machine : MultiTapeTM (work + 1) Bool Control
  fits : work ≤ capacity
  finite : Finite Control

open MultiTapeTM in
/-- Synthesize the six deterministic entry queries with one polynomial clock and common
logarithmic input, output, and work-space bounds. -/
private theorem exists_layerSweepEntryQueries {A : Type} (encA : A ↪ List Bool) (factor : ℕ) :
    ∃ (capacity : ℕ) (query : Fin 6 → LayerSweepEntryQuery capacity)
      (clock : ℕ → ℕ) (spaceFactor outputFactor : ℕ),
      Cslib.PolynomiallyBounded clock ∧
      ∀ (r : LayerSweepRequest) a,
        (encLayerSweepRequest r).length ≤ factor * ((encA a).length.log2 + 1) →
        ∀ slot : Fin 6,
          ReplayBufferedQuery (query slot).machine (encA a) (encLayerSweepRequest r)
            (r.entryWord (layerSweepEntryWord slot)) (clock (encA a).length)
            (spaceFactor * ((encA a).length.log2 + 1)) ∧
          (r.entryWord (layerSweepEntryWord slot)).length ≤
            outputFactor * ((encA a).length.log2 + 1) := by
  have h (slot : Fin 6) := exists_layerSweepEntryQuery encA (layerSweepEntryWord slot) factor
  choose work Q finite tm B degree W O run using h
  have hle (f : Fin 6 → ℕ) (slot : Fin 6) : f slot ≤ ∑ i, f i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (Finset.mem_univ slot)
  let capacity := ∑ slot, work slot
  let query (slot : Fin 6) : LayerSweepEntryQuery capacity :=
    ⟨work slot, Q slot, tm slot, hle work slot, finite slot⟩
  let B' := ∑ slot, B slot
  let degree' := ∑ slot, degree slot
  let clock (n : ℕ) := B' * (n + 1) ^ degree'
  let spaceFactor := ∑ slot, W slot
  let outputFactor := ∑ slot, O slot
  have hclock : Cslib.PolynomiallyBounded clock :=
    (Cslib.PolynomiallyBounded.const B').mul
      ((Cslib.PolynomiallyBounded.id.add (Cslib.PolynomiallyBounded.const 1)).pow degree')
  refine ⟨capacity, query, clock, spaceFactor, outputFactor, hclock, ?_⟩
  intro r a hr slot
  obtain ⟨hc, ho⟩ := run slot r a hr
  refine ⟨hc.mono ?_ (Nat.mul_le_mul_right _ (hle W slot)),
    ho.trans (Nat.mul_le_mul_right _ (hle O slot))⟩
  exact Nat.mul_le_mul (hle B slot)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (hle degree slot))

open MultiTapeTM in
/-- Write the marks, replay weight, guard, expected tally, and final cursor from the
same stored layer request, in that order. -/
private noncomputable def loadNativeLayerSweep {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (query : Fin 6 → LayerSweepEntryQuery capacity) :=
  sequenceAuxPhases 6 fun slot =>
    ⟨_, writeLayerSweepEntry layout slot (query slot).machine (query slot).fits⟩

open MultiTapeTM in
private theorem loadNativeLayerSweep_finite {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (query : Fin 6 → LayerSweepEntryQuery capacity) :
    Finite (loadNativeLayerSweep layout query).1 := by
  apply sequenceAuxPhases_finite
  intro slot
  let _ : Finite (query slot).Control := (query slot).finite
  change Finite (layerMachineState
    (writeLayerSweepEntry layout slot (query slot).machine (query slot).fits))
  dsimp only [writeLayerSweepEntry, updateFramedReplayRegister, frameReplayQuery, layerMachineState]
  infer_instance

open MultiTapeTM in
/-- Starting on normalized scratch tapes, all six writes have one complete trace to
the canonical sweep entry. The query reads the same request through the last write. -/
private theorem loadNativeLayerSweep_correct {core capacity : ℕ}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core) (target : LayerGate D level)
    (query : Fin 6 → LayerSweepEntryQuery capacity)
    (seed : List Bool) (expectedCount expectedTotal : ℕ)
    (incoming : Fin 6 → List Bool) (clock space width radius : ℕ) :
    let m := core + 2 + 4 + capacity
    let request : LayerSweepRequest :=
      ⟨N, level, target.val.val, seed, expectedCount, expectedTotal⟩
    let prepared := request.initialCfg (input := input) (capacity := capacity) (S := Unit) layout
    incoming 5 = encLayerSweepRequest request →
    (encLayerSweepRequest request).length ≤ width →
    (∀ slot, (incoming slot).length ≤ width) →
    (∀ slot, (request.entryWord (layerSweepEntryWord slot)).length ≤ width) →
    (∀ i, |prepared.tapes.workTapePos i| ≤ (radius : ℤ)) →
    (∀ slot, ReplayBufferedQuery (query slot).machine input (encLayerSweepRequest request)
      (request.entryWord (layerSweepEntryWord slot)) clock space) →
    let loader := loadNativeLayerSweep layout query
    let entry := Sequential.start loader.2 (request.loadingCfg layout incoming 0)
    (∀ c : AuxPDA.Cfg (m + 1) Bool Bool loader.1 input, (loader.2.actions c).length ≤ 1) ∧
      loader.2.HaltsWithin (6 * (clock + layerQueryPadding width) + 1) entry ∧
      (∃ trace, loader.2.runBranch entry trace =
        some ⟨prepared.tapes.withState none, prepared.stack⟩) ∧
      ∀ trace c, loader.2.runBranch entry trace = some c →
        ∀ i, |c.tapes.workTapePos i| ≤
          ((radius + space + (m + 1) + layerQueryPadding width + 1 : ℕ) : ℤ) := by
  intro m request prepared hreq hw hold hanswer hpos hquery loader entry
  let lift := layerAppendEmbedding m
  let fr := layerFrameLayout (core + 2) capacity
  let baseCfg := initialNativeLayerScan (input := input) (capacity := capacity) (S := Unit)
    layout N level target.val.val seed
  let cfg (i : Fin 7) := request.loadingCfg (input := input) (capacity := capacity)
    layout incoming i.val
  let data (slot : Fin 6) := cfg slot.castSucc
  let writer (slot : Fin 6) :=
    writeLayerSweepEntry layout slot (query slot).machine (query slot).fits
  let radius' := radius + space + (m + 1) + layerQueryPadding width
  have hbase := (initialNativeLayerScan_ready (input := input) (capacity := capacity) (S := Unit)
    layout target seed 0).tapes
  have hwork (slot : Fin 6) (i : Fin m) (hi : core + 2 < i.val) :
      (data slot).tapes.workTapes (lift i) = baseCfg.tapes.workTapes i := by
    have he := request.loadingCfg_preserves (input := input) layout incoming slot.val (lift i)
      (layerSweepEntry_outsideBank layout (lift i) hi i.isLt)
    exact he.trans (embed_workTapes_embed lift baseCfg.tapes _ _ _)
  have hheads (slot : Fin 6) (i : Fin m) :
      (data slot).tapes.workTapePos (lift i) = baseCfg.tapes.workTapePos i := by
    change (embed lift baseCfg.tapes (fun _ => tapeOfList (request.entryWord .expectedTally))
      (fun _ => 0)).workTapePos (lift i) = _
    exact embed_workTapePos_embed lift baseCfg.tapes _ _ i
  have hframe (slot : Fin 6) (i : Fin 3) :
      (data slot).tapes.workTapes (lift (fr i)) =
        (fun z => tapeOfList (![[], encLayerSweepRequest request, []] i)
          (z - (![1, 0, 0] i : ℤ))) ∧
        (data slot).tapes.workTapePos (lift (fr i)) = ![1, 0, 0] i := by
    refine ⟨?_, (hheads slot (fr i)).trans (hbase.framing i).2⟩
    fin_cases i
    · exact (hwork slot (fr 0) (by change core + 2 < core + 2 + 2; omega)).trans
        (hbase.framing 0).1
    · have ho := request.loadingCfg_pending (input := input) (capacity := capacity)
        layout incoming (written := slot.val) (5 : Fin 6) (Nat.le_of_lt_succ slot.isLt)
      rw [hreq] at ho
      change (data slot).tapes.workTapes (lift (fr 1)) =
        tapeOfList (encLayerSweepRequest request) at ho
      change (data slot).tapes.workTapes (lift (fr 1)) = fun z =>
        tapeOfList (encLayerSweepRequest request) (z - 0)
      simpa only [sub_zero] using ho
    · exact (hwork slot (fr 2) (by change core + 2 < core + 2 + 1; omega)).trans
        (hbase.framing 2).1
  have hbank (slot : Fin 6) (i : Fin ((query slot).work + 1)) :
      let tape := layerComparisonQuery (core + 2) capacity (query slot).work (query slot).fits
        i.castSucc
      (data slot).tapes.workTapes tape = (fun _ => none) ∧
        (data slot).tapes.workTapePos tape = 0 := by
    intro tape
    let small := layerQueryLayout (core + 2) capacity (query slot).work (query slot).fits
      i.castSucc
    have hsmall : core + 2 < small.val :=
      Nat.lt_of_lt_of_le (by omega) (layerQueryLayout_val_ge (core + 2) capacity
        (query slot).work (query slot).fits i)
    exact ⟨(hwork slot small hsmall).trans (hbase.query_bank (query slot).fits i).1,
      (hheads slot small).trans (hbase.query_bank (query slot).fits i).2⟩
  have hresults (slot : Fin 6) :
      let machine := writer slot
      let writerStart := Sequential.start machine (data slot)
      let writerFinish := ⟨(cfg slot.succ).tapes.withState none, (cfg slot.succ).stack⟩
      machine.HaltsWithin (clock + layerQueryPadding width) writerStart ∧
        (∃ trace, machine.runBranch writerStart trace = some writerFinish) ∧
        ∀ trace out, machine.runBranch writerStart trace = some out → ∀ i,
          |out.tapes.workTapePos i| ≤ (radius' : ℤ) := by
    intro machine writerStart writerFinish
    have oldWord := request.loadingCfg_pending (input := input) (capacity := capacity)
      layout incoming slot le_rfl
    have hzero := request.initialCfg_targetHead (input := input) (capacity := capacity) layout slot
    obtain ⟨ht, ⟨trace, hr, _⟩, hp⟩ := writeLayerSweepEntry_runBranch layout slot
      (query slot).machine (query slot).fits request (incoming slot) clock space width
      (hquery slot) hw (hold slot) (hanswer slot) (data slot) rfl rfl (hframe slot) (hbank slot)
      oldWord hzero
    have hdata := request.loadingCfg_step (input := input) (capacity := capacity)
      layout incoming slot
    refine ⟨ht, ⟨trace, ?_⟩, ?_⟩
    · let written : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState machine) input :=
        ⟨({ (data slot).tapes with
          workTapes := Function.update (data slot).tapes.workTapes
            (layerSweepEntryDestination layout capacity slot)
            (tapeOfList (request.entryWord (layerSweepEntryWord slot))) }).withState none,
          (data slot).stack⟩
      change machine.runBranch writerStart trace = some written at hr
      have he : written = writerFinish :=
        AuxPDA.Cfg.ext (Cfg.ext rfl rfl hdata.symm rfl rfl) rfl
      exact he ▸ hr
    · intro t c hc i
      exact (hp hpos t c hc i).trans (Int.ofNat_le.mpr
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le _ _) (radius + space)) _))
  let phase (slot : Fin 6) : Σ Q : Type, CountingAuxPDA (m + 1) Bool Bool Q :=
    ⟨_, writer slot⟩
  have hDet (slot : Fin 6) (out : AuxPDA.Cfg (m + 1) Bool Bool (phase slot).1 input) :
      ((phase slot).2.actions out).length ≤ 1 :=
    updateFramedReplayRegister_actions_length_le_one _ _ _ _ out
  have hStart (j : Fin 7) (i : Fin (m + 1)) :
      |(cfg j).tapes.workTapePos i| ≤ (radius' : ℤ) :=
    (hpos i).trans (Int.ofNat_le.mpr (by unfold radius'; omega))
  obtain ⟨hd, ht, ⟨trace, hr⟩, hp⟩ := sequenceAuxPhases_correct
    phase cfg (clock + layerQueryPadding width) radius' hStart hDet
    (fun slot => (hresults slot).1) (fun slot => (hresults slot).2.1)
    (fun slot => (hresults slot).2.2)
  refine ⟨hd, ht, ⟨trace, ?_⟩, hp⟩
  change loader.2.runBranch entry trace =
    some ⟨(request.loadingCfg layout incoming 6).tapes.withState none,
      (request.loadingCfg layout incoming 6).stack⟩ at hr
  rwa [request.loadingCfg_done] at hr

open MultiTapeTM in
/-- A stored layer request runs the deterministic loader before the sweep. Every complete
trace is the same loading trace followed by the exact corresponding sweep trace. -/
private theorem loadNativeLayerSweep_then {core capacity : ℕ} {Control : Type}
    {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
    (layout : ReplayVisitLayout core) (target : LayerGate D level)
    (query : Fin 6 → LayerSweepEntryQuery capacity)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1) Bool Bool Control)
    (seed : List Bool) (expectedCount expectedTotal : ℕ)
    (incoming : Fin 6 → List Bool) (clock space width radius sweepClock sweepRadius : ℕ) :
    let m := core + 2 + 4 + capacity
    let request : LayerSweepRequest :=
      ⟨N, level, target.val.val, seed, expectedCount, expectedTotal⟩
    let prepared := request.initialCfg (input := input) (capacity := capacity) (S := Unit) layout
    let sweepStart := Sequential.start sweep prepared
    incoming 5 = encLayerSweepRequest request →
    (encLayerSweepRequest request).length ≤ width →
    (∀ slot, (incoming slot).length ≤ width) →
    (∀ slot, (request.entryWord (layerSweepEntryWord slot)).length ≤ width) →
    (∀ i, |prepared.tapes.workTapePos i| ≤ (radius : ℤ)) →
    (∀ slot, ReplayBufferedQuery (query slot).machine input (encLayerSweepRequest request)
      (request.entryWord (layerSweepEntryWord slot)) clock space) →
    sweep.HaltsWithin sweepClock sweepStart →
    (∀ trace out, sweep.runBranch sweepStart trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (sweepRadius : ℤ)) →
    let loader := loadNativeLayerSweep layout query
    let call := loader.2.seq sweep
    let entry := Sequential.start call (layerSweepLoadEntry layout incoming)
    let callRadius := max (radius + space + (m + 1) + layerQueryPadding width + 1) sweepRadius
    call.HaltsWithin (6 * (clock + layerQueryPadding width) + 1 + sweepClock) entry ∧
      (∀ trace out, call.runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (callRadius : ℤ)) ∧
      ∃ prefixTrace, ∀ trace out, out.Halted → (call.runBranch entry trace = some out ↔
        ∃ suffix reply, trace = prefixTrace ++ suffix ∧
          sweep.runBranch sweepStart suffix = some reply ∧ reply.Halted ∧
          Sequential.right reply = out) := by
  intro m request prepared sweepStart hreq hw hold hanswer hpos hquery hsweep hprefix
    loader call entry callRadius
  let initial := request.loadingCfg (input := input) (capacity := capacity) layout incoming 0
  let loadStart := Sequential.start loader.2 initial
  let loaded : AuxPDA.Cfg (m + 1) Bool Bool loader.1 input :=
    ⟨prepared.tapes.withState none, prepared.stack⟩
  obtain ⟨hd, ht, ⟨prefixTrace, hr⟩, hp⟩ := loadNativeLayerSweep_correct layout target query
    seed expectedCount expectedTotal incoming clock space width radius
    hreq hw hold hanswer hpos hquery
  change loader.2.runBranch loadStart prefixTrace = some loaded at hr
  have hloaded : loaded.Halted := rfl
  have hboundary : layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming =
      initial :=
    LayerSweepRequest.loadingCfg_entry_eq _ request layout incoming
  have hentry : entry = Sequential.left sweep loadStart := by
    change Sequential.start call (layerSweepLoadEntry layout incoming) = _
    rw [hboundary]
    refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
    exact congrArg some (seq_q₀ loader.2 sweep)
  have hs : Sequential.start sweep loaded = sweepStart := rfl
  have hmid (trace out) (hu : loader.2.runBranch loadStart trace = some out)
      (hf : out.Halted) : out = loaded := by
    have he := runBranch_unique_of_actions_length_le_one loader.2 hd hu hr hf hloaded
    rw [he] at hu
    exact Option.some.inj (hu.symm.trans hr)
  refine ⟨?_, ?_, prefixTrace, ?_⟩
  · rw [hentry]
    apply Sequential.haltsWithin_left loader.2 sweep ht
    intro trace out hu hf
    rw [hmid trace out hu hf, hs]
    exact hsweep
  · intro trace out hu
    rw [hentry] at hu
    apply Sequential.runBranch_workTapePos loader.2 sweep loadStart
      (fun heads => ∀ i, |heads i| ≤ (callRadius : ℤ)) _ _ hu
    · intro js c hr i
      exact (hp js c hr i).trans (Int.ofNat_le.mpr (le_max_left _ _))
    · intro js c hc hh rest final hf i
      rw [hmid js c hc hh, hs] at hf
      exact (hprefix rest final hf i).trans (Int.ofNat_le.mpr (le_max_right _ _))
  · intro trace out hh
    let final : AuxPDA.Cfg (m + 1) Bool Bool Control input :=
      ⟨out.tapes.withState none, out.stack⟩
    have hfinal : Sequential.right (First := loader.1) final = out :=
      AuxPDA.Cfg.ext (Cfg.ext hh.symm rfl rfl rfl rfl) rfl
    constructor
    · intro hrun
      rw [hentry, ← hfinal] at hrun
      obtain ⟨suffix, heq, htail⟩ :=
        (Sequential.runBranch_eq_some_iff_after_deterministic_first loader.2 sweep hd
          hr hloaded final rfl trace).mp hrun
      exact ⟨suffix, final, heq, hs ▸ htail, rfl, hfinal⟩
    · rintro ⟨suffix, reply, rfl, htail, _, rfl⟩
      rw [hentry]
      exact Sequential.runBranch_append loader.2 sweep hr hloaded (hs.symm ▸ htail)

/-- The replay success tape is separate from the six words supplied by the caller. -/
private abbrev layerSweepStatusTape {core : ℕ} (layout : ReplayVisitLayout core)
    (capacity : ℕ) : Fin (core + 2 + 4 + capacity + 1) :=
  layerAppendEmbedding _ (layerReplayTapes core capacity layout.gate.status)

private theorem layerSweepEntryDestination_ne_status {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (slot : Fin 6) :
    layerSweepEntryDestination layout capacity slot ≠ layerSweepStatusTape layout capacity := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  have hcore (i : Fin core) (h : i ≠ layout.gate.status) :
      lift (keep i) ≠ layerSweepStatusTape layout capacity :=
    fun he => h (keep.injective (lift.injective he))
  have houter (i : Fin m) (h : core ≤ i.val) :
      lift i ≠ layerSweepStatusTape layout capacity := by
    intro he
    have hv := congrArg Fin.val (lift.injective he)
    exact (Nat.not_le_of_lt layout.gate.status.isLt) (h.trans_eq hv)
  have hn := layout.registers_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨hf, hg, hs, _⟩ := hn
  fin_cases slot
  · exact hcore _ (fun h => hf (Or.inr (Or.inl h)))
  · exact hcore _ (fun h => hg (Or.inl h))
  · exact hcore _ (Ne.symm hs)
  · exact houter _ le_rfl
  · exact fun he => layerAppend_last_notMem m ⟨keep layout.gate.status, he.symm⟩
  · exact houter _ (Nat.le_add_right _ _)

open MultiTapeTM in
private theorem layerSweepLoadEntry_status {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (words : Fin 6 → List Bool) :
    (layerSweepLoadEntry (input := input) layout words).tapes.workTapes
      (layerSweepStatusTape layout capacity) = tapeOfList (encBool true) ∧
    (layerSweepLoadEntry (input := input) layout words).tapes.workTapePos
      (layerSweepStatusTape layout capacity) = 0 := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  let status := layerSweepStatusTape layout capacity
  let request : LayerSweepRequest := ⟨0, 0, 0, [], 0, 0⟩
  let base := initialReplayCfg (input := input) (S := Unit) layout request.limit request.seed
  let scan := initialNativeLayerScan (input := input) (capacity := capacity) (S := Unit)
    layout request.limit request.level request.target request.seed
  constructor
  swap
  · change (appendLayerTallyTape scan (request.entryWord .expectedTally)).tapes.workTapePos
      (lift (keep layout.gate.status)) = 0
    have hkeep := (embed_workTapePos_embed lift scan.tapes
      (fun _ => tapeOfList (request.entryWord .expectedTally)) (fun _ => 0)
      (keep layout.gate.status)).trans
        (embed_workTapePos_embed keep base.tapes _ _ layout.gate.status)
    refine hkeep.trans ?_
    have hn := layout.scratch_separate layout.gate.status (by simp)
    simp [base, initialReplayCfg, hn]
  have hsep : status ∉ Set.range (layerSweepEntryDestination layout capacity) := by
    rintro ⟨slot, h⟩
    exact layerSweepEntryDestination_ne_status layout slot h
  change (request.loadingCfg layout words 0).tapes.workTapes status = _
  rw [request.loadingCfg_preserves layout words 0 status hsep]
  have he :
      (appendLayerTallyTape scan (request.entryWord .expectedTally)).tapes.workTapes status =
        base.tapes.workTapes layout.gate.status :=
    (embed_workTapes_embed lift scan.tapes _ _ _).trans
      (embed_workTapes_embed keep base.tapes _ _ _)
  change (appendLayerTallyTape scan (request.entryWord .expectedTally)).tapes.workTapes status = _
  rw [he]
  have hn := layout.registers_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨hf, hg, _, _⟩ := hn
  have hF : layout.gate.status ≠ layout.gate.frame := fun h => hf (Or.inr (Or.inl h.symm))
  have hG : layout.gate.status ≠ layout.gate.guess := fun h => hg (Or.inl h.symm)
  simp [base, initialReplayCfg, hF, hG]

open MultiTapeTM in
/-- View the returned workspace in the caller's control type, with the status tape set to
its entry word. The other tapes, all head positions, and the stack are read from the run. -/
private def layerSweepWorkspaceWithStatus {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input) :
    AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool Unit input :=
  ⟨{ cfg.tapes.withState none with
    workTapes := Function.update cfg.tapes.workTapes (layerSweepStatusTape layout capacity)
      (tapeOfList (encBool true)) }, cfg.stack⟩

open MultiTapeTM in
/-- Apart from the replay status tape, a completed layer scan has the shape of an entry
configuration. The six words may carry results from the previous scan. -/
private theorem NativeLayerScanData.reentry {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool S input}
    {r : LayerScanRegisters} {seed flag : List Bool}
    (ready : NativeLayerScanData (N := N) layout cfg r seed flag)
    (cover : ∀ i, i ∈ [layout.gate.frame, layout.gate.guess, layout.gate.status, layout.weight] ∨
      i ∈ layout.scratch)
    (reply : List Bool) (width : ℕ) (hsize : N.size ≤ width) (hflag : flag.length ≤ width)
    (hcursor : (encLayerScanRegisters r).length ≤ width) (hreply : reply.length ≤ width)
    (hsaved : ∃ total, nativeLayerHasWeight layout cfg seed total ∧
      (encReplayWeightState ⟨seed, total⟩).length ≤ width) :
    ∃ words : Fin 6 → List Bool, (∀ slot, (words slot).length ≤ width) ∧
      layerSweepWorkspaceWithStatus layout (appendLayerTallyTape cfg reply) =
        layerSweepLoadEntry layout words := by
  let m := core + 2 + 4 + capacity
  let lift := layerAppendEmbedding m
  let keep := layerReplayTapes core capacity
  let fr := layerFrameLayout (core + 2) capacity
  let guard := layerRegisterStoreLayout (core + 2) capacity
    (layerScanFlag (core := core)).castSucc 0
  let dest := layerSweepEntryDestination layout capacity
  let status := layerSweepStatusTape layout capacity
  obtain ⟨total, htotal, htotalWidth⟩ := hsaved
  obtain ⟨_, hready⟩ := ready.replay
  obtain ⟨frameWord, hframeWidth, hframeWord⟩ := ready.frame_word
  obtain ⟨guessWord, hguessWidth, hguessWord⟩ := hready.guess_word
  have hret (i : Fin core) (hi : i ≠ layout.gate.frame) :
      (maskIdleReplayFrame layout N
        ⟨viewCfg keep cfg.tapes, cfg.stack⟩).tapes.workTapes i =
        cfg.tapes.workTapes (keep i) :=
    Function.update_of_ne hi _ _
  have hguess := (hret layout.gate.guess (layout.retained_ne_frame (by simp))).symm.trans hguessWord
  let words : Fin 6 → List Bool :=
    ![frameWord, guessWord, encReplayWeightState ⟨seed, total⟩, flag, reply,
      encLayerScanRegisters r]
  let blank : LayerSweepRequest := ⟨0, 0, 0, [], 0, 0⟩
  let base := initialReplayCfg (input := input) (S := Unit) layout blank.limit blank.seed
  let scan := initialNativeLayerScan (input := input) (capacity := capacity) (S := Unit)
    layout blank.limit blank.level blank.target blank.seed
  let loaded := layerSweepLoadEntry (input := input) (capacity := capacity) layout words
  let out := appendLayerTallyTape cfg reply
  let norm := layerSweepWorkspaceWithStatus layout out
  have hstatusCore : ∀ i : Fin core, i ≠ layout.gate.status →
      lift (keep i) ≠ status := fun i h =>
    fun he => h (keep.injective (lift.injective he))
  have hstatusOuter {i : Fin m} (h : core ≤ i.val) : lift i ≠ status := by
    intro he
    have hv := congrArg Fin.val (lift.injective he)
    exact (Nat.not_le_of_lt layout.gate.status.isLt) (h.trans_eq hv)
  have hlast := appendLayerTallyTape_last cfg reply
  have hl (i : Fin m) : out.tapes.workTapes (lift i) = cfg.tapes.workTapes i :=
    embed_workTapes_embed lift _ _ _ _
  have hp (i : Fin m) : out.tapes.workTapePos (lift i) = cfg.tapes.workTapePos i :=
    embed_workTapePos_embed lift _ _ _ _
  have hblank (i : Fin m) :
      (appendLayerTallyTape scan (blank.entryWord .expectedTally)).tapes.workTapes (lift i) =
        scan.tapes.workTapes i :=
    embed_workTapes_embed lift _ _ _ _
  have hblankPos (i : Fin m) :
      (appendLayerTallyTape scan (blank.entryWord .expectedTally)).tapes.workTapePos (lift i) =
        scan.tapes.workTapePos i :=
    embed_workTapePos_embed lift _ _ _ _
  have hslots (i : Fin 6) : norm.tapes.workTapes (dest i) = tapeOfList (words i) := by
    change Function.update out.tapes.workTapes status (tapeOfList (encBool true)) (dest i) = _
    rw [Function.update_of_ne (layerSweepEntryDestination_ne_status layout i)]
    fin_cases i
    · exact (hl _).trans hframeWord
    · exact (hl _).trans hguess
    · exact (hl _).trans htotal
    · exact (hl _).trans ready.flag_word
    · exact hlast.1
    · exact (hl _).trans ready.cursor_word
  refine ⟨words, ?_, AuxPDA.Cfg.ext (Cfg.ext rfl hready.input_pos ?_ ?_
    hready.output_nil) hready.stack_eq⟩
  · intro i
    fin_cases i
    · exact hframeWidth.trans hsize
    · exact hguessWidth.le.trans hsize
    · exact htotalWidth
    · exact hflag
    · exact hreply
    · exact hcursor
  · funext i
    by_cases hi : i ∈ Set.range dest
    · obtain ⟨slot, rfl⟩ := hi
      exact (hslots slot).trans (blank.loadingCfg_pending layout words slot (Nat.zero_le _)).symm
    have hload := blank.loadingCfg_preserves (input := input) layout words 0 i hi
    change loaded.tapes.workTapes i = (appendLayerTallyTape scan _).tapes.workTapes i at hload
    change norm.tapes.workTapes i = loaded.tapes.workTapes i
    rw [hload]
    cases i using Fin.lastCases with
    | last => exact (hi ⟨4, rfl⟩).elim
    | cast j =>
      change norm.tapes.workTapes (lift j) = (appendLayerTallyTape scan _).tapes.workTapes (lift j)
      rw [hblank]
      change Function.update out.tapes.workTapes status (tapeOfList (encBool true)) (lift j) =
        scan.tapes.workTapes j
      by_cases hj : j ∈ Set.range keep
      · obtain ⟨i, rfl⟩ := hj
        change _ = (embed keep base.tapes _ _).workTapes (keep i)
        rw [embed_workTapes_embed]
        have hf : i ≠ layout.gate.frame := fun e => hi ⟨0, congrArg (lift ∘ keep) e.symm⟩
        have hg : i ≠ layout.gate.guess := fun e => hi ⟨1, congrArg (lift ∘ keep) e.symm⟩
        have hw : i ≠ layout.weight := fun e => hi ⟨2, congrArg (lift ∘ keep) e.symm⟩
        by_cases hs : i = layout.gate.status
        · subst i
          change Function.update out.tapes.workTapes status (tapeOfList (encBool true)) status = _
          rw [Function.update_self]
          simp [base, initialReplayCfg, hf, hg]
        · have hc : i ∈ layout.scratch := by
            rcases cover i with h | h
            · simp [hf, hg, hs, hw] at h
            · exact h
          rw [Function.update_of_ne (hstatusCore i hs), hl, ← hret i hf, hready.scratch_blank i hc]
          simp [base, initialReplayCfg, hf, hg, hs, hw]
      · have hc : j ≠ fr 1 := fun e => hi ⟨5, congrArg lift e.symm⟩
        have hg : j ≠ guard := fun e => hi ⟨3, congrArg lift e.symm⟩
        have hjval : core ≤ j.val := by
          by_contra! hl
          exact hj ⟨⟨j.val, hl⟩, Fin.ext rfl⟩
        rw [Function.update_of_ne (hstatusOuter hjval), hl]
        change _ = (embed keep _ _ _).workTapes j
        rw [embed_workTapes_of_notMem_range _ _ _ _ hj]
        have hj' : core + 1 ≤ j.val := by
          have he : j.val ≠ core := fun h => hg (Fin.ext h)
          omega
        rw [(ready.scratch j hj' hc).1]
        change j ≠ layerFrameLayout (core + 2) capacity 1 at hc
        change j ≠ (layerRegisterStoreLayout (core + 2) capacity
          (layerScanFlag (core := core)).castSucc) 0 at hg
        simp [hc, hg]
  · funext i
    cases i using Fin.lastCases with
    | last =>
      exact hlast.2.trans (appendLayerTallyTape_last scan (blank.entryWord .expectedTally)).2.symm
    | cast j =>
      change out.tapes.workTapePos (lift j) =
        (appendLayerTallyTape scan (blank.entryWord .expectedTally)).tapes.workTapePos (lift j)
      rw [hp, hblankPos]
      by_cases hj : j ∈ Set.range keep
      · obtain ⟨i, rfl⟩ := hj
        change _ = (embed keep base.tapes _ _).workTapePos (keep i)
        rw [embed_workTapePos_embed]
        rcases cover i with hc | hc
        · have hn := layout.scratch_separate i hc
          have hzero : cfg.tapes.workTapePos (keep i) = 0 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · exact hready.frame_pos
            · exact hready.guess_pos
            · exact hready.status_pos
            · exact hready.weight_pos
          simpa [base, initialReplayCfg, hn] using hzero
        · have hs := hready.scratch_pos i hc
          change cfg.tapes.workTapePos (keep i) = layout.origin i at hs
          simpa only [base, initialReplayCfg, hc, ite_true] using hs
      · change _ = (embed keep _ _ _).workTapePos j
        rw [embed_workTapePos_of_notMem_range _ _ _ _ hj]
        by_cases hg : j = guard
        · subst j
          have hne : guard ≠ fr 0 := by
            intro he
            have hval := congrArg Fin.val he
            change core = core + 2 + 2 at hval
            omega
          exact ready.flag_pos.trans (ite_eq_right hne).symm
        by_cases hc : j = fr 1
        · subst j
          exact ready.cursor_pos.trans
            (ite_eq_right (fr.injective.ne (by decide : (1 : Fin 3) ≠ 0))).symm
        have hj' : core + 1 ≤ j.val := by
          have hnot : ¬ j.val < core := fun hl => hj ⟨⟨j.val, hl⟩, Fin.ext rfl⟩
          have hne : j.val ≠ core := fun h => hg (Fin.ext h)
          omega
        exact (ready.scratch j hj' hc).2

private noncomputable def checkedNativeLayerSweep {base capacity k : ℕ} {State Q : Type}
    (sweep : CountingAuxPDA (base + 4 + capacity) Bool Bool State)
    (status : Fin (base + 4 + capacity)) (tm : MultiTapeTM (k + 1) Bool Q)
    (h : k ≤ capacity) :=
  finishLayerStepIfSuccessful (sweep.extendTapes (layerAppendEmbedding _))
    (layerAppendEmbedding _ status) (closeNativeLayerScan tm h)

open MultiTapeTM in
/-- The accepted scan stores a tagged optional weight for the predecessor-layer caller.
A true leading bit marks acceptance even when the gate has no proof tree. -/
private structure NativeLayerSweepReply {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input)
    (width : ℕ) (weight : Option ℕ) : Prop where
  word : cfg.tapes.workTapes (Fin.last (core + 2 + 4 + capacity)) =
    tapeOfList (encLayerWeightReply (some weight))
  width_le : (encLayerWeightReply (some weight)).length ≤ width
  workspace : ∃ words : Fin 6 → List Bool, (∀ slot, (words slot).length ≤ width) ∧
    layerSweepWorkspaceWithStatus layout cfg = layerSweepLoadEntry layout words

/-- Give the reset machine the replay status tape and a separate persistent marker tape. -/
private def layerSweepResetTapes {core : ℕ} (layout : ReplayVisitLayout core) (capacity : ℕ) :
    Fin 2 ↪ Fin (core + 2 + 4 + capacity + 1 + 1) where
  toFun := ![layerAppendEmbedding _ (layerSweepStatusTape layout capacity), Fin.last _]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (layerAppend_last_notMem _ ⟨layerSweepStatusTape layout capacity, h⟩).elim
    · exact (layerAppend_last_notMem _ ⟨layerSweepStatusTape layout capacity, h.symm⟩).elim
    · rfl

open MultiTapeTM in
private noncomputable def restoreNativeLayerSweepStatus {core capacity : ℕ}
    (layout : ReplayVisitLayout core) :=
  let machine := ofMultiTapeCTM (StackSym := Bool)
    (MultiTapeCTM.ofDeterministic (resetMarkedWorkWindow true))
  machine.extendTapes (layerSweepResetTapes layout capacity)

open MultiTapeTM in
/-- Restore the exact workspace for another sweep. The marker can stay on the extra tape
across calls, since the reset leaves its word and head untouched. -/
private theorem NativeLayerSweepReply.restore_workspace {core capacity : ℕ} {S : Type}
    {layout : ReplayVisitLayout core}
    {cfg : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input}
    {width : ℕ} {weight : Option ℕ} (ready : NativeLayerSweepReply layout cfg width weight)
    (marker : List Bool)
    (hstatus : ∀ cell, (marker.length : ℤ) < |cell| →
      cfg.tapes.workTapes (layerSweepStatusTape layout capacity) cell = none) :
    let start := Sequential.start (restoreNativeLayerSweepStatus layout)
      (appendLayerTallyTape cfg marker)
    let machine := restoreNativeLayerSweepStatus (capacity := capacity) layout
    let clock := 4 * marker.length + 5
    machine.HaltsWithin clock start ∧
      (∀ c : AuxPDA.Cfg (core + 2 + 4 + capacity + 1 + 1) Bool Bool WorkWindowResetState input,
        (machine.actions c).length ≤ 1) ∧
      (∃ trace, machine.runBranch start trace = some
        ⟨(appendLayerTallyTape (layerSweepWorkspaceWithStatus layout cfg) marker).tapes.withState
          none, cfg.stack⟩) ∧
      ∀ trace reached, machine.runBranch start trace = some reached →
        ∀ i, |reached.tapes.workTapePos i - start.tapes.workTapePos i| ≤ (clock : ℤ) := by
  intro start machine clock
  let m := core + 2 + 4 + capacity + 1
  let lift := layerAppendEmbedding m
  let status := layerSweepStatusTape layout capacity
  let e := layerSweepResetTapes layout capacity
  let fat := appendLayerTallyTape cfg marker
  let normalized := layerSweepWorkspaceWithStatus layout cfg
  let target := appendLayerTallyTape normalized marker
  let tapes := resetMarkedWorkWindow true
  let small : CountingAuxPDA 2 Bool Bool WorkWindowResetState :=
    ofMultiTapeCTM (MultiTapeCTM.ofDeterministic tapes)
  let entry : AuxPDA.Cfg 2 Bool Bool WorkWindowResetState input :=
    ⟨⟨some tapes.q₀, cfg.tapes.inputPos, ![cfg.tapes.workTapes status, tapeOfList marker],
      ![0, 0], cfg.tapes.output⟩, cfg.stack⟩
  let done : AuxPDA.Cfg 2 Bool Bool WorkWindowResetState input :=
    ⟨⟨none, cfg.tapes.inputPos, ![tapeOfList [true], tapeOfList marker],
      ![0, 0], cfg.tapes.output⟩, cfg.stack⟩
  obtain ⟨words, _, hshape⟩ := ready.workspace
  have hpos : cfg.tapes.workTapePos status = 0 := calc
    _ = (layerSweepLoadEntry (input := input) layout words).tapes.workTapePos status :=
      congrArg (fun c => c.tapes.workTapePos status) hshape
    _ = 0 := (layerSweepLoadEntry_status (input := input) layout words).2
  have hRun : tapes.runFrom entry.tapes clock = done.tapes :=
    runFrom_resetMarkedWorkWindow true _ _ marker _ hstatus
  have hHalt : (tapes.runFrom entry.tapes clock).Halted := hRun.symm ▸ (show done.Halted from rfl)
  obtain ⟨trace, ⟨hlen, htrace⟩, _⟩ :=
    existsUnique_runBranch_ofDeterministic tapes entry clock hHalt
  rw [hRun] at htrace
  have hsmall := ofDeterministic_actions_length_le_one (Stack := Bool) (input := input) tapes
  have hSmallClock : small.HaltsWithin clock entry :=
    (haltsWithin_of_runBranch_of_actions_length_le_one small hsmall htrace rfl).mono hlen
  have hEntryWords : ∀ i, entry.tapes.workTapes i = fat.tapes.workTapes (e i) := by
    intro i
    fin_cases i
    · exact (embed_workTapes_embed lift cfg.tapes _ _ status).symm
    · exact (appendLayerTallyTape_last cfg marker).1.symm
  have hEntryPos : ∀ i, entry.tapes.workTapePos i = fat.tapes.workTapePos (e i) := by
    intro i
    fin_cases i
    · exact hpos.symm.trans (embed_workTapePos_embed lift cfg.tapes _ _ status).symm
    · exact (appendLayerTallyTape_last cfg marker).2.symm
  have hentry : start = entry.embedTapes e fat.tapes.workTapes fat.tapes.workTapePos := by
    refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl
    · funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        exact (hEntryWords j).symm.trans (embed_workTapes_embed e _ _ _ j).symm
      · exact (embed_workTapes_of_notMem_range e _ _ _ hi).symm
    · funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        exact (hEntryPos j).symm.trans (embed_workTapePos_embed e _ _ _ j).symm
      · exact (embed_workTapePos_of_notMem_range e _ _ _ hi).symm
  have hTargetWords : ∀ i, done.tapes.workTapes i = target.tapes.workTapes (e i) := by
    intro i
    fin_cases i
    · have he := embed_workTapes_embed lift normalized.tapes
        (fun _ => tapeOfList marker) (fun _ => 0) status
      change target.tapes.workTapes (lift status) =
        Function.update cfg.tapes.workTapes status (tapeOfList (encBool true)) status at he
      rw [Function.update_self, encBool_apply] at he
      exact he.symm
    · exact (appendLayerTallyTape_last normalized marker).1.symm
  have hOff (i) (hi : i ∉ Set.range e) :
      target.tapes.workTapes i = fat.tapes.workTapes i := by
    cases i using Fin.lastCases with
    | last => exact (hi ⟨1, rfl⟩).elim
    | cast j =>
      have hne : j ≠ status := fun he => hi ⟨0, congrArg lift he.symm⟩
      change target.tapes.workTapes (lift j) = fat.tapes.workTapes (lift j)
      rw [show target.tapes.workTapes (lift j) = normalized.tapes.workTapes j from
        embed_workTapes_embed lift _ _ _ _,
        show fat.tapes.workTapes (lift j) = cfg.tapes.workTapes j from
          embed_workTapes_embed lift _ _ _ _]
      exact Function.update_of_ne hne _ _
  have hdone : done.embedTapes e fat.tapes.workTapes fat.tapes.workTapePos =
      ⟨target.tapes.withState none, cfg.stack⟩ := by
    refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl
    · funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        exact (embed_workTapes_embed e _ _ _ j).trans (hTargetWords j)
      · exact (embed_workTapes_of_notMem_range e _ _ _ hi).trans (hOff i hi).symm
    · funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        exact (embed_workTapePos_embed e _ _ _ j).trans (hEntryPos j)
      · exact embed_workTapePos_of_notMem_range e _ _ _ hi
  have hClock : machine.HaltsWithin clock start := by
    rw [hentry]
    exact hSmallClock.embedTapes e fat.tapes.workTapes fat.tapes.workTapePos
  refine ⟨hClock, ?_, ⟨trace, ?_⟩, ?_⟩
  · intro c
    cases he : c.tapes.state with
    | none => simp [actions, he]
    | some q =>
      let v : AuxPDA.Cfg 2 Bool Bool WorkWindowResetState input :=
        ⟨viewCfg e c.tapes, c.stack⟩
      have hdet := hsmall v
      have hv : v.tapes.state = some q := he
      rw [actions, hv] at hdet
      change ((small.extendTapes e).actions c).length ≤ 1
      simp only [CountingAuxPDA.extendTapes, actions, he, List.length_map]
      exact hdet
  · rw [hentry, show machine = small.extendTapes e from rfl, runBranch_embedTapes, htrace]
    change some (done.embedTapes e fat.tapes.workTapes fat.tapes.workTapePos) = _
    rw [hdone]
  · intro trace reached hrun i
    exact (machine.abs_workTapePos_sub_le_length hrun i).trans
      (Int.ofNat_le.mpr (hClock.length_le hrun))

/-- Continue after both the replay and its tally comparison have succeeded. -/
private noncomputable def nativeLayerSweepWithReset {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1) Bool Bool S) :=
  let m := core + 2 + 4 + capacity + 1
  let lift := layerAppendEmbedding m
  let reset := restoreNativeLayerSweepStatus (capacity := capacity) layout
  let select := nativeLayerScanGuard (lift (layerSweepStatusTape layout capacity))
    (lift (Fin.last (core + 2 + 4 + capacity)))
  (sweep.extendTapes lift).seq (dispatch (layerContinuationCase reset) select)

open MultiTapeTM in
/-- The exact data left by the deterministic reset. -/
private def nativeLayerSweepResetResult {core capacity : ℕ} {S T : Type}
    (layout : ReplayVisitLayout core) (marker : List Bool)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input) :
    AuxPDA.Cfg (core + 2 + 4 + capacity + 1 + 1) Bool Bool T input :=
  ⟨(appendLayerTallyTape (layerSweepWorkspaceWithStatus layout cfg) marker).tapes.withState
    none, cfg.stack⟩

open MultiTapeTM in
private theorem nativeLayerSweepResetResult_reply_word {core capacity : ℕ} {S T : Type}
    (layout : ReplayVisitLayout core) (marker : List Bool)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input) :
    let reply := Fin.last (core + 2 + 4 + capacity)
    (nativeLayerSweepResetResult (T := T) layout marker cfg).tapes.workTapes
      (layerAppendEmbedding _ reply) = cfg.tapes.workTapes reply := by
  intro reply
  let normalized := layerSweepWorkspaceWithStatus layout cfg
  have he : normalized.tapes.workTapes reply = cfg.tapes.workTapes reply :=
    Function.update_of_ne (layerSweepEntryDestination_ne_status layout (capacity := capacity) 4)
      _ _
  exact (embed_workTapes_embed (layerAppendEmbedding _) normalized.tapes
    (fun _ => tapeOfList marker) (fun _ => 0) reply).trans he

open MultiTapeTM in
/-- Extending a sweep with the marker tape leaves its traces unchanged. A successful
trace then has one deterministic reset suffix, with the reply preserved. Rejection skips
the reset. The time and head bounds include both cases. -/
private theorem nativeLayerSweepWithReset_correct {core capacity : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1) Bool Bool S)
    (start : AuxPDA.Cfg (core + 2 + 4 + capacity + 1) Bool Bool S input)
    (marker : List Bool) (sweepClock radius width : ℕ)
    (htime : sweep.HaltsWithin sweepClock start)
    (hheads : ∀ trace out, sweep.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let m := core + 2 + 4 + capacity + 1
    let lift := layerAppendEmbedding m
    let status := layerSweepStatusTape layout capacity
    let reply := Fin.last (core + 2 + 4 + capacity)
    let select := nativeLayerScanGuard (lift status) (lift reply)
    let reset := restoreNativeLayerSweepStatus (capacity := capacity) layout
    let finish := dispatch (layerContinuationCase reset) select
    let call := nativeLayerSweepWithReset layout sweep
    let entry := Sequential.left finish (appendLayerTallyTape start marker)
    let passing (trace : List ℕ) (out : AuxPDA.Cfg m Bool Bool S input) :=
      sweep.runBranch start trace = some out ∧ out.Halted ∧
        out.tapes.workTapeSymbols status = some true ∧ out.tapes.workTapeSymbols reply = some true
    let accepts (trace : List ℕ)
        (out : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState call) input) :=
      call.runBranch entry trace = some out ∧ out.Halted ∧ Dispatch.selected select out = true
    (∀ trace out, passing trace out →
      (∃ weight, NativeLayerSweepReply layout out width weight) ∧
      ∀ cell, (marker.length : ℤ) < |cell| → out.tapes.workTapes status cell = none) →
    call.HaltsWithin (sweepClock + (4 * marker.length + 6)) entry ∧
      (∀ trace out, call.runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius + (4 * marker.length + 6) : ℕ)) ∧
      (∀ trace out, accepts trace out →
        ∃ before mid after, passing before mid ∧ trace = before ++ (0 :: after) ∧
          reset.runBranch (Sequential.start reset (appendLayerTallyTape mid marker)) after =
            some (nativeLayerSweepResetResult layout marker mid) ∧
          out = nativeLayerSweepResetResult layout marker mid) ∧
      ∀ before mid, passing before mid →
        ∃! after, reset.runBranch (Sequential.start reset (appendLayerTallyTape mid marker)) after =
          some (nativeLayerSweepResetResult layout marker mid) ∧
          accepts (before ++ (0 :: after)) (nativeLayerSweepResetResult layout marker mid) := by
  intro m lift status reply select reset finish call entry passing accepts hready
  let extended := sweep.extendTapes lift
  let fresh := appendLayerTallyTape start marker
  let phase := layerContinuationCase reset
  let Final := Option (Σ b : Bool, LayerContinuationState WorkWindowResetState b)
  let tick := 4 * marker.length + 5
  let tailClock := tick + 1
  have hRun (trace) : extended.runBranch fresh trace =
      (sweep.runBranch start trace).map (fun c => appendLayerTallyTape c marker) :=
    sweep.runBranch_embedTapes lift (fun _ => tapeOfList marker) (fun _ => 0) start trace
  have hFlag {T : Type} (c : AuxPDA.Cfg (m + 1) Bool Bool T input) :
      Dispatch.selected select c = true ↔
        c.tapes.workTapeSymbols (lift status) = some true ∧
        c.tapes.workTapeSymbols (lift reply) = some true :=
    nativeLayerScanGuard_test (lift status) (lift reply) c
  have hMarked (mid : AuxPDA.Cfg m Bool Bool S input) :
      Dispatch.selected select (appendLayerTallyTape mid marker) = true ↔
        mid.tapes.workTapeSymbols status = some true ∧
          mid.tapes.workTapeSymbols reply = some true :=
    (hFlag _).trans (by rw [appendLayerTallyTape_symbol, appendLayerTallyTape_symbol])
  have hReset before mid (hp : passing before mid) :=
    let ⟨⟨_, ready⟩, bounded⟩ := hready before mid hp
    ready.restore_workspace marker bounded
  have hFinish (trace mid) (hr : extended.runBranch fresh trace = some mid)
      (hh : mid.Halted) : finish.HaltsWithin tailClock (Sequential.start finish mid) := by
    rw [hRun] at hr
    obtain ⟨raw, hRaw, rfl⟩ := Option.map_eq_some_iff.mp hr
    have he : max tick 1 = tick := max_eq_left (by unfold tick; omega)
    change (dispatch phase select).HaltsWithin (tick + 1) (Dispatch.entry _ _)
    rw [← he]
    apply layerContinuation_haltsWithin
    intro accepted
    obtain ⟨hs, hq⟩ := (hMarked raw).mp accepted
    exact (hReset trace raw ⟨hRaw, hh, hs, hq⟩).1
  have hExtended : extended.HaltsWithin sweepClock fresh :=
    htime.embedTapes lift (fun _ => tapeOfList marker) (fun _ => 0)
  have hExtendedHeads (trace out) (hr : extended.runBranch fresh trace = some out) :
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
    rw [hRun] at hr
    obtain ⟨mid, hmid, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact appendLayerTallyTape_abs_workTapePos_le mid marker (hheads trace mid hmid)
  refine ⟨Sequential.haltsWithin_left extended finish hExtended hFinish, ?_, ?_, ?_⟩
  · intro trace out hr
    apply Sequential.runBranch_workTapePos extended finish fresh
      (fun pos => ∀ i, |pos i| ≤ (radius + tailClock : ℕ)) _ _ hr
    · intro trace c h i
      exact (hExtendedHeads trace c h i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))
    · intro trace c h hc suffix stopped hSuffix
      exact abs_workTapePos_le_of_length_le hSuffix (hExtendedHeads trace c h)
        ((hFinish trace c h hc).length_le hSuffix)
  · intro trace out hOut
    let final : AuxPDA.Cfg (m + 1) Bool Bool Final input :=
      ⟨out.tapes.withState none, out.stack⟩
    have hout : Sequential.right final = out :=
      AuxPDA.Cfg.ext (Cfg.ext hOut.2.1.symm rfl rfl rfl rfl) rfl
    have hr := hOut.1
    change (extended.seq finish).runBranch (Sequential.left finish fresh) trace = some out at hr
    rw [← hout] at hr
    obtain ⟨before, mid, after, stopped, he, hBefore, hHalt, hAfter, hEmbed⟩ :=
      (finishLayerContinuation_runBranch_iff extended select reset fresh final rfl trace).mp hr
    rw [hRun] at hBefore
    obtain ⟨raw, hRaw, rfl⟩ := Option.map_eq_some_iff.mp hBefore
    let padded := appendLayerTallyTape raw marker
    change (phase (Dispatch.selected select padded)).runBranch
      (Dispatch.start phase (Dispatch.selected select padded) padded) after = some stopped at hAfter
    change Dispatch.embed (State := LayerContinuationState WorkWindowResetState)
      (Dispatch.selected select padded) stopped = final at hEmbed
    revert hEmbed hAfter stopped
    generalize hTag : Dispatch.selected select padded = b
    intro stopped hAfter hEmbed
    have hStop : stopped.Halted :=
      (Dispatch.embed_halted_iff (State := LayerContinuationState WorkWindowResetState) b
        stopped).mp (hEmbed ▸ (show final.Halted from rfl))
    cases b with
    | false =>
      obtain ⟨_, _, _, hall⟩ := layerContinuationCase_rejected reset padded
      obtain ⟨_, rfl⟩ := hall after stopped hAfter hStop
      have hp : Dispatch.selected select out = Dispatch.selected select padded := by
        rw [← hout, ← hEmbed]
        rfl
      exact (Bool.false_ne_true (hTag.symm.trans (hp.symm.trans hOut.2.2))).elim
    | true =>
      obtain ⟨hs, hq⟩ := (hMarked raw).mp hTag
      have hp : passing before raw := ⟨hRaw, hHalt, hs, hq⟩
      obtain ⟨_, hdet, ⟨suffix, hSuffix⟩, _⟩ := hReset before raw hp
      change reset.runBranch (Sequential.start reset padded) after = some stopped at hAfter
      have hEq := reset.runBranch_unique_of_actions_length_le_one hdet hAfter hSuffix hStop rfl
      rw [hEq, hSuffix] at hAfter
      have hstop : nativeLayerSweepResetResult (T := WorkWindowResetState)
          layout marker raw = stopped := Option.some.inj hAfter
      refine ⟨before, raw, after, hp, he, ?_, ?_⟩
      · rw [hEq]
        exact hSuffix
      · rw [← hout, ← hEmbed]
        exact congrArg (fun c => Sequential.right
          (Dispatch.embed (State := LayerContinuationState WorkWindowResetState) true c))
          hstop.symm
  · intro before mid hp
    obtain ⟨_, hdet, ⟨after, hAfter⟩, _⟩ := hReset before mid hp
    let padded := appendLayerTallyTape mid marker
    let done : AuxPDA.Cfg (m + 1) Bool Bool WorkWindowResetState input :=
      nativeLayerSweepResetResult layout marker mid
    have hbefore : extended.runBranch fresh before = some padded := by
      rw [hRun, hp.1]
      rfl
    have hTag : Dispatch.selected select padded = true := (hMarked mid).mpr hp.2.2
    let endCfg := Dispatch.embed (State := LayerContinuationState WorkWindowResetState) true done
    have hOutFlags : Dispatch.selected select done = true := by
      apply (hFlag done).mpr
      have hstatus : mid.tapes.workTapePos status = 0 := by
        obtain ⟨⟨_, ready⟩, _⟩ := hready before mid hp
        obtain ⟨words, _, shape⟩ := ready.workspace
        exact (congrArg (fun c => c.tapes.workTapePos status) shape).trans
          (layerSweepLoadEntry_status layout words).2
      let ncfg := layerSweepWorkspaceWithStatus layout mid
      have hPos (i : Fin m) : done.tapes.workTapePos (lift i) = mid.tapes.workTapePos i :=
        embed_workTapePos_embed lift ncfg.tapes (fun _ => tapeOfList marker) (fun _ => 0) i
      constructor
      · change done.tapes.workTapes (lift status) (done.tapes.workTapePos (lift status)) = _
        have hTape : done.tapes.workTapes (lift status) = ncfg.tapes.workTapes status :=
          embed_workTapes_embed lift ncfg.tapes (fun _ => tapeOfList marker) (fun _ => 0) status
        rw [hTape, hPos, hstatus]
        change Function.update mid.tapes.workTapes status (tapeOfList (encBool true)) status 0 = _
        rw [Function.update_self, encBool_apply, tapeOfList_zero]
        rfl
      · change done.tapes.workTapes (lift reply) (done.tapes.workTapePos (lift reply)) = _
        rw [nativeLayerSweepResetResult_reply_word, hPos]
        exact hp.2.2.2
    refine ⟨after, ⟨hAfter, ?_⟩, ?_⟩
    · refine ⟨?_, rfl, hOutFlags⟩
      change (extended.seq finish).runBranch (Sequential.left finish fresh)
        (before ++ (0 :: after)) = some (Sequential.right endCfg)
      apply (finishLayerContinuation_runBranch_iff extended select reset fresh endCfg rfl _).mpr
      refine ⟨before, padded, after, ?_⟩
      rw [hTag]
      exact ⟨done, rfl, hbefore, hp.2.1, hAfter, rfl⟩
    · intro other ho
      exact reset.runBranch_unique_of_actions_length_le_one hdet ho.1 hAfter rfl rfl

open MultiTapeTM in
/-- Append the tally check to a native sweep. The comparison runs only after a completed
sweep and contributes exactly one possible completed suffix to each such trace. -/
private theorem checkedNativeLayerSweep_correct
    {core capacity k : ℕ} {State Q : Type} {layout : ReplayVisitLayout core}
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool State)
    (status : Fin (core + 2 + 4 + capacity)) (tm : MultiTapeTM (k + 1) Bool Q)
    (h : k ≤ capacity)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool State input)
    (seed flag : List Bool) (expectedCount expectedTotal sweepClock sweepRadius : ℕ)
    (clock space width : ℕ)
    (cover : ∀ i, i ∈ [layout.gate.frame, layout.gate.guess, layout.gate.status, layout.weight] ∨
      i ∈ layout.scratch)
    (hsize : N.size ≤ width) (hflag : flag.length ≤ width)
    (hsweep : sweep.HaltsWithin sweepClock cfg)
    (hspace : ∀ trace out, sweep.runBranch cfg trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (sweepRadius : ℤ))
    (hready : ∀ trace mid, sweep.runBranch cfg trace = some mid → mid.Halted →
      mid.tapes.workTapeSymbols status = some true →
      ∃ r, NativeLayerScanData (N := N) layout mid r seed flag ∧
        (encLayerScanRegisters r).length ≤ width ∧
        (∃ total, nativeLayerHasWeight layout mid seed total ∧
          (encReplayWeightState ⟨seed, total⟩).length ≤ width) ∧
        ReplayBufferedQuery tm input (encLayerTallyComparison ⟨r, expectedCount, expectedTotal⟩)
          (LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩) clock space)
    (hexpected : (encPair encNat encNat (expectedCount, expectedTotal)).length ≤ width) :
    let m := core + 2 + 4 + capacity
    let lift := layerAppendEmbedding m
    let expected := encPair encNat encNat (expectedCount, expectedTotal)
    let checked := checkedNativeLayerSweep sweep status tm h
    let start := Sequential.left (runIfLayerStepSucceeded (lift status) (closeNativeLayerScan tm h))
      (appendLayerTallyTape cfg expected)
    let report (c : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState checked) input) :=
      c.tapes.workTapeSymbols (lift status) = some true ∧
      c.tapes.workTapeSymbols (Fin.last m) = some true
    let qualifies (r : LayerScanRegisters) (trace : List ℕ) :=
      ∃ mid, sweep.runBranch cfg trace = some mid ∧ mid.Halted ∧
        mid.tapes.workTapeSymbols status = some true ∧
        NativeLayerScanData (N := N) layout mid r seed flag ∧
        LayerTallyComparison.passes ⟨r, expectedCount, expectedTotal⟩ = true
    checked.HaltsWithin (sweepClock + (max (clock + layerQueryPadding width) 1 + 1)) start ∧
      (∀ trace out, checked.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (max (sweepRadius + 1)
          (sweepRadius + space + (m + 1 - (k + 1 + 1)) + layerQueryPadding width) : ℕ)) ∧
      (∀ trace out, checked.runBranch start trace = some out → out.Halted → report out →
        ∃ before after r, trace = before ++ (0 :: after) ∧ qualifies r before ∧
          NativeLayerSweepReply layout out width r.tally.targetWeight) ∧
      ∀ r before, qualifies r before →
        ∃ after, (∃ out, checked.runBranch start (before ++ (0 :: after)) = some out ∧
          out.Halted ∧ report out) ∧
          ∀ other out, checked.runBranch start (before ++ (0 :: other)) = some out →
            out.Halted → other = after := by
  intro m lift expected checked start report qualifies
  let replay := sweep.extendTapes lift
  let close := closeNativeLayerScan (base := core + 2) tm h
  let status' := lift status
  let CaseState := LayerContinuationState (layerMachineState close)
  let finish := runIfLayerStepSucceeded status' close
  let entry := appendLayerTallyTape cfg expected
  let wrap (out : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState close) input) :
      AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState checked) input :=
    Sequential.right (Dispatch.embed (State := CaseState) true out)
  have hrunEmbed (trace) : replay.runBranch entry trace =
      (sweep.runBranch cfg trace).map (fun out => appendLayerTallyTape out expected) :=
    sweep.runBranch_embedTapes lift (fun _ => tapeOfList expected) (fun _ => 0) cfg trace
  have hextClock : replay.HaltsWithin sweepClock entry :=
    hsweep.embedTapes lift (fun _ => tapeOfList expected) (fun _ => 0)
  have hextSpace (trace out) (hr : replay.runBranch entry trace = some out) :
      ∀ i, |out.tapes.workTapePos i| ≤ (sweepRadius : ℤ) := by
    rw [hrunEmbed] at hr
    obtain ⟨mid, hm, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact appendLayerTallyTape_abs_workTapePos_le mid expected (hspace trace mid hm)
  have hcallback {trace mid} (hr : replay.runBranch entry trace = some mid)
      (hh : mid.Halted) (hs : mid.tapes.workTapeSymbols status' = some true) :
      ∃ initial r, mid = appendLayerTallyTape initial expected ∧
        sweep.runBranch cfg trace = some initial ∧ initial.Halted ∧
        initial.tapes.workTapeSymbols status = some true ∧
        NativeLayerScanData (N := N) layout initial r seed flag ∧
        (encLayerScanRegisters r).length ≤ width ∧
        (∃ total, nativeLayerHasWeight layout initial seed total ∧
          (encReplayWeightState ⟨seed, total⟩).length ≤ width) ∧
        ReplayBufferedQuery tm input (encLayerTallyComparison ⟨r, expectedCount, expectedTotal⟩)
          (LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩)
          clock space := by
    rw [hrunEmbed] at hr
    obtain ⟨initial, hi, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [appendLayerTallyTape_symbol] at hs
    obtain ⟨r, hd, hw, hsaved, hq⟩ := hready trace initial hi hh hs
    exact ⟨initial, r, rfl, hi, hh, hs, hd, hw, hsaved, hq⟩
  have hcases (trace : List ℕ) (out) (ho : out.Halted)
      (hrun : checked.runBranch start trace = some out) :
      out.tapes.workTapeSymbols status' ≠ some true ∨
      ∃ before mid after last, trace = before ++ (0 :: after) ∧
        replay.runBranch entry before = some mid ∧ mid.Halted ∧
        mid.tapes.workTapeSymbols status' = some true ∧
        close.runBranch (Sequential.start close mid) after = some last ∧
        last.Halted ∧ out = wrap last := by
    let final : AuxPDA.Cfg (m + 1) Bool Bool (Option (Σ b : Bool, CaseState b)) input :=
      ⟨out.tapes.withState none, out.stack⟩
    have hout : Sequential.right (First := State) final = out :=
      AuxPDA.Cfg.ext (Cfg.ext ho.symm rfl rfl rfl rfl) rfl
    change (finishLayerStepIfSuccessful replay status' close).runBranch
      (Sequential.left finish entry) trace = some out at hrun
    rw [← hout] at hrun
    obtain ⟨before, mid, after, ended, htrace, hm, hh, ht, he⟩ :=
      (finishLayerStepIfSuccessful_runBranch_iff replay status' close entry final rfl trace).mp hrun
    let phase := layerContinuationCase close
    let tag := Dispatch.selected (layerSucceededChoice status') mid
    change AuxPDA.Cfg (m + 1) Bool Bool (CaseState tag) input at ended
    change (phase tag).runBranch (Dispatch.start phase tag mid) after = some ended at ht
    change Dispatch.embed (State := CaseState) tag ended = final at he
    have htagValue : tag = (mid.tapes.workTapeSymbols status' == some true) := rfl
    revert he ht ended
    generalize htag : tag = selected
    intro ended ht he
    cases selected with
    | false =>
      have heh := (Dispatch.embed_halted_iff (State := CaseState) false ended).mp
        (he ▸ (show final.Halted from rfl))
      obtain ⟨_, _, _, hall⟩ := layerContinuationCase_rejected close mid
      obtain ⟨_, rfl⟩ := hall after ended ht heh
      apply Or.inl
      intro hs
      rw [← hout, ← he] at hs
      exact Bool.false_ne_true (htag.symm.trans (htagValue.trans (beq_iff_eq.mpr hs)))
    | true =>
      have heh := (Dispatch.embed_halted_iff (State := CaseState) true ended).mp
        (he ▸ (show final.Halted from rfl))
      exact Or.inr ⟨before, mid, after, ended, htrace, hm, hh,
        beq_iff_eq.mp (htagValue.symm.trans htag), ht, heh,
        hout.symm.trans (congrArg (Sequential.right (First := State)) he.symm)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply finishLayerStepIfSuccessful_haltsWithin replay status' close entry
      sweepClock (clock + layerQueryPadding width) hextClock
    intro trace mid hr hh hs
    obtain ⟨initial, r, rfl, _, _, _, hd, hw, _, hq⟩ := hcallback hr hh hs
    exact (hd.close_runBranch tm h expectedCount expectedTotal clock space width hq hw
      hexpected).1
  · refine finishLayerStepIfSuccessful_abs_workTapePos_le replay status' close entry _ _
      hextSpace ?_
    intro trace mid hr hh hs
    obtain ⟨initial, r, rfl, hi, _, _, hd, hw, _, hq⟩ := hcallback hr hh hs
    exact (hd.close_runBranch tm h expectedCount expectedTotal clock space width hq hw
      hexpected).2.2 sweepRadius (hspace trace initial hi)
  · intro trace out hr hh hreport
    rcases hcases trace out hh hr with bad | ⟨before, mid, after, last, ht, hm, hi, hs, hu, hl, rfl⟩
    · exact (bad hreport.1).elim
    obtain ⟨initial, r, rfl, hinit, hhalt, hstatus, hd, hw, hsaved, hq⟩ := hcallback hm hi hs
    obtain ⟨_, ⟨_, _, hall⟩, _⟩ := hd.close_runBranch tm h expectedCount expectedTotal
      clock space width hq hw hexpected
    obtain ⟨_, he⟩ := hall after last hu hl
    let tally : LayerTallyComparison := ⟨r, expectedCount, expectedTotal⟩
    have hpass : tally.passes = true := by
      have hb := hreport.2
      change last.tapes.workTapeSymbols (Fin.last m) = some true at hb
      rw [he] at hb
      exact (appendLayerTallyTape_reply_accepts _ tally).mp hb
    refine ⟨before, after, r, ht, ⟨initial, hinit, hhalt, hstatus, hd, hpass⟩, ?_⟩
    · have hAnswer : tally.reply = some r.tally.targetWeight := by
        simp [LayerTallyComparison.reply, hpass, tally]
      have hWord : (wrap last).tapes.workTapes (Fin.last m) =
          tapeOfList (encLayerWeightReply (some r.tally.targetWeight)) := by
        change last.tapes.workTapes (Fin.last m) = _
        rw [he]
        exact (appendLayerTallyTape_last _ (encLayerWeightReply tally.reply)).1.trans
          (congrArg (fun w => tapeOfList (encLayerWeightReply w)) hAnswer)
      have hLength : (encLayerWeightReply (some r.tally.targetWeight)).length ≤ width := by
        rw [← hAnswer]
        exact tally.reply_length_le.trans hw
      refine ⟨hWord, hLength, ?_⟩
      change ∃ words : Fin 6 → List Bool, _ ∧
        layerSweepWorkspaceWithStatus layout last = layerSweepLoadEntry layout words
      rw [he]
      change ∃ words : Fin 6 → List Bool, _ ∧
        layerSweepWorkspaceWithStatus layout
          (appendLayerTallyTape initial (encLayerWeightReply tally.reply)) =
            layerSweepLoadEntry layout words
      rw [hAnswer]
      exact hd.reentry cover _ width hsize hflag hw hLength hsaved
  · intro r before hr
    obtain ⟨mid, hm, hh, hs, hd, hpass⟩ := hr
    obtain ⟨r', hd', hw', _, hq'⟩ := hready before mid hm hh hs
    have hre : r' = r := encLayerScanRegisters.injective
      (tapeOfList_injective (hd'.cursor_word.symm.trans hd.cursor_word))
    subst r'
    obtain ⟨_, ⟨after, ha, hall⟩, _⟩ := hd.close_runBranch tm h expectedCount expectedTotal
      clock space width hq' hw' hexpected
    let initial := appendLayerTallyTape mid expected
    let last : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState close) input :=
      appendLayerTallyTape ⟨mid.tapes.withState none, mid.stack⟩
        (LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩)
    have hbefore : replay.runBranch entry before = some initial := by rw [hrunEmbed, hm]; rfl
    have hstatus : initial.tapes.workTapeSymbols status' = some true :=
      (appendLayerTallyTape_symbol mid expected status).trans hs
    have hselect : Dispatch.selected (layerSucceededChoice status') initial = true :=
      beq_iff_eq.mpr hstatus
    let final := Dispatch.embed (State := CaseState) true last
    have hfinal : final.Halted := (Dispatch.embed_halted_iff true (State := CaseState) last).mpr rfl
    have hwrapHalted : (wrap last).Halted := by
      change final.tapes.state.map (Sum.inr : _ → State ⊕ _) = none
      exact congrArg (Option.map (Sum.inr : _ → State ⊕ _)) hfinal
    refine ⟨after, ⟨wrap last, ?_, hwrapHalted, ?_⟩, ?_⟩
    · apply (finishLayerStepIfSuccessful_runBranch_iff replay status' close entry final
        hfinal _).mpr
      refine ⟨before, initial, after, ?_⟩
      rw [hselect]
      exact ⟨last, rfl, hbefore, hh, ha, rfl⟩
    · constructor
      · exact (appendLayerTallyTape_symbol _ _ status).trans hs
      · exact (appendLayerTallyTape_reply_accepts _ ⟨r, expectedCount, expectedTotal⟩).mpr hpass
    · intro other out hout hhalt
      change (replay.seq finish).runBranch (Sequential.left finish entry)
        (before ++ (0 :: other)) = some out at hout
      rw [Sequential.runBranch_suffix replay finish hbefore hh] at hout
      obtain ⟨stopped, hstop, rfl⟩ := Option.map_eq_some_iff.mp hout
      have hsh : stopped.Halted := Option.map_eq_none_iff.mp hhalt
      change (dispatch (layerContinuationCase close) (layerSucceededChoice status')).runBranch
        (Dispatch.entry _ initial) (0 :: other) = some stopped at hstop
      rw [Dispatch.runBranch_entry] at hstop
      rw [hselect] at hstop
      obtain ⟨closed, hc, rfl⟩ := Option.map_eq_some_iff.mp hstop
      exact (hall other closed hc ((Dispatch.embed_halted_iff true closed).mp hsh)).1

open MultiTapeTM in
private theorem checkedNativeLayerSweep_finite {base capacity k : ℕ} {State Q : Type}
    [Finite State] [Finite Q]
    (sweep : CountingAuxPDA (base + 4 + capacity) Bool Bool State)
    (status : Fin (base + 4 + capacity)) (tm : MultiTapeTM (k + 1) Bool Q)
    (h : k ≤ capacity) :
    Finite (layerMachineState (checkedNativeLayerSweep sweep status tm h)) := by
  change Finite (State ⊕ Option (Σ b : Bool, LayerContinuationState _ b))
  have finiteCase (b : Bool) :
      Finite (LayerContinuationState (layerMachineState (closeNativeLayerScan (base := base)
        tm h)) b) := by
    cases b
    · exact inferInstanceAs (Finite Unit)
    · change Finite (layerMachineState (closeNativeLayerScan (base := base) tm h))
      dsimp only [closeNativeLayerScan, updatePackedReplayRegister, layerMachineState]
      simp only [ite_true]
      infer_instance
  let _ : ∀ b, Finite (LayerContinuationState
    (layerMachineState (closeNativeLayerScan (base := base) tm h)) b) := finiteCase
  infer_instance

open MultiTapeTM in
private theorem checkedNativeLayerSweep_unique
    {core capacity k : ℕ} {State Q : Type} {layout : ReplayVisitLayout core}
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity) Bool Bool State)
    (status : Fin (core + 2 + 4 + capacity)) (tm : MultiTapeTM (k + 1) Bool Q)
    (h : k ≤ capacity)
    (cfg : AuxPDA.Cfg (core + 2 + 4 + capacity) Bool Bool State input)
    (seed flag : List Bool) (expectedCount expectedTotal width : ℕ)
    (weight : Option ℕ) :
    let m := core + 2 + 4 + capacity
    let lift := layerAppendEmbedding m
    let cursor := layerFrameLayout (core + 2) capacity 1
    let expected := encPair encNat encNat (expectedCount, expectedTotal)
    let checked := checkedNativeLayerSweep sweep status tm h
    let start := Sequential.left (runIfLayerStepSucceeded (lift status) (closeNativeLayerScan tm h))
      (appendLayerTallyTape cfg expected)
    let report (c : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState checked) input) :=
      c.tapes.workTapeSymbols (lift status) = some true ∧
      c.tapes.workTapeSymbols (Fin.last m) = some true
    let qualifies (r : LayerScanRegisters) (trace : List ℕ) :=
      ∃ mid, sweep.runBranch cfg trace = some mid ∧ mid.Halted ∧
        mid.tapes.workTapeSymbols status = some true ∧
        NativeLayerScanData (N := N) layout mid r seed flag ∧
        LayerTallyComparison.passes ⟨r, expectedCount, expectedTotal⟩ = true
    let accepts (trace : List ℕ) (out : AuxPDA.Cfg (m + 1) Bool Bool
        (layerMachineState checked) input) :=
      checked.runBranch start trace = some out ∧ out.Halted ∧ report out
    (∀ trace out, accepts trace out → ∃ before after r, trace = before ++ (0 :: after) ∧
      qualifies r before ∧ NativeLayerSweepReply layout out width r.tally.targetWeight) →
    (∀ r before, qualifies r before →
      ∃ after, (∃ out, accepts (before ++ (0 :: after)) out) ∧
        ∀ other out, checked.runBranch start (before ++ (0 :: other)) = some out →
          out.Halted → other = after) →
    (∀ trace mid, sweep.runBranch cfg trace = some mid → mid.Halted →
      mid.tapes.workTapeSymbols status = some true →
      ∃ r, NativeLayerScanData (N := N) layout mid r seed flag) →
    let readTally (tape : ℤ → Option Bool) :=
      (layerRegistersOnTape tape).elim ⟨0, 0, none⟩ LayerScanRegisters.tally
    let passes (trace : List ℕ) (mid : AuxPDA.Cfg m Bool Bool State input) :=
      sweep.runBranch cfg trace = some mid ∧ mid.Halted ∧
      mid.tapes.workTapeSymbols status = some true ∧
      (readTally (mid.tapes.workTapes cursor)).count = expectedCount ∧
      (readTally (mid.tapes.workTapes cursor)).total = expectedTotal
    (∃! trace, ∃ mid, passes trace mid) →
    (∀ trace mid, passes trace mid → (readTally (mid.tapes.workTapes cursor)).targetWeight =
      weight) →
    (∃! trace, ∃ out, accepts trace out) ∧
      ∀ trace out, accepts trace out →
        NativeLayerSweepReply layout out width weight := by
  intro m lift cursor expected checked start report qualifies accepts sound complete ready
    readTally passes unique readWeight
  have hdecode {mid : AuxPDA.Cfg m Bool Bool State input} {r}
      (hd : NativeLayerScanData (N := N) layout mid r seed flag) :
      readTally (mid.tapes.workTapes cursor) = r.tally := by
    change (layerRegistersOnTape (mid.tapes.workTapes cursor)).elim _ _ = _
    rw [hd.cursor_word, layerRegistersOnTape_eq]
    rfl
  have hpasses (r) (trace) (hr : qualifies r trace) :
      ∃ mid, passes trace mid ∧ readTally (mid.tapes.workTapes cursor) = r.tally := by
    obtain ⟨mid, hrun, hh, hs, hd, hc⟩ := hr
    obtain ⟨hn, ht⟩ : r.tally.count = expectedCount ∧ r.tally.total = expectedTotal := by
      simpa only [LayerTallyComparison.passes, Bool.and_eq_true, decide_eq_true_eq] using hc
    have he := hdecode hd
    exact ⟨mid, ⟨hrun, hh, hs, he ▸ hn, he ▸ ht⟩, he⟩
  obtain ⟨before, ⟨mid, hr, hh, hs, hn, ht⟩, hunique⟩ := unique
  obtain ⟨r, hd⟩ := ready before mid hr hh hs
  have hp : LayerTallyComparison.passes ⟨r, expectedCount, expectedTotal⟩ = true := by
    have he := hdecode hd
    simp [LayerTallyComparison.passes, ← he, hn, ht]
  obtain ⟨after, hafter, hdet⟩ := complete r before ⟨mid, hr, hh, hs, hd, hp⟩
  refine ⟨⟨before ++ (0 :: after), hafter, ?_⟩, ?_⟩
  · rintro trace ⟨out, hout⟩
    obtain ⟨b, a, r', rfl, hq, _⟩ := sound trace out hout
    obtain ⟨last, hl, _⟩ := hpasses r' b hq
    obtain rfl := hunique b ⟨last, hl⟩
    obtain rfl := hdet a out hout.1 hout.2.1
    rfl
  · intro trace out hout
    obtain ⟨b, a, r', _, hq, hreply⟩ := sound trace out hout
    obtain ⟨last, hl, he⟩ := hpasses r' b hq
    have hw := readWeight b last hl
    rw [he] at hw
    exact hw ▸ hreply

/-- Reserve one unary marker per cell of the reset radius. The extra digit covers
empty input as well as inputs with a nonempty binary length. -/
private def layerSweepResetMarker (factor length : ℕ) : List Bool :=
  List.replicate (factor * (length.size + 1)) true

private theorem layerSweepResetMarker_length_ge (factor length : ℕ) :
    factor * (length.log2 + 1) ≤ (layerSweepResetMarker factor length).length := by
  rw [layerSweepResetMarker, List.length_replicate]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_size _) _)

private theorem layerSweepResetMarker_length_le (factor length : ℕ) :
    (layerSweepResetMarker factor length).length ≤ 2 * factor * (length.log2 + 1) := by
  rw [layerSweepResetMarker, List.length_replicate]
  have hn := size_le_log2_add_one length
  calc
    _ ≤ factor * (2 * (length.log2 + 1)) := Nat.mul_le_mul_left factor (by omega)
    _ = _ := by ac_rfl

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerSweepResetMarker_inSpace {A : Type}
    (encA : A ↪ List Bool) (factor : ℕ) :
    ComputableInSpace (fun a => layerSweepResetMarker factor (encA a).length) encA encBits
      (fun a => (encA a).length.log2) := by
  let S (a : A) := (encA a).length.log2
  have hSize := budget_comp_linear natSize (inputLength encA)
  have hRadius : ComputableInSpace (fun a => factor * ((encA a).length.size + 1)) encA encNat S :=
    budget_natMul (budget_const factor) (budget_natAdd hSize (budget_const 1))
  have hBound : (fun a => factor * ((encA a).length.size + 1)) ≼ S := by
    refine ⟨2 * factor, fun a => ?_⟩
    simpa only [layerSweepResetMarker, List.length_replicate] using
      layerSweepResetMarker_length_le factor (encA a).length
  exact (budget_comp (of_inO ComputableInO.natToUnary) hRadius hBound).of_enc_eq fun _ => rfl

open AuxPDA AuxPDACompiler MultiTapeTM in
/-- A fixed counting AuxPDA loads a stored request and runs the checked layer sweep.
With an isolating seed and the correct tally, exactly one complete trace sets both
acceptance flags and supplies the target's minimum weight. The resource bounds include
the loader and apply to every branch. The returned words fit in the same entry budget,
and the replay status tape has no contents outside the stated logarithmic window. -/
private theorem exists_compiledNativeLayerScan {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    let depth := depthConstant timeFactor timeDegree
    let bound (n : ℕ) := compiledLayerWeightBound (count n) depth
    ∃ (core capacity : ℕ) (layout : ReplayVisitLayout core) (Control : Type)
      (machine : CountingAuxPDA (core + 2 + 4 + capacity + 1) Bool Bool Control)
      (clock : ℕ → ℕ) (spaceFactor wordFactor : ℕ),
      let m := core + 2 + 4 + capacity
      let lift := layerAppendEmbedding m
      let status := lift (layerReplayTapes core capacity layout.gate.status)
      let replyWidth (a : A) := Nat.mul wordFactor (Nat.succ (Nat.log2 (encA a).length))
      Finite Control ∧ Cslib.PolynomiallyBounded clock ∧
        ComputableInSpace (fun a => layerSweepResetMarker spaceFactor (n a)) encA encBits
          (fun a => (n a).log2) ∧
        ∀ (a : A) (level : ℕ) (target : LayerGate (C a) level)
          (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool)
          (expectedCount expectedTotal : ℕ) (incoming : Fin 6 → List Bool),
          expectedCount ≤ count (n a) → expectedTotal ≤ count (n a) * bound (n a) →
          let request : LayerSweepRequest :=
            ⟨count (n a), level, target.val.val, List.ofFn seed, expectedCount, expectedTotal⟩
          let start := Sequential.start machine (layerSweepLoadEntry layout incoming)
          let w := (C a).generatedGateWeight seed
          let reference := LayerTranscript.minimum (C a) level w
          let result (trace : List ℕ) (out : AuxPDA.Cfg (m + 1) Bool Bool Control (encA a)) :=
            machine.runBranch start trace = some out ∧ out.Halted ∧
              out.tapes.workTapeSymbols status = some true ∧
              out.tapes.workTapeSymbols (Fin.last m) = some true
          incoming 5 = encLayerSweepRequest request →
          (∀ slot, slot ≠ 5 → (incoming slot).length ≤ 3 * replyWidth a) →
          (encLayerSweepRequest request).length ≤ 3 * replyWidth a ∧
          machine.HaltsWithin (clock (n a)) start ∧
            (∀ trace out, machine.runBranch start trace = some out →
              ∀ i, |out.tapes.workTapePos i| ≤ (spaceFactor * ((n a).log2 + 1) : ℕ)) ∧
            (∀ trace out, result trace out →
              (∃ weight, NativeLayerSweepReply layout out (replyWidth a) weight) ∧
              ∀ cell, ((layerSweepResetMarker spaceFactor (n a)).length : ℤ) < |cell| →
                out.tapes.workTapes status cell = none) ∧
            ((∀ g : LayerGate (C a) level, (C a).Eval g.val →
              ∃! p : ProofTree (C a) g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
              expectedCount = reference.selected.card →
              expectedTotal = ∑ g ∈ reference.selected, reference.weightAt w g →
              (∃! trace, ∃ out, result trace out) ∧
              ∀ trace out, result trace out →
                NativeLayerSweepReply layout out
                  (replyWidth a) ((reference target).map (ProofTree.weight w))) := by
  intro n s t count C depth bound
  let const := Cslib.PolynomiallyBounded.const
  let layers (n : ℕ) := 2 * compiledRounds (t n) + 4
  have hcount : Cslib.PolynomiallyBounded count :=
    compileAuxPDA_gateCount_polynomiallyBounded mStack mState k spaceWindow timeFactor timeDegree
  have hbound : Cslib.PolynomiallyBounded bound := compiledLayerWeightBound_poly hcount depth
  have htime : Cslib.PolynomiallyBounded t :=
    (const timeFactor).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow timeDegree)
  have hlayers : Cslib.PolynomiallyBounded layers := by
    apply ((const 12).mul (((const 4).mul htime).add (const 4))).add (const 4) |>.mono_of_le
    intro n
    have h := Nat.log2_le_self (4 * t n + 3)
    change 2 * (6 * ((4 * t n + 3).log2 + 1)) + 4 ≤ 12 * (4 * t n + 4) + 4
    omega
  obtain ⟨factor, hwidth⟩ := exists_compiledLayerWordFactor count bound layers hcount hbound hlayers
  obtain ⟨kw, ki, ko, Qw, Qi, Qo, fw, fi, fo, weightTM, kindTM, orTM,
    replayClock, replaySpace, replayClockPoly, runRoot⟩ :=
      exists_compiledReplayRoot (encA := encA) M eStack eState spaceWindow timeFactor timeDegree
  obtain ⟨kc, ks, kz, kr, km, Qc, Qs, Qz, Qr, Qm, fc, fs, fz, fr, fm, cursorTM, skipTM,
    resetTM, recordTM, moreTM, queryClock, querySpace, queryClockPoly, runQueries⟩ :=
      exists_compiledLayerQueries encA M eStack eState spaceWindow timeFactor timeDegree factor
  obtain ⟨kt, Qt, ft, closeTM, closeSteps, closeDegree, closeSpace, runClose⟩ :=
    exists_layerTallyComparisonQuery encA (3 * factor + 1)
  obtain ⟨loadWork, entryQuery, loadClock, loadSpace, loadOutput, loadClockPoly, runLoader⟩ :=
    exists_layerSweepEntryQueries encA (3 * factor)
  let capacity := kc + ks + kz + kr + km + kt + loadWork
  let query (slot : Fin 6) : LayerSweepEntryQuery capacity :=
    { entryQuery slot with fits := (entryQuery slot).fits.trans (Nat.le_add_left _ _) }
  have hc : kc ≤ capacity := by dsimp [capacity]; omega
  have hs : ks ≤ capacity := by dsimp [capacity]; omega
  have hz : kz ≤ capacity := by dsimp [capacity]; omega
  have hr : kr ≤ capacity := by dsimp [capacity]; omega
  have hm : km ≤ capacity := by dsimp [capacity]; omega
  have ht : kt ≤ capacity := by dsimp [capacity]; omega
  let m := replayWorkTapes kw ki ko + 2 + 4 + capacity
  let width (n : ℕ) := factor * (n.log2 + 1)
  let pad (n : ℕ) := layerQueryPadding (width n)
  let sweepClock (n : ℕ) :=
    compiledLayerClock (count n) (width n) (queryClock n) (replayClock n)
  let closeClock (n : ℕ) := closeSteps * (n + 1) ^ closeDegree
  let clock (n : ℕ) := sweepClock n + (max (closeClock n + pad n) 1 + 1)
  let sweepFactor := replaySpace + 2 * querySpace + 2 * m + 288 * (factor + 1) + 3
  let radiusFactor := sweepFactor + closeSpace + (m + 1) + 96 * (factor + 1) + 1
  let loadWidthFactor := max (3 * factor) loadOutput
  let loadWidth (n : ℕ) := loadWidthFactor * (n.log2 + 1)
  let loadPadding (n : ℕ) := layerQueryPadding (loadWidth n)
  let callClock (n : ℕ) := 6 * (loadClock n + loadPadding n) + 1 + clock n
  let callFactor := max radiusFactor (loadSpace + (m + 1) + 96 * (loadWidthFactor + 1) + 2)
  let spaceFactor := (m + 1) * (2 * callFactor + 1)
  have hpad : Cslib.PolynomiallyBounded pad :=
    (const 96).mul ((Cslib.polynomiallyBounded_mul_log2_add_one factor).add (const 1))
  have hsweepClock : Cslib.PolynomiallyBounded sweepClock := by
    apply (hcount.mul ((((const 4).mul queryClockPoly).add replayClockPoly).add
      (((const 5).mul hpad).add (const 5)))).add (const 1) |>.mono_of_le
    intro n
    change count n * ((3 * queryClock n + replayClock n + 4 * pad n + 3) +
      (max (queryClock n + pad n) 1 + 1) + 1) + 1 ≤
      count n * (4 * queryClock n + replayClock n + (5 * pad n + 5)) + 1
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    have hp : 1 ≤ pad n := by dsimp [pad, layerQueryPadding]; omega
    omega
  have hcloseClock : Cslib.PolynomiallyBounded closeClock :=
    (const closeSteps).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow closeDegree)
  have hclock : Cslib.PolynomiallyBounded clock := by
    apply (hsweepClock.add ((hcloseClock.add hpad).add (const 2))).mono_of_le
    intro n
    change sweepClock n + (max (closeClock n + pad n) 1 + 1) ≤
      sweepClock n + (closeClock n + pad n + 2)
    omega
  have hLoadPad : Cslib.PolynomiallyBounded loadPadding :=
    (const 96).mul ((Cslib.polynomiallyBounded_mul_log2_add_one loadWidthFactor).add (const 1))
  have hCallClock : Cslib.PolynomiallyBounded callClock :=
    (((const 6).mul (loadClockPoly.add hLoadPad)).add (const 1)).add hclock
  let sweepRadius (n : ℕ) :=
    compiledLayerRadius (width n) (querySpace * (n.log2 + 1)) (replaySpace * (n.log2 + 1)) m
  let radius (n : ℕ) := max (sweepRadius n + 1)
    (sweepRadius n + closeSpace * (n.log2 + 1) + (m + 1 - (kt + 1 + 1)) + pad n)
  have hSweepRadius (n : ℕ) : radius n ≤ radiusFactor * (n.log2 + 1) := by
    let L := n.log2 + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have hp : pad n ≤ 96 * (factor + 1) * L := by
      change 96 * (factor * L + 1) ≤ 96 * (factor + 1) * L
      rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hL _)
    have hmL : m ≤ m * L := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hL
    have hSweep : sweepRadius n ≤ sweepFactor * L := by
      change max ((1 + replaySpace * L) + querySpace * L + m + 2 * pad n + 1 + 1)
        (((1 + replaySpace * L) + querySpace * L + m + 2 * pad n + 1) +
          querySpace * L + m + pad n) ≤ sweepFactor * L
      simp only [sweepFactor, Nat.add_mul, Nat.mul_assoc]
      rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at hp
      omega
    have hExtra : m + 1 - (kt + 1 + 1) ≤ (m + 1) * L :=
      (Nat.sub_le _ _).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m + 1) hL)
    change max (sweepRadius n + 1)
      (sweepRadius n + closeSpace * L + (m + 1 - (kt + 1 + 1)) + pad n) ≤ radiusFactor * L
    simp only [radiusFactor, Nat.add_mul, Nat.one_mul]
    omega
  let callRadius (n : ℕ) := max
    (1 + loadSpace * (n.log2 + 1) + (m + 1) + loadPadding n + 1) (radius n)
  have hspace (n : ℕ) : (m + 1) * (2 * callRadius n + 1) ≤ spaceFactor * (n.log2 + 1) := by
    let L := n.log2 + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have hTape : m + 1 ≤ (m + 1) * L := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m + 1) hL
    have hPad : loadPadding n ≤ 96 * (loadWidthFactor + 1) * L := by
      change 96 * (loadWidthFactor * L + 1) ≤ 96 * (loadWidthFactor + 1) * L
      rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hL _)
    have hLeft :
        1 + loadSpace * L + (m + 1) + loadPadding n + 1 ≤
          (loadSpace + (m + 1) + 96 * (loadWidthFactor + 1) + 2) * L := by
      calc
        _ ≤ L + loadSpace * L + (m + 1) * L + 96 * (loadWidthFactor + 1) * L + L :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hL le_rfl) hTape) hPad) hL
        _ = _ := by simp only [Nat.add_mul]; omega
    have hRadius : callRadius n ≤ callFactor * L :=
      max_le (hLeft.trans (Nat.mul_le_mul_right L (le_max_right _ _)))
        ((hSweepRadius n).trans (Nat.mul_le_mul_right L (le_max_left _ _)))
    change (m + 1) * (2 * callRadius n + 1) ≤ (m + 1) * (2 * callFactor + 1) * L
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  let _ : Finite Qw := fw
  let _ : Finite Qi := fi
  let _ : Finite Qo := fo
  let _ : Finite Qc := fc
  let _ : Finite Qs := fs
  let _ : Finite Qz := fz
  let _ : Finite Qr := fr
  let _ : Finite Qm := fm
  let _ : Finite Qt := ft
  let core := replayWorkTapes kw ki ko
  let layout := compiledReplayLayout kw ki ko
  let replay := (startReplayStack layout.gate.frame).seq
    ((compiledReplayVisit weightTM kindTM orTM).repeatWhile (replayLoopGuard layout.gate))
  let gate := (nativeLayerScanGate replay layout cursorTM skipTM resetTM recordTM hc hs hz hr).2
  let body := nativeLayerScanBody gate layout.gate.status moreTM hm
  let scan := nativeLayerScan replay layout cursorTM skipTM resetTM recordTM moreTM hc hs hz hr hm
  let status := layerReplayTapes core capacity layout.gate.status
  let machine := checkedNativeLayerSweep scan.2 status closeTM ht
  let _ : Finite (layerMachineState (compiledReplayVisit weightTM kindTM orTM)) :=
    compiledReplayVisit_finite weightTM kindTM orTM
  let _ : Finite (layerMachineState replay) := by
    change Finite ((Unit ⊕ RewindWorkState) ⊕
      Option (layerMachineState (compiledReplayVisit weightTM kindTM orTM)))
    infer_instance
  let _ : Finite scan.1 :=
    nativeLayerScan_finite replay layout cursorTM skipTM resetTM recordTM moreTM hc hs hz hr hm
  let _ : Finite (layerMachineState machine) :=
    checkedNativeLayerSweep_finite scan.2 status closeTM ht
  let loader := loadNativeLayerSweep layout query
  let _ : Finite loader.1 := loadNativeLayerSweep_finite layout query
  let call := loader.2.seq machine
  refine ⟨core, capacity, layout, layerMachineState call, call, callClock, spaceFactor, factor,
    inferInstanceAs (Finite (loader.1 ⊕ layerMachineState machine)), hCallClock,
    layerSweepResetMarker_inSpace encA spaceFactor, ?_⟩
  intro a level target seed expectedCount expectedTotal incoming hCount hTotal
    request start w reference result hRequest hIncoming
  let length := n a
  let cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) (encA a) :=
    initialNativeLayerScan layout request.limit request.level request.target request.seed
  let expected := request.entryWord .expectedTally
  have hcfg := initialNativeLayerScan_ready (input := encA a) (capacity := capacity)
    (S := layerMachineState body) layout target (List.ofFn seed) (bound length)
  let readWidth := replayWeightWordWidth (count length) (bound length)
  have hdepth (g : Fin (count length)) :
      (C a).andLevel g ≤ depth * ((count length).log2 + 1) :=
    compileAuxPDA_andLevel_le_log_gateCount M eStack eState (encA a) _ _ timeFactor timeDegree
      le_rfl g
  have hlevel : level ≤ layers length := target.property ▸
    compiledLayer_index_le M eStack eState (encA a) (s length) (t length) target.val
  obtain ⟨hcountSize, hweightWidth, hTallyWidth, hregWidth⟩ := hwidth length
  obtain ⟨checkCursor, checkSkip, checkReset, checkRecord, checkMore⟩ := runQueries a
  obtain ⟨hsweep, hprefix, hfinal, hresult⟩ := compiledLayerScan_of_width weightTM kindTM orTM
    cursorTM skipTM resetTM recordTM moreTM hc hs hz hr hm (C a) w target (List.ofFn seed)
    (bound length) readWidth (width length) (queryClock length)
    (querySpace * (length.log2 + 1)) (replayClock length) (replaySpace * (length.log2 + 1))
    hcountSize (fun g p => generatedProofTree_weight_le (C a) depth hdepth seed p)
    (fun r hlimit hlayer htarget hb =>
      hregWidth r hlimit (hlayer.symm ▸ hlevel) (htarget.symm ▸ target.val.isLt) hb)
    (fun total hb => (length_encReplayWeightState_le seed hb).trans hweightWidth)
    checkCursor checkSkip checkReset checkRecord checkMore
    (fun g root hready hstate hword => compiledLayerRoot_at_entry weightTM kindTM orTM
      (C a) g w (List.ofFn seed) (bound length) readWidth (replayClock length)
      (replaySpace * (length.log2 + 1)) (runRoot a g seed) root hready hstate hword)
    cfg hcfg
  let L := length.log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hExpected : expected.length ≤ width length :=
    (layerExpectedTally_length_le hCount hTotal).trans hTallyWidth
  have hReady trace (mid : AuxPDA.Cfg m Bool Bool scan.1 (encA a))
      (hrun : scan.2.runBranch (Loop.check cfg) trace = some mid)
      (hh : mid.Halted) (hs : mid.tapes.workTapeSymbols status = some true) :
      ∃ r, NativeLayerScanData (N := count length) layout mid r (List.ofFn seed) (encBool false) ∧
        (encLayerScanRegisters r).length ≤ width length ∧
        (∃ total, nativeLayerHasWeight layout mid (List.ofFn seed) total ∧
          (encReplayWeightState ⟨List.ofFn seed, total⟩).length ≤ width length) ∧
        ReplayBufferedQuery closeTM (encA a) (encLayerTallyComparison ⟨r, expectedCount,
          expectedTotal⟩) (LayerTallyComparison.replyWord ⟨r, expectedCount, expectedTotal⟩)
          (closeClock length) (closeSpace * L) := by
    obtain ⟨final, r, rfl, hInv, hcursor⟩ := hfinal trace mid hrun hh hs
    have hflag : decide (r.cursor < r.limit) = false := by rw [hcursor, hInv.limit]; simp
    have hd := hInv.tapes.withState (none : Option scan.1)
    rw [hflag] at hd
    have hw := hregWidth r hInv.limit (hInv.layer.symm ▸ hlevel)
      (hInv.target_eq.symm ▸ target.val.isLt) hInv.bounded
    obtain ⟨total, hbound, hword⟩ := hInv.saved
    refine ⟨r, hd, hw, ⟨total, hword, (length_encReplayWeightState_le seed hbound).trans
      hweightWidth⟩, runClose _ a ?_⟩
    have hWord := layerTallyComparison_word_bounds ⟨r, expectedCount, expectedTotal⟩
      (width length) hw hExpected
    refine hWord.trans ?_
    change 3 * (factor * L) + 1 ≤ (3 * factor + 1) * L
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hFlagWidth : (encBool false).length ≤ width length := by
    rw [encBool_apply, List.length_singleton]
    exact (Nat.le_add_left 1 _).trans hTallyWidth
  obtain ⟨hTime, hHeads, hSound, hComplete⟩ :=
    checkedNativeLayerSweep_correct scan.2 status closeTM ht (Loop.check cfg)
      (List.ofFn seed) (encBool false) expectedCount expectedTotal
      (sweepClock length) (sweepRadius length) (closeClock length) (closeSpace * L)
      (width length) (compiledReplayLayout_cover kw ki ko) hcountSize hFlagWidth
      hsweep hprefix hReady hExpected
  let sweepStart := Sequential.start machine
    (request.initialCfg (input := encA a) (S := Unit) layout)
  have hStart : sweepStart = Sequential.left
      (runIfLayerStepSucceeded (layerAppendEmbedding m status) (closeNativeLayerScan closeTM ht))
      (appendLayerTallyTape (Loop.check cfg) expected) := by
    refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
    change some machine.q₀ = some (Sum.inl none)
    simp only [machine, checkedNativeLayerSweep, finishLayerStepIfSuccessful, seq_q₀]
    rfl
  have hRequestWidth : (encLayerSweepRequest request).length ≤ 3 * width length := by
    have hR := hregWidth (initialLayerScanRegisters (count length) level target.val.val) rfl
      hlevel target.val.isLt hcfg.bounded
    have hSeed := (length_encReplayWeightState_le seed (Nat.zero_le (bound length))).trans
      hweightWidth
    change (encLayerSweepRequest request).length ≤ 3 * width length
    refine request.length_le.trans (le_trans ?_ (show
      width length + width length + width length ≤ 3 * width length by omega))
    exact Nat.add_le_add (Nat.add_le_add hR hSeed) hExpected
  have hInputWidth : 3 * width length ≤ loadWidth length := by
    change 3 * (factor * L) ≤ loadWidthFactor * L
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right L (le_max_left _ _)
  have hEntryHeads :
      ∀ i, |(request.initialCfg (capacity := capacity) (S := Unit) layout
        (input := encA a)).tapes.workTapePos i| ≤ (1 : ℤ) :=
    appendLayerTallyTape_abs_workTapePos_le cfg expected hcfg.tapes.compiled_head_bound
  have hLoader := runLoader request a ((Nat.mul_assoc 3 factor L) ▸ hRequestWidth)
  have hIncomingWidth (slot : Fin 6) : (incoming slot).length ≤ loadWidth length := by
    by_cases he : slot = 5
    · rw [he, hRequest]
      exact hRequestWidth.trans hInputWidth
    · exact (hIncoming slot he).trans hInputWidth
  have hSweepTime : machine.HaltsWithin (clock length) sweepStart := by
    rw [hStart]
    exact hTime
  obtain ⟨hCallTime, hCallHeads, prefixTrace, hCallTrace⟩ :=
    loadNativeLayerSweep_then layout target query machine (List.ofFn seed)
      expectedCount expectedTotal incoming (loadClock length) (loadSpace * L) (loadWidth length) 1
      (clock length) (radius length) hRequest (hRequestWidth.trans hInputWidth) hIncomingWidth
      (fun slot => (hLoader slot).2.trans (Nat.mul_le_mul_right L (le_max_right _ _)))
      hEntryHeads (fun slot => (hLoader slot).1) hSweepTime
      (fun trace out hr => hHeads trace out (hStart ▸ hr))
  have hCallTail (trace out) (hOut : result trace out) :
      ∃ suffix reply, trace = prefixTrace ++ suffix ∧
        machine.runBranch sweepStart suffix = some reply ∧ reply.Halted ∧
        reply.tapes.workTapeSymbols (layerAppendEmbedding m status) = some true ∧
        reply.tapes.workTapeSymbols (Fin.last m) = some true ∧ Sequential.right reply = out := by
    obtain ⟨suffix, reply, he, hr, hh, rfl⟩ := (hCallTrace trace out hOut.2.1).mp hOut.1
    exact ⟨suffix, reply, he, hr, hh, hOut.2.2.1, hOut.2.2.2, rfl⟩
  have hRadius : callRadius length ≤ spaceFactor * L := calc
    callRadius length ≤ 2 * callRadius length + 1 := by omega
    _ = 1 * (2 * callRadius length + 1) := (Nat.one_mul _).symm
    _ ≤ (m + 1) * (2 * callRadius length + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_pos m)
    _ ≤ spaceFactor * L := hspace length
  refine ⟨hRequestWidth, hCallTime, ?_, ?_, ?_⟩
  · intro trace out hr i
    exact (hCallHeads trace out hr i).trans (Int.ofNat_le.mpr hRadius)
  · intro trace out hOut
    constructor
    · obtain ⟨tail, readback, _, hb, hd, hs, hq, rfl⟩ := hCallTail trace out hOut
      obtain ⟨_, _, r, _, _, hw⟩ := hSound tail readback (hStart ▸ hb) hd ⟨hs, hq⟩
      exact ⟨r.tally.targetWeight, hw.word, hw.width_le, hw.workspace⟩
    · intro cell hCell
      let tape := layerSweepStatusTape layout capacity
      have hMarker := hRadius.trans (layerSweepResetMarker_length_ge spaceFactor length)
      have hall : ∀ initialTrace reached, call.runBranch start initialTrace = some reached →
          cell ≠ reached.tapes.workTapePos tape := by
        intro initialTrace reached hr he
        have hp := (hCallHeads initialTrace reached hr tape).trans (Int.ofNat_le.mpr hMarker)
        rw [← he] at hp
        exact (not_le_of_gt hCell) hp
      change out.tapes.workTapes tape cell = none
      rw [call.runBranch_workTapes_eq_of_unvisited hOut.1 tape cell hall]
      change (layerSweepLoadEntry (input := encA a) layout incoming).tapes.workTapes tape cell =
        none
      rw [(layerSweepLoadEntry_status layout incoming).1, encBool_apply, tapeOfList_eq_none_iff]
      have hnonzero : cell ≠ 0 := by
        intro hc
        rw [hc, abs_zero] at hCell
        exact (not_lt_of_ge (Int.natCast_nonneg _)) hCell
      simp only [List.length_singleton]
      omega
  · intro hIso heCount heTotal
    obtain ⟨hUnique, hWeight⟩ := hresult hIso
    have hRealized := checkedNativeLayerSweep_unique (N := count length) (layout := layout)
      scan.2 status closeTM ht (Loop.check cfg)
      (List.ofFn seed) (encBool false) expectedCount expectedTotal (width length)
      ((reference target).map (ProofTree.weight w))
      (fun trace out hOut => hSound trace out hOut.1 hOut.2.1 hOut.2.2) hComplete
      (fun trace mid hr hh hs => by
        obtain ⟨r, hd, _, _, _⟩ := hReady trace mid hr hh hs
        exact ⟨r, hd⟩)
      (by simpa only [heCount, heTotal] using hUnique)
      (by simpa only [heCount, heTotal] using hWeight)
    obtain ⟨⟨suffix, ⟨reply, hr, hh, hStatus, hReply⟩, unique⟩, reads⟩ := hRealized
    have hHalted : (Sequential.right (First := loader.1) reply).Halted := by
      change reply.tapes.state = none at hh
      change Option.map Sum.inr reply.tapes.state = none
      rw [hh]
      rfl
    refine ⟨⟨prefixTrace ++ suffix, ⟨Sequential.right reply, ?_, hHalted, hStatus, hReply⟩,
      ?_⟩, ?_⟩
    · have hSweepRun : machine.runBranch sweepStart suffix = some reply := by
        rw [hStart]
        exact hr
      exact (hCallTrace _ _ hHalted).mpr ⟨suffix, reply, rfl, hSweepRun, hh, rfl⟩
    · rintro trace ⟨out, hOut⟩
      obtain ⟨tail, readback, rfl, hb, hd, hs, hq, _⟩ := hCallTail trace out hOut
      exact congrArg (prefixTrace ++ ·) (unique tail ⟨readback, hStart ▸ hb, hd, hs, hq⟩)
    · intro trace out hOut
      obtain ⟨tail, readback, _, hb, hd, hs, hq, rfl⟩ := hCallTail trace out hOut
      obtain ⟨hword, hwidth, hworkspace⟩ := reads tail readback ⟨hStart ▸ hb, hd, hs, hq⟩
      exact ⟨hword, hwidth, hworkspace⟩

private abbrev layerSweepScratchEmbedding (m scratch : ℕ) : Fin (m + 1) ↪ Fin (m + 1 + scratch) :=
  Fin.castLEEmb (Nat.le_add_right _ _)

open MultiTapeTM in
/-- The sweep uses the lower tapes. Any installer scratch tapes above it stay blank. -/
private def padLayerSweepWorkspace {m : ℕ} {S : Type} (scratch : ℕ)
    (cfg : AuxPDA.Cfg (m + 1) Bool Bool S input) :
    AuxPDA.Cfg (m + 1 + scratch) Bool Bool S input :=
  cfg.embedTapes (layerSweepScratchEmbedding m scratch) (fun _ _ => none) (fun _ => 0)

private def layerSweepMarkerTape (m scratch : ℕ) : Fin (scratch + 1) → Fin (m + 1 + scratch) :=
  Fin.lastCases (layerSweepScratchEmbedding m scratch (Fin.last m))
    (fun j => ⟨m + 1 + j.val, Nat.add_lt_add_left j.isLt _⟩)

/-- Place the writer's last tape on the persistent marker and its other tapes above
the sweep's workspace. -/
private def layerSweepMarkerEmbedding (m scratch : ℕ) : Fin (scratch + 1) ↪ Fin (m + 1 + scratch) :=
  ⟨layerSweepMarkerTape m scratch, by
    intro i j h
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j =>
        have he := congrArg Fin.val h
        simp only [layerSweepMarkerTape, Fin.lastCases_last, Fin.lastCases_castSucc] at he
        change m = m + 1 + j.val at he
        exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m)
          (Nat.le_add_right (m + 1) j.val)) he).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        have he := congrArg Fin.val h
        simp only [layerSweepMarkerTape, Fin.lastCases_last, Fin.lastCases_castSucc] at he
        change m + 1 + i.val = m at he
        exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m)
          (Nat.le_add_right (m + 1) i.val)) he.symm).elim
      | cast j =>
        have he := congrArg Fin.val h
        simp only [layerSweepMarkerTape, Fin.lastCases_castSucc] at he
        change m + 1 + i.val = m + 1 + j.val at he
        exact congrArg Fin.castSucc (Fin.ext (Nat.add_left_cancel he))⟩

open MultiTapeTM in
private theorem layerSweepMarkerEmbedding_embed
    {m scratch : ℕ} {S Q : Type} (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hInput : cfg.tapes.inputPos = 0) (state : Option Q) (word : List Bool) :
    let e := layerSweepMarkerEmbedding m scratch
    let before := padLayerSweepWorkspace scratch (appendLayerTallyTape cfg [])
    let target := padLayerSweepWorkspace scratch (appendLayerTallyTape cfg word)
    let writerCfg : AuxPDA.Cfg (scratch + 1) Bool Bool Q input :=
      ⟨wordsCfgAt input 0 state (Function.update (fun _ => []) (Fin.last scratch) word)
        cfg.tapes.output, cfg.stack⟩
    writerCfg.embedTapes e before.tapes.workTapes before.tapes.workTapePos =
      ⟨target.tapes.withState state, cfg.stack⟩ := by
  intro e before target writerCfg
  let pad := layerSweepScratchEmbedding m scratch
  let lift := layerAppendEmbedding m
  let prepared := appendLayerTallyTape cfg word
  have hRead (j : Fin (m + 1)) : target.tapes.workTapes (pad j) = prepared.tapes.workTapes j :=
    embed_workTapes_embed pad prepared.tapes _ _ _
  have hPos (j : Fin (m + 1)) : target.tapes.workTapePos (pad j) = prepared.tapes.workTapePos j :=
    embed_workTapePos_embed pad prepared.tapes _ _ _
  have hLast : e (Fin.last scratch) = pad (Fin.last m) := by
    change layerSweepMarkerTape m scratch (Fin.last scratch) = _
    rw [layerSweepMarkerTape, Fin.lastCases_last]
  have hCast (j : Fin scratch) : (e j.castSucc).val = m + 1 + j.val := by
    change (layerSweepMarkerTape m scratch j.castSucc).val = _
    rw [layerSweepMarkerTape, Fin.lastCases_castSucc]
  have hUpper (j : Fin scratch) : e j.castSucc ∉ Set.range pad := by
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    rw [hCast] at hv
    change i.val = m + 1 + j.val at hv
    have := i.isLt
    omega
  have hLower (i) (hi : i ∉ Set.range e) : ∃ j : Fin m, pad (lift j) = i := by
    have hlt : i.val < m := by
      by_contra! hge
      by_cases he : i.val = m
      · exact hi ⟨Fin.last scratch, hLast.trans (Fin.ext he.symm)⟩
      · let j : Fin scratch := ⟨i.val - (m + 1), by have := i.isLt; omega⟩
        have hj : i.val = m + 1 + j.val := by dsimp only [j]; omega
        exact hi ⟨j.castSucc, Fin.ext ((hCast j).trans hj.symm)⟩
    exact ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
  let embedded := writerCfg.embedTapes e before.tapes.workTapes before.tapes.workTapePos
  change embedded = _
  refine AuxPDA.Cfg.ext (Cfg.ext rfl ?_ ?_ ?_ rfl) rfl
  · change 0 = cfg.tapes.inputPos
    exact hInput.symm
  · funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [show embedded.tapes.workTapes (e j) = writerCfg.tapes.workTapes j from
        embed_workTapes_embed e _ _ _ _]
      induction j using Fin.lastCases with
      | last =>
        rw [hLast]
        change tapeOfList (Function.update (fun _ => []) (Fin.last scratch) word
          (Fin.last scratch)) = target.tapes.workTapes (pad (Fin.last m))
        rw [Function.update_self, hRead]
        exact (appendLayerTallyTape_last cfg word).1.symm
      | cast j =>
        change tapeOfList (Function.update (fun _ => []) (Fin.last scratch) word j.castSucc) =
          target.tapes.workTapes (e j.castSucc)
        rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
        have hz := embed_workTapes_of_notMem_range pad prepared.tapes (fun _ _ => none)
          (fun _ => 0) (hUpper j)
        change target.tapes.workTapes (e j.castSucc) = _ at hz
        simpa only [tapeOfList_nil] using hz.symm
    · rw [show embedded.tapes.workTapes i = before.tapes.workTapes i from
        embed_workTapes_of_notMem_range e _ _ _ hi]
      obtain ⟨j, rfl⟩ := hLower i hi
      have hb : before.tapes.workTapes (pad (lift j)) = cfg.tapes.workTapes j :=
        (embed_workTapes_embed pad (appendLayerTallyTape cfg []).tapes _ _ _).trans
          (embed_workTapes_embed lift cfg.tapes _ _ _)
      exact hb.trans ((hRead (lift j)).trans (embed_workTapes_embed lift cfg.tapes _ _ _)).symm
  · funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [show embedded.tapes.workTapePos (e j) = 0 from embed_workTapePos_embed e _ _ _ _]
      induction j using Fin.lastCases with
      | last =>
        rw [hLast]
        change 0 = target.tapes.workTapePos (pad (Fin.last m))
        rw [hPos]
        exact (appendLayerTallyTape_last cfg word).2.symm
      | cast j =>
        exact (embed_workTapePos_of_notMem_range pad prepared.tapes (fun _ _ => none)
          (fun _ => 0) (hUpper j)).symm
    · rw [show embedded.tapes.workTapePos i = before.tapes.workTapePos i from
        embed_workTapePos_of_notMem_range e _ _ _ hi]
      rfl

open MultiTapeTM in
/-- Write the input-dependent word directly into the marker slot and clear the writer's
scratch tapes. The existing sweep registers are preserved exactly. -/
private theorem exists_layerSweepMarkerWriter {A : Type} {encA : A ↪ List Bool}
    {marker : A → List Bool} (m : ℕ)
    (hmarker : ComputableInSpace marker encA encBits (fun a => (encA a).length.log2)) :
    ∃ (scratch : ℕ) (Q : Type)
      (writer : CountingAuxPDA (m + 1 + scratch) Bool Bool Q)
      (clock : ℕ → ℕ) (spaceFactor : ℕ),
      Finite Q ∧ Cslib.PolynomiallyBounded clock ∧
      (∀ {input : List Bool} (cfg : AuxPDA.Cfg (m + 1 + scratch) Bool Bool Q input),
        (writer.actions cfg).length ≤ 1) ∧
      ∀ (a : A) (S : Type) (cfg : AuxPDA.Cfg m Bool Bool S (encA a))
        (radius : ℕ), cfg.tapes.inputPos = 0 →
        (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        let start := Sequential.start writer
          (padLayerSweepWorkspace scratch (appendLayerTallyTape cfg []))
        let done := padLayerSweepWorkspace scratch (appendLayerTallyTape cfg (marker a))
        writer.HaltsWithin (clock (encA a).length) start ∧
          (∃ trace, writer.runBranch start trace = some ⟨done.tapes.withState none, done.stack⟩) ∧
          ∀ trace reached, writer.runBranch start trace = some reached →
            ∀ i, |reached.tapes.workTapePos i| ≤
              (max radius (spaceFactor * ((encA a).length.log2 + 1)) : ℕ) := by
  obtain ⟨scratch, Q, raw, clock, spaceFactor, hFinite, hPoly, hDet, hRun⟩ :=
    exists_logspaceWordWriter (Stack := Bool) hmarker
  let e := layerSweepMarkerEmbedding m scratch
  let writer := raw.extendTapes e
  have hExtendDet {input : List Bool} (cfg : AuxPDA.Cfg (m + 1 + scratch) Bool Bool Q input) :
      (writer.actions cfg).length ≤ 1 := by
    have h := hDet (⟨viewCfg e cfg.tapes, cfg.stack⟩ : AuxPDA.Cfg (scratch + 1) Bool Bool Q input)
    cases hs : cfg.tapes.state with
    | none => simp [actions, hs]
    | some q =>
      have hv : (viewCfg e cfg.tapes).state = some q := hs
      simp only [actions, hv] at h
      simp only [writer, CountingAuxPDA.extendTapes, actions, hs, List.length_map]
      exact h
  refine ⟨scratch, Q, writer, clock, spaceFactor, hFinite, hPoly, hExtendDet, ?_⟩
  intro a S cfg radius hin hheads start done
  let before := padLayerSweepWorkspace scratch (appendLayerTallyTape cfg [])
  let small : AuxPDA.Cfg (scratch + 1) Bool Bool Q (encA a) :=
    ⟨wordsCfgAt (encA a) 0 (some raw.q₀) (fun _ => []) cfg.tapes.output, cfg.stack⟩
  let finished : AuxPDA.Cfg (scratch + 1) Bool Bool Q (encA a) :=
    ⟨wordsCfgAt (encA a) 0 none (Function.update (fun _ => []) (Fin.last scratch) (marker a))
      cfg.tapes.output, cfg.stack⟩
  have hBlank : Function.update (fun _ : Fin (scratch + 1) => ([] : List Bool))
      (Fin.last scratch) [] = fun _ => [] :=
    Function.update_eq_self _ _
  have hEntry : small.embedTapes e before.tapes.workTapes before.tapes.workTapePos = start := by
    have h := layerSweepMarkerEmbedding_embed (scratch := scratch) cfg hin (some raw.q₀) []
    rw [hBlank] at h
    exact h
  have hDone : finished.embedTapes e before.tapes.workTapes before.tapes.workTapePos =
      ⟨done.tapes.withState none, done.stack⟩ :=
    layerSweepMarkerEmbedding_embed (scratch := scratch) cfg hin none (marker a)
  obtain ⟨hClock, ⟨trace, hTrace⟩, hSpace⟩ := hRun a cfg.stack cfg.tapes.output
  refine ⟨?_, ⟨trace, ?_⟩, ?_⟩
  · rw [← hEntry]
    exact hClock.embedTapes e before.tapes.workTapes before.tapes.workTapePos
  · rw [← hEntry]
    change (raw.extendTapes e).runBranch _ trace = _
    rw [runBranch_embedTapes]
    rw [show raw.runBranch small trace = some finished from hTrace, Option.map_some, hDone]
  · intro trace reached hr i
    rw [← hEntry] at hr
    change (raw.extendTapes e).runBranch _ _ = _ at hr
    rw [runBranch_embedTapes] at hr
    obtain ⟨r, hR, rfl⟩ := Option.map_eq_some_iff.mp hr
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      change |(embed e r.tapes _ _).workTapePos (e j)| ≤ _
      rw [embed_workTapePos_embed]
      exact (hSpace trace r hR j).trans (Int.ofNat_le.mpr (le_max_right _ _))
    · change |(embed e r.tapes _ _).workTapePos i| ≤ _
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
      let pad := layerSweepScratchEmbedding m scratch
      let base := appendLayerTallyTape cfg []
      have hs : |before.tapes.workTapePos i| ≤ (radius : ℤ) := by
        change |(embed pad base.tapes (fun _ _ => none) (fun _ => 0)).workTapePos i| ≤ _
        by_cases hx : i ∈ Set.range pad
        · obtain ⟨j, rfl⟩ := hx
          rw [embed_workTapePos_embed]
          exact appendLayerTallyTape_abs_workTapePos_le cfg [] hheads j
        · rw [embed_workTapePos_of_notMem_range _ _ _ _ hx]
          exact (abs_zero : |(0 : ℤ)| = 0) ▸ Int.natCast_nonneg _
      exact hs.trans (Int.ofNat_le.mpr (le_max_left _ _))

/-- Run the marker writer once, then enter the sweep on the same tapes. -/
private noncomputable def nativeLayerSweepFirstCall
    {m scratch : ℕ} {Init State : Type}
    (writer : CountingAuxPDA (m + 1 + scratch) Bool Bool Init)
    (sweep : CountingAuxPDA (m + 1) Bool Bool State) :=
  writer.seq (sweep.extendTapes (layerSweepScratchEmbedding m scratch))

open MultiTapeTM in
/-- A deterministic writer followed by a sweep on selected tapes. The writer establishes
the entry configuration. The sweep preserves all tapes outside its selected layout. -/
private theorem nativeLayerSweepAfterSetup_correct {small big : ℕ} {Cold Ready Init State : Type}
    (embedInto : Fin small ↪ Fin big) (extra : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (writer : CountingAuxPDA big Bool Bool Init) (sweep : CountingAuxPDA small Bool Bool State)
    (cold : AuxPDA.Cfg big Bool Bool Cold input) (marked : AuxPDA.Cfg small Bool Bool Ready input)
    (writerClock sweepClock radius : ℕ)
    (hExtra : ∀ i, |heads i| ≤ (radius : ℤ))
    (det : ∀ c : AuxPDA.Cfg big Bool Bool Init input, (writer.actions c).length ≤ 1) :
    let setup := Sequential.start writer cold
    let ready := Sequential.start sweep marked
    let loaded : AuxPDA.Cfg big Bool Bool Init input :=
      ⟨(marked.embedTapes embedInto extra heads).tapes.withState none, marked.stack⟩
    writer.HaltsWithin writerClock setup →
    (∃ trace, writer.runBranch setup trace = some loaded) →
    (∀ trace out, writer.runBranch setup trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    sweep.HaltsWithin sweepClock ready →
    (∀ trace out, sweep.runBranch ready trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    let program := writer.seq (sweep.extendTapes embedInto)
    let entry := Sequential.start program cold
    program.HaltsWithin (writerClock + sweepClock) entry ∧
      (∀ trace out, program.runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ∃ setupTrace, ∀ trace out, out.Halted →
        (program.runBranch entry trace = some out ↔
          ∃ tail reached, trace = setupTrace ++ tail ∧
            sweep.runBranch ready tail = some reached ∧ reached.Halted ∧
            out = Sequential.right (reached.embedTapes embedInto extra heads)) := by
  intro setup ready loaded hWriter ⟨setupTrace, hSetup⟩ hWriterHeads hSweep hSweepHeads
    program entry
  let extended := sweep.extendTapes embedInto
  let carry (c : AuxPDA.Cfg small Bool Bool State input) := c.embedTapes embedInto extra heads
  let readyLarge := carry ready
  have hEntry : entry = Sequential.left extended setup := by
    refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
    change some program.q₀ = some (Sum.inl writer.q₀)
    exact congrArg some (seq_q₀ writer extended)
  have hLoaded : Sequential.start extended loaded = readyLarge := rfl
  have hStop : loaded.Halted := rfl
  have hFinish : ∀ trace out, writer.runBranch setup trace = some out → out.Halted →
      out = loaded := by
    intro trace out hr hh
    have he := runBranch_unique_of_actions_length_le_one writer det hr hSetup hh hStop
    rw [he, hSetup] at hr
    exact Option.some.inj hr.symm
  have hLargeClock : extended.HaltsWithin sweepClock readyLarge :=
    hSweep.embedTapes embedInto extra heads
  have hRun (tail : List ℕ) :
      extended.runBranch readyLarge tail = (sweep.runBranch ready tail).map
        carry :=
    sweep.runBranch_embedTapes embedInto extra heads ready tail
  refine ⟨?_, ?_, setupTrace, ?_⟩
  · rw [hEntry]
    apply Sequential.haltsWithin_left writer extended hWriter
    intro trace out hr hh
    rw [hFinish trace out hr hh, hLoaded]
    exact hLargeClock
  · intro trace c hr
    rw [hEntry] at hr
    apply Sequential.runBranch_workTapePos writer extended setup
      (fun pos => ∀ i, |pos i| ≤ (radius : ℤ)) hWriterHeads _ hr
    intro before mid hb hh tail out ht
    rw [hFinish before mid hb hh, hLoaded, hRun] at ht
    obtain ⟨small, hs, rfl⟩ := Option.map_eq_some_iff.mp ht
    intro i
    change |(embed embedInto small.tapes extra heads).workTapePos i| ≤ _
    by_cases hi : i ∈ Set.range embedInto
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapePos_embed]
      exact hSweepHeads tail small hs j
    · rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
      exact hExtra i
  · intro trace out hh
    let final : AuxPDA.Cfg big Bool Bool State input :=
      ⟨out.tapes.withState none, out.stack⟩
    have hOut : Sequential.right (First := Init) final = out :=
      AuxPDA.Cfg.ext (Cfg.ext hh.symm rfl rfl rfl rfl) rfl
    constructor
    · intro hr
      rw [hEntry, ← hOut] at hr
      obtain ⟨tail, he, ht⟩ :=
        (Sequential.runBranch_eq_some_iff_after_deterministic_first writer extended det
          hSetup hStop final rfl trace).mp hr
      rw [hLoaded, hRun] at ht
      obtain ⟨small, hs, ht⟩ := Option.map_eq_some_iff.mp ht
      refine ⟨tail, small, he, hs, ?_, ?_⟩
      · have fh : final.Halted := rfl
        rw [← ht] at fh
        exact fh
      · exact hOut.symm.trans (congrArg (Sequential.right (First := Init)) ht.symm)
    · rintro ⟨tail, reached, rfl, hr, _, rfl⟩
      rw [hEntry]
      apply Sequential.runBranch_append writer extended hSetup hStop
      rw [hLoaded, hRun, hr, Option.map_some]

open MultiTapeTM in
/-- The first call has a fixed deterministic setup trace followed by exactly a trace
of the reusable sweep. Both phases obey the same bound on work-head positions. -/
private theorem nativeLayerSweepFirstCall_correct {m scratch : ℕ} {S Init State : Type}
    (writer : CountingAuxPDA (m + 1 + scratch) Bool Bool Init)
    (sweep : CountingAuxPDA (m + 1) Bool Bool State)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (marker : List Bool)
    (writerClock sweepClock radius : ℕ)
    (det : ∀ c : AuxPDA.Cfg (m + 1 + scratch) Bool Bool Init input,
      (writer.actions c).length ≤ 1) :
    let cold := padLayerSweepWorkspace scratch (appendLayerTallyTape cfg [])
    let marked := appendLayerTallyTape cfg marker
    let setup := Sequential.start writer cold
    let ready := Sequential.start sweep marked
    let loaded : AuxPDA.Cfg (m + 1 + scratch) Bool Bool Init input :=
      ⟨(padLayerSweepWorkspace scratch marked).tapes.withState none, cfg.stack⟩
    writer.HaltsWithin writerClock setup →
    (∃ trace, writer.runBranch setup trace = some loaded) →
    (∀ trace out, writer.runBranch setup trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    sweep.HaltsWithin sweepClock ready →
    (∀ trace out, sweep.runBranch ready trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    let first := nativeLayerSweepFirstCall writer sweep
    let entry := Sequential.start first cold
    first.HaltsWithin (writerClock + sweepClock) entry ∧
      (∀ trace out, first.runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ∃ setupTrace, ∀ trace out, out.Halted →
        (first.runBranch entry trace = some out ↔
          ∃ tail reached, trace = setupTrace ++ tail ∧
            sweep.runBranch ready tail = some reached ∧ reached.Halted ∧
            out = Sequential.right (padLayerSweepWorkspace scratch reached)) := by
  intro cold marked setup ready loaded hWriter hSetup hWriterHeads hSweep hSweepHeads first entry
  exact nativeLayerSweepAfterSetup_correct
    (layerSweepScratchEmbedding m scratch) (fun _ _ => none) (fun _ => 0)
    writer sweep cold marked writerClock sweepClock radius
    (fun _ => by simp) det hWriter hSetup hWriterHeads hSweep hSweepHeads

open MultiTapeTM in
private theorem layerSweepLoadEntry_replace {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (incoming : Fin 6 → List Bool)
    (slot : Fin 6) (word : List Bool) :
    let old := layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming
    let next := layerSweepLoadEntry (input := input) (capacity := capacity) layout
      (Function.update incoming slot word)
    next.tapes.workTapes = Function.update old.tapes.workTapes
      (layerSweepEntryDestination layout capacity slot) (tapeOfList word) := by
  intro old next
  let dest := layerSweepEntryDestination layout capacity
  let empty : LayerSweepRequest := ⟨0, 0, 0, [], 0, 0⟩
  funext tape
  by_cases ht : tape ∈ Set.range dest
  · obtain ⟨j, rfl⟩ := ht
    rw [show next.tapes.workTapes (dest j) = tapeOfList (Function.update incoming slot word j)
      from empty.loadingCfg_pending layout _ j (Nat.zero_le _)]
    by_cases hj : j = slot
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj,
        Function.update_of_ne ((layerSweepEntry_destination_injective layout).ne hj)]
      exact (empty.loadingCfg_pending layout incoming j (Nat.zero_le _)).symm
  · rw [Function.update_of_ne (fun h => ht ⟨slot, h.symm⟩)]
    exact (empty.loadingCfg_preserves layout _ 0 tape ht).trans
      (empty.loadingCfg_preserves layout incoming 0 tape ht).symm

open MultiTapeTM in
private theorem embed_workTapes_replace {a b : ℕ} {Symbol State : Type}
    {input : List Symbol} (e : Fin a ↪ Fin b) (old next : Cfg a Symbol State input)
    (extras : Fin b → ℤ → Option Symbol) (heads : Fin b → ℤ)
    (slot : Fin a) (word : ℤ → Option Symbol)
    (h : next.workTapes = Function.update old.workTapes slot word) :
    (embed e next extras heads).workTapes =
      Function.update (embed e old extras heads).workTapes (e slot) word := by
  funext tape
  by_cases ht : tape ∈ Set.range e
  · obtain ⟨j, rfl⟩ := ht
    rw [embed_workTapes_embed, h]
    by_cases hj : j = slot
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne (e.injective.ne hj),
        embed_workTapes_embed]
  · rw [embed_workTapes_of_notMem_range _ _ _ _ ht, Function.update_of_ne
      (fun he => ht ⟨slot, he.symm⟩), embed_workTapes_of_notMem_range _ _ _ _ ht]

private theorem replaceLayerSweepEntry_embedded {core capacity big : ℕ}
    (layout : ReplayVisitLayout core) (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (incoming : Fin 6 → List Bool) (marker : List Bool) (slot : Fin 6) (word : List Bool) :
    let lift := layerAppendEmbedding (core + 2 + 4 + capacity + 1)
    let old := layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming
    let next := layerSweepLoadEntry (input := input) (capacity := capacity) layout
      (Function.update incoming slot word)
    let before := (appendLayerTallyTape old marker).embedTapes pad extras heads
    let after := (appendLayerTallyTape next marker).embedTapes pad extras heads
    after.tapes.workTapes = Function.update before.tapes.workTapes
      (pad (lift (layerSweepEntryDestination layout capacity slot))) (tapeOfList word) := by
  intro lift old next before after
  let dest := layerSweepEntryDestination layout capacity slot
  let blank : Fin (core + 2 + 4 + capacity + 1 + 1) → ℤ := fun _ => 0
  have hwork := embed_workTapes_replace lift old.tapes next.tapes (fun _ => tapeOfList marker)
    blank dest (tapeOfList word) (layerSweepLoadEntry_replace layout incoming slot word)
  exact embed_workTapes_replace pad (appendLayerTallyTape old marker).tapes
    (appendLayerTallyTape next marker).tapes extras heads (lift dest) (tapeOfList word) hwork

open MultiTapeTM in
/-- Copy the request from a caller tape, then invoke the sweep with its marker retained. -/
private noncomputable def nativeLayerSweepNextCall {m big : ℕ} {S : Type}
    (pad : Fin (m + 1) ↪ Fin big) (copy : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (m + 1) Bool Bool S) :=
  (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (replaceWorkWord copy true))).seq
    (sweep.extendTapes pad)

open MultiTapeTM in
private theorem nativeLayerSweepNextCall_finite {m big : ℕ} {S : Type} [Finite S]
    (pad : Fin (m + 1) ↪ Fin big) (copy : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (m + 1) Bool Bool S) :
    Finite (layerMachineState (nativeLayerSweepNextCall pad copy sweep)) := by
  dsimp only [nativeLayerSweepNextCall, replaceWorkWord, layerMachineState]
  infer_instance

open MultiTapeTM in
private def NativeLayerSweepNextCallSpec {core capacity big : ℕ} {S : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (copy : Fin 3 ↪ Fin big)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S) (input : List Bool)
    (request : LayerSweepRequest) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (sweepClock copyWidth radius : ℕ) : Prop :=
  let raw := encLayerSweepRequest request
  let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
  let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout
    (Function.update incoming 5 raw)) marker
  let entry := Sequential.start sweep next
  let program := nativeLayerSweepNextCall pad copy sweep
  let start := Sequential.start program (old.embedTapes pad extras (fun _ => 0))
  let copyClock := 6 * copyWidth + 16
  Finite (layerMachineState program) ∧
  program.HaltsWithin (copyClock + sweepClock) start ∧
    (∀ trace out, program.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius + copyClock : ℕ)) ∧
    ∃ setupTrace, ∀ trace out, out.Halted →
      (program.runBranch start trace = some out ↔
        ∃ tail reached, trace = setupTrace ++ tail ∧
          sweep.runBranch entry tail = some reached ∧ reached.Halted ∧
          out = Sequential.right (reached.embedTapes pad extras (fun _ => 0)))

open MultiTapeTM in
/-- Install a request on a previously normalized sweep workspace and execute the next call.
The source and marker are preserved, and the deterministic copy only adds a fixed trace prefix.
The workspace bound includes both phases and applies to every valid prefix. -/
private theorem nativeLayerSweepNextCall_correct {core capacity big : ℕ}
    {S : Type} [Finite S]
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big) (copy : Fin 3 ↪ Fin big)
    (hDest : copy 0 = pad (layerAppendEmbedding _ (layerSweepEntryDestination layout capacity 5)))
    (hSource : copy 1 ∉ Set.range pad) (hScratch : copy 2 ∉ Set.range pad)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (request : LayerSweepRequest) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool)
    (hSourceWord : extras (copy 1) = tapeOfList (encLayerSweepRequest request))
    (hBlank : extras (copy 2) = tapeOfList [])
    (sweepClock copyWidth radius : ℕ)
    (hOld : (incoming 5).length ≤ copyWidth)
    (hNew : (encLayerSweepRequest request).length ≤ copyWidth) :
    let raw := encLayerSweepRequest request
    let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout
      (Function.update incoming 5 raw)) marker
    let entry := Sequential.start sweep next
    sweep.HaltsWithin sweepClock entry →
    (∀ trace out, sweep.runBranch entry trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    NativeLayerSweepNextCallSpec layout pad copy sweep input request incoming marker extras
      sweepClock copyWidth radius := by
  intro raw next entry hSweep hSweepHeads
  unfold NativeLayerSweepNextCallSpec
  intro _ old _ _ program start copyClock
  refine ⟨nativeLayerSweepNextCall_finite pad copy sweep, ?_⟩
  let m := core + 2 + 4 + capacity + 1
  let lift := layerAppendEmbedding m
  let slot := layerSweepEntryDestination layout capacity 5
  let base := layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming
  let cold := old.embedTapes pad extras (fun _ => 0)
  let loaded := next.embedTapes pad extras (fun _ => 0)
  let tm := replaceWorkWord copy true
  let writer := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
  let cost := (2 + 3 * ((incoming 5).length + 1) + 1) + (3 * raw.length + 10)
  have hInputWord : base.tapes.workTapes slot = tapeOfList (incoming 5) :=
    (⟨0, 0, 0, [], 0, 0⟩ : LayerSweepRequest).loadingCfg_pending layout incoming 5 (Nat.zero_le _)
  have hSlot : base.tapes.workTapePos slot = 0 :=
    (⟨0, 0, 0, [], 0, 0⟩ : LayerSweepRequest).initialCfg_targetHead layout 5
  have hData (i : Fin 3) :
      cold.tapes.workTapes (copy i) = tapeOfList (![incoming 5, raw, []] i) := by
    fin_cases i
    · change cold.tapes.workTapes (copy 0) = tapeOfList (incoming 5)
      rw [hDest]
      exact (embed_workTapes_embed pad old.tapes extras (fun _ => 0) _).trans
        ((embed_workTapes_embed lift base.tapes (fun _ => tapeOfList marker) (fun _ => 0)
          slot).trans hInputWord)
    · change (embed pad old.tapes extras (fun _ => 0)).workTapes (copy 1) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hSource]
      exact hSourceWord
    · change (embed pad old.tapes extras (fun _ => 0)).workTapes (copy 2) = _
      rw [embed_workTapes_of_notMem_range _ _ _ _ hScratch]
      exact hBlank
  have hPos (i : Fin 3) : cold.tapes.workTapePos (copy i) = 0 := by
    fin_cases i
    · change cold.tapes.workTapePos (copy 0) = 0
      rw [hDest]
      exact (embed_workTapePos_embed pad old.tapes extras (fun _ => 0) _).trans
        ((embed_workTapePos_embed lift base.tapes (fun _ => tapeOfList marker) (fun _ => 0)
          slot).trans hSlot)
    · exact embed_workTapePos_of_notMem_range pad old.tapes extras (fun _ => 0) hSource
    · exact embed_workTapePos_of_notMem_range pad old.tapes extras (fun _ => 0) hScratch
  have hLarge : loaded.tapes.workTapes =
      Function.update cold.tapes.workTapes (copy 0) (tapeOfList raw) := by
    rw [hDest]
    exact replaceLayerSweepEntry_embedded layout pad extras (fun _ => 0) incoming marker 5 raw
  let installed : Cfg big Bool Unit input := { cold.tapes with
    workTapes := Function.update cold.tapes.workTapes (copy 0) (tapeOfList raw) }
  have hFinish : installed = loaded.tapes := Cfg.ext rfl rfl hLarge.symm rfl rfl
  have hRun : tm.runFrom (cold.tapes.withState (some tm.q₀)) cost =
      loaded.tapes.withState none := by
    rw [← hFinish]
    exact (runsBetween_replaceWorkWord copy true cold.tapes (incoming 5) raw hData hPos).1
  let setup := Sequential.start writer cold
  let done : AuxPDA.Cfg big Bool Bool (layerMachineState writer) input :=
    ⟨loaded.tapes.withState none, loaded.stack⟩
  have hTraceRun : tm.runFrom setup.tapes cost = done.tapes := hRun
  have halted : (tm.runFrom setup.tapes cost).Halted := hTraceRun.symm ▸ (show done.Halted from rfl)
  obtain ⟨trace, ⟨hlen, hTrace⟩, _⟩ := existsUnique_runBranch_ofDeterministic tm setup cost halted
  rw [hTraceRun] at hTrace
  have hw : writer.runBranch setup trace = some done := hTrace
  have hCost : cost ≤ copyClock := by
    change raw.length ≤ copyWidth at hNew
    change (2 + 3 * ((incoming 5).length + 1) + 1) + (3 * raw.length + 10) ≤ 6 * copyWidth + 16
    omega
  have det := ofDeterministic_actions_length_le_one (Stack := Bool) tm (input := input)
  have hClock : writer.HaltsWithin copyClock setup :=
    (writer.haltsWithin_of_runBranch_of_actions_length_le_one det hw rfl).mono (hlen.trans hCost)
  have hSetupHeads (i) : |setup.tapes.workTapePos i| ≤ (radius : ℤ) := by
    change |(embed pad old.tapes extras (fun _ => 0)).workTapePos i| ≤ _
    by_cases hi : i ∈ Set.range pad
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapePos_embed]
      exact hSweepHeads [] entry rfl j
    · rw [embed_workTapePos_of_notMem_range _ _ _ _ hi, abs_zero]
      exact Int.natCast_nonneg _
  exact nativeLayerSweepAfterSetup_correct pad extras (fun _ => 0) writer sweep cold next
    copyClock sweepClock (radius + copyClock)
    (fun _ => (abs_zero : |(0 : ℤ)| = 0) ▸ Int.natCast_nonneg (radius + copyClock))
    det hClock ⟨trace, hw⟩
    (fun _ _ hr => abs_workTapePos_le_of_length_le hr hSetupHeads (hClock.length_le hr))
    hSweep fun tr out hr i =>
      (hSweepHeads tr out hr i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))

open MultiTapeTM in
private structure LayerSweepRequestWriterTapes {small big : ℕ} (k : ℕ)
    (pad : Fin small ↪ Fin big) (dest : Fin small) where
  /-- The work tapes, answer tape and virtual prefix of the buffered query. -/
  query : Fin (k + 1 + 1) ↪ Fin big
  /-- The prefix, the controller word and blank framing scratch. -/
  framing : Fin 3 ↪ Fin big
  /-- The request slot, answer source and blank replacement scratch. -/
  copy : Fin 3 ↪ Fin big
  shared_prefix : framing 0 = query (Fin.last (k + 1))
  work_separate : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing
  query_outside : ∀ i, query i ∉ Set.range pad
  framing_outside : ∀ i, framing i ∉ Set.range pad
  destination : copy 0 = pad dest
  answer : copy 1 = query (Fin.last k).castSucc
  scratch : copy 2 = framing 2

/-- A concrete writer layout using four tapes in addition to the query's work tapes.
The sweep's tapes are kept at their original indices. -/
private def LayerSweepRequestWriterTapes.appended (small k : ℕ) (dest : Fin small) :
    LayerSweepRequestWriterTapes k (Fin.castAddEmb (k + 1 + 1 + 2)) dest := by
  clear target
  let pad : Fin small ↪ Fin (small + (k + 1 + 1 + 2)) := Fin.castAddEmb (k + 1 + 1 + 2)
  let extra : Fin (k + 1 + 1 + 2) ↪ Fin (small + (k + 1 + 1 + 2)) := Fin.natAddEmb small
  let query : Fin (k + 1 + 1) ↪ Fin (small + (k + 1 + 1 + 2)) :=
    (Fin.castAddEmb 2).trans extra
  let high : Fin 3 ↪ Fin (k + 1 + 1 + 2) :=
    ⟨fun i => ⟨k + 1 + i.val, by have := i.isLt; omega⟩, fun _ _ h =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let framing := high.trans extra
  let slots := ![pad dest, query (Fin.last k).castSucc, framing 2]
  let indices := [dest.val, small + k, small + (k + 1 + 2)]
  have hSlots (i : Fin 3) : (slots i).val = indices[i.val]'i.isLt := by
    fin_cases i <;> rfl
  have hn : indices.Nodup := by
    have hd := dest.isLt
    simp [indices, List.nodup_cons]
    omega
  refine ⟨query, framing, ⟨slots, ?_⟩, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro i j e
    exact Fin.ext (hn.getElem_inj_iff.mp
      ((hSlots i).symm.trans ((congrArg Fin.val e).trans (hSlots j))))
  · intro i
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val hj
    change small + (k + 1 + j.val) = small + i.val at he
    have := i.isLt
    omega
  · intro i
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val hj
    change j.val = small + i.val at he
    have := j.isLt
    omega
  · intro i
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val hj
    change j.val = small + (k + 1 + i.val) at he
    have := j.isLt
    omega

open MultiTapeTM in
/-- Compute the request on the sweep's request tape, clear the temporary buffers,
and invoke the sweep while preserving the controller word and all other tapes. -/
private noncomputable def nativeLayerSweepRetargetCall {small big k : ℕ} {Q S : Type}
    (pad : Fin small ↪ Fin big) {dest : Fin small} (bank : LayerSweepRequestWriterTapes k pad dest)
    (tm : MultiTapeTM (k + 1) Bool Q) (sweep : CountingAuxPDA small Bool Bool S) :=
  (updateFramedReplayRegister tm bank.query bank.framing bank.copy).seq (sweep.extendTapes pad)

open MultiTapeTM in
private theorem nativeLayerSweepRetargetCall_finite {small big k : ℕ} {Q S : Type}
    [Finite Q] [Finite S] (pad : Fin small ↪ Fin big) {dest : Fin small}
    (bank : LayerSweepRequestWriterTapes k pad dest) (tm : MultiTapeTM (k + 1) Bool Q)
    (sweep : CountingAuxPDA small Bool Bool S) :
    Finite (layerMachineState (nativeLayerSweepRetargetCall pad bank tm sweep)) := by
  dsimp only [nativeLayerSweepRetargetCall, updateFramedReplayRegister, frameReplayQuery,
    layerMachineState]
  infer_instance

open MultiTapeTM in
private def LayerSweepRequestWriterReady {small big k : ℕ} {dest : Fin small}
    {pad : Fin small ↪ Fin big} (bank : LayerSweepRequestWriterTapes k pad dest)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ) (word : List Bool) : Prop :=
  (∀ i : Fin 3,
    extras (bank.framing i) = (fun z => tapeOfList (![[], word, []] i) (z - (![1, 0, 0] i : ℤ))) ∧
      heads (bank.framing i) = ![1, 0, 0] i) ∧
  ∀ i : Fin (k + 1), extras (bank.query i.castSucc) = (fun _ => none) ∧
    heads (bank.query i.castSucc) = 0

open MultiTapeTM in
private def NativeLayerSweepRetargetCallSpec {core capacity big k : ℕ} {Q S : Type}
    (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big)
    (bank : LayerSweepRequestWriterTapes k pad
      (layerAppendEmbedding _ (layerSweepEntryDestination layout capacity 5)))
    (tm : MultiTapeTM (k + 1) Bool Q)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (input : List Bool)
    (context : LayerSweepRequest) (child : ℕ) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (queryClock querySpace sweepClock width radius : ℕ) : Prop :=
  let request := encLayerSweepRequest (context.retarget child)
  let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout incoming) marker
  let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout
    (Function.update incoming 5 request)) marker
  let cold := old.embedTapes pad extras heads
  let entry := Sequential.start sweep next
  let program := nativeLayerSweepRetargetCall pad bank tm sweep
  let start := Sequential.start program cold
  let clock := queryClock + layerQueryPadding width
  let span := max 1 radius + querySpace + big + layerQueryPadding width
  Finite (layerMachineState program) ∧
  program.HaltsWithin (clock + sweepClock) start ∧
    (∀ trace out, program.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (span : ℤ)) ∧
    ∃ setupTrace, ∀ trace out, out.Halted →
      (program.runBranch start trace = some out ↔
        ∃ tail reached, trace = setupTrace ++ tail ∧
          sweep.runBranch entry tail = some reached ∧ reached.Halted ∧
          out = Sequential.right (reached.embedTapes pad extras heads))

open MultiTapeTM in
/-- Certified on-tape request generation and the resulting sweep share one exact
first-halting trace decomposition. The controller supplies the context and new child
as a word. The request-generating prefix preserves that word and the marker. -/
private theorem nativeLayerSweepRetargetCall_correct {core capacity big k : ℕ} {Q S : Type}
    [Finite Q] [Finite S] (layout : ReplayVisitLayout core)
    (pad : Fin (core + 2 + 4 + capacity + 1 + 1) ↪ Fin big)
    (bank : LayerSweepRequestWriterTapes k pad
      (layerAppendEmbedding _ (layerSweepEntryDestination layout capacity 5)))
    (tm : MultiTapeTM (k + 1) Bool Q)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (context : LayerSweepRequest) (child : ℕ) (incoming : Fin 6 → List Bool) (marker : List Bool)
    (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ)
    (queryClock querySpace sweepClock width radius : ℕ) :
    let word := encLayerSweepRetarget (child, context)
    let request := encLayerSweepRequest (context.retarget child)
    let next := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout
      (Function.update incoming 5 request)) marker
    let entry := Sequential.start sweep next
    word.length ≤ width → (incoming 5).length ≤ width →
    ReplayBufferedQuery tm input word request queryClock querySpace →
    (∀ i, |heads i| ≤ (radius : ℤ)) →
    LayerSweepRequestWriterReady bank extras heads word →
    sweep.HaltsWithin sweepClock entry →
    (∀ trace out, sweep.runBranch entry trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    NativeLayerSweepRetargetCallSpec layout pad bank tm sweep input context child incoming
      marker extras heads queryClock querySpace sweepClock width radius := by
  intro word request next entry hWord hOld hQuery hHeads hk hSweep hSweepHeads
  obtain ⟨hFraming, hScratch⟩ := hk
  unfold NativeLayerSweepRetargetCallSpec
  intro _ old _ cold _ program start clock span
  refine ⟨nativeLayerSweepRetargetCall_finite pad bank tm sweep, ?_⟩
  let m := core + 2 + 4 + capacity + 1
  let lift := layerAppendEmbedding m
  let dest := layerSweepEntryDestination layout capacity 5
  let base := layerSweepLoadEntry (input := input) (capacity := capacity) layout incoming
  let writer := updateFramedReplayRegister tm bank.query bank.framing bank.copy
  let work := Function.update cold.tapes.workTapes (bank.copy 0) (tapeOfList request)
  let ready := next.embedTapes pad extras heads
  have hRegister : bank.copy 0 ∉ Set.range bank.query := by
    rintro ⟨j, hj⟩
    exact bank.query_outside j ⟨lift dest, bank.destination.symm.trans hj.symm⟩
  have hDestWord : cold.tapes.workTapes (bank.copy 0) = tapeOfList (incoming 5) := by
    rw [bank.destination]
    exact (embed_workTapes_embed pad old.tapes extras heads _).trans
      ((embed_workTapes_embed lift base.tapes (fun _ => tapeOfList marker) (fun _ => 0)
        dest).trans
        ((⟨0, 0, 0, [], 0, 0⟩ : LayerSweepRequest).loadingCfg_pending layout incoming 5
          (Nat.zero_le _)))
  have hDestPos : cold.tapes.workTapePos (bank.copy 0) = 0 := by
    rw [bank.destination]
    exact (embed_workTapePos_embed pad old.tapes extras heads _).trans
      ((embed_workTapePos_embed lift base.tapes (fun _ => tapeOfList marker) (fun _ => 0)
        dest).trans ((⟨0, 0, 0, [], 0, 0⟩ : LayerSweepRequest).initialCfg_targetHead layout 5))
  have hFrameWord (i : Fin 3) : cold.tapes.workTapes (bank.framing i) =
      fun z => tapeOfList (![[], word, []] i) (z - (![1, 0, 0] i : ℤ)) := by
    change (embed pad old.tapes extras heads).workTapes (bank.framing i) = _
    rw [embed_workTapes_of_notMem_range _ _ _ _ (bank.framing_outside i)]
    exact (hFraming i).1
  have hFramePos (i : Fin 3) : cold.tapes.workTapePos (bank.framing i) = ![1, 0, 0] i := by
    exact (embed_workTapePos_of_notMem_range _ _ _ _ (bank.framing_outside i)).trans (hFraming i).2
  have hWorkWord (i : Fin (k + 1)) : cold.tapes.workTapes (bank.query i.castSucc) = fun _ => none :=
    (embed_workTapes_of_notMem_range _ _ _ _ (bank.query_outside i.castSucc)).trans (hScratch i).1
  have hWorkPos (i : Fin (k + 1)) : cold.tapes.workTapePos (bank.query i.castSucc) = 0 :=
    (embed_workTapePos_of_notMem_range _ _ _ _ (bank.query_outside i.castSucc)).trans (hScratch i).2
  have hColdHeads (i : Fin big) : |cold.tapes.workTapePos i| ≤ (radius : ℤ) := by
    change |(embed pad old.tapes extras heads).workTapePos i| ≤ _
    by_cases hi : i ∈ Set.range pad
    · obtain ⟨j, rfl⟩ := hi
      rw [embed_workTapePos_embed]
      exact hSweepHeads [] entry rfl j
    · rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
      exact hHeads i
  obtain ⟨hSetup, ⟨trace, hTrace, _⟩, hPrefix⟩ :=
    updateFramedReplayRegister_fromCfg tm bank.query bank.framing bank.copy bank.shared_prefix
      bank.work_separate hRegister bank.answer bank.scratch word (incoming 5) request
      queryClock querySpace hQuery cold rfl rfl hFrameWord hFramePos hDestWord hDestPos
      hWorkWord hWorkPos
  have hTapes : ready.tapes.workTapes = work := by
    dsimp only [work]
    rw [bank.destination]
    exact replaceLayerSweepEntry_embedded layout pad extras heads incoming marker 5 request
  have hDone : ({ cold.tapes with workTapes := work } : Cfg big Bool Unit input) = ready.tapes :=
    Cfg.ext rfl rfl hTapes.symm rfl rfl
  have hRun : writer.runBranch (Sequential.start writer cold) trace =
      some ⟨ready.tapes.withState none, ready.stack⟩ := by
    rw [← hDone]
    exact hTrace
  have hReq : request.length ≤ width :=
    (context.retarget_length_le child).trans hWord
  have hClock : writer.HaltsWithin clock (Sequential.start writer cold) := by
    apply hSetup.mono
    change (6 * word.length + 15) + queryClock +
      ((2 + 3 * ((incoming 5).length + 1) + 1) + (3 * request.length + 10) +
        replayReplyClearClock request (frame word)) ≤ queryClock + layerQueryPadding width
    simp only [layerQueryPadding, replayReplyClearClock, length_frame]
    omega
  have hPrefixSpan (indices out) (hr : writer.runBranch (Sequential.start writer cold)
      indices = some out) (i) : |out.tapes.workTapePos i| ≤ (span : ℤ) := by
    have hp := hPrefix hColdHeads indices out hr i
    refine hp.trans (Int.ofNat_le.mpr ?_)
    change max (radius + (6 * word.length + 15))
        (max 1 radius + (querySpace + (big - (k + 1 + 1)))) +
      ((2 + 3 * ((incoming 5).length + 1) + 1) + (3 * request.length + 10) +
        replayReplyClearClock request (frame word)) ≤
      max 1 radius + querySpace + big + layerQueryPadding width
    simp only [layerQueryPadding, replayReplyClearClock, length_frame]
    omega
  have hSpan : radius ≤ span :=
    (le_max_right 1 radius).trans (by dsimp only [span]; omega)
  exact nativeLayerSweepAfterSetup_correct pad extras heads writer sweep cold next clock
    sweepClock span (fun i => (hHeads i).trans (Int.ofNat_le.mpr hSpan))
    (updateFramedReplayRegister_actions_length_le_one tm bank.query bank.framing bank.copy)
    hClock ⟨trace, hRun⟩ hPrefixSpan hSweep fun tr out hr i =>
      (hSweepHeads tr out hr i).trans (Int.ofNat_le.mpr hSpan)

/-- Read the initial consecutive word, up to the caller's workspace bound. -/
private def readSweepWord (cell : ℤ → Option Bool) (pos : ℤ) : ℕ → List Bool
  | 0 => []
  | fuel + 1 => match cell pos with
    | none => []
    | some bit => bit :: readSweepWord cell (pos + 1) fuel

open MultiTapeTM in
private theorem readSweepWord_tapeOfList (word : List Bool) (pos fuel : ℕ) :
    readSweepWord (tapeOfList word) (pos : ℤ) fuel = (word.drop pos).take fuel := by
  induction fuel generalizing pos with
  | zero => simp [readSweepWord]
  | succ fuel ih =>
    have hhead : word[pos]? = (word.drop pos)[0]? := by simp [List.getElem?_drop]
    have htail : word.drop (pos + 1) = (word.drop pos).drop 1 := by
      rw [List.drop_drop, Nat.add_comm]
    rw [readSweepWord, tapeOfList_ofNat, ← Int.natCast_succ, ih, hhead, htail]
    cases word.drop pos <;> rfl

open MultiTapeTM in
/-- Observe the sweep's reply only if both success flags were set. A successful reply
with no finite weight remains distinct from an unsuccessful branch. -/
private def nativeLayerSweepObserve {m : ℕ} {S : Type}
    (status reply : Fin m) (width : ℕ) (cfg : AuxPDA.Cfg m Bool Bool S input) :
    Option (Option ℕ) :=
  if cfg.tapes.workTapeSymbols status = some true ∧
      cfg.tapes.workTapeSymbols reply = some true then
    (Decoder.nat.option.option).decode (readSweepWord (cfg.tapes.workTapes reply) 0 width)
  else none

/-- Interpret the bounded first-halting traces as separate list outcomes.
Equal encoded answers from different traces give separate entries. -/
private noncomputable def nativeLayerSweepReplies {m : ℕ} {S : Type}
    (sweep : CountingAuxPDA m Bool Bool S) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (status reply : Fin m) (clock width : ℕ) : List (Option ℕ) :=
  let read (trace : List ℕ) :=
    (sweep.runBranch cfg trace).bind (nativeLayerSweepObserve status reply width)
  ((sweep.branches clock cfg).filter fun trace => (read trace).isSome).toList.map
    fun trace => (read trace).getD none

open MultiTapeTM in
private theorem nativeLayerSweepReplies_eq_singleton {m : ℕ} {S : Type}
    (sweep : CountingAuxPDA m Bool Bool S) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (status reply : Fin m) (clock width : ℕ) (expected : Option ℕ)
    (hclock : sweep.HaltsWithin clock cfg) :
    let accepts (trace : List ℕ) (out : AuxPDA.Cfg m Bool Bool S input) :=
      sweep.runBranch cfg trace = some out ∧ out.Halted ∧
        out.tapes.workTapeSymbols status = some true ∧ out.tapes.workTapeSymbols reply = some true
    (∃! trace, ∃ out, accepts trace out) →
    (∀ trace out, accepts trace out →
      out.tapes.workTapes reply = tapeOfList (encLayerWeightReply (some expected))) →
    (encLayerWeightReply (some expected)).length ≤ width →
    nativeLayerSweepReplies sweep cfg status reply clock width = [expected] := by
  intro accepts ⟨chosen, ⟨done, hdone⟩, huniq⟩ hword hw
  let read (trace : List ℕ) :=
    (sweep.runBranch cfg trace).bind (nativeLayerSweepObserve status reply width)
  have hread : read chosen = some expected := by
    unfold read
    rw [hdone.1, Option.bind_some]
    unfold nativeLayerSweepObserve
    rw [ite_eq_left hdone.2.2, hword chosen done hdone]
    have hzero : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
    rw [hzero, readSweepWord_tapeOfList, List.drop_zero, List.take_of_length_le hw]
    exact (Decoder.nat.option.option).decode_enc (some expected)
  have hs : ((sweep.branches clock cfg).filter (fun trace => (read trace).isSome)) = {chosen} := by
    ext trace
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hmem, hsome⟩
      obtain ⟨_, out, hr, hh⟩ := (sweep.mem_branches_iff cfg clock trace).mp hmem
      have hf : out.tapes.workTapeSymbols status = some true ∧
          out.tapes.workTapeSymbols reply = some true := by
        by_contra hf
        simp [read, hr, nativeLayerSweepObserve, hf] at hsome
      exact huniq trace ⟨out, hr, hh, hf⟩
    · intro he
      subst trace
      exact ⟨(sweep.mem_branches_iff cfg clock chosen).mpr
        ⟨hclock.length_le hdone.1, done, hdone.1, hdone.2.1⟩, by simp [hread]⟩
  change ((sweep.branches clock cfg).filter (fun trace => (read trace).isSome)).toList.map
    (fun trace => (read trace).getD none) = _
  rw [hs, Finset.toList_singleton, List.map_singleton, hread, Option.getD_some]

open AuxPDA AuxPDACompiler MultiTapeTM in
/-- A passing layer-weight sweep returns an encoded reply and normalizes the workspace.
The first call writes its marker from the physical input. Later calls copy the request
from a controller tape and preserve the other controller words.
With the previous layer isolated, the bounded traces give singleton replies to the
next-layer scan. This last statement uses the list interpretation of the calls. -/
private theorem exists_compiledReusableLayerScan {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    let depth := depthConstant timeFactor timeDegree
    let bound (n : ℕ) := compiledLayerWeightBound (count n) depth
    ∃ (core capacity : ℕ) (layout : ReplayVisitLayout core) (Control : Type)
      (machine : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool Control)
      (clock : ℕ → ℕ) (spaceFactor wordFactor markerFactor scratch : ℕ) (Boot : Type)
      (writer : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1 + scratch) Bool Bool Boot)
      (writerClock : ℕ → ℕ) (writerFactor : ℕ)
      (reqWork : ℕ) (ReqControl : Type) (reqTM : MultiTapeTM (reqWork + 1) Bool ReqControl)
      (reqClock : ℕ → ℕ) (reqSpace : ℕ),
      let m := core + 2 + 4 + capacity + 1
      let lift := layerAppendEmbedding m
      let status := layerSweepStatusTape layout capacity
      let reply := Fin.last (core + 2 + 4 + capacity)
      let marker (a : A) := layerSweepResetMarker markerFactor (n a)
      let width (a : A) := wordFactor * ((n a).log2 + 1)
      let requestWidth (a : A) := (9 * wordFactor + 1) * ((n a).log2 + 1)
      Finite Control ∧ Finite Boot ∧ Finite ReqControl ∧ Cslib.PolynomiallyBounded clock ∧
        Cslib.PolynomiallyBounded writerClock ∧ Cslib.PolynomiallyBounded reqClock ∧
        ∀ (a : A) (level : ℕ)
          (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool),
          (∀ (target : LayerGate (C a) level)
            (expectedCount expectedTotal : ℕ) (incoming : Fin 6 → List Bool),
            expectedCount ≤ count (n a) → expectedTotal ≤ count (n a) * bound (n a) →
            let request : LayerSweepRequest :=
              ⟨count (n a), level, target.val.val, List.ofFn seed, expectedCount, expectedTotal⟩
            let base := layerSweepLoadEntry (input := encA a) (capacity := capacity) layout incoming
            let start := Sequential.start machine (appendLayerTallyTape base (marker a))
            let first := nativeLayerSweepFirstCall writer machine
            let cold := Sequential.start first (padLayerSweepWorkspace scratch
              (appendLayerTallyTape base []))
            let w := (C a).generatedGateWeight seed
            let reference := LayerTranscript.minimum (C a) level w
            let accepts (trace : List ℕ) (out : AuxPDA.Cfg (m + 1) Bool Bool Control (encA a)) :=
              machine.runBranch start trace = some out ∧ out.Halted ∧
                out.tapes.workTapeSymbols (lift status) = some true ∧
                out.tapes.workTapeSymbols (lift reply) = some true
            incoming 5 = encLayerSweepRequest request →
            (∀ slot, slot ≠ 5 → (incoming slot).length ≤ 3 * width a) →
            machine.HaltsWithin (clock (n a)) start ∧
              (first.HaltsWithin (writerClock (n a) + clock (n a)) cold ∧
                (∀ path : first.toAuxPDA.RunPath (encA a), path.head = cold →
                  path.space ≤ (m + 1 + scratch) * (2 * max spaceFactor writerFactor + 1) *
                    ((n a).log2 + 1)) ∧
                ∃ setupTrace, ∀ trace out, out.Halted →
                  (first.runBranch cold trace = some out ↔
                    ∃ tail reached, trace = setupTrace ++ tail ∧
                      machine.runBranch start tail = some reached ∧ reached.Halted ∧
                      out = Sequential.right (padLayerSweepWorkspace scratch reached))) ∧
              (∀ (big : ℕ) (pad : Fin (m + 1) ↪ Fin big) (copy : Fin 3 ↪ Fin big),
                copy 0 = pad (lift (layerSweepEntryDestination layout capacity 5)) →
                copy 1 ∉ Set.range pad → copy 2 ∉ Set.range pad →
                ∀ (extras : Fin big → ℤ → Option Bool) (prior : List Bool),
                  extras (copy 1) = tapeOfList (encLayerSweepRequest request) →
                  extras (copy 2) = tapeOfList [] →
                  prior.length ≤ 3 * width a →
                  NativeLayerSweepNextCallSpec layout pad copy machine (encA a) request
                    (Function.update incoming 5 prior) (marker a) extras (clock (n a))
                    (3 * width a) (spaceFactor * ((n a).log2 + 1))) ∧
              (∀ (big : ℕ) (pad : Fin (m + 1) ↪ Fin big)
                (bank : LayerSweepRequestWriterTapes reqWork pad
                  (lift (layerSweepEntryDestination layout capacity 5)))
                (extras : Fin big → ℤ → Option Bool) (heads : Fin big → ℤ) (prior : List Bool),
                prior.length ≤ 3 * width a →
                (∀ i, |heads i| ≤ (spaceFactor * ((n a).log2 + 1) : ℕ)) →
                LayerSweepRequestWriterReady bank extras heads
                  (encLayerSweepRetarget (target.val.val, request.retarget 0)) →
                NativeLayerSweepRetargetCallSpec layout pad bank reqTM machine (encA a)
                  (request.retarget 0) target.val.val (Function.update incoming 5 prior)
                  (marker a) extras heads (reqClock (n a)) (reqSpace * ((n a).log2 + 1))
                  (clock (n a)) (requestWidth a) (spaceFactor * ((n a).log2 + 1))) ∧
              (∀ path : machine.toAuxPDA.RunPath (encA a), path.head = start →
                path.space ≤ spaceFactor * ((n a).log2 + 1)) ∧
              (∀ trace out, accepts trace out →
                ∃ words : Fin 6 → List Bool, (∀ i, (words i).length ≤ width a) ∧
                  ⟨out.tapes.withState (none : Option Unit), out.stack⟩ =
                    appendLayerTallyTape (layerSweepLoadEntry layout words) (marker a)) ∧
              ((∀ g : LayerGate (C a) level, (C a).Eval g.val →
                ∃! p : ProofTree (C a) g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
                expectedCount = reference.selected.card →
                expectedTotal = ∑ g ∈ reference.selected, reference.weightAt w g →
                let weight := (reference target).map (ProofTree.weight w)
                (∃! trace, ∃ out, accepts trace out) ∧
                (∀ trace out, accepts trace out →
                  out.tapes.workTapes (lift reply) =
                    tapeOfList (encLayerWeightReply (some weight))) ∧
                nativeLayerSweepReplies machine start (lift status) (lift reply)
                  (clock (n a)) (width a) = [weight])) ∧
          ∀ (words : Fin (count (n a)) → Fin 6 → List Bool),
          (∀ g slot, slot ≠ 5 → (words g slot).length ≤ 3 * width a) →
          letI : DecidableRel (C a).orChild := fun _ _ => Classical.propDecidable _
          let w := (C a).generatedGateWeight seed
          let prev := LayerTranscript.minimum (C a) level w
          let next := LayerTranscript.minimum (C a) (level + 1) w
          let call (g : Fin (count (n a))) :=
            let request : LayerSweepRequest :=
              ⟨count (n a), level, g.val, List.ofFn seed, prev.selected.card,
                ∑ child ∈ prev.selected, prev.weightAt w child⟩
            let incoming := Function.update (words g) 5 (encLayerSweepRequest request)
            let start := Sequential.start machine
              (appendLayerTallyTape (layerSweepLoadEntry (input := encA a) layout incoming)
                (marker a))
            nativeLayerSweepReplies machine start (lift status) (lift reply) (clock (n a)) (width a)
          (∀ g : LayerGate (C a) level, (C a).Eval g.val →
            ∃! p : ProofTree (C a) g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
          let Isolated := ∀ g : LayerGate (C a) (level + 1), (C a).Eval g.val →
            ∃! p : ProofTree (C a) g.val, IsMinOn (ProofTree.weight w) Set.univ p
          (Isolated → (C a).runNextLayerController level w call =
            [some ⟨next.selected.card, ∑ g ∈ next.selected, next.weightAt w g, none⟩]) ∧
          (¬ Isolated → (C a).runNextLayerController level w call = [none]) := by
  intro n s t count C depth bound
  obtain ⟨core, capacity, layout, S, sweep, sweepClock, markerFactor, wordFactor,
    hFinite, hClock, hMarker, hsweep⟩ :=
    exists_compiledNativeLayerScan (encA := encA) M eStack eState spaceWindow timeFactor timeDegree
  let m := core + 2 + 4 + capacity + 1
  obtain ⟨scratch, Boot, writer, writerClock, writerFactor, hBootFinite, hBootPoly, hBootDet,
    hBoot⟩ := exists_layerSweepMarkerWriter m hMarker
  obtain ⟨reqWork, ReqControl, hReqFinite, reqTM, reqB, reqD, reqSpace, readRequest⟩ :=
    exists_layerSweepRetargetQuery encA (9 * wordFactor + 1)
  let reqClock (n : ℕ) := reqB * (n + 1) ^ reqD
  have hReqClock : Cslib.PolynomiallyBounded reqClock :=
    (Cslib.PolynomiallyBounded.const reqB).mul
      ((Cslib.PolynomiallyBounded.id.add (Cslib.PolynomiallyBounded.const 1)).pow reqD)
  let lift := layerAppendEmbedding m
  let status := layerSweepStatusTape layout capacity
  let reply := Fin.last (core + 2 + 4 + capacity)
  let reset := restoreNativeLayerSweepStatus (capacity := capacity) layout
  let finish := dispatch (layerContinuationCase reset)
    (nativeLayerScanGuard (lift status) (lift reply))
  let call := nativeLayerSweepWithReset layout sweep
  let clock (n : ℕ) := sweepClock n + (4 * (layerSweepResetMarker markerFactor n).length + 6)
  let radiusFactor := markerFactor + (4 * (2 * markerFactor) + 6)
  let spaceFactor := (m + 1) * (2 * radiusFactor + 1)
  have hbound (n : ℕ) : (layerSweepResetMarker markerFactor n).length ≤
      2 * markerFactor * (n.log2 + 1) :=
    layerSweepResetMarker_length_le markerFactor n
  have hmarkerPoly : Cslib.PolynomiallyBounded (fun n =>
      (layerSweepResetMarker markerFactor n).length) :=
    (Cslib.polynomiallyBounded_mul_log2_add_one (2 * markerFactor)).mono_of_le hbound
  have hpoly : Cslib.PolynomiallyBounded clock :=
    hClock.add (((Cslib.PolynomiallyBounded.const 4).mul hmarkerPoly).add
      (Cslib.PolynomiallyBounded.const 6))
  let _ : Finite S := hFinite
  have hPhase (b : Bool) : Finite (LayerContinuationState WorkWindowResetState b) := by
    cases b
    · exact inferInstanceAs (Finite Unit)
    · exact inferInstanceAs (Finite WorkWindowResetState)
  let _ : ∀ b, Finite (LayerContinuationState WorkWindowResetState b) := hPhase
  have hCallFinite : Finite (layerMachineState call) :=
    inferInstanceAs (Finite (S ⊕ Option (Σ b, LayerContinuationState WorkWindowResetState b)))
  refine ⟨core, capacity, layout, layerMachineState call, call, clock, spaceFactor, wordFactor,
    markerFactor, scratch, Boot, writer, writerClock, writerFactor,
    reqWork, ReqControl, reqTM, reqClock, reqSpace, hCallFinite, hBootFinite, hReqFinite,
    hpoly, hBootPoly, hReqClock, ?_⟩
  intro a level seed
  refine (fun calls => ⟨calls, ?_⟩) ?_
  swap
  · intro words hwords w prev next query hIso Isolated
    let _ : DecidableRel (C a).orChild := fun _ _ => Classical.propDecidable _
    have hdepth (g : Fin (count (n a))) : (C a).andLevel g ≤ depth * ((count (n a)).log2 + 1) :=
      compileAuxPDA_andLevel_le_log_gateCount M eStack eState (encA a) _ _
        timeFactor timeDegree le_rfl g
    obtain ⟨hCount, hTotal⟩ := prev.tally_bounds w (bound (n a))
      (fun _ p => generatedProofTree_weight_le (C a) depth hdepth seed p)
    have hCall (g : LayerGate (C a) level) :
        query g.val = [((prev g).map (ProofTree.weight w))] := by
      let request : LayerSweepRequest := ⟨count (n a), level, g.val.val, List.ofFn seed,
        prev.selected.card, ∑ child ∈ prev.selected, prev.weightAt w child⟩
      let incoming := Function.update (words g.val) 5 (encLayerSweepRequest request)
      have hin : incoming 5 = encLayerSweepRequest request := Function.update_self ..
      have hl (slot : Fin 6) (hne : slot ≠ 5) : (incoming slot).length ≤
          3 * (wordFactor * ((n a).log2 + 1)) := by
        change (Function.update (words g.val) 5 (encLayerSweepRequest request) slot).length ≤ _
        rw [Function.update_of_ne hne]
        exact hwords g.val slot hne
      obtain ⟨_, _, _, _, _, _, hUnique⟩ := calls g prev.selected.card
        (∑ child ∈ prev.selected, prev.weightAt w child) incoming hCount hTotal hin hl
      exact (hUnique hIso rfl rfl).2.2
    rw [runNextLayerController_eq_checkNextLayerM]
    exact checkNextLayerM_correct w query hCall hIso
  intro target expectedCount expectedTotal incoming hCount hTotal
    request base start first cold w reference accepts hRequest hIncoming
  let L := (n a).log2 + 1
  let marker := layerSweepResetMarker markerFactor (n a)
  let rawStart := Sequential.start sweep (layerSweepLoadEntry (input := encA a) layout incoming)
  have hEntry : start = Sequential.left finish (appendLayerTallyTape rawStart marker) := by
    refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
    change some call.q₀ = some (Sum.inl sweep.q₀)
    exact congrArg some (seq_q₀ (sweep.extendTapes lift) finish)
  obtain ⟨hFresh, hTime, hHeads, hReady, hPass⟩ :=
    hsweep a level target seed expectedCount expectedTotal incoming hCount hTotal hRequest hIncoming
  obtain ⟨hCallTime, hCallHeads, sound, complete⟩ :=
    nativeLayerSweepWithReset_correct layout sweep rawStart marker (sweepClock (n a))
      (markerFactor * L) (wordFactor * L) hTime hHeads hReady
  have hSelected (out : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState call) (encA a)) :
      Dispatch.selected (nativeLayerScanGuard (lift status) (lift reply)) out = true ↔
        out.tapes.workTapeSymbols (lift status) = some true ∧
          out.tapes.workTapeSymbols (lift reply) = some true :=
    nativeLayerScanGuard_test (lift status) (lift reply) out
  have hReadyTrace (trace out) (hp : accepts trace out) :=
    sound trace out ⟨hEntry ▸ hp.1, hp.2.1, (hSelected out).mpr hp.2.2⟩
  have hRadius : markerFactor * L + (4 * marker.length + 6) ≤ radiusFactor * L := by
    have hL : 1 ≤ L := Nat.succ_pos _
    have hM : marker.length ≤ 2 * markerFactor * L := hbound (n a)
    have h4 := Nat.mul_le_mul_left 4 hM
    dsimp only [radiusFactor]
    simp only [Nat.add_mul, Nat.mul_assoc] at h4 ⊢
    omega
  have hTime' : call.HaltsWithin (clock (n a)) start := by
    rw [hEntry]
    exact hCallTime
  have hSpaceFactor : radiusFactor ≤ spaceFactor := calc
    _ ≤ 2 * radiusFactor + 1 := by omega
    _ = 1 * (2 * radiusFactor + 1) := (Nat.one_mul _).symm
    _ ≤ (m + 1) * (2 * radiusFactor + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos m)
  have hStartHeads (trace out) (hr : call.runBranch start trace = some out) (i) :
      |out.tapes.workTapePos i| ≤ (spaceFactor * L : ℕ) :=
    (hCallHeads trace out (hEntry ▸ hr) i).trans
      (Int.ofNat_le.mpr (hRadius.trans (Nat.mul_le_mul_right L hSpaceFactor)))
  have hBaseHeads (i : Fin m) : |base.tapes.workTapePos i| ≤ (spaceFactor * L : ℕ) := by
    have h := hStartHeads [] start rfl (lift i)
    have hp : start.tapes.workTapePos (lift i) = base.tapes.workTapePos i :=
      embed_workTapePos_embed lift base.tapes (fun _ => tapeOfList marker) (fun _ => 0) i
    rw [hp] at h
    exact h
  obtain ⟨hWriterTime, hWriterTrace, hWriterHeads⟩ :=
    hBoot a Unit base (spaceFactor * L) rfl hBaseHeads
  let radius := max spaceFactor writerFactor * L
  have hRadiusMax : max (spaceFactor * L) (writerFactor * L) ≤ radius :=
    max_le (Nat.mul_le_mul_right L (le_max_left _ _))
      (Nat.mul_le_mul_right L (le_max_right _ _))
  obtain ⟨hFirstTime, hFirstHeads, hFirstTraces⟩ :=
    nativeLayerSweepFirstCall_correct writer call base marker (writerClock (n a)) (clock (n a))
      radius hBootDet hWriterTime hWriterTrace
      (fun trace out hr i => (hWriterHeads trace out hr i).trans (Int.ofNat_le.mpr hRadiusMax))
      hTime' (fun trace out hr i => (hStartHeads trace out hr i).trans
        (Int.ofNat_le.mpr (Nat.mul_le_mul_right L (le_max_left _ _))))
  refine ⟨hTime', ⟨hFirstTime, ?_, hFirstTraces⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro path hp
    apply le_trans (b := (m + 1 + scratch) * (2 * radius + 1))
    · apply first.space_le_of_runBranch_headRadius path (fun _ => 0) radius
      intro trace out hr i
      rw [hp] at hr
      simpa only [sub_zero] using hFirstHeads trace out hr i
    · change (m + 1 + scratch) * (2 * (max spaceFactor writerFactor * L) + 1) ≤
        (m + 1 + scratch) * (2 * max spaceFactor writerFactor + 1) * L
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
  · intro big pad copy hdest hsource hscratch extras prior hsourceWord hblank hprior
    let _ : Finite (layerMachineState call) := hCallFinite
    have hOld : (Function.update incoming 5 prior 5).length ≤ 3 * (wordFactor * L) := by
      rwa [Function.update_self]
    have hReplace : Function.update (Function.update incoming 5 prior) 5
        (encLayerSweepRequest request) = incoming := by
      rw [Function.update_idem, ← hRequest, Function.update_eq_self]
    have hNext := nativeLayerSweepNextCall_correct (input := encA a) layout pad copy hdest
      hsource hscratch call request (Function.update incoming 5 prior) marker extras hsourceWord
      hblank (clock (n a)) (3 * (wordFactor * L)) (spaceFactor * L) hOld hFresh
    dsimp only at hNext
    rw [hReplace] at hNext
    exact hNext hTime' hStartHeads
  · intro big pad bank extras heads prior hPrior hHeads' hBank
    let _ : Finite ReqControl := hReqFinite
    let _ : Finite (layerMachineState call) := hCallFinite
    let context := request.retarget 0
    let width := (9 * wordFactor + 1) * L
    have hFormula : (context.retarget target.val.val) = request := rfl
    have hWord : (encLayerSweepRetarget (target.val.val, context)).length ≤ width := by
      have h := request.retarget_input_length_le.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hFresh) 1)
      have hL : 1 ≤ L := Nat.succ_pos _
      change (encLayerSweepRetarget (request.target, request.retarget 0)).length ≤
        (9 * wordFactor + 1) * L
      apply h.trans
      change 3 * (3 * (wordFactor * L)) + 1 ≤ (9 * wordFactor + 1) * L
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
    have hOld : (Function.update incoming 5 prior 5).length ≤ width := by
      rw [Function.update_self]
      exact hPrior.trans (by
        change 3 * (wordFactor * L) ≤ (9 * wordFactor + 1) * L
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right L (by omega))
    have hReplace : Function.update (Function.update incoming 5 prior) 5
        (encLayerSweepRequest request) = incoming := by
      rw [Function.update_idem, ← hRequest, Function.update_eq_self]
    have h := nativeLayerSweepRetargetCall_correct layout pad bank reqTM call context
      target.val.val (Function.update incoming 5 prior) marker extras heads (reqClock (n a))
      (reqSpace * L) (clock (n a)) width (spaceFactor * L) hWord hOld
      (readRequest context target.val.val a hWord) hHeads' hBank
    rw [hFormula, hReplace] at h
    exact h hTime' hStartHeads
  · intro path hp
    apply le_trans (b := (m + 1) * (2 * (radiusFactor * L) + 1))
    · apply call.space_le_of_runBranch_headRadius path (fun _ => 0) (radiusFactor * L)
      intro trace out hr i
      rw [hp, hEntry] at hr
      simpa only [sub_zero] using (hCallHeads trace out hr i).trans (Int.ofNat_le.mpr hRadius)
    · change (m + 1) * (2 * (radiusFactor * L) + 1) ≤ (m + 1) * (2 * radiusFactor + 1) * L
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
  · intro trace out ho
    obtain ⟨before, mid, _, hm, _, _, rfl⟩ := hReadyTrace trace out ho
    obtain ⟨⟨_, ready⟩, _⟩ := hReady before mid hm
    obtain ⟨words, hw, shape⟩ := ready.workspace
    refine ⟨words, hw, ?_⟩
    change appendLayerTallyTape (layerSweepWorkspaceWithStatus layout mid) marker = _
    rw [shape]
  · intro hIso hCount' hTotal' weight
    obtain ⟨⟨before, ⟨mid, hm⟩, unique⟩, reads⟩ := hPass hIso hCount' hTotal'
    obtain ⟨after, ⟨_, hr, hh, hf⟩, uniqueAfter⟩ := complete before mid hm
    let done : AuxPDA.Cfg (m + 1) Bool Bool (layerMachineState call) (encA a) :=
      nativeLayerSweepResetResult layout marker mid
    have hRun : call.runBranch start (before ++ (0 :: after)) = some done := by
      rw [hEntry]
      exact hr
    have hDone : accepts (before ++ (0 :: after)) done := ⟨hRun, hh, (hSelected done).mp hf⟩
    have hUnique : ∃! trace, ∃ out, accepts trace out := by
      refine ⟨before ++ (0 :: after), ⟨done, hDone⟩, ?_⟩
      intro trace htrace
      obtain ⟨out, ho⟩ := htrace
      obtain ⟨prefixTrace, raw, suffix, hraw, he, hSuffix, hout⟩ := hReadyTrace trace out ho
      have eqPrefix := unique prefixTrace ⟨raw, hraw⟩
      subst prefixTrace
      have hmid : raw = mid := Option.some.inj (hraw.1.symm.trans hm.1)
      subst raw
      have hrun := ho.1
      rw [hEntry, he, hout] at hrun
      have hhalt := ho.2.1
      have hflags := (hSelected out).mpr ho.2.2
      rw [hout] at hhalt hflags
      have hsuf := uniqueAfter suffix ⟨hSuffix, hrun, hhalt, hflags⟩
      exact he.trans (congrArg (fun s => before ++ (0 :: s)) hsuf)
    have hWord (trace out) (ho : accepts trace out) :
        out.tapes.workTapes (lift reply) = tapeOfList (encLayerWeightReply (some weight)) := by
      obtain ⟨prefixTrace, raw, _, hraw, _, _, rfl⟩ := hReadyTrace trace out ho
      rw [nativeLayerSweepResetResult_reply_word]
      exact (reads prefixTrace raw hraw).word
    refine ⟨hUnique, hWord, nativeLayerSweepReplies_eq_singleton call start (lift status)
      (lift reply) _ _ weight hTime' hUnique hWord ?_⟩
    exact (reads before mid hm).width_le

private def trueLeafKind {G : Type} : GateKind G → Bool
  | .leaf value => value
  | _ => false

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem trueLeafKind_inSpace :
    ComputableInSpace (trueLeafKind (G := ℕ)) (encGateKind encNat) encBool
      (fun kind => (encGateKind encNat kind).length) := by
  let encTail := encSum (encSum encNat (encPair encNat encNat)) encUnit
  have hleaf := budget_id (enc := encBool) (BigOLe.refl _)
  have htail : ComputableInSpace (fun _ : (ℕ ⊕ (ℕ × ℕ)) ⊕ Unit => false)
      encTail encBool (fun arg => (encTail arg).length) :=
    budget_const false
  apply ((sumElim hleaf htail).of_encIn_eq (GateKind.equivSum ℕ) fun _ => rfl).of_enc_eq
  intro kind
  cases kind with
  | leaf b => rfl
  | or => rfl
  | and inputs => cases inputs <;> rfl

private def trueLeafAt (D : LayeredSemiUnboundedCircuit (Fin N)) (i : ℕ) : Bool :=
  if h : i < N then trueLeafKind (D.kind ⟨i, h⟩) else false

private theorem trueLeafAt_eq_true {D : LayeredSemiUnboundedCircuit (Fin N)}
    {i : ℕ} (hi : i < N) :
    trueLeafAt D i = true ↔ D.kind ⟨i, hi⟩ = .leaf true := by
  rw [trueLeafAt, dite_eq_left hi]
  cases D.kind ⟨i, hi⟩ <;> simp [trueLeafKind]

open Classical in
/-- The initial tally is the number of true leaves and has zero total under every seed.
The initial layer is min-isolated because a true leaf has only its leaf proof tree. -/
private theorem baseLayerTally_spec (D : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : D.InNormalForm) (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool) :
    let w := D.generatedGateWeight seed
    let reference := LayerTranscript.minimum D 0 w
    ((List.range N).countP (trueLeafAt D) = reference.selected.card) ∧
      (∑ g ∈ reference.selected, reference.weightAt w g) = 0 ∧
      ∀ g : LayerGate D 0, D.Eval g.val →
        ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p := by
  intro w reference
  have htrue (g : LayerGate D 0) (he : D.Eval g.val) : D.kind g.val = .leaf true := by
    obtain ⟨b, hb⟩ := hnorm.leaf_of_layer_zero g.property
    exact ((D.eval_leaf hb).mp he) ▸ hb
  have hselected (g : LayerGate D 0) : g ∈ reference.selected ↔ D.Eval g.val := by
    change g ∈ (LayerTranscript.minimum D 0 w).selected ↔ _
    rw [LayerTranscript.selected_minimum]
    simp
  have hexact (g : LayerGate D 0) (he : D.Eval g.val) :
      ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p := by
    let p : ProofTree D g.val := .leaf (htrue g he)
    let _ := ProofTree.subsingleton_of_leaf (htrue g he)
    exact ⟨p, isMinOn_univ_iff.mpr (fun q => (congrArg (ProofTree.weight w)
      (Subsingleton.elim p q)).le), fun q _ => Subsingleton.elim q p⟩
  refine ⟨?_, ?_, hexact⟩
  · let trueLeaves := (List.range N).filter (trueLeafAt D)
    have hn : trueLeaves.Nodup := List.nodup_range.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hn]
    have hindex {i} (hi : i ∈ trueLeaves.toFinset) : i < N :=
      List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    have hkind {i} (hi : i ∈ trueLeaves.toFinset) : D.kind ⟨i, hindex hi⟩ = .leaf true :=
      (trueLeafAt_eq_true (hindex hi)).mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    let toLayer (i : ℕ) (hi : i ∈ trueLeaves.toFinset) : LayerGate D 0 :=
      ⟨⟨i, hindex hi⟩, hnorm.layer_zero_of_leaf (hkind hi)⟩
    refine Finset.card_bij toLayer ?_ ?_ ?_
    · intro i hi
      exact (hselected _).mpr ((D.eval_leaf (hkind hi)).mpr rfl)
    · intro i _ j _ he
      exact congrArg (fun g : LayerGate D 0 => g.val.val) he
    · intro g hg
      refine ⟨g.val.val, ?_, Subtype.ext (Fin.ext rfl)⟩
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr g.val.isLt,
          (trueLeafAt_eq_true g.val.isLt).mpr (htrue g ((hselected g).mp hg))⟩)
  · apply Finset.sum_eq_zero
    intro g hg
    obtain ⟨p, _, hw⟩ := LayerTranscript.weightAt_minimum (w := w) g ((hselected g).mp hg)
    let _ := ProofTree.subsingleton_of_leaf (htrue g ((hselected g).mp hg))
    rw [hw, Subsingleton.elim p (.leaf (htrue g ((hselected g).mp hg)))]
    simp [ProofTree.weight, w, generatedGateWeight, seededGateWeight,
      htrue g ((hselected g).mp hg)]

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Compute the initial count and sum from the compiled circuit's binary gate IDs in
logarithmic workspace. This same initial tally is correct for every generated seed. -/
private theorem compiledBaseLayerTally_inSpace {A : Type} (encA : A ↪ List Bool)
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) :
    let S (a : A) := (encA a).length.log2 + 1
    let s (a : A) := spaceWindow * S a
    let t (a : A) := timeFactor * ((encA a).length + 1) ^ timeDegree
    let N (a : A) := compiledGateCount mStack mState k (encA a).length (s a) (t a)
    let D (a : A) := compileAuxPDA M eStack eState (encA a) (s a) (t a)
    let tally (a : A) := ((List.range (N a)).countP (trueLeafAt (D a)), 0)
    ComputableInSpace tally encA (encPair encNat encNat) S ∧
      ∀ (a : A) (seed : Fin (Cslib.Code.JustesenFamily.codeLength (N a) 0) → Bool),
        let w := (D a).generatedGateWeight seed
        let reference := LayerTranscript.minimum (D a) 0 w
        (tally a).1 = reference.selected.card ∧
          (tally a).2 = ∑ g ∈ reference.selected, reference.weightAt w g ∧
          ∀ g : LayerGate (D a) 0, (D a).Eval g.val →
            ∃! p : ProofTree (D a) g.val, IsMinOn (ProofTree.weight w) Set.univ p := by
  classical
  intro S s t N D tally
  obtain ⟨hs, ht⟩ := compileAuxPDA_window_clock_inSpace encA spaceWindow timeFactor timeDegree
  have hRadius : s ≼ S := .of_le_linear spaceWindow 0 fun _ => by simp [s]
  have hN : ComputableInSpace N encA encNat S :=
    compiledGateCount_inSpace mStack mState k (inputLength_inSpace encA) hs hRadius ht
  obtain ⟨hctx, hs', hRadius', ht'⟩ := replayQuery_parameters encNat encA s t hs ht hRadius
  let B := replayQueryBudget encNat encA
  let gate (q : ℕ × A) : Fin (N q.2) :=
    if h : q.1 < N q.2 then ⟨q.1, h⟩ else ⟨0, Nat.zero_lt_succ _⟩
  have hn := budget_inputLength hctx
  have hcount := compiledGateCount_inSpace mStack mState k hn hs' hRadius' ht'
  have hi := budget_registers hctx
  have hvalid : ComputableInSpace (fun q : ℕ × A => decide (q.1 < N q.2))
      (encPair encNat encA) encBool B := budget_natLt hi hcount
  have hgate : ComputableInSpace (fun q => (gate q).val) _ encNat B :=
    (budget_ite hvalid hi (budget_const 0)).of_enc_eq fun q =>
      congrArg encNat (by by_cases h : q.1 < N q.2 <;> simp [gate, h])
  have hkind : ComputableInSpace (fun q : ℕ × A => ((D q.2).kind (gate q)).map Fin.val)
      (encPair encNat encA) (encGateKind encNat) B :=
    compileAuxPDA_kind_inSpace M eStack eState hn hs' hRadius' ht' hgate
  have hquery : ComputableInSpace (fun q : ℕ × A => trueLeafAt (D q.2) q.1)
      (encPair encNat encA) encBool (fun q => (encNat q.1).length + S q.2) := by
    refine (budget_ite hvalid (budget_comp_linear trueLeafKind_inSpace hkind)
      (budget_const false)).of_enc_eq fun q => congrArg encBool ?_
    change (if h : q.1 < N q.2 then trueLeafKind ((D q.2).kind ⟨q.1, h⟩) else false) =
      (if decide (q.1 < N q.2) = true then
        trueLeafKind (((D q.2).kind (gate q)).map Fin.val) else false)
    by_cases h : q.1 < N q.2
    · simp only [dite_eq_left h, decide_eq_true h, ite_true, gate]
      cases (D q.2).kind ⟨q.1, h⟩ with
      | leaf b => rfl
      | or => rfl
      | and inputs => cases inputs <;> rfl
    · simp [h]
  have hbase : ComputableInSpace (fun a => (List.range (N a)).countP (trueLeafAt (D a)))
      encA encNat S :=
    (hN.countWith hquery).weaken (.of_le_linear 2 0 fun a => by
      change ((encA a).length.log2 + 1) + (encA a).length.log2 ≤
        2 * ((encA a).length.log2 + 1) + 0
      omega)
  refine ⟨budget_prod hbase (budget_const 0), fun a seed => ?_⟩
  obtain ⟨hc, hs, hi⟩ := baseLayerTally_spec (D a)
    (compileAuxPDA_inNormalForm M eStack eState (encA a) (s a) (t a)) seed
  exact ⟨hc, hs.symm, hi⟩

end LayerExecution

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
