/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.GateEncoding
public import CslibFrontier.Computability.Machines.AuxPDA.StackTransfer
public import CslibFrontier.Computability.Machines.AuxPDA.Sequential
import Mathlib.Data.Nat.Size

/-!
# Native gate frames for proof-tree replay

The Boolean stack operations and the child-guess phase act on the fixed-width gate frames of
the online proof-tree checker. A valid gate ID has exactly one native guessing trace.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open Turing Turing.CountingAuxPDA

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
        decodeReplayChoice N (readGateFrame N (out.tapes.workTapes tape)
          (cfg.tapes.workTapePos tape)) = some g := by
  have hrun (word : List Bool) (hw : word.length = N.size) :
      ∃ out, (guessWorkWord tape).runBranch cfg (trace word) = some out ∧
        readGateFrame N (out.tapes.workTapes tape) (cfg.tapes.workTapePos tape) = word := by
    have h := guessWorkWord_runBranch tape cfg word hstate
      (by simpa only [hw] using hmarks) (by simpa only [hw] using hblank)
    refine ⟨_, h, ?_⟩
    simpa only [Function.update_self] using
      readGateFrame_writeBlock (cfg.tapes.workTapes tape) (cfg.tapes.workTapePos tape) word hw
  let canonical := Cslib.BitString.binaryWord N.size g.val
  have hwidth : canonical.length = N.size :=
    Cslib.BitString.length_binaryWord (g.isLt.trans (Nat.lt_size_self N))
  have hbranches := guessWorkWord_mem_branches tape cfg N.size hstate hmarks hblank
  obtain ⟨out, hout, hword⟩ := hrun canonical hwidth
  refine ⟨trace canonical, ⟨(hbranches _).mpr ⟨canonical, hwidth, rfl⟩,
    out, hout, ?_⟩, ?_⟩
  · rw [hword]
    exact (decodeReplayChoice_eq_some_iff _ _).mpr rfl
  · rintro indices ⟨hi, out', hresult, hdecoded⟩
    obtain ⟨word, hw, rfl⟩ := (hbranches _).mp hi
    obtain ⟨out'', hout', hactual⟩ := hrun word hw
    rw [hout', Option.some.injEq] at hresult
    rw [← hresult, hactual] at hdecoded
    rw [(decodeReplayChoice_eq_some_iff _ _).mp hdecoded]

/-- A prepared reversed gate frame is pushed by the native machine in one pass. The original
stack is retained below the new gate. -/
theorem pushGateFrame_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j ≤ N.size,
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) =
        (Cslib.BitString.binaryWord N.size g.val).reverse[j]?) :
    ∃ out, (pushWorkWord tape).runBranch cfg (List.replicate (N.size + 1) 0) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (g :: pending) := by
  let frame := Cslib.BitString.binaryWord N.size g.val
  have hlen : frame.reverse.length = N.size := by
    rw [List.length_reverse]
    exact Cslib.BitString.length_binaryWord (g.isLt.trans (Nat.lt_size_self N))
  have h := pushWorkWord_runBranch tape cfg frame.reverse hstate
    (by simpa only [hlen] using hword)
  rw [hlen] at h
  exact ⟨_, h, rfl, by simp [pendingGateBits, hstack, frame]⟩

/-- The native pop removes exactly one gate frame and writes its ID in the prepared interval.
All later pending frames are preserved. -/
theorem popGateFrame_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits (g :: pending))
    (hmarks : ∀ j < N.size,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (N.size : ℤ)) = none) :
    ∃ out, (popWorkWord tape).runBranch cfg (List.replicate (N.size + 1) 0) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits pending ∧
        decodeReplayChoice N (readGateFrame N (out.tapes.workTapes tape)
          (cfg.tapes.workTapePos tape)) = some g := by
  let frame := Cslib.BitString.binaryWord N.size g.val
  have hlen : frame.length = N.size :=
    Cslib.BitString.length_binaryWord (g.isLt.trans (Nat.lt_size_self N))
  have h := popWorkWord_runBranch tape cfg frame (pendingGateBits pending) hstate hstack
    (by simpa only [hlen] using hmarks) (by simpa only [hlen] using hblank)
  have hread := readGateFrame_writeBlock (cfg.tapes.workTapes tape)
    (cfg.tapes.workTapePos tape) frame hlen
  refine ⟨_, (congrArg (fun n => (popWorkWord tape).runBranch cfg (List.replicate (n + 1) 0))
    hlen).symm.trans h, rfl, rfl, ?_⟩
  simp only [Function.update_self, hread]
  exact (decodeReplayChoice_eq_some_iff _ _).mpr rfl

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

/-- The internal machine states of each gate case. The OR case runs a raw bit guess,
then a caller-supplied check and transfer. -/
abbrev GateCaseState (Check : Type) : GateKind Unit → Type
  | .leaf _ | .and (.unary _) => Unit
  | .and (.binary _ _) => Unit ⊕ Unit
  | .or => Unit ⊕ Check

/-- Handle a gate kind after inspection. A true leaf preserves the stack; a false leaf sets
the rejection flag. An AND pushes its prepared child frames with the left child on top.
The OR phase guesses its marked word and hands it to the specified check-and-transfer phase. -/
def gateVisitCase (tapes : GateVisitTapes k) {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) :
    (kind : GateKind Unit) → CountingAuxPDA k Bool Bool (GateCaseState Check kind)
  | .leaf b =>
    { q₀ := ()
      tr := fun _ _ _ _ =>
        [⟨⟨0, fun i => (if b = false ∧ i = tapes.status then some (some false) else none, 0),
          none, none⟩, .stay⟩] }
  | .and (.unary _) => pushWorkWord tapes.left
  | .and (.binary _ _) => (pushWorkWord tapes.right).seq (pushWorkWord tapes.left)
  | .or => (guessWorkWord tapes.guess).seq orCheck

/-- For prepared child buffers on distinct tapes, the binary case pushes both gate frames
in depth-first order and halts with the remaining pending frames intact. -/
theorem gateVisitCase_binary_runBranch (tapes : GateVisitTapes k) {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (l r : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending) (hdisjoint : tapes.left ≠ tapes.right)
    (hleft : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (Cslib.BitString.binaryWord N.size l.val).reverse[j]?)
    (hright : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.right (cfg.tapes.workTapePos tapes.right + (j : ℤ)) =
        (Cslib.BitString.binaryWord N.size r.val).reverse[j]?) :
    ∃ out, (gateVisitCase tapes orCheck (.and (.binary () ()))).runBranch
      (Sequential.left (pushWorkWord tapes.left) cfg)
      (List.replicate (N.size + 1) 0 ++ List.replicate (N.size + 1) 0) = some out ∧
        out.Halted ∧ out.stack = pendingGateBits (l :: r :: pending) := by
  let frame := Cslib.BitString.binaryWord N.size r.val
  have hlen : frame.reverse.length = N.size := by
    rw [List.length_reverse]
    exact Cslib.BitString.length_binaryWord (r.isLt.trans (Nat.lt_size_self N))
  let middle : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨{cfg.tapes with
      state := none
      workTapePos := Function.update cfg.tapes.workTapePos tapes.right
        (cfg.tapes.workTapePos tapes.right + (N.size : ℤ))}, frame ++ cfg.stack⟩
  have hpush := pushWorkWord_runBranch tapes.right cfg frame.reverse hstate
    (by simpa only [hlen] using hright)
  have hr : (pushWorkWord tapes.right).runBranch cfg (List.replicate (N.size + 1) 0) =
      some middle := by
    simpa only [hlen, List.reverse_reverse, middle] using hpush
  let next := Sequential.start (pushWorkWord tapes.left) middle
  have hnext : next.stack = pendingGateBits (r :: pending) := by
    simp [next, Sequential.start, middle, pendingGateBits, hstack, frame]
  have hnextLeft : ∀ j ≤ N.size,
      next.tapes.workTapes tapes.left (next.tapes.workTapePos tapes.left + (j : ℤ)) =
        (Cslib.BitString.binaryWord N.size l.val).reverse[j]? := by
    intro j hj
    simpa only [next, Sequential.start, Cfg.withState, middle, Function.update_of_ne hdisjoint]
      using hleft j hj
  obtain ⟨out, hout, hh, hs⟩ :=
    pushGateFrame_runBranch tapes.left next l (r :: pending) rfl hnext hnextLeft
  refine ⟨Sequential.right out, Sequential.runBranch_append _ _ hr rfl hout, ?_, hs⟩
  have he : out.tapes.state = none := hh
  change (Sequential.right (First := Unit) out).tapes.state = none
  simp [Sequential.right, Cfg.mapState, he]

/-- Control states for popping a gate, inspecting it, and dispatching to its case. -/
abbrev GateVisitState (Inspect Check : Type) :=
  Unit ⊕ (Inspect ⊕ Option (Σ kind : GateKind Unit, GateCaseState Check kind))

/-- Compose the native pop, a gate inspection routine, and the gate-case controller.
The inspection routine prepares the gate-kind bits and the child intervals. The OR
continuation is responsible for rejecting unused IDs and nonchildren, and for pushing
a valid selected child. -/
def gateVisit (tapes : GateVisitTapes k) {Inspect Check : Type}
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check) :
    CountingAuxPDA k Bool Bool (GateVisitState Inspect Check) :=
  (popWorkWord tapes.frame).seq
    (inspect.seq (dispatch (gateVisitCase tapes orCheck) (gateVisitKind tapes)))

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
