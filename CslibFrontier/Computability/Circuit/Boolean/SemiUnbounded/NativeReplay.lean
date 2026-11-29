/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
public import CslibFrontier.Computability.Machines.AuxPDA.StackTransfer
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

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
