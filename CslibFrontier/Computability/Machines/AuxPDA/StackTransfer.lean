/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.AuxPDA.Counting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.CopyBlock

/-!
# Native Boolean stack transfers

The counting auxiliary pushdown automaton can push a local work-tape word in reverse order,
or pop a top-first word into nonblank work cells. Each transfer scans to the first blank and
uses exactly one transition per bit, plus a halting transition. The supplied tape interval
bounds the visited positions of the moving work head.
-/

@[expose] public section

namespace Turing.CountingAuxPDA

variable {k : ℕ}

/-! ### Transferring words between a work tape and the stack -/

/-- Scan the designated work tape to the right up to its first blank, pushing each encountered
bit onto the stack. Each configuration has at most one transition occurrence. The input head,
work-tape contents and output are preserved. -/
def pushWorkWord (tape : Fin k) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ work _ :=
    match work tape with
    | none => [⟨⟨0, fun _ => (none, 0), none, none⟩, .stay⟩]
    | some bit => [⟨⟨0, fun i => (none, if i = tape then 1 else 0), none, some ()⟩, .push bit⟩]

private theorem pushWorkWord_step_bit {wordIn : List Bool} (tape : Fin k) (bit : Bool)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (hstate : cfg.tapes.state = some ())
    (hs : cfg.tapes.workTapeSymbols tape = some bit) :
    (pushWorkWord tape).step? cfg 0 =
      some ⟨{cfg.tapes with
        state := some ()
        workTapePos := Function.update cfg.tapes.workTapePos tape (cfg.tapes.workTapePos tape + 1)},
        bit :: cfg.stack⟩ := by
  simp only [step?, actions, hstate, pushWorkWord, hs, List.getElem?_cons_zero, Option.bind_some,
    AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_push, Option.map_some, Option.toList_none,
    List.append_nil, Turing.Action.apply, moveInputPos_zero]
  congr 3
  funext i
  by_cases hi : i = tape <;> simp [hi, Function.update]

private theorem pushWorkWord_step_blank {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (hstate : cfg.tapes.state = some ())
    (hs : cfg.tapes.workTapeSymbols tape = none) :
    (pushWorkWord tape).step? cfg 0 =
      some ⟨{cfg.tapes with state := none}, cfg.stack⟩ := by
  simp [step?, actions, hstate, pushWorkWord, hs, AuxPDA.Action.apply?, Turing.Action.apply]

/-- A blank-terminated word of length `n` is pushed in exactly `n + 1` transitions, including
the final read of the blank. The top of the stack receives the last bit read, and only the
designated work head moves. -/
theorem pushWorkWord_runBranch {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (word : List Bool)
    (hstate : cfg.tapes.state = some ())
    (hword : ∀ j ≤ word.length,
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) = word[j]?) :
    (pushWorkWord tape).runBranch cfg (List.replicate (word.length + 1) 0) =
      some ⟨{cfg.tapes with
        state := none
        workTapePos := Function.update cfg.tapes.workTapePos tape
          (cfg.tapes.workTapePos tape + (word.length : ℤ))}, word.reverse ++ cfg.stack⟩ := by
  induction word generalizing cfg with
  | nil =>
    have hs : cfg.tapes.workTapeSymbols tape = none := by
      simpa [Turing.Cfg.workTapeSymbols] using hword 0 (Nat.zero_le _)
    simp [runBranch, pushWorkWord_step_blank tape cfg hstate hs]
  | cons bit rest ih =>
    have hs : cfg.tapes.workTapeSymbols tape = some bit := by
      simpa [Turing.Cfg.workTapeSymbols] using hword 0 (Nat.zero_le _)
    let next : AuxPDA.Cfg k Bool Bool Unit wordIn := ⟨{cfg.tapes with
        state := some ()
        workTapePos := Function.update cfg.tapes.workTapePos tape (cfg.tapes.workTapePos tape + 1)},
      bit :: cfg.stack⟩
    have hsuffix : ∀ j ≤ rest.length,
        next.tapes.workTapes tape (next.tapes.workTapePos tape + (j : ℤ)) = rest[j]? := by
      intro j hj
      have h := hword (j + 1) (by simpa using Nat.succ_le_succ hj)
      simpa [next, Int.add_assoc, Int.add_comm (1 : ℤ)] using h
    have hrun := ih next rfl hsuffix
    rw [List.length_cons, List.replicate_succ, runBranch,
      pushWorkWord_step_bit tape bit cfg hstate hs]
    change (pushWorkWord tape).runBranch next _ = _
    rw [hrun]
    simp [next, Function.update, List.reverse_cons, List.append_assoc, Int.add_assoc,
      Int.add_comm (1 : ℤ)]

/-- Every push branch halts within the word length plus the closing blank test. -/
theorem pushWorkWord_haltsWithin {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (word : List Bool)
    (hstate : cfg.tapes.state = some ())
    (hword : ∀ j ≤ word.length,
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) = word[j]?) :
    (pushWorkWord tape).HaltsWithin (word.length + 1) cfg := by
  rw [← List.length_replicate (a := (0 : ℕ)) (n := word.length + 1)]
  refine (pushWorkWord tape).haltsWithin_of_runBranch_of_actions_length_le_one
    ?_ (pushWorkWord_runBranch tape cfg word hstate hword) rfl
  intro c
  cases hc : c.tapes.state <;> cases hw : c.tapes.workTapeSymbols tape <;>
    simp [actions, pushWorkWord, hc, hw]

/-- Pop a bit into every nonblank cell encountered on the designated work tape, moving right.
The first blank terminates the transfer. If the stack runs out first, the machine halts
with a false output instead of attempting to pop an empty stack. -/
def popWorkWord (tape : Fin k) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ work top :=
    match work tape, top with
    | none, _ => [⟨⟨0, fun _ => (none, 0), none, none⟩, .stay⟩]
    | some _, none => [⟨⟨0, fun _ => (none, 0), some false, none⟩, .stay⟩]
    | some _, some bit =>
      [⟨⟨0, fun i => if i = tape then (some (some bit), 1) else (none, 0), none, some ()⟩, .pop⟩]

private theorem popWorkWord_step_bit {wordIn : List Bool} (tape : Fin k) (bit : Bool)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (stack : List Bool)
    (hstate : cfg.tapes.state = some ()) (hstack : cfg.stack = bit :: stack)
    (hmark : (cfg.tapes.workTapeSymbols tape).isSome) :
    (popWorkWord tape).step? cfg 0 =
      some ⟨{cfg.tapes with
        state := some ()
        workTapes := Function.update cfg.tapes.workTapes tape
          (Function.update (cfg.tapes.workTapes tape) (cfg.tapes.workTapePos tape) (some bit))
        workTapePos := Function.update cfg.tapes.workTapePos tape (cfg.tapes.workTapePos tape + 1)},
        stack⟩ := by
  cases hs : cfg.tapes.workTapeSymbols tape with
  | none => simp [hs] at hmark
  | some mark =>
    simp only [step?, actions, hstate, popWorkWord, hs, AuxPDA.Cfg.topSym, hstack, List.head?_cons,
      List.getElem?_cons_zero, Option.bind_some, AuxPDA.Action.apply?,
      AuxPDA.StackOp.apply?_pop_cons, Option.map_some, Turing.Action.apply, moveInputPos_zero,
      Option.toList_none, List.append_nil]
    congr 3
    · funext i
      by_cases hi : i = tape <;> simp [hi, Function.update]
    · funext i
      by_cases hi : i = tape <;> simp [hi, Function.update]

private theorem popWorkWord_step_blank {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (hstate : cfg.tapes.state = some ())
    (hs : cfg.tapes.workTapeSymbols tape = none) :
    (popWorkWord tape).step? cfg 0 =
      some ⟨{cfg.tapes with state := none}, cfg.stack⟩ := by
  simp [step?, actions, hstate, popWorkWord, hs, AuxPDA.Action.apply?, Turing.Action.apply]

open MultiTapeTM.CopyBlock in
private theorem writePoppedBlock_cons (initial : ℤ → Option Bool) (pos : ℤ) (bit : Bool)
    (word : List Bool) :
    writeBlock (Function.update initial pos (some bit)) (pos + 1)
        (fun j => word[j.toNat]?) word.length =
      writeBlock initial pos (fun j => (bit :: word)[j.toNat]?) (word.length + 1) := by
  funext z
  by_cases hz : z = pos
  · subst z
    simp [writeBlock, Function.update]
  · rw [writeBlock, writeBlock]
    have hinterval : pos + 1 ≤ z ∧ z < pos + 1 + (word.length : ℤ) ↔
        pos ≤ z ∧ z < pos + ((word.length + 1 : ℕ) : ℤ) := by omega
    simp only [hinterval]
    split
    · rename_i hin
      have hoff : (z - pos).toNat = (z - (pos + 1)).toNat + 1 := by omega
      rw [hoff, List.getElem?_cons_succ]
    · exact Function.update_of_ne hz _ _

open MultiTapeTM.CopyBlock in
/-- With one nonblank work cell per bit, followed by a blank, the native transfer pops the
specified top-first word. It writes the word into those same cells and stops at the blank. -/
theorem popWorkWord_runBranch {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (word rest : List Bool)
    (hstate : cfg.tapes.state = some ()) (hstack : cfg.stack = word ++ rest)
    (hmarks : ∀ j < word.length,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (word.length : ℤ)) = none) :
    (popWorkWord tape).runBranch cfg (List.replicate (word.length + 1) 0) =
      some ⟨{cfg.tapes with
        state := none
        workTapes := Function.update cfg.tapes.workTapes tape
          (writeBlock (cfg.tapes.workTapes tape) (cfg.tapes.workTapePos tape)
            (fun j => word[j.toNat]?) word.length)
        workTapePos := Function.update cfg.tapes.workTapePos tape
          (cfg.tapes.workTapePos tape + (word.length : ℤ))}, rest⟩ := by
  induction word generalizing cfg with
  | nil =>
    have hs : cfg.tapes.workTapeSymbols tape = none := by
      simpa [Turing.Cfg.workTapeSymbols] using hblank
    simp [runBranch, popWorkWord_step_blank tape cfg hstate hs, hstack]
  | cons bit word ih =>
    have hm : (cfg.tapes.workTapeSymbols tape).isSome := by
      simpa [Turing.Cfg.workTapeSymbols] using hmarks 0 (by simp)
    let pos := cfg.tapes.workTapePos tape
    let next : AuxPDA.Cfg k Bool Bool Unit wordIn := ⟨{cfg.tapes with
      state := some ()
      workTapes := Function.update cfg.tapes.workTapes tape
        (Function.update (cfg.tapes.workTapes tape) pos (some bit))
      workTapePos := Function.update cfg.tapes.workTapePos tape (pos + 1)}, word ++ rest⟩
    have hcell (j : ℕ) :
        next.tapes.workTapes tape (next.tapes.workTapePos tape + (j : ℤ)) =
          cfg.tapes.workTapes tape (pos + ((j + 1 : ℕ) : ℤ)) := by
      have hne : pos + 1 + (j : ℤ) ≠ pos := by omega
      simp only [next, Function.update_self]
      rw [Function.update_of_ne hne]
      congr 1
      push_cast
      omega
    have hmark' (j : ℕ) (hj : j < word.length) :
        (next.tapes.workTapes tape (next.tapes.workTapePos tape + (j : ℤ))).isSome := by
      rw [hcell]
      exact hmarks (j + 1) (Nat.succ_lt_succ hj)
    have hblank' : next.tapes.workTapes tape (next.tapes.workTapePos tape + (word.length : ℤ)) =
        none := by rw [hcell]; exact hblank
    have hrun := ih next rfl rfl hmark' hblank'
    rw [List.length_cons, List.replicate_succ, runBranch,
      popWorkWord_step_bit tape bit cfg (word ++ rest) hstate hstack hm]
    change (popWorkWord tape).runBranch next _ = _
    rw [hrun]
    simp [next, pos, Function.update, writePoppedBlock_cons, Int.add_assoc,
      Int.add_comm (1 : ℤ)]

/-- Every pop branch for the marked word halts within its length plus the closing blank test. -/
theorem popWorkWord_haltsWithin {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (word rest : List Bool)
    (hstate : cfg.tapes.state = some ()) (hstack : cfg.stack = word ++ rest)
    (hmarks : ∀ j < word.length,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (word.length : ℤ)) = none) :
    (popWorkWord tape).HaltsWithin (word.length + 1) cfg := by
  rw [← List.length_replicate (a := (0 : ℕ)) (n := word.length + 1)]
  refine (popWorkWord tape).haltsWithin_of_runBranch_of_actions_length_le_one
    ?_ (popWorkWord_runBranch tape cfg word rest hstate hstack hmarks hblank) rfl
  intro c
  cases hc : c.tapes.state <;> cases hw : c.tapes.workTapeSymbols tape <;>
    cases ht : c.topSym <;> simp [actions, popWorkWord, hc, hw, ht]

end Turing.CountingAuxPDA
