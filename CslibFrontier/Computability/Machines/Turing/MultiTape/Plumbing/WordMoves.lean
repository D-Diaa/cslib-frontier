/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run.FirstStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
import Mathlib.Tactic.FinCases

/-!
# Moving words between the ends of tapes

Small native machines that move a word along its tape or between two tapes, specified by runs
between `Turing.tapesCfg` configurations (`Turing.MultiTapeTM.RunsBetween`), so that the words may
sit anywhere on their tapes. They implement a stack kept on a tape that grows to the left.

## Main definitions

* `Turing.MultiTapeTM.forwardWork`: the upstream scan to the first blank after a word.
* `Turing.MultiTapeTM.clearWorkFromCursor`: erase a work word from an interior head position.
* `Turing.MultiTapeTM.clearWorkTapes`: clear a list of work tapes with independently placed words.
* `Turing.MultiTapeTM.resetMarkedWorkWindow`: clear a work-tape interval around the origin and
  restore its centre, using a contiguous marker word on a separate tape.
* `Turing.MultiTapeTM.copyBack`: move a word, read from its end, to the front of the word on a
  second tape.
* `Turing.MultiTapeTM.prependWorkWord`: scan to the end of the first word and move it before
  the second word, preserving the read-only input cursor.
* `Turing.MultiTapeTM.eraseFrame`: erase a framed word (`Turing.MultiTapeTM.frame`) at the front
  of a tape.
* `Turing.MultiTapeTM.popFrame`: move a framed word at the front of a tape to a blank second tape,
  prefixed by `[true, true]`, or write `[false]` there if the first tape is blank.

## Main results

* `Turing.MultiTapeTM.runsBetween_forwardWork`,
  `Turing.MultiTapeTM.runsBetween_clearWorkFromCursor`,
  `Turing.MultiTapeTM.runsBetween_clearWorkTapes`,
  `Turing.MultiTapeTM.runsBetween_copyBack`,
  `Turing.MultiTapeTM.runsBetween_prependWorkWord`, `Turing.MultiTapeTM.runsBetween_eraseFrame`,
  `Turing.MultiTapeTM.runsBetween_popFrame_nil`,
  `Turing.MultiTapeTM.runsBetween_popFrame_frame`: their runs, in time linear in the words moved.
* `Turing.MultiTapeTM.runFrom_resetMarkedWorkWindow`: exact reset in four traversals of the marker
  word, including both endpoints even when the target tape contains intervening blanks.
-/

public section

namespace Turing

variable {Symbol : Type*} {input : List Symbol}

/-! ### Shifted words -/

lemma tapeOfList_eq_ite (w : List Symbol) (z : ℤ) :
    tapeOfList w z = if 0 ≤ z then w[z.toNat]? else none := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp

lemma tapeOfList_cons_of_ne (x : Symbol) (l : List Symbol) {z : ℤ} (hz : z ≠ 0) :
    tapeOfList (x :: l) z = tapeOfList l (z - 1) := by
  rcases z with (_ | n) | n
  · exact absurd rfl hz
  · rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_sub_cancel_right]
    rfl
  · rw [tapeOfList_negSucc, (tapeOfList_eq_none_iff _ _).mpr (Or.inl (by omega))]

/-- Writing after the end of a shifted word appends to it. -/
lemma update_shifted_append (w : List Symbol) (x : Symbol) (o : ℤ) :
    Function.update (fun z => tapeOfList w (z - o)) (o + w.length) (some x) =
      fun z => tapeOfList (w ++ [x]) (z - o) := by
  funext z
  rw [tapeOfList_append_single]
  by_cases hz : z = o + w.length
  · subst hz
    simp
  · rw [Function.update_of_ne hz, Function.update_of_ne (by omega)]

/-- Erasing the first cell of a shifted word drops its first letter. -/
lemma update_shifted_cons_none (x : Symbol) (l : List Symbol) (o : ℤ) :
    Function.update (fun z => tapeOfList (x :: l) (z - o)) o none =
      fun z => tapeOfList l (z - (o + 1)) := by
  funext z
  by_cases hz : z = o
  · subst hz
    rw [Function.update_self]
    exact ((tapeOfList_eq_none_iff _ _).mpr (by omega)).symm
  · rw [Function.update_of_ne hz, tapeOfList_cons_of_ne _ _ (by omega)]
    congr 1
    omega

/-- Erasing the last cell of a shifted word drops its last letter. -/
lemma update_shifted_append_none (l : List Symbol) (x : Symbol) (o : ℤ) :
    Function.update (fun z => tapeOfList (l ++ [x]) (z - o)) (o + l.length) none =
      fun z => tapeOfList l (z - o) := by
  funext z
  by_cases hz : z = o + l.length
  · subst hz
    rw [Function.update_self]
    exact ((tapeOfList_eq_none_iff _ _).mpr (by omega)).symm
  · rw [Function.update_of_ne hz, tapeOfList_append_single, Function.update_of_ne (by omega)]

/-- Writing before the first cell of a shifted word prepends to it. -/
lemma update_shifted_pred (v : List Symbol) (x : Symbol) (o : ℤ) :
    Function.update (fun z => tapeOfList v (z - o)) (o - 1) (some x) =
      fun z => tapeOfList (x :: v) (z - (o - 1)) := by
  funext z
  by_cases hz : z = o - 1
  · subst hz
    simp [tapeOfList_zero]
  · rw [Function.update_of_ne hz, tapeOfList_cons_of_ne _ _ (by omega)]
    congr 1
    omega

/-- The first letter of a shifted word, read at its first cell. -/
lemma tapeOfList_cons_sub_self (x : Symbol) (l : List Symbol) (o : ℤ) :
    tapeOfList (x :: l) (o - o) = some x := by
  rw [sub_self, tapeOfList_zero]
  rfl

/-- The cell after a shifted word is blank. -/
lemma tapeOfList_add_length_sub (w : List Symbol) (o : ℤ) :
    tapeOfList w (o + w.length - o) = none := by
  rw [tapeOfList_eq_none_iff]
  omega

/-- The cell before a shifted word is blank. -/
lemma tapeOfList_sub_one_sub (w : List Symbol) (o : ℤ) : tapeOfList w (o - 1 - o) = none := by
  rw [tapeOfList_eq_none_iff]
  omega

namespace MultiTapeTM

/-! ### Moving the head to the end of a word -/

/-- The upstream frontier scan on a word whose first cell lies at an arbitrary coordinate. -/
theorem runsBetween_forwardWork (w : List Symbol) (o : ℤ) (out : List Symbol) :
    RunsBetween (forwardWork Symbol) (tapesCfg input (fun _ => w) (fun _ => o) (fun _ => o) out)
      (tapesCfg input (fun _ => w) (fun _ => o) (fun _ => o + w.length) out)
      (w.length + 1) (w.length + 1 + 1) := by
  suffices RunsBetween (forwardWork Symbol)
      (tapesCfg input (fun _ => w) (fun _ => o) (fun _ => o) out)
      (tapesCfg input (fun _ => w) (fun _ => o) (fun _ => o + w.length) out)
      (w.length + 1) (1 * (w.length + 1 + 1)) by simpa only [one_mul] using this
  apply RunsBetween.of_runFrom
  have h := congrArg (Cfg.shift (fun _ => o))
    (runFrom_forwardWork (input := input) 1 w out (Nat.zero_add w.length))
  rw [← runFrom_shift] at h
  simpa [tapesCfg, Cfg.shift, Cfg.withState, add_comm] using h

/-- Rewind a work word from its current cursor, then clear it using the upstream word clearer. -/
noncomputable def clearWorkFromCursor (Symbol : Type*) :=
  (rewindWork Symbol).seq (clearWork Symbol).freezeInput

/-- From inside a contiguous work word or at its right frontier, the clearing phase erases
the word and returns to its first cell. The physical input head stays put. -/
theorem runsBetween_clearWorkFromCursor (pos : Fin (input.length + 2)) (w : List Symbol) (o : ℤ)
    (out : List Symbol) (p : ℕ) (hp : p ≤ w.length) :
    RunsBetween (clearWorkFromCursor Symbol)
      ⟨none, pos, fun _ z => tapeOfList w (z - o), fun _ => (p : ℤ) + o, out⟩
      ⟨none, pos, fun _ _ => none, fun _ => o, out⟩
      (p + 2 + 3 * (w.length + 1)) (p + 2 + 3 * (w.length + 1) + 1) := by
  let start : Cfg 1 Symbol Unit input :=
    ⟨none, pos, fun _ => tapeOfList w, fun _ => (p : ℤ), out⟩
  let finish : Cfg 1 Symbol Unit input := ⟨none, pos, fun _ _ => none, fun _ => 0, out⟩
  obtain ⟨pos', ws', e, hclear, ⟨hpos, rfl, rfl⟩, _⟩ :=
    (transformsTapes_clearWork w).freezeInput input pos (fun _ => w) out rfl
  subst pos'
  rw [List.append_nil] at hclear
  have hrewind := runFrom_rewindWork_none (Symbol := Symbol) pos (tapeOfList w) out rfl hp
  have hrun : (clearWorkFromCursor Symbol).runFrom
      (start.withState (some (clearWorkFromCursor Symbol).q₀))
      (p + 2 + 3 * (w.length + 1)) = finish.withState none := by
    refine (runFrom_seq hrewind rfl hclear rfl).trans (Cfg.ext rfl rfl ?_ rfl rfl)
    funext i z
    simp [wordsCfgAt, finish]
  have hshift := (RunsBetween.of_runFrom hrun).shift (fun _ => o)
  simpa only [start, finish, Cfg.shift, zero_add, one_mul] using hshift

/-- The states of a fixed list of work-tape clear operations. -/
@[expose] def ClearWorkTapesState {k : ℕ} : List (Fin k) → Type
  | [] => Unit
  | _ :: rest => (RewindWorkState ⊕ (Unit ⊕ RewindWorkState)) ⊕ ClearWorkTapesState rest

instance {k : ℕ} (tapes : List (Fin k)) : Fintype (ClearWorkTapesState tapes) := by
  induction tapes with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons i rest ih =>
    letI := ih
    exact inferInstanceAs (Fintype
      ((RewindWorkState ⊕ (Unit ⊕ RewindWorkState)) ⊕ ClearWorkTapesState rest))

/-- Clear a fixed list of selected work tapes and leave every other tape alone. -/
noncomputable def clearWorkTapes {k : ℕ} (Symbol : Type*) (tapes : List (Fin k)) :
    MultiTapeTM k Symbol (ClearWorkTapesState tapes) :=
  match tapes with
  | [] => nop k Symbol
  | i :: rest => ((clearWorkFromCursor Symbol).extendTapes (tapeEmb i)).seq
      (clearWorkTapes Symbol rest)

/-- Clear the selected contiguous words, from individual head positions inside the words or at
their right frontiers. Each cleared head returns to the original first cell of its word. -/
theorem runsBetween_clearWorkTapes {k : ℕ} (tapes : List (Fin k)) (hn : tapes.Nodup)
    (c : Cfg k Symbol Unit input) (words : Fin k → List Symbol) (origins : Fin k → ℤ)
    (offsets : Fin k → ℕ)
    (ht : ∀ i ∈ tapes, c.workTapes i = fun z => tapeOfList (words i) (z - origins i))
    (hh : ∀ i ∈ tapes, c.workTapePos i = (offsets i : ℤ) + origins i)
    (hb : ∀ i ∈ tapes, offsets i ≤ (words i).length) :
    let cost := (tapes.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1
    RunsBetween (clearWorkTapes Symbol tapes) c
      { c with
        workTapes := fun i => if i ∈ tapes then fun _ => none else c.workTapes i
        workTapePos := fun i => if i ∈ tapes then origins i else c.workTapePos i }
      cost (k * (cost + 1)) := by
  induction tapes generalizing c with
  | nil =>
    apply RunsBetween.of_runFrom
    simp only [clearWorkTapes, List.map_nil, List.sum_nil, Nat.zero_add, List.not_mem_nil,
      ite_false]
    exact runFrom_nop_withState c
  | cons i rest ih =>
    obtain ⟨hi, hrest⟩ := List.nodup_cons.mp hn
    let mid : Cfg k Symbol Unit input := { c with
      workTapes := Function.update c.workTapes i (fun _ => none)
      workTapePos := Function.update c.workTapePos i (origins i) }
    have hview : viewCfg (tapeEmb i) c =
        ⟨c.state, c.inputPos, fun _ z => tapeOfList (words i) (z - origins i),
          fun _ => (offsets i : ℤ) + origins i, c.output⟩ :=
      Cfg.ext rfl rfl (funext fun _ => ht i List.mem_cons_self)
        (funext fun _ => hh i List.mem_cons_self) rfl
    let cleared : Cfg 1 Symbol Unit input :=
      ⟨none, c.inputPos, fun _ _ => none, fun _ => origins i, c.output⟩
    have hfirst : RunsBetween ((clearWorkFromCursor Symbol).extendTapes (tapeEmb i)) c mid
        (offsets i + 2 + 3 * ((words i).length + 1))
        (offsets i + 2 + 3 * ((words i).length + 1) + 1 + (k - 1)) := by
      have hsmall := runsBetween_clearWorkFromCursor c.inputPos (words i)
        (origins i) c.output (offsets i) (hb i List.mem_cons_self)
      have hsmall' : RunsBetween (clearWorkFromCursor Symbol) (viewCfg (tapeEmb i) c) cleared
          (offsets i + 2 + 3 * ((words i).length + 1))
          (offsets i + 2 + 3 * ((words i).length + 1) + 1) := by
        rw [hview]
        exact hsmall
      have h := hsmall'.extendTapes (tapeEmb i) (c := c)
      refine ⟨?_, h.2⟩
      rw [h.1, embed_tapeEmb]
      rfl
    have hn' (j) (hj : j ∈ rest) : j ≠ i := fun he => hi (he ▸ hj)
    have htail := ih hrest mid
      (fun j hj => (Function.update_of_ne (hn' j hj) _ _).trans (ht j (List.mem_cons_of_mem _ hj)))
      (fun j hj => (Function.update_of_ne (hn' j hj) _ _).trans (hh j (List.mem_cons_of_mem _ hj)))
      (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    have heq : ({ mid with
        workTapes := fun j => if j ∈ rest then fun _ => none else mid.workTapes j
        workTapePos := fun j => if j ∈ rest then origins j else mid.workTapePos j } :
        Cfg k Symbol Unit input) = { c with
        workTapes := fun j => if j ∈ i :: rest then fun _ => none else c.workTapes j
        workTapePos := fun j => if j ∈ i :: rest then origins j else c.workTapePos j } := by
      refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl <;>
        by_cases hj : j ∈ rest <;> by_cases he : j = i <;>
          simp [mid, List.mem_cons, hj, he]
    have hfull := hfirst.seq htail
    rw [heq] at hfull
    apply RunsBetween.of_runFrom
    simpa only [clearWorkTapes, ClearWorkTapesState, List.map_cons, List.sum_cons, Nat.add_assoc]
      using hfull.1

/-! ### Moving a word to the front of another -/

/-- The states of `Turing.MultiTapeTM.copyBack`. -/
inductive CopyBackState
  /-- Step both heads left. -/
  | first
  /-- Move one letter. -/
  | loop
  deriving DecidableEq

instance : Fintype CopyBackState := ⟨{.first, .loop}, fun q => by cases q <;> simp⟩

/-- Started with the head of tape `0` on the cell after a word and the head of tape `1` on the
first cell of another, moves the first word letter by letter, from its end, to the front of the
second, erasing it, and halts with both heads on the first cells of their words. -/
noncomputable def copyBack (Symbol : Type*) : MultiTapeTM 2 Symbol CopyBackState :=
  ofTr .first fun q _ work =>
    match q with
    | .first =>
      { inputTape := 0, workTapes := fun _ => (none, -1), output := none, state := some .loop }
    | .loop =>
      match work 0 with
      | some x =>
        { inputTape := 0, workTapes := ![(some none, -1), (some (some x), -1)], output := none,
          state := some .loop }
      | none => { inputTape := 0, workTapes := fun _ => (none, 1), output := none, state := none }

theorem runFrom_copyBack_loop (w v u : List Symbol) (oA oB oB' : ℤ) (hu : u = w ++ v)
    (hB : oB' = oB - w.length) (out : List Symbol) :
    (copyBack Symbol).runFrom ((tapesCfg input ![w, v] ![oA, oB] ![oA + w.length - 1, oB - 1]
      out).withState (some .loop)) (w.length + 1) =
      (tapesCfg input ![[], u] ![oA, oB'] ![oA, oB'] out).withState none := by
  induction w using List.reverseRecOn generalizing v oB with
  | nil =>
    subst hu hB
    simp only [List.length_nil, Nat.zero_add, Nat.cast_zero, sub_zero, add_zero]
    rw [runFrom_one]
    refine step_tapesCfg (a := ⟨0, fun _ => (none, 1), none, none⟩) ?_ rfl rfl
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)
    simp only [copyBack, tr_ofTr, Matrix.cons_val_zero, tapeOfList_sub_one_sub]
  | append_singleton l x ih =>
    rw [show (l ++ [x]).length + 1 = l.length + 1 + 1 by simp, runFrom_succ_eq_step,
      step_tapesCfg (a := ⟨0, ![(some none, -1), (some (some x), -1)], none, some .loop⟩)
        (ws' := ![l, x :: v]) (o' := ![oA, oB - 1]) (h' := ![oA + l.length - 1, oB - 1 - 1])
        ?_ rfl rfl ?_ ?_]
    · exact ih (x :: v) (oB - 1) (by simp [hu]) (by simp [hB]; omega)
    · have hr : tapeOfList (l ++ [x]) (oA + ((l ++ [x]).length : ℤ) - 1 - oA) = some x := by
        rw [show oA + ((l ++ [x]).length : ℤ) - 1 - oA = (l.length : ℕ) by simp; omega,
          tapeOfList_ofNat]
        simp
      simp only [copyBack, tr_ofTr, Matrix.cons_val_zero, hr]
    · intro i
      fin_cases i
      · dsimp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [show oA + ((l ++ [x]).length : ℤ) - 1 = oA + l.length by
          simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega,
          update_shifted_append_none]
      · dsimp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact update_shifted_pred v x oB
    · intro i
      fin_cases i
      · simp; omega
      · simp; omega

theorem runsBetween_copyBack (w v : List Symbol) (oA oB : ℤ) (out : List Symbol) :
    RunsBetween (copyBack Symbol) (tapesCfg input ![w, v] ![oA, oB] ![oA + w.length, oB] out)
      (tapesCfg input ![[], w ++ v] ![oA, oB - w.length] ![oA, oB - w.length] out)
      (w.length + 2) (2 * (w.length + 2 + 1)) := by
  refine RunsBetween.of_runFrom ?_
  rw [runFrom_succ_eq_step,
    step_tapesCfg (a := ⟨0, fun _ => (none, -1), none, some .loop⟩)
      (ws' := ![w, v]) (o' := ![oA, oB]) (h' := ![oA + w.length - 1, oB - 1])
      (by simp only [copyBack, tr_ofTr, q₀_ofTr]) rfl rfl (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp <;> omega)]
  exact runFrom_copyBack_loop w v _ oA oB _ rfl rfl out

/-- Move the word on tape zero in front of the word on tape one. Both heads start
at the beginnings of their respective words, and the input head is stationary. -/
noncomputable def prependWorkWord (Symbol : Type*) :
    MultiTapeTM 2 Symbol (Unit ⊕ CopyBackState) :=
  (((forwardWork Symbol).extendTapes (tapeEmb 0)).seq (copyBack Symbol)).freezeInput

/-- The first tape is cleared, and the second head ends at the first cell of the joined word.
The move takes linear time in the first word's length, independent of the second. -/
theorem runsBetween_prependWorkWord (w v : List Symbol) (oA oB : ℤ)
    (pos : Fin (input.length + 2)) (out : List Symbol) :
    RunsBetween (prependWorkWord Symbol)
      (FreezeInput.atPos pos (tapesCfg [] ![w, v] ![oA, oB] ![oA, oB] out))
      (FreezeInput.atPos pos (tapesCfg [] ![[], w ++ v] ![oA, oB - w.length]
        ![oA, oB - w.length] out))
      (w.length + 1 + (w.length + 2)) (2 * (w.length + 1 + (w.length + 2) + 1)) := by
  let start := tapesCfg [] ![w, v] ![oA, oB] ![oA, oB] out
  let middle := tapesCfg [] ![w, v] ![oA, oB] ![oA + w.length, oB] out
  have hscan := runsBetween_forwardWork (input := []) w oA out
  have hview : viewCfg (tapeEmb 0) start =
      tapesCfg [] (fun _ => w) (fun _ => oA) (fun _ => oA) out := by
    simp [start, tapeEmb_apply]
  rw [← hview] at hscan
  have hmid : embed (tapeEmb 0)
      (tapesCfg [] (fun _ => w) (fun _ => oA) (fun _ => oA + w.length) out)
      start.workTapes start.workTapePos = middle := by
    apply embed_tapesCfg (ws := ![w, v]) (o := ![oA, oB]) (h := ![oA, oB])
    · simp [tapeEmb_apply]
    · intro i hi
      fin_cases i
      · exact (hi ⟨0, rfl⟩).elim
      · simp
  have hfirst := hscan.extendTapes (tapeEmb 0)
  rw [hmid] at hfirst
  have hfull := hfirst.seq (runsBetween_copyBack (input := []) w v oA oB out)
  apply RunsBetween.of_runFrom
  change (((forwardWork Symbol).extendTapes (tapeEmb 0)).seq (copyBack Symbol)).freezeInput.runFrom
    (FreezeInput.atPos pos (start.withState (some _))) _ = _
  rw [FreezeInput.runFrom_atPos]
  exact congrArg (FreezeInput.atPos pos) hfull.1

/-! ### Erasing a framed word -/

/-- The states of `Turing.MultiTapeTM.eraseFrame`. -/
inductive EraseFrameState
  /-- At the start of a pair, or at the final `false`. -/
  | loop
  /-- At the second cell of a pair. -/
  | bit
  deriving DecidableEq

instance : Fintype EraseFrameState := ⟨{.loop, .bit}, fun q => by cases q <;> simp⟩

/-- Erases the framed word at the head of its only tape, moving right, and halts on the cell after
it. -/
noncomputable def eraseFrame : MultiTapeTM 1 Bool EraseFrameState :=
  ofTr .loop fun q _ work =>
    match q, work 0 with
    | .loop, some true =>
      { inputTape := 0, workTapes := fun _ => (some none, 1), output := none, state := some .bit }
    | .loop, some false =>
      { inputTape := 0, workTapes := fun _ => (some none, 1), output := none, state := none }
    | .bit, some _ =>
      { inputTape := 0, workTapes := fun _ => (some none, 1), output := none, state := some .loop }
    | _, none => { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }

theorem runFrom_eraseFrame (w rest u : List Bool) (o o' : ℤ) {input : List Bool}
    (hu : u = frame w ++ rest) (ho : o' = o + (2 * w.length + 1 : ℕ)) (out : List Bool) :
    eraseFrame.runFrom ((tapesCfg input (fun _ => u) (fun _ => o) (fun _ => o) out).withState
      (some .loop)) (2 * w.length + 1) =
      (tapesCfg input (fun _ => rest) (fun _ => o') (fun _ => o') out).withState none := by
  induction w generalizing u o with
  | nil =>
    subst hu ho
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, frame_nil, List.singleton_append]
    rw [runFrom_one]
    refine step_tapesCfg (a := ⟨0, fun _ => (some none, 1), none, none⟩) ?_ rfl rfl
      (fun _ => update_shifted_cons_none _ _ _) (fun _ => by simp)
    simp only [eraseFrame, tr_ofTr, tapeOfList_cons_sub_self]
  | cons b w ih =>
    subst hu
    rw [frame_cons, show 2 * (b :: w).length + 1 = 2 * w.length + 1 + 1 + 1 by simp; omega,
      runFrom_succ_eq_step, runFrom_succ_eq_step, List.cons_append, List.cons_append,
      step_tapesCfg (a := ⟨0, fun _ => (some none, 1), none, some .bit⟩)
        (ws' := fun _ => b :: (frame w ++ rest)) (o' := fun _ => o + 1) (h' := fun _ => o + 1)
        (by simp only [eraseFrame, tr_ofTr, tapeOfList_cons_sub_self]) rfl rfl
        (fun _ => update_shifted_cons_none _ _ _) (fun _ => by simp),
      step_tapesCfg (a := ⟨0, fun _ => (some none, 1), none, some .loop⟩)
        (ws' := fun _ => frame w ++ rest) (o' := fun _ => o + 1 + 1) (h' := fun _ => o + 1 + 1)
        (by simp only [eraseFrame, tr_ofTr, tapeOfList_cons_sub_self]) rfl rfl
        (fun _ => update_shifted_cons_none _ _ _) (fun _ => by simp)]
    exact ih _ (o + 1 + 1) rfl (by simp [ho]; omega)

theorem runsBetween_eraseFrame (w rest : List Bool) (o : ℤ) {input : List Bool}
    (out : List Bool) :
    RunsBetween eraseFrame (tapesCfg input (fun _ => frame w ++ rest) (fun _ => o) (fun _ => o) out)
      (tapesCfg input (fun _ => rest) (fun _ => o + (frame w).length)
        (fun _ => o + (frame w).length) out)
      (2 * w.length + 1) (2 * w.length + 1 + 1) :=
  (RunsBetween.of_runFrom (runFrom_eraseFrame (input := input) w rest _ o _ rfl
    (by simp [length_frame]) out)).mono le_rfl (by omega)

/-! ### Popping a framed word -/

/-- The states of `Turing.MultiTapeTM.popFrame`. -/
inductive PopFrameState
  /-- Reading the first cell of tape `0`. -/
  | start
  /-- Writing the second `true` of the prefix. -/
  | pre
  /-- At the start of a pair, or at the final `false`. -/
  | loop
  /-- At the second cell of a pair. -/
  | bit
  deriving DecidableEq

instance : Fintype PopFrameState := ⟨{.start, .pre, .loop, .bit}, fun q => by cases q <;> simp⟩

/-- If tape `0` is blank under its head, writes `false` at the head of tape `1`. Otherwise writes
`[true, true]` and then moves the framed word at the head of tape `0` there, erasing it. Both
heads move right as they go. The specifications below start with a blank tape `1`; the loop
`Turing.MultiTapeTM.runFrom_popFrame_loop` appends to any word ending before the head. -/
noncomputable def popFrame : MultiTapeTM 2 Bool PopFrameState :=
  ofTr .start fun q _ work =>
    match q, work 0 with
    | .start, none =>
      { inputTape := 0, workTapes := ![(none, 0), (some (some false), 1)], output := none,
        state := none }
    | .start, some _ =>
      { inputTape := 0, workTapes := ![(none, 0), (some (some true), 1)], output := none,
        state := some .pre }
    | .pre, _ =>
      { inputTape := 0, workTapes := ![(none, 0), (some (some true), 1)], output := none,
        state := some .loop }
    | .loop, some true =>
      { inputTape := 0, workTapes := ![(some none, 1), (some (some true), 1)], output := none,
        state := some .bit }
    | .loop, some false =>
      { inputTape := 0, workTapes := ![(some none, 1), (some (some false), 1)], output := none,
        state := none }
    | .bit, some b =>
      { inputTape := 0, workTapes := ![(some none, 1), (some (some b), 1)], output := none,
        state := some .loop }
    | _, none => { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }

theorem runFrom_popFrame_loop (w rest u acc acc' : List Bool) (oS oS' oR hR' : ℤ)
    {input : List Bool} (hu : u = frame w ++ rest) (hacc : acc' = acc ++ frame w)
    (hS : oS' = oS + (2 * w.length + 1 : ℕ)) (hR : hR' = oR + acc'.length) (out : List Bool) :
    popFrame.runFrom ((tapesCfg input ![u, acc] ![oS, oR] ![oS, oR + acc.length] out).withState
      (some .loop)) (2 * w.length + 1) =
      (tapesCfg input ![rest, acc'] ![oS', oR] ![oS', hR'] out).withState none := by
  induction w generalizing u acc oS with
  | nil =>
    subst hu hacc hS hR
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, frame_nil, List.singleton_append]
    rw [runFrom_one]
    refine step_tapesCfg (a := ⟨0, ![(some none, 1), (some (some false), 1)], none, none⟩) ?_ rfl
      rfl ?_ ?_
    · simp only [popFrame, tr_ofTr, Matrix.cons_val_zero, tapeOfList_cons_sub_self]
    · intro i
      fin_cases i
      · exact update_shifted_cons_none _ _ _
      · exact update_shifted_append _ _ _
    · intro i
      fin_cases i
      · simp
      · simp; omega
  | cons b w ih =>
    subst hu
    rw [frame_cons, show 2 * (b :: w).length + 1 = 2 * w.length + 1 + 1 + 1 by simp; omega,
      runFrom_succ_eq_step, runFrom_succ_eq_step, List.cons_append, List.cons_append,
      step_tapesCfg (a := ⟨0, ![(some none, 1), (some (some true), 1)], none, some .bit⟩)
        (ws' := ![b :: (frame w ++ rest), acc ++ [true]]) (o' := ![oS + 1, oR])
        (h' := ![oS + 1, oR + (acc ++ [true]).length])
        (by simp only [popFrame, tr_ofTr, Matrix.cons_val_zero, tapeOfList_cons_sub_self]) rfl rfl
        (fun i => by
          fin_cases i
          · exact update_shifted_cons_none _ _ _
          · exact update_shifted_append _ _ _)
        (fun i => by fin_cases i <;> simp; omega),
      step_tapesCfg (a := ⟨0, ![(some none, 1), (some (some b), 1)], none, some .loop⟩)
        (ws' := ![frame w ++ rest, acc ++ [true] ++ [b]]) (o' := ![oS + 1 + 1, oR])
        (h' := ![oS + 1 + 1, oR + (acc ++ [true] ++ [b]).length])
        (by simp only [popFrame, tr_ofTr, Matrix.cons_val_zero, tapeOfList_cons_sub_self]) rfl rfl
        (fun i => by
          fin_cases i
          · exact update_shifted_cons_none _ _ _
          · exact update_shifted_append _ _ _)
        (fun i => by fin_cases i <;> simp; omega)]
    exact ih _ _ (oS + 1 + 1) rfl (by simp [hacc, frame_cons]) (by simp [hS]; omega)

/-- On a blank tape `0`, `popFrame` writes `[false]`. -/
theorem runsBetween_popFrame_nil (oS oR : ℤ) {input : List Bool} (out : List Bool) :
    RunsBetween popFrame (tapesCfg input ![[], []] ![oS, oR] ![oS, oR] out)
      (tapesCfg input ![[], [false]] ![oS, oR] ![oS, oR + 1] out) 1 (2 * (1 + 1)) := by
  refine RunsBetween.of_runFrom ?_
  rw [runFrom_one]
  refine step_tapesCfg (a := ⟨0, ![(none, 0), (some (some false), 1)], none, none⟩)
    (by simp only [popFrame, tr_ofTr, q₀_ofTr, Matrix.cons_val_zero, tapeOfList_nil]) rfl rfl ?_
    (fun i => by fin_cases i <;> simp)
  intro i
  fin_cases i
  · rfl
  · simpa using update_shifted_append ([] : List Bool) false oR

/-- On a framed word `frame w` at the head of tape `0`, `popFrame` moves it to tape `1` as
`frame (true :: w)`. -/
theorem runsBetween_popFrame_frame (w rest : List Bool) (oS oR : ℤ) {input : List Bool}
    (out : List Bool) :
    RunsBetween popFrame (tapesCfg input ![frame w ++ rest, []] ![oS, oR] ![oS, oR] out)
      (tapesCfg input ![rest, frame (true :: w)] ![oS + (frame w).length, oR]
        ![oS + (frame w).length, oR + (frame (true :: w)).length] out)
      (2 * w.length + 3) (2 * (2 * w.length + 3 + 1)) := by
  refine RunsBetween.of_runFrom ?_
  obtain ⟨x, l, hxl⟩ : ∃ x l, frame w ++ rest = x :: l := by
    cases w <;> exact ⟨_, _, rfl⟩
  rw [show 2 * w.length + 3 = 2 * w.length + 1 + 1 + 1 by omega, runFrom_succ_eq_step,
    runFrom_succ_eq_step,
    step_tapesCfg (a := ⟨0, ![(none, 0), (some (some true), 1)], none, some .pre⟩)
      (ws' := ![frame w ++ rest, [true]]) (o' := ![oS, oR]) (h' := ![oS, oR + 1])
      (by simp only [popFrame, tr_ofTr, q₀_ofTr, Matrix.cons_val_zero, hxl,
        tapeOfList_cons_sub_self])
      rfl rfl
      (fun i => by
        fin_cases i
        · rfl
        · simpa using update_shifted_append ([] : List Bool) true oR)
      (fun i => by fin_cases i <;> simp),
    step_tapesCfg (a := ⟨0, ![(none, 0), (some (some true), 1)], none, some .loop⟩)
      (ws' := ![frame w ++ rest, [true, true]]) (o' := ![oS, oR])
      (h' := ![oS, oR + ([true, true] : List Bool).length])
      (by simp only [popFrame, tr_ofTr]) rfl rfl
      (fun i => by
        fin_cases i
        · rfl
        · simpa using update_shifted_append ([true] : List Bool) true oR)
      (fun i => by fin_cases i <;> simp; omega)]
  exact runFrom_popFrame_loop w rest _ [true, true] _ oS _ oR _ rfl (by simp [frame_cons])
    (by simp [length_frame]) (by simp [length_frame]) out

/-- Work-window traversal. The marker tape is read twice from left to right. -/
inductive WorkWindowResetState where
  | sweep (right : Bool)
  | rewind (right : Bool)
  | restore
  deriving Fintype

private def workWindowDirection (right : Bool) : SignType :=
  if right then 1 else -1

/-- Clear both halves of a work-tape window and write `initial` at the centre.
The second tape supplies the radius as the length of a contiguous word. -/
def resetMarkedWorkWindow {Symbol : Type*} (initial : Symbol) :
    MultiTapeTM 2 Symbol WorkWindowResetState :=
  ofTr (.sweep true) fun control _ work =>
    match control with
    | .sweep right =>
      let dir := workWindowDirection right
      if (work 1).isSome then
        ⟨0, ![(some none, dir), (none, 1)], none, some (.sweep right)⟩
      else
        ⟨0, ![(some none, -dir), (none, -1)], none, some (.rewind right)⟩
    | .rewind right =>
      let dir := workWindowDirection right
      if (work 1).isSome then
        ⟨0, ![(none, -dir), (none, -1)], none, some (.rewind right)⟩
      else
        ⟨0, ![(none, dir), (none, 1)], none,
          some (if right then .sweep false else .restore)⟩
    | .restore => ⟨0, ![(some (some initial), 0), (none, 0)], none, none⟩

private def workWindowResetCfg {Symbol : Type*} {word : List Symbol}
    (state : Option WorkWindowResetState) (ip : Fin (word.length + 2))
    (data : ℤ → Option Symbol) (marker out : List Symbol) (right : Bool) (pos : ℤ) :
    Cfg 2 Symbol WorkWindowResetState word :=
  ⟨state, ip, ![data, tapeOfList marker], ![(workWindowDirection right : ℤ) * pos, pos], out⟩

private def clearWorkHalf {Symbol : Type*} (data : ℤ → Option Symbol) (right : Bool)
    (steps : ℕ) (cell : ℤ) : Option Symbol :=
  if ∃ j : ℕ, j < steps ∧ cell = (workWindowDirection right : ℤ) * (j : ℤ) then none
  else data cell

private theorem update_clearWorkHalf {Symbol : Type*} (data : ℤ → Option Symbol)
    (right : Bool) (steps : ℕ) :
    Function.update (clearWorkHalf data right steps)
      ((workWindowDirection right : ℤ) * (steps : ℤ)) none =
        clearWorkHalf data right (steps + 1) := by
  funext cell
  rw [Function.update_apply]
  unfold clearWorkHalf
  by_cases he : cell = (workWindowDirection right : ℤ) * (steps : ℤ)
  · rw [ite_eq_left he, ite_eq_left ⟨steps, Nat.lt_succ_self _, he⟩]
  · rw [ite_eq_right he]
    congr 1
    apply propext
    constructor
    · rintro ⟨j, hj, hcell⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hcell⟩
    · rintro ⟨j, hj, hcell⟩
      have hne : j ≠ steps := fun h => he (h ▸ hcell)
      exact ⟨j, by omega, hcell⟩

private theorem resetMarkedWorkWindow_sweep {Symbol : Type*} {word : List Symbol}
    (initial : Symbol) (ip : Fin (word.length + 2)) (data : ℤ → Option Symbol)
    (marker out : List Symbol) (right : Bool) (steps : ℕ) (hs : steps ≤ marker.length) :
    (resetMarkedWorkWindow initial).runFrom
      (workWindowResetCfg (some (.sweep right)) ip data marker out right 0) steps =
        workWindowResetCfg (some (.sweep right)) ip (clearWorkHalf data right steps)
          marker out right steps := by
  induction steps with
  | zero =>
    have hzero : clearWorkHalf data right 0 = data := by
      funext z
      simp [clearWorkHalf]
    rw [hzero]
    rfl
  | succ steps ih =>
    have hread : tapeOfList marker (steps : ℤ) = some (marker[steps]'(by omega)) := by
      rw [tapeOfList_ofNat]
      exact List.getElem?_eq_getElem (by omega)
    rw [runFrom_succ, ih (by omega), step_of_state rfl]
    simp only [resetMarkedWorkWindow, tr_ofTr, workWindowResetCfg, Cfg.workTapeSymbols,
      Matrix.cons_val_one, Matrix.cons_val_zero, hread, Option.isSome_some, ite_true]
    refine Cfg.ext rfl (by simp [Action.apply]) ?_ ?_ (by simp [Action.apply])
    · funext tape
      fin_cases tape
      · exact update_clearWorkHalf data right steps
      · rfl
    · funext tape
      fin_cases tape
      · change (workWindowDirection right : ℤ) * (steps : ℤ) + (workWindowDirection right : ℤ) =
          (workWindowDirection right : ℤ) * (↑(steps + 1) : ℤ)
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      · simp [Action.apply]

private theorem resetMarkedWorkWindow_rewind {Symbol : Type*} {word : List Symbol}
    (initial : Symbol) (ip : Fin (word.length + 2)) (data : ℤ → Option Symbol)
    (marker out : List Symbol) (right : Bool) (steps : ℕ) (hs : steps ≤ marker.length) :
    (resetMarkedWorkWindow initial).runFrom
      (workWindowResetCfg (some (.rewind right)) ip data marker out right (marker.length - 1))
      steps =
        workWindowResetCfg (some (.rewind right)) ip data marker out right
          ((marker.length : ℤ) - 1 - (steps : ℤ)) := by
  induction steps with
  | zero => simp [runFrom]
  | succ steps ih =>
    let j : ℕ := marker.length - 1 - steps
    have hj : (j : ℤ) = (marker.length : ℤ) - 1 - steps := by omega
    have hread : tapeOfList marker ((marker.length : ℤ) - 1 - steps) =
        some (marker[j]'(by omega)) := by
      rw [← hj, tapeOfList_ofNat]
      exact List.getElem?_eq_getElem (by omega)
    rw [runFrom_succ, ih (by omega), step_of_state rfl]
    simp only [resetMarkedWorkWindow, tr_ofTr, workWindowResetCfg, Cfg.workTapeSymbols,
      Matrix.cons_val_one, Matrix.cons_val_zero, hread, Option.isSome_some, ite_true]
    refine Cfg.ext rfl (by simp [Action.apply]) ?_ ?_ (by simp [Action.apply])
    · funext tape
      fin_cases tape <;> rfl
    · funext tape
      fin_cases tape
      · cases right <;> simp [Action.apply, workWindowDirection] <;> omega
      · simp [Action.apply]; omega

private theorem resetMarkedWorkWindow_half {Symbol : Type*} {word : List Symbol}
    (initial : Symbol) (ip : Fin (word.length + 2)) (data : ℤ → Option Symbol)
    (marker out : List Symbol) (right : Bool) :
    (resetMarkedWorkWindow initial).runFrom
      (workWindowResetCfg (some (.sweep right)) ip data marker out right 0)
      (2 * marker.length + 2) =
        workWindowResetCfg (some (if right then .sweep false else .restore)) ip
          (clearWorkHalf data right (marker.length + 1)) marker out right 0 := by
  let n := marker.length
  have hEnd : tapeOfList marker (n : ℤ) = none :=
    (tapeOfList_eq_none_iff _ _).mpr (Or.inr (by omega))
  have hNeg : tapeOfList marker (-1 : ℤ) = none :=
    (tapeOfList_eq_none_iff _ _).mpr (Or.inl (by omega))
  rw [show 2 * marker.length + 2 = n + 1 + n + 1 by omega, runFrom_succ,
    runFrom_add, runFrom_succ,
    resetMarkedWorkWindow_sweep initial ip data marker out right n le_rfl]
  have hturn :
      (resetMarkedWorkWindow initial).step
        (workWindowResetCfg (some (.sweep right)) ip (clearWorkHalf data right n)
          marker out right (n : ℤ)) =
        workWindowResetCfg (some (.rewind right)) ip (clearWorkHalf data right (n + 1))
          marker out right ((n : ℤ) - 1) := by
    rw [step_of_state rfl]
    simp only [resetMarkedWorkWindow, tr_ofTr, workWindowResetCfg, Cfg.workTapeSymbols,
      Matrix.cons_val_one, Matrix.cons_val_zero, hEnd, Option.isSome_none]
    refine Cfg.ext rfl (by simp [Action.apply]) ?_ ?_ (by simp [Action.apply])
    · funext tape
      fin_cases tape
      · exact update_clearWorkHalf data right n
      · rfl
    · funext tape
      fin_cases tape
      · cases right <;> simp [Action.apply, workWindowDirection] <;> omega
      · simp [Action.apply]; omega
  rw [hturn, resetMarkedWorkWindow_rewind initial ip _ marker out right n le_rfl,
    show (marker.length : ℤ) - 1 - (n : ℤ) = -1 by omega, step_of_state rfl]
  simp only [resetMarkedWorkWindow, tr_ofTr, workWindowResetCfg, Cfg.workTapeSymbols,
    Matrix.cons_val_one, Matrix.cons_val_zero, hNeg, Option.isSome_none]
  refine Cfg.ext rfl (by simp [Action.apply]) ?_ ?_ (by simp [Action.apply])
  · funext tape
    fin_cases tape <;> rfl
  · funext tape
    fin_cases tape
    · cases right <;> simp [Action.apply, workWindowDirection]
    · simp [Action.apply]

/-- A marker word of length `r` suffices to reset an arbitrary tape supported on
`[-r,r]`. The restored cell is at the origin and the marker is ready for another call. -/
theorem runFrom_resetMarkedWorkWindow {Symbol : Type*} {word : List Symbol}
    (initial : Symbol) (ip : Fin (word.length + 2)) (data : ℤ → Option Symbol)
    (marker out : List Symbol)
    (hData : ∀ z, (marker.length : ℤ) < |z| → data z = none) :
    (resetMarkedWorkWindow initial).runFrom
      ⟨some (resetMarkedWorkWindow initial).q₀, ip, ![data, tapeOfList marker], ![0, 0], out⟩
      (4 * marker.length + 5) =
        ⟨none, ip, ![tapeOfList [initial], tapeOfList marker], ![0, 0], out⟩ := by
  change (resetMarkedWorkWindow initial).runFrom
    (workWindowResetCfg (some (.sweep true)) ip data marker out true 0) (4 * marker.length + 5) =
      workWindowResetCfg none ip (tapeOfList [initial]) marker out true 0
  let n := marker.length
  have hclear :
      clearWorkHalf (clearWorkHalf data true (n + 1)) false (n + 1) = fun _ => none := by
    funext z
    by_cases hlo : |z| ≤ (n : ℤ)
    · have hRange := abs_le.mp hlo
      by_cases hneg : z ≤ 0
      · have hindex : ∃ j : ℕ, j < n + 1 ∧
            z = (workWindowDirection false : ℤ) * (j : ℤ) := by
          refine ⟨(-z).toNat, by omega, ?_⟩
          simp [workWindowDirection]
          omega
        exact ite_eq_left hindex
      · have hindex : ∃ j : ℕ, j < n + 1 ∧
            z = (workWindowDirection true : ℤ) * (j : ℤ) := by
          refine ⟨z.toNat, by omega, ?_⟩
          simp [workWindowDirection]
          omega
        change (if _ then none else clearWorkHalf data true (n + 1) z) = none
        rw [show clearWorkHalf data true (n + 1) z = none from ite_eq_left hindex]
        split <;> rfl
    · have hblank := hData z (lt_of_not_ge hlo)
      simp [clearWorkHalf, hblank]
  rw [show 4 * marker.length + 5 = (2 * n + 2) + (2 * n + 2) + 1 by omega,
    runFrom_succ, runFrom_add, resetMarkedWorkWindow_half]
  have hp (s : Option WorkWindowResetState) (tape : ℤ → Option Symbol) :
      workWindowResetCfg s ip tape marker out true 0 =
        workWindowResetCfg s ip tape marker out false 0 := by
    simp [workWindowResetCfg]
  rw [hp, ite_eq_left rfl, resetMarkedWorkWindow_half, ite_eq_right Bool.false_ne_true,
    hclear, step_of_state rfl]
  simp only [resetMarkedWorkWindow, tr_ofTr, workWindowResetCfg]
  refine Cfg.ext rfl (by simp [Action.apply]) ?_ ?_ (by simp [Action.apply])
  · funext tape z
    fin_cases tape
    · by_cases hz : z = 0
      · subst z
        simp [Action.apply, tapeOfList_zero]
      · simp [Action.apply, Function.update_of_ne hz, tapeOfList_cons_of_ne _ _ hz]
    · rfl
  · funext tape
    fin_cases tape <;> simp [Action.apply]

end MultiTapeTM

end Turing
