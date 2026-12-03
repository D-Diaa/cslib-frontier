/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct

/-!
# Verifying work-tape observations

A work-tape transcript records the symbols observed before each write-and-move action. A
verifier checks one column in order, updating only that work tape. A separate control pass
checks transition lookup, input-head movement, and the first halt. Together the passes determine
at most one transcript, and every successful check agrees with the universal interpreter.

This module supplies the correctness invariant for a transcript simulator. It uses the work
tapes and write-and-move actions of the universal interpreter.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Universal

/-- The reads and write-and-move actions of a transcript row, indexed by the work tape. -/
structure WorkTranscriptRow (k : ℕ) where
  /-- The symbols read before the action. -/
  read : Fin k → Option ℕ
  /-- The actions selected using those reads. -/
  action : Fin k → TapeAct

namespace WorkTranscriptRow

variable {k : ℕ}

/-- Check the reads on tape `i` in order, replaying only that tape's actions. -/
def checkTape (i : Fin k) (tape : Tape) : List (WorkTranscriptRow k) → Bool
  | [] => true
  | row :: rest =>
    decide (row.read i = tape.read) && checkTape i (tape.apply (row.action i)) rest

/-- Check the transitions of a transcript from the given control state and input position.
The work symbols are supplied by the transcript and checked in the separate tape passes.
A missing transition, a mismatched action, or a row after halting rejects the transcript. -/
def checkControl (d : Desc) (input : List ℕ) (state : Option ℕ) (pos : ℕ) :
    List (WorkTranscriptRow k) → Option (List ℕ)
  | [] => if state.isNone then some [] else none
  | row :: rest => do
    let q ← state
    let symbol := inputSymbol input pos
    let entry ← d.table.find? (·.1 = ⟨q, symbol, List.ofFn row.read⟩)
    if entry.2.workTapes = List.ofFn row.action then
      let out ← checkControl d input entry.2.state (moveInput pos symbol entry.2.inputTape) rest
      some (entry.2.output.toList ++ out)
    else none

private theorem checkControl_cons {d : Desc} {input : List ℕ} {state : Option ℕ}
    {pos : ℕ} {row : WorkTranscriptRow k} {rest : List (WorkTranscriptRow k)} {out : List ℕ}
    (h : checkControl d input state pos (row :: rest) = some out) :
    ∃ q, state = some q ∧ ∃ entry,
      d.table.find? (·.1 = ⟨q, inputSymbol input pos, List.ofFn row.read⟩) = some entry ∧
      entry.2.workTapes = List.ofFn row.action ∧
      ∃ remaining, checkControl d input entry.2.state
        (moveInput pos (inputSymbol input pos) entry.2.inputTape) rest = some remaining ∧
        out = entry.2.output.toList ++ remaining := by
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entry, he, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i haction
    obtain ⟨remaining, hr, hout⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨q, hq, entry, he, haction, remaining, hr, (Option.some.inj hout).symm⟩
  · contradiction

private theorem eq_of_checks {d : Desc} {input : List ℕ}
    {rows other : List (WorkTranscriptRow k)} {tapes : Fin k → Tape}
    {state : Option ℕ} {pos : ℕ} {out out' : List ℕ}
    (ht : ∀ i, checkTape i (tapes i) rows = true)
    (ht' : ∀ i, checkTape i (tapes i) other = true)
    (hc : checkControl d input state pos rows = some out)
    (hc' : checkControl d input state pos other = some out') : rows = other := by
  induction rows generalizing other tapes state pos out out' with
  | nil =>
    cases other with
    | nil => rfl
    | cons row rest =>
      obtain ⟨q, rfl, -⟩ := checkControl_cons hc'
      simp [checkControl] at hc
  | cons row rest ih =>
    cases other with
    | nil =>
      obtain ⟨q, rfl, -⟩ := checkControl_cons hc
      simp [checkControl] at hc'
    | cons next tail =>
      simp only [checkTape, Bool.and_eq_true, decide_eq_true_eq] at ht ht'
      have hr : row.read = next.read := funext fun i => (ht i).1.trans (ht' i).1.symm
      obtain ⟨q, rfl, entry, he, ha, remaining, hrest, -⟩ := checkControl_cons hc
      obtain ⟨q', hq, entry', he', ha', remaining', htail, -⟩ := checkControl_cons hc'
      obtain rfl := Option.some.inj hq
      rw [← hr, he] at he'
      obtain rfl := Option.some.inj he'
      have hrow : row = next := by
        cases row
        cases next
        cases hr
        cases List.ofFn_injective (ha.symm.trans ha')
        rfl
      subst next
      congr 1
      exact ih (fun i => (ht i).2) (fun i => (ht' i).2) hrest htail

private theorem run_of_checks {d : Desc} {input : List ℕ}
    {rows : List (WorkTranscriptRow k)} {tapes : Fin k → Tape} {state : Option ℕ}
    {pos : ℕ} {out : List ℕ} (emitted : List ℕ)
    (ht : ∀ i, checkTape i (tapes i) rows = true)
    (hc : checkControl d input state pos rows = some out) :
    ∃ final : SCfg, final.state = none ∧
      (stepOut d input)^[rows.length] (⟨state, pos, List.ofFn tapes⟩, emitted) =
        (final, emitted ++ out) := by
  induction rows generalizing tapes state pos out emitted with
  | nil =>
    cases state with
    | none =>
      simp only [checkControl, Option.isNone, ↓reduceIte, Option.some.injEq] at hc
      subst out
      exact ⟨⟨none, pos, List.ofFn tapes⟩, rfl, by simp⟩
    | some q => simp [checkControl] at hc
  | cons row rest ih =>
    simp only [checkTape, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨q, rfl, entry, he, ha, remaining, hrest, rfl⟩ := checkControl_cons hc
    have hr : row.read = fun i => (tapes i).read := funext fun i => (ht i).1
    have hstep : step d input ⟨some q, pos, List.ofFn tapes⟩ =
        (⟨entry.2.state, moveInput pos (inputSymbol input pos) entry.2.inputTape,
          List.ofFn (fun i => (tapes i).apply (row.action i))⟩, entry.2.output) := by
      have hkey : SCfg.key ⟨some q, pos, List.ofFn tapes⟩ input q =
          ⟨q, inputSymbol input pos, List.ofFn row.read⟩ := by
        simp only [SCfg.key, List.map_ofFn, hr, Function.comp_def]
      simp only [step, hkey, he, Act.apply, ha, applyTapes_ofFn]
    obtain ⟨final, hh, hf⟩ := ih (emitted ++ entry.2.output.toList) (fun i => (ht i).2) hrest
    refine ⟨final, hh, ?_⟩
    simpa only [List.length_cons, Function.iterate_succ_apply, stepOut, hstep, List.append_assoc]
      using hf

/-- Check a complete transcript using the control pass and independent work-tape passes. -/
def check (d : Desc) (input : List ℕ) (tapes : Fin k → Tape)
    (state : Option ℕ) (pos : ℕ) (rows : List (WorkTranscriptRow k)) : Option (List ℕ) :=
  if ∀ i, checkTape i (tapes i) rows = true then checkControl d input state pos rows else none

/-- Two successful checks from the same configuration use the same transcript. In particular,
a verifier that guesses rows only up to the first halt cannot gain accepting paths by guessing
different work symbols or additional rows. -/
theorem eq_of_check_eq_some {d : Desc} {input : List ℕ} {tapes : Fin k → Tape}
    {state : Option ℕ} {pos : ℕ} {rows other : List (WorkTranscriptRow k)} {out out' : List ℕ}
    (h : check d input tapes state pos rows = some out)
    (h' : check d input tapes state pos other = some out') : rows = other := by
  unfold check at h h'
  split at h <;> split at h' <;> try contradiction
  exact eq_of_checks ‹_› ‹_› h h'

/-- The output of a successful check is the output of the universal interpreter after
one transition per row, when the described machine has halted. -/
theorem run_of_check_eq_some {d : Desc} {input : List ℕ} {tapes : Fin k → Tape}
    {state : Option ℕ} {pos : ℕ} {rows : List (WorkTranscriptRow k)} {out : List ℕ}
    (h : check d input tapes state pos rows = some out) :
    ∃ final : SCfg, final.state = none ∧
      (stepOut d input)^[rows.length] (⟨state, pos, List.ofFn tapes⟩, []) = (final, out) := by
  unfold check at h
  split at h
  · rename_i hrows
    simpa only [List.nil_append] using run_of_checks [] hrows h
  · contradiction

end WorkTranscriptRow

end Turing.MultiTapeTM.Universal
