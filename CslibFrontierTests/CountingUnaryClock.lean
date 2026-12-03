/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests of candidate modules)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Clock

/-!
# Occurrence counts under a native unary clock

Two identical accepting instructions count twice after early halting. With no clock
cell available the source gets no transition.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CountingUnaryClock

open Turing MultiTapeCTM MultiTapeMachine AuxiliaryTape

private def action : Turing.Action 0 Bool Unit :=
  ⟨0, Fin.elim0, some true, none⟩

private def machine : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ := [Action.emptyOracleEquiv.symm action, Action.emptyOracleEquiv.symm action]

private def accept (out : List Bool) : Bool := out == [true]

private def source : Cfg 0 Bool Unit [] := Cfg.init machine.initial []

private def timer (n : ℕ) : ℤ → Option Bool := tapeOfList (List.replicate n true)

private theorem ready (n : ℕ) (i : ℕ) (hi : i < n) : timer n (0 + i) = some true := by
  have h : i < (List.replicate n true).length := by simpa using hi
  simp [timer, List.getElem?_eq_getElem h]

private theorem exhausted (n : ℕ) : timer n (0 + n) ≠ some true := by
  simp [timer]

example : branchCount machine.withClock accept 1
    (config (Config.emptyOracleEquiv.symm source) (timer 0) 0 false).tapes = 0 := by
  rw [branchCount_withClock machine source accept (timer 0) 0 0
    (ready 0) (exhausted 0), runList_zero]
  rfl

example : branchCount machine.withClock accept 7
    (config (Config.emptyOracleEquiv.symm source) (timer 3) 0 false).tapes = 2 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 from rfl, branchCount_withClock machine source accept (timer 3)
    0 3 (ready 3) (exhausted 3)]
  change (machine.runList (2 + 1) source).countP _ = _
  rw [runList_succ _ _ _ () rfl]
  change ([action, action].flatMap (fun a => machine.runList 2 (a.apply source))).countP _ = _
  have hh := runList_halted machine (cfg := action.apply source) (by rfl) 2
  simp only [List.flatMap_cons, hh, List.flatMap_nil, List.append_nil]
  rfl

end CslibFrontierTests.CountingUnaryClock
