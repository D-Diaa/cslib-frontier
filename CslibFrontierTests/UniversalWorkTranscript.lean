/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests of candidate modules)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell.Compare

/-! # Work-tape transcript checks

A halt follows a write and a round trip of the work head. A forged observation and a suffix
after that halt are rejected.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UniversalWorkTranscript

open Turing Turing.MultiTapeTM.Universal

private def writeRight : TapeAct := (some (some 7), .pos)
private def moveLeft : TapeAct := (none, .neg)
private def stay : TapeAct := (none, .zero)

private def machine : Desc :=
  ⟨1, 0,
    [(⟨0, none, [none]⟩, ⟨.zero, [writeRight], none, some 1⟩),
      (⟨1, none, [none]⟩, ⟨.zero, [moveLeft], none, some 2⟩),
      (⟨2, none, [some 7]⟩, ⟨.zero, [stay], some 1, none⟩)]⟩

private def rows : List (WorkTranscriptRow 1) :=
  [⟨fun _ => none, fun _ => writeRight⟩, ⟨fun _ => none, fun _ => moveLeft⟩,
    ⟨fun _ => some 7, fun _ => stay⟩]

private def check : List (WorkTranscriptRow 1) → Option (List ℕ) :=
  WorkTranscriptRow.check machine [] (fun _ => Tape.blank) (some 0) 1

example : check rows = some [1] := by decide

example : check [⟨fun _ => some 7, fun _ => writeRight⟩] = none := by decide

example : check (rows ++ [⟨fun _ => some 7, fun _ => stay⟩]) = none := by decide

private def compareCfg (left right : List Bool) : Cfg 3 Bool Unit [] :=
  wordsCfg [] none ![left, right, [true, true]] []

private noncomputable def compareWords (left right : List Bool) : List Bool :=
  let tm := WorkCell.compareBlock
  (tm.runFrom ((compareCfg left right).withState (some tm.q₀)) 3).output

private theorem compareWords_eq (left right : List Bool) :
    compareWords left right = [decide (WorkCell.BlocksAgree (compareCfg left right) 2)] :=
  congrArg Cfg.output (WorkCell.compareBlock_run (compareCfg left right)
    (WorkCell.WidthAt.unary 2)).1

example : compareWords [true] [true] = [true] := by
  rw [compareWords_eq]
  decide +kernel

example : compareWords [true] [true, false] = [false] := by
  rw [compareWords_eq]
  decide +kernel

end CslibFrontierTests.UniversalWorkTranscript
