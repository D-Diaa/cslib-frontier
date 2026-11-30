/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

import CslibFrontier.Computability.WordRAM.Structured.Rename

/-! # Register renaming on generic Word-RAM programs -/

namespace CslibFrontierTests.WordRAMStructuredRename

open Cslib.WordRAM

private def copyUntilEqual : Cslib.Program.Code (GenericOp .standard 2) (Cond 2) :=
  .loopUntil (.eq 0 1) (.op (.inl (.copy 0 1)))

/-- A two-register routine run on registers 1 and 2, starting with distinct values, executes
one iteration and the exit test. Its caller retains the other registers and memory. -/
example (x : Data 3) (hdiff : x.regs 1 ≠ x.regs 2) :
    Cslib.Program.Exec (instructionSet 8 .standard 3)
      (copyUntilEqual.map (GenericOp.rename Fin.succ) (Cond.rename Fin.succ))
      x (((x.comap Fin.succ).set 0 (x.regs 2)).extend Fin.succ x) 4 :=
  exec_rename (Fin.succ_injective 2) <| .loopUntil_iter hdiff (.op rfl) (.loopUntil_exit rfl)

/-- A shared program renames the destination and bound register of a random draw. -/
example : ((Code.rand 0 1 : Code .standard 2).toGeneric.map
    (GenericOp.rename Fin.succ) (Cond.rename Fin.succ)) = .op (.inr (1, 2)) := rfl

end CslibFrontierTests.WordRAMStructuredRename
