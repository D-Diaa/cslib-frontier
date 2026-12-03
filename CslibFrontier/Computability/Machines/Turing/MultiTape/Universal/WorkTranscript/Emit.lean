/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WriteTaggedCells
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Column

/-!
# Appending work-tape transcript rows

The row writer extends a valid time-ordered transcript from its current frontier. The same
physical layout is read by the native replay machine one selected column at a time.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

/-- The native writer appends a row from its tagged encoding. The next frontier depends only
on the row width and number of fields. The physical input cursor and external output are
preserved. -/
public theorem writeTaggedRow_run {k w : ℕ} {input : List Bool}
    (c : Cfg 2 Bool Unit input) (start : ℤ) (rows : List (WorkTranscriptRow k))
    (row : WorkTranscriptRow k)
    (hrows : RowsAt w (c.workTapes 1) start rows)
    (hpos : c.workTapePos 1 = entryPos w 0 (rows.length * k) start)
    (hsource : ∀ i : ℕ, c.workTapes 0 (c.workTapePos 0 + i) = (tagCells (rowCells w row))[i]?) :
    let final := writeTaggedCells.runFrom (c.withState (some writeTaggedCells.q₀))
      (2 * (k * (2 + 2 * w)) + 1)
    final.Halted ∧ RowsAt w (final.workTapes 1) start (rows ++ [row]) ∧
      final.workTapePos 1 = entryPos w 0 ((rows ++ [row]).length * k) start ∧
      final.inputPos = c.inputPos ∧ final.output = c.output := by
  dsimp only
  rw [← length_rowCells w row, WriteTaggedCells.run c _ hsource]
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · change RowsAt w (Function.update c.workTapes 1 (CopyBlock.writeBlock
      (c.workTapes 1) (c.workTapePos 1) (fun z => (rowCells w row)[z.toNat]?.getD none)
      (rowCells w row).length) 1) start (rows ++ [row])
    rw [Function.update_self, hpos]
    exact hrows.writeRow row
  · change c.workTapePos 1 + (rowCells w row).length = _
    rw [hpos, length_rowCells, List.length_append, List.length_singleton]
    simp only [entryPos, Nat.cast_zero, add_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    ring

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
