/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.SearchAugment

/-!
# Recovering and applying an exchange path stored as predecessor words

The matching initially contains the middle edge of a three-edge path. The predecessor table
stores the two extra graph nodes and shifts every edge index by two. Applying the recovered
path replaces the middle edge by both outer edges and preserves the two scratch sentinels.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionTraceback

open Cslib.WordRAM Cslib.Algorithms.WordRAM.MatroidIntersection

private def data (last : ℕ) : Data 8 :=
  ⟨![0, 25, 9, 9, 9, 9, 8, 12], fun i =>
    if i = 1 then last else if i = 4 then 2 else if i = 2 then 3 else if i = 8 then 1
    else if i = 11 then 27 else if i = 15 then 29 else 0⟩

private def run (last : ℕ) : Option (List ℕ) :=
  (tracebackAugment.eval 5 4 (data last)).map fun (d, t) =>
    [t, d.mem 1, d.mem 2, d.mem 4, d.mem 8, d.mem 9, d.mem 10,
      d.mem 11, d.mem 12, d.mem 13, d.mem 14, d.mem 15]

example : run 4 = some [54, 4, 3, 2, 0, 1, 1, 27, 2, 0, 1, 29] := by decide +kernel

-- A direct link between the two sentinel vertices emits no label and performs no toggle.
example : run 0 = some [9, 0, 3, 2, 1, 0, 0, 27, 0, 0, 0, 29] := by decide +kernel

end CslibFrontierTests.MatroidIntersectionTraceback
