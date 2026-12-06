/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

import CslibFrontier.Computability.Complexity.FineGrained.PartitionCounters

/-!
# Boundary cases for partition counters

Three right positions and two left positions are all equal as values, yet yield six
ordered pairs. Two overlapping witnesses do not form an exact partition.
-/

set_option linter.privateModule false

open Cslib.Complexity

example : (∑ _ : Fin 2, ∑ _ : Fin 3, true.toNat) =
    ∑ _ : Unit, (∑ _ : Fin 2, true.toNat) * (∑ _ : Fin 3, true.toNat) := by
  exact countPairs_eq_sum_partitionCounters (fun _ : Fin 2 => ()) (fun _ : Fin 3 => ())
    (fun _ _ => true) (fun _ _ : Unit => true) (fun _ _ : Unit => true) (by decide)

example : (∑ _ : Unit, (∑ _ : Fin 2, true.toNat) * (∑ _ : Fin 3, true.toNat)) = 6 := by
  decide

example : true.toNat ≠ ∑ _ : Fin 2, true.toNat * true.toNat := by decide
