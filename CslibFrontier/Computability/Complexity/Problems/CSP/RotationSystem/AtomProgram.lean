/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import Mathlib.Data.List.GetD

/-!
# Numeric atom/probe tables

The literal list has four darts per argument. Even darts exchange opposite occurrences;
odd darts advance within their own center. The probe arguments retain their reversed scope.
The count is a natural number, later funded in unary by an actual scope list. This module
makes no binary-count runtime claim and uses no CSP witness or embedding constructor.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

/-- The direct ordered atom/probe table. The empty scope emits the empty table; no
successor lookup, search, choice or binary-entry-funded iteration is involved. -/
@[expose] def numericAtomBoundaryCertificate (n : ℕ) : Graph.RotationCertificate :=
  ⟨(List.range (4 * n)).map fun d =>
    let e := d / 2
    if d % 2 = 0 then 2 * (2 * n - 1 - e) else
      let base := if e < n then 0 else n
      let k := e - base
      2 * (base + (if k + 1 = n then 0 else k + 1)) + 1⟩

/-- Exactly four darts are emitted per actual argument position. -/
theorem length_numericAtomBoundaryCertificate (n : ℕ) :
    (numericAtomBoundaryCertificate n).successor.length = 4 * n := by
  simp only [numericAtomBoundaryCertificate, List.length_map, List.length_range]

/-- The complete raw lookup, including zero arity and every outside-window index. -/
theorem getD_numericAtomBoundaryCertificate (n d : ℕ) :
    (numericAtomBoundaryCertificate n).successor.getD d 0=
      if d < 4 * n then
        let e := d / 2
        if d % 2 = 0 then 2 * (2 * n - 1 - e) else
          let base := if e < n then 0 else n
          let k := e - base
          2 * (base + (if k + 1 = n then 0 else k + 1)) + 1
      else 0 := by
  by_cases h : d < 4 * n
  · rw [List.getD_eq_getElem _ _ (by simpa only [length_numericAtomBoundaryCertificate] using h)]
    simp only [numericAtomBoundaryCertificate, List.getElem_map, List.getElem_range, ite_eq_left h]
  · rw [List.getD_eq_default _ _ (by
      simpa only [length_numericAtomBoundaryCertificate] using Nat.le_of_not_gt h)]
    exact (ite_eq_right h).symm

/-- Every actual emitted entry names a dart. At zero arity there are no entries; this
statement deliberately does not assert that the outside-window fallback is below zero. -/
theorem entries_numericAtomBoundaryCertificate_lt (n : ℕ) :
    ∀ v ∈ (numericAtomBoundaryCertificate n).successor, v < 4 * n := by
  intro v hv
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
  have hd' := List.mem_range.mp hd
  have he : d / 2 < 2 * n := by omega
  have hmod := Nat.mod_lt d (by decide : 0 < 2)
  dsimp only
  split
  · omega
  · split <;> split <;> omega

end Cslib.Complexity.CSP.OrderedBoundary
