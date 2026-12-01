/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.LineTerms
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Copy moves of the estimator on stored vertices

A vertex is held by its natural representative. The parent is found by division by the radix.
The child is obtained by appending its symbol, except at the partial last block where the new
representative may lie outside the field. The checked arithmetic gives the same answer as the
field operation.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- The natural representative of the child when its code is in range. -/
@[expose] def childNat (m P v : ℕ) (j : Fin (m + 1)) : Option ℕ :=
  let w := v * (m + 1) + j.val
  if w < P then some w else none

variable {HP : FourthRootHierarchyParams 16 1 16 32 8}

/-- Appending a symbol agrees with the field operation, including the out-of-range case. -/
theorem childVertex_map_val {P : ℕ} [Fact P.Prime] (v : ZMod P) (j : Fin (HP.m + 1)) :
    (childVertex HP j v).map ZMod.val = childNat HP.m P v.val j := by
  dsimp only [childVertex, childNat]
  split_ifs with h
  · simp only [Option.map_some, ZMod.val_natCast_of_lt h]
  · rfl

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}

/-- The representative of the parent fits the budget for computing the given vertex. -/
theorem budget_parent_val {P : ℕ} [Fact P.Prime] {v : α → ZMod P}
    (hv : ComputableInSpace (fun x => (v x).val) enc encNat S) :
    ComputableInSpace (fun x => (HierarchyBase.parent HP (v x)).val) enc encNat S :=
  (budget_natDiv hv (budget_const (HP.m + 1))).of_enc_eq fun _ => by rw [parent_val]

/-- The range test and the representative of the child fit the common budget. -/
theorem budget_childNat (m : ℕ) {P v : α → ℕ} {j : α → Fin (m + 1)}
    (hP : ComputableInSpace P enc encNat S) (hv : ComputableInSpace v enc encNat S)
    (hj : ComputableInSpace j enc (encFinite (Fin (m + 1))) S) :
    ComputableInSpace (fun x => childNat m (P x) (v x) (j x)) enc (encOption encNat) S := by
  have hw := budget_natAdd (budget_natMul hv (budget_const (m + 1))) (budget_finite Fin.val hj)
  exact (budget_ite (budget_natLt hw hP) (budget_optionSome hw) (budget_const none)).of_enc_eq
    fun x => by simp [childNat]

end Matrix.HierarchyParams.H4RankEnvironment
