/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTerms
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Linear space for the descriptors of the terms of an increment

The descriptor of a number, the exponent, the budget and the word of a descriptor, and the tests of
its difference and of the number of its word are computable within work space linear in the lengths
of their arguments. The words need a budget that covers their number of steps. The number of
symbols is fixed. The numbers of ports and of steps per unit of slack, the slack, the exponent and
the budget of the task are arguments.

## Main definitions

* `encDescKind`, `encDesc`: the encodings of kinds and of descriptors.

## Main results

* `Desc.InRange.length_encDesc_le`: the descriptors of a group of slack `d` have length `O(d)`.
* `budget_descOfNat`: the descriptor of a number.
* `budget_descExponent`, `budget_descBudget`, `budget_descSteps`, `budget_descWord`: the exponent,
  the budget, the number of steps and the word of a descriptor.
* `budget_descDiffLt`, `budget_descWordLt`: the tests of the difference and of the word.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.LogSpaceEstimation Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {m : ℕ}

/-! ### Encodings -/

variable (m) in
/-- The encoding of kinds. -/
@[expose] noncomputable def encDescKind : DescKind (Fin (m + 1)) ↪ List Bool := encFinite _

/-- The encoding of descriptors: the framed sign, kind, biased offset, number of the difference and
ports, then the number of the word. Numbers are binary. -/
noncomputable enc_structure encDesc : Desc m where
  sign : encBool,
  kind : encDescKind m,
  offset : encNat,
  diff : encNat,
  left : encNat,
  right : encNat,
  word : encNat

end Matrix.HierarchyParams.H4RankEnvironment
