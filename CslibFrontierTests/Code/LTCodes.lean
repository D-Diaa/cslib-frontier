/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.LTCodes.Peeling
import Mathlib.Data.ZMod.Basic

set_option linter.privateModule false

/-!
# Tests: LT Codes Executable Peeling Decoder

Concrete `decide` witness verifying 3-symbol peeling completeness and encoding injectivity over
`ZMod 2`, paired with a stopping-set failure witness (`Finset.univ`) and a non-stopping subset
boundary check (`{0, 2}`).
-/

namespace CslibFrontierTests.Code.LTCodes

open Cslib.Code.LTCodes

/-- Concrete 3-symbol peeling-complete graph over `K = 3`: `{0}`, `{0, 1}`, `{1, 2}`. -/
private def ltWitnessGraphK3Good : Fin 3 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {1, 2}

/-- Concrete 2-symbol non-recoverable stopping-set graph over `K = 3`: `{0, 1}`, `{1, 2}`. -/
private def ltWitnessGraphK3Bad : Fin 2 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}

-- 3-symbol peeling recovery and encoding injectivity verified on `x = ![1, 0, 1]` over `ZMod 2`,
-- paired with a 2-symbol stopping-set failure example (`¬ ltPeelComplete` and
-- `IsStoppingSet Finset.univ`) and a non-stopping subset witness (`¬ IsStoppingSet ... {0, 2}`).
private example :
    let x : Fin 3 → ZMod 2 := fun | 0 => 1 | 1 => 0 | 2 => 1
    ltPeelComplete ltWitnessGraphK3Good ∧
    (∀ i : Fin 3, (ltPeel (ltEncode ltWitnessGraphK3Good x)).recovered i = some (x i)) ∧
    Function.Injective
      (fun y : Fin 3 → ZMod 2 => fun j => (ltEncode ltWitnessGraphK3Good y j).value) ∧
    (∀ U : Finset (Fin 3), ¬ IsStoppingSet ltWitnessGraphK3Good U) ∧
    ¬ ltPeelComplete ltWitnessGraphK3Bad ∧
    IsStoppingSet ltWitnessGraphK3Bad Finset.univ ∧
    ¬ IsStoppingSet ltWitnessGraphK3Bad {0, 2} := by
  have hgood : ltPeelComplete ltWitnessGraphK3Good := by unfold ltPeelComplete; decide
  refine ⟨hgood, by decide,
    ltEncode_injective_of_ltPeelComplete (F := ZMod 2) hgood,
    (ltPeelComplete_iff_no_stoppingSet ltWitnessGraphK3Good).mp hgood,
    by unfold ltPeelComplete; decide, ?_, ?_⟩
  · refine ⟨Finset.univ_nonempty, fun j => ?_⟩
    fin_cases j <;> decide
  · intro ⟨_, hno1⟩
    exact hno1 0 (by decide)

end CslibFrontierTests.Code.LTCodes
