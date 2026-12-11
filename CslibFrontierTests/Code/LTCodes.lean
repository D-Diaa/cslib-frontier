/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.LTCodes.Ensemble
import CslibFrontier.Foundations.Data.Code.LTCodes.Peeling
import Mathlib.Data.ZMod.Basic

set_option linter.privateModule false

/-!
# Tests: LT Codes Executable Peeling and Release Step

Concrete `decide` witnesses verifying:

1. 3-symbol peeling completeness and encoding injectivity over `ZMod 2`, paired with a stopping-set
   failure witness (`Finset.univ`) and a non-stopping subset boundary check (`{0, 2}`).
2. `releaseStep` checks by `decide` and exact `releaseTimePMF` marginal evaluations (`1 / 3`) under
   `idealSolitonPMF` at `K = 3`.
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

-- 3-symbol peeling recovery and encoding injectivity verified on `![1, 0, 1]` over `ZMod 2`,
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

-- Concrete `releaseStep` checks by `decide` and exact `releaseTimePMF` marginal evaluations
-- (`1 / 3`) at steps `0` and `1` under `idealSolitonPMF` at `K = 3`.
private example :
    let hK : 1 ≤ 3 := by decide
    releaseStep hK ({0} : Finset (Fin 3)) = 0 ∧
    releaseStep hK ({0, 2} : Finset (Fin 3)) = 1 ∧
    (releaseTimePMF hK (idealSolitonPMF hK) 0).toReal = 1 / 3 ∧
    (releaseTimePMF hK (idealSolitonPMF hK) 1).toReal = 1 / 3 := by
  intro hK
  have hzero : (releaseTimePMF hK (idealSolitonPMF hK) 0).toReal = 1 / 3 := by
    change (releaseTimePMF hK (idealSolitonPMF hK) ⟨0, hK⟩).toReal = 1 / 3
    rw [releaseTimePMF_zero_toReal hK (idealSolitonPMF hK), idealSolitonPMF_toReal]
    norm_num [idealSoliton]
  have hsucc : (releaseTimePMF hK (idealSolitonPMF hK) 1).toReal = 1 / 3 := by
    rw [releaseTimePMF_succ_toReal hK (idealSolitonPMF hK) (t := 1) (by decide),
      show 3 - (1 : Fin 3).val = 2 by decide]
    have hw : ltReleaseProb 3 (fun d => if h : d ∈ Finset.Icc 1 3 then
          (idealSolitonPMF hK ⟨d, h⟩).toReal else 0) 2 =
        ltReleaseProb 3 (idealSoliton 3) 2 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      have hm : d ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [hm, ↓reduceDIte, idealSolitonPMF_toReal]
    rw [hw]
    simpa using idealSoliton_release_prob_eq (K := 3) (L := 2) (by decide) (by decide)
  exact ⟨by decide, by decide, hzero, hsucc⟩

end CslibFrontierTests.Code.LTCodes
