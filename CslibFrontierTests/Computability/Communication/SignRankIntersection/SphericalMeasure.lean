/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.SignRankIntersection.SphericalMeasure

/-!
# Tests for Spherical Measure and Rotational Symmetry Infrastructure

Concrete checks exercising `sphereMeasure`, `normalizeVec`, `gegenbauerNormConst`,
`integral_sphereMeasure_disintegrate_e0`, `ringStep_joint_symm`, and
`integral_sphereMeasure_ringAvg`.
-/

namespace CslibFrontierTests.Computability.Communication.SignRankIntersection.SphericalMeasure

open MeasureTheory ProbabilityTheory Finset Real Set
open Cslib.Communication.SignRankIntersection

example : IsProbabilityMeasure (sphereMeasure 3) :=
  inferInstance

example {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ 0) : ‖normalizeVec x‖ = 1 := by
  unfold normalizeVec
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

/-- Concrete bounds on `gegenbauerNormConst 0` (`S²` in `ℝ³`): `0 < c₀ ≤ 1`. -/
example : 0 < gegenbauerNormConst 0 ∧ gegenbauerNormConst 0 ≤ 1 := by
  refine ⟨gegenbauerNormConst_pos 0, ?_⟩
  simpa using gegenbauerNormConst_le 0

/-- Concrete instantiation of `ringStep_joint_symm` and `integral_sphereMeasure_ringAvg` on `S²`
(`K = 0`, `d = 3`) at `s = 0` for the constant function `1`. -/
example :
    ((sphereMeasure 3).prod (stdGaussian (EuclideanSpace ℝ (Fin 3)))).map
        (fun p => (p.1, ringStep 0 p.1 p.2)) =
      ((sphereMeasure 3).prod (stdGaussian (EuclideanSpace ℝ (Fin 3)))).map
        (fun p => (ringStep 0 p.1 p.2, p.1)) ∧
    ∫ x, ringAvg 0 (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ)) x ∂sphereMeasure 3 = 1 := by
  refine ⟨ringStep_joint_symm 0 (by norm_num : (0 : ℝ) ∈ Icc (-1) 1), ?_⟩
  rw [integral_sphereMeasure_ringAvg 0 (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
    measurable_const ⟨1, fun _ => by norm_num⟩]
  simp

end CslibFrontierTests.Computability.Communication.SignRankIntersection.SphericalMeasure
