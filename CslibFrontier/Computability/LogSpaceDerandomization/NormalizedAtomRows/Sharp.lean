/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.Output
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.RowFunction

/-!
# The normalized atom output as a row function

The normalized output of the hierarchy is a `Cslib.RowCompression.RowFunction`, so the sharp
comparison of `RowCompression.RowFunction` applies to it.

## Main results

* `Matrix.FourthRootHierarchyParams.NormalizedRow.rowFunction`: the normalized output is a row
  function.
* `Matrix.FourthRootHierarchyParams.NormalizedRow.fixed_shape`: a fixed shape of the row and a
  positive denominator encoding.
-/

public section
namespace Matrix.FourthRootHierarchyParams.NormalizedRow
open Finset Cslib Matrix Cslib.RowCompression
variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

/-- The hierarchy scalar cap is strictly positive. -/
@[positivity_lemma]
lemma cap_pos : 0 < HP.toHierarchyParams.atomCap := by
  exact lt_trans (by positivity : (0 : ℝ) < (HP.k : ℝ) + 1)
    ((le_max_left _ _).trans_lt HP.toHierarchyParams.atomCap_gt)

/-- **The normalized output is a row function**, with the thresholds of the hierarchy. -/
theorem rowFunction {ζ : ℝ} (hζ : 0 < ζ) :
    RowFunction (output HP ζ) HP.θ HP.η₂ HP.η HP.toHierarchyParams.atomCap
      (2 * HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ)) where
  flat_pos := HP.η_pos
  flat_lt := HP.η_lt_η₂
  margin := threshold_margin HP
  entry_le := by
    linarith [cap_pos HP, HP.toHierarchyParams.atomCap_gt, HP.θ_lt_θ₂,
      le_max_right ((HP.k : ℝ) + 1) HP.θ₂]
  entry_zero := entry_zero HP
  gate_zero := gate_zero HP
  gate_flat := gate_flat HP
  saturates {x x' v q} hx hx' := by
    have he {d : ℝ} (hd : HP.toHierarchyParams.atomCap ≤ d) :
        HP.toHierarchyParams.atomCutoff d =
          HP.toHierarchyParams.atomCutoff HP.toHierarchyParams.atomCap := by
      grind [HierarchyParams.atomCutoff, min_self, cap_pos HP]
    simp only [output, he hx, he hx']
  root_dist := root_dist HP hζ
  root_range := root_range HP ζ

/-- A fixed shape and positive denominator encoding can be chosen before any later floor.
This is compatible with the actual preparation mean in [0,1] vanishing on light first input. -/
theorem fixed_shape :
    ∃ scale ζ : ℝ, 0 < scale ∧ scale ≤ HP.η ∧
      scale ≤ HP.toHierarchyParams.atomCap / 10000 ∧ 0 < ζ ∧
      ζ ≤ scale / 2 ∧ ζ ≤ HP.θ / 2 := by
  let scale := min (HP.η / 2) (HP.toHierarchyParams.atomCap / 20000)
  have hs : 0 < scale := by dsimp only [scale]; positivity
  exact ⟨scale, min (scale / 4) (HP.θ / 4), hs,
    (min_le_left _ _).trans (by linarith [HP.η_pos]),
    (min_le_right _ _).trans (by linarith [cap_pos HP]),
    by positivity, (min_le_left _ _).trans (by linarith),
    (min_le_right _ _).trans (by linarith [HP.θ_pos])⟩


end Matrix.FourthRootHierarchyParams.NormalizedRow
