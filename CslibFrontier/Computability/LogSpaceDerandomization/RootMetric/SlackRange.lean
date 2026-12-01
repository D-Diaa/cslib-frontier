/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.SlackPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The range of the increments of a prefix

The lines that a prefix reads between the slacks `2 * d` and `d` have scales below `d`, and each is
read at most `d` times. So the increment is bounded by a power of two of exponent `O(d)`.

## Main results

* `Cslib.LogSpaceEstimation.abs_conditionalWalk_le`: walks keep bounds.
* `Cslib.LogSpaceEstimation.abs_slackPrefix_sub_le`: the bound of an increment.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.LogSpaceEstimation

variable {Ω V E I : Type*} [Fintype Ω] [Fintype V] [Fintype E] {X Y : Ω → V → Prop}
  [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]

private theorem abs_walk_pow_le {W : Type*} (G : RotationMap W E) {C : ℝ} (hC : 0 ≤ C) {f : W → ℝ}
    (hf : ∀ w, |f w| ≤ C) (t : ℕ) (w : W) : |(G.walk ^ t) f w| ≤ C := by
  induction t generalizing w with
  | zero => simpa using hf w
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, RotationMap.walk_apply]
    refine (abs_expect_le _ _).trans ?_
    rcases isEmpty_or_nonempty E with hE | hE
    · simpa using hC
    · exact expect_le univ_nonempty fun i _ => ih _

omit [Fintype V] in
/-- Walks keep bounds. -/
theorem abs_conditionalWalk_le (G : ∀ x y, RotationMap (RetainedPairSlice X Y x y) E)
    (t : V → V → ℕ) {F : Ω → V → V → ℝ} {C : ℝ} (hC : 0 ≤ C) {x y : V}
    (hF : ∀ σ, |F σ x y| ≤ C) (σ : Ω) : |conditionalWalk X Y G t F σ x y| ≤ C := by
  rw [conditionalWalk]
  split_ifs with h
  · exact abs_walk_pow_le _ hC (fun τ : RetainedPairSlice X Y x y => hF τ.val) _ _
  · simpa using hC

variable (G : ∀ x y, RotationMap (RetainedPairSlice X Y x y) E) (l M : ℕ) (S : Finset I)
  (h : I → ℤ) (Z : I → ℕ → Ω → V → V → ℝ)

omit [Fintype V] in
/-- **The range of an increment** between the slacks `2 * d` and `d`, if at most `R` lines have the
same scale and the differences of the line `i` are at most `B * 2 ^ |h i|`. -/
theorem abs_slackPrefix_sub_le {R d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hR : ∀ z, #{i ∈ S | h i = z} ≤ R) {x y : V}
    (hZ : ∀ i ∈ S, ∀ m σ, |Z i (m + 1) σ x y - Z i m σ x y| ≤ B * 2 ^ (h i).natAbs) (σ : Ω) :
    |slackPrefix G l M 2 S h Z d σ x y - slackPrefix G l M 2 S h Z (2 * d) σ x y| ≤
      2 * d * R * (d * (B * 2 ^ d)) := by
  classical
  let D (i : I) (m : ℕ) : ℝ := conditionalWalk X Y G (fun _ _ => l * (M - (m + 1)))
    (fun σ x y => Z i (m + 1) σ x y - Z i m σ x y) σ x y
  have hD (i : I) (hi : i ∈ S) (m : ℕ) : |D i m| ≤ B * 2 ^ (h i).natAbs :=
    abs_conditionalWalk_le G _ (by positivity) (fun σ => hZ i hi m σ) σ
  -- the lines that are read have small scales
  have hline (i : I) (hi : i ∈ S) :
      |∑ m ∈ range (lastBudget M d 2 (h i)), D i m -
        ∑ m ∈ range (lastBudget M (2 * d) 2 (h i)), D i m| ≤
      if (h i).natAbs < d then d * (B * 2 ^ d) else 0 := by
    have hle : lastBudget M (2 * d) 2 (h i) ≤ lastBudget M d 2 (h i) := by
      unfold lastBudget; omega
    rw [← sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
    split_ifs with hz
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * 2 ^ d) fun m _ =>
        (hD i hi m).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) hz.le) hB)).trans ?_)
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Nat.card_Ico]
      have : lastBudget M d 2 (h i) - lastBudget M (2 * d) 2 (h i) ≤ d := by
        unfold lastBudget; omega
      exact_mod_cast this
    · have : lastBudget M (2 * d) 2 (h i) = lastBudget M d 2 (h i) := by
        unfold lastBudget scaleCutoff; omega
      simp [this]
  have hcard : #{i ∈ S | (h i).natAbs < d} ≤ 2 * d * R := by
    have hsub : {i ∈ S | (h i).natAbs < d} ⊆
        (Ioo (-(d : ℤ)) d).biUnion fun z => {i ∈ S | h i = z} := by
      intro i hi
      obtain ⟨hi, hz⟩ := mem_filter.1 hi
      exact mem_biUnion.2 ⟨h i, mem_Ioo.2 (by omega), mem_filter.2 ⟨hi, rfl⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ R fun z _ => hR z).trans ?_
    rw [smul_eq_mul, Int.card_Ioo]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsum : slackPrefix G l M 2 S h Z d σ x y - slackPrefix G l M 2 S h Z (2 * d) σ x y =
      ∑ i ∈ S, (∑ m ∈ range (lastBudget M d 2 (h i)), D i m -
        ∑ m ∈ range (lastBudget M (2 * d) 2 (h i)), D i m) := by
    rw [sum_sub_distrib]
    rfl
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => hline i hi).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hcard

omit [Fintype V] in
/-- A prefix whose slack is at least the budget is empty. -/
theorem slackPrefix_eq_zero {c d : ℕ} (hd : M ≤ d) (σ : Ω) (x y : V) :
    slackPrefix G l M c S h Z d σ x y = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have : lastBudget M d c (h i) = 0 := by unfold lastBudget; omega
  rw [this, range_zero, sum_empty]

end Cslib.LogSpaceEstimation
