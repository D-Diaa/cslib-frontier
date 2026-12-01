/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowStep

/-!
# Stack payment for estimator row calls

A call within a row either advances to a later evaluation tier or returns to the preceding
compression group, whose slack is double. A call to an earlier table decreases the table budget
by at least the caller's slack. Each of these changes releases enough of the call level to pay
for a saved frame whose length is linear in that slack.

## Main definitions

* `RowCallLevel.rank` is the available stack credit in units of one slack charge.

## Main results

* `RowCallLevel.slack_add_rank_le` gives the level drop for each kind of call.
* `RowCallLevel.frame_add_need_le` gives the resulting stack payment.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression

/-- The table budget, group and evaluation tier of a compressed-row call. Calls within a group
go toward larger tiers. -/
structure RowCallLevel (tiers : ℕ) where
  /-- The table budget. -/
  budget : ℕ
  /-- The compression group, from largest to smallest slack. -/
  group : Fin (groups budget)
  /-- The evaluation tier within the group. -/
  tier : Fin tiers

namespace RowCallLevel

variable {tiers : ℕ}

/-- The slack of the call's compression group. -/
@[expose] def slack (level : RowCallLevel tiers) : ℕ :=
  dyadicSlack (groups level.budget) level.group

/-- The rank is linear in the table budget and strictly decreases along row calls. -/
@[expose] def rank (level : RowCallLevel tiers) : ℕ :=
  (2 * tiers + 2) * (level.budget + 1) - (tiers + level.tier.val + 1) * level.slack

private theorem slack_le (level : RowCallLevel tiers) : level.slack ≤ level.budget + 1 := by
  unfold slack dyadicSlack groups
  refine (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.log 2 level.budget + 1 - (level.group.val + 1) ≤ Nat.log 2 level.budget by
      omega)).trans ?_
  by_cases h : level.budget = 0
  · simp [h]
  · exact (Nat.pow_log_le_self 2 h).trans (Nat.le_succ _)

private theorem debt_le (level : RowCallLevel tiers) :
    (tiers + level.tier.val + 1) * level.slack ≤ (2 * tiers + 2) * (level.budget + 1) :=
  Nat.mul_le_mul (by have := level.tier.isLt; omega) (slack_le level)

/-- The level releases at least the caller's slack on a later-tier call, a preceding-group call,
or a call whose table budget drops by the slack. -/
theorem slack_add_rank_le {caller callee : RowCallLevel tiers}
    (hcall : (callee.budget = caller.budget ∧
        ((callee.group.val = caller.group.val ∧ caller.tier < callee.tier) ∨
          callee.group.val + 1 = caller.group.val)) ∨
      callee.budget + caller.slack ≤ caller.budget) :
    caller.slack + callee.rank ≤ caller.rank := by
  have hc := debt_le caller
  have hd := debt_le callee
  unfold rank
  rcases hcall with ⟨hb, ⟨hg, ht⟩ | hg⟩ | hdrop
  · have hs : callee.slack = caller.slack := by
      simp only [slack, hb, hg]
    have hpay : (tiers + caller.tier.val + 1) * caller.slack + caller.slack ≤
        (tiers + callee.tier.val + 1) * callee.slack := by
      rw [hs, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by
        change caller.tier.val < callee.tier.val at ht
        omega)
    rw [hb] at hd ⊢
    omega
  · have hs : callee.slack = 2 * caller.slack := by
      simp only [slack, hb, ← hg]
      exact dyadicSlack_succ (hg ▸ caller.group.isLt)
    have hpay : (tiers + caller.tier.val + 1) * caller.slack + caller.slack ≤
        (tiers + callee.tier.val + 1) * callee.slack := by
      rw [hs, ← Nat.mul_assoc, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by have := caller.tier.isLt; omega)
    rw [hb] at hd ⊢
    omega
  · have hbudget : (2 * tiers + 2) * (callee.budget + 1) +
        (2 * tiers + 2) * caller.slack ≤ (2 * tiers + 2) * (caller.budget + 1) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have hpay : (tiers + caller.tier.val + 1) * caller.slack + caller.slack ≤
        (2 * tiers + 2) * caller.slack := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by have := caller.tier.isLt; omega)
    omega

/-- A saved frame and its stack delimiter fit in the decrease of the scaled level. -/
theorem frame_add_need_le {caller callee : RowCallLevel tiers} {charge frame : ℕ}
    (hdrop : caller.slack + callee.rank ≤ caller.rank)
    (hframe : frame + 1 ≤ charge * caller.slack) :
    frame + 1 + charge * callee.rank ≤ charge * caller.rank := by
  calc
    _ ≤ charge * caller.slack + charge * callee.rank := Nat.add_le_add_right hframe _
    _ = charge * (caller.slack + callee.rank) := (Nat.mul_add ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hdrop

end RowCallLevel

end Matrix.HierarchyParams.H4RankEnvironment
