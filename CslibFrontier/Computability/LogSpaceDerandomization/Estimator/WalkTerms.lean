/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentWords
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedTable
public import CslibFrontier.Foundations.Algebra.BigOperators.SparseSum

/-!
# The increments of a row as finite sums of terms

A conditional walk of a function that is a finite sum of terms with endpoints, at every environment,
is one again: a term is a word, its wraps and a term at the environment that they move to. It has an
endpoint if the source is retained, the endpoint is retained, and the wraps fit.

## Main results

* `sparse_conditionalWalk`: the terms of a conditional walk.
* `sparse_slackIncrement`: the terms of an increment of a prefix.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]

/-- The words of `n` steps with their wraps. -/
abbrev WordIx (J n : ℕ) : Type := (Fin n → Step J) × ↥(wraps n)

instance instFintypeWordIx (J n : ℕ) : Fintype (WordIx J n) := inferInstance

section Walk

variable {V : Type*} [DecidableEq V] (s t : Fin J) (hst : s ≠ t) (Ls Lt : ℕ) [NeZero Ls] [NeZero Lt]
  (hs : Ls ≤ P) (ht : Lt ≤ P) (a b : V → ZMod P)

/-- A term of a walk has its endpoint `y` if the pair is retained and the wraps fit. -/
@[expose] def WalkFits (σ : Environment P J) (x : V) {n : ℕ} (q : WordIx J n) (y : V) : Prop :=
  (X s Ls a σ x ∧ Y t Lt b σ y) ∧
    WordFits (pairSide (P := P) s t Ls Lt) (pairId s t (a x) (b y)) q.1 q.2.val σ

open Classical in
/-- **The terms of a conditional walk.** -/
theorem sparse_conditionalWalk {C : Type*} [Fintype C] {n : V → V → ℕ} {n₀ : ℕ} {x : V}
    (hn : ∀ y, 2 * n x y = n₀) {F : Environment P J → V → V → ℝ}
    {pt : Environment P J → C → Option V} {val : Environment P J → C → ℝ}
    (h : ∀ σ, SparseSum (pt σ) (val σ) (F σ x)) (σ : Environment P J) :
    SparseSum (C := WordIx J n₀ × C)
      (fun c => (pt (wordMove (pairSide (P := P) s t Ls Lt) c.1.1 c.1.2.val σ) c.2).filter
        fun y => decide (WalkFits s t Ls Lt a b σ x c.1 y))
      (fun c => (Fintype.card (Fin n₀ → Step J) : ℝ)⁻¹ *
        val (wordMove (pairSide (P := P) s t Ls Lt) c.1.1 c.1.2.val σ) c.2)
      fun y => conditionalWalk (X s Ls a) (Y t Lt b) (graph s t hst Ls Lt hs ht a b) n F σ x y := by
  have hsum := SparseSum.sum_prod fun q : WordIx J n₀ =>
    ((h (wordMove (pairSide (P := P) s t Ls Lt) q.1 q.2.val σ)).filter
      (WalkFits s t Ls Lt a b σ x q)).smul (Fintype.card (Fin n₀ → Step J) : ℝ)⁻¹
  intro y
  refine Eq.trans ?_ (hsum y)
  dsimp only
  rw [conditionalWalk_graph, hn y, ← mul_sum, Fintype.sum_prod_type]
  by_cases hp : X s Ls a σ x ∧ Y t Lt b σ y
  · rw [ite_eq_left hp, expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_coe_sort (wraps n₀)]
    refine sum_congr rfl fun e _ => ?_
    simp only [WalkFits, hp, true_and, and_self]
  · rw [ite_eq_right hp]
    refine (mul_eq_zero_of_right _ (sum_eq_zero fun w _ => sum_eq_zero fun e _ => ?_)).symm
    exact ite_eq_right fun h => hp h.1

end Walk

/-! ### The increments of a prefix -/

section Slack

variable {V : Type*} [DecidableEq V] (s t : Fin J) (hst : s ≠ t) (Ls Lt : ℕ)
  [NeZero Ls] [NeZero Lt] (hs : Ls ≤ P) (ht : Lt ≤ P) (a b : V → ZMod P) {I : Type*}
  (l M : ℕ) (S : Finset I) (h : I → ℤ) (Z : I → ℕ → Environment P J → V → V → ℝ) (d : ℕ)

/-- The budget of the difference `r` of the line `i`, counted from the last one. -/
@[expose] def slackBudget (i : I) (r : ℕ) : ℕ := lastBudget M d 2 (h i) - 1 - r

/-- The number of differences of the line `i` between the slacks `2 * d` and `d`. -/
@[expose] def slackCount (i : I) : ℕ := lastBudget M d 2 (h i) - lastBudget M (2 * d) 2 (h i)

/-- The number of steps of the walk of a difference. -/
@[expose] def slackSteps (i : I) (r : ℕ) : ℕ := 2 * (l * (M - (slackBudget M h d i r + 1)))

/-- The terms of an increment: a line, a difference, a word with its wraps, the sign, and a term of
the table. -/
abbrev SlackIx (C : Type*) : Type _ :=
  Σ i : ↥S, Σ r : Fin d, WordIx J (slackSteps l M h d i.val r.val) × (Bool × C)

theorem slackCount_le (i : I) : slackCount M h d i ≤ d := by
  unfold slackCount lastBudget; omega

/-- The increment of a line as a sum over its differences. -/
theorem sum_slack_eq {g : ℕ → ℝ} (i : I) :
    ∑ m ∈ range (lastBudget M d 2 (h i)), g m - ∑ m ∈ range (lastBudget M (2 * d) 2 (h i)), g m =
      ∑ r : Fin d, if r.val < slackCount M h d i then g (slackBudget M h d i r.val) else 0 := by
  have hle : lastBudget M (2 * d) 2 (h i) ≤ lastBudget M d 2 (h i) := by
    unfold lastBudget; omega
  rw [← sum_range_add_sum_Ico _ hle, add_sub_cancel_left,
    Fin.sum_univ_eq_sum_range (fun r => if r < slackCount M h d i then
      g (slackBudget M h d i r) else 0), ← sum_filter]
  symm
  refine sum_bij (fun r _ => slackBudget M h d i r) (fun r hr => ?_) (fun r hr r' hr' he => ?_)
    (fun m hm => ?_) fun _ _ => rfl
  · obtain ⟨-, hr⟩ := mem_filter.1 hr
    rw [mem_Ico]
    unfold slackCount at hr
    unfold slackBudget
    omega
  · obtain ⟨-, hr⟩ := mem_filter.1 hr
    obtain ⟨-, hr'⟩ := mem_filter.1 hr'
    unfold slackCount at hr hr'
    unfold slackBudget at he
    omega
  · rw [mem_Ico] at hm
    have hc := slackCount_le M h d i
    refine ⟨lastBudget M d 2 (h i) - 1 - m, mem_filter.2 ⟨mem_range.2 ?_, ?_⟩, ?_⟩
    · unfold slackCount at hc; omega
    · unfold slackCount; omega
    · unfold slackBudget; omega

/-- The environment of a term. -/
@[expose] def SlackIx.env {M : ℕ} {S : Finset I} {h : I → ℤ} {d l : ℕ} {C : Type*}
    (c : SlackIx (J := J) l M S h d C) (σ : Environment P J) : Environment P J :=
  wordMove (pairSide (P := P) s t Ls Lt) c.2.2.1.1 c.2.2.1.2.val σ

/-- The budget of a term. -/
@[expose] def SlackIx.budget {M : ℕ} {S : Finset I} {h : I → ℤ} {d l : ℕ} {C : Type*}
    (c : SlackIx (J := J) l M S h d C) : ℕ :=
  slackBudget M h d c.1.val c.2.1.val + if c.2.2.2.1 then 1 else 0

open Classical in
/-- **The terms of an increment of a prefix**, if every table is a sum of terms at every
environment. -/
theorem sparse_slackIncrement {C : Type*} [Fintype C] {x : V}
    {pt : I → ℕ → Environment P J → C → Option V} {val : I → ℕ → Environment P J → C → ℝ}
    (hZ : ∀ i ∈ S, ∀ m σ, SparseSum (pt i m σ) (val i m σ) (Z i m σ x)) (σ : Environment P J) :
    SparseSum (C := SlackIx (J := J) l M S h d C)
      (fun c => if c.2.1.val < slackCount M h d c.1.val then
        (pt c.1.val c.budget (c.env s t Ls Lt σ) c.2.2.2.2).filter
          fun y => decide (WalkFits s t Ls Lt a b σ x c.2.2.1 y)
        else none)
      (fun c => (Fintype.card (Fin (slackSteps l M h d c.1.val c.2.1.val) → Step J) : ℝ)⁻¹ *
        ((if c.2.2.2.1 then 1 else -1) * val c.1.val c.budget (c.env s t Ls Lt σ) c.2.2.2.2))
      fun y => slackPrefix (graph s t hst Ls Lt hs ht a b) l M 2 S h Z d σ x y -
        slackPrefix (graph s t hst Ls Lt hs ht a b) l M 2 S h Z (2 * d) σ x y := by
  let G := graph (P := P) s t hst Ls Lt hs ht a b
  have hdiff (i : ↥S) (r : Fin d) (σ : Environment P J) :
      SparseSum (C := Bool × C)
        (fun c => pt i.val (slackBudget M h d i.val r.val + if c.1 then 1 else 0) σ c.2)
        (fun c => (if c.1 then 1 else -1) *
          val i.val (slackBudget M h d i.val r.val + if c.1 then 1 else 0) σ c.2)
        (fun y => Z i.val (slackBudget M h d i.val r.val + 1) σ x y -
          Z i.val (slackBudget M h d i.val r.val) σ x y) := by
    have hb := SparseSum.sum_prod (D := Bool) fun b =>
      (hZ i.val i.property (slackBudget M h d i.val r.val + if b then 1 else 0) σ).smul
        (if b then 1 else -1)
    intro y
    refine Eq.trans ?_ (hb y)
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
    ring
  have hwalk (i : ↥S) (r : Fin d) := (sparse_conditionalWalk s t hst Ls Lt hs ht a b
    (n := fun _ _ => l * (M - (slackBudget M h d i.val r.val + 1)))
    (n₀ := slackSteps l M h d i.val r.val) (x := x) (fun _ => rfl) (F := fun σ x y =>
      Z i.val (slackBudget M h d i.val r.val + 1) σ x y - Z i.val (slackBudget M h d i.val r.val) σ
        x y) (hdiff i r) σ).ite (r.val < slackCount M h d i.val)
  have hall := SparseSum.sum fun i : ↥S => SparseSum.sum fun r : Fin d => hwalk i r
  intro y
  refine Eq.trans ?_ (hall y)
  dsimp only [slackPrefix]
  rw [← sum_sub_distrib, ← sum_coe_sort S]
  exact sum_congr rfl fun i _ => sum_slack_eq M h d i.val

end Slack

end Matrix.HierarchyParams.H4RankEnvironment
