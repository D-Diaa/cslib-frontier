/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorWalkSpace
import Mathlib.Tactic.Ring

/-!
# Numbered terms of a vector prefix

Each vector line has the same slack schedule. At each difference the walk
terms read the newer and older budgets at the same moved environment, with
opposite signs. The numbered terms sum to the difference between adjacent
prefixes. Only admitted earlier calls need line values.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression NormalizedMoments
open Finset Matrix.FourthRootHierarchyParams
open scoped BigOperators

/-- Weight the earlier line value by the sign and the exact dyadic walk coefficient. -/
@[expose] noncomputable def VecWalkTerm.value (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (read : VecCallData → ℝ) : ℝ :=
  (q.visit a P m walk d x).elim 0 fun b =>
    ((2 : ℝ) ^ (8 * q.steps walk a.clock d))⁻¹ * ((if q.positive then 1 else -1) * read b)

open Classical in
private theorem VecWalkTerm.value_of_diff_lt {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (q : VecWalkTerm) (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (read : VecCallData → ℝ) (Z : ℕ → Environment P 3 → ℝ)
    (hread : ∀ b env, b + d ≤ M → read ⟨.ofTask v, b, ofEnv env⟩ = Z b env)
    (h : q.difference < slackCount M (fun _ : Unit => 0) d ()) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let n := slackSteps walk M (fun _ : Unit => 0) d () q.difference
    let word := numberedWord n q.word
    q.value a P HP.m walk d x.val read =
      if (q.word < 614656 ^ n ∧ v.frame.SourceFits (copyBase P HP) word σ x) ∧
          v.frame.TerminalFits (copyBase P HP) 0 word σ 0 then
        ((2 : ℝ) ^ (8 * n))⁻¹ *
          ((if q.positive then 1 else -1) * Z (q.clock M d) (v.frame.move 0 word σ))
      else 0 := by
  intro a n word
  let env := v.frame.move 0 word σ
  have ha : q.difference < slackCount a.clock (fun _ : Unit => 0) d () := h
  rw [value, q.visit_of_diff_lt a P HP.m walk d x.val ha, q.steps_of_diff_lt (walk := walk) ha]
  change (if q.word < 614656 ^ n then
      a.walkCall P HP.m (q.clock M d) (wordOfNat 3 n q.word) x.val
    else none).elim 0 _ = _
  rw [VecCallData.walkCall_ofTask]
  change (if q.word < 614656 ^ n then
      (if v.frame.SourceFits (copyBase P HP) word σ x ∧
          v.frame.TerminalFits (copyBase P HP) 0 word σ 0 then
        some (⟨.ofTask v, q.clock M d, ofEnv env⟩ : VecCallData) else none)
      else none).elim 0
    (fun b => ((2 : ℝ) ^ (8 * n))⁻¹ * ((if q.positive then 1 else -1) * read b)) = _
  by_cases hw : q.word < 614656 ^ n
  · by_cases hf : v.frame.SourceFits (copyBase P HP) word σ x ∧
        v.frame.TerminalFits (copyBase P HP) 0 word σ 0
    · simp [hw, hf, hread (q.clock M d) env (q.clock_add_slack_le h), env]
    · simp [hw, hf]
  · simp [hw]

open Classical in
/-- The numbered terms of a group sum to the increment of the vector prefix. -/
theorem sum_vecWalkTerm_value {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {I : Type*}
    (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (S : Finset I) (Z : I → ℕ → Environment P 3 → ZMod P → ℝ) (read : I → VecCallData → ℝ)
    (hread : ∀ i ∈ S, ∀ b env, b + d ≤ M →
      read i ⟨.ofTask v, b, ofEnv env⟩ = Z i b env x) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let W := letterCount 3 ^ (4 * walk * d)
    let valueAt δ := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 S
      (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
    ∑ i ∈ S, ∑ r : Fin d, ∑ w : Fin W, ∑ positive : Bool,
      (⟨r, w, positive⟩ : VecWalkTerm).value a P HP.m walk d x.val (read i) =
        valueAt d - valueAt (2 * d) := by
  intro a W valueAt
  simp only [valueAt, slackPrefix, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_slack_eq M (h := fun _ : Unit => 0) d ()]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r.val < slackCount M (fun _ : Unit => 0) d ()
  · rw [ite_eq_left hr]
    let m := slackBudget M (fun _ : Unit => 0) d () r.val
    let n := walk * (M - (m + 1))
    let F := v.frame
    let diff (env : Environment P 3) (z : ZMod P) := Z i (m + 1) env z - Z i m env z
    have hsparse (env : Environment P 3) : SparseSum (fun _ : Unit => some (0 : ZMod P))
        (fun _ => diff env x) (vecTable diff env x) := by
      intro y
      by_cases hy : y = 0 <;> simp [vecTable, hy, eq_comm]
    have hW : 614656 ^ (2 * n) ≤ W := by
      apply Nat.pow_le_pow_right (by decide : 0 < 614656)
      exact slackSteps_le (l := walk) hr
    have hwalk := F.sparse_walk (copyBase P HP) 0 (n := n) rfl hW hsparse σ (0 : ZMod P)
    dsimp only at hwalk
    change (∑ w : Fin W, ∑ positive : Bool,
      (⟨r, w, positive⟩ : VecWalkTerm).value a P HP.m walk d x.val (read i)) =
      conditionalWalk (F.X (copyBase P HP)) (F.Y (copyBase P HP) 0) (F.walk (copyBase P HP) 0)
        (fun _ _ => n) (fun env z y => vecTable (Z i (m + 1)) env z y -
          vecTable (Z i m) env z y) σ x 0
    have hdiff : (fun env z y => vecTable (Z i (m + 1)) env z y -
        vecTable (Z i m) env z y) = vecTable diff := by
      funext env z y
      by_cases hy : y = 0 <;> simp [vecTable, diff, hy]
    rw [hdiff, hwalk, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    refine sum_congr rfl fun w _ => ?_
    let word := numberedWord (2 * n) w.val
    let env := F.move 0 word σ
    have hv (positive : Bool) :
        (⟨r, w, positive⟩ : VecWalkTerm).value a P HP.m walk d x.val (read i) =
          if (w.val < 614656 ^ (2 * n) ∧ F.SourceFits (copyBase P HP) word σ x) ∧
              F.TerminalFits (copyBase P HP) 0 word σ 0 then
            ((2 : ℝ) ^ (8 * (2 * n)))⁻¹ *
              ((if positive then 1 else -1) * Z i (m + if positive then 1 else 0) env x)
          else 0 := by
      exact (⟨r, w, positive⟩ : VecWalkTerm).value_of_diff_lt v M walk d σ x (read i)
        (fun b env => Z i b env x) (hread i hi) hr
    simp only [hv, Fintype.sum_bool]
    by_cases hw : w.val < 614656 ^ (2 * n) ∧ F.SourceFits (copyBase P HP) word σ x
    · by_cases ht : F.TerminalFits (copyBase P HP) 0 word σ 0
      · simp only [hw, ht, and_self, ↓reduceIte, Option.filter_some, decide_true,
          Bool.false_eq_true, add_zero, one_mul, neg_one_mul, word, env, diff]
        ring
      · simp [hw, ht, word]
    · simp [hw, word]
  · have hn (w : Fin W) (positive : Bool) :
        (⟨r, w, positive⟩ : VecWalkTerm).visit a P HP.m walk d x.val = none := by
      exact VecWalkTerm.visit_of_not_diff_lt _ a P HP.m walk d x.val hr
    simp [VecWalkTerm.value, hn, hr]

/-- The dyadic group increments telescope from the empty prefix to slack one. -/
theorem sum_dyadic_slack_differences {A : Type*} [AddCommGroup A] (M : ℕ) (valueAt : ℕ → A)
    (hstart : valueAt (2 * dyadicSlack (groups M) 0) = 0) :
    (∑ j ∈ range (groups M),
      let d := dyadicSlack (groups M) j
      valueAt d - valueAt (2 * d)) = valueAt 1 := by
  let groupBoundary j :=
    valueAt (if j = 0 then 2 * dyadicSlack (groups M) 0 else dyadicSlack (groups M) (j - 1))
  have hend : groupBoundary (groups M) = valueAt 1 := by
    simp [groupBoundary, groups, dyadicSlack]
  have hprev (j : ℕ) (hj : j < groups M) :
      groupBoundary j = valueAt (2 * dyadicSlack (groups M) j) := by
    cases j with
    | zero => rfl
    | succ j =>
      simp only [groupBoundary, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [dyadicSlack_succ hj]
  calc
    _ = ∑ j ∈ range (groups M), (groupBoundary (j + 1) - groupBoundary j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hprev j (mem_range.mp hj)]
      simp [groupBoundary]
    _ = valueAt 1 := by rw [sum_range_sub, hend, show groupBoundary 0 = 0 from hstart, sub_zero]

open Classical in
/-- Clamping the sum over the actual dyadic groups gives the vector estimate.
Each term can query an earlier line only at a clock separated by its group's slack. -/
theorem vecEstimate_eq_sum_walkTerms {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {I : Type}
    (v : VecTask P) (M walk : ℕ) (σ : Environment P 3) (x : ZMod P)
    (S : Finset I) (Z : I → ℕ → Environment P 3 → ZMod P → ℝ) (read : I → VecCallData → ℝ)
    (hread : ∀ i ∈ S, ∀ b < M, ∀ env,
      read i ⟨.ofTask v, b, ofEnv env⟩ = Z i b env x) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    vecEstimate v.frame (copyBase P HP) walk M S Z σ x =
      max 0 (min 1 (∑ j ∈ range (groups M),
        let d := dyadicSlack (groups M) j
        ∑ i ∈ S, ∑ r : Fin d, ∑ w : Fin (letterCount 3 ^ (4 * walk * d)), ∑ positive : Bool,
          (⟨r, w, positive⟩ : VecWalkTerm).value a P HP.m walk d x.val (read i))) := by
  intro a
  let valueAt δ := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 S
    (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
  have hstart : valueAt (2 * dyadicSlack (groups M) 0) = 0 :=
    slackPrefix_eq_zero (v.frame.walk (copyBase P HP) 0) walk M S _ _
      (groups_slack M).le σ x 0
  change max 0 (min 1 (valueAt 1)) = _
  congr 2
  symm
  calc
    _ = ∑ j ∈ range (groups M),
        let d := dyadicSlack (groups M) j
        valueAt d - valueAt (2 * d) := by
      refine sum_congr rfl fun j _ => ?_
      let d := dyadicSlack (groups M) j
      exact sum_vecWalkTerm_value (HP := HP) v M walk d σ x S Z read fun i hi b env hb =>
        hread i hi b (by have := dyadicSlack_pos (groups M) j; omega) env
    _ = valueAt 1 := sum_dyadic_slack_differences M valueAt hstart

end Matrix.HierarchyParams.H4RankEnvironment
