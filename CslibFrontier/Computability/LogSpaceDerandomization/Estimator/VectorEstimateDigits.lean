/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowEstimateDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefixCombine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Guarded vector estimate digits

The vector request selects the base reward, the prefix, or zero. The open
prefix uses one numbered line for a detector and a line for each pair of
copy symbol and reward branch for a positive-stage reward.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic Cslib.LogSpaceEstimation
open Cslib.RowCompression NormalizedMoments
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Matrix.FourthRootHierarchyParams Finset

namespace VecTaskData

private def rank (τ : VecTaskData) (rounds : ℕ) : ℕ :=
  1 + stageLag rounds * τ.stage + match τ.kind with
    | .detector i => 12 + 6 * i
    | .reward => 0

/-- Select the base reward (false), the clamped prefix (true), or a zero digit (none). -/
def estimateRequest (τ : VecTaskData) (rounds A M t : ℕ) : Option (Bool × ℕ) :=
  match τ.kind, τ.stage with
  | .reward, 0 => if M = 0 then none else some (false, t)
  | _, _ => if Open A M (τ.rank rounds) τ.stage τ.u then some (true, t) else none

/-- The guarded vector request uses the caller's register budget. -/
theorem budget_estimateRequest {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {τ : α → VecTaskData} {M t : α → ℕ} (rounds A : ℕ)
    (hτ : ComputableInSpace τ enc encVecTaskData S) (hM : ComputableInSpace M enc encNat S)
    (ht : ComputableInSpace t enc encNat S) :
    ComputableInSpace (fun x => (τ x).estimateRequest rounds A (M x) (t x)) enc encNumReq S := by
  let hk := budget_vecKindIndex (encVecTaskData_kind_budget hτ)
  let hstage := encVecTaskData_stage_budget hτ
  let hu := encVecTaskData_u_budget hτ
  let hdet := budget_optionIsSome hk
  let hz := budget_natEq hstage (budget_const 0)
  let hbase := budget_boolAnd (budget_boolNot hdet) hz
  let hbranch := budget_ite hdet
    (budget_natAdd (budget_const 12) (budget_natMul (budget_const 6) (budget_optionGetD 0 hk)))
    (budget_const 0)
  have hr : ComputableInSpace (fun x => (τ x).rank rounds) enc encNat S := by
    refine (budget_natAdd (budget_natAdd (budget_const 1)
      (budget_natMul (budget_const (stageLag rounds)) hstage)) hbranch).of_enc_eq ?_
    intro x
    cases h : (τ x).kind <;> simp [rank, h]
  let hopen := budget_taskOpen A hM hr hstage hu
  let hreq (tag : Bool) :
      ComputableInSpace (fun x => some (tag, t x)) enc encNumReq S :=
    budget_optionSome (budget_prod (budget_const tag) ht)
  refine (budget_ite hbase
    (budget_ite (budget_natEq hM (budget_const 0)) (budget_const none) (hreq false))
    (budget_ite hopen (hreq true) (budget_const none))).of_enc_eq ?_
  intro x
  cases h : (τ x).kind <;> cases hs : (τ x).stage <;> simp [estimateRequest, h, hs]

/-- At a semantic vector task the request has the same branch and precision guard as
the estimate. Stage zero for rewards takes precedence over the precision guard. -/
theorem estimateRequest_ofTask {P : ℕ} (v : VecTask P) (rounds A M t : ℕ) :
    (ofTask v).estimateRequest rounds A M t =
      match v.kind, v.stage with
      | .reward, 0 => if M = 0 then none else some (false, t)
      | _, _ => if Open A M (v.rank rounds) v.stage v.u then some (true, t) else none := by
  cases hk : v.kind <;> cases hs : v.stage <;>
    simp [estimateRequest, ofTask, rank, VecTask.rank, hk, hs]

end VecTaskData

/-- The finite line count for the selected vector branch. -/
def VecKind.numberOfLines (k : VecKind) (m : ℕ) : ℕ :=
  match k with
  | .detector _ => 1
  | .reward => 2 * (m + 1)

private def rewardLines (m : ℕ) : Fin (2 * (m + 1)) ≃ Bool × Fin (m + 1) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (Equiv.refl _))

/-- The line at an index in the scan. Rewards scan the parent lines before the
midpoint lines, by increasing symbol in each case. -/
def VecKind.numberedLine (k : VecKind) (m : ℕ) : Fin (k.numberOfLines m) → Bool × Fin (m + 1) :=
  match k with
  | .detector _ => fun _ => (false, 0)
  | .reward => rewardLines m

/-- The scan width depends only on the vector kind and the fixed copy alphabet. -/
theorem VecKind.budget_numberOfLines {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {k : α → VecKind} (m : ℕ) (hk : ComputableInSpace k enc encVecKind S) :
    ComputableInSpace (fun x => (k x).numberOfLines m) enc encNat S := by
  refine (budget_ite (budget_optionIsSome (budget_vecKindIndex hk))
    (budget_const (encB := encNat) 1) (budget_const (2 * (m + 1)))).of_enc_eq ?_
  intro x
  cases k x <;> rfl

/-- Recover the branch and symbol of a numbered line using binary natural arithmetic. -/
def VecKind.lineAt (k : VecKind) (m i : ℕ) : Bool × Fin (m + 1) :=
  match k with
  | .detector _ => (false, 0)
  | .reward => (decide (i / (m + 1) = 1), ⟨i % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)

/-- On admitted indices, the binary decoder agrees with the enumeration of summands. -/
theorem VecKind.lineAt_val (k : VecKind) (m : ℕ) (i : Fin (k.numberOfLines m)) :
    k.lineAt m i.val = k.numberedLine m i := by
  cases k
  · rfl
  · apply Prod.ext
    · change decide (i.val / (m + 1) = 1) = finTwoEquiv i.divNat
      rw [show i.val / (m + 1) = i.divNat.val from rfl]
      apply Bool.eq_iff_iff.mpr
      simp [finTwoEquiv, Fin.ext_iff]
    · rfl

/-- Decode the line branch and binary symbol within the caller's register budget. -/
theorem VecKind.budget_lineAt {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {k : α → VecKind} {i : α → ℕ} (m : ℕ) (hk : ComputableInSpace k enc encVecKind S)
    (hi : ComputableInSpace i enc encNat S) :
    ComputableInSpace (fun x => (k x).lineAt m (i x)) enc
      (encPair encBool (Fin.valEmbedding.trans encNat)) S := by
  let htag := budget_optionIsSome (budget_vecKindIndex hk)
  let hq := budget_natEq (budget_natDiv hi (budget_const (m + 1))) (budget_const 1)
  let hr := budget_finMod (Nat.succ_pos m) hi
  let hdet := budget_const (encB := encPair encBool (Fin.valEmbedding.trans encNat))
    (false, (0 : Fin (m + 1))) (encIn := enc) (Bs := S)
  refine (budget_ite htag hdet (budget_prod hq hr)).of_enc_eq ?_
  intro x
  cases k x <;> rfl

open Classical in
private theorem vecEstimate_numbered {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (walk M : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Bool × Fin (HP.m + 1) → ℕ → Environment P 3 → ZMod P → ℝ) :
    vecEstimate v.frame (copyBase P HP) walk M univ
      (fun i => Z (v.kind.numberedLine HP.m i)) σ x =
    vecEstimate v.frame (copyBase P HP) walk M (v.lineCount (HP := HP)) Z σ x := by
  simp only [vecEstimate, slackPrefix]
  congr 2
  let f (q : Bool × Fin (HP.m + 1)) := ∑ b ∈ range (lastBudget M 1 2 0),
    conditionalWalk (v.frame.X (copyBase P HP)) (v.frame.Y (copyBase P HP) 0)
      (v.frame.walk (copyBase P HP) 0) (fun _ _ => walk * (M - (b + 1)))
      (fun env z w => vecTable (Z q (b + 1)) env z w - vecTable (Z q b) env z w) σ x 0
  change (∑ i, f (v.kind.numberedLine HP.m i)) = ∑ q ∈ v.lineCount, f q
  obtain ⟨role, u, ss, stage, kind⟩ := v
  cases kind
  · change (∑ _ : Fin 1, f (false, 0)) = ∑ q ∈ {(false, 0)}, f q
    rw [Fin.sum_univ_one, sum_singleton]
  · exact (rewardLines HP.m).sum_comp f

/-- Use the base reward, the clamped prefix of the normalized lines, or a zero digit. -/
noncomputable def VecCallData.vectorEstimateDigit (a : VecCallData)
    (P m rounds A walk lineScale x : ℕ) (base : ℕ → Dig)
    (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  match a.task.estimateRequest rounds A a.clock t with
  | none => zeroDig
  | some (false, u) => base u
  | some (true, u) =>
    a.estimateDigits P m (a.task.kind.numberOfLines m) walk lineScale x read u

/-- Run the single guarded request for a vector digit. The base and prefix callbacks
are required only when their branch is selected, and each restores the cursor. -/
theorem VecCallData.run_vectorEstimateDigit {S : Type} (a : VecCallData)
    (P m rounds A walk lineScale x t : ℕ) (base : ℕ → Dig) (read : ℕ → VecCallData → ℕ → Dig)
    (oracle : Option (Bool × ℕ) → S → Dig × S) (s : S)
    (hbase : ∀ u, a.task.estimateRequest rounds A a.clock t = some (false, u) →
      oracle (some (false, u)) s = (base u, s))
    (hprefix : ∀ u, a.task.estimateRequest rounds A a.clock t = some (true, u) →
      oracle (some (true, u)) s =
        (a.estimateDigits P m (a.task.kind.numberOfLines m) walk lineScale x read u, s)) :
    (estimateBranchProc.script (a.task.estimateRequest rounds A a.clock t)).run oracle s =
      (a.vectorEstimateDigit P m rounds A walk lineScale x base read t, s) := by
  rw [run_estimateBranchProc, vectorEstimateDigit]
  cases h : a.task.estimateRequest rounds A a.clock t with
  | none => rfl
  | some req =>
    rcases req with ⟨tag, u⟩
    cases tag
    · exact hbase u h
    · exact hprefix u h

/-- Run the guarded vector digit, including the prefix scan and final clamp when selected. The
base reward reads the current cursor and the line callback reads an earlier table. -/
noncomputable def VecCallData.runVectorEstimate {S : Type} (a : VecCallData)
    (P m rounds A walk lineScale x t : ℕ) (base : ℕ → S → Dig × S)
    (line : VecGroupDigitCall → S → Dig × S) (s : S) : Dig × S :=
  (estimateBranchProc.script (a.task.estimateRequest rounds A a.clock t)).run (fun q state =>
    match q with
    | none => (zeroDig, state)
    | some (false, u) => base u state
    | some (true, u) =>
      a.runVectorEstimatePrefix P m (a.task.kind.numberOfLines m) walk lineScale x u line state) s

open Classical in
/-- The guarded run returns the specified vector digit and restores the shared state. Only the
selected branch needs to supply correct base rewards or normalized earlier lines. -/
theorem run_vectorEstimate {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M A walk lineScale t : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin (v.kind.numberOfLines HP.m) → ℕ → Environment P 3 → ZMod P → ℝ)
    (base : ℕ → Dig) (read : ℕ → VecCallData → ℕ → Dig)
    {S : Type} (baseRead : ℕ → S → Dig × S) (line : VecGroupDigitCall → S → Dig × S) (s : S) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let branch := a.task.estimateRequest HP.k A M t
    (∀ u, branch = some (false, u) → baseRead u s = (base u, s)) →
    (∀ u, branch = some (true, u) →
      (∀ (i : Fin (v.kind.numberOfLines HP.m)) b, b < M → ∀ env,
        (streamVal fun j => (read i ⟨.ofTask v, b, ofEnv env⟩ j).val) = Z i b env x) ∧
      (∀ i m env, |Z i m env x| ≤ 1) ∧
      ∀ b, b.request.context.clock < M →
        line b s = (read b.line b.request.context b.request.place, s)) →
    a.runVectorEstimate P HP.m HP.k A walk lineScale x.val t baseRead line s =
      (a.vectorEstimateDigit P HP.m HP.k A walk lineScale x.val base read t, s) := by
  intro a branch hbase hprefix
  unfold VecCallData.runVectorEstimate
  refine a.run_vectorEstimateDigit _ _ _ _ _ _ _ _ base read _ s hbase ?_
  intro u hu
  obtain ⟨hread, hnorm, hline⟩ := hprefix u hu
  exact run_vectorEstimatePrefix (HP := HP) v M walk lineScale u σ x Z read hread hnorm line s hline

open Classical in
/-- Each open vector estimate follows from its earlier line streams in a common dyadic unit.
The stage-zero reward uses the base digit stream. A rejected request reads neither stream. -/
theorem vectorEstimateDigit_value {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (p : EstimatorParams) (E : ℕ → Estimates P HP) (e₀ : ZMod P → ℝ)
    (v : VecTask P) (M lineScale : ℕ) (σ : Environment P 3) (x : ZMod P)
    (base : ℕ → Dig) (read : ℕ → VecCallData → ℕ → Dig) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let V q b := v.line (E b).row (E b).vec (v.weights (E b).vec) q
    (a.task.estimateRequest HP.k p.A M 0 = some (false, 0) →
      (streamVal fun t => (base t).val) = e₀ x) →
    (a.task.estimateRequest HP.k p.A M 0 = some (true, 0) →
      ∀ (i : Fin (v.kind.numberOfLines HP.m)) b, b < M → ∀ env,
      (2 : ℝ) ^ lineScale * streamVal
        (fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) =
        V (v.kind.numberedLine HP.m i) b env x) →
    (a.task.estimateRequest HP.k p.A M 0 = some (true, 0) →
      ∀ (i : Fin (v.kind.numberOfLines HP.m)) b env,
        |V (v.kind.numberedLine HP.m i) b env x| ≤ (2 : ℝ) ^ lineScale) →
    (streamVal fun t =>
      (a.vectorEstimateDigit P HP.m HP.k p.A p.walk lineScale x.val base read t).val) =
      vecEst p e₀ E M v σ x := by
  intro a V hbase hread hnorm
  have hpref (h : a.task.estimateRequest HP.k p.A M 0 = some (true, 0)) :
      (streamVal fun t =>
        (a.estimateDigits P HP.m (v.kind.numberOfLines HP.m) p.walk lineScale x.val read t).val) =
        vecEstimate v.frame (copyBase P HP) p.walk M (v.lineCount (HP := HP)) V σ x := by
    let U : ℝ := 2 ^ lineScale
    have hu : 0 < U := by dsimp [U]; positivity
    let Z (i : Fin (v.kind.numberOfLines HP.m)) b env z :=
      V (v.kind.numberedLine HP.m i) b env z / U
    have hz (i : Fin (v.kind.numberOfLines HP.m)) (b) (hb : b < M) (env) :
        (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x := by
      exact (eq_div_iff hu.ne').2 (by rw [mul_comm]; exact hread h i b hb env)
    have hZ (i) (b) (env) : |Z i b env x| ≤ 1 := by
      change |V (v.kind.numberedLine HP.m i) b env x / U| ≤ 1
      rw [abs_div, abs_of_pos hu]
      exact (div_le_one hu).2 (hnorm h i b env)
    have he (i) (b) (env) (z) :
        (2 : ℝ) ^ lineScale * Z i b env z = V (v.kind.numberedLine HP.m i) b env z := by
      unfold Z
      rw [mul_comm, div_mul_cancel₀ _ hu.ne']
    rw [estimateDigits_value (HP := HP) v M p.walk lineScale σ x Z read hz hZ]
    simp only [he]
    exact vecEstimate_numbered v p.walk M σ x V
  simp only [a, VecTaskData.estimateRequest_ofTask] at hbase hpref
  simp only [VecCallData.vectorEstimateDigit, a, VecTaskData.estimateRequest_ofTask]
  cases hk : v.kind <;> cases hs : v.stage <;>
    simp only [VecTaskData.ofTask, vecEst, hk, hs] at hbase hpref ⊢ <;>
    split_ifs at * <;>
    simp_all [streamVal, zeroDig, V]

end Matrix.HierarchyParams.H4RankEnvironment
