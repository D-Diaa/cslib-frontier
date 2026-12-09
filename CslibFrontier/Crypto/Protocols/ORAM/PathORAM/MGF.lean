/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.Core
public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.SubtreeCount
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Data.Fintype.Pi

/-!
# Infinite-Bucket Subtree Load and Coupon-Collector MGF Bound (Lemma 5)

Proves the moment-generating function bound for the number of blocks stored in any nonempty rooted
subtree `T` of infinite-bucket Path ORAM ([StefanovEtAl2013], [StefanovEtAl2018],
`arXiv:1202.5150v3` §5.6, Lemma 5, pp. 16–17): under a uniform initial position map and
independent uniform fresh leaves, for `N ≤ 2 ^ L` and `0 ≤ lam < log 2`,
`E[exp(lam * subtreeLoad T st)] ≤ (2 - exp lam) ^ (-(T.card + 1 : ℤ))`.

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.subtreeLoad`: total number of blocks stored in the nodes
  of rooted subtree `T`.

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.infORAM_mgf_ne_top`: finiteness of the extended real MGF
  expectation for `subtreeLoad T`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.infORAM_subtree_mgf_le`: coupon-collector MGF upper bound
  `(2 - Real.exp lam) ^ (-(T.card + 1 : ℤ))` (`arXiv:1202.5150v3` §5.6, Lemma 5, pp. 16–17).

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3` §5.6).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply tsum_map_mul tsum_bind_mul)

/-- Total number of blocks stored inside the nodes of rooted subtree `T`. -/
@[expose] def subtreeLoad {L N : ℕ} {Val : Type*} (T : RootSubtree L)
    (st : PathORAMState L N Val) : ℕ :=
  ∑ v ∈ T.nodes, (st.tree v).length

/-! ### Infinite-Bucket Block Placement vs. Last-Access Suffixes -/

private lemma infORAM_step_ancestor {L N : ℕ} {Val : Type*} [Inhabited Val] {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant none mem st) (hst : st.stash = [])
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) {a : Fin N} {u₀ u' : PathNode L}
    (hb0 : inBucket st a u₀)
    (hb' : inBucket (oramStep none st op newLeaf).state a u') :
    let st' := (oramStep none st op newLeaf).state
    (op.addr ≠ a → st'.posMap a = st.posMap a ∧ isAncestor u₀ u' = true ∧
      ∀ w, onPath (st.posMap op.addr) w = true → onPath (st.posMap a) w = true →
        isAncestor w u' = true) ∧
    (op.addr = a → st'.posMap a = newLeaf ∧
      ∀ w, onPath (st.posMap op.addr) w = true → onPath newLeaf w = true →
        isAncestor w u' = true) := by
  obtain ⟨_, hiInv', _⟩ := oramStep_invariant_preserved hinv op newLeaf
  set oldLeaf := st.posMap op.addr
  set pm' := Function.update st.posMap op.addr newLeaf
  set st' := (oramStep none st op newLeaf).state
  have hon' : onPath (pm' a) u' = true := by
    obtain ⟨b', hb', hba⟩ := hb'
    simpa [st', oramStep, pm', hba] using (hiInv'.tree_mem u' b' hb').1
  have hdeep : ∀ w, onPath oldLeaf w = true → onPath (pm' a) w = true →
      onPath oldLeaf u' = true → isAncestor w u' = true := fun w hw1 hw2 hu' => by
    obtain ⟨b', hb', rfl⟩ := hb'
    dsimp only [st', oramStep] at hb'
    rw [eq_pathNode_of_onPath hu'] at hb'
    have hle := (evictPath_spec (Val := Val) none oldLeaf pm' _ _ fun _ => by
        simp only [oldLeaf, onPath_pathNode, ↓reduceIte]).deepest_none
      rfl b' u'.level (List.mem_finRange _) hb' w.level (List.mem_finRange _)
      (by rwa [← eq_pathNode_of_onPath hw1])
    exact isAncestor_of_onPath_of_le hw2 hon' hle
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hpm : pm' a = st.posMap a := Function.update_of_ne (Ne.symm hne) _ _
    have hu0' : isAncestor u₀ u' = true := by
      by_cases hu' : onPath oldLeaf u' = true
      · obtain ⟨b', hb', rfl⟩ := hb'
        rcases oramStep_src none st op newLeaf (Or.inr ⟨u', hu', hb'⟩) with
          ⟨_, hs, _⟩ | ⟨u1, hu1, hb1⟩
        · rw [hst] at hs
          cases hs
        · rw [oramInv_bucket_eq hinv hb1 hb0] at hu1
          refine hdeep u₀ hu1 (by
            rw [hpm]
            obtain ⟨b0, hb0', hba0⟩ := hb0
            simpa [hba0] using (hinv.tree_mem _ _ hb0').1) hu'
      · have hout := oramStep_out none st op newLeaf (Bool.eq_false_iff.mpr hu')
        obtain ⟨b', hb', hba⟩ := hb'
        rw [hout] at hb'
        rw [oramInv_bucket_eq hinv ⟨b', hb', hba⟩ hb0]
        exact isAncestor_refl _
    refine ⟨hpm, hu0', fun w hw1 hw2 => ?_⟩
    by_cases hu' : onPath oldLeaf u' = true
    · exact hdeep w hw1 (by rwa [hpm]) hu'
    · have hout := oramStep_out none st op newLeaf (Bool.eq_false_iff.mpr hu')
      obtain ⟨b', hb', hba⟩ := hb'
      rw [hout] at hb'
      rw [oramInv_bucket_eq hinv ⟨b', hb', hba⟩ hb0] at hu' ⊢
      have hu0_on : onPath (st.posMap a) u₀ = true := by
        obtain ⟨b0, hb0', rfl⟩ := hb0
        exact (hinv.tree_mem _ _ hb0').1
      refine isAncestor_of_onPath_of_le hw2 hu0_on ?_
      by_contra hgt
      exact hu' (onPath_of_isAncestor (isAncestor_of_onPath_of_le hu0_on hw2 (by omega)) hw1)
  · subst heq
    refine ⟨Function.update_self _ _ _, fun w hw1 hw2 => ?_⟩
    have hu' : onPath oldLeaf u' = true := by
      by_contra hnf
      have hnf' := Bool.eq_false_iff.mpr hnf
      obtain ⟨b', hb', hba⟩ := hb'
      rw [oramStep_out none st op newLeaf hnf'] at hb'
      have h0 : onPath oldLeaf u' = true := by simpa [hba, oldLeaf] using (hinv.tree_mem _ _ hb').1
      exact hnf h0
    exact hdeep w hw1 (by simpa [pm'] using hw2) hu'

private def lastAccess? {N : ℕ} : ∀ {q : ℕ}, (Fin q → Fin N) → Fin N → Option (Fin q)
  | 0, _, _ => none
  | _ + 1, addrs, a =>
    match lastAccess? (fun i => addrs i.succ) a with
    | some j => some j.succ
    | none => if addrs 0 = a then some 0 else none

private lemma lastAccess?_none_ne {N : ℕ} : ∀ {q : ℕ} {addrs : Fin q → Fin N} {a : Fin N},
    lastAccess? addrs a = none → ∀ j : Fin q, addrs j ≠ a
  | 0, _, _, _, j => Fin.elim0 j
  | _ + 1, addrs, a, hn, j => by
    dsimp only [lastAccess?] at hn
    cases h : lastAccess? (fun i => addrs i.succ) a with
    | some _ => simp [h] at hn
    | none =>
      by_cases h0 : addrs 0 = a
      · simp [h, h0] at hn
      · exact Fin.cases h0 (fun j' => lastAccess?_none_ne h j') j

private lemma lastAccess?_inj {N : ℕ} : ∀ {q : ℕ} {addrs : Fin q → Fin N} {a : Fin N} {i : Fin q},
    lastAccess? addrs a = some i → addrs i = a
  | 0, _, _, _, h => by simp [lastAccess?] at h
  | _ + 1, addrs, a, i, h => by
    dsimp only [lastAccess?] at h
    cases h' : lastAccess? (fun j => addrs j.succ) a with
    | some j =>
      simp only [h', Option.some.injEq] at h
      subst h
      exact lastAccess?_inj (addrs := fun j => addrs j.succ) h'
    | none =>
      by_cases h0 : addrs 0 = a
      · simp only [h', h0, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact h0
      · simp [h', h0] at h

private lemma infORAM_run_none_prop {L N q : ℕ} {Val : Type*} [Inhabited Val] :
    ∀ (mem₀ : Fin N → Val) (st₀ : PathORAMState L N Val), ORAMInvariant none mem₀ st₀ →
      st₀.stash = [] → ∀ (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L))
      {a : Fin N}, lastAccess? (fun i => (ops i).addr) a = none →
      let res := oramRun none st₀ ops fresh
      res.finalState.posMap a = st₀.posMap a ∧
      (∀ u₀ u, inBucket st₀ a u₀ → inBucket res.finalState a u → isAncestor u₀ u = true) ∧
      (∀ k w u, onPath (res.accesses k) w = true → onPath (res.finalState.posMap a) w = true →
        inBucket res.finalState a u → isAncestor w u = true) := by
  induction q with
  | zero =>
    intro mem₀ st₀ hinv₀ _ ops fresh a _
    exact ⟨rfl,
      fun u₀ u h0 hu => by
        rw [oramInv_bucket_eq hinv₀ h0 hu]
        exact isAncestor_refl _,
      fun k => Fin.elim0 k⟩
  | succ q ih =>
    intro mem₀ st₀ hinv₀ hst₀ ops fresh a hn
    have hna : (ops 0).addr ≠ a ∧ lastAccess? (fun i => (ops i.succ).addr) a = none :=
      ⟨lastAccess?_none_ne hn 0, by
        dsimp only [lastAccess?] at hn
        cases h : lastAccess? (fun i => (ops i.succ).addr) a with
        | some _ => simp [h] at hn
        | none => rfl⟩
    set st₁ := (oramStep none st₀ (ops 0) (fresh 0)).state
    obtain ⟨_, hinv₁, hst₁_fn⟩ := oramStep_invariant_preserved hinv₀ (ops 0) (fresh 0)
    have hst₁ : st₁.stash = [] := hst₁_fn rfl
    obtain ⟨ihPos, ihAnc, ihPath⟩ :=
      ih _ st₁ hinv₁ hst₁ (fun i => ops i.succ) (fun i => fresh i.succ) hna.2
    obtain ⟨_, hb, _⟩ | ⟨u₁, hbu₁⟩ := oramInv_exists_loc hinv₁ a
    · rw [hst₁] at hb
      cases hb
    refine ⟨ihPos.trans (Function.update_of_ne hna.1.symm _ _), fun u₀ u hbu₀ hbu => ?_,
      fun k w u hwk hwa hbu => ?_⟩
    · obtain ⟨_, hsAnc, _⟩ := (infORAM_step_ancestor hinv₀ hst₀ (ops 0) (fresh 0) hbu₀ hbu₁).1 hna.1
      exact isAncestor_trans hsAnc (ihAnc u₁ u hbu₁ hbu)
    · refine Fin.cases (fun h0 => ?_) (fun k' hk => ihPath k' w u hk hwa hbu) k hwk
      obtain ⟨_, hb, _⟩ | ⟨u₀, hbu₀⟩ := oramInv_exists_loc hinv₀ a
      · rw [hst₀] at hb
        cases hb
      obtain ⟨_, _, hsPath⟩ :=
        (infORAM_step_ancestor hinv₀ hst₀ (ops 0) (fresh 0) hbu₀ hbu₁).1 hna.1
      have hwa0 : onPath (st₀.posMap a) w = true := by
        have hpm : (oramRun none st₀ ops fresh).finalState.posMap a = st₀.posMap a := by
          dsimp only [oramRun]
          rw [ihPos]
          dsimp only [st₁, oramStep]
          exact Function.update_of_ne hna.1.symm _ _
        rwa [hpm] at hwa
      exact isAncestor_trans (hsPath w h0 hwa0) (ihAnc u₁ u hbu₁ hbu)

private lemma infORAM_run_some_prop {L N q : ℕ} {Val : Type*} [Inhabited Val] :
    ∀ (mem₀ : Fin N → Val) (st₀ : PathORAMState L N Val), ORAMInvariant none mem₀ st₀ →
      st₀.stash = [] → ∀ (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L))
      {a : Fin N} {i₀ : Fin q}, lastAccess? (fun i => (ops i).addr) a = some i₀ →
      let res := oramRun none st₀ ops fresh
      ∀ j, i₀ ≤ j → ∀ w u, inBucket res.finalState a u → onPath (res.accesses j) w = true →
        onPath (res.finalState.posMap a) w = true → isAncestor w u = true := by
  induction q with
  | zero =>
    intro _ _ _ _ _ _ _ i₀
    exact Fin.elim0 i₀
  | succ q ih =>
    intro mem₀ st₀ hinv₀ hst₀ ops fresh a i₀ hi₀
    set st₁ := (oramStep none st₀ (ops 0) (fresh 0)).state
    obtain ⟨_, hinv₁, hst₁_fn⟩ := oramStep_invariant_preserved hinv₀ (ops 0) (fresh 0)
    have hst₁ : st₁.stash = [] := hst₁_fn rfl
    dsimp only [lastAccess?] at hi₀
    cases h' : lastAccess? (fun i => (ops i.succ).addr) a with
    | some j₀ =>
      simp only [h', Option.some.injEq] at hi₀
      subst hi₀
      have ih' := ih _ st₁ hinv₁ hst₁ (fun i => ops i.succ) (fun i => fresh i.succ) h'
      dsimp only
      intro j hj
      exact Fin.cases (fun h => False.elim ((Fin.lt_def.mpr (Fin.succ_pos j₀)).not_ge h))
        (fun k hk w u hbu hwj hwa => ih' k (Fin.succ_le_succ_iff.mp hk) w u hbu hwj hwa) j hj
    | none =>
      by_cases h0 : (ops 0).addr = a
      · simp only [h', h0, ↓reduceIte, Option.some.injEq] at hi₀
        subst hi₀
        obtain ⟨hnPos, hnAnc, hnPath⟩ := infORAM_run_none_prop _ st₁ hinv₁ hst₁
          (fun i => ops i.succ) (fun i => fresh i.succ) h'
        dsimp only
        intro j _ w u hbu hwj hwa
        refine Fin.cases (fun hw0 => ?_) (fun k hwk => hnPath k w u hwk hwa hbu) j hwj
        obtain ⟨_, hb, _⟩ | ⟨u₀, hbu₀⟩ := oramInv_exists_loc hinv₀ a
        · rw [hst₀] at hb
          cases hb
        obtain ⟨_, hb, _⟩ | ⟨u₁, hbu₁⟩ := oramInv_exists_loc hinv₁ a
        · rw [hst₁] at hb
          cases hb
        have hs := (infORAM_step_ancestor hinv₀ hst₀ (ops 0) (fresh 0) hbu₀ hbu₁).2 h0
        have hpm : (oramRun none st₀ ops fresh).finalState.posMap a = fresh 0 := by
          dsimp only [oramRun]
          rw [hnPos]
          dsimp only [st₁, oramStep]
          rw [h0, Function.update_self]
        rw [hpm] at hwa
        exact isAncestor_trans (hs.2 w hw0 hwa) (hnAnc u₁ u hbu₁ hbu)
      · simp [h', h0] at hi₀

private def loadInd {L N q : ℕ} (T : RootSubtree L) (addrs : Fin q → Fin N)
    (ps : Fin q → Fin (2 ^ L)) (pm : Fin N → Fin (2 ^ L)) (a : Fin N) : ℕ :=
  if pm a ∈ subtreeLeaves T ∨ (∃ i₀, lastAccess? addrs a = some i₀ ∧ ∃ w ∈ outerBoundary T,
      onPath (pm a) w = true ∧ ∀ j, i₀ ≤ j → onPath (ps j) w = false) then 1 else 0

private lemma infRun_stash_nil {L N : ℕ} {Val : Type*} [Inhabited Val] :
    ∀ {q : ℕ} {mem₀ : Fin N → Val} {st₀ : PathORAMState L N Val}, ORAMInvariant none mem₀ st₀ →
      st₀.stash = [] → ∀ (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)),
      (oramRun none st₀ ops fresh).finalState.stash = []
  | 0, _, _, _, hst, _, _ => hst
  | _ + 1, _, _, hinv, _, ops, fresh =>
    let ⟨_, _, hnil⟩ := oramRun_correct hinv ops fresh
    hnil (Nat.succ_pos _) rfl

private lemma subtreeLoad_le_sum_loadInd {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (T : RootSubtree L) (mem₀ : Fin N → Val) (pm₀ : Fin N → Fin (2 ^ L))
    (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)) :
    let res := oramRun none (initInfState pm₀ mem₀) ops fresh
    subtreeLoad T res.finalState ≤
      ∑ a : Fin N, loadInd T (fun i => (ops i).addr) res.accesses res.finalState.posMap a := by
  set st₀ := initInfState pm₀ mem₀
  set res := oramRun none st₀ ops fresh
  have hinv₀ : ORAMInvariant none mem₀ st₀ := initInfState_invariant pm₀ mem₀
  obtain ⟨_, hinvF, _⟩ := oramRun_correct hinv₀ ops fresh
  have hst : res.finalState.stash = [] := infRun_stash_nil hinv₀ rfl ops fresh
  have hleaf₀ : ∀ a u, inBucket st₀ a u → u = leafNode L (st₀.posMap a) := fun a u hu => by
    have htr : (st₀.tree (leafNode L (st₀.posMap a))).countP (fun b => b.addr == a) = 1 := by
      simp only [st₀, initInfState, leafNode, ↓reduceDIte, Fin.eta]
      rw [countP_filterMap_leaf pm₀ mem₀ (pm₀ a) a (List.finRange N) (List.nodup_finRange N)]
      simp [List.mem_finRange]
    have htr_pos : 0 < (st₀.tree (leafNode L (st₀.posMap a))).countP (fun b => b.addr == a) := by
      rw [htr]
      omega
    obtain ⟨b, hb, hba⟩ := (countP_pos_iff_exists _ _).mp htr_pos
    exact oramInv_bucket_eq hinv₀ hu ⟨b, hb, by simpa using hba⟩
  dsimp only [subtreeLoad]
  simp_rw [length_eq_sum_countP]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  obtain ⟨_, hb, _⟩ | ⟨u, hbu⟩ := oramInv_exists_loc hinvF a
  · rw [hst] at hb
    cases hb
  by_cases huT : u ∈ T.nodes
  · have hle1 : (∑ v ∈ T.nodes, (res.finalState.tree v).countP (fun b => b.addr == a)) ≤ 1 := by
      have hu1 := Finset.sum_le_univ_sum_of_nonneg (f := fun v : PathNode L =>
        (res.finalState.tree v).countP (fun b => b.addr == a)) (fun _ => Nat.zero_le _)
        (s := T.nodes)
      have ha1 : (∑ v : PathNode L, (res.finalState.tree v).countP (fun b => b.addr == a)) ≤ 1 := by
        have h := hinvF.count_eq_one a
        dsimp only [res] at *
        omega
      omega
    suffices h1 : loadInd T (fun i => (ops i).addr) res.accesses res.finalState.posMap a = 1 by
      omega
    dsimp only [loadInd]
    refine ite_eq_left_iff.mpr fun hnot => False.elim ?_
    have hnl : res.finalState.posMap a ∉ subtreeLeaves T := fun hm => hnot (Or.inl hm)
    obtain ⟨w, hwO, hwy⟩ := exists_outerBoundary_of_notMem T hnl
    cases hl : lastAccess? (fun i => (ops i).addr) a with
    | none =>
      obtain ⟨hnPos, hnAnc, _⟩ := infORAM_run_none_prop mem₀ st₀ hinv₀ rfl ops fresh hl
      obtain ⟨_, hb, _⟩ | ⟨u₀, hbu₀⟩ := oramInv_exists_loc hinv₀ a
      · have h0 : st₀.stash = [] := rfl
        rw [h0] at hb
        cases hb
      have hlev₀ : u₀.level.val = L := by
        rw [hleaf₀ a u₀ hbu₀]
        simp [leafNode]
      have heq := isAncestor_leaf_eq hlev₀ (hnAnc u₀ u hbu₀ hbu)
      rw [hleaf₀ a u₀ hbu₀, ← hnPos] at heq
      subst heq
      exact hnl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huT⟩)
    | some i₀ =>
      have hne : ¬ ∀ j, i₀ ≤ j → onPath (res.accesses j) w = false := fun hall =>
        hnot (Or.inr ⟨i₀, hl, w, hwO, hwy, hall⟩)
      push Not at hne
      obtain ⟨j, hj, hwt⟩ := hne
      have hwT : w ∈ T.nodes := T.mem_of_isAncestor (infORAM_run_some_prop mem₀ st₀ hinv₀ rfl
        ops fresh hl j hj w u hbu (Bool.eq_true_of_not_eq_false hwt) hwy) huT
      obtain ⟨_, hnotT, _, _⟩ := Finset.mem_filter.mp hwO
      exact hnotT hwT
  · have hz : (∑ v ∈ T.nodes, (res.finalState.tree v).countP (fun b => b.addr == a)) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        by_contra hnz
        obtain ⟨b, hb, hba⟩ := (countP_pos_iff_exists _ _).mp (Nat.pos_of_ne_zero hnz)
        exact huT (oramInv_bucket_eq hinvF hbu ⟨b, hb, by simpa using hba⟩ ▸ hv)
    rw [hz]
    exact Nat.zero_le _

/-! ### Coupon-Collector Recursion over Outer-Boundary Suffix Avoidance -/

private lemma F_le_one {L : ℕ} (S : Finset (PathNode L)) (p : PathNode L → ℝ)
    (hp : ∀ w, 0 ≤ p w) {α : ℝ} (hα : 0 ≤ α) :
    (1 - α) * (∑ w₀ ∈ S, p w₀ * ∏ w ∈ S.erase w₀, (1 + α * p w)) +
      (1 - ∑ w₀ ∈ S, p w₀) * ∏ w ∈ S, (1 + α * p w) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert z S hz ih =>
    set P := ∏ w ∈ S, (1 + α * p w)
    set A := ∑ w₀ ∈ S, p w₀ * ∏ w ∈ S.erase w₀, (1 + α * p w)
    set B := ∑ w₀ ∈ S, p w₀
    have hP1 : 1 ≤ P := by
      clear hz ih
      dsimp only [P]
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ihS =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (by linarith [hp a, mul_nonneg hα (hp a)]) ihS
    have hA_ins : ∑ w₀ ∈ insert z S, p w₀ * ∏ w ∈ (insert z S).erase w₀, (1 + α * p w) =
        p z * P + (1 + α * p z) * A := by
      rw [Finset.sum_insert hz, Finset.erase_insert hz, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
      rw [Finset.erase_insert_of_ne (fun (h : z = w₀) => hz (h ▸ hw₀)),
        Finset.prod_insert fun hm => hz (Finset.mem_of_mem_erase hm)]
      ring
    rw [Finset.prod_insert hz, hA_ins, Finset.sum_insert hz, show
      (1 - α) * (p z * P + (1 + α * p z) * A) + (1 - (p z + B)) * ((1 + α * p z) * P) =
      (1 + α * p z) * ((1 - α) * A + (1 - B) * P) - α * p z * (1 + p z) * P by ring]
    have h1 : 0 ≤ 1 + α * p z := by linarith [hp z, mul_nonneg hα (hp z)]
    have h2 : (1 + α * p z) * ((1 - α) * A + (1 - B) * P) ≤ 1 + α * p z := by nlinarith [ih]
    have h3 : α * p z ≤ α * p z * (1 + p z) * P := by
      have hmul : 1 ≤ (1 + p z) * P := by nlinarith [hp z]
      nlinarith [mul_nonneg hα (hp z)]
    linarith

private def suffixAvoidCount {L q : ℕ} (w : PathNode L) (ps : Fin q → Fin (2 ^ L)) : ℕ :=
  (Finset.univ.filter fun i : Fin q => ∀ j : Fin q, i ≤ j → onPath (ps j) w = false).card

private def snocEquiv (α : Type*) (q : ℕ) : (Fin (q + 1) → α) ≃ (Fin q → α) × α where
  toFun ps := (Fin.init ps, ps (Fin.last q))
  invFun p := Fin.snoc (α := fun _ => α) p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p := Prod.ext (funext fun i => by simp [Fin.init, Fin.snoc]) (by simp [Fin.snoc])

private lemma suffixAvoidCount_snoc {L q : ℕ} (w : PathNode L) (ps : Fin q → Fin (2 ^ L))
    (y : Fin (2 ^ L)) :
    suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps y) =
      if onPath y w then 0 else suffixAvoidCount w ps + 1 := by
  dsimp only [suffixAvoidCount]
  by_cases hy : onPath y w = true
  · simp only [hy, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hlast := hi (Fin.last q) (Fin.le_last i)
    rw [Fin.snoc_last, hy] at hlast
    cases hlast
  · have hyf : onPath y w = false := Bool.eq_false_iff.mpr hy
    simp only [hy, Bool.false_eq_true, ↓reduceIte, Finset.card_filter, Fin.sum_univ_castSucc]
    have hlast : (if ∀ j, Fin.last q ≤ j →
        onPath (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps y j) w = false then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr fun hc => False.elim <| hc fun j hj => by
        have heq : j = Fin.last q := le_antisymm (Fin.le_last j) hj
        subst heq
        simpa using hyf
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply propext
    exact ⟨fun h j hj => by simpa using h j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hj),
      fun h j hj => Fin.lastCases (fun _ => by simpa using hyf) (fun j' hj' => by
        simpa using h j' (Fin.castSucc_le_castSucc_iff.mp hj')) j hj⟩

private lemma card_leaves_onPath_real {L : ℕ} (w : PathNode L) :
    ((Finset.univ.filter fun y : Fin (2 ^ L) => onPath y w = true).card : ℝ) * (2 ^ L : ℝ)⁻¹ =
      (2 ^ w.level.val : ℝ)⁻¹ := by
  rw [card_leaves_onPath w]
  push_cast
  have hpow : (2 : ℝ) ^ w.level.val * (2 : ℝ) ^ (L - w.level.val) = (2 : ℝ) ^ L := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp w.level.isLt)]
  rw [← hpow, mul_inv, mul_comm ((2 : ℝ) ^ w.level.val)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

private lemma suffixAvoid_sum_fibers {L q : ℕ} (T : RootSubtree L) {S : Finset (PathNode L)}
    (hS : S ⊆ outerBoundary T) (α : ℝ) :
    let p : PathNode L → ℝ := fun w => (2 ^ w.level.val : ℝ)⁻¹
    let g : (Fin q → Fin (2 ^ L)) → Finset (PathNode L) → ℝ := fun ps R =>
      ∏ w ∈ R, (1 + α * p w) ^ suffixAvoidCount w ps
    let A : PathNode L → Finset (Fin (2 ^ L)) :=
      fun w => Finset.univ.filter fun y => onPath y w = true
    let B : Finset (Fin (2 ^ L)) := Finset.univ.filter fun y => ∀ w ∈ S, onPath y w = false
    (∑ ps : Fin (q + 1) → Fin (2 ^ L),
        ∏ w ∈ S, (1 + α * p w) ^ suffixAvoidCount w ps) =
      (∑ w₀ ∈ S, ((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
          ∑ ps', g ps' (S.erase w₀)) +
        (B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) * ∑ ps', g ps' S ∧
    (B.card : ℝ) * (2 ^ L : ℝ)⁻¹ = 1 - ∑ w₀ ∈ S, p w₀ := by
  intro p g A B
  have hdisjA : (S : Set (PathNode L)).PairwiseDisjoint A := fun w₁ hw₁ w₂ hw₂ hne =>
    Finset.disjoint_left.mpr fun y hy1 hy2 =>
      hne (outerBoundary_antichain (hS hw₁) (hS hw₂)
        (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2)
  have hdisjAB : Disjoint (S.biUnion A) B := Finset.disjoint_left.mpr fun y hy1 hy2 => by
    obtain ⟨w, hwS, hyw⟩ := Finset.mem_biUnion.mp hy1
    simp only [A, Finset.mem_filter] at hyw
    rw [(Finset.mem_filter.mp hy2).2 w hwS] at hyw
    exact Bool.false_ne_true hyw.2
  have huniv : Finset.univ = S.biUnion A ∪ B := Finset.ext fun y => by
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, A, B, Finset.mem_filter,
      true_and, true_iff]
    by_cases h : ∃ w ∈ S, onPath y w = true
    · exact Or.inl h
    · push Not at h
      exact Or.inr fun w hw => Bool.eq_false_iff.mpr (h w hw)
  have hsum_A : ∀ w₀ ∈ S, ∑ y ∈ A w₀, ∑ ps', ∏ w ∈ S, (1 + α * p w) ^
        suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y) =
      ((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) * ∑ ps', g ps' (S.erase w₀) :=
    fun w₀ hw₀ => by
      have hinner : ∀ y ∈ A w₀, ∀ ps', (∏ w ∈ S, (1 + α * p w) ^
            suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y)) =
          (∏ w ∈ S.erase w₀, (1 + α * p w)) * g ps' (S.erase w₀) := fun y hy ps' => by
        have hy0 : onPath y w₀ = true := (Finset.mem_filter.mp hy).2
        rw [← Finset.mul_prod_erase _ _ hw₀, suffixAvoidCount_snoc, hy0]
        simp only [↓reduceIte, pow_zero, one_mul, g, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun w hw => ?_
        have hyf : onPath y w = false := Bool.eq_false_iff.mpr fun hc =>
          (Finset.mem_erase.mp hw).1
            (outerBoundary_antichain (hS (Finset.mem_of_mem_erase hw)) (hS hw₀) hc hy0)
        simp only [suffixAvoidCount_snoc, hyf, Bool.false_eq_true, ↓reduceIte, pow_succ']
      rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun ps' _ => hinner y hy ps',
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
  have hsum_B : ∑ y ∈ B, ∑ ps' : Fin q → Fin (2 ^ L), ∏ w ∈ S, (1 + α * p w) ^
        suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y) =
      (B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) * ∑ ps', g ps' S := by
    have hinner : ∀ y ∈ B, ∀ (ps' : Fin q → Fin (2 ^ L)), (∏ w ∈ S, (1 + α * p w) ^
          suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y)) =
        (∏ w ∈ S, (1 + α * p w)) * g ps' S := fun y hy ps' => by
      dsimp only [g]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w hw => ?_
      simp only [suffixAvoidCount_snoc, (Finset.mem_filter.mp hy).2 w hw,
        Bool.false_eq_true, ↓reduceIte, pow_succ']
    rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun ps' _ => hinner y hy ps',
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  refine ⟨?_, ?_⟩
  · rw [← Equiv.sum_comp (snocEquiv (Fin (2 ^ L)) q).symm, Fintype.sum_prod_type, Finset.sum_comm]
    change ∑ y : Fin (2 ^ L), ∑ ps' : Fin q → Fin (2 ^ L),
      ∏ w ∈ S, (1 + α * p w) ^ suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y) = _
    rw [huniv, Finset.sum_union hdisjAB, Finset.sum_biUnion hdisjA,
      Finset.sum_congr rfl fun w₀ hw₀ => hsum_A w₀ hw₀, hsum_B]
  · have hcnt : (∑ w₀ ∈ S, (A w₀).card) + B.card = 2 ^ L := by
      rw [← Finset.card_biUnion hdisjA, ← Finset.card_union_of_disjoint hdisjAB, ← huniv]
      simp
    have hreal : (B.card : ℝ) = (2 ^ L : ℝ) - ∑ w₀ ∈ S, ((A w₀).card : ℝ) := by
      cast_linarith [hcnt]
    rw [hreal, sub_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun w _ => card_leaves_onPath_real w]
    simp [p, show (2 ^ L : ℝ) ≠ 0 by positivity]

private lemma avg_prod_suffixAvoidCount_le {L : ℕ} (T : RootSubtree L) {S : Finset (PathNode L)}
    (hS : S ⊆ outerBoundary T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ q : ℕ, ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps : Fin q → Fin (2 ^ L),
        ∏ w ∈ S, (1 + α * (2 ^ w.level.val : ℝ)⁻¹) ^ suffixAvoidCount w ps ≤
      (1 - α) ^ (-(S.card : ℤ))
  | 0 => by
    simp only [pow_zero, inv_one, one_mul]
    rw [Finset.sum_eq_single Fin.elim0 (fun x _ hx => absurd (Subsingleton.elim x Fin.elim0) hx)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.prod_eq_one fun w _ => by simp [suffixAvoidCount], ← zpow_zero (1 - α)]
    exact zpow_le_zpow_right_of_le_one₀ (by linarith) (by linarith) (by omega)
  | q + 1 => by
    let p : PathNode L → ℝ := fun w => (2 ^ w.level.val : ℝ)⁻¹
    let g : (Fin q → Fin (2 ^ L)) → Finset (PathNode L) → ℝ := fun ps R =>
      ∏ w ∈ R, (1 + α * p w) ^ suffixAvoidCount w ps
    let A : PathNode L → Finset (Fin (2 ^ L)) :=
      fun w => Finset.univ.filter fun y => onPath y w = true
    let B : Finset (Fin (2 ^ L)) := Finset.univ.filter fun y => ∀ w ∈ S, onPath y w = false
    have hp_nn : ∀ w, 0 ≤ p w := fun w => inv_nonneg.mpr (by positivity)
    have hP_nn : ∀ R : Finset (PathNode L), 0 ≤ ∏ w ∈ R, (1 + α * p w) := fun R =>
      Finset.prod_nonneg fun w _ => add_nonneg zero_le_one (mul_nonneg hα0 (hp_nn w))
    obtain ⟨hsplit, hB_card⟩ := suffixAvoid_sum_fibers (q := q) T hS α
    have hih_er : ∀ w₀ ∈ S, ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' (S.erase w₀) ≤
        (1 - α) * (1 - α) ^ (-(S.card : ℤ)) := fun w₀ hw₀ => by
      have hle := avg_prod_suffixAvoidCount_le T (S := S.erase w₀)
        ((Finset.erase_subset _ _).trans hS) hα0 hα1 q
      have hcard : -((S.erase w₀).card : ℤ) = 1 + (-(S.card : ℤ)) := by
        rw [Finset.card_erase_of_mem hw₀]
        have := Finset.card_pos.mpr ⟨w₀, hw₀⟩
        omega
      rw [hcard, zpow_add₀ (by linarith : (1 - α) ≠ 0), zpow_one] at hle
      simpa [g, p] using hle
    have hih_S : ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' S ≤ (1 - α) ^ (-(S.card : ℤ)) :=
      avg_prod_suffixAvoidCount_le T hS hα0 hα1 q
    have hterm1 : (2 ^ L : ℝ)⁻¹ * ∑ w₀ ∈ S, ((A w₀).card : ℝ) *
          (∏ w ∈ S.erase w₀, (1 + α * p w)) * (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' (S.erase w₀)) ≤
        (1 - α) ^ (-(S.card : ℤ)) *
          ((1 - α) * ∑ w₀ ∈ S, p w₀ * ∏ w ∈ S.erase w₀, (1 + α * p w)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun w₀ hw₀ => ?_
      have h1 : (2 ^ L : ℝ)⁻¹ * (((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
            (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' (S.erase w₀))) ≤
          (2 ^ L : ℝ)⁻¹ * (((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
            ((1 - α) * (1 - α) ^ (-(S.card : ℤ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hih_er w₀ hw₀)
          (mul_nonneg (Nat.cast_nonneg _) (hP_nn _))) (by positivity)
      calc _ ≤ (2 ^ L : ℝ)⁻¹ * (((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
            ((1 - α) * (1 - α) ^ (-(S.card : ℤ)))) := h1
        _ = ((A w₀).card : ℝ) * (2 ^ L : ℝ)⁻¹ * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
            ((1 - α) * (1 - α) ^ (-(S.card : ℤ))) := by ring
        _ = _ := by
          rw [card_leaves_onPath_real w₀]
          ring
    have hterm2 : (2 ^ L : ℝ)⁻¹ * ((B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) *
          (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' S)) ≤
        (1 - α) ^ (-(S.card : ℤ)) * ((1 - ∑ w₀ ∈ S, p w₀) * ∏ w ∈ S, (1 + α * p w)) := by
      have h1 : (2 ^ L : ℝ)⁻¹ * ((B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) *
            (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' S)) ≤
          (2 ^ L : ℝ)⁻¹ * ((B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) *
            (1 - α) ^ (-(S.card : ℤ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hih_S
          (mul_nonneg (Nat.cast_nonneg _) (hP_nn _))) (by positivity)
      calc _ ≤ (2 ^ L : ℝ)⁻¹ * ((B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) *
            (1 - α) ^ (-(S.card : ℤ))) := h1
        _ = (B.card : ℝ) * (2 ^ L : ℝ)⁻¹ * (∏ w ∈ S, (1 + α * p w)) *
            (1 - α) ^ (-(S.card : ℤ)) := by ring
        _ = _ := by
          rw [hB_card]
          ring
    rw [hsplit, pow_succ, mul_inv]
    calc ((2 ^ L : ℝ) ^ q)⁻¹ * (2 ^ L : ℝ)⁻¹ *
          ((∑ w₀ ∈ S, ((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
              ∑ ps', g ps' (S.erase w₀)) +
            (B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) * ∑ ps', g ps' S)
        = (2 ^ L : ℝ)⁻¹ * ∑ w₀ ∈ S, ((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
            (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' (S.erase w₀)) +
          (2 ^ L : ℝ)⁻¹ * ((B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) *
            (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' S)) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          · ring
      _ ≤ (1 - α) ^ (-(S.card : ℤ)) *
            ((1 - α) * ∑ w₀ ∈ S, p w₀ * ∏ w ∈ S.erase w₀, (1 + α * p w) +
              (1 - ∑ w₀ ∈ S, p w₀) * ∏ w ∈ S, (1 + α * p w)) := by linarith
      _ ≤ (1 - α) ^ (-(S.card : ℤ)) * 1 := mul_le_mul_of_nonneg_left (F_le_one S p hp_nn hα0)
            (zpow_nonneg (by linarith) _)
      _ = _ := mul_one _

/-! ### Conditional and Unconditional MGF Bounds (Lemma 5) -/

private lemma prod_one_add_le {ι : Type*} (W : Finset ι) {α x : ℝ}
    (hα : 0 ≤ α) (hx : 0 ≤ x) (y : ι → ℝ) (hy : ∀ w, 0 ≤ y w) :
    1 + α * (x + ∑ w ∈ W, y w) ≤ (1 + α * x) * ∏ w ∈ W, (1 + α * y w) := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | insert z W hz ih =>
    rw [Finset.sum_insert hz, Finset.prod_insert hz]
    have h1 : 1 ≤ (1 + α * x) * ∏ w ∈ W, (1 + α * y w) := le_trans
      (by linarith [mul_nonneg hα (add_nonneg hx (Finset.sum_nonneg (s := W) fun w _ => hy w))]) ih
    nlinarith [mul_nonneg hα (hy z)]

/-- The extended-real MGF expectation of `subtreeLoad T` under infinite-bucket Path ORAM is
finite. -/
theorem infORAM_mgf_ne_top {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) (T : RootSubtree L) (lam : ℝ) :
    (∑' st, (((uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
      (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
        (oramRun none (initInfState pm₀ mem₀) ops fresh).finalState) st) *
      ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ)))) ≠ ⊤ := by
  rw [tsum_bind_mul]
  simp_rw [tsum_map_mul, tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ENNReal.ofReal_ne_top)

private lemma mgf_single_addr_factor_le {L : ℕ} (T : RootSubtree L) (Wa : Finset (PathNode L))
    {α : ℝ} (hα0 : 0 ≤ α) :
    ((2 ^ L : ℝ)⁻¹ * ∑ y : Fin (2 ^ L), (1 + α *
      (if y ∈ subtreeLeaves T ∨ (∃ w ∈ Wa, onPath y w = true) then (1 : ℝ) else 0))) ≤
    (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) *
      ∏ w ∈ Wa, (1 + α * (2 ^ w.level.val : ℝ)⁻¹) := by
  have hsub_ind : ∑ y : Fin (2 ^ L), (if y ∈ subtreeLeaves T ∨
        (∃ w ∈ Wa, onPath y w = true) then (1 : ℝ) else 0) ≤
      (subtreeLeaves T).card + ∑ w ∈ Wa, (2 ^ (L - w.level.val) : ℝ) := by
    have hpt : ∀ y : Fin (2 ^ L), (if y ∈ subtreeLeaves T ∨
          (∃ w ∈ Wa, onPath y w = true) then (1 : ℝ) else 0) ≤
        (if y ∈ subtreeLeaves T then (1 : ℝ) else 0) +
          ∑ w ∈ Wa, (if onPath y w = true then (1 : ℝ) else 0) := fun y => by
      by_cases hL : y ∈ subtreeLeaves T
      · simp [hL]
      · by_cases hW : ∃ w ∈ Wa, onPath y w = true
        · obtain ⟨w₀, hw₀, hy₀⟩ := hW
          have h1 : (1 : ℝ) ≤ ∑ w ∈ Wa, if onPath y w = true then 1 else 0 := by
            simpa [hy₀] using Finset.single_le_sum
              (f := fun w => if onPath y w = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hw₀
          have hW' : ∃ w ∈ Wa, onPath y w = true := ⟨w₀, hw₀, hy₀⟩
          simpa [hL, hW'] using h1
        · simp [hL, hW]
    refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_boole, card_leaves_onPath, Finset.filter_mem_eq_inter, Finset.univ_inter]
    push_cast
    rfl
  have h2L : (∑ _y : Fin (2 ^ L), (1 : ℝ)) = 2 ^ L := by simp
  calc (2 ^ L : ℝ)⁻¹ * ∑ y : Fin (2 ^ L), (1 + α *
        (if y ∈ subtreeLeaves T ∨ (∃ w ∈ Wa, onPath y w = true) then (1 : ℝ) else 0))
      = 1 + α * ((2 ^ L : ℝ)⁻¹ * ∑ y : Fin (2 ^ L),
          (if y ∈ subtreeLeaves T ∨ (∃ w ∈ Wa, onPath y w = true) then (1 : ℝ) else 0)) := by
        rw [Finset.sum_add_distrib, h2L, ← Finset.mul_sum, mul_add]
        field_simp [show (2 ^ L : ℝ) ≠ 0 by positivity]
    _ ≤ 1 + α * (((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹ +
          ∑ w ∈ Wa, (2 ^ w.level.val : ℝ)⁻¹) := by
        gcongr
        refine (mul_le_mul_of_nonneg_left hsub_ind (by positivity)).trans ?_
        rw [mul_add, Finset.mul_sum]
        refine add_le_add (le_of_eq (by ring)) (Finset.sum_le_sum fun w _ => le_of_eq ?_)
        have hpow : (2 ^ w.level.val : ℝ) * (2 ^ (L - w.level.val) : ℝ) = (2 ^ L : ℝ) := by
          norm_cast
          rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp w.level.isLt)]
        have h20 : (2 ^ L : ℝ) ≠ 0 := by positivity
        have hw0 : (2 ^ w.level.val : ℝ) ≠ 0 := by positivity
        field_simp
        linarith [hpow]
    _ ≤ (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) *
          ∏ w ∈ Wa, (1 + α * (2 ^ w.level.val : ℝ)⁻¹) := by
        simpa [mul_assoc] using prod_one_add_le Wa hα0 (by positivity)
          (fun w => (2 ^ w.level.val : ℝ)⁻¹) (fun _ => by positivity)

private lemma mgf_boundary_swap_le {L N q : ℕ} (T : RootSubtree L) (addrs : Fin q → Fin N)
    (ps : Fin q → Fin (2 ^ L)) {α : ℝ} (hα0 : 0 ≤ α) :
    let W : Fin N → Finset (PathNode L) := fun a =>
      match lastAccess? addrs a with
      | some i₀ => (outerBoundary T).filter fun w => ∀ j, i₀ ≤ j → onPath (ps j) w = false
      | none => ∅
    ∏ a : Fin N, ∏ w ∈ W a, (1 + α * (2 ^ w.level.val : ℝ)⁻¹) ≤
      ∏ w ∈ outerBoundary T, (1 + α * (2 ^ w.level.val : ℝ)⁻¹) ^ suffixAvoidCount w ps := by
  intro W
  have hsubW : ∀ a, W a ⊆ outerBoundary T := fun a => by
    cases h : lastAccess? addrs a with
    | none => simp [W, h]
    | some _ =>
      simp only [W, h]
      exact Finset.filter_subset _ _
  have hrewrite : ∀ a, ∏ w ∈ W a, (1 + α * (2 ^ w.level.val : ℝ)⁻¹) =
      ∏ w ∈ outerBoundary T, if w ∈ W a then 1 + α * (2 ^ w.level.val : ℝ)⁻¹ else 1 := fun a => by
    rw [← Finset.prod_filter]
    congr 1
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun hw => ⟨hsubW a hw, hw⟩, fun h => h.2⟩
  simp_rw [hrewrite]
  rw [Finset.prod_comm]
  gcongr with w _
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  refine pow_le_pow_right₀
    (by linarith [show (0 : ℝ) ≤ α * (2 ^ w.level.val : ℝ)⁻¹ by positivity]) ?_
  dsimp only [suffixAvoidCount]
  have hinj : ∀ a ∈ Finset.univ.filter (fun a => w ∈ W a),
      ∃ i₀, lastAccess? addrs a = some i₀ ∧ ∀ j, i₀ ≤ j → onPath (ps j) w = false := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    cases hl : lastAccess? addrs a with
    | none => simp [W, hl] at ha
    | some i₀ =>
      simp only [W, hl, Finset.mem_filter] at ha
      exact ⟨i₀, rfl, ha.2⟩
  by_cases hq : q = 0
  · subst hq
    simp [W, lastAccess?]
  · have : NeZero q := ⟨hq⟩
    refine Finset.card_le_card_of_injOn (fun a => (lastAccess? addrs a).getD 0) ?_ ?_
    · intro a ha
      obtain ⟨i₀, hl, hall⟩ := hinj a ha
      dsimp only
      rw [hl, Option.getD_some]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      obtain ⟨i₁, hl₁, _⟩ := hinj a₁ ha₁
      obtain ⟨i₂, hl₂, _⟩ := hinj a₂ ha₂
      rw [hl₁, hl₂, Option.getD_some, Option.getD_some] at heq
      rw [← lastAccess?_inj hl₁, ← lastAccess?_inj hl₂, heq]

private lemma infORAM_mgf_cond_le {L N q : ℕ} (hN : N ≤ 2 ^ L) (T : RootSubtree L)
    (addrs : Fin q → Fin N) (ps : Fin q → Fin (2 ^ L)) {lam : ℝ} (hlam0 : 0 ≤ lam) :
    let α := Real.exp lam - 1
    ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm : Fin N → Fin (2 ^ L),
        ∏ a : Fin N, Real.exp (lam * (loadInd T addrs ps pm a : ℝ)) ≤
      Real.exp (α * (subtreeLeaves T).card) *
        ∏ w ∈ outerBoundary T, (1 + α * (2 ^ w.level.val : ℝ)⁻¹) ^ suffixAvoidCount w ps := by
  intro α
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Real.one_le_exp hlam0)
  let W : Fin N → Finset (PathNode L) := fun a =>
    match lastAccess? addrs a with
    | some i₀ => (outerBoundary T).filter fun w => ∀ j, i₀ ≤ j → onPath (ps j) w = false
    | none => ∅
  have hprod_sum : ∑ pm : Fin N → Fin (2 ^ L),
        ∏ a : Fin N, Real.exp (lam * (loadInd T addrs ps pm a : ℝ)) =
      ∏ a : Fin N, ∑ y : Fin (2 ^ L), (1 + α *
        (if y ∈ subtreeLeaves T ∨ (∃ w ∈ W a, onPath y w = true) then (1 : ℝ) else 0)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun pm _ => Finset.prod_congr rfl fun a _ => ?_
    have heqv : (∃ i₀, lastAccess? addrs a = some i₀ ∧ ∃ w ∈ outerBoundary T,
        onPath (pm a) w = true ∧ ∀ j, i₀ ≤ j → onPath (ps j) w = false) ↔
        ∃ w ∈ W a, onPath (pm a) w = true := by
      cases h : lastAccess? addrs a with
      | none => simp [W, h]
      | some i₀ =>
        simp only [W, h, Finset.mem_filter, Option.some.injEq, exists_eq_left']
        exact ⟨fun ⟨w, hw, hy, ha⟩ => ⟨w, ⟨hw, ha⟩, hy⟩, fun ⟨w, ⟨hw, ha⟩, hy⟩ => ⟨w, hw, hy, ha⟩⟩
    dsimp only [loadInd]
    simp_rw [heqv]
    split_ifs <;> simp [α]
  have hprod_avg : ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm,
        ∏ a, Real.exp (lam * (loadInd T addrs ps pm a : ℝ)) ≤
      (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) ^ N *
        ∏ a : Fin N, ∏ w ∈ W a, (1 + α * (2 ^ w.level.val : ℝ)⁻¹) := by
    have hinv : ((2 ^ L : ℝ) ^ N)⁻¹ = ∏ _ : Fin N, (2 ^ L : ℝ)⁻¹ := by simp
    rw [hprod_sum, hinv, ← Finset.prod_mul_distrib]
    calc ∏ a : Fin N, (2 ^ L : ℝ)⁻¹ * ∑ y : Fin (2 ^ L),
          (1 + α * (if y ∈ subtreeLeaves T ∨ (∃ w ∈ W a, onPath y w = true) then (1 : ℝ) else 0))
        ≤ ∏ a : Fin N, ((1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) *
            ∏ w ∈ W a, (1 + α * (2 ^ w.level.val : ℝ)⁻¹)) := by
          gcongr 1 with a _
          exact mgf_single_addr_factor_le T (W a) hα0
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hleaf_le : (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) ^ N ≤
      Real.exp (α * (subtreeLeaves T).card) := by
    have hadd := Real.add_one_le_exp (α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹)
    have h1 : (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) ^ N ≤
        (Real.exp (α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹)) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [hadd]) N
    rw [← Real.exp_natCast_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hN' : (N : ℝ) ≤ (2 ^ L : ℝ) := by exact_mod_cast hN
    have h2pos : (0 : ℝ) < 2 ^ L := by positivity
    calc (N : ℝ) * (α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹)
        = α * (subtreeLeaves T).card * ((N : ℝ) / (2 ^ L : ℝ)) := by ring
      _ ≤ α * (subtreeLeaves T).card * 1 := by
          gcongr
          exact (div_le_one h2pos).mpr hN'
      _ = α * (subtreeLeaves T).card := mul_one _
  exact hprod_avg.trans (mul_le_mul hleaf_le (mgf_boundary_swap_le T addrs ps hα0)
    (by positivity) (by positivity))

private lemma infORAM_mgf_toReal_eq {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) (T : RootSubtree L) (lam : ℝ) :
    ((∑' st, (((uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
        (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
          (oramRun none (initInfState pm₀ mem₀) ops fresh).finalState) st) *
        ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ)))).toReal) =
      (((2 ^ L : ℝ) ^ N)⁻¹ * ((2 ^ L : ℝ) ^ q)⁻¹) * ∑ pm₀ : Fin N → Fin (2 ^ L),
        ∑ fresh : Fin q → Fin (2 ^ L), Real.exp (lam * (subtreeLoad T
          (oramRun none (initInfState pm₀ mem₀) ops fresh).finalState : ℝ)) := by
  have hcard_pm : (Fintype.card (Fin N → Fin (2 ^ L)) : ℝ) = (2 ^ L : ℝ) ^ N := by
    simp [Fintype.card_fin]
  have hcard_fr : (Fintype.card (Fin q → Fin (2 ^ L)) : ℝ) = (2 ^ L : ℝ) ^ q := by
    simp [Fintype.card_fin]
  rw [tsum_bind_mul]
  simp_rw [tsum_map_mul, tsum_fintype, uniformOfFintype_apply]
  ennreal_to_real
  simp only [hcard_pm, hcard_fr, ← Finset.mul_sum, mul_assoc]

private lemma infORAM_mgf_law_rewrite {L N q : ℕ} (addrs : Fin q → Fin N)
    (T : RootSubtree L) (lam : ℝ) :
    (((2 ^ L : ℝ) ^ N)⁻¹ * ((2 ^ L : ℝ) ^ q)⁻¹) *
        ∑ pm₀ : Fin N → Fin (2 ^ L), ∑ fresh : Fin q → Fin (2 ^ L),
          ∏ a : Fin N, Real.exp (lam * (loadInd T addrs
            (posMapTrace addrs pm₀ fresh).accesses
            (posMapTrace addrs pm₀ fresh).finalPosMap a : ℝ)) =
      ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps : Fin q → Fin (2 ^ L),
        ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm : Fin N → Fin (2 ^ L),
          ∏ a : Fin N, Real.exp (lam * (loadInd T addrs ps pm a : ℝ)) := by
  have hcard_pm : (Fintype.card (Fin N → Fin (2 ^ L)) : ℝ) = (2 ^ L : ℝ) ^ N := by
    simp [Fintype.card_fin]
  have hcard_fr : (Fintype.card (Fin q → Fin (2 ^ L)) : ℝ) = (2 ^ L : ℝ) ^ q := by
    simp [Fintype.card_fin]
  let _ : Fintype (PosMapTraceResult L N q) :=
    Fintype.ofEquiv ((Fin q → Fin (2 ^ L)) × (Fin N → Fin (2 ^ L)))
      { toFun := fun p => ⟨p.1, p.2⟩
        invFun := fun r => (r.accesses, r.finalPosMap)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let score : PosMapTraceResult L N q → ℝ := fun r =>
    ∏ a : Fin N, Real.exp (lam * (loadInd T addrs r.accesses r.finalPosMap a : ℝ))
  have hpm := congrArg (fun p => (∑ r, (p r).toReal * score r))
    (posMapTrace_pmf_eq (L := L) addrs)
  simp only [Cslib.Probability.PMF.sum_bind_mul, Cslib.Probability.PMF.sum_map_mul,
    uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_pm, hcard_fr,
    ← Finset.mul_sum] at hpm
  simpa [score, Finset.mul_sum, mul_assoc] using hpm

/-- **Coupon-Collector MGF Bound** (`arXiv:1202.5150v3` §5.6, Lemma 5, pp. 16–17): under a uniform
initial position map and independent uniform fresh leaves, the moment-generating function of
`subtreeLoad T` in infinite-bucket Path ORAM at `0 ≤ lam < log 2` is bounded by
`(2 - exp lam) ^ (-(T.card + 1 : ℤ))`. -/
theorem infORAM_subtree_mgf_le {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (hN : N ≤ 2 ^ L) (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val)
    (T : RootSubtree L) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam < Real.log 2) :
    ((∑' st, (((uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
        (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
          (oramRun none (initInfState pm₀ mem₀) ops fresh).finalState) st) *
        ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ)))).toReal) ≤
      (2 - Real.exp lam) ^ (-(T.card + 1 : ℤ)) := by
  set α := Real.exp lam - 1
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Real.one_le_exp hlam0)
  have hα1 : α < 1 := by
    have hexp2 : Real.exp lam < 2 := by real_log
    linarith
  have hstep1 : ∑ pm₀ : Fin N → Fin (2 ^ L), ∑ fresh : Fin q → Fin (2 ^ L),
        Real.exp (lam *
          (subtreeLoad T (oramRun none (initInfState pm₀ mem₀) ops fresh).finalState : ℝ)) ≤
      ∑ pm₀ : Fin N → Fin (2 ^ L), ∑ fresh : Fin q → Fin (2 ^ L),
        ∏ a : Fin N, Real.exp (lam * (loadInd T (fun i => (ops i).addr)
          (posMapTrace (fun i => (ops i).addr) pm₀ fresh).accesses
          (posMapTrace (fun i => (ops i).addr) pm₀ fresh).finalPosMap a : ℝ)) := by
    refine Finset.sum_le_sum fun pm₀ _ => Finset.sum_le_sum fun fresh _ => ?_
    have htr := oramRun_posMap_eq_posMapTrace none (initInfState pm₀ mem₀) ops fresh
    dsimp only [initInfState] at htr
    rw [← congrArg PosMapTraceResult.accesses htr, ← congrArg PosMapTraceResult.finalPosMap htr,
      ← Real.exp_sum, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast subtreeLoad_le_sum_loadInd T mem₀ pm₀ ops fresh) hlam0)
  have hexp_le : Real.exp (α * (subtreeLeaves T).card) ≤
      (1 - α) ^ (-((subtreeLeaves T).card : ℤ)) := by
    have h1 := Real.add_one_le_exp (-α)
    have h2 : Real.exp α ≤ (1 - α)⁻¹ := by
      rw [← inv_inv (Real.exp α), ← Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith)
    calc Real.exp (α * (subtreeLeaves T).card) = (Real.exp α) ^ (subtreeLeaves T).card := by
          rw [mul_comm, Real.exp_natCast_mul]
      _ ≤ ((1 - α)⁻¹) ^ (subtreeLeaves T).card := pow_le_pow_left₀ (by positivity) h2 _
      _ = (1 - α) ^ (-((subtreeLeaves T).card : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
  calc _ ≤ ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps : Fin q → Fin (2 ^ L),
          ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm : Fin N → Fin (2 ^ L),
            ∏ a : Fin N, Real.exp (lam * (loadInd T (fun i => (ops i).addr) ps pm a : ℝ)) := by
        rw [infORAM_mgf_toReal_eq, ← infORAM_mgf_law_rewrite]
        exact mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ ≤ ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps, Real.exp (α * (subtreeLeaves T).card) *
          ∏ w ∈ outerBoundary T, (1 + α * (2 ^ w.level.val : ℝ)⁻¹) ^ suffixAvoidCount w ps :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ps _ =>
          infORAM_mgf_cond_le hN T (fun i => (ops i).addr) ps hlam0) (by positivity)
    _ = Real.exp (α * (subtreeLeaves T).card) * (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps,
          ∏ w ∈ outerBoundary T, (1 + α * (2 ^ w.level.val : ℝ)⁻¹) ^ suffixAvoidCount w ps) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ (1 - α) ^ (-((subtreeLeaves T).card : ℤ)) *
          (1 - α) ^ (-((outerBoundary T).card : ℤ)) :=
        mul_le_mul hexp_le (avg_prod_suffixAvoidCount_le T Finset.Subset.rfl hα0 hα1 q)
          (by positivity) (zpow_nonneg (by linarith) _)
    _ = (1 - α) ^ (-(((subtreeLeaves T).card + (outerBoundary T).card : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (by linarith : (1 - α) ≠ 0)]
        congr 1
        omega
    _ ≤ (1 - α) ^ (-(T.card + 1 : ℤ)) := by
        have hbd := outerBoundary_card_le T
        exact zpow_le_zpow_right_of_le_one₀ (by linarith) (by linarith) (by omega)
    _ = (2 - Real.exp lam) ^ (-(T.card + 1 : ℤ)) := by
        have hαeq : (1 - α : ℝ) = 2 - Real.exp lam := by
          dsimp only [α]
          ring
        rw [hαeq]

end Cslib.Crypto.Protocols.ORAM.PathORAM
