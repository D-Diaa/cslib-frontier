/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
public import CslibFrontier.DataStructure.Memory.Triple
public import CslibFrontier.DataStructure.StateTransition.StepFunction

import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Foundations.Data.Nat.Fib
import Mathlib.Tactic.FinCases

/-!
# Holm–de Lichtenberg–Thorup Dynamic Connectivity (Part 1/3): Spec, Arena, and AVL Euler-Tour Trees

This module is Part 1 of 3 in the Word-RAM formalization of Holm, de Lichtenberg, and Thorup's
deterministic fully dynamic undirected graph connectivity algorithm
[HolmDeLichtenbergThorup2001]:

1. **Abstract Dynamic Connectivity Specification:** `ConnectivityState`, `ConnectivityOp`,
   `connectivityValid`, computable BFS reachability `reachBool` with soundness/completeness
   (`reachBool_eq_true_iff`), `connectivityStep`, `connectivitySpec`, and `holmSpace`.
2. **Pure AVL Trees & Zippers:** `NodeTree`, height balance `NodeTree.Balanced`, Fibonacci size
   bounds (`NodeTree.ht_le_two_log_add_five`, `NodeTree.ht_le_four_of_size_le_nine`,
   `hlt_binary_halving`, `hlt_level_succ_le_log2`), and zipper navigation (`Side`, `ZipperFrame`,
   `plug`).
3. **Flat Word-RAM Arena & AVL `Memory.Prog` Operations:** `LevelMem`, layout offsets (`nodeCount`,
   `levelStride`, `levelBase`, `slotBase`, `edgeBase`), and AVL Euler-tour `Memory.Prog`
   subroutines (`findRootP`, `findFlaggedP`, `updateAncestorsP`, `joinP`, `splitAtP`, `join2P`).
4. **AVL Tree Verification (`Memory.Triple`):** `findRootP_spec`, `findFlaggedP_spec`,
   `updateAncestorsP_spec`, `joinP_spec`, `splitAtP_spec`, `rightmostLoop_spec`, and `join2P_spec`.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.ConnectivityState`,
  `ConnectivityOp`, `connectivityValid`, `reachBool`, `connectivityStep`, `connectivitySpec`,
  `holmSpace`: handle-addressed fully dynamic undirected connectivity specification and space
  footprint.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree`, `LevelMem`, `OnlyModNodes`:
  augmented AVL Euler-tour tree model, level memory view, and level-scoped framing predicate.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.reachBool_eq_true_iff`: computable BFS
  matches undirected graph reachability.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree.ht_le_two_log_add_five`:
  height of every balanced AVL tree is `O(log |T|)`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findRootP_spec`, `findFlaggedP_spec`,
  `updateAncestorsP_spec`, `joinP_spec`, `splitAtP_spec`, `join2P_spec`: verified `O(log n)`
  AVL Euler-tour primitives over `Memory.Prog` in canonical `Memory.Triple` form.

## References

* [J. Holm, K. de Lichtenberg, and M. Thorup, *Poly-Logarithmic Deterministic Fully-Dynamic
  Algorithms for Connectivity, Minimum Spanning Tree, 2-Edge, and Biconnectivity*, J. ACM
  48(4):723–760, 2001][HolmDeLichtenbergThorup2001]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 17][CLRS2009]
* [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*,
  SIAM J. Comput. 35(4):932–963, 2006][PatrascuDemaine2006]
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.DataStructure

/-! ## Part 1: Fully Dynamic Undirected Connectivity Specification -/

/-- Abstract state of a handle-addressed dynamic undirected multigraph on `Fin n` with handle
capacity `mCap`. Self-loops are excluded at insertion (`u ≠ v`). -/
structure ConnectivityState (n mCap : ℕ) where
  /-- Active edge endpoints indexed by edge handle. -/
  edges : Fin mCap → Option (Fin n × Fin n)
  /-- Active edges have distinct endpoints. -/
  irrefl : ∀ eid p, edges eid = some p → p.fst ≠ p.snd

/-- Empty `n`-vertex dynamic graph with all `mCap` edge handles free. -/
@[expose] def ConnectivityState.empty (n mCap : ℕ) : ConnectivityState n mCap where
  edges _ := none
  irrefl _ _ h := nomatch h

/-- Operations of handle-addressed fully dynamic connectivity. -/
inductive ConnectivityOp (n mCap : ℕ) where
  /-- Insert an undirected edge `{u, v}` (`u ≠ v`) at free handle `eid`. -/
  | insertEdge (eid : Fin mCap) (u v : Fin n)
  /-- Delete the active edge at handle `eid`. -/
  | deleteEdge (eid : Fin mCap)
  /-- Test undirected reachability between `u` and `v`. -/
  | connected (u v : Fin n)
  deriving DecidableEq, Repr

/-- Operation result types (`PUnit` for updates, `Bool` reachability answer for `connected`). -/
abbrev ConnectivityOp.Result {n mCap : ℕ} : ConnectivityOp n mCap → Type
  | .insertEdge _ _ _ => PUnit
  | .deleteEdge _ => PUnit
  | .connected _ _ => Bool

instance {n mCap : ℕ} (o : ConnectivityOp n mCap) : Inhabited o.Result :=
  match o with
  | .insertEdge _ _ _ => ⟨PUnit.unit⟩
  | .deleteEdge _ => ⟨PUnit.unit⟩
  | .connected _ _ => ⟨false⟩

/-- Admissibility precondition on `ConnectivityOp`. -/
@[expose] def connectivityValid {n mCap : ℕ} (s : ConnectivityState n mCap) :
    ConnectivityOp n mCap → Prop
  | .insertEdge eid u v => (s.edges eid).isNone ∧ u ≠ v
  | .deleteEdge eid => (s.edges eid).isSome
  | .connected _ _ => True

/-- Single-step undirected adjacency relation of `s`. -/
@[expose] def AdjRel {n mCap : ℕ} (s : ConnectivityState n mCap) (a b : Fin n) : Prop :=
  ∃ eid, s.edges eid = some (a, b) ∨ s.edges eid = some (b, a)

/-- Undirected reachability relation of `s`. -/
@[expose] def ReachRel {n mCap : ℕ} (s : ConnectivityState n mCap) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (AdjRel s) u v

/-- Computable single-step undirected adjacency check on `ConnectivityState n mCap`. -/
@[expose] def adjBool {n mCap : ℕ} (s : ConnectivityState n mCap) (a b : Fin n) : Bool :=
  (List.finRange mCap).any fun eid =>
    s.edges eid == some (a, b) || s.edges eid == some (b, a)

/-- Iterate one BFS frontier expansion `k` times on `Fin n → Bool`. -/
@[expose] def reachIter {n mCap : ℕ} (s : ConnectivityState n mCap) :
    ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, vis => vis
  | k + 1, vis =>
      reachIter s k fun b => vis b || (List.finRange n).any fun a => vis a && adjBool s a b

/-- Computable undirected reachability on `ConnectivityState n mCap`. -/
@[expose] def reachBool {n mCap : ℕ} (s : ConnectivityState n mCap) (u v : Fin n) : Bool :=
  reachIter s n (fun x => x == u) v

private theorem adjBool_eq_true_iff {n mCap : ℕ} (s : ConnectivityState n mCap) (a b : Fin n) :
    adjBool s a b = true ↔ AdjRel s a b := by
  simp only [adjBool, AdjRel, List.any_eq_true, List.mem_finRange, true_and,
    Bool.or_eq_true, beq_iff_eq]

private def BoundedWalk {n mCap : ℕ} (s : ConnectivityState n mCap) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => BoundedWalk s k u v ∨ ∃ w, BoundedWalk s k u w ∧ AdjRel s w v

private theorem reachIter_eq_true_iff {n mCap : ℕ} (s : ConnectivityState n mCap)
    (k : ℕ) (vis : Fin n → Bool) (v : Fin n) :
    reachIter s k vis v = true ↔ ∃ w, vis w = true ∧ BoundedWalk s k w v := by
  induction k generalizing vis with
  | zero =>
    constructor
    · intro h
      exact ⟨v, h, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw
  | succ k ih =>
    simp only [reachIter, ih]
    constructor
    · rintro ⟨w, hw, hwalk⟩
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true, adjBool_eq_true_iff] at hw
      rcases hw with hw | ⟨a, ha, hadj⟩
      · exact ⟨w, hw, Or.inl hwalk⟩
      · refine ⟨a, ha, ?_⟩
        clear ha ih
        revert hwalk
        induction k generalizing v with
        | zero =>
          intro hwalk
          cases hwalk
          exact Or.inr ⟨a, rfl, hadj⟩
        | succ m ihm =>
          intro hwalk
          rcases hwalk with h | ⟨x, hx, hxv⟩
          · exact Or.inl (ihm v h)
          · exact Or.inr ⟨x, ihm x hx, hxv⟩
    · rintro ⟨a, ha, hwalk⟩
      have step_split : ∀ {m : ℕ} {x y : Fin n}, BoundedWalk s (m + 1) x y →
          BoundedWalk s m x y ∨ ∃ z, AdjRel s x z ∧ BoundedWalk s m z y := by
        intro m
        induction m with
        | zero =>
          intro x y h
          rcases h with rfl | ⟨w, rfl, hadj⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨y, hadj, rfl⟩
        | succ m ihm =>
          intro x y h
          rcases h with h | ⟨w, hw, hwy⟩
          · rcases ihm h with h1 | ⟨z, hxz, hzy⟩
            · exact Or.inl (Or.inl h1)
            · exact Or.inr ⟨z, hxz, Or.inl hzy⟩
          · rcases ihm hw with h1 | ⟨z, hxz, hzw⟩
            · exact Or.inl (Or.inr ⟨w, h1, hwy⟩)
            · exact Or.inr ⟨z, hxz, Or.inr ⟨w, hzw, hwy⟩⟩
      rcases step_split hwalk with h0 | ⟨z, haz, hzv⟩
      · refine ⟨a, ?_, h0⟩
        simp only [Bool.or_eq_true, ha, true_or]
      · refine ⟨z, ?_, hzv⟩
        simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true, adjBool_eq_true_iff]
        exact Or.inr ⟨a, ha, haz⟩

private theorem boundedWalk_to_reach {n mCap : ℕ} {s : ConnectivityState n mCap}
    {k : ℕ} {u v : Fin n} (h : BoundedWalk s k u v) : ReachRel s u v := by
  induction k generalizing v with
  | zero =>
    cases h
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    rcases h with h | ⟨w, hw, hwv⟩
    · exact ih h
    · exact Relation.ReflTransGen.tail (ih hw) hwv

private theorem boundedWalk_mono {n mCap : ℕ} {s : ConnectivityState n mCap}
    {k m : ℕ} {u v : Fin n} (hkm : k ≤ m) (h : BoundedWalk s k u v) :
    BoundedWalk s m u v := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact h
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact h
    · exact Or.inl (ih (by omega))

private theorem boundedWalk_of_list {n mCap : ℕ} {s : ConnectivityState n mCap}
    {u v : Fin n} (l : List (Fin n)) (hchain : l.IsChain (AdjRel s))
    (hhead : l.head? = some u) (hlast : l.getLast? = some v) :
    BoundedWalk s (l.length - 1) u v := by
  induction l generalizing u with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact rfl
    | cons b r =>
      rw [List.isChain_cons_cons] at hchain
      obtain ⟨hab, hchain'⟩ := hchain
      have hlast' : (b :: r).getLast? = some v := by
        simpa only [List.getLast?_cons_cons] using hlast
      have hwalk := ih hchain' rfl hlast'
      have hlen : (a :: b :: r).length - 1 = (b :: r).length - 1 + 1 := by
        simp only [List.length_cons]
        omega
      rw [hlen]
      clear hlen ih hchain' hlast hlast'
      generalize (b :: r).length - 1 = m at hwalk ⊢
      induction m generalizing v with
      | zero =>
        cases hwalk
        exact Or.inr ⟨a, rfl, hab⟩
      | succ m ihm =>
        rcases hwalk with h | ⟨w, hw, hwv⟩
        · exact Or.inl (ihm h)
        · exact Or.inr ⟨w, ihm hw, hwv⟩

private theorem exists_nodup_chain_of_reach {n mCap : ℕ} {s : ConnectivityState n mCap}
    {u v : Fin n} (h : ReachRel s u v) :
    ∃ l : List (Fin n), l.Nodup ∧ l.IsChain (AdjRel s) ∧
      l.head? = some u ∧ l.getLast? = some v := by
  have hex : ∃ l : List (Fin n), l.IsChain (AdjRel s) ∧
      l.head? = some u ∧ l.getLast? = some v := by
    induction h with
    | refl => exact ⟨[u], by simp, rfl, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l, hch, hhd, hlt⟩ := ih
      refine ⟨l ++ [c], ?_, ?_, ?_⟩
      · cases l with
        | nil => simp at hhd
        | cons x xs =>
          have hlast_eq : (x :: xs).getLast (List.cons_ne_nil x xs) = b := by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at hlt
            exact Option.some.inj hlt
          rw [List.isChain_append]
          refine ⟨hch, by simp, ?_⟩
          intro y hy z hz
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at hy
          simp only [Option.mem_def, Option.some.injEq] at hy
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          rw [← hy, hlast_eq, ← hz]
          exact hbc
      · cases l with
        | nil => simp at hhd
        | cons x xs => simpa only [List.cons_append, List.head?_cons] using hhd
      · simp
  -- Take a shortest chain witnessing `u` → `v`; it must be `Nodup`.
  classical
  let P (k : ℕ) : Prop := ∃ l : List (Fin n), l.length = k ∧
    l.IsChain (AdjRel s) ∧ l.head? = some u ∧ l.getLast? = some v
  have hP : ∃ k, P k := by
    obtain ⟨l, h1, h2, h3⟩ := hex
    exact ⟨l.length, l, rfl, h1, h2, h3⟩
  let k₀ := Nat.find hP
  obtain ⟨l, hlen, hch, hhd, hlt⟩ := Nat.find_spec hP
  refine ⟨l, ?_, hch, hhd, hlt⟩
  by_contra hnd
  rw [List.nodup_iff_injective_getElem] at hnd
  have hex_dup : ∃ i j : ℕ, ∃ (hi : i < l.length) (hj : j < l.length),
      i < j ∧ l[i] = l[j] := by
    by_contra hno
    apply hnd
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    rcases lt_trichotomy i j with hlt_ij | rfl | hgt_ij
    · exact absurd ⟨i, j, hi, hj, hlt_ij, heq⟩ hno
    · rfl
    · exact absurd ⟨j, i, hj, hi, hgt_ij, heq.symm⟩ hno
  obtain ⟨i, j, hi, hj, hij, heq⟩ := hex_dup
  let l' := l.take i ++ l.drop j
  have hl'_len : l'.length < k₀ := by
    simp only [l', List.length_append, List.length_take, List.length_drop]
    omega
  have hl'_P : P l'.length := by
    refine ⟨l', rfl, ?_, ?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨hch.take i, hch.drop j, ?_⟩
      intro y hy z hz
      cases hi0 : i with
      | zero => simp [hi0] at hy
      | succ i' =>
        have hi'_lt : i' < l.length := by omega
        have hy_eq : y = l[i'] := by
          have hne : (l.take (i' + 1)) ≠ [] := by
            intro h
            have := congrArg List.length h
            simp only [List.length_take, List.length_nil] at this
            omega
          simp only [hi0] at hy
          rw [List.getLast?_eq_some_getLast hne] at hy
          simp only [Option.mem_def, Option.some.injEq] at hy
          rw [← hy, List.getLast_eq_getElem, List.getElem_take]
          congr 1
          simp only [List.length_take]
          omega
        have hz_eq : z = l[j] := by
          rw [List.head?_drop, List.getElem?_eq_getElem hj] at hz
          simp only [Option.mem_def, Option.some.injEq] at hz
          exact hz.symm
        rw [hy_eq, hz_eq, ← heq]
        rw [List.isChain_iff_getElem] at hch
        simpa only [hi0] using hch i' (by omega)
    · cases hi0 : i with
      | zero =>
        dsimp only [l']
        simp only [hi0, List.take_zero, List.nil_append, List.head?_drop,
          List.getElem?_eq_getElem hj]
        rw [← heq]
        have h0 : 0 < l.length := by omega
        rw [List.head?_eq_getElem?] at hhd
        rw [List.getElem?_eq_getElem h0] at hhd
        simpa only [hi0] using hhd
      | succ i' =>
        have hne : l.take (i' + 1) ≠ [] := by
          intro h
          have := congrArg List.length h
          simp only [List.length_take, List.length_nil] at this
          omega
        dsimp only [l']
        rw [hi0, List.head?_append_of_ne_nil (l₁ := l.take (i' + 1)) (l₂ := l.drop j) hne]
        cases l with
        | nil => simp at hi
        | cons a t => simpa only [List.take_succ_cons, List.head?_cons] using hhd
    · have hne : l.drop j ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this
        omega
      dsimp only [l']
      rw [List.getLast?_append_of_ne_nil (l₁ := l.take i) hne]
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, List.getElem_drop]
      have hl_ne : l ≠ [] := by
        intro h
        subst h
        simp at hj
      rw [List.getLast?_eq_some_getLast hl_ne, List.getLast_eq_getElem] at hlt
      have hidx : j + ((l.drop j).length - 1) = l.length - 1 := by
        simp only [List.length_drop]
        omega
      have hget : l[j + ((l.drop j).length - 1)]'(by simp only [List.length_drop]; omega) =
          l[l.length - 1]'(by omega) := by
        congr 1
      rw [hget]
      exact hlt
  exact Nat.find_min hP hl'_len hl'_P

/-- Computable `reachBool s u v` holds iff `u` and `v` are connected by an undirected walk in `s`.
-/
theorem reachBool_eq_true_iff {n mCap : ℕ} (s : ConnectivityState n mCap) (u v : Fin n) :
    reachBool s u v = true ↔ ReachRel s u v := by
  rw [reachBool, reachIter_eq_true_iff]
  constructor
  · rintro ⟨w, hw, hwalk⟩
    simp only [beq_iff_eq] at hw
    subst hw
    exact boundedWalk_to_reach hwalk
  · intro hreach
    obtain ⟨l, hnd, hch, hhd, hlt⟩ := exists_nodup_chain_of_reach hreach
    have hlen : l.length ≤ n := by
      have hcard := List.Nodup.length_le_card hnd
      simpa only [Fintype.card_fin] using hcard
    refine ⟨u, by simp, ?_⟩
    exact boundedWalk_mono (by omega) (boundedWalk_of_list l hch hhd hlt)

/-- Deterministic step function for `connectivitySpec`. -/
@[expose] def connectivityStep {n mCap : ℕ} (s : ConnectivityState n mCap) :
    (o : ConnectivityOp n mCap) → ConnectivityState n mCap × o.Result
  | .insertEdge eid u v =>
      if huv : u ≠ v then
        ({ edges := Function.update s.edges eid (some (u, v))
           irrefl := fun e' p hp => by
             by_cases h : e' = eid
             · subst h
               simp only [Function.update_self, Option.some.injEq] at hp
               exact hp ▸ huv
             · rw [Function.update_of_ne h] at hp
               exact s.irrefl e' p hp }, PUnit.unit)
      else (s, PUnit.unit)
  | .deleteEdge eid =>
      ({ edges := Function.update s.edges eid none
         irrefl := fun e' p hp => by
           by_cases h : e' = eid
           · subst h
             simp only [Function.update_self, reduceCtorEq] at hp
           · rw [Function.update_of_ne h] at hp
             exact s.irrefl e' p hp }, PUnit.unit)
  | .connected u v => (s, reachBool s u v)

/-- Canonical `StateTransitionSpec` for fully dynamic graph connectivity. -/
abbrev connectivitySpec (n mCap : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn
    (State := ConnectivityState n mCap)
    (Op := ConnectivityOp n mCap)
    (Result := ConnectivityOp.Result)
    connectivityStep connectivityValid

/-- Exact arena footprint `O(mCap + n log n)` words: `(L + 1)` array-backed AVL Euler-tour forests
plus a shared `2 * n`-word tree-edge slot pool and a `10 * mCap`-word edge table inside
`28 * n * (Nat.log 2 n + 1) + 10 * mCap + 32` words. -/
@[expose] def holmSpace (n mCap : ℕ) : ℕ :=
  28 * n * (Nat.log 2 n + 1) + 10 * mCap + 32

/-! ## Part 2: Pure Mathematical AVL Tree, Zipper, and HLT Hierarchy Lemmas -/

/-- Pure binary tree of 1-based Euler-tour node IDs modeling one AVL tree at a fixed level. -/
inductive NodeTree where
  | nil : NodeTree
  | node (id : ℕ) (l r : NodeTree) : NodeTree
  deriving DecidableEq

/-- Root node ID of a `NodeTree`, or `0` for the empty tree. -/
@[expose] def NodeTree.root : NodeTree → ℕ
  | .nil => 0
  | .node x _ _ => x

/-- Inorder sequence of node IDs in a `NodeTree`. -/
@[expose] def NodeTree.inorder : NodeTree → List ℕ
  | .nil => []
  | .node x l r => l.inorder ++ [x] ++ r.inorder

/-- Height of a `NodeTree` (`0` for `.nil`). -/
@[expose] def NodeTree.ht : NodeTree → ℕ
  | .nil => 0
  | .node _ l r => max l.ht r.ht + 1

/-- Total number of nodes in a `NodeTree`. -/
@[expose] def NodeTree.size : NodeTree → ℕ
  | .nil => 0
  | .node _ l r => l.size + 1 + r.size

/-- Count of vertex representative nodes (`1 ≤ x ≤ n`) in a `NodeTree`. -/
@[expose] def NodeTree.vertCount (n : ℕ) : NodeTree → ℕ
  | .nil => 0
  | .node x l r => l.vertCount n + (if 1 ≤ x ∧ x ≤ n then 1 else 0) + r.vertCount n

/-- Bitwise-OR aggregate of per-node flags `own` across all nodes of a `NodeTree`. -/
@[expose] def NodeTree.aggMask (own : ℕ → ℕ) : NodeTree → ℕ
  | .nil => 0
  | .node x l r => l.aggMask own ||| own x ||| r.aggMask own

/-- Standard AVL height-balance invariant (`|h(l) - h(r)| ≤ 1` at every node). -/
@[expose] def NodeTree.Balanced : NodeTree → Prop
  | .nil => True
  | .node _ l r => l.Balanced ∧ r.Balanced ∧ l.ht ≤ r.ht + 1 ∧ r.ht ≤ l.ht + 1

/-- The node count of a `NodeTree` equals the length of its inorder traversal. -/
theorem NodeTree.size_eq_length_inorder (t : NodeTree) :
    t.size = t.inorder.length := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [NodeTree.size, NodeTree.inorder, List.length_append, List.length_singleton, ihl, ihr]

/-- Fibonacci lower bound on the size of a balanced AVL `NodeTree`:
`Nat.fib (t.ht + 2) ≤ t.size + 1`. -/
private theorem NodeTree.fib_le_size_add_one :
    ∀ t : NodeTree, t.Balanced → Nat.fib (t.ht + 2) ≤ t.size + 1
  | .nil, _ => by decide
  | .node _ l r, ⟨hlb, hrb, hlr, hrl⟩ => by
    have hl := l.fib_le_size_add_one hlb
    have hr := r.fib_le_size_add_one hrb
    have hstep := Nat.fib_max_add_three_le hlr hrl
    simp only [NodeTree.size]
    change Nat.fib (max l.ht r.ht + 3) ≤ _
    omega

/-- Every balanced AVL `NodeTree` with at most `3 * n` nodes has height at most
`2 * Nat.log 2 n + 5`. -/
theorem NodeTree.ht_le_two_log_add_five {n : ℕ} {t : NodeTree}
    (hb : t.Balanced) (hsz : t.size ≤ 3 * n) :
    t.ht ≤ 2 * Nat.log 2 n + 5 := by
  have hfib : Nat.fib (t.ht + 2) ≤ 3 * n + 1 := (t.fib_le_size_add_one hb).trans (by omega)
  have hlog : t.ht ≤ 2 * Nat.log 2 (3 * n + 1) := Nat.le_two_mul_log_of_fib_le hfib
  cases n with
  | zero =>
    have h1 : Nat.log 2 (3 * 0 + 1) = 0 := by decide
    omega
  | succ m =>
    have hle : 3 * (m + 1) + 1 ≤ (m + 1) * 2 ^ 2 := by omega
    have hlog2 : Nat.log 2 (3 * (m + 1) + 1) ≤ Nat.log 2 (m + 1) + 2 := by
      have h1 := Nat.log_mono_right (b := 2) hle
      have h2 : Nat.log 2 ((m + 1) * 2 ^ 2) = Nat.log 2 (m + 1) + 2 := by
        rw [pow_succ, pow_one, ← Nat.mul_assoc,
          Nat.log_mul_base (by decide) (by omega),
          Nat.log_mul_base (by decide) (by omega)]
      omega
    omega

/-- Any balanced AVL `NodeTree` of size at most `9` has height at most `4`. -/
theorem NodeTree.ht_le_four_of_size_le_nine {t : NodeTree}
    (hb : t.Balanced) (hsz : t.size ≤ 9) : t.ht ≤ 4 := by
  by_contra hgt
  have h7 : 7 ≤ t.ht + 2 := by omega
  have hfib : Nat.fib 7 ≤ t.size + 1 := (Nat.fib_mono h7).trans (t.fib_le_size_add_one hb)
  have h7val : Nat.fib 7 = 13 := by decide
  omega

/-- Binary halving ceiling in HLT: if `2 ^ ℓ * (a + b) ≤ n` and `a ≤ b`, then
`2 ^ (ℓ + 1) * a ≤ n`. -/
theorem hlt_binary_halving {n ℓ a b : ℕ}
    (hsum : 2 ^ ℓ * (a + b) ≤ n) (hle : a ≤ b) :
    2 ^ (ℓ + 1) * a ≤ n := by
  have h1 : 2 ^ (ℓ + 1) * a = 2 ^ ℓ * (a + a) := by
    rw [pow_succ]
    ring
  rw [h1]
  exact (Nat.mul_le_mul_left (2 ^ ℓ) (by omega : a + a ≤ a + b)).trans hsum

/-- Promotion level bound preventing `Nat.sub` underflow: if `2 ^ (ℓ + 1) * s ≤ n` and `2 ≤ s`,
then `ℓ + 1 ≤ Nat.log 2 n`. -/
theorem hlt_level_succ_le_log2 {n ℓ s : ℕ}
    (hcap : 2 ^ (ℓ + 1) * s ≤ n) (hs : 2 ≤ s) :
    ℓ + 1 ≤ Nat.log 2 n := by
  have hpow : 2 ^ (ℓ + 1) ≤ n := by
    have h1 : 2 ^ (ℓ + 1) * 1 ≤ 2 ^ (ℓ + 1) * s := Nat.mul_le_mul_left _ (by omega)
    omega
  have hn : n ≠ 0 := by
    have : 0 < 2 ^ (ℓ + 1) := Nat.pow_pos (by decide)
    omega
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) hpow

/-- Zipper frame recording one step along the path from a focus subtree to the root. -/
inductive Side where
  | left
  | right
  deriving DecidableEq

/-- One frame of a binary tree zipper along a root-to-focus path. -/
structure ZipperFrame where
  /-- Whether the focused subtree is the left or right child of `node`. -/
  side : Side
  /-- Parent node ID at this step. -/
  node : ℕ
  /-- Sibling subtree attached to the other side of `node`. -/
  sibling : NodeTree

/-- Reconstructs the full `NodeTree` by plugging a focused subtree into a zipper context. -/
@[expose] def plug : List ZipperFrame → NodeTree → NodeTree
  | [], t => t
  | ⟨.left, x, r⟩ :: ctx, t => plug ctx (.node x t r)
  | ⟨.right, x, l⟩ :: ctx, t => plug ctx (.node x l t)

private theorem plug_inorder (ctx : List ZipperFrame) (t : NodeTree) :
    ∃ pre suf : List ℕ, (plug ctx t).inorder = pre ++ t.inorder ++ suf := by
  induction ctx generalizing t with
  | nil => exact ⟨[], [], by simp [plug]⟩
  | cons f ctx ih =>
    cases f with
    | mk side x sib =>
      cases side with
      | left =>
        obtain ⟨pre, suf, h⟩ := ih (.node x t sib)
        refine ⟨pre, [x] ++ sib.inorder ++ suf, ?_⟩
        simpa only [plug, NodeTree.inorder, List.append_assoc] using h
      | right =>
        obtain ⟨pre, suf, h⟩ := ih (.node x sib t)
        refine ⟨pre ++ sib.inorder ++ [x], suf, ?_⟩
        simpa only [plug, NodeTree.inorder, List.append_assoc] using h

private theorem plug_append (c₁ c₂ : List ZipperFrame) (t : NodeTree) :
    plug (c₁ ++ c₂) t = plug c₂ (plug c₁ t) := by
  induction c₁ generalizing t with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | mk s z sib => cases s <;> simpa only [List.cons_append, plug] using ih _

private theorem exists_zipper_of_mem_inorder {t : NodeTree} {x : ℕ} (hx : x ∈ t.inorder) :
    ∃ ctx l r, plug ctx (.node x l r) = t := by
  induction t with
  | nil => simp [NodeTree.inorder] at hx
  | node y l r ihl ihr =>
    simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hl | rfl) | hr
    · obtain ⟨ctx, lx, rx, h⟩ := ihl hl
      exact ⟨ctx ++ [⟨.left, y, r⟩], lx, rx, by rw [plug_append, h]; rfl⟩
    · exact ⟨[], l, r, rfl⟩
    · obtain ⟨ctx, lx, rx, h⟩ := ihr hr
      exact ⟨ctx ++ [⟨.right, y, l⟩], lx, rx, by rw [plug_append, h]; rfl⟩

private theorem length_add_ht_le_plug_ht (ctx : List ZipperFrame) (t : NodeTree) :
    ctx.length + t.ht ≤ (plug ctx t).ht := by
  induction ctx generalizing t with
  | nil => simp [plug]
  | cons f ctx ih =>
    cases f with
    | mk s x sib =>
      cases s with
      | left =>
        have h := ih (.node x t sib)
        simp only [List.length_cons, plug, NodeTree.ht] at h ⊢
        omega
      | right =>
        have h := ih (.node x sib t)
        simp only [List.length_cons, plug, NodeTree.ht] at h ⊢
        omega


/-! ## Part 3: Memory Arena Layout, `LevelMem`, and HLT `Memory.Prog` Implementation -/

open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM

/-- Number of node slots per level (`3 * n + 1`, with `0` = NIL). -/
@[expose] def nodeCount (n : ℕ) : ℕ := 3 * n + 1

/-- Words per level (`7 * (3 * n + 1) + n = 22 * n + 7`). -/
@[expose] def levelStride (n : ℕ) : ℕ := 22 * n + 7

/-- Starting address of level `ℓ`'s array block. -/
@[expose] def levelBase (base n ℓ : ℕ) : ℕ := base + 16 + ℓ * levelStride n

/-- Starting address of the global `2 * n`-word tree-slot pool (`freeStack` and `slotToEid`). -/
@[expose] def slotBase (base n : ℕ) : ℕ := base + 16 + (Nat.log 2 n + 1) * levelStride n

/-- Starting address of the `10 * mCap`-word edge metadata table. -/
@[expose] def edgeBase (base n : ℕ) : ℕ := slotBase base n + 2 * n

theorem edgeBase_add_edges_le_space {n mCap base : ℕ} (hn : 0 < n) :
    edgeBase base n + 10 * mCap ≤ base + holmSpace n mCap := by
  unfold edgeBase slotBase levelStride holmSpace
  set L := Nat.log 2 n
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · have hL : L = 0 := by simp [L]
    rw [hL]; omega
  · have h1 : (22 * n + 7) ≤ 26 * n := by omega
    have h2 : (L + 1) * (22 * n + 7) ≤ (L + 1) * (26 * n) := Nat.mul_le_mul_left (L + 1) h1
    have h3 : 2 * n ≤ 2 * n * (L + 1) := by
      have : 1 ≤ L + 1 := by omega
      nlinarith
    nlinarith

/-- Every level `ℓ ≤ Nat.log 2 n` fits strictly before `slotBase base n`. -/
theorem level_end_le_slotBase {n base ℓ : ℕ} (hℓ : ℓ ≤ Nat.log 2 n) :
    levelBase base n ℓ + levelStride n ≤ slotBase base n := by
  unfold levelBase slotBase
  have h1 : (ℓ + 1) * levelStride n ≤ (Nat.log 2 n + 1) * levelStride n :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Every node field offset `k * nodeCount n + i` (`k < 7`, `i < nodeCount n`) fits in
`levelStride n`. -/
theorem field_addr_lt_levelStride {n k i : ℕ} (hk : k < 7) (hi : i < nodeCount n) :
    k * nodeCount n + i < levelStride n := by
  unfold nodeCount at hi
  unfold nodeCount levelStride
  have h1 : (k + 1) * (3 * n + 1) ≤ 7 * (3 * n + 1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Every non-tree adjacency list head offset `7 * nodeCount n + v` (`v < n`) fits in
`levelStride n`. -/
theorem ntHead_addr_lt_levelStride {n v : ℕ} (hv : v < n) :
    7 * nodeCount n + v < levelStride n := by
  unfold nodeCount levelStride; omega

private theorem field_addr_inj {base n ℓ k₁ k₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < nodeCount n) (hi₂ : i₂ < nodeCount n)
    (heq : levelBase base n ℓ + k₁ * nodeCount n + i₁ =
           levelBase base n ℓ + k₂ * nodeCount n + i₂) :
    k₁ = k₂ ∧ i₁ = i₂ := by
  have h1 : k₁ * nodeCount n + i₁ = k₂ * nodeCount n + i₂ := by omega
  have hN : 0 < nodeCount n := by unfold nodeCount; omega
  have hk : k₁ = k₂ := by
    have hd1 : (k₁ * nodeCount n + i₁) / nodeCount n = k₁ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hi₁, Nat.zero_add]
    have hd2 : (k₂ * nodeCount n + i₂) / nodeCount n = k₂ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hi₂, Nat.zero_add]
    rw [← hd1, h1, hd2]
  exact ⟨hk, by rw [hk] at h1; omega⟩

/-- Projection of level `ℓ`'s arrays from raw RAM memory `mem : ℕ → ℕ`. -/
structure LevelMem (n : ℕ) where
  /-- Left child pointer array (`0` for nil). -/
  left : ℕ → ℕ
  /-- Right child pointer array (`0` for nil). -/
  right : ℕ → ℕ
  /-- Parent pointer array (`0` for root). -/
  parent : ℕ → ℕ
  /-- Cached subtree height array. -/
  height : ℕ → ℕ
  /-- Cached subtree vertex-representative count array. -/
  sz : ℕ → ℕ
  /-- Cached bitwise-OR subtree flag mask array. -/
  mask : ℕ → ℕ
  /-- Per-node flag bits (`bit 0` = level-`ℓ` tree edge, `bit 1` = incident non-tree edge). -/
  ownMask : ℕ → ℕ
  /-- Head pointer of each vertex's doubly-linked level-`ℓ` non-tree half-edge list. -/
  ntHead : ℕ → ℕ

/-- Projects raw Word-RAM memory `mem` onto the level-`ℓ` `LevelMem` arrays. -/
@[expose] def LevelMem.ofMem (n base ℓ : ℕ) (mem : ℕ → ℕ) : LevelMem n where
  left i := if i < nodeCount n then mem (levelBase base n ℓ + i) else 0
  right i := if i < nodeCount n then mem (levelBase base n ℓ + nodeCount n + i) else 0
  parent i := if i < nodeCount n then mem (levelBase base n ℓ + 2 * nodeCount n + i) else 0
  height i := if i < nodeCount n then mem (levelBase base n ℓ + 3 * nodeCount n + i) else 0
  sz i := if i < nodeCount n then mem (levelBase base n ℓ + 4 * nodeCount n + i) else 0
  mask i := if i < nodeCount n then mem (levelBase base n ℓ + 5 * nodeCount n + i) else 0
  ownMask i := if i < nodeCount n then mem (levelBase base n ℓ + 6 * nodeCount n + i) else 0
  ntHead v := if v < n then mem (levelBase base n ℓ + 7 * nodeCount n + v) else 0

/-- Updates field `k ∈ {0, …, 6}` at node index `i` of a `LevelMem` to value `v`. -/
@[expose] def LevelMem.setF {n : ℕ} (M : LevelMem n) (k i v : ℕ) : LevelMem n where
  left j := if k = 0 ∧ j = i then v else M.left j
  right j := if k = 1 ∧ j = i then v else M.right j
  parent j := if k = 2 ∧ j = i then v else M.parent j
  height j := if k = 3 ∧ j = i then v else M.height j
  sz j := if k = 4 ∧ j = i then v else M.sz j
  mask j := if k = 5 ∧ j = i then v else M.mask j
  ownMask j := if k = 6 ∧ j = i then v else M.ownMask j
  ntHead := M.ntHead

/-- Sentinel invariant stating that slot `0` stores `0` in all seven node-field arrays. -/
structure LevelMem.NilZero {n : ℕ} (M : LevelMem n) : Prop where
  left0 : M.left 0 = 0
  right0 : M.right 0 = 0
  parent0 : M.parent 0 = 0
  height0 : M.height 0 = 0
  sz0 : M.sz 0 = 0
  mask0 : M.mask 0 = 0
  ownMask0 : M.ownMask 0 = 0

/-- Faithfulness relation stating that pure `NodeTree` matches level memory `M` with parent
`par`. -/
@[expose] def NodeTree.Matches (n : ℕ) (M : LevelMem n) (par : ℕ) : NodeTree → Prop
  | .nil => True
  | .node x l r =>
      1 ≤ x ∧ x ≤ 3 * n ∧
      M.left x = l.root ∧ M.right x = r.root ∧ M.parent x = par ∧
      M.height x = (NodeTree.node x l r).ht ∧
      M.sz x = (NodeTree.node x l r).vertCount n ∧
      M.mask x = (NodeTree.node x l r).aggMask M.ownMask ∧
      l.Matches n M x ∧ r.Matches n M x

/-- Updating field `k < 7` of node `i < nodeCount n` at level `ℓ` updates only that single field in
`LevelMem.ofMem`. -/
theorem LevelMem.ofMem_update_field {n base ℓ k i v : ℕ} {mem : ℕ → ℕ}
    (hk : k < 7) (hi : i < nodeCount n) :
    LevelMem.ofMem n base ℓ (Function.update mem (levelBase base n ℓ + k * nodeCount n + i) v) =
      (LevelMem.ofMem n base ℓ mem).setF k i v := by
  have hcell : ∀ k' < 7, ∀ j,
      (if j < nodeCount n then
        Function.update mem (levelBase base n ℓ + k * nodeCount n + i) v
          (levelBase base n ℓ + k' * nodeCount n + j) else 0) =
      if k = k' ∧ j = i then v
      else (if j < nodeCount n then mem (levelBase base n ℓ + k' * nodeCount n + j) else 0) := by
    intro k' _ j
    by_cases hj : j < nodeCount n
    · simp only [hj, ↓reduceIte]
      by_cases heq : k = k' ∧ j = i
      · obtain ⟨rfl, rfl⟩ := heq; simp only [and_self, ↓reduceIte, Function.update_self]
      · simp only [heq, ↓reduceIte]
        rw [Function.update_of_ne]
        intro haddr; obtain ⟨h1, h2⟩ := field_addr_inj hj hi haddr; exact heq ⟨h1.symm, h2⟩
    · simp only [hj, ↓reduceIte, show ¬(k = k' ∧ j = i) from fun ⟨_, h⟩ => hj (h ▸ hi)]
  simp only [LevelMem.ofMem, LevelMem.setF, LevelMem.mk.injEq]
  refine ⟨funext fun j => by simpa only [Nat.zero_mul, Nat.add_zero] using hcell 0 (by decide) j,
    funext fun j => by simpa only [Nat.one_mul] using hcell 1 (by decide) j,
    funext fun j => hcell 2 (by decide) j, funext fun j => hcell 3 (by decide) j,
    funext fun j => hcell 4 (by decide) j, funext fun j => hcell 5 (by decide) j,
    funext fun j => hcell 6 (by decide) j, funext fun u => ?_⟩
  split_ifs with hu
  · rw [Function.update_of_ne]
    intro haddr
    have : (k + 1) * nodeCount n ≤ 7 * nodeCount n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · rfl

/-! ### High-level `Memory.Prog` AVL Euler-tour & HLT Operations -/

/-- `recomputeNodeP ![lb, nodeN, n, id]`: updates `height`, `sz`, and `mask` of `id`. -/
@[expose] def recomputeNodeP (d : Fin 4 → ℕ) : Memory.Prog Unit := do
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let hL ← Memory.read (d 0 + 3 * d 1 + l)
  let hR ← Memory.read (d 0 + 3 * d 1 + r)
  let sL ← Memory.read (d 0 + 4 * d 1 + l)
  let sR ← Memory.read (d 0 + 4 * d 1 + r)
  let mL ← Memory.read (d 0 + 5 * d 1 + l)
  let mR ← Memory.read (d 0 + 5 * d 1 + r)
  let ow ← Memory.read (d 0 + 6 * d 1 + d 3)
  Memory.write (d 0 + 3 * d 1 + d 3) ((if hL < hR then hR else hL) + 1)
  Memory.write (d 0 + 4 * d 1 + d 3) (if d 2 < d 3 then sL + sR else sL + sR + 1)
  Memory.write (d 0 + 5 * d 1 + d 3) ((mL ||| mR) ||| ow)

/-- Pointer-rewiring prefix shared by `rotLeftP` (`aF = 0, bF = 1`) and `rotRightP`
(`aF = 1, bF = 0`). -/
@[expose] def rotPreP (aF bF : ℕ) (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← Memory.read (d 0 + bF * d 1 + d 3)
  let b ← Memory.read (d 0 + aF * d 1 + y)
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  Memory.write (d 0 + bF * d 1 + d 3) b
  if 0 < b then Memory.write (d 0 + 2 * d 1 + b) (d 3) else pure ()
  Memory.write (d 0 + aF * d 1 + y) (d 3)
  Memory.write (d 0 + 2 * d 1 + d 3) y
  Memory.write (d 0 + 2 * d 1 + y) p
  if 0 < p then do
    let pL ← Memory.read (d 0 + p)
    if pL = d 3 then Memory.write (d 0 + p) y else Memory.write (d 0 + d 1 + p) y
  else pure ()
  pure y

/-- `rotLeftP ![lb, nodeN, n, id]`: single left rotation at `id`, returning new root `y`. -/
@[expose] def rotLeftP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← rotPreP 0 1 d
  recomputeNodeP ![d 0, d 1, d 2, d 3]
  recomputeNodeP ![d 0, d 1, d 2, y]
  pure y

/-- `rotRightP ![lb, nodeN, n, id]`: single right rotation at `id`, returning new root `y`. -/
@[expose] def rotRightP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← rotPreP 1 0 d
  recomputeNodeP ![d 0, d 1, d 2, d 3]
  recomputeNodeP ![d 0, d 1, d 2, y]
  pure y

/-- `rebalanceP ![lb, nodeN, n, id]`: local AVL rebalance at `id`, returning new subtree root. -/
@[expose] def rebalanceP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  recomputeNodeP d
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let hL ← Memory.read (d 0 + 3 * d 1 + l)
  let hR ← Memory.read (d 0 + 3 * d 1 + r)
  if hL + 1 < hR then do
    let rL ← Memory.read (d 0 + r)
    let rR ← Memory.read (d 0 + d 1 + r)
    let hrL ← Memory.read (d 0 + 3 * d 1 + rL)
    let hrR ← Memory.read (d 0 + 3 * d 1 + rR)
    if hrR < hrL then do
      let _ ← rotRightP ![d 0, d 1, d 2, r]
      rotLeftP d
    else rotLeftP d
  else if hR + 1 < hL then do
    let lL ← Memory.read (d 0 + l)
    let lR ← Memory.read (d 0 + d 1 + l)
    let hlL ← Memory.read (d 0 + 3 * d 1 + lL)
    let hlR ← Memory.read (d 0 + 3 * d 1 + lR)
    if hlL < hlR then do
      let _ ← rotLeftP ![d 0, d 1, d 2, l]
      rotRightP d
    else rotRightP d
  else pure (d 3)

/-- One parent-pointer hop for `findRootP`. -/
@[expose] def findRootStepP (d : (Fin 4 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (_, p)) := d
  do
  let gp ← Memory.read (env 0 + 2 * env 1 + p)
  pure (p, gp)

/-- `findRootP ![lb, nodeN, n, x]`: read-only parent walk returning the root of `x`'s tree. -/
@[expose] def findRootP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  let res ← boundedWhile (fun _ st => 0 < st.2) findRootStepP d (3 * d 2 + 1) (d 3, p)
  pure res.1

/-- One descent step for `findFlaggedP` (`d.1 = ![lb, nodeN, n, root, bit]`, state `(cur, active)`).
-/
@[expose] def findFlaggedStepP (d : (Fin 5 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (cur, _)) := d
  do
  let l ← Memory.read (env 0 + cur)
  let mL ← Memory.read (env 0 + 5 * env 1 + l)
  if 0 < (mL &&& env 4) then pure (l, 1)
  else do
    let ow ← Memory.read (env 0 + 6 * env 1 + cur)
    if 0 < (ow &&& env 4) then pure (cur, 0)
    else do
      let r ← Memory.read (env 0 + env 1 + cur)
      pure (r, 1)

/-- `findFlaggedP ![lb, nodeN, n, root, bit]`: read-only descent to a node with `bit` set in
`ownMask`. -/
@[expose] def findFlaggedP (d : Fin 5 → ℕ) : Memory.Prog ℕ := do
  let res ← boundedWhile (fun _ st => 0 < st.2) findFlaggedStepP d (3 * d 2 + 1) (d 3, 1)
  pure res.1

/-- One mask-refresh step for `updateAncestorsP`. -/
@[expose] def updateAncStepP (d : (Fin 4 → ℕ) × ℕ) : Memory.Prog ℕ := do
  let l ← Memory.read (d.1 0 + d.2)
  let r ← Memory.read (d.1 0 + d.1 1 + d.2)
  let mL ← Memory.read (d.1 0 + 5 * d.1 1 + l)
  let mR ← Memory.read (d.1 0 + 5 * d.1 1 + r)
  let ow ← Memory.read (d.1 0 + 6 * d.1 1 + d.2)
  Memory.write (d.1 0 + 5 * d.1 1 + d.2) ((mL ||| mR) ||| ow)
  Memory.read (d.1 0 + 2 * d.1 1 + d.2)

/-- `updateAncestorsP ![lb, nodeN, n, id]`: walks up from `id` refreshing `mask`. -/
@[expose] def updateAncestorsP (d : Fin 4 → ℕ) : Memory.Prog Unit := do
  let _ ← boundedWhile (fun _ cur => 0 < cur) updateAncStepP d (3 * d 2 + 1) (d 3)
  pure ()

/-- Right-spine descent step for `joinP` (`d.1 = (lb, nodeN, n, hTarget)`, state `(c, p, hc)`). -/
@[expose] def joinDescRStepP (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) :=
  let ((lb, nodeN, _, _), (cur, _, _)) := d
  do
  let nxt ← Memory.read (lb + nodeN + cur)
  let hn ← Memory.read (lb + 3 * nodeN + nxt)
  pure (nxt, cur, hn)

/-- Left-spine descent step for `joinP` (`d.1 = (lb, nodeN, n, hTarget)`, state `(c, p, hc)`). -/
@[expose] def joinDescLStepP (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) :=
  let ((lb, nodeN, _, _), (cur, _, _)) := d
  do
  let nxt ← Memory.read (lb + cur)
  let hn ← Memory.read (lb + 3 * nodeN + nxt)
  pure (nxt, cur, hn)

/-- Rebalancing ascent step for `joinP` (`d.1 = ![lb, nodeN, n]`, state `(cur, lastRoot)`). -/
@[expose] def joinAscStepP (d : (Fin 3 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (cur, _)) := d
  do
  let nr ← rebalanceP ![env 0, env 1, env 2, cur]
  let gp ← Memory.read (env 0 + 2 * env 1 + nr)
  pure (gp, nr)

/-- Splice helper shared by all 3 branches of `joinP`: links `m`'s children `(L, R)` and parent
`par`, updates child parent pointers, and recomputes `m`'s metadata. -/
@[expose] def joinLinkBlockP (d : Fin 7 → ℕ) : Memory.Prog Unit := do
  Memory.write (d 0 + d 4) (d 3)
  Memory.write (d 0 + d 1 + d 4) (d 5)
  Memory.write (d 0 + 2 * d 1 + d 4) (d 6)
  let _ ← (if 0 < d 3 then Memory.write (d 0 + 2 * d 1 + d 3) (d 4) else pure ())
  let _ ← (if 0 < d 5 then Memory.write (d 0 + 2 * d 1 + d 5) (d 4) else pure ())
  recomputeNodeP ![d 0, d 1, d 2, d 4]

/-- `joinP ![lb, nodeN, n, A, m, B]`: joins balanced AVL trees `A` and `B` around isolated node `m`,
returning the new balanced root in `O(1 + |h(A) - h(B)|)` memory operations. -/
@[expose] def joinP (d : Fin 6 → ℕ) : Memory.Prog ℕ := do
  let hA ← Memory.read (d 0 + 3 * d 1 + d 3)
  let hB ← Memory.read (d 0 + 3 * d 1 + d 5)
  if hB + 1 < hA then do
    let desc ← boundedWhile (fun (_, _, _, hT) (_, _, hc) => hT < hc) joinDescRStepP
      (d 0, d 1, d 2, hB + 1) (3 * d 2 + 1) (d 3, 0, hA)
    let (c, p, _) := desc
    joinLinkBlockP ![d 0, d 1, d 2, c, d 4, d 5, p]
    Memory.write (d 0 + d 1 + p) (d 4)
    let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (p, p)
    pure asc.2
  else if hA + 1 < hB then do
    let desc ← boundedWhile (fun (_, _, _, hT) (_, _, hc) => hT < hc) joinDescLStepP
      (d 0, d 1, d 2, hA + 1) (3 * d 2 + 1) (d 5, 0, hB)
    let (c, p, _) := desc
    joinLinkBlockP ![d 0, d 1, d 2, d 3, d 4, c, p]
    Memory.write (d 0 + p) (d 4)
    let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (p, p)
    pure asc.2
  else do
    joinLinkBlockP ![d 0, d 1, d 2, d 3, d 4, d 5, 0]
    pure (d 4)

/-- Bottom-up split step (`d.1 = ![lb, nodeN, n]`, state `(L, R, cur, p)`). -/
@[expose] def splitAtStepP (d : (Fin 3 → ℕ) × (ℕ × ℕ × ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ × ℕ × ℕ) :=
  let (env, (sL, sR, cur, p)) := d
  do
  let gp ← Memory.read (env 0 + 2 * env 1 + p)
  let pL ← Memory.read (env 0 + p)
  let pR ← Memory.read (env 0 + env 1 + p)
  Memory.write (env 0 + p) 0
  Memory.write (env 0 + env 1 + p) 0
  Memory.write (env 0 + 2 * env 1 + p) 0
  if cur = pR then do
    let _ ← (if 0 < pL then Memory.write (env 0 + 2 * env 1 + pL) 0 else pure ())
    let l' ← joinP ![env 0, env 1, env 2, pL, p, sL]
    pure (l', sR, p, gp)
  else do
    let _ ← (if 0 < pR then Memory.write (env 0 + 2 * env 1 + pR) 0 else pure ())
    let r' ← joinP ![env 0, env 1, env 2, sR, p, pR]
    pure (sL, r', p, gp)

/-- `splitAtP ![lb, nodeN, n, x]`: isolates `x` and splits its AVL tree into `(L, R)` in
`O(h)` memory operations via telescoping `joinP`. -/
@[expose] def splitAtP (d : Fin 4 → ℕ) : Memory.Prog (ℕ × ℕ) := do
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  let _ ← (if 0 < l then Memory.write (d 0 + 2 * d 1 + l) 0 else pure ())
  let _ ← (if 0 < r then Memory.write (d 0 + 2 * d 1 + r) 0 else pure ())
  Memory.write (d 0 + d 3) 0
  Memory.write (d 0 + d 1 + d 3) 0
  Memory.write (d 0 + 2 * d 1 + d 3) 0
  let res ← boundedWhile (fun _ (_, _, _, p) => 0 < p) splitAtStepP
    ![d 0, d 1, d 2] (3 * d 2 + 1) (l, r, d 3, p)
  let (resL, resR, _, _) := res
  pure (resL, resR)

/-- Rightmost-node walk step for `join2P`. -/
@[expose] def rightmostStepP (d : (Fin 3 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (_, cur)) := d
  do
  let rr ← Memory.read (env 0 + env 1 + cur)
  pure (cur, rr)

/-- `join2P ![lb, nodeN, n, A, B]`: joins balanced AVL trees `A` and `B` without a middle node. -/
@[expose] def join2P (d : Fin 5 → ℕ) : Memory.Prog ℕ := do
  if d 3 = 0 then pure (d 4)
  else if d 4 = 0 then pure (d 3)
  else do
    let r0 ← Memory.read (d 0 + d 1 + d 3)
    let rm ← boundedWhile (fun _ st => 0 < st.2) rightmostStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (d 3, r0)
    let sp ← splitAtP ![d 0, d 1, d 2, rm.1]
    joinP ![d 0, d 1, d 2, sp.1, rm.1, d 4]

/-! ## Part 4: Pure `Memory.State` Verification of AVL Operations, Euler-Tour Forests & HLT -/

/-- A non-empty `NodeTree` has duplicate-free inorder traversal iff its root is absent from both
subtrees and the subtrees are duplicate-free and disjoint. -/
theorem NodeTree.nodup_node_iff {id : ℕ} {l r : NodeTree} :
    (NodeTree.node id l r).inorder.Nodup ↔
      id ∉ l.inorder ∧ id ∉ r.inorder ∧ l.inorder.Nodup ∧ r.inorder.Nodup ∧
        ∀ a ∈ l.inorder, a ∉ r.inorder := by
  rw [NodeTree.inorder, List.nodup_append, List.nodup_append]
  constructor
  · rintro ⟨⟨hl, _, h1⟩, hr, h2⟩
    refine ⟨fun h => h1 id h id (List.mem_singleton_self id) rfl,
      fun h => h2 id (List.mem_append_right _ (List.mem_singleton_self id)) id h rfl, hl, hr,
      fun a ha har => h2 a (List.mem_append_left _ ha) a har rfl⟩
  · rintro ⟨hnl, hnr, hl, hr, hlr⟩
    refine ⟨⟨hl, List.nodup_singleton id, fun a ha b hb h => by
        simp only [List.mem_singleton] at hb; subst hb; subst h; exact hnl ha⟩, hr,
      fun a ha b hb h => by
        subst h; rw [List.mem_append] at ha
        rcases ha with hal | har
        · exact hlr a hal hb
        · simp only [List.mem_singleton] at har; subst har; exact hnr hb⟩

/-- The stored height at the root of a matching `NodeTree` equals `t.ht`. -/
theorem NodeTree.Matches.root_height {n : ℕ} {M : LevelMem n} {par : ℕ} {t : NodeTree}
    (hnil : M.NilZero) (hm : t.Matches n M par) : M.height t.root = t.ht := by
  cases t with
  | nil => exact hnil.height0
  | node _ _ _ => obtain ⟨_, _, _, _, _, hH, _, _, _, _⟩ := hm; exact hH

/-- The stored vertex count at the root of a matching `NodeTree` equals `t.vertCount n`. -/
theorem NodeTree.Matches.root_sz {n : ℕ} {M : LevelMem n} {par : ℕ} {t : NodeTree}
    (hnil : M.NilZero) (hm : t.Matches n M par) : M.sz t.root = t.vertCount n := by
  cases t with
  | nil => exact hnil.sz0
  | node _ _ _ => obtain ⟨_, _, _, _, _, _, hS, _, _, _⟩ := hm; exact hS

private theorem NodeTree.Matches.root_mask {n : ℕ} {M : LevelMem n} {par : ℕ} {t : NodeTree}
    (hnil : M.NilZero) (hm : t.Matches n M par) : M.mask t.root = t.aggMask M.ownMask := by
  cases t with
  | nil => exact hnil.mask0
  | node _ _ _ => obtain ⟨_, _, _, _, _, _, _, hM, _, _⟩ := hm; exact hM

/-- The root ID of a matching `NodeTree` is strictly less than `nodeCount n`. -/
theorem NodeTree.Matches.root_lt_nodeCount {n : ℕ} {M : LevelMem n} {par : ℕ}
    {t : NodeTree} (hm : t.Matches n M par) : t.root < nodeCount n := by
  cases t with
  | nil => simp only [NodeTree.root, nodeCount]; omega
  | node _ _ _ => obtain ⟨_, h2, _⟩ := hm; simp only [NodeTree.root, nodeCount]; omega

/-- Every node ID in a matching `NodeTree` lies in `[1, 3 * n]`. -/
theorem NodeTree.Matches.mem_bounds {n : ℕ} {M : LevelMem n} {par : ℕ} {t : NodeTree}
    (hm : t.Matches n M par) {y : ℕ} (hy : y ∈ t.inorder) : 1 ≤ y ∧ y ≤ 3 * n := by
  induction t generalizing par with
  | nil => simp [NodeTree.inorder] at hy
  | node z l r ihl ihr =>
    obtain ⟨h1, h2, _, _, _, _, _, _, hml, hmr⟩ := hm
    simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hy
    rcases hy with (hl | rfl) | hr
    · exact ihl hml hl
    · exact ⟨h1, h2⟩
    · exact ihr hmr hr

/-- `NodeTree.Matches` depends only on the fields of nodes present in `t.inorder`. -/
theorem NodeTree.Matches.congr {n : ℕ} {M₁ M₂ : LevelMem n} {par : ℕ} {t : NodeTree}
    (h : ∀ x ∈ t.inorder,
      M₂.left x = M₁.left x ∧ M₂.right x = M₁.right x ∧ M₂.parent x = M₁.parent x ∧
      M₂.height x = M₁.height x ∧ M₂.sz x = M₁.sz x ∧ M₂.mask x = M₁.mask x ∧
      M₂.ownMask x = M₁.ownMask x)
    (hm : t.Matches n M₁ par) : t.Matches n M₂ par := by
  induction t generalizing par with
  | nil => trivial
  | node x l r ihl ihr =>
    obtain ⟨h1, h2, hL, hR, hP, hH, hS, hM, hml, hmr⟩ := hm
    obtain ⟨hxL, hxR, hxP, hxH, hxS, hxM, _⟩ := h x (by simp [NodeTree.inorder])
    have hagg : ∀ t' : NodeTree, (∀ y ∈ t'.inorder, M₂.ownMask y = M₁.ownMask y) →
        t'.aggMask M₂.ownMask = t'.aggMask M₁.ownMask := by
      intro t' ht'
      induction t' with
      | nil => rfl
      | node z tl tr ihtl ihtr =>
        simp only [NodeTree.aggMask]
        rw [ihtl (fun y hy => ht' y (by simp [NodeTree.inorder, hy])),
            ht' z (by simp [NodeTree.inorder]),
            ihtr (fun y hy => ht' y (by simp [NodeTree.inorder, hy]))]
    refine ⟨h1, h2, hxL.trans hL, hxR.trans hR, hxP.trans hP, hxH.trans hH, hxS.trans hS,
      ?_, ihl (fun y hy => h y (by simp [NodeTree.inorder, hy])) hml,
      ihr (fun y hy => h y (by simp [NodeTree.inorder, hy])) hmr⟩
    rw [hxM, hM]
    exact (hagg (.node x l r) fun y hy => by
      obtain ⟨_, _, _, _, _, _, hyO⟩ := h y hy; exact hyO).symm

private theorem LevelMem.matches_setF_of_notMem {n k i v par : ℕ} {M : LevelMem n} {t : NodeTree}
    (hk : k < 6) (hi : i ∉ t.inorder) (hm : t.Matches n M par) :
    t.Matches n (M.setF k i v) par := by
  apply NodeTree.Matches.congr _ hm
  intro y hy
  have hne : y ≠ i := fun h => hi (h ▸ hy)
  simp [LevelMem.setF, hne, show k ≠ 6 by omega]

private theorem LevelMem.matches_setF_parent_root {n par par' : ℕ} {M : LevelMem n} {t : NodeTree}
    (ht : t ≠ .nil) (hnd : t.inorder.Nodup) (hm : t.Matches n M par) :
    t.Matches n (M.setF 2 t.root par') par' := by
  cases t with
  | nil => exact absurd rfl ht
  | node id l r =>
    obtain ⟨h1, h2, hL, hR, _, hH, hS, hM, hml, hmr⟩ := hm
    obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
    have hown : (M.setF 2 id par').ownMask = M.ownMask := rfl
    refine ⟨h1, h2, by simp [NodeTree.root, LevelMem.setF, hL],
      by simp [NodeTree.root, LevelMem.setF, hR],
      by simp [NodeTree.root, LevelMem.setF],
      by simp [NodeTree.root, LevelMem.setF, hH],
      by simp [NodeTree.root, LevelMem.setF, hS],
      by simp only [NodeTree.root]; rw [hown]; simp [LevelMem.setF, hM],
      LevelMem.matches_setF_of_notMem (by decide) hnl hml,
      LevelMem.matches_setF_of_notMem (by decide) hnr hmr⟩

private theorem NodeTree.aggMask_le_three {own : ℕ → ℕ} (hown : ∀ i, own i ≤ 3) (t : NodeTree) :
    t.aggMask own ≤ 3 := by
  induction t with
  | nil => simp [NodeTree.aggMask]
  | node x l r ihl ihr =>
    simp only [NodeTree.aggMask]
    have hlt4 : ∀ u v, u ≤ 3 → v ≤ 3 → u ||| v ≤ 3 := fun u v hu hv => by
      have := Nat.or_lt_two_pow (x := u) (y := v) (n := 2) (by omega) (by omega); omega
    exact hlt4 _ _ (hlt4 _ _ ihl (hown x)) ihr

/-- Framing predicate on raw memory `ℕ → ℕ`: `m₂` differs from `m₁` only on structural node fields
`k < 6` of nodes in `S` at level `ℓ`. -/
@[expose] def OnlyModNodes (base n ℓ : ℕ) (S : List ℕ) (m₁ m₂ : ℕ → ℕ) : Prop :=
  ∀ a, m₂ a ≠ m₁ a → ∃ k < 6, ∃ i ∈ S, a = levelBase base n ℓ + k * nodeCount n + i

/-- Reflexivity of `OnlyModNodes`. -/
theorem OnlyModNodes.refl {base n ℓ : ℕ} {S : List ℕ} (m : ℕ → ℕ) :
    OnlyModNodes base n ℓ S m m := fun _ h => absurd rfl h

private theorem OnlyModNodes.of_update {base n ℓ k i v : ℕ} {S : List ℕ} {m : ℕ → ℕ}
    (hk : k < 6) (hi : i ∈ S) :
    OnlyModNodes base n ℓ S m (Function.update m (levelBase base n ℓ + k * nodeCount n + i) v) := by
  intro a hne
  by_cases ha : a = levelBase base n ℓ + k * nodeCount n + i
  · exact ⟨k, hk, i, hi, ha⟩
  · exact absurd (Function.update_of_ne ha ..) hne

/-- Transitivity of `OnlyModNodes`, concatenating modified node lists. -/
theorem OnlyModNodes.trans {base n ℓ : ℕ} {S₁ S₂ : List ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁ : OnlyModNodes base n ℓ S₁ m₁ m₂) (h₂ : OnlyModNodes base n ℓ S₂ m₂ m₃) :
    OnlyModNodes base n ℓ (S₁ ++ S₂) m₁ m₃ := by
  intro a hne
  by_cases h12 : m₂ a = m₁ a
  · rw [← h12] at hne
    obtain ⟨k, hk, i, hi, ha⟩ := h₂ a hne
    exact ⟨k, hk, i, List.mem_append_right S₁ hi, ha⟩
  · obtain ⟨k, hk, i, hi, ha⟩ := h₁ a h12
    exact ⟨k, hk, i, List.mem_append_left S₂ hi, ha⟩

/-- Monotonicity of `OnlyModNodes` under node-list inclusion. -/
theorem OnlyModNodes.mono {base n ℓ : ℕ} {S₁ S₂ : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hsub : ∀ i ∈ S₁, i ∈ S₂) (h : OnlyModNodes base n ℓ S₁ m₁ m₂) :
    OnlyModNodes base n ℓ S₂ m₁ m₂ := by
  intro a ha
  obtain ⟨k, hk, i, hi, hEq⟩ := h a ha
  exact ⟨k, hk, i, hsub i hi, hEq⟩

/-- `OnlyModNodes` preserves `Matches` for any tree disjoint from `S`. -/
theorem OnlyModNodes.preserves_tree {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    {t : NodeTree} {par : ℕ} (hS : ∀ i ∈ S, i < nodeCount n) (hdisj : ∀ i ∈ t.inorder, i ∉ S)
    (hmod : OnlyModNodes base n ℓ S m₁ m₂) (hm : t.Matches n (LevelMem.ofMem n base ℓ m₁) par) :
    t.Matches n (LevelMem.ofMem n base ℓ m₂) par := by
  apply NodeTree.Matches.congr _ hm
  intro i hi
  have hiN : i < nodeCount n := by have := (hm.mem_bounds hi).2; unfold nodeCount; omega
  have hcell : ∀ k < 7, m₂ (levelBase base n ℓ + k * nodeCount n + i) =
      m₁ (levelBase base n ℓ + k * nodeCount n + i) := fun k _ => by
    by_contra hne
    obtain ⟨_, _, j, hj, hEq⟩ := hmod _ hne
    obtain ⟨_, rfl⟩ := field_addr_inj hiN (hS j hj) hEq
    exact hdisj i hi hj
  simp only [LevelMem.ofMem, hiN, ↓reduceIte]
  exact ⟨by simpa only [Nat.zero_mul, Nat.add_zero] using hcell 0 (by decide),
    by simpa only [Nat.one_mul] using hcell 1 (by decide),
    hcell 2 (by decide), hcell 3 (by decide), hcell 4 (by decide),
    hcell 5 (by decide), hcell 6 (by decide)⟩

/-- `OnlyModNodes` preserves `NilZero` whenever `0 ∉ S`. -/
theorem OnlyModNodes.preserves_nilZero {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (h0 : 0 ∉ S) (hmod : OnlyModNodes base n ℓ S m₁ m₂)
    (hnil : (LevelMem.ofMem n base ℓ m₁).NilZero) :
    (LevelMem.ofMem n base ℓ m₂).NilZero := by
  have h0N : 0 < nodeCount n := by unfold nodeCount; omega
  have hcell : ∀ k < 7, m₂ (levelBase base n ℓ + k * nodeCount n + 0) =
      m₁ (levelBase base n ℓ + k * nodeCount n + 0) := fun k _ => by
    by_contra hne
    obtain ⟨_, _, j, hj, hEq⟩ := hmod _ hne
    obtain ⟨_, rfl⟩ := field_addr_inj h0N (hS j hj) hEq
    exact h0 hj
  obtain ⟨h0', h1', h2', h3', h4', h5', h6'⟩ := hnil
  simp only [LevelMem.ofMem, h0N, ↓reduceIte] at h0' h1' h2' h3' h4' h5' h6'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte, Nat.add_zero] at h0' ⊢
    have := hcell 0 (by decide); simp only [Nat.zero_mul, Nat.add_zero] at this; rw [this, h0']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]
    have := hcell 1 (by decide); simp only [Nat.one_mul] at this; rw [this, h1']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]; rw [hcell 2 (by decide), h2']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]; rw [hcell 3 (by decide), h3']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]; rw [hcell 4 (by decide), h4']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]; rw [hcell 5 (by decide), h5']
  · simp only [LevelMem.ofMem, h0N, ↓reduceIte]; rw [hcell 6 (by decide), h6']

/-- `OnlyModNodes` leaves the `ownMask` array (field `6`) unchanged. -/
theorem OnlyModNodes.preserves_ownMask {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    (LevelMem.ofMem n base ℓ m₂).ownMask = (LevelMem.ofMem n base ℓ m₁).ownMask := by
  funext i; simp only [LevelMem.ofMem]
  split_ifs with hiN
  · by_contra hne
    obtain ⟨k, hk, j, hj, hEq⟩ := hmod _ hne
    have := (field_addr_inj hiN (hS j hj) hEq).1; omega
  · rfl

/-- `OnlyModNodes` leaves the non-tree adjacency-list head array unchanged. -/
theorem OnlyModNodes.preserves_ntHead {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    (LevelMem.ofMem n base ℓ m₂).ntHead = (LevelMem.ofMem n base ℓ m₁).ntHead := by
  funext v; simp only [LevelMem.ofMem]
  split_ifs with hv
  · by_contra hne
    obtain ⟨k, hk, j, hj, hEq⟩ := hmod _ hne
    have hlt : k * nodeCount n + j < 7 * nodeCount n := by
      have : (k + 1) * nodeCount n ≤ 7 * nodeCount n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; have := hS j hj; omega
    omega
  · rfl

/-- `OnlyModNodes` leaves every memory cell outside level `ℓ` unchanged. -/
theorem OnlyModNodes.preserves_outside_level {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) {a : ℕ}
    (ha : a < levelBase base n ℓ ∨ levelBase base n ℓ + levelStride n ≤ a) : m₂ a = m₁ a := by
  by_contra hne
  obtain ⟨k, hk, i, hi, rfl⟩ := hmod a hne
  have := field_addr_lt_levelStride (by omega : k < 7) (hS i hi); omega

/-- Any `OnlyModNodes` update at a valid level `ℓ ≤ Nat.log 2 n` lies inside the `holmSpace`
arena footprint. -/
theorem OnlyModNodes.to_modifies {base n mCap ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hn : 0 < n) (hℓ : ℓ ≤ Nat.log 2 n) (hS : ∀ i ∈ S, i < nodeCount n)
    (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    Modifies (Block.mk base (holmSpace n mCap)).footprint m₁ m₂ := by
  intro a ha
  by_contra hne
  obtain ⟨k, hk, i, hi, rfl⟩ := hmod a hne
  have h1 := field_addr_lt_levelStride (by omega : k < 7) (hS i hi)
  have h2 := level_end_le_slotBase (base := base) hℓ
  have h3 := edgeBase_add_edges_le_space (n := n) (mCap := mCap) (base := base) hn
  unfold edgeBase levelBase at *
  exact ha (Block.mem_footprint.mpr (by dsimp only [Block.Owns]; omega))

private theorem OnlyModNodes.ofMem_eq_of_notMem {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) {j : ℕ} (hj : j ∉ S) :
    (LevelMem.ofMem n base ℓ m₂).left j = (LevelMem.ofMem n base ℓ m₁).left j ∧
    (LevelMem.ofMem n base ℓ m₂).right j = (LevelMem.ofMem n base ℓ m₁).right j ∧
    (LevelMem.ofMem n base ℓ m₂).parent j = (LevelMem.ofMem n base ℓ m₁).parent j ∧
    (LevelMem.ofMem n base ℓ m₂).height j = (LevelMem.ofMem n base ℓ m₁).height j ∧
    (LevelMem.ofMem n base ℓ m₂).sz j = (LevelMem.ofMem n base ℓ m₁).sz j ∧
    (LevelMem.ofMem n base ℓ m₂).mask j = (LevelMem.ofMem n base ℓ m₁).mask j ∧
    (LevelMem.ofMem n base ℓ m₂).ownMask j = (LevelMem.ofMem n base ℓ m₁).ownMask j := by
  by_cases hjN : j < nodeCount n
  · have hcell : ∀ k < 7, m₂ (levelBase base n ℓ + k * nodeCount n + j) =
        m₁ (levelBase base n ℓ + k * nodeCount n + j) := fun k _ => by
      by_contra hne
      obtain ⟨_, _, i, hi, hEq⟩ := hmod _ hne
      obtain ⟨_, rfl⟩ := field_addr_inj hjN (hS i hi) hEq
      exact hj hi
    simp only [LevelMem.ofMem, hjN, ↓reduceIte]
    exact ⟨by simpa only [Nat.zero_mul, Nat.add_zero] using hcell 0 (by decide),
      by simpa only [Nat.one_mul] using hcell 1 (by decide),
      hcell 2 (by decide), hcell 3 (by decide), hcell 4 (by decide),
      hcell 5 (by decide), hcell 6 (by decide)⟩
  · simp [LevelMem.ofMem, hjN]

/-- Parent-child link invariant for rotations at level `ℓ`. -/
private def ParentLink (n : ℕ) (M : LevelMem n) (par : ℕ) (t : NodeTree) (isLeft : Bool) : Prop :=
  par = 0 ∨ (1 ≤ par ∧ par ≤ 3 * n ∧ par ∉ t.inorder ∧
    (if isLeft then M.left par = t.root else M.right par = t.root ∧ M.left par ∉ t.inorder))

private theorem field_addr_lt_frontier {base n ℓ : ℕ} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (k : ℕ) (hk : k < 7) (i : ℕ) (hi : i < nodeCount n) :
    levelBase base n ℓ + k * nodeCount n + i < s.frontier := by
  have := field_addr_lt_levelStride (n := n) hk hi; omega

private theorem mem_left_of_ofMem {base n ℓ i v : ℕ} {m : ℕ → ℕ}
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).left i = v) :
    m (levelBase base n ℓ + i) = v := by
  simpa only [LevelMem.ofMem, hi, ↓reduceIte] using h

private theorem mem_right_of_ofMem {base n ℓ i v : ℕ} {m : ℕ → ℕ}
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).right i = v) :
    m (levelBase base n ℓ + nodeCount n + i) = v := by
  simpa only [LevelMem.ofMem, hi, ↓reduceIte] using h

private theorem mem_parent_of_ofMem {base n ℓ i v : ℕ} {m : ℕ → ℕ}
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).parent i = v) :
    m (levelBase base n ℓ + 2 * nodeCount n + i) = v := by
  simpa only [LevelMem.ofMem, hi, ↓reduceIte] using h

private theorem mem_height_of_matches {base n ℓ par : ℕ} {m : ℕ → ℕ} {t : NodeTree}
    (hnil : (LevelMem.ofMem n base ℓ m).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ m) par) :
    m (levelBase base n ℓ + 3 * nodeCount n + t.root) = t.ht := by
  have hN := hm.root_lt_nodeCount; have := hm.root_height hnil
  simpa only [LevelMem.ofMem, hN, ↓reduceIte] using this

private theorem mem_mask_of_matches {base n ℓ par : ℕ} {m : ℕ → ℕ} {t : NodeTree}
    (hnil : (LevelMem.ofMem n base ℓ m).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ m) par) :
    m (levelBase base n ℓ + 5 * nodeCount n + t.root) =
      t.aggMask (LevelMem.ofMem n base ℓ m).ownMask := by
  have hN := hm.root_lt_nodeCount; have := hm.root_mask hnil
  simpa only [LevelMem.ofMem, hN, ↓reduceIte] using this

private theorem mem_ownMask_ofMem {base n ℓ i : ℕ} {m : ℕ → ℕ} (hi : i < nodeCount n) :
    m (levelBase base n ℓ + 6 * nodeCount n + i) = (LevelMem.ofMem n base ℓ m).ownMask i := by
  simp only [LevelMem.ofMem, hi, ↓reduceIte]

private theorem root_mem_inorder_of_ne_zero {t : NodeTree} (h : t.root ≠ 0) :
    t.root ∈ t.inorder := by
  cases t with
  | nil => exact absurd rfl h
  | node _ _ _ => simp [NodeTree.root, NodeTree.inorder]

private theorem onlyModNodes_write3 {base n ℓ x v0 v1 v2 : ℕ} {m : ℕ → ℕ} :
    OnlyModNodes base n ℓ [x] m
      (Function.update (Function.update (Function.update m
        (levelBase base n ℓ + x) v0)
        (levelBase base n ℓ + nodeCount n + x) v1)
        (levelBase base n ℓ + 2 * nodeCount n + x) v2) := by
  have h0 : OnlyModNodes base n ℓ [x] m (Function.update m (levelBase base n ℓ + x) v0) := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      OnlyModNodes.of_update (base := base) (n := n) (ℓ := ℓ) (k := 0) (v := v0) (m := m)
        (by decide) (List.mem_singleton.mpr rfl)
  have h1 : OnlyModNodes base n ℓ [x] (Function.update m (levelBase base n ℓ + x) v0)
      (Function.update (Function.update m (levelBase base n ℓ + x) v0)
        (levelBase base n ℓ + nodeCount n + x) v1) := by
    simpa only [Nat.one_mul] using
      OnlyModNodes.of_update (base := base) (n := n) (ℓ := ℓ) (k := 1) (v := v1) (by decide)
        (List.mem_singleton.mpr rfl)
  exact ((h0.trans h1).trans
    (OnlyModNodes.of_update (by decide) (List.mem_singleton.mpr rfl))).mono (by simp)

/-- Pure `Memory.State` specification of `recomputeNodeP` (`memoryCost = 12`). -/
private theorem recomputeNodeP_spec {w base n ℓ par id : ℕ} {l r : NodeTree} {s : Memory.State}
    (hn : 0 < n) (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left id = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right id = r.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hnotl : id ∉ l.inorder) (hnotr : id ∉ r.inorder)
    (hhl : l.ht ≤ 3 * n + 8) (hhr : r.ht ≤ 3 * n + 8)
    (hsz : l.vertCount n + r.vertCount n + 1 ≤ 4 * n + 32) :
    let p := recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]
    let s' := (Memory.spec 0).clientState s p
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    s'.frontier = s.frontier ∧
    memoryCost p s = 12 ∧
    OnlyModNodes base n ℓ [id] s.mem s'.mem ∧
    (NodeTree.node id l r).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  have hidN : id < nodeCount n := by unfold nodeCount; omega
  have hlN := hml.root_lt_nodeCount
  have hrN := hmr.root_lt_nodeCount
  have hlt := field_addr_lt_frontier hfr
  have hL' := mem_left_of_ofMem hidN hL
  have hR' := mem_right_of_ofMem hidN hR
  have hHl := mem_height_of_matches hnil hml
  have hHr := mem_height_of_matches hnil hmr
  have hSl : s.mem (levelBase base n ℓ + 4 * nodeCount n + l.root) = l.vertCount n := by
    have := hml.root_sz hnil; simpa only [LevelMem.ofMem, hlN, ↓reduceIte] using this
  have hSr : s.mem (levelBase base n ℓ + 4 * nodeCount n + r.root) = r.vertCount n := by
    have := hmr.root_sz hnil; simpa only [LevelMem.ofMem, hrN, ↓reduceIte] using this
  have hMl := mem_mask_of_matches hnil hml
  have hMr := mem_mask_of_matches hnil hmr
  have hOw := mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hidN
  have hor3 : ∀ a b, a ≤ 3 → b ≤ 3 → a ||| b ≤ 3 := fun a b ha hb => by
    have := Nat.or_lt_two_pow (x := a) (y := b) (n := 2) (by omega) (by omega); omega
  have hmask_le : (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
      r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
      (LevelMem.ofMem n base ℓ s.mem).ownMask id ≤ 3 :=
    hor3 _ _ (hor3 _ _ (NodeTree.aggMask_le_three hown l) (NodeTree.aggMask_le_three hown r))
      (hown id)
  have h_l_eq : s.mem (levelBase base n ℓ + id) = l.root := hL'
  have hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id])) := by
    let lb := levelBase base n ℓ
    let N := nodeCount n
    let sl := s.mem (lb + id)
    let sr := s.mem (lb + N + id)
    let shL := s.mem (lb + 3 * N + sl)
    let shR := s.mem (lb + 3 * N + sr)
    let ssL := s.mem (lb + 4 * N + sl)
    let ssR := s.mem (lb + 4 * N + sr)
    let smL := s.mem (lb + 5 * N + sl)
    let smR := s.mem (lb + 5 * N + sr)
    let sow := s.mem (lb + 6 * N + id)
    change lb + id < s.frontier ∧ lb + N + id < s.frontier ∧
      lb + 3 * N + sl < s.frontier ∧ lb + 3 * N + sr < s.frontier ∧
      lb + 4 * N + sl < s.frontier ∧ lb + 4 * N + sr < s.frontier ∧
      lb + 5 * N + sl < s.frontier ∧ lb + 5 * N + sr < s.frontier ∧
      lb + 6 * N + id < s.frontier ∧
      (lb + 3 * N + id < s.frontier ∧ Fits w ((if shL < shR then shR else shL) + 1)) ∧
      (lb + 4 * N + id < s.frontier ∧
        Fits w (if n < id then ssL + ssR else ssL + ssR + 1)) ∧
      (lb + 5 * N + id < s.frontier ∧ Fits w ((smL ||| smR) ||| sow)) ∧ True
    have hsl : sl = l.root := hL'
    have hsr : sr = r.root := hR'
    have hshL : shL = l.ht := by dsimp only [shL]; rw [hsl]; exact hHl
    have hshR : shR = r.ht := by dsimp only [shR]; rw [hsr]; exact hHr
    have hssL : ssL = l.vertCount n := by dsimp only [ssL]; rw [hsl]; exact hSl
    have hssR : ssR = r.vertCount n := by dsimp only [ssR]; rw [hsr]; exact hSr
    have hsmL : smL = l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask := by
      dsimp only [smL]; rw [hsl]; exact hMl
    have hsmR : smR = r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask := by
      dsimp only [smR]; rw [hsr]; exact hMr
    refine ⟨by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) id hidN,
      by simpa only [Nat.one_mul] using hlt 1 (by decide) id hidN,
      by rw [hsl]; exact hlt 3 (by decide) l.root hlN,
      by rw [hsr]; exact hlt 3 (by decide) r.root hrN,
      by rw [hsl]; exact hlt 4 (by decide) l.root hlN,
      by rw [hsr]; exact hlt 4 (by decide) r.root hrN,
      by rw [hsl]; exact hlt 5 (by decide) l.root hlN,
      by rw [hsr]; exact hlt 5 (by decide) r.root hrN,
      hlt 6 (by decide) id hidN,
      ⟨hlt 3 (by decide) id hidN, hwords.of_le (by rw [hshL, hshR]; split_ifs <;> omega)⟩,
      ⟨hlt 4 (by decide) id hidN, hwords.of_le (by rw [hssL, hssR]; split_ifs <;> omega)⟩,
      ⟨hlt 5 (by decide) id hidN, hwords.of_le (by
        rw [hsmL, hsmR, show sow = (LevelMem.ofMem n base ℓ s.mem).ownMask id from hOw]
        exact hmask_le.trans (by omega))⟩,
      trivial⟩
  have hmem_eq : ((Memory.spec 0).clientState s
      (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id])).mem =
      Function.update (Function.update (Function.update s.mem
        (levelBase base n ℓ + 3 * nodeCount n + id) (max l.ht r.ht + 1))
        (levelBase base n ℓ + 4 * nodeCount n + id)
          (l.vertCount n + (if 1 ≤ id ∧ id ≤ n then 1 else 0) + r.vertCount n))
        (levelBase base n ℓ + 5 * nodeCount n + id)
          (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
           (LevelMem.ofMem n base ℓ s.mem).ownMask id |||
           r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) := by
    let lb := levelBase base n ℓ
    let N := nodeCount n
    change Function.update (Function.update (Function.update s.mem
        (lb + 3 * N + id)
          ((if s.mem (lb + 3 * N + s.mem (lb + id)) <
              s.mem (lb + 3 * N + s.mem (lb + N + id))
            then s.mem (lb + 3 * N + s.mem (lb + N + id))
            else s.mem (lb + 3 * N + s.mem (lb + id))) + 1))
        (lb + 4 * N + id)
          (if n < id
            then s.mem (lb + 4 * N + s.mem (lb + id)) +
                 s.mem (lb + 4 * N + s.mem (lb + N + id))
            else s.mem (lb + 4 * N + s.mem (lb + id)) +
                 s.mem (lb + 4 * N + s.mem (lb + N + id)) + 1))
        (lb + 5 * N + id)
          ((s.mem (lb + 5 * N + s.mem (lb + id)) |||
            s.mem (lb + 5 * N + s.mem (lb + N + id))) |||
           s.mem (lb + 6 * N + id)) = _
    dsimp only [lb, N]
    rw [hL', hR', hHl, hHr, hSl, hSr, hMl, hMr, hOw]
    congr 1
    · congr 1
      · congr 1; split_ifs <;> omega
      · split_ifs <;> omega
    · rw [Nat.or_comm _ ((LevelMem.ofMem n base ℓ s.mem).ownMask id),
          ← Nat.or_assoc, Nat.or_comm ((LevelMem.ofMem n base ℓ s.mem).ownMask id) _]
  have hmod : OnlyModNodes base n ℓ [id] s.mem
      ((Memory.spec 0).clientState s
        (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id])).mem := by
    rw [hmem_eq]
    exact (((OnlyModNodes.of_update (by decide) (List.mem_singleton_self id)).trans
      (OnlyModNodes.of_update (by decide) (List.mem_singleton_self id))).trans
      (OnlyModNodes.of_update (by decide) (List.mem_singleton_self id))).mono (by simp)
  have hM' : LevelMem.ofMem n base ℓ
      ((Memory.spec 0).clientState s
        (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id])).mem =
      (((LevelMem.ofMem n base ℓ s.mem).setF 3 id (max l.ht r.ht + 1)).setF 4 id
        (l.vertCount n + (if 1 ≤ id ∧ id ≤ n then 1 else 0) + r.vertCount n)).setF 5 id
        (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
         (LevelMem.ofMem n base ℓ s.mem).ownMask id |||
         r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) := by
    rw [hmem_eq, LevelMem.ofMem_update_field (by decide) hidN,
        LevelMem.ofMem_update_field (by decide) hidN,
        LevelMem.ofMem_update_field (by decide) hidN]
  have hml' := hmod.preserves_tree
    (fun i hi => by simp only [List.mem_singleton] at hi; rw [hi]; exact hidN)
    (fun i hi h => by simp only [List.mem_singleton] at h; exact hnotl (h ▸ hi)) hml
  have hmr' := hmod.preserves_tree
    (fun i hi => by simp only [List.mem_singleton] at hi; rw [hi]; exact hidN)
    (fun i hi h => by simp only [List.mem_singleton] at h; exact hnotr (h ▸ hi)) hmr
  refine ⟨hv, rfl, rfl, hmod, hid1, hid2, ?_, ?_, ?_, ?_, ?_, ?_, hml', hmr'⟩
  · rw [hM']; simp [LevelMem.setF, hL]
  · rw [hM']; simp [LevelMem.setF, hR]
  · rw [hM']; simp [LevelMem.setF, hP]
  · rw [hM']; simp [LevelMem.setF, NodeTree.ht]
  · rw [hM']; simp [LevelMem.setF, NodeTree.vertCount]
  · rw [hM']; simp [LevelMem.setF, NodeTree.aggMask]

/-- Shared pointer-rewiring specification for `rotPreP aF bF` (`aF, bF < 2`, `aF ≠ bF`),
used by both `rotLeftP_spec` (`0, 1`) and `rotRightP_spec` (`1, 0`). -/
private theorem rotPreP_spec {w base n ℓ aF bF id yid bid par : ℕ} {isLeft : Bool}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (haF : aF < 2) (hbF : bF < 2)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hbid : bid ≤ 3 * n) (hpar : par ≤ 3 * n)
    (hpar_ne_id : par ≠ id) (hpar_ne_y : par ≠ yid)
    (hy_eq : s.mem (levelBase base n ℓ + bF * nodeCount n + id) = yid)
    (hb_eq : s.mem (levelBase base n ℓ + aF * nodeCount n + yid) = bid)
    (hp_eq : s.mem (levelBase base n ℓ + 2 * nodeCount n + id) = par)
    (hpl : par = 0 ∨ (if isLeft then (LevelMem.ofMem n base ℓ s.mem).left par = id
                      else (LevelMem.ofMem n base ℓ s.mem).left par ≠ id)) :
    let p := rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id]
    let s₁ := (Memory.spec 0).clientState s p
    let M1 := if bid = 0 then (LevelMem.ofMem n base ℓ s.mem).setF bF id bid
      else ((LevelMem.ofMem n base ℓ s.mem).setF bF id bid).setF 2 bid id
    let M2 := ((M1.setF aF yid id).setF 2 id yid).setF 2 yid par
    let M_pre := if par = 0 then M2 else if isLeft then M2.setF 0 par yid else M2.setF 1 par yid
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    (Memory.spec 0).clientResult s p = yid ∧
    s₁.frontier = s.frontier ∧
    memoryCost p s ≤ 12 ∧
    OnlyModNodes base n ℓ ([id, yid, bid, par].filter (· ≠ 0)) s.mem s₁.mem ∧
    LevelMem.ofMem n base ℓ s₁.mem = M_pre := by
  have hidN : id < nodeCount n := by unfold nodeCount; omega
  have hyN : yid < nodeCount n := by unfold nodeCount; omega
  have hbN : bid < nodeCount n := by unfold nodeCount; omega
  have hparN : par < nodeCount n := by unfold nodeCount; omega
  have hlt : ∀ k < 7, ∀ i < nodeCount n, levelBase base n ℓ + k * nodeCount n + i < s.frontier :=
    fun k hk i hi => by have := field_addr_lt_levelStride hk hi; omega
  set S := ([id, yid, bid, par].filter (· ≠ 0))
  have hidS : id ∈ S := by simp [S]; omega
  have hyS : yid ∈ S := by simp [S]; omega
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let m0 := Function.update s.mem (lb + bF * N + id) bid
  let m1 := if 0 < bid then Function.update m0 (lb + 2 * N + bid) id else m0
  let m2 := Function.update (Function.update (Function.update m1 (lb + aF * N + yid) id)
    (lb + 2 * N + id) yid) (lb + 2 * N + yid) par
  let M1 := if bid = 0 then (LevelMem.ofMem n base ℓ s.mem).setF bF id bid
    else ((LevelMem.ofMem n base ℓ s.mem).setF bF id bid).setF 2 bid id
  let M2 := ((M1.setF aF yid id).setF 2 id yid).setF 2 yid par
  have hM1 : LevelMem.ofMem n base ℓ m1 = M1 := by
    have hm0 : LevelMem.ofMem n base ℓ m0 = (LevelMem.ofMem n base ℓ s.mem).setF bF id bid :=
      LevelMem.ofMem_update_field (by omega) hidN
    by_cases hb0 : bid = 0
    · simp only [m1, M1, hb0, lt_self_iff_false, ↓reduceIte, hm0]
    · have hpos : 0 < bid := by omega
      simp only [m1, M1, hb0, hpos, ↓reduceIte]; rw [← hm0]
      exact LevelMem.ofMem_update_field (by decide) hbN
  have hM2 : LevelMem.ofMem n base ℓ m2 = M2 := by
    dsimp only [m2, M2]
    rw [LevelMem.ofMem_update_field (by decide) hyN,
        LevelMem.ofMem_update_field (by decide) hidN,
        LevelMem.ofMem_update_field (by omega) hyN, hM1]
  have hm2_0p : m2 (lb + par) = (LevelMem.ofMem n base ℓ s.mem).left par := by
    have : (LevelMem.ofMem n base ℓ m2).left par = (LevelMem.ofMem n base ℓ s.mem).left par := by
      rw [hM2]; dsimp only [M2, M1]; by_cases hb0 : bid = 0 <;>
        simp [hb0, LevelMem.setF, hpar_ne_id, hpar_ne_y]
    simpa only [LevelMem.ofMem, hparN, ↓reduceIte] using this
  have hmod_m1 : OnlyModNodes base n ℓ S s.mem m1 := by
    have hm0' : OnlyModNodes base n ℓ S s.mem m0 := OnlyModNodes.of_update (by omega) hidS
    dsimp only [m1]; split_ifs with hb0
    · have hbS : bid ∈ S := by simp [S]; omega
      exact (hm0'.trans (OnlyModNodes.of_update (by decide) hbS)).mono fun i hi => by
        simp only [List.mem_append] at hi; rcases hi with h | h <;> exact h
    · exact hm0'
  have hmod_m2 : OnlyModNodes base n ℓ S s.mem m2 :=
    (((hmod_m1.trans (OnlyModNodes.of_update (by omega) hyS)).trans
      (OnlyModNodes.of_update (by decide) hidS)).trans
      (OnlyModNodes.of_update (by decide) hyS)).mono fun i hi => by
        simp only [List.mem_append] at hi
        rcases hi with ((h | h) | h) | h <;> exact h
  have hfit_id : Fits w id := hwords.of_le (by omega)
  have hfit_y : Fits w yid := hwords.of_le (by omega)
  have hfit_b : Fits w bid := hwords.of_le (by omega)
  have hfit_p : Fits w par := hwords.of_le (by omega)
  have h0_eq : (![lb, N, n, id] : Fin 4 → ℕ) 0 = lb := rfl
  have h1_eq : (![lb, N, n, id] : Fin 4 → ℕ) 1 = N := rfl
  have h3_eq : (![lb, N, n, id] : Fin 4 → ℕ) 3 = id := rfl
  have hy_eq' : s.mem (lb + bF * N + id) = yid := hy_eq
  have hb_eq' : s.mem (lb + aF * N + yid) = bid := hb_eq
  have hp_eq' : s.mem (lb + 2 * N + id) = par := hp_eq
  have hst_all : (Memory.spec 0).clientState s (rotPreP aF bF ![lb, N, n, id]) =
      ⟨if 0 < par then
         if m2 (lb + par) = id then Function.update m2 (lb + par) yid
         else Function.update m2 (lb + N + par) yid
       else m2, s.frontier⟩ := by
    dsimp only [rotPreP]; simp only [h0_eq, h1_eq, h3_eq]
    rw [clientState_bind_read, hy_eq', clientState_bind_read, hb_eq', clientState_bind_read, hp_eq',
      clientState_bind_write]
    by_cases hbp : 0 < bid
    · simp only [hbp, ↓reduceIte]
      rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
        clientState_bind_write]
      have hm2_eq : Function.update (Function.update (Function.update
          (Function.update (Function.update s.mem (lb + bF * N + id) bid)
            (lb + 2 * N + bid) id) (lb + aF * N + yid) id)
          (lb + 2 * N + id) yid) (lb + 2 * N + yid) par = m2 := by
        simp only [m2, m1, m0, hbp, ↓reduceIte]
      rw [hm2_eq]
      by_cases hpp : 0 < par
      · simp only [hpp, ↓reduceIte]; rw [clientState_bind_read]
        split_ifs <;> rfl
      · simp only [hpp, ↓reduceIte]; rfl
    · simp only [hbp, ↓reduceIte]
      rw [clientState_bind_write, clientState_bind_write, clientState_bind_write]
      have hm2_eq : Function.update (Function.update (Function.update
          (Function.update s.mem (lb + bF * N + id) bid) (lb + aF * N + yid) id)
          (lb + 2 * N + id) yid) (lb + 2 * N + yid) par = m2 := by
        simp only [m2, m1, m0, hbp, ↓reduceIte]
      rw [hm2_eq]
      by_cases hpp : 0 < par
      · simp only [hpp, ↓reduceIte]; rw [clientState_bind_read]
        split_ifs <;> rfl
      · simp only [hpp, ↓reduceIte]; rfl
  have hres_all : (Memory.spec 0).clientResult s (rotPreP aF bF ![lb, N, n, id]) = yid := by
    dsimp only [rotPreP]; simp only [h0_eq, h1_eq, h3_eq]
    rw [clientResult_bind_read, hy_eq', clientResult_bind_read, hb_eq', clientResult_bind_read,
      hp_eq', clientResult_bind_write]
    by_cases hbp : 0 < bid
    · simp only [hbp, ↓reduceIte]
      rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write]
      by_cases hpp : 0 < par
      · simp only [hpp, ↓reduceIte]; rw [clientResult_bind_read]; split_ifs <;> rfl
      · simp only [hpp, ↓reduceIte]; rfl
    · simp only [hbp, ↓reduceIte]
      rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write]
      by_cases hpp : 0 < par
      · simp only [hpp, ↓reduceIte]; rw [clientResult_bind_read]; split_ifs <;> rfl
      · simp only [hpp, ↓reduceIte]; rfl
  have hcost_all : memoryCost (rotPreP aF bF ![lb, N, n, id]) s ≤ 12 := by
    dsimp only [rotPreP]
    simp only [h0_eq, h1_eq, h3_eq, memoryCost_bind', memoryCost_read, memoryCost_write,
      clientResult_read, hy_eq']
    by_cases hbp : 0 < bid <;> by_cases hpp : 0 < par <;>
      simp only [memoryCost_ite, memoryCost_bind', memoryCost_read,
        memoryCost_write, memoryCost_pure, clientResult_read] <;>
      split_ifs <;> omega
  have hv_all : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rotPreP aF bF ![lb, N, n, id])) := by
    dsimp only [rotPreP]
    simp only [h0_eq, h1_eq, h3_eq]
    refine validHistory_read_bind (hlt bF (by omega) id hidN) ?_
    rw [hy_eq']
    refine validHistory_read_bind (hlt aF (by omega) yid hyN) ?_
    rw [hb_eq']
    refine validHistory_read_bind (hlt 2 (by decide) id hidN) ?_
    rw [hp_eq']
    refine validHistory_write_bind (hlt bF (by omega) id hidN) hfit_b ?_
    have htail (m : ℕ → ℕ) : (Memory.spec w).ValidHistory ⟨m, s.frontier⟩
        ((Memory.spec w).clientHistory ⟨m, s.frontier⟩ (do
          Memory.write (lb + aF * N + yid) id
          Memory.write (lb + 2 * N + id) yid
          Memory.write (lb + 2 * N + yid) par
          if 0 < par then do
            let pL ← Memory.read (lb + par)
            if pL = id then Memory.write (lb + par) yid
            else Memory.write (lb + N + par) yid
          else pure ()
          pure yid)) := by
      refine validHistory_write_bind (hlt aF (by omega) yid hyN) hfit_id ?_
      refine validHistory_write_bind (hlt 2 (by decide) id hidN) hfit_y ?_
      refine validHistory_write_bind (hlt 2 (by decide) yid hyN) hfit_p ?_
      by_cases hpp : 0 < par
      · simp only [hpp, ↓reduceIte]
        refine validHistory_read_bind
          (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) par hparN) ?_
        split_ifs
        · exact validHistory_write_bind
            (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) par hparN)
            hfit_y (validHistory_pure w _ yid)
        · exact validHistory_write_bind
            (by simpa only [Nat.one_mul] using hlt 1 (by decide) par hparN)
            hfit_y (validHistory_pure w _ yid)
      · simp only [hpp, ↓reduceIte]; exact validHistory_pure w _ yid
    by_cases hbp : 0 < bid
    · simp only [hbp, ↓reduceIte]
      exact validHistory_write_bind (hlt 2 (by decide) bid hbN) hfit_id (htail _)
    · simp only [hbp, ↓reduceIte]; exact htail _
  refine ⟨hv_all, hres_all, by rw [hst_all], hcost_all, ?_, ?_⟩
  · rw [hst_all]; dsimp only
    by_cases hpp : 0 < par
    · have hpS : par ∈ S := by simp [S]; omega
      simp only [hpp, ↓reduceIte]
      split_ifs
      · have hu : OnlyModNodes base n ℓ [par] m2 (Function.update m2 (lb + par) yid) := by
          simpa only [lb, Nat.zero_mul, Nat.add_zero] using
            OnlyModNodes.of_update (base := base) (n := n) (ℓ := ℓ) (k := 0) (v := yid)
              (m := m2) (by decide) (List.mem_singleton.mpr rfl)
        exact (hmod_m2.trans hu).mono fun i hi => by
          simp only [List.mem_append, List.mem_singleton] at hi
          rcases hi with h | rfl
          · exact h
          · exact hpS
      · have hu : OnlyModNodes base n ℓ [par] m2 (Function.update m2 (lb + N + par) yid) := by
          simpa only [lb, N, Nat.one_mul] using
            OnlyModNodes.of_update (base := base) (n := n) (ℓ := ℓ) (k := 1) (v := yid)
              (m := m2) (by decide) (List.mem_singleton.mpr rfl)
        exact (hmod_m2.trans hu).mono fun i hi => by
          simp only [List.mem_append, List.mem_singleton] at hi
          rcases hi with h | rfl
          · exact h
          · exact hpS
    · simp only [hpp, ↓reduceIte]; exact hmod_m2
  · rw [hst_all]; dsimp only
    by_cases hpp : 0 < par
    · have hp_ne0 : par ≠ 0 := by omega
      rcases hpl with rfl | hpl_eq
      · omega
      · cases isLeft with
        | true =>
          simp only [↓reduceIte] at hpl_eq
          have hL_id : m2 (lb + par) = id := hm2_0p.trans hpl_eq
          simp only [hpp, hL_id, hp_ne0, ↓reduceIte]
          have hu := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 0)
            (i := par) (v := yid) (mem := m2) (by decide) hparN
          simp only [Nat.zero_mul, Nat.add_zero] at hu
          exact hu.trans (by rw [hM2])
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hpl_eq
          have hL_ne : m2 (lb + par) ≠ id := fun h => hpl_eq (hm2_0p.symm.trans h)
          simp only [hpp, hL_ne, hp_ne0, Bool.false_eq_true, ↓reduceIte]
          have hu := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 1)
            (i := par) (v := yid) (mem := m2) (by decide) hparN
          simp only [Nat.one_mul] at hu
          exact hu.trans (by rw [hM2])
    · have hp_eq0 : par = 0 := by omega
      subst hp_eq0; simp only [lt_self_iff_false, ↓reduceIte]; exact hM2

private theorem rotP_common_pre {w base n ℓ aF bF id yid par parA parC : ℕ} {isLeft : Bool}
    {a b c tOrig : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (haF : aF < 2) (hbF : bF < 2)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par tOrig isLeft)
    (hrt_orig : tOrig.root = id)
    (hin_mem : ∀ x, x ∈ tOrig.inorder ↔
      x ∈ a.inorder ∨ x = id ∨ x ∈ b.inorder ∨ x = yid ∨ x ∈ c.inorder)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hni_a : id ∉ a.inorder) (hni_b : id ∉ b.inorder) (hni_c : id ∉ c.inorder)
    (hny_a : yid ∉ a.inorder) (hny_b : yid ∉ b.inorder) (hny_c : yid ∉ c.inorder)
    (hnd_b : b.inorder.Nodup) (hb_na : b.root ∉ a.inorder) (hb_nc : b.root ∉ c.inorder)
    (hxb : s.mem (levelBase base n ℓ + bF * nodeCount n + id) = yid)
    (hya : s.mem (levelBase base n ℓ + aF * nodeCount n + yid) = b.root)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) parA)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hmc : c.Matches n (LevelMem.ofMem n base ℓ s.mem) parC) :
    let p₁ := rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id]
    let s₁ := (Memory.spec 0).clientState s p₁
    let S := [id, yid, b.root, par].filter (· ≠ 0)
    par ≠ id ∧ par ≠ yid ∧ par ∉ b.inorder ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p₁) ∧
    (Memory.spec 0).clientResult s p₁ = yid ∧
    s₁.frontier = s.frontier ∧ memoryCost p₁ s ≤ 12 ∧
    OnlyModNodes base n ℓ S s.mem s₁.mem ∧
    (LevelMem.ofMem n base ℓ s₁.mem =
      let M1 := if b.root = 0 then (LevelMem.ofMem n base ℓ s.mem).setF bF id b.root
        else ((LevelMem.ofMem n base ℓ s.mem).setF bF id b.root).setF 2 b.root id
      let M2 := ((M1.setF aF yid id).setF 2 id yid).setF 2 yid par
      if par = 0 then M2 else if isLeft then M2.setF 0 par yid else M2.setF 1 par yid) ∧
    (LevelMem.ofMem n base ℓ s₁.mem).NilZero ∧
    (LevelMem.ofMem n base ℓ s₁.mem).ownMask = (LevelMem.ofMem n base ℓ s.mem).ownMask ∧
    a.Matches n (LevelMem.ofMem n base ℓ s₁.mem) parA ∧
    b.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id ∧
    c.Matches n (LevelMem.ofMem n base ℓ s₁.mem) parC := by
  have hidN : id < nodeCount n := by unfold nodeCount; omega
  have hyN : yid < nodeCount n := by unfold nodeCount; omega
  have hbN := hmb.root_lt_nodeCount
  have hb3 : b.root ≤ 3 * n := by unfold nodeCount at hbN; omega
  have hpar3 : par ≤ 3 * n := by rcases hpl with rfl | ⟨_, h2, _⟩ <;> omega
  have hparN : par < nodeCount n := by unfold nodeCount; omega
  have hpar_not : par ∉ tOrig.inorder := by
    rcases hpl with rfl | ⟨_, _, hn', _⟩
    · intro h
      have h0 : 1 ≤ 0 := by
        rcases (hin_mem 0).mp h with ha | h1 | hb | h2 | hc
        · exact (hma.mem_bounds ha).1
        · omega
        · exact (hmb.mem_bounds hb).1
        · omega
        · exact (hmc.mem_bounds hc).1
      omega
    · exact hn'
  have hpar_ne_id : par ≠ id := fun h => hpar_not ((hin_mem par).mpr (Or.inr (Or.inl h)))
  have hpar_ne_y : par ≠ yid := fun h =>
    hpar_not ((hin_mem par).mpr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hpar_na : par ∉ a.inorder := fun h => hpar_not ((hin_mem par).mpr (Or.inl h))
  have hpar_nb : par ∉ b.inorder := fun h =>
    hpar_not ((hin_mem par).mpr (Or.inr (Or.inr (Or.inl h))))
  have hpar_nc : par ∉ c.inorder := fun h =>
    hpar_not ((hin_mem par).mpr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  set S := [id, yid, b.root, par].filter (· ≠ 0)
  have hS_sub : ∀ i ∈ S, i < nodeCount n := fun i hi => by
    simp only [S, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi.1 with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨hv1, hres1, hfr1, hcost1, hmod1, hM1_eq⟩ :=
    rotPreP_spec (w := w) (base := base) (n := n) (ℓ := ℓ) (aF := aF) (bF := bF) (id := id)
      (yid := yid) (bid := b.root) (par := par) (isLeft := isLeft) hfr hwords
      haF hbF hid1 hid2 hy1 hy2 hb3 hpar3 hpar_ne_id hpar_ne_y hxb hya
      (mem_parent_of_ofMem hidN hPx)
      (by rcases hpl with rfl | ⟨_, _, _, hpe⟩; · exact Or.inl rfl
          · right; rw [hrt_orig] at hpe
            cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpe ⊢
            · exact fun h => hpe.2 ((hin_mem _).mpr (Or.inr (Or.inl h)))
            · exact hpe)
  set s₁ := (Memory.spec 0).clientState s (rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id])
  have hmb1 : b.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id := by
    rw [hM1_eq]
    have hm1 : b.Matches n (if b.root = 0 then (LevelMem.ofMem n base ℓ s.mem).setF bF id b.root
        else ((LevelMem.ofMem n base ℓ s.mem).setF bF id b.root).setF 2 b.root id) id := by
      cases b with
      | nil => trivial
      | node bid bl br =>
        have hb0 : bid ≠ 0 := by obtain ⟨h1, _⟩ := hmb; omega
        simp only [NodeTree.root, hb0, ↓reduceIte]
        exact LevelMem.matches_setF_parent_root (by simp) hnd_b
          (LevelMem.matches_setF_of_notMem (k := bF) (by omega) hni_b hmb)
    have hm2 := LevelMem.matches_setF_of_notMem (k := 2) (v := par) (by decide) hny_b
      (LevelMem.matches_setF_of_notMem (k := 2) (v := yid) (by decide) hni_b
        (LevelMem.matches_setF_of_notMem (k := aF) (v := id) (by omega) hny_b hm1))
    by_cases hp0 : par = 0
    · simp only [hp0, ↓reduceIte]; simpa only [hp0] using hm2
    · cases isLeft
      · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
        exact LevelMem.matches_setF_of_notMem (k := 1) (v := yid) (by decide) hpar_nb hm2
      · simp only [hp0, ↓reduceIte]
        exact LevelMem.matches_setF_of_notMem (k := 0) (v := yid) (by decide) hpar_nb hm2
  refine ⟨hpar_ne_id, hpar_ne_y, hpar_nb, hv1, hres1, hfr1, hcost1, hmod1, hM1_eq,
    hmod1.preserves_nilZero hS_sub (by simp [S]) hnil, hmod1.preserves_ownMask hS_sub,
    hmod1.preserves_tree hS_sub (fun i hi hmem => by
      simp only [S, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem.1 with rfl | rfl | rfl | rfl
      · exact hni_a hi
      · exact hny_a hi
      · exact hb_na hi
      · exact hpar_na hi) hma,
    hmb1,
    hmod1.preserves_tree hS_sub (fun i hi hmem => by
      simp only [S, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem.1 with rfl | rfl | rfl | rfl
      · exact hni_c hi
      · exact hny_c hi
      · exact hb_nc hi
      · exact hpar_nc hi) hmc⟩

private theorem rotP_common_post {w base n ℓ aF bF id yid par : ℕ} {isLeft : Bool}
    {b tOrig tNew : NodeTree} {s s₁ s₂ : Memory.State} {p : Memory.Prog ℕ}
    (haF : aF < 2) (hbF : bF < 2)
    (hp_eq : p = (do
      let y ← rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id]
      recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]
      recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, y]
      pure y))
    (hs1 : s₁ = (Memory.spec 0).clientState s
      (rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id]))
    (hs2 : s₂ = (Memory.spec 0).clientState s₁
      (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]))
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hpar_ne_id : par ≠ id) (hpar_ne_y : par ≠ yid) (hpar_nb : par ∉ b.inorder)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par tOrig isLeft)
    (hin_eq : tNew.inorder = tOrig.inorder) (hrt_new : tNew.root = yid)
    (hv1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id])))
    (hres1 : (Memory.spec 0).clientResult s
      (rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id]) = yid)
    (hfr1 : s₁.frontier = s.frontier)
    (hcost1 : memoryCost (rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id]) s ≤ 12)
    (hmod1 : OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s₁.mem)
    (hM1_eq : LevelMem.ofMem n base ℓ s₁.mem =
      let M1 := if b.root = 0 then (LevelMem.ofMem n base ℓ s.mem).setF bF id b.root
        else ((LevelMem.ofMem n base ℓ s.mem).setF bF id b.root).setF 2 b.root id
      let M2 := ((M1.setF aF yid id).setF 2 id yid).setF 2 yid par
      if par = 0 then M2 else if isLeft then M2.setF 0 par yid else M2.setF 1 par yid)
    (hv2 : (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁
      (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id])))
    (hfr2 : s₂.frontier = s₁.frontier)
    (hcost2 : memoryCost (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]) s₁ = 12)
    (hmod2 : OnlyModNodes base n ℓ [id] s₁.mem s₂.mem)
    (hv3 : (Memory.spec w).ValidHistory s₂ ((Memory.spec w).clientHistory s₂
      (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, yid])))
    (hfr3 : ((Memory.spec 0).clientState s₂
      (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, yid])).frontier = s₂.frontier)
    (hcost3 : memoryCost (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, yid]) s₂ = 12)
    (hmod3 : OnlyModNodes base n ℓ [yid] s₂.mem
      ((Memory.spec 0).clientState s₂
        (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, yid])).mem)
    (hm_y : tNew.Matches n (LevelMem.ofMem n base ℓ ((Memory.spec 0).clientState s₂
      (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, yid])).mem) par) :
    let s' := (Memory.spec 0).clientState s p
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    (Memory.spec 0).clientResult s p = yid ∧
    s'.frontier = s.frontier ∧ memoryCost p s ≤ 36 ∧
    OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s'.mem ∧
    tNew.Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
    ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par tNew isLeft ∧
    (par ≠ 0 →
      (LevelMem.ofMem n base ℓ s'.mem).parent par = (LevelMem.ofMem n base ℓ s.mem).parent par ∧
      (LevelMem.ofMem n base ℓ s'.mem).height par = (LevelMem.ofMem n base ℓ s.mem).height par ∧
      (LevelMem.ofMem n base ℓ s'.mem).sz par = (LevelMem.ofMem n base ℓ s.mem).sz par ∧
      (LevelMem.ofMem n base ℓ s'.mem).mask par = (LevelMem.ofMem n base ℓ s.mem).mask par ∧
      (if isLeft then (LevelMem.ofMem n base ℓ s'.mem).right par =
          (LevelMem.ofMem n base ℓ s.mem).right par
       else (LevelMem.ofMem n base ℓ s'.mem).left par =
          (LevelMem.ofMem n base ℓ s.mem).left par)) := by
  have hidN : id < nodeCount n := by unfold nodeCount; omega
  have hyN : yid < nodeCount n := by unfold nodeCount; omega
  have hidS : id ∈ [id, yid, b.root, par].filter (· ≠ 0) := by simp; omega
  have hyS : yid ∈ [id, yid, b.root, par].filter (· ≠ 0) := by simp; omega
  have hmod_all := ((hmod1.trans hmod2).trans hmod3).mono fun i hi => by
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with (h | rfl) | rfl
    · exact h
    · exact hidS
    · exact hyS
  obtain ⟨hpL, hpR, hpP, hpH, hpS, hpM, _⟩ :=
    ((hmod2.trans hmod3).mono (S₂ := [id, yid]) (by simp)).ofMem_eq_of_notMem
      (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with rfl | rfl <;> assumption)
      (j := par) (by simp [hpar_ne_id, hpar_ne_y])
  have hst_eq : (Memory.spec 0).clientState s p =
      (Memory.spec 0).clientState s₂
        (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, yid]) := by
    rw [hp_eq, StateTransitionSpec.clientState_bind, hres1, ← hs1,
      StateTransitionSpec.clientState_bind, ← hs2, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
  have hres_eq : (Memory.spec 0).clientResult s p = yid := by
    rw [hp_eq, StateTransitionSpec.clientResult_bind, hres1,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]
  have hv_all : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) := by
    rw [hp_eq]
    exact validHistory_bind_step hv1 (by
      rw [hres1, ← hs1]
      exact validHistory_bind_step hv2 (by
        rw [← hs2]; exact validHistory_bind_step hv3 (validHistory_pure w _ yid)))
  have hcost_all : memoryCost p s ≤ 36 := by
    rw [hp_eq]; simp only [memoryCost_bind', memoryCost_pure, hres1, ← hs1, ← hs2]; omega
  refine ⟨hv_all, hres_eq, by rw [hst_eq, hfr3, hfr2, hfr1], hcost_all,
    by rw [hst_eq]; exact hmod_all, by rw [hst_eq]; exact hm_y, ?_, ?_⟩
  · rw [hst_eq]
    rcases hpl with rfl | ⟨hp1, hp2, hpnot, hpl_eq⟩
    · exact Or.inl rfl
    · right; have hp0 : par ≠ 0 := by omega
      refine ⟨hp1, hp2, hin_eq ▸ hpnot, ?_⟩
      cases isLeft with
      | true =>
        simp only [↓reduceIte]; rw [hrt_new, hpL, hM1_eq]; simp [hp0, LevelMem.setF]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hpl_eq ⊢
        rw [hrt_new]
        refine ⟨by rw [hpR, hM1_eq]; simp [hp0, LevelMem.setF], ?_⟩
        rw [hin_eq, hpL, hM1_eq]; simp only [hp0, Bool.false_eq_true, ↓reduceIte]
        rcases (by omega : aF = 0 ∨ aF = 1) with rfl | rfl <;>
          rcases (by omega : bF = 0 ∨ bF = 1) with rfl | rfl <;>
          split_ifs <;> simp [LevelMem.setF, hpar_ne_id, hpar_ne_y, hpl_eq.2]
  · intro hp0
    rw [hst_eq, hpP, hpH, hpS, hpM, hM1_eq]
    have hpar_ne_b0 : par ≠ b.root := fun h => hpar_nb (h ▸ root_mem_inorder_of_ne_zero (h ▸ hp0))
    refine ⟨by rcases (by omega : aF = 0 ∨ aF = 1) with rfl | rfl <;>
               rcases (by omega : bF = 0 ∨ bF = 1) with rfl | rfl <;>
               split_ifs <;> simp [LevelMem.setF, hpar_ne_id, hpar_ne_y, hpar_ne_b0],
      by rcases (by omega : aF = 0 ∨ aF = 1) with rfl | rfl <;>
         rcases (by omega : bF = 0 ∨ bF = 1) with rfl | rfl <;> split_ifs <;> simp [LevelMem.setF],
      by rcases (by omega : aF = 0 ∨ aF = 1) with rfl | rfl <;>
         rcases (by omega : bF = 0 ∨ bF = 1) with rfl | rfl <;> split_ifs <;> simp [LevelMem.setF],
      by rcases (by omega : aF = 0 ∨ aF = 1) with rfl | rfl <;>
         rcases (by omega : bF = 0 ∨ bF = 1) with rfl | rfl <;> split_ifs <;> simp [LevelMem.setF],
      ?_⟩
    cases isLeft with
    | true =>
      simp only [↓reduceIte]; rw [hpR, hM1_eq]; simp only [hp0, ↓reduceIte]
      rcases (by omega : aF = 0 ∨ aF = 1) with rfl | rfl <;>
        rcases (by omega : bF = 0 ∨ bF = 1) with rfl | rfl <;>
        split_ifs <;> simp [LevelMem.setF, hpar_ne_id, hpar_ne_y]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hpL, hM1_eq]
      simp only [hp0, Bool.false_eq_true, ↓reduceIte]
      rcases (by omega : aF = 0 ∨ aF = 1) with rfl | rfl <;>
        rcases (by omega : bF = 0 ∨ bF = 1) with rfl | rfl <;>
        split_ifs <;> simp [LevelMem.setF, hpar_ne_id, hpar_ne_y]
/-- Pure `Memory.State` specification of `rotLeftP` (`memoryCost ≤ 36`). -/
private theorem rotLeftP_spec {w base n ℓ id yid par : ℕ} {isLeft : Bool} {a b c : NodeTree}
    {s : Memory.State} (hn : 0 < n) (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : (NodeTree.node id a (.node yid b c)).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par (.node id a (.node yid b c)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hLx : (LevelMem.ofMem n base ℓ s.mem).left id = a.root)
    (hRx : (LevelMem.ofMem n base ℓ s.mem).right id = yid)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hLy : (LevelMem.ofMem n base ℓ s.mem).left yid = b.root)
    (hRy : (LevelMem.ofMem n base ℓ s.mem).right yid = c.root)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hmc : c.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hht : a.ht ≤ 3 * n + 8 ∧ b.ht ≤ 3 * n + 8 ∧ c.ht ≤ 3 * n + 8 ∧
      max a.ht b.ht + 1 ≤ 3 * n + 8)
    (hsz : a.vertCount n + b.vertCount n + c.vertCount n + 2 ≤ 4 * n + 32) :
    let p := rotLeftP ![levelBase base n ℓ, nodeCount n, n, id]
    let s' := (Memory.spec 0).clientState s p
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    (Memory.spec 0).clientResult s p = yid ∧
    s'.frontier = s.frontier ∧
    memoryCost p s ≤ 36 ∧
    OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s'.mem ∧
    (NodeTree.node yid (.node id a b) c).Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
    ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par (.node yid (.node id a b) c) isLeft ∧
    (par ≠ 0 →
      (LevelMem.ofMem n base ℓ s'.mem).parent par = (LevelMem.ofMem n base ℓ s.mem).parent par ∧
      (LevelMem.ofMem n base ℓ s'.mem).height par = (LevelMem.ofMem n base ℓ s.mem).height par ∧
      (LevelMem.ofMem n base ℓ s'.mem).sz par = (LevelMem.ofMem n base ℓ s.mem).sz par ∧
      (LevelMem.ofMem n base ℓ s'.mem).mask par = (LevelMem.ofMem n base ℓ s.mem).mask par ∧
      (if isLeft then (LevelMem.ofMem n base ℓ s'.mem).right par =
          (LevelMem.ofMem n base ℓ s.mem).right par
       else (LevelMem.ofMem n base ℓ s'.mem).left par =
          (LevelMem.ofMem n base ℓ s.mem).left par)) := by
  obtain ⟨hni_a, hni_r, _, hnd_r, ha_r⟩ := NodeTree.nodup_node_iff.mp hnd
  obtain ⟨hny_b, hny_c, hnd_b, _, hb_c⟩ := NodeTree.nodup_node_iff.mp hnd_r
  have hid_ne_y : id ≠ yid := fun h => hni_r (by simp [NodeTree.inorder, h])
  have hni_b : id ∉ b.inorder := fun h => hni_r (by simp [NodeTree.inorder, h])
  have hni_c : id ∉ c.inorder := fun h => hni_r (by simp [NodeTree.inorder, h])
  have hny_a : yid ∉ a.inorder := fun h => ha_r yid h (by simp [NodeTree.inorder])
  have hb_na : b.root ∉ a.inorder := fun h =>
    ha_r _ h (by simp [NodeTree.inorder,
      root_mem_inorder_of_ne_zero (t := b) (by have := (hma.mem_bounds h).1; omega)])
  have hb_nc : b.root ∉ c.inorder := fun h =>
    hb_c _ (root_mem_inorder_of_ne_zero (t := b) (by have := (hmc.mem_bounds h).1; omega)) h
  have hidN : id < nodeCount n := by unfold nodeCount; omega
  have hyN : yid < nodeCount n := by unfold nodeCount; omega
  obtain ⟨hpar_ne_id, hpar_ne_y, hpar_nb, hv1, hres1, hfr1, hcost1, hmod1, hM1_eq, hnil1, hown1,
    hma1, hmb1, hmc1⟩ := rotP_common_pre (aF := 0) (bF := 1) (id := id) hfr hwords hnil
      (by decide) (by decide) hpl rfl (fun _ => by simp [NodeTree.inorder]) hid1 hid2 hy1 hy2
      hni_a hni_b hni_c hny_a hny_b hny_c hnd_b hb_na hb_nc
      (by simpa only [Nat.one_mul] using mem_right_of_ofMem hidN hRx)
      (by simpa only [Nat.zero_mul, Nat.add_zero] using mem_left_of_ofMem hyN hLy)
      hPx hma hmb hmc
  have hS_id : ∀ i ∈ [id], i < nodeCount n := fun i hi => by
    simp only [List.mem_singleton] at hi; exact hi ▸ hidN
  obtain ⟨hv2, hfr2, hcost2, hmod2, hm_id⟩ :=
    recomputeNodeP_spec (w := w) (base := base) (n := n) (ℓ := ℓ) (par := yid) (id := id)
      (l := a) (r := b) hn (hfr1 ▸ hfr) hwords hnil1 (hown1 ▸ hown) hid1 hid2
      (by rw [hM1_eq]; split_ifs <;> simp [LevelMem.setF, hid_ne_y, hpar_ne_id.symm, hLx])
      (by rw [hM1_eq]; split_ifs <;> simp [LevelMem.setF, hpar_ne_id.symm])
      (by rw [hM1_eq]; split_ifs <;> simp [LevelMem.setF, hid_ne_y])
      hma1 hmb1 hni_a hni_b hht.1 hht.2.1 (by omega)
  have hnil2 := hmod2.preserves_nilZero hS_id (by simp; omega) hnil1
  have hown2 := (hmod2.preserves_ownMask hS_id).trans hown1
  have hmc2 := hmod2.preserves_tree hS_id
    (fun i hi h => by simp only [List.mem_singleton] at h; exact hni_c (h ▸ hi)) hmc1
  obtain ⟨hyL2, hyR2, hyP2, _, _, _, _⟩ :=
    hmod2.ofMem_eq_of_notMem hS_id (j := yid) (by simp [hid_ne_y.symm])
  obtain ⟨hv3, hfr3, hcost3, hmod3, hm_y⟩ :=
    recomputeNodeP_spec (w := w) (base := base) (n := n) (ℓ := ℓ) (par := par) (id := yid)
      (l := .node id a b) (r := c) hn (hfr2 ▸ hfr1 ▸ hfr) hwords hnil2 (hown2 ▸ hown) hy1 hy2
      (by rw [hyL2, hM1_eq]; split_ifs <;> simp [LevelMem.setF, hpar_ne_y.symm, NodeTree.root])
      (by rw [hyR2, hM1_eq]; split_ifs <;> simp [LevelMem.setF, hid_ne_y.symm, hpar_ne_y.symm, hRy])
      (by rw [hyP2, hM1_eq]; split_ifs <;> simp [LevelMem.setF])
      hm_id hmc2 (fun h => by
        simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at h
        rcases h with (h1 | rfl) | h3
        · exact hny_a h1
        · exact hid_ne_y rfl
        · exact hny_b h3)
      hny_c (by simp only [NodeTree.ht]; exact hht.2.2.2) hht.2.2.1
      (by simp only [NodeTree.vertCount]; split_ifs <;> omega)
  exact rotP_common_post (aF := 0) (bF := 1) (by decide) (by decide)
    (by simp [rotLeftP]) rfl rfl hid1 hid2 hy1 hy2 hpar_ne_id hpar_ne_y hpar_nb hpl
    (by simp [NodeTree.inorder, List.append_assoc]) rfl
    hv1 hres1 hfr1 hcost1 hmod1 hM1_eq hv2 hfr2 hcost2 hmod2 hv3 hfr3 hcost3 hmod3 hm_y

/-- Pure `Memory.State` specification of `rotRightP` (`memoryCost ≤ 36`), mirror of `rotLeftP_spec`.
-/
private theorem rotRightP_spec {w base n ℓ id yid par : ℕ} {isLeft : Bool} {a b c : NodeTree}
    {s : Memory.State} (hn : 0 < n) (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : (NodeTree.node id (.node yid a b) c).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par (.node id (.node yid a b) c) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hLx : (LevelMem.ofMem n base ℓ s.mem).left id = yid)
    (hRx : (LevelMem.ofMem n base ℓ s.mem).right id = c.root)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hLy : (LevelMem.ofMem n base ℓ s.mem).left yid = a.root)
    (hRy : (LevelMem.ofMem n base ℓ s.mem).right yid = b.root)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hmc : c.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hht : a.ht ≤ 3 * n + 8 ∧ b.ht ≤ 3 * n + 8 ∧ c.ht ≤ 3 * n + 8 ∧
      max b.ht c.ht + 1 ≤ 3 * n + 8)
    (hsz : a.vertCount n + b.vertCount n + c.vertCount n + 2 ≤ 4 * n + 32) :
    let p := rotRightP ![levelBase base n ℓ, nodeCount n, n, id]
    let s' := (Memory.spec 0).clientState s p
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    (Memory.spec 0).clientResult s p = yid ∧
    s'.frontier = s.frontier ∧
    memoryCost p s ≤ 36 ∧
    OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s'.mem ∧
    (NodeTree.node yid a (.node id b c)).Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
    ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par (.node yid a (.node id b c)) isLeft ∧
    (par ≠ 0 →
      (LevelMem.ofMem n base ℓ s'.mem).parent par = (LevelMem.ofMem n base ℓ s.mem).parent par ∧
      (LevelMem.ofMem n base ℓ s'.mem).height par = (LevelMem.ofMem n base ℓ s.mem).height par ∧
      (LevelMem.ofMem n base ℓ s'.mem).sz par = (LevelMem.ofMem n base ℓ s.mem).sz par ∧
      (LevelMem.ofMem n base ℓ s'.mem).mask par = (LevelMem.ofMem n base ℓ s.mem).mask par ∧
      (if isLeft then (LevelMem.ofMem n base ℓ s'.mem).right par =
          (LevelMem.ofMem n base ℓ s.mem).right par
       else (LevelMem.ofMem n base ℓ s'.mem).left par =
          (LevelMem.ofMem n base ℓ s.mem).left par)) := by
  obtain ⟨hni_l, hni_c, hnd_l, _, hl_c⟩ := NodeTree.nodup_node_iff.mp hnd
  obtain ⟨hny_a, hny_b, _, hnd_b, ha_b⟩ := NodeTree.nodup_node_iff.mp hnd_l
  have hid_ne_y : id ≠ yid := fun h => hni_l (by simp [NodeTree.inorder, h])
  have hni_a : id ∉ a.inorder := fun h => hni_l (by simp [NodeTree.inorder, h])
  have hni_b : id ∉ b.inorder := fun h => hni_l (by simp [NodeTree.inorder, h])
  have hny_c : yid ∉ c.inorder := fun h => hl_c yid (by simp [NodeTree.inorder]) h
  have hb_na : b.root ∉ a.inorder := fun h =>
    ha_b _ h (root_mem_inorder_of_ne_zero (t := b) (by have := (hma.mem_bounds h).1; omega))
  have hb_nc : b.root ∉ c.inorder := fun h =>
    hl_c _ (by simp [NodeTree.inorder,
      root_mem_inorder_of_ne_zero (t := b) (by have := (hmc.mem_bounds h).1; omega)]) h
  have hidN : id < nodeCount n := by unfold nodeCount; omega
  have hyN : yid < nodeCount n := by unfold nodeCount; omega
  obtain ⟨hpar_ne_id, hpar_ne_y, hpar_nb, hv1, hres1, hfr1, hcost1, hmod1, hM1_eq, hnil1, hown1,
    hma1, hmb1, hmc1⟩ := rotP_common_pre (aF := 1) (bF := 0) (id := id) hfr hwords hnil
      (by decide) (by decide) hpl rfl (fun _ => by simp [NodeTree.inorder]; tauto) hid1 hid2 hy1 hy2
      hni_a hni_b hni_c hny_a hny_b hny_c hnd_b hb_na hb_nc
      (by simpa only [Nat.zero_mul, Nat.add_zero] using mem_left_of_ofMem hidN hLx)
      (by simpa only [Nat.one_mul] using mem_right_of_ofMem hyN hRy)
      hPx hma hmb hmc
  have hS_id : ∀ i ∈ [id], i < nodeCount n := fun i hi => by
    simp only [List.mem_singleton] at hi; exact hi ▸ hidN
  obtain ⟨hv2, hfr2, hcost2, hmod2, hm_id⟩ :=
    recomputeNodeP_spec (w := w) (base := base) (n := n) (ℓ := ℓ) (par := yid) (id := id)
      (l := b) (r := c) hn (hfr1 ▸ hfr) hwords hnil1 (hown1 ▸ hown) hid1 hid2
      (by rw [hM1_eq]; split_ifs <;> simp [LevelMem.setF, hpar_ne_id.symm])
      (by rw [hM1_eq]; split_ifs <;> simp [LevelMem.setF, hid_ne_y, hpar_ne_id.symm, hRx])
      (by rw [hM1_eq]; split_ifs <;> simp [LevelMem.setF, hid_ne_y])
      hmb1 hmc1 hni_b hni_c hht.2.1 hht.2.2.1 (by omega)
  have hnil2 := hmod2.preserves_nilZero hS_id (by simp; omega) hnil1
  have hown2 := (hmod2.preserves_ownMask hS_id).trans hown1
  have hma2 := hmod2.preserves_tree hS_id
    (fun i hi h => by simp only [List.mem_singleton] at h; exact hni_a (h ▸ hi)) hma1
  obtain ⟨hyL2, hyR2, hyP2, _, _, _, _⟩ :=
    hmod2.ofMem_eq_of_notMem hS_id (j := yid) (by simp [hid_ne_y.symm])
  obtain ⟨hv3, hfr3, hcost3, hmod3, hm_y⟩ :=
    recomputeNodeP_spec (w := w) (base := base) (n := n) (ℓ := ℓ) (par := par) (id := yid)
      (l := a) (r := .node id b c) hn (hfr2 ▸ hfr1 ▸ hfr) hwords hnil2 (hown2 ▸ hown) hy1 hy2
      (by rw [hyL2, hM1_eq]; split_ifs <;> simp [LevelMem.setF, hid_ne_y.symm, hpar_ne_y.symm, hLy])
      (by rw [hyR2, hM1_eq]; split_ifs <;> simp [LevelMem.setF, hpar_ne_y.symm, NodeTree.root])
      (by rw [hyP2, hM1_eq]; split_ifs <;> simp [LevelMem.setF])
      hma2 hm_id hny_a (fun h => by
        simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at h
        rcases h with (h1 | rfl) | h3
        · exact hny_b h1
        · exact hid_ne_y rfl
        · exact hny_c h3)
      hht.1 (by simp only [NodeTree.ht]; exact hht.2.2.2)
      (by simp only [NodeTree.vertCount]; split_ifs <;> omega)
  exact rotP_common_post (aF := 1) (bF := 0) (by decide) (by decide)
    (by simp [rotRightP]) rfl rfl hid1 hid2 hy1 hy2 hpar_ne_id hpar_ne_y hpar_nb hpl
    (by simp [NodeTree.inorder, List.append_assoc]) rfl
    hv1 hres1 hfr1 hcost1 hmod1 hM1_eq hv2 hfr2 hcost2 hmod2 hv3 hfr3 hcost3 hmod3 hm_y

/-- Helper: parent of `sub` inside `plug ctx sub` when `plug ctx sub` matches `M` at parent `0`. -/
private theorem zipper_parent_root {n : ℕ} {M : LevelMem n} {ctx : List ZipperFrame}
    {sub : NodeTree} (hm : (plug ctx sub).Matches n M 0) :
    match ctx with
    | [] => sub.Matches n M 0
    | f :: ctx' =>
      1 ≤ f.node ∧ f.node ≤ 3 * n ∧
      sub.Matches n M f.node ∧
      (match f.side with
       | .left => (plug ctx' (.node f.node sub f.sibling)).Matches n M 0
       | .right => (plug ctx' (.node f.node f.sibling sub)).Matches n M 0) := by
  cases ctx with
  | nil => exact hm
  | cons f ctx' =>
    have hplug : ∀ (c : List ZipperFrame) (t : NodeTree) (p : ℕ),
        (plug c t).Matches n M p → ∃ p', t.Matches n M p' := by
      intro c; induction c with
      | nil => intro t p ht; exact ⟨p, ht⟩
      | cons g cs ih =>
        intro t p ht
        cases g with
        | mk side x sib =>
          cases side <;> (obtain ⟨p', hp'⟩ := ih _ p ht; exact ⟨x, by
            first | exact hp'.2.2.2.2.2.2.2.2.1 | exact hp'.2.2.2.2.2.2.2.2.2⟩)
    cases f with
    | mk side x sib =>
      cases side with
      | left =>
        obtain ⟨p', hp'⟩ := hplug ctx' (.node x sub sib) 0 hm
        exact ⟨hp'.1, hp'.2.1, hp'.2.2.2.2.2.2.2.2.1, hm⟩
      | right =>
        obtain ⟨p', hp'⟩ := hplug ctx' (.node x sib sub) 0 hm
        exact ⟨hp'.1, hp'.2.1, hp'.2.2.2.2.2.2.2.2.2, hm⟩

/-- Helper: walking up `ctx` with `findRootStepP` reaches `(plug ctx sub).root` in `ctx.length`
reads without modifying memory. -/
private theorem findRootLoop_spec {w base n ℓ : ℕ} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) :
    ∀ (ctx : List ZipperFrame) (fuel : ℕ) (sub : NodeTree),
      ctx.length ≤ fuel → sub ≠ .nil → (plug ctx sub).Matches n (LevelMem.ofMem n base ℓ s.mem) 0 →
      let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, sub.root]
      let p0 := s.mem (levelBase base n ℓ + 2 * nodeCount n + sub.root)
      let prog := boundedWhile (fun _ st => 0 < st.2) findRootStepP d fuel (sub.root, p0)
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      (Memory.spec 0).clientState s prog = s ∧
      ((Memory.spec 0).clientResult s prog).1 = (plug ctx sub).root ∧
      memoryCost prog s = ctx.length := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel sub _ hne hm
    cases sub with
    | nil => exact absurd rfl hne
    | node x l r =>
      have hxN : x < nodeCount n := by have := hm.2.1; unfold nodeCount; omega
      have hp0 : s.mem (levelBase base n ℓ + 2 * nodeCount n + x) = 0 := by
        have := hm.2.2.2.2.1; simpa only [LevelMem.ofMem, hxN, ↓reduceIte] using this
      cases fuel with
      | zero =>
        dsimp only [NodeTree.root, boundedWhile]; rw [hp0]
        exact ⟨validHistory_pure w s (x, 0), rfl, rfl, rfl⟩
      | succ f =>
        have hbw : boundedWhile (fun (_ : Fin 4 → ℕ) (st : ℕ × ℕ) => 0 < st.2) findRootStepP
            ![levelBase base n ℓ, nodeCount n, n, x] (f + 1) (x, 0) = pure (x, 0) :=
          boundedWhile_of_not _ _ _ (f + 1) (x, 0) (by simp)
        dsimp only [NodeTree.root]; rw [hp0, hbw]
        exact ⟨validHistory_pure w s (x, 0), rfl, rfl, rfl⟩
  | cons f ctx' ih =>
    intro fuel sub hle hne hm
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      obtain ⟨hx1, hx2, hmsub, _⟩ := zipper_parent_root hm
      cases sub with
      | nil => exact absurd rfl hne
      | node x l r =>
        have hxN : x < nodeCount n := by have := hmsub.2.1; unfold nodeCount; omega
        have hfN : f.node < nodeCount n := by unfold nodeCount; omega
        have hpx : s.mem (levelBase base n ℓ + 2 * nodeCount n + x) = f.node := by
          have := hmsub.2.2.2.2.1; simpa only [LevelMem.ofMem, hxN, ↓reduceIte] using this
        have hpos : 0 < f.node := by omega
        have hlt_f : levelBase base n ℓ + 2 * nodeCount n + f.node < s.frontier := by
          have := field_addr_lt_levelStride (k := 2) (by decide) hfN; omega
        set nxt : NodeTree := match f.side with
          | .left => .node f.node (.node x l r) f.sibling
          | .right => .node f.node f.sibling (.node x l r)
        have hnxt_ne : nxt ≠ .nil := by cases hfs : f.side <;> simp [nxt, hfs]
        have hnxt_root : nxt.root = f.node := by
          cases hfs : f.side <;> simp [nxt, hfs, NodeTree.root]
        have hnxt_plug : plug ctx' nxt = plug (f :: ctx') (.node x l r) := by
          cases f with | mk side fid sib => cases side <;> rfl
        have hnxt_m : (plug ctx' nxt).Matches n (LevelMem.ofMem n base ℓ s.mem) 0 := by
          rw [hnxt_plug]; exact hm
        obtain ⟨hv2, hst2, hres2, hcost2⟩ := ih fuel' nxt (by simp at hle; omega) hnxt_ne hnxt_m
        have hbw_eq : ∀ (k : ℕ) (d1 d2 : Fin 4 → ℕ) (st : ℕ × ℕ), d1 0 = d2 0 → d1 1 = d2 1 →
            boundedWhile (fun _ (q : ℕ × ℕ) => 0 < q.2) findRootStepP d1 k st =
            boundedWhile (fun _ (q : ℕ × ℕ) => 0 < q.2) findRootStepP d2 k st := by
          intro k; induction k with
          | zero => intros; rfl
          | succ k ihk =>
            intro d1 d2 st h0 h1
            simp only [boundedWhile]
            split_ifs
            · congr 1
              · simp only [findRootStepP, h0, h1]
              · funext q; exact ihk d1 d2 q h0 h1
            · rfl
        have hstep_st : (Memory.spec 0).clientState s
            (findRootStepP (![levelBase base n ℓ, nodeCount n, n, x], (x, f.node))) = s := rfl
        have hstep_res : (Memory.spec 0).clientResult s
            (findRootStepP (![levelBase base n ℓ, nodeCount n, n, x], (x, f.node))) =
            (f.node, s.mem (levelBase base n ℓ + 2 * nodeCount n + f.node)) := rfl
        have hstep_v : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (findRootStepP (![levelBase base n ℓ, nodeCount n, n, x], (x, f.node)))) :=
          validHistory_read_bind hlt_f (validHistory_pure w _ _)
        have hstep_c : memoryCost
            (findRootStepP (![levelBase base n ℓ, nodeCount n, n, x], (x, f.node))) s = 1 := rfl
        have hbw : boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findRootStepP
            ![levelBase base n ℓ, nodeCount n, n, x] (fuel' + 1) (x, f.node) =
            (findRootStepP (![levelBase base n ℓ, nodeCount n, n, x], (x, f.node)) >>=
              boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findRootStepP
                ![levelBase base n ℓ, nodeCount n, n, x] fuel') := by
          simp [boundedWhile, hpos, ← PFunctor.FreeM.bind_eq_bind]
        have hcongr := hbw_eq fuel' ![levelBase base n ℓ, nodeCount n, n, x]
          ![levelBase base n ℓ, nodeCount n, n, nxt.root]
          (f.node, s.mem (levelBase base n ℓ + 2 * nodeCount n + f.node)) rfl rfl
        dsimp only [NodeTree.root]; rw [hpx, hbw]
        refine ⟨validHistory_bind_step hstep_v (by
          rw [hstep_st, hstep_res, hcongr, ← hnxt_root]; exact hv2),
          by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res, hcongr,
            ← hnxt_root]; exact hst2,
          by rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res, hcongr, ← hnxt_root,
                 hres2, hnxt_plug]; rfl,
          by rw [memoryCost_bind', hstep_c, hstep_st, hstep_res, hcongr, ← hnxt_root, hcost2,
                 List.length_cons, Nat.add_comm]⟩

/-- Canonical `Memory.Triple` specification of `findRootP` (read-only, `cost ≤ t.ht + 1`). -/
theorem findRootP_spec {w base n ℓ x : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hx : x ∈ t.inorder) (hht : t.ht ≤ 3 * n + 1) :
    Memory.Triple w s (findRootP ![levelBase base n ℓ, nodeCount n, n, x]) (t.ht + 1)
      fun res s' => s' = s ∧ res = t.root := by
  obtain ⟨ctx, l, r, hplug⟩ := exists_zipper_of_mem_inorder hx
  have hxN : x < nodeCount n := by have := (hm.mem_bounds hx).2; unfold nodeCount; omega
  have hlt_x : levelBase base n ℓ + 2 * nodeCount n + x < s.frontier := by
    have := field_addr_lt_levelStride (k := 2) (by decide) hxN; omega
  have hlen : ctx.length + 1 ≤ t.ht := by
    have h1 := length_add_ht_le_plug_ht ctx (.node x l r)
    rw [hplug] at h1; simp only [NodeTree.ht] at h1; omega
  have hm' : (plug ctx (.node x l r)).Matches n (LevelMem.ofMem n base ℓ s.mem) 0 := hplug ▸ hm
  obtain ⟨hv, hst, hres, hcost⟩ := findRootLoop_spec (w := w) hfr ctx (3 * n + 1) (.node x l r)
    (by omega) (by simp) hm'
  rw [Realization.triple_iff_realization]
  dsimp only [findRootP, NodeTree.root] at hv hst hres hcost ⊢
  have h0e : (![levelBase base n ℓ, nodeCount n, n, x] : Fin 4 → ℕ) 0 = levelBase base n ℓ := rfl
  have h1e : (![levelBase base n ℓ, nodeCount n, n, x] : Fin 4 → ℕ) 1 = nodeCount n := rfl
  have h2e : (![levelBase base n ℓ, nodeCount n, n, x] : Fin 4 → ℕ) 2 = n := rfl
  have h3e : (![levelBase base n ℓ, nodeCount n, n, x] : Fin 4 → ℕ) 3 = x := rfl
  simp only [h0e, h1e, h2e, h3e]
  refine ⟨validHistory_read_bind hlt_x (validHistory_bind_step hv (validHistory_pure w _ _)),
    by rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
           memoryCost_bind', memoryCost_pure, hcost]; omega,
    by rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst,
           StateTransitionSpec.clientState_pure],
    by rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind,
           StateTransitionSpec.clientResult_pure, hres, hplug]⟩

/-- Helper: descent loop of `findFlaggedP` finds a flagged node in `≤ 4 * t.ht` reads. -/
theorem findFlaggedLoop_spec {w base n ℓ bit : ℕ} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) :
    ∀ (t : NodeTree) (fuel par : ℕ), t.ht ≤ fuel →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) par →
      0 < (t.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit) →
      ∀ (r0 : ℕ),
      let d : Fin 5 → ℕ := ![levelBase base n ℓ, nodeCount n, n, r0, bit]
      Memory.Triple w s (boundedWhile (fun _ st => 0 < st.2) findFlaggedStepP d fuel (t.root, 1))
        (4 * t.ht) fun res s' =>
          s' = s ∧
          res.1 ∈ t.inorder ∧
          0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask res.1 &&& bit) ∧
          res.2 = 0 := by
  intro t
  induction t with
  | nil => intro _ _ _ _ hmask; simp [NodeTree.aggMask] at hmask
  | node x l r ihl ihr =>
    intro fuel par hle hm hmask r0
    cases fuel with
    | zero => simp [NodeTree.ht] at hle
    | succ fuel' =>
      obtain ⟨hx1, hx2, hLx, hRx, _, _, _, _, hml, hmr⟩ := hm
      have hxN : x < nodeCount n := by unfold nodeCount; omega
      have hlN := hml.root_lt_nodeCount
      have hlt := field_addr_lt_frontier hfr
      have hLx' := mem_left_of_ofMem hxN hLx
      have hRx' := mem_right_of_ofMem hxN hRx
      have hmL' := mem_mask_of_matches hnil hml
      have how' := mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hxN
      let d : Fin 5 → ℕ := ![levelBase base n ℓ, nodeCount n, n, r0, bit]
      have hd0 : d 0 = levelBase base n ℓ := rfl
      have hd1 : d 1 = nodeCount n := rfl
      have hd4 : d 4 = bit := rfl
      have hbw : boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findFlaggedStepP d (fuel' + 1) (x,
        1) =
          (findFlaggedStepP (d, (x, 1)) >>=
            boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findFlaggedStepP d fuel') := by
        simp [boundedWhile, ← PFunctor.FreeM.bind_eq_bind]
      have hstep_of (res : ℕ × ℕ) (c : ℕ)
          (hst1 : (Memory.spec 0).clientState s (findFlaggedStepP (d, (x, 1))) = s)
          (hres1 : (Memory.spec 0).clientResult s (findFlaggedStepP (d, (x, 1))) = res)
          (hv1 : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (findFlaggedStepP (d, (x, 1)))))
          (hc1 : memoryCost (findFlaggedStepP (d, (x, 1))) s = c)
          (hnext : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
              (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findFlaggedStepP d fuel' res)) ∧
            memoryCost (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findFlaggedStepP d fuel' res)
              s + c ≤ 4 * (NodeTree.node x l r).ht ∧
            (Memory.spec 0).clientState s
              (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findFlaggedStepP d fuel' res) = s ∧
            ((Memory.spec 0).clientResult s
              (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findFlaggedStepP d fuel' res)).1 ∈
              (NodeTree.node x l r).inorder ∧
            0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask ((Memory.spec 0).clientResult s
              (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findFlaggedStepP d fuel' res)).1
              &&& bit) ∧
            ((Memory.spec 0).clientResult s
              (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findFlaggedStepP d fuel' res)).2 = 0) :
          Memory.Triple w s (boundedWhile (fun _ (st : ℕ × ℕ) => 0 < st.2) findFlaggedStepP d
            (fuel' + 1) ((NodeTree.node x l r).root, 1)) (4 * (NodeTree.node x l r).ht)
            fun res s' => s' = s ∧ res.1 ∈ (NodeTree.node x l r).inorder ∧
              0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask res.1 &&& bit) ∧ res.2 = 0 := by
        rw [Realization.triple_iff_realization]; dsimp only [NodeTree.root]; rw [hbw]
        obtain ⟨hv2, hc2, hst2, hmem2, hbit2, hz2⟩ := hnext
        exact ⟨validHistory_bind_step hv1 (by rw [hst1, hres1]; exact hv2),
          by rw [memoryCost_bind', hc1, hst1, hres1]; omega,
          by rw [StateTransitionSpec.clientState_bind, hst1, hres1]; exact hst2,
          by rw [StateTransitionSpec.clientResult_bind, hst1, hres1]; exact hmem2,
          by rw [StateTransitionSpec.clientResult_bind, hst1, hres1]; exact hbit2,
          by rw [StateTransitionSpec.clientResult_bind, hst1, hres1]; exact hz2⟩
      have hhv_pre {q : ℕ → ℕ → Memory.Prog (ℕ × ℕ)}
          (hq : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (q l.root
              (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask)))) :
          (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (do let a ← Memory.read (levelBase base n ℓ + x)
                let b ← Memory.read (levelBase base n ℓ + 5 * nodeCount n + a)
                q a b)) := by
        refine validHistory_read_bind
          (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) x hxN) ?_
        rw [hLx']
        refine validHistory_read_bind (hlt 5 (by decide) l.root hlN) ?_
        rw [hmL']; exact hq
      by_cases hLpos : 0 < (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit)
      · obtain ⟨hv2, hc2, hst2, hmem2, hbit2, hz2⟩ := Realization.triple_iff_realization.mp
          (ihl fuel' x (by simp [NodeTree.ht] at hle; omega) hml hLpos r0)
        exact hstep_of (l.root, 1) 2
          (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
              rw [clientState_bind_read, hLx', clientState_bind_read, hmL']
              simp only [hLpos, ↓reduceIte]; rfl)
          (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
              rw [clientResult_bind_read, hLx', clientResult_bind_read, hmL']
              simp only [hLpos, ↓reduceIte]; rfl)
          (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
              exact hhv_pre (by simp only [hLpos, ↓reduceIte]; exact validHistory_pure w _ _))
          (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
              rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hLx',
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hmL']
              simp only [hLpos, ↓reduceIte, memoryCost_pure])
          ⟨hv2, by dsimp only [d]; simp only [NodeTree.ht]; omega, hst2,
            List.mem_append_left _ (List.mem_append_left _ hmem2), hbit2, hz2⟩
      · by_cases hOwpos : 0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit)
        · have hstop : boundedWhile (fun (_ : Fin 5 → ℕ) (st : ℕ × ℕ) => 0 < st.2)
              findFlaggedStepP d fuel' (x, 0) = pure (x, 0) := by
            cases fuel' with
            | zero => rfl
            | succ k => exact boundedWhile_of_not _ _ _ (k + 1) (x, 0) (by simp)
          exact hstep_of (x, 0) 3
            (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
                rw [clientState_bind_read, hLx', clientState_bind_read, hmL']
                simp only [hLpos, ↓reduceIte]; rw [clientState_bind_read, how']
                simp only [hOwpos, ↓reduceIte]; rfl)
            (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
                rw [clientResult_bind_read, hLx', clientResult_bind_read, hmL']
                simp only [hLpos, ↓reduceIte]; rw [clientResult_bind_read, how']
                simp only [hOwpos, ↓reduceIte]; rfl)
            (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
                refine hhv_pre ?_; simp only [hLpos, ↓reduceIte]
                refine validHistory_read_bind (hlt 6 (by decide) x hxN) ?_
                rw [how']; simp only [hOwpos, ↓reduceIte]; exact validHistory_pure w _ _)
            (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
                rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hLx',
                  memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hmL']
                simp only [hLpos, ↓reduceIte]
                rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, how']
                simp only [hOwpos, ↓reduceIte, memoryCost_pure])
            ⟨by rw [hstop]; exact validHistory_pure w _ _,
              by rw [hstop, memoryCost_pure]; simp [NodeTree.ht]; omega,
              by rw [hstop, StateTransitionSpec.clientState_pure],
              by rw [hstop, StateTransitionSpec.clientResult_pure]; simp [NodeTree.inorder],
              by rw [hstop, StateTransitionSpec.clientResult_pure]; exact hOwpos,
              by rw [hstop, StateTransitionSpec.clientResult_pure]⟩
        · have hRpos : 0 < (r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit) := by
            have hL0 : l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit = 0 := by omega
            have hO0 : (LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit = 0 := by omega
            simp only [NodeTree.aggMask] at hmask
            rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left,
              Nat.and_comm bit, Nat.and_comm bit, Nat.and_comm bit, hL0, hO0,
              Nat.zero_or, Nat.zero_or] at hmask
            exact hmask
          obtain ⟨hv2, hc2, hst2, hmem2, hbit2, hz2⟩ := Realization.triple_iff_realization.mp
            (ihr fuel' x (by simp [NodeTree.ht] at hle; omega) hmr hRpos r0)
          exact hstep_of (r.root, 1) 4
            (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
                rw [clientState_bind_read, hLx', clientState_bind_read, hmL']
                simp only [hLpos, ↓reduceIte]; rw [clientState_bind_read, how']
                simp only [hOwpos, ↓reduceIte]; rw [clientState_bind_read]; rfl)
            (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
                rw [clientResult_bind_read, hLx', clientResult_bind_read, hmL']
                simp only [hLpos, ↓reduceIte]; rw [clientResult_bind_read, how']
                simp only [hOwpos, ↓reduceIte]; rw [clientResult_bind_read, hRx']; rfl)
            (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
                refine hhv_pre ?_; simp only [hLpos, ↓reduceIte]
                refine validHistory_read_bind (hlt 6 (by decide) x hxN) ?_
                rw [how']; simp only [hOwpos, ↓reduceIte]
                exact validHistory_read_bind
                  (by simpa only [Nat.one_mul] using hlt 1 (by decide) x hxN)
                  (validHistory_pure w _ _))
            (by dsimp only [findFlaggedStepP]; simp only [hd0, hd1, hd4]
                rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hLx',
                  memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hmL']
                simp only [hLpos, ↓reduceIte]
                rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, how']
                simp only [hOwpos, ↓reduceIte]
                rw [memoryCost_bind', memoryCost_read, memoryCost_pure])
            ⟨hv2, by dsimp only [d]; simp only [NodeTree.ht]; omega, hst2,
              List.mem_append_right _ hmem2, hbit2, hz2⟩
/-- Canonical `Memory.Triple` specification of `findFlaggedP` (read-only, `cost ≤ 4 * t.ht`). -/
theorem findFlaggedP_spec {w base n ℓ bit par : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) par)
    (hmask : 0 < (t.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit))
    (hht : t.ht ≤ 3 * n + 1) :
    Memory.Triple w s (findFlaggedP ![levelBase base n ℓ, nodeCount n, n, t.root, bit])
      (4 * t.ht) fun res s' =>
        s' = s ∧
        res ∈ t.inorder ∧
        0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask res &&& bit) := by
  obtain ⟨hv, hc, hst, hmem, hbit, _⟩ := Realization.triple_iff_realization.mp
    (findFlaggedLoop_spec (w := w) hfr hnil t (3 * n + 1) par hht hm hmask t.root)
  rw [Realization.triple_iff_realization]
  dsimp only [findFlaggedP]
  have h2e : (![levelBase base n ℓ, nodeCount n, n, t.root, bit] : Fin 5 → ℕ) 2 = n := rfl
  have h3e : (![levelBase base n ℓ, nodeCount n, n, t.root, bit] : Fin 5 → ℕ) 3 = t.root := rfl
  simp only [h2e, h3e]
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [memoryCost_bind', memoryCost_pure]; omega,
    by rw [StateTransitionSpec.clientState_bind, hst, StateTransitionSpec.clientState_pure],
    by rw [StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]; exact hmem,
    by rw [StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]; exact hbit⟩

/-- Every frame on the zipper `ctx` matches `M` in `left`, `right`, `parent`, `height`, `sz`, and
sibling subtrees (leaving only `mask` along the spine unverified). -/
private def SpineMatches (n : ℕ) (M : LevelMem n) : List ZipperFrame → NodeTree → Prop
  | [], _ => True
  | ⟨.left, id, sib⟩ :: ctx, child =>
    1 ≤ id ∧ id ≤ 3 * n ∧ M.left id = child.root ∧ M.right id = sib.root ∧
    M.parent id = (match ctx with | [] => 0 | g :: _ => g.node) ∧
    M.height id = max child.ht sib.ht + 1 ∧
    M.sz id = child.vertCount n + (if 1 ≤ id ∧ id ≤ n then 1 else 0) + sib.vertCount n ∧
    sib.Matches n M id ∧ SpineMatches n M ctx (.node id child sib)
  | ⟨.right, id, sib⟩ :: ctx, child =>
    1 ≤ id ∧ id ≤ 3 * n ∧ M.left id = sib.root ∧ M.right id = child.root ∧
    M.parent id = (match ctx with | [] => 0 | g :: _ => g.node) ∧
    M.height id = max sib.ht child.ht + 1 ∧
    M.sz id = sib.vertCount n + (if 1 ≤ id ∧ id ≤ n then 1 else 0) + child.vertCount n ∧
    sib.Matches n M id ∧ SpineMatches n M ctx (.node id sib child)

private theorem spineMatches_setF_mask {n x v : ℕ} {M : LevelMem n} :
    ∀ {ctx : List ZipperFrame} {child : NodeTree},
      (plug ctx child).inorder.Nodup → x ∈ child.inorder →
      SpineMatches n M ctx child → SpineMatches n (M.setF 5 x v) ctx child
  | [], _, _, _, _ => trivial
  | ⟨.left, id, sib⟩ :: ctx, child, hnd, hx, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
    have hnx : x ∉ sib.inorder := by
      obtain ⟨pre, suf, heq⟩ := plug_inorder ctx (.node id child sib)
      rw [plug, heq] at hnd
      have hmid := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
      exact (NodeTree.nodup_node_iff.mp hmid).2.2.2.2 x hx
    exact ⟨h1, h2, by simp [LevelMem.setF, h3], by simp [LevelMem.setF, h4],
      by simp [LevelMem.setF, h5], by simp [LevelMem.setF, h6], by simp [LevelMem.setF, h7],
      LevelMem.matches_setF_of_notMem (k := 5) (v := v) (by decide) hnx h8,
      spineMatches_setF_mask hnd (by simp [NodeTree.inorder, hx]) h9⟩
  | ⟨.right, id, sib⟩ :: ctx, child, hnd, hx, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
    have hnx : x ∉ sib.inorder := by
      obtain ⟨pre, suf, heq⟩ := plug_inorder ctx (.node id sib child)
      rw [plug, heq] at hnd
      have hmid := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
      exact fun hs => (NodeTree.nodup_node_iff.mp hmid).2.2.2.2 x hs hx
    exact ⟨h1, h2, by simp [LevelMem.setF, h3], by simp [LevelMem.setF, h4],
      by simp [LevelMem.setF, h5], by simp [LevelMem.setF, h6], by simp [LevelMem.setF, h7],
      LevelMem.matches_setF_of_notMem (k := 5) (v := v) (by decide) hnx h8,
      spineMatches_setF_mask hnd (by simp [NodeTree.inorder, hx]) h9⟩

/-- Extract `SpineMatches` from a full `NodeTree.Matches` along any zipper decomposition. -/
private theorem matches_to_spine {n : ℕ} {M : LevelMem n} :
    ∀ (ctx : List ZipperFrame) (sub : NodeTree),
      (plug ctx sub).Matches n M 0 →
      sub.Matches n M (match ctx with | [] => 0 | g :: _ => g.node) ∧ SpineMatches n M ctx sub
  | [], sub, hm => ⟨hm, trivial⟩
  | ⟨.left, id, sib⟩ :: ctx, sub, hm => by
    obtain ⟨hm', hsp⟩ := matches_to_spine ctx (.node id sub sib) hm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, hml, hmr⟩ := hm'
    exact ⟨hml, h1, h2, h3, h4, h5, h6, h7, hmr, hsp⟩
  | ⟨.right, id, sib⟩ :: ctx, sub, hm => by
    obtain ⟨hm', hsp⟩ := matches_to_spine ctx (.node id sib sub) hm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, hml, hmr⟩ := hm'
    exact ⟨hmr, h1, h2, h3, h4, h5, h6, h7, hml, hsp⟩

/-- One step of `updateAncStepP` refreshes `mask` at `x` and returns its parent `par`. -/
private theorem updateAncStepP_spec {w base n ℓ x par x0 : ℕ} {l r : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 3 * n) (hnl : x ∉ l.inorder) (hnr : x ∉ r.inorder)
    (hLx : (LevelMem.ofMem n base ℓ s.mem).left x = l.root)
    (hRx : (LevelMem.ofMem n base ℓ s.mem).right x = r.root)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent x = par)
    (hHx : (LevelMem.ofMem n base ℓ s.mem).height x = max l.ht r.ht + 1)
    (hSx : (LevelMem.ofMem n base ℓ s.mem).sz x =
      l.vertCount n + (if 1 ≤ x ∧ x ≤ n then 1 else 0) + r.vertCount n)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) x)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) x) :
    let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x0]
    let p := updateAncStepP (d, x)
    let s' := (Memory.spec 0).clientState s p
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    (Memory.spec 0).clientResult s p = par ∧
    s'.frontier = s.frontier ∧
    memoryCost p s = 7 ∧
    OnlyModNodes base n ℓ [x] s.mem s'.mem ∧
    (∃ v, LevelMem.ofMem n base ℓ s'.mem = (LevelMem.ofMem n base ℓ s.mem).setF 5 x v) ∧
    (NodeTree.node x l r).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  have hxN : x < nodeCount n := by unfold nodeCount; omega
  have hlN := hml.root_lt_nodeCount
  have hrN := hmr.root_lt_nodeCount
  have hlt := field_addr_lt_frontier hfr
  have hLx' := mem_left_of_ofMem hxN hLx
  have hRx' := mem_right_of_ofMem hxN hRx
  have hmL' := mem_mask_of_matches hnil hml
  have hmR' := mem_mask_of_matches hnil hmr
  have how' := mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hxN
  have hor3 : ∀ a b, a ≤ 3 → b ≤ 3 → a ||| b ≤ 3 := fun a b ha hb => by
    have := Nat.or_lt_two_pow (x := a) (y := b) (n := 2) (by omega) (by omega); omega
  set newM := (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask |||
    r.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask) |||
    (LevelMem.ofMem n base ℓ s.mem).ownMask x
  have hfitM : Fits w newM := hwords.of_le ((hor3 _ _
    (hor3 _ _ (NodeTree.aggMask_le_three hown l) (NodeTree.aggMask_le_three hown r))
    (hown x)).trans (by omega))
  have hPx' : Function.update s.mem (levelBase base n ℓ + 5 * nodeCount n + x) newM
      (levelBase base n ℓ + 2 * nodeCount n + x) = par := by
    rw [Function.update_of_ne (fun h => by have := (field_addr_inj hxN hxN h).1; omega)]
    simpa only [LevelMem.ofMem, hxN, ↓reduceIte] using hPx
  have hd0 : (![levelBase base n ℓ, nodeCount n, n, x0] : Fin 4 → ℕ) 0 = levelBase base n ℓ := rfl
  have hd1 : (![levelBase base n ℓ, nodeCount n, n, x0] : Fin 4 → ℕ) 1 = nodeCount n := rfl
  have hst : (Memory.spec 0).clientState s (updateAncStepP (![levelBase base n ℓ, nodeCount n, n,
    x0], x)) =
      ⟨Function.update s.mem (levelBase base n ℓ + 5 * nodeCount n + x) newM, s.frontier⟩ := by
    dsimp only [updateAncStepP]; simp only [hd0, hd1]
    rw [clientState_bind_read, hLx', clientState_bind_read, hRx', clientState_bind_read, hmL',
      clientState_bind_read, hmR', clientState_bind_read, how', clientState_bind_write]; rfl
  have hres : (Memory.spec 0).clientResult s (updateAncStepP (![levelBase base n ℓ, nodeCount n, n,
    x0], x)) =
      par := by
    dsimp only [updateAncStepP]; simp only [hd0, hd1]
    rw [clientResult_bind_read, hLx', clientResult_bind_read, hRx', clientResult_bind_read, hmL',
      clientResult_bind_read, hmR', clientResult_bind_read, how', clientResult_bind_write,
      clientResult_read]; exact hPx'
  have hv : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (updateAncStepP (![levelBase base n ℓ, nodeCount n, n, x0],
        x))) := by
    dsimp only [updateAncStepP]; simp only [hd0, hd1]
    refine validHistory_read_bind
      (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) x hxN) ?_
    rw [hLx']
    refine validHistory_read_bind (by simpa only [Nat.one_mul] using hlt 1 (by decide) x hxN) ?_
    rw [hRx']
    refine validHistory_read_bind (hlt 5 (by decide) l.root hlN) ?_
    rw [hmL']
    refine validHistory_read_bind (hlt 5 (by decide) r.root hrN) ?_
    rw [hmR']
    refine validHistory_read_bind (hlt 6 (by decide) x hxN) ?_
    rw [how']
    refine validHistory_write_bind (hlt 5 (by decide) x hxN) hfitM ?_
    exact validHistory_read (hlt 2 (by decide) x hxN)
  have hcost : memoryCost (updateAncStepP (![levelBase base n ℓ, nodeCount n, n, x0], x)) s = 7 :=
    by
    dsimp only [updateAncStepP]; simp only [hd0, hd1]
    simp only [memoryCost_bind', memoryCost_read, memoryCost_write]
  have hof := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 5) (i := x)
    (v := newM) (mem := s.mem) (by decide) hxN
  refine ⟨hv, hres, by rw [hst], hcost,
    by rw [hst]; exact OnlyModNodes.of_update (by decide) (List.mem_singleton.mpr rfl),
    ⟨newM, by rw [hst]; exact hof⟩, ?_⟩
  rw [hst, hof]
  refine ⟨hx1, hx2, by simp [LevelMem.setF, hLx], by simp [LevelMem.setF, hRx],
    by simp [LevelMem.setF, hPx], by simp [LevelMem.setF, hHx, NodeTree.ht],
    by simp [LevelMem.setF, hSx, NodeTree.vertCount],
    ?_, LevelMem.matches_setF_of_notMem (k := 5) (v := newM) (by decide) hnl hml,
    LevelMem.matches_setF_of_notMem (k := 5) (v := newM) (by decide) hnr hmr⟩
  have hown_eq : ((LevelMem.ofMem n base ℓ s.mem).setF 5 x newM).ownMask =
      (LevelMem.ofMem n base ℓ s.mem).ownMask := by funext j; simp [LevelMem.setF]
  rw [hown_eq]; simp only [LevelMem.setF, and_self, ↓reduceIte, NodeTree.aggMask, newM]
  rw [Nat.or_assoc, Nat.or_comm (r.aggMask _), ← Nat.or_assoc]

/-- Loop specification of `updateAncestorsP`: refreshes `mask` along `x :: ctx` in
`7 * (ctx.length + 1)` memory operations. -/
private theorem updateAncestorsLoop_spec {w base n ℓ x0 : ℕ} (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel x : ℕ) (l r : NodeTree) (s : Memory.State),
      ctx.length + 1 ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      (plug ctx (.node x l r)).inorder.Nodup →
      1 ≤ x → x ≤ 3 * n →
      (LevelMem.ofMem n base ℓ s.mem).left x = l.root →
      (LevelMem.ofMem n base ℓ s.mem).right x = r.root →
      (LevelMem.ofMem n base ℓ s.mem).parent x = (match ctx with | [] => 0 | g :: _ => g.node) →
      (LevelMem.ofMem n base ℓ s.mem).height x = max l.ht r.ht + 1 →
      (LevelMem.ofMem n base ℓ s.mem).sz x =
        l.vertCount n + (if 1 ≤ x ∧ x ≤ n then 1 else 0) + r.vertCount n →
      l.Matches n (LevelMem.ofMem n base ℓ s.mem) x →
      r.Matches n (LevelMem.ofMem n base ℓ s.mem) x →
      SpineMatches n (LevelMem.ofMem n base ℓ s.mem) ctx (.node x l r) →
      let d : Fin 4 → ℕ := ![levelBase base n ℓ, nodeCount n, n, x0]
      let prog := boundedWhile (fun _ cur => 0 < cur) updateAncStepP d fuel x
      let s' := (Memory.spec 0).clientState s prog
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      s'.frontier = s.frontier ∧
      memoryCost prog s = 7 * (ctx.length + 1) ∧
      OnlyModNodes base n ℓ (x :: ctx.map (·.node)) s.mem s'.mem ∧
      (plug ctx (.node x l r)).Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel x l r s hle hfr hnil hown hnd hx1 hx2 hLx hRx hPx hHx hSx hml hmr _
    cases fuel with
    | zero => omega
    | succ fuel' =>
      obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
      obtain ⟨hv1, hres1, hfr1, hc1, hmod1, _, hm1⟩ :=
        updateAncStepP_spec (w := w) (x0 := x0) hfr hwords hnil hown hx1 hx2 hnl hnr
          hLx hRx hPx hHx hSx hml hmr
      have hbw : boundedWhile (fun _ cur => 0 < cur) updateAncStepP
          ![levelBase base n ℓ, nodeCount n, n, x0] (fuel' + 1) x =
          (updateAncStepP (![levelBase base n ℓ, nodeCount n, n, x0], x) >>=
            boundedWhile (fun _ cur => 0 < cur) updateAncStepP
              ![levelBase base n ℓ, nodeCount n, n, x0] fuel') := by
        simp [boundedWhile, show 0 < x by omega, ← PFunctor.FreeM.bind_eq_bind]
      have hstop : boundedWhile (fun _ cur => 0 < cur) updateAncStepP
          ![levelBase base n ℓ, nodeCount n, n, x0] fuel' 0 = pure 0 := by
        cases fuel' with
        | zero => rfl
        | succ k => exact boundedWhile_of_not _ _ _ (k + 1) 0 (by decide)
      simp only [hbw, List.map_nil, List.length_nil]
      refine ⟨validHistory_bind_step hv1 (by rw [hres1, hstop]; exact validHistory_pure w _ _),
        by rw [StateTransitionSpec.clientState_bind, hres1, hstop,
               StateTransitionSpec.clientState_pure, hfr1],
        by rw [memoryCost_bind', hc1, hres1, hstop, memoryCost_pure],
        by rw [StateTransitionSpec.clientState_bind, hres1, hstop,
               StateTransitionSpec.clientState_pure]; exact hmod1,
        by rw [StateTransitionSpec.clientState_bind, hres1, hstop,
               StateTransitionSpec.clientState_pure]; exact hm1⟩
  | cons f ctx' ih =>
    intro fuel x l r s hle hfr hnil hown hnd hx1 hx2 hLx hRx hPx hHx hSx hml hmr hsp
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hnd_sub : (NodeTree.node x l r).inorder.Nodup := by
        obtain ⟨pre, suf, heq⟩ := plug_inorder (f :: ctx') (.node x l r)
        rw [heq] at hnd; exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
      obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd_sub
      obtain ⟨hv1, hres1, hfr1, hc1, hmod1, ⟨v, hM1⟩, hm1⟩ :=
        updateAncStepP_spec (w := w) (x0 := x0) hfr hwords hnil hown hx1 hx2 hnl hnr
          hLx hRx hPx hHx hSx hml hmr
      set s₁ := (Memory.spec 0).clientState s
        (updateAncStepP (![levelBase base n ℓ, nodeCount n, n, x0], x))
      have hxN : x < nodeCount n := by unfold nodeCount; omega
      have hS_x : ∀ i ∈ [x], i < nodeCount n := fun i hi => by
        simp only [List.mem_singleton] at hi; exact hi ▸ hxN
      have hnil1 := hmod1.preserves_nilZero hS_x (by simp; omega) hnil
      have hown1 : ∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3 := by
        rw [hmod1.preserves_ownMask hS_x]; exact hown
      have hsp1 : SpineMatches n (LevelMem.ofMem n base ℓ s₁.mem) (f :: ctx') (.node x l r) := by
        rw [hM1]; exact spineMatches_setF_mask hnd (by simp [NodeTree.inorder]) hsp
      have hbw : boundedWhile (fun _ cur => 0 < cur) updateAncStepP
          ![levelBase base n ℓ, nodeCount n, n, x0] (fuel' + 1) x =
          (updateAncStepP (![levelBase base n ℓ, nodeCount n, n, x0], x) >>=
            boundedWhile (fun _ cur => 0 < cur) updateAncStepP
              ![levelBase base n ℓ, nodeCount n, n, x0] fuel') := by
        simp [boundedWhile, show 0 < x by omega, ← PFunctor.FreeM.bind_eq_bind]
      cases f with
      | mk side fid sib =>
        have hstep_ih :
            (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁
              (boundedWhile (fun _ cur => 0 < cur) updateAncStepP
                ![levelBase base n ℓ, nodeCount n, n, x0] fuel' fid)) ∧
            ((Memory.spec 0).clientState s₁
              (boundedWhile (fun _ cur => 0 < cur) updateAncStepP
                ![levelBase base n ℓ, nodeCount n, n, x0] fuel' fid)).frontier = s₁.frontier ∧
            memoryCost (boundedWhile (fun _ cur => 0 < cur) updateAncStepP
              ![levelBase base n ℓ, nodeCount n, n, x0] fuel' fid) s₁ = 7 * (ctx'.length + 1) ∧
            OnlyModNodes base n ℓ (fid :: ctx'.map ZipperFrame.node) s₁.mem
              ((Memory.spec 0).clientState s₁
                (boundedWhile (fun _ cur => 0 < cur) updateAncStepP
                  ![levelBase base n ℓ, nodeCount n, n, x0] fuel' fid)).mem ∧
            (plug (⟨side, fid, sib⟩ :: ctx') (.node x l r)).Matches n
              (LevelMem.ofMem n base ℓ ((Memory.spec 0).clientState s₁
                (boundedWhile (fun _ cur => 0 < cur) updateAncStepP
                  ![levelBase base n ℓ, nodeCount n, n, x0] fuel' fid)).mem) 0 := by
          cases side with
          | left =>
            obtain ⟨hf1, hf2, hfL, hfR, hfP, hfH, hfS, hmsib, hsp'⟩ := hsp1
            exact ih fuel' fid (.node x l r) sib s₁ (by simp at hle; omega) (hfr1 ▸ hfr)
              hnil1 hown1 hnd hf1 hf2 hfL hfR hfP hfH hfS hm1 hmsib hsp'
          | right =>
            obtain ⟨hf1, hf2, hfL, hfR, hfP, hfH, hfS, hmsib, hsp'⟩ := hsp1
            exact ih fuel' fid sib (.node x l r) s₁ (by simp at hle; omega) (hfr1 ▸ hfr)
              hnil1 hown1 hnd hf1 hf2 hfL hfR hfP hfH hfS hmsib hm1 hsp'
        obtain ⟨hv2, hfr2, hc2, hmod2, hm2⟩ := hstep_ih
        simp only [hbw, List.map_cons, List.length_cons]
        refine ⟨validHistory_bind_step hv1 (by rw [hres1]; exact hv2),
          by rw [StateTransitionSpec.clientState_bind, hres1, hfr2, hfr1],
          by rw [memoryCost_bind', hc1, hres1, hc2]; omega,
          by rw [StateTransitionSpec.clientState_bind, hres1]
             exact (hmod1.trans hmod2).mono (by simp),
          by rw [StateTransitionSpec.clientState_bind, hres1]; exact hm2⟩

/-- Canonical `Memory.Triple` specification of `updateAncestorsP` after updating `ownMask[x]`:
restores `t.Matches` in `≤ 7 * t.ht` memory operations. -/
theorem updateAncestorsP_spec {w base n ℓ x : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : t.inorder.Nodup) (hx : x ∈ t.inorder) (hht : t.ht ≤ 3 * n + 1)
    {M_old : LevelMem n} (hm_old : t.Matches n M_old 0)
    (hM_diff : ∀ i, (LevelMem.ofMem n base ℓ s.mem).left i = M_old.left i ∧
      (LevelMem.ofMem n base ℓ s.mem).right i = M_old.right i ∧
      (LevelMem.ofMem n base ℓ s.mem).parent i = M_old.parent i ∧
      (LevelMem.ofMem n base ℓ s.mem).height i = M_old.height i ∧
      (LevelMem.ofMem n base ℓ s.mem).sz i = M_old.sz i ∧
      (LevelMem.ofMem n base ℓ s.mem).mask i = M_old.mask i)
    (hown_diff : ∀ i, i ≠ x → (LevelMem.ofMem n base ℓ s.mem).ownMask i = M_old.ownMask i) :
    Memory.Triple w s (updateAncestorsP ![levelBase base n ℓ, nodeCount n, n, x]) (7 * t.ht)
      fun _ s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ t.inorder s.mem s'.mem ∧
        t.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  obtain ⟨ctx, l, r, hplug⟩ := exists_zipper_of_mem_inorder hx
  have hlen : ctx.length + 1 ≤ t.ht := by
    have h1 := length_add_ht_le_plug_ht ctx (.node x l r)
    rw [hplug] at h1; simp only [NodeTree.ht] at h1; omega
  have hm_congr_no_x : ∀ (u : NodeTree) (p : ℕ), x ∉ u.inorder →
      u.Matches n M_old p → u.Matches n (LevelMem.ofMem n base ℓ s.mem) p :=
    fun u p hnx hu => NodeTree.Matches.congr (fun i hi => by
      have hne : i ≠ x := fun h => hnx (h ▸ hi)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM_diff i
      exact ⟨h1, h2, h3, h4, h5, h6, hown_diff i hne⟩) hu
  have hsp_congr : ∀ (c : List ZipperFrame) (sub : NodeTree),
      (plug c sub).inorder.Nodup → x ∈ sub.inorder →
      SpineMatches n M_old c sub → SpineMatches n (LevelMem.ofMem n base ℓ s.mem) c sub := by
    intro c; induction c with
    | nil => intros; trivial
    | cons g cs ihc =>
      intro sub hndc hxsub hsp
      cases g with
      | mk side gid gsib =>
        obtain ⟨d1, d2, d3, d4, d5, _⟩ := hM_diff gid
        have hnx : x ∉ gsib.inorder := by
          let t' : NodeTree :=
            match side with | .left => .node gid sub gsib | .right => .node gid gsib sub
          obtain ⟨pre, suf, heq⟩ := plug_inorder cs t'
          have hnd' : (plug cs t').inorder.Nodup := by cases side <;> exact hndc
          rw [heq] at hnd'
          have hmid := (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.1
          cases side with
          | left => exact (NodeTree.nodup_node_iff.mp hmid).2.2.2.2 x hxsub
          | right => exact fun hs => (NodeTree.nodup_node_iff.mp hmid).2.2.2.2 x hs hxsub
        cases side with
        | left =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hsp
          exact ⟨h1, h2, d1.trans h3, d2.trans h4, d3.trans h5, d4.trans h6, d5.trans h7,
            hm_congr_no_x gsib gid hnx h8,
            ihc (.node gid sub gsib) hndc (by simp [NodeTree.inorder, hxsub]) h9⟩
        | right =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hsp
          exact ⟨h1, h2, d1.trans h3, d2.trans h4, d3.trans h5, d4.trans h6, d5.trans h7,
            hm_congr_no_x gsib gid hnx h8,
            ihc (.node gid gsib sub) hndc (by simp [NodeTree.inorder, hxsub]) h9⟩
  have hm_old' : (plug ctx (.node x l r)).Matches n M_old 0 := hplug ▸ hm_old
  obtain ⟨hmx_old, hsp_old⟩ := matches_to_spine ctx (.node x l r) hm_old'
  obtain ⟨hx1, hx2, hLx, hRx, hPx, hHx, hSx, _, hml_old, hmr_old⟩ := hmx_old
  obtain ⟨dx1, dx2, dx3, dx4, dx5, _⟩ := hM_diff x
  have hnd' : (plug ctx (.node x l r)).inorder.Nodup := hplug ▸ hnd
  have hnd_sub : (NodeTree.node x l r).inorder.Nodup := by
    obtain ⟨pre, suf, heq⟩ := plug_inorder ctx (.node x l r)
    rw [heq] at hnd'; exact (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.1
  obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd_sub
  obtain ⟨hv, hfr', hcost, hmod, hm'⟩ := updateAncestorsLoop_spec (w := w) (x0 := x) hwords
    ctx (3 * n + 1) x l r s (by omega) hfr hnil hown hnd' hx1 hx2
    (dx1.trans hLx) (dx2.trans hRx) (dx3.trans hPx) (dx4.trans hHx) (dx5.trans hSx)
    (hm_congr_no_x l x hnl hml_old) (hm_congr_no_x r x hnr hmr_old)
    (hsp_congr ctx (.node x l r) hnd' (by simp [NodeTree.inorder]) hsp_old)
  have hsub_in : ∀ i ∈ x :: ctx.map (·.node), i ∈ (plug ctx (.node x l r)).inorder := by
    have hctx_in : ∀ (c : List ZipperFrame) (sub : NodeTree) (i : ℕ),
        i ∈ c.map (·.node) → i ∈ (plug c sub).inorder := by
      intro c; induction c with
      | nil => intro _ _ hi; simp at hi
      | cons g cs ihc =>
        intro sub i hi
        simp only [List.map_cons, List.mem_cons] at hi
        cases g with
        | mk side gid gsib =>
          rcases hi with rfl | hi'
          · cases side
            · obtain ⟨pre, suf, heq⟩ := plug_inorder cs (.node i sub gsib)
              rw [plug, heq]; simp [NodeTree.inorder]
            · obtain ⟨pre, suf, heq⟩ := plug_inorder cs (.node i gsib sub)
              rw [plug, heq]; simp [NodeTree.inorder]
          · cases side <;> exact ihc _ i hi'
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi'
    · exact hplug.symm ▸ hx
    · exact hctx_in ctx (.node x l r) i hi'
  rw [Realization.triple_iff_realization]
  dsimp only [updateAncestorsP]
  have h2e : (![levelBase base n ℓ, nodeCount n, n, x] : Fin 4 → ℕ) 2 = n := rfl
  have h3e : (![levelBase base n ℓ, nodeCount n, n, x] : Fin 4 → ℕ) 3 = x := rfl
  simp only [h2e, h3e]
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [memoryCost_bind', memoryCost_pure, hcost]; omega,
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure, hfr'],
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hmod.mono (fun i hi => hplug ▸ hsub_in i hi),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hplug ▸ hm'⟩

/-! ### Internal Hoare-Triple Combinator (`ProgSpec`) Bridging to `Memory.Triple` -/

private def ProgSpec {α : Type} (w : ℕ) (p : Memory.Prog α) (s : Memory.State) (C : ℕ)
    (Post : α → Memory.State → Prop) : Prop :=
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
  memoryCost p s ≤ C ∧
  Post ((Memory.spec 0).clientResult s p) ((Memory.spec 0).clientState s p)

private theorem ProgSpec.to_triple {α : Type} {w C : ℕ} {p : Memory.Prog α} {s : Memory.State}
    {Post : α → Memory.State → Prop} (h : ProgSpec w p s C Post) :
    Memory.Triple w s p C Post :=
  Realization.triple_iff_realization.mpr h

private theorem ProgSpec.of_triple {α : Type} {w C : ℕ} {p : Memory.Prog α} {s : Memory.State}
    {Post : α → Memory.State → Prop} (h : Memory.Triple w s p C Post) :
    ProgSpec w p s C Post :=
  Realization.triple_iff_realization.mp h

private theorem ProgSpec.pure {α : Type} {w : ℕ} {a : α} {s : Memory.State}
    {Post : α → Memory.State → Prop} (h : Post a s) : ProgSpec w (pure a) s 0 Post :=
  ⟨validHistory_pure w s a, by rw [memoryCost_pure], h⟩

private theorem ProgSpec.read {w a : ℕ} {s : Memory.State} {Post : ℕ → Memory.State → Prop}
    (ha : a < s.frontier) (h : Post (s.mem a) s) : ProgSpec w (Memory.read a) s 1 Post :=
  ⟨validHistory_read ha, by rw [memoryCost_read], h⟩

private theorem ProgSpec.write {w a v : ℕ} {s : Memory.State} {Post : Unit → Memory.State → Prop}
    (ha : a < s.frontier) (hv : Fits w v) (h : Post () ⟨Function.update s.mem a v, s.frontier⟩) :
    ProgSpec w (Memory.write a v) s 1 Post :=
  ⟨validHistory_write ha hv, by rw [memoryCost_write], h⟩

private theorem ProgSpec.bind {α β : Type} {w C₁ C₂ : ℕ} {p : Memory.Prog α}
    {q : α → Memory.Prog β} {s : Memory.State} {Q : α → Memory.State → Prop}
    {Post : β → Memory.State → Prop} (hp : ProgSpec w p s C₁ Q)
    (hq : ∀ a s₁, Q a s₁ → ProgSpec w (q a) s₁ C₂ Post) :
    ProgSpec w (p >>= q) s (C₁ + C₂) Post := by
  obtain ⟨hv1, hc1, hq1⟩ := hp
  obtain ⟨hv2, hc2, hq2⟩ := hq _ _ hq1
  refine ⟨validHistory_bind_step hv1 hv2, ?_, ?_⟩
  · rw [memoryCost_bind']; omega
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]; exact hq2

private theorem ProgSpec.read_bind {β : Type} {w a C : ℕ} {q : ℕ → Memory.Prog β}
    {s : Memory.State} {Post : β → Memory.State → Prop} (ha : a < s.frontier)
    (hq : ProgSpec w (q (s.mem a)) s C Post) : ProgSpec w (Memory.read a >>= q) s (1 + C) Post :=
  (ProgSpec.read (Post := fun r s' => r = s.mem a ∧ s' = s) ha ⟨rfl, rfl⟩).bind fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩; exact hq

private theorem ProgSpec.write_bind {β : Type} {w a v C : ℕ} {q : Unit → Memory.Prog β}
    {s : Memory.State} {Post : β → Memory.State → Prop} (ha : a < s.frontier) (hv : Fits w v)
    (hq : ProgSpec w (q ()) ⟨Function.update s.mem a v, s.frontier⟩ C Post) :
    ProgSpec w (Memory.write a v >>= q) s (1 + C) Post :=
  (ProgSpec.write (Post := fun r s' => r = () ∧ s' = ⟨Function.update s.mem a v, s.frontier⟩)
    ha hv ⟨rfl, rfl⟩).bind fun _ _ h => by rcases h with ⟨rfl, rfl⟩; exact hq

private theorem ProgSpec.bind_exact {α β : Type} {w C₁ C₂ : ℕ} {p : Memory.Prog α}
    {q : α → Memory.Prog β} {s : Memory.State} {Q : α → Memory.State → Prop}
    {Post : β → Memory.State → Prop} (hp : ProgSpec w p s C₁ Q)
    (hq : ∀ a s₁, a = (Memory.spec 0).clientResult s p → s₁ = (Memory.spec 0).clientState s p →
      Q a s₁ → ProgSpec w (q a) s₁ C₂ Post) :
    ProgSpec w (p >>= q) s (C₁ + C₂) Post := by
  obtain ⟨hv1, hc1, hq1⟩ := hp
  obtain ⟨hv2, hc2, hq2⟩ := hq _ _ rfl rfl hq1
  refine ⟨validHistory_bind_step hv1 hv2, ?_, ?_⟩
  · rw [memoryCost_bind']; omega
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]; exact hq2

private theorem ProgSpec.bind_dep_exact {α β : Type} {w C₁ C : ℕ} {p : Memory.Prog α}
    {q : α → Memory.Prog β} {s : Memory.State} {Q : α → Memory.State → Prop}
    {Post : β → Memory.State → Prop} (hp : ProgSpec w p s C₁ Q)
    (hq : ∀ a s₁, a = (Memory.spec 0).clientResult s p → s₁ = (Memory.spec 0).clientState s p →
      Q a s₁ → ∃ C₂, C₁ + C₂ ≤ C ∧ ProgSpec w (q a) s₁ C₂ Post) :
    ProgSpec w (p >>= q) s C Post := by
  obtain ⟨hv1, hc1, hq1⟩ := hp
  obtain ⟨C₂, hle, hv2, hc2, hq2⟩ := hq _ _ rfl rfl hq1
  refine ⟨validHistory_bind_step hv1 hv2, ?_, ?_⟩
  · rw [memoryCost_bind']; omega
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]; exact hq2

private theorem ProgSpec.weaken {α : Type} {w C₁ C₂ : ℕ} {p : Memory.Prog α} {s : Memory.State}
    {P Q : α → Memory.State → Prop} (hC : C₁ ≤ C₂) (hPQ : ∀ a s', P a s' → Q a s')
    (h : ProgSpec w p s C₁ P) : ProgSpec w p s C₂ Q :=
  ⟨h.1, h.2.1.trans hC, hPQ _ _ h.2.2⟩

private theorem setRootParent_spec {w base n ℓ v par : ℕ} {t : NodeTree} {S : List ℕ}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hfit : Fits w v) (hnd : t.inorder.Nodup)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) par)
    (hS : t.root ≠ 0 → t.root ∈ S) :
    ProgSpec w (if 0 < t.root then Memory.write (levelBase base n ℓ + 2 * nodeCount n + t.root) v
      else pure ()) s 1 fun _ s' =>
      s'.frontier = s.frontier ∧ OnlyModNodes base n ℓ S s.mem s'.mem ∧
      LevelMem.ofMem n base ℓ s'.mem =
        (if t.root = 0 then LevelMem.ofMem n base ℓ s.mem
         else (LevelMem.ofMem n base ℓ s.mem).setF 2 t.root v) ∧
      t.Matches n (LevelMem.ofMem n base ℓ s'.mem) v := by
  have htN := hm.root_lt_nodeCount
  by_cases hp : 0 < t.root
  · simp only [hp, ↓reduceIte]
    have hne : t.root ≠ 0 := by omega
    refine ProgSpec.write (field_addr_lt_frontier hfr 2 (by decide) t.root htN) hfit
      ⟨rfl, OnlyModNodes.of_update (by decide) (hS hne),
       by simp only [hne, ↓reduceIte]; exact LevelMem.ofMem_update_field (by decide) htN, ?_⟩
    rw [LevelMem.ofMem_update_field (by decide) htN]
    cases t with
    | nil => simp [NodeTree.root] at hp
    | node _ _ _ => exact LevelMem.matches_setF_parent_root (by simp) hnd hm
  · simp only [hp, ↓reduceIte]
    have ht0 : t = .nil := by
      cases t with
      | nil => rfl
      | node _ _ _ => obtain ⟨h1, _⟩ := hm; simp [NodeTree.root] at hp; omega
    exact ProgSpec.weaken (C₁ := 0) (by decide) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, by simp [ht0, NodeTree.root],
        by rw [ht0]; trivial⟩)

private theorem parentLink_of_mem_eq_inorder {n par : ℕ} {M₁ M₂ : LevelMem n}
    {t₁ t₂ : NodeTree} {isLeft : Bool}
    (hpl : ParentLink n M₁ par t₁ isLeft) (hin : t₂.inorder = t₁.inorder)
    (hrt : t₂.root = t₁.root)
    (hL : M₂.left par = M₁.left par) (hR : M₂.right par = M₁.right par) :
    ParentLink n M₂ par t₂ isLeft := by
  rcases hpl with rfl | ⟨hp1, hp2, hnot, hpe⟩
  · exact Or.inl rfl
  · right; refine ⟨hp1, hp2, hin ▸ hnot, ?_⟩
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpe ⊢
    · exact ⟨hR.trans (hpe.1.trans hrt.symm), by rw [hL, hin]; exact hpe.2⟩
    · exact hL.trans (hpe.trans hrt.symm)

private theorem rebalance_read_child_hts {w base n ℓ cid C : ℕ} {l r : NodeTree}
    {s : Memory.State} {Post : ℕ → Memory.State → Prop}
    {k : ℕ → ℕ → ℕ → ℕ → Memory.Prog ℕ}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) (hcN : cid < nodeCount n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left cid = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right cid = r.root)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) cid)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) cid)
    (hcont : ProgSpec w (k l.root r.root l.ht r.ht) s C Post) :
    ProgSpec w (do
      let cL ← Memory.read (levelBase base n ℓ + cid)
      let cR ← Memory.read (levelBase base n ℓ + nodeCount n + cid)
      let hcL ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cL)
      let hcR ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cR)
      k cL cR hcL hcR) s (4 + C) Post := by
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + C)))) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using
      field_addr_lt_frontier hfr 0 (by decide) cid hcN) ?_
  rw [mem_left_of_ofMem hcN hL]
  refine ProgSpec.read_bind
    (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) cid hcN) ?_
  rw [mem_right_of_ofMem hcN hR]
  refine ProgSpec.read_bind
    (field_addr_lt_frontier hfr 3 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hml]
  refine ProgSpec.read_bind
    (field_addr_lt_frontier hfr 3 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hmr]; exact hcont

private theorem rebalance_par_pres_trans {n par : ℕ} {M₀ M₁ M₂ : LevelMem n} {isLeft : Bool}
    (hL1 : M₁.left par = M₀.left par) (hR1 : M₁.right par = M₀.right par)
    (hP1 : M₁.parent par = M₀.parent par) (hH1 : M₁.height par = M₀.height par)
    (hS1 : M₁.sz par = M₀.sz par) (hM1 : M₁.mask par = M₀.mask par)
    (hfin : par ≠ 0 → M₂.parent par = M₁.parent par ∧ M₂.height par = M₁.height par ∧
      M₂.sz par = M₁.sz par ∧ M₂.mask par = M₁.mask par ∧
      (if isLeft then M₂.right par = M₁.right par else M₂.left par = M₁.left par)) :
    par ≠ 0 → M₂.parent par = M₀.parent par ∧ M₂.height par = M₀.height par ∧
      M₂.sz par = M₀.sz par ∧ M₂.mask par = M₀.mask par ∧
      (if isLeft then M₂.right par = M₀.right par else M₂.left par = M₀.left par) := by
  intro hp0; obtain ⟨a1, a2, a3, a4, a5⟩ := hfin hp0
  refine ⟨a1.trans hP1, a2.trans hH1, a3.trans hS1, a4.trans hM1, ?_⟩
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at a5 ⊢
  · exact a5.trans hL1
  · exact a5.trans hR1

private theorem rebalance_onlyMod_single {base n ℓ id cid par : ℕ} {t mid : NodeTree}
    {m₀ m₁ m₂ : ℕ → ℕ}
    (hmod1 : OnlyModNodes base n ℓ [id] m₀ m₁)
    (hmod2 : OnlyModNodes base n ℓ ([id, cid, mid.root, par].filter (· ≠ 0)) m₁ m₂)
    (hid : id ∈ t.inorder) (hcid : cid ∈ t.inorder)
    (hmid : ∀ i ∈ mid.inorder, i ∈ t.inorder) :
    OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) m₀ m₂ :=
  (hmod1.trans hmod2).mono fun i hi => by
    simp only [List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hi ⊢
    rcases hi with rfl | ⟨h1, hne⟩
    · exact Or.inl hid
    · rcases h1 with rfl | rfl | rfl | rfl
      · exact Or.inl hid
      · exact Or.inl hcid
      · exact Or.inl (hmid _ (root_mem_inorder_of_ne_zero hne))
      · exact Or.inr ⟨rfl, hne⟩

private theorem rebalance_onlyMod_double {base n ℓ id cid zid par : ℕ} {t m1 m2 : NodeTree}
    {s₀ s₁ s₂ s₃ : ℕ → ℕ}
    (hmod1 : OnlyModNodes base n ℓ [id] s₀ s₁)
    (hmod2 : OnlyModNodes base n ℓ ([cid, zid, m1.root, id].filter (· ≠ 0)) s₁ s₂)
    (hmod3 : OnlyModNodes base n ℓ ([id, zid, m2.root, par].filter (· ≠ 0)) s₂ s₃)
    (hid : id ∈ t.inorder) (hcid : cid ∈ t.inorder) (hzid : zid ∈ t.inorder)
    (hm1 : ∀ i ∈ m1.inorder, i ∈ t.inorder) (hm2 : ∀ i ∈ m2.inorder, i ∈ t.inorder) :
    OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) s₀ s₃ :=
  ((hmod1.trans hmod2).trans hmod3).mono fun i hi => by
    simp only [List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hi ⊢
    rcases hi with (rfl | ⟨h1, hne⟩) | ⟨h2, hne⟩
    · exact Or.inl hid
    · rcases h1 with rfl | rfl | rfl | rfl
      · exact Or.inl hcid
      · exact Or.inl hzid
      · exact Or.inl (hm1 _ (root_mem_inorder_of_ne_zero hne))
      · exact Or.inl hid
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact Or.inl hid
      · exact Or.inl hzid
      · exact Or.inl (hm2 _ (root_mem_inorder_of_ne_zero hne))
      · exact Or.inr ⟨rfl, hne⟩

private theorem rot_double_mid_preserve {base n ℓ id cid zid par : ℕ} {mid other t : NodeTree}
    {m₁ m₂ : ℕ → ℕ} {isLeft : Bool}
    (hmod2 : OnlyModNodes base n ℓ ([cid, zid, mid.root, id].filter (· ≠ 0)) m₁ m₂)
    (hnil1 : (LevelMem.ofMem n base ℓ m₁).NilZero)
    (hown1 : ∀ i, (LevelMem.ofMem n base ℓ m₁).ownMask i ≤ 3)
    (hcidN : cid < nodeCount n) (hzidN : zid < nodeCount n) (hmidN : mid.root < nodeCount n)
    (hidN : id < nodeCount n)
    (hother : other.Matches n (LevelMem.ofMem n base ℓ m₁) id)
    (hdisj_other : ∀ i ∈ other.inorder,
      i ≠ cid ∧ i ≠ zid ∧ i ∉ mid.inorder ∧ i ≠ id)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ m₁) par t isLeft)
    (hcid_in : cid ∈ t.inorder) (hzid_in : zid ∈ t.inorder)
    (hmid_in : ∀ i ∈ mid.inorder, i ∈ t.inorder) (hid_in : id ∈ t.inorder) :
    (LevelMem.ofMem n base ℓ m₂).NilZero ∧
    (∀ i, (LevelMem.ofMem n base ℓ m₂).ownMask i ≤ 3) ∧
    other.Matches n (LevelMem.ofMem n base ℓ m₂) id ∧
    (LevelMem.ofMem n base ℓ m₂).left par = (LevelMem.ofMem n base ℓ m₁).left par ∧
    (LevelMem.ofMem n base ℓ m₂).right par = (LevelMem.ofMem n base ℓ m₁).right par ∧
    (LevelMem.ofMem n base ℓ m₂).parent par = (LevelMem.ofMem n base ℓ m₁).parent par ∧
    (LevelMem.ofMem n base ℓ m₂).height par = (LevelMem.ofMem n base ℓ m₁).height par ∧
    (LevelMem.ofMem n base ℓ m₂).sz par = (LevelMem.ofMem n base ℓ m₁).sz par ∧
    (LevelMem.ofMem n base ℓ m₂).mask par = (LevelMem.ofMem n base ℓ m₁).mask par := by
  set S := [cid, zid, mid.root, id].filter (· ≠ 0)
  have hS_sub : ∀ i ∈ S, i < nodeCount n := fun i hi => by
    simp only [S, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi.1 with rfl | rfl | rfl | rfl <;> assumption
  have hpar_nS : par ∉ S := fun hmem => by
    rcases hpl with rfl | ⟨_, _, hnot, _⟩
    · simp [S] at hmem
    · simp only [S, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hmem
      rcases hmem.1 with rfl | rfl | rfl | rfl
      · exact hnot hcid_in
      · exact hnot hzid_in
      · exact hnot (hmid_in _ (root_mem_inorder_of_ne_zero hmem.2))
      · exact hnot hid_in
  obtain ⟨hpL2, hpR2, hpP2, hpH2, hpS2, hpM2, _⟩ := hmod2.ofMem_eq_of_notMem hS_sub hpar_nS
  refine ⟨hmod2.preserves_nilZero hS_sub (by simp [S]) hnil1,
    by rw [hmod2.preserves_ownMask hS_sub]; exact hown1,
    hmod2.preserves_tree hS_sub (fun i hi hmem => by
      simp only [S, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hmem
      obtain ⟨h1, h2, h3, h4⟩ := hdisj_other i hi
      rcases hmem.1 with rfl | rfl | rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 (root_mem_inorder_of_ne_zero hmem.2)
      · exact h4 rfl) hother,
    hpL2, hpR2, hpP2, hpH2, hpS2, hpM2⟩

/-- Left-heavy branch helper of `rebalanceP_spec` (factored out to keep elaboration fast). -/
private theorem rebalanceLeftBranch_spec {w base n ℓ id par lid : ℕ} {isLeft : Bool}
    {ll lr r : NodeTree} {s s₁ : Memory.State} (hn : 0 < n)
    (hfr_s1 : levelBase base n ℓ + levelStride n ≤ s₁.frontier) (hfr1 : s₁.frontier = s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil1 : (LevelMem.ofMem n base ℓ s₁.mem).NilZero)
    (hown1 : ∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3)
    (hmod1 : OnlyModNodes base n ℓ [id] s.mem s₁.mem)
    (hpL1 : (LevelMem.ofMem n base ℓ s₁.mem).left par = (LevelMem.ofMem n base ℓ s.mem).left par)
    (hpR1 : (LevelMem.ofMem n base ℓ s₁.mem).right par = (LevelMem.ofMem n base ℓ s.mem).right par)
    (hpP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent par =
      (LevelMem.ofMem n base ℓ s.mem).parent par)
    (hpH1 : (LevelMem.ofMem n base ℓ s₁.mem).height par =
      (LevelMem.ofMem n base ℓ s.mem).height par)
    (hpS1 : (LevelMem.ofMem n base ℓ s₁.mem).sz par = (LevelMem.ofMem n base ℓ s.mem).sz par)
    (hpM1 : (LevelMem.ofMem n base ℓ s₁.mem).mask par = (LevelMem.ofMem n base ℓ s.mem).mask par)
    (hlb : (NodeTree.node lid ll lr).Balanced) (hrb : r.Balanced)
    (hdiff : (NodeTree.node lid ll lr).ht ≤ r.ht + 2 ∧ r.ht ≤ (NodeTree.node lid ll lr).ht + 2)
    (hLbig : r.ht + 1 < (NodeTree.node lid ll lr).ht)
    (hnd : (NodeTree.node id (.node lid ll lr) r).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par (.node id (.node lid ll lr) r) isLeft)
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par (.node id (.node lid ll lr) r) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hL1 : (LevelMem.ofMem n base ℓ s₁.mem).left id = lid)
    (hR1 : (LevelMem.ofMem n base ℓ s₁.mem).right id = r.root)
    (hP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent id = par)
    (hml1 : (NodeTree.node lid ll lr).Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hmr1 : r.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hht : (NodeTree.node lid ll lr).ht ≤ 3 * n + 7 ∧ r.ht ≤ 3 * n + 7)
    (hsz : (NodeTree.node lid ll lr).vertCount n + r.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (do
      let lL ← Memory.read (levelBase base n ℓ + lid)
      let lR ← Memory.read (levelBase base n ℓ + nodeCount n + lid)
      let hlL ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + lL)
      let hlR ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + lR)
      if hlL < hlR then do
        let _ ← rotLeftP ![levelBase base n ℓ, nodeCount n, n, lid]
        rotRightP ![levelBase base n ℓ, nodeCount n, n, id]
      else rotRightP ![levelBase base n ℓ, nodeCount n, n, id]) s₁ 76 fun res s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ
        ((NodeTree.node id (.node lid ll lr) r).inorder ++ [par].filter (· ≠ 0)) s.mem s'.mem ∧
      ∃ t' : NodeTree,
        t'.Balanced ∧ t'.inorder = (NodeTree.node id (.node lid ll lr) r).inorder ∧ t'.root = res ∧
        (if (NodeTree.node lid ll lr).ht + 1 < r.ht ∨ r.ht + 1 < (NodeTree.node lid ll lr).ht then
          max (NodeTree.node lid ll lr).ht r.ht ≤ t'.ht
         else t'.ht = max (NodeTree.node lid ll lr).ht r.ht + 1) ∧
        t'.ht ≤ max (NodeTree.node lid ll lr).ht r.ht + 1 ∧
        t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
        ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par t' isLeft ∧
        (par ≠ 0 →
          (LevelMem.ofMem n base ℓ s'.mem).parent par = (LevelMem.ofMem n base ℓ s.mem).parent par ∧
          (LevelMem.ofMem n base ℓ s'.mem).height par = (LevelMem.ofMem n base ℓ s.mem).height par ∧
          (LevelMem.ofMem n base ℓ s'.mem).sz par = (LevelMem.ofMem n base ℓ s.mem).sz par ∧
          (LevelMem.ofMem n base ℓ s'.mem).mask par = (LevelMem.ofMem n base ℓ s.mem).mask par ∧
          (if isLeft then (LevelMem.ofMem n base ℓ s'.mem).right par =
              (LevelMem.ofMem n base ℓ s.mem).right par
           else (LevelMem.ofMem n base ℓ s'.mem).left par =
              (LevelMem.ofMem n base ℓ s.mem).left par)) := by
  let lb := levelBase base n ℓ; let N := nodeCount n
  obtain ⟨hni_l, hni_r, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
  obtain ⟨hlb_l, hlb_r, hlb_d⟩ := hlb
  obtain ⟨hl1, hl2, hL_l, hR_l, hP_l, _, _, _, hm_ll, hm_lr⟩ := hml1
  have hlidN : lid < nodeCount n := by unfold nodeCount; omega
  refine rebalance_read_child_hts (C := 72) hfr_s1 hnil1 hlidN hL_l hR_l hm_ll hm_lr ?_
  by_cases hlr_big : ll.ht < lr.ht
  · simp only [hlr_big, ↓reduceIte]
    cases lr with
    | nil => simp [NodeTree.ht] at hlr_big
    | node zid lrl lrr =>
      obtain ⟨hzb_l, hzb_r, hzb_d⟩ := hlb_r
      obtain ⟨hz1, hz2, hL_z, hR_z, _, _, _, _, hm_lrl, hm_lrr⟩ := hm_lr
      have hnd_l : (NodeTree.node lid ll (.node zid lrl lrr)).inorder.Nodup :=
        (NodeTree.nodup_node_iff.mp hnd).2.2.1
      have hpl_l : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) id
          (.node lid ll (.node zid lrl lrr)) true :=
        Or.inr ⟨hid1, hid2, hni_l, by simpa only [↓reduceIte, NodeTree.root] using hL1⟩
      obtain ⟨hv2, hres2, hfr2, hc2, hmod2, hm_z, hpl2, hid_pres⟩ :=
        rotLeftP_spec (w := w) hn hfr_s1 hwords hnil1 hown1 hnd_l hpl_l hl1 hl2 hz1 hz2
          hL_l hR_l hP_l hL_z hR_z hm_ll hm_lrl hm_lrr
          ⟨by simp [NodeTree.ht] at hht ⊢; omega, by simp [NodeTree.ht] at hht ⊢; omega,
           by simp [NodeTree.ht] at hht ⊢; omega, by simp [NodeTree.ht] at hht hdiff ⊢; omega⟩
          (by simp only [NodeTree.vertCount] at hsz ⊢; omega)
      have hrotL : ProgSpec w (rotLeftP ![lb, N, n, lid]) s₁ 36 fun _ s₂ =>
          s₂.frontier = s₁.frontier ∧
          OnlyModNodes base n ℓ ([lid, zid, lrl.root, id].filter (· ≠ 0)) s₁.mem s₂.mem ∧
          (NodeTree.node zid (.node lid ll lrl) lrr).Matches n
            (LevelMem.ofMem n base ℓ s₂.mem) id ∧
          ParentLink n (LevelMem.ofMem n base ℓ s₂.mem) id
            (.node zid (.node lid ll lrl) lrr) true ∧
          (id ≠ 0 →
            (LevelMem.ofMem n base ℓ s₂.mem).parent id =
              (LevelMem.ofMem n base ℓ s₁.mem).parent id ∧
            (LevelMem.ofMem n base ℓ s₂.mem).right id =
              (LevelMem.ofMem n base ℓ s₁.mem).right id) :=
        ⟨hv2, hc2, hfr2, hmod2, hm_z, hpl2, fun h0 => ⟨(hid_pres h0).1, (hid_pres h0).2.2.2.2⟩⟩
      refine ProgSpec.bind (C₂ := 36) hrotL ?_
      rintro _ s₂ ⟨hfr2, hmod2, hm_z, hpl2, hid_pres⟩
      obtain ⟨hnil2, hown2, hmr2, hpL2, hpR2, hpP2, hpH2, hpS2, hpM2⟩ :=
        rot_double_mid_preserve hmod2 hnil1 hown1 hlidN (by unfold nodeCount; omega)
          hm_lrl.root_lt_nodeCount (by unfold nodeCount; omega) hmr1
          (fun i hi => by
            have hlr := (NodeTree.nodup_node_iff.mp hnd).2.2.2.2
            exact ⟨fun h => hlr _ (by simp [NodeTree.inorder]) (h ▸ hi),
              fun h => hlr _ (by simp [NodeTree.inorder]) (h ▸ hi),
              fun h => hlr _ (by simp [NodeTree.inorder, h]) hi, fun h => hni_r (h ▸ hi)⟩)
          hpl1 (by simp [NodeTree.inorder]) (by simp [NodeTree.inorder])
          (fun i hi => by simp [NodeTree.inorder, hi]) (by simp [NodeTree.inorder])
      have hin_mid : (NodeTree.node id (.node zid (.node lid ll lrl) lrr) r).inorder =
          (NodeTree.node id (.node lid ll (.node zid lrl lrr)) r).inorder := by
        simp [NodeTree.inorder, List.append_assoc]
      have hpl_mid := parentLink_of_mem_eq_inorder hpl1 hin_mid rfl hpL2 hpR2
      obtain ⟨hidP2, hidR2⟩ := hid_pres (by omega)
      have hidL2 : (LevelMem.ofMem n base ℓ s₂.mem).left id = zid := by
        rcases hpl2 with h0 | ⟨_, _, _, hpe⟩; · omega
        · simpa only [↓reduceIte, NodeTree.root] using hpe
      obtain ⟨_, _, hLz2, hRz2, _, _, _, _, hm_ll2, hm_lrr2⟩ := hm_z
      obtain ⟨hv3, hres3, hfr3, hc3, hmod3, hm_fin, hpl_fin, hpar_fin⟩ :=
        rotRightP_spec (w := w) hn (hfr2 ▸ hfr_s1) hwords hnil2 hown2 (hin_mid ▸ hnd) hpl_mid
          hid1 hid2 hz1 hz2 hidL2 (hidR2.trans hR1) (hidP2.trans hP1) hLz2 hRz2
          hm_ll2 hm_lrr2 hmr2
          ⟨by simp [NodeTree.ht] at hht hdiff ⊢; omega,
           by simp [NodeTree.ht] at hht ⊢; omega, by omega,
           by simp [NodeTree.ht] at hht hdiff ⊢; omega⟩
          (by simp only [NodeTree.vertCount] at hsz ⊢; omega)
      refine ⟨hv3, hc3, hfr3.trans (hfr2.trans hfr1),
        rebalance_onlyMod_double hmod1 hmod2 hmod3 (by simp [NodeTree.inorder])
          (by simp [NodeTree.inorder]) (by simp [NodeTree.inorder])
          (fun _ h => by simp [NodeTree.inorder, h]) (fun _ h => by simp [NodeTree.inorder, h]),
        .node zid (.node lid ll lrl) (.node id lrr r), ?_, ?_, hres3.symm, ?_, ?_,
        hm_fin, hpl_fin,
        rebalance_par_pres_trans (hpL2.trans hpL1) (hpR2.trans hpR1) (hpP2.trans hpP1)
          (hpH2.trans hpH1) (hpS2.trans hpS1) (hpM2.trans hpM1) hpar_fin⟩
      · simp only [NodeTree.Balanced, NodeTree.ht] at hdiff hLbig hlr_big hlb_d hzb_d ⊢
        exact ⟨⟨hlb_l, hzb_l, by omega⟩, ⟨hzb_r, hrb, by omega⟩, by omega⟩
      · simp [NodeTree.inorder, List.append_assoc]
      · simp only [hLbig, or_true, ↓reduceIte]
        simp only [NodeTree.ht] at hdiff hLbig hlr_big hlb_d hzb_d ⊢; omega
      · simp only [NodeTree.ht] at hdiff hLbig hlr_big hlb_d hzb_d ⊢; omega
  · simp only [hlr_big, ↓reduceIte]
    obtain ⟨hv2, hres2, hfr2, hc2, hmod2, hm_fin, hpl_fin, hpar_fin⟩ :=
      rotRightP_spec (w := w) hn hfr_s1 hwords hnil1 hown1 hnd hpl1 hid1 hid2 hl1 hl2
        hL1 hR1 hP1 hL_l hR_l hm_ll hm_lr hmr1
        ⟨by simp [NodeTree.ht] at hht ⊢; omega, by simp [NodeTree.ht] at hht ⊢; omega,
         by omega, by simp [NodeTree.ht] at hht hdiff ⊢; omega⟩
        (by simp only [NodeTree.vertCount] at hsz ⊢; omega)
    refine ⟨hv2, hc2.trans (by decide), hfr2.trans hfr1,
      rebalance_onlyMod_single hmod1 hmod2 (by simp [NodeTree.inorder])
        (by simp [NodeTree.inorder]) (fun _ h => by simp [NodeTree.inorder, h]),
      .node lid ll (.node id lr r), ?_, ?_, hres2.symm, ?_, ?_, hm_fin, hpl_fin,
      rebalance_par_pres_trans hpL1 hpR1 hpP1 hpH1 hpS1 hpM1 hpar_fin⟩
    · simp only [NodeTree.Balanced, NodeTree.ht] at hdiff hLbig hlr_big hlb_d ⊢
      exact ⟨hlb_l, ⟨hlb_r, hrb, by omega⟩, by omega⟩
    · simp [NodeTree.inorder, List.append_assoc]
    · simp only [hLbig, or_true, ↓reduceIte]
      simp only [NodeTree.ht] at hdiff hLbig hlr_big hlb_d ⊢; omega
    · simp only [NodeTree.ht] at hdiff hLbig hlr_big hlb_d ⊢; omega
/-- Pure `Memory.State` specification of `rebalanceP` (`memoryCost ≤ 96`). -/
private theorem rebalanceP_spec {w base n ℓ id par : ℕ} {isLeft : Bool} {l r : NodeTree}
    {s : Memory.State} (hn : 0 < n) (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hlb : l.Balanced) (hrb : r.Balanced)
    (hdiff : l.ht ≤ r.ht + 2 ∧ r.ht ≤ l.ht + 2)
    (hnd : (NodeTree.node id l r).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par (.node id l r) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left id = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right id = r.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hht : l.ht ≤ 3 * n + 7 ∧ r.ht ≤ 3 * n + 7)
    (hsz : l.vertCount n + r.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (rebalanceP ![levelBase base n ℓ, nodeCount n, n, id]) s 96 fun res s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ
        ((NodeTree.node id l r).inorder ++ [par].filter (· ≠ 0)) s.mem s'.mem ∧
      ∃ t' : NodeTree,
        t'.Balanced ∧ t'.inorder = (NodeTree.node id l r).inorder ∧ t'.root = res ∧
        (if l.ht + 1 < r.ht ∨ r.ht + 1 < l.ht then max l.ht r.ht ≤ t'.ht
         else t'.ht = max l.ht r.ht + 1) ∧ t'.ht ≤ max l.ht r.ht + 1 ∧
        t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
        ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par t' isLeft ∧
        (par ≠ 0 →
          (LevelMem.ofMem n base ℓ s'.mem).parent par = (LevelMem.ofMem n base ℓ s.mem).parent par ∧
          (LevelMem.ofMem n base ℓ s'.mem).height par = (LevelMem.ofMem n base ℓ s.mem).height par ∧
          (LevelMem.ofMem n base ℓ s'.mem).sz par = (LevelMem.ofMem n base ℓ s.mem).sz par ∧
          (LevelMem.ofMem n base ℓ s'.mem).mask par = (LevelMem.ofMem n base ℓ s.mem).mask par ∧
          (if isLeft then (LevelMem.ofMem n base ℓ s'.mem).right par =
              (LevelMem.ofMem n base ℓ s.mem).right par
           else (LevelMem.ofMem n base ℓ s'.mem).left par =
              (LevelMem.ofMem n base ℓ s.mem).left par)) := by
  obtain ⟨hni_l, hni_r, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
  have hidN : id < nodeCount n := by unfold nodeCount; omega
  have hpar_ne_id : par ≠ id := by
    rcases hpl with rfl | ⟨_, _, hnot, _⟩; · omega
    · exact fun h => hnot (by simp [NodeTree.inorder, h])
  have hS_id : ∀ i ∈ [id], i < nodeCount n := fun i hi => by
    simp only [List.mem_singleton] at hi; exact hi ▸ hidN
  obtain ⟨hv1, hfr1, hc1, hmod1, hm1⟩ := recomputeNodeP_spec (w := w) hn hfr hwords hnil hown
    hid1 hid2 hL hR hP hml hmr hni_l hni_r (by omega) (by omega) (by omega)
  let lb := levelBase base n ℓ
  let N := nodeCount n
  have hd0 : (![lb, N, n, id] : Fin 4 → ℕ) 0 = lb := rfl
  have hd1 : (![lb, N, n, id] : Fin 4 → ℕ) 1 = N := rfl
  have hd2 : (![lb, N, n, id] : Fin 4 → ℕ) 2 = n := rfl
  have hd3 : (![lb, N, n, id] : Fin 4 → ℕ) 3 = id := rfl
  change ProgSpec w (rebalanceP ![lb, N, n, id]) s 96 _
  dsimp only [rebalanceP]; simp only [hd0, hd1, hd2, hd3]
  refine ProgSpec.weaken (C₁ := 12 + (4 + 76)) (by decide) (fun _ _ h => h) ?_
  have hrec : ProgSpec w (recomputeNodeP ![lb, N, n, id]) s 12 fun _ s₁ =>
      s₁.frontier = s.frontier ∧ OnlyModNodes base n ℓ [id] s.mem s₁.mem ∧
      (NodeTree.node id l r).Matches n (LevelMem.ofMem n base ℓ s₁.mem) par :=
    ⟨hv1, hc1.le, hfr1, hmod1, hm1⟩
  refine ProgSpec.bind hrec ?_
  rintro _ s₁ ⟨hfr1, hmod1, hm1⟩
  have hfr_s1 : levelBase base n ℓ + levelStride n ≤ s₁.frontier := hfr1 ▸ hfr
  have hnil1 := hmod1.preserves_nilZero hS_id (by simp; omega) hnil
  have hown1 : ∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3 := by
    rw [hmod1.preserves_ownMask hS_id]; exact hown
  obtain ⟨hpL1, hpR1, hpP1, hpH1, hpS1, hpM1, _⟩ :=
    hmod1.ofMem_eq_of_notMem hS_id (j := par) (by simp [hpar_ne_id])
  have hpl1 := parentLink_of_mem_eq_inorder hpl rfl rfl hpL1 hpR1
  have hm1_saved := hm1
  obtain ⟨_, _, hL1, hR1, hP1, _, _, _, hml1, hmr1⟩ := hm1
  have hmr1_saved := hmr1
  refine rebalance_read_child_hts (C := 76) hfr_s1 hnil1 hidN hL1 hR1 hml1 hmr1 ?_
  by_cases hRbig : l.ht + 1 < r.ht
  · simp only [hRbig, ↓reduceIte]
    cases r with
    | nil => simp [NodeTree.ht] at hRbig
    | node rid rl rr =>
      obtain ⟨hrb_l, hrb_r, hrb_d⟩ := hrb
      obtain ⟨hr1, hr2, hL_r, hR_r, hP_r, _, _, _, hm_rl, hm_rr⟩ := hmr1
      have hridN : rid < nodeCount n := by unfold nodeCount; omega
      dsimp only [NodeTree.root]
      refine rebalance_read_child_hts (C := 72) hfr_s1 hnil1 hridN hL_r hR_r hm_rl hm_rr ?_
      by_cases hrl_big : rr.ht < rl.ht
      · simp only [hrl_big, ↓reduceIte]
        cases rl with
        | nil => simp [NodeTree.ht] at hrl_big
        | node zid rll rlr =>
          obtain ⟨hzb_l, hzb_r, hzb_d⟩ := hrb_l
          obtain ⟨hz1, hz2, hL_z, hR_z, _, _, _, _, hm_rll, hm_rlr⟩ := hm_rl
          have hnd_r : (NodeTree.node rid (.node zid rll rlr) rr).inorder.Nodup :=
            (NodeTree.nodup_node_iff.mp hnd).2.2.2.1
          have hpl_r : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) id
              (.node rid (.node zid rll rlr) rr) false := by
            right; refine ⟨hid1, hid2, hni_r, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte, NodeTree.root]
            refine ⟨hR1, fun hmem => ?_⟩
            cases l with
            | nil => have := (hmr1_saved.mem_bounds hmem).1; simp [NodeTree.root] at hL1; omega
            | node lid _ _ =>
              have hlr := (NodeTree.nodup_node_iff.mp hnd).2.2.2.2
              exact hlr lid (by simp [NodeTree.inorder]) (by simpa [hL1, NodeTree.root] using hmem)
          obtain ⟨hv2, hres2, hfr2, hc2, hmod2, hm_z, hpl2, hid_pres⟩ :=
            rotRightP_spec (w := w) hn hfr_s1 hwords hnil1 hown1 hnd_r hpl_r hr1 hr2 hz1 hz2
              hL_r hR_r hP_r hL_z hR_z hm_rll hm_rlr hm_rr
              ⟨by simp [NodeTree.ht] at hht ⊢; omega, by simp [NodeTree.ht] at hht ⊢; omega,
               by simp [NodeTree.ht] at hht ⊢; omega, by simp [NodeTree.ht] at hht hdiff ⊢; omega⟩
              (by simp only [NodeTree.vertCount] at hsz ⊢; omega)
          have hrotR : ProgSpec w (rotRightP ![lb, N, n, rid]) s₁ 36 fun _ s₂ =>
              s₂.frontier = s₁.frontier ∧
              OnlyModNodes base n ℓ ([rid, zid, rlr.root, id].filter (· ≠ 0)) s₁.mem s₂.mem ∧
              (NodeTree.node zid rll (.node rid rlr rr)).Matches n
                (LevelMem.ofMem n base ℓ s₂.mem) id ∧
              ParentLink n (LevelMem.ofMem n base ℓ s₂.mem) id
                (.node zid rll (.node rid rlr rr)) false ∧
              (id ≠ 0 →
                (LevelMem.ofMem n base ℓ s₂.mem).parent id =
                  (LevelMem.ofMem n base ℓ s₁.mem).parent id ∧
                (LevelMem.ofMem n base ℓ s₂.mem).left id =
                  (LevelMem.ofMem n base ℓ s₁.mem).left id) :=
            ⟨hv2, hc2, hfr2, hmod2, hm_z, hpl2, fun h0 => ⟨(hid_pres h0).1, (hid_pres h0).2.2.2.2⟩⟩
          refine ProgSpec.bind (C₂ := 36) hrotR ?_
          rintro _ s₂ ⟨hfr2, hmod2, hm_z, hpl2, hid_pres⟩
          obtain ⟨hnil2, hown2, hml2, hpL2, hpR2, hpP2, hpH2, hpS2, hpM2⟩ :=
            rot_double_mid_preserve hmod2 hnil1 hown1 hridN (by unfold nodeCount; omega)
              hm_rlr.root_lt_nodeCount hidN hml1
              (fun i hi => by
                have hlr := (NodeTree.nodup_node_iff.mp hnd).2.2.2.2
                exact ⟨fun h => hlr _ hi (h ▸ by simp [NodeTree.inorder]),
                  fun h => hlr _ hi (h ▸ by simp [NodeTree.inorder]),
                  fun h => hlr _ hi (by simp [NodeTree.inorder, h]), fun h => hni_l (h ▸ hi)⟩)
              hpl1 (by simp [NodeTree.inorder]) (by simp [NodeTree.inorder])
              (fun i hi => by simp [NodeTree.inorder, hi]) (by simp [NodeTree.inorder])
          have hin_mid : (NodeTree.node id l (.node zid rll (.node rid rlr rr))).inorder =
              (NodeTree.node id l (.node rid (.node zid rll rlr) rr)).inorder := by
            simp [NodeTree.inorder, List.append_assoc]
          have hpl_mid := parentLink_of_mem_eq_inorder hpl1 hin_mid rfl hpL2 hpR2
          obtain ⟨hidP2, hidL2⟩ := hid_pres (by omega)
          have hidR2 : (LevelMem.ofMem n base ℓ s₂.mem).right id = zid := by
            rcases hpl2 with h0 | ⟨_, _, _, hpe⟩; · omega
            · simpa only [Bool.false_eq_true, ↓reduceIte, NodeTree.root] using hpe.1
          obtain ⟨_, _, hLz2, hRz2, _, _, _, _, hm_rll2, hm_rr2⟩ := hm_z
          obtain ⟨hv3, hres3, hfr3, hc3, hmod3, hm_fin, hpl_fin, hpar_fin⟩ :=
            rotLeftP_spec (w := w) hn (hfr2 ▸ hfr_s1) hwords hnil2 hown2 (hin_mid ▸ hnd) hpl_mid
              hid1 hid2 hz1 hz2 (hidL2.trans hL1) hidR2 (hidP2.trans hP1) hLz2 hRz2
              hml2 hm_rll2 hm_rr2
              ⟨by omega, by simp [NodeTree.ht] at hht ⊢; omega,
               by simp [NodeTree.ht] at hht hdiff ⊢; omega,
               by simp [NodeTree.ht] at hht hdiff ⊢; omega⟩
              (by simp only [NodeTree.vertCount] at hsz ⊢; omega)
          refine ⟨hv3, hc3, hfr3.trans (hfr2.trans hfr1),
            rebalance_onlyMod_double hmod1 hmod2 hmod3 (by simp [NodeTree.inorder])
              (by simp [NodeTree.inorder]) (by simp [NodeTree.inorder])
              (fun _ h => by simp [NodeTree.inorder, h]) (fun _ h => by simp [NodeTree.inorder, h]),
            .node zid (.node id l rll) (.node rid rlr rr), ?_, ?_, hres3.symm, ?_, ?_,
            hm_fin, hpl_fin,
            rebalance_par_pres_trans (hpL2.trans hpL1) (hpR2.trans hpR1) (hpP2.trans hpP1)
              (hpH2.trans hpH1) (hpS2.trans hpS1) (hpM2.trans hpM1) hpar_fin⟩
          · simp only [NodeTree.Balanced, NodeTree.ht] at hdiff hRbig hrl_big hrb_d hzb_d ⊢
            exact ⟨⟨hlb, hzb_l, by omega⟩, ⟨hzb_r, hrb_r, by omega⟩, by omega⟩
          · simp [NodeTree.inorder, List.append_assoc]
          · simp only [NodeTree.ht, true_or, ↓reduceIte] at hdiff hRbig hrl_big hrb_d hzb_d ⊢
            omega
          · simp only [NodeTree.ht] at hdiff hRbig hrl_big hrb_d hzb_d ⊢; omega
      · simp only [hrl_big, ↓reduceIte]
        obtain ⟨hv2, hres2, hfr2, hc2, hmod2, hm_fin, hpl_fin, hpar_fin⟩ :=
          rotLeftP_spec (w := w) hn hfr_s1 hwords hnil1 hown1 hnd hpl1 hid1 hid2 hr1 hr2
            hL1 hR1 hP1 hL_r hR_r hml1 hm_rl hm_rr
            ⟨by omega, by simp [NodeTree.ht] at hht ⊢; omega,
             by simp [NodeTree.ht] at hht ⊢; omega, by simp [NodeTree.ht] at hht hdiff ⊢; omega⟩
            (by simp only [NodeTree.vertCount] at hsz ⊢; omega)
        refine ⟨hv2, hc2.trans (by decide), hfr2.trans hfr1,
          rebalance_onlyMod_single hmod1 hmod2 (by simp [NodeTree.inorder])
            (by simp [NodeTree.inorder]) (fun _ h => by simp [NodeTree.inorder, h]),
          .node rid (.node id l rl) rr, ?_, ?_, hres2.symm, ?_, ?_, hm_fin, hpl_fin,
          rebalance_par_pres_trans hpL1 hpR1 hpP1 hpH1 hpS1 hpM1 hpar_fin⟩
        · simp only [NodeTree.Balanced, NodeTree.ht] at hdiff hRbig hrl_big hrb_d ⊢
          exact ⟨⟨hlb, hrb_l, by omega⟩, hrb_r, by omega⟩
        · simp [NodeTree.inorder, List.append_assoc]
        · simp only [NodeTree.ht, true_or, ↓reduceIte] at hdiff hRbig hrl_big hrb_d ⊢
          omega
        · simp only [NodeTree.ht] at hdiff hRbig hrl_big hrb_d ⊢; omega
  · simp only [hRbig, ↓reduceIte]
    by_cases hLbig : r.ht + 1 < l.ht
    · simp only [hLbig, ↓reduceIte]
      cases l with
      | nil => simp [NodeTree.ht] at hLbig
      | node lid ll lr =>
        change ProgSpec w (do
          let lL ← Memory.read (lb + lid)
          let lR ← Memory.read (lb + N + lid)
          let hlL ← Memory.read (lb + 3 * N + lL)
          let hlR ← Memory.read (lb + 3 * N + lR)
          if hlL < hlR then do
            let _ ← rotLeftP ![lb, N, n, lid]
            rotRightP ![lb, N, n, id]
          else rotRightP ![lb, N, n, id]) s₁ 76 _
        refine (rebalanceLeftBranch_spec (w := w) (base := base) (n := n) (ℓ := ℓ) (id := id)
          (par := par) (lid := lid) (isLeft := isLeft) (ll := ll) (lr := lr) (r := r)
          hn hfr_s1 hfr1 hwords hnil1 hown1 hmod1 hpL1 hpR1 hpP1 hpH1 hpS1 hpM1
          hlb hrb hdiff hLbig hnd hpl hpl1 hid1 hid2 hL1 hR1 hP1 hml1 hmr1 hht hsz).weaken
          le_rfl ?_
        rintro res s' ⟨h1, h2, t', hb', hin', hrt', hlo', hhi', hm', hpl', hpr'⟩
        exact ⟨h1, h2, t', hb', hin', hrt', by simpa [hLbig] using hlo', hhi', hm', hpl', hpr'⟩
    · simp only [hLbig, ↓reduceIte]
      refine ProgSpec.weaken (C₁ := 0) (by decide) (fun _ _ h => h) (ProgSpec.pure ?_)
      refine ⟨hfr1, hmod1.mono (by simp [NodeTree.inorder]), .node id l r,
        ⟨hlb, hrb, by omega⟩, rfl, rfl, by simp [NodeTree.ht], by simp [NodeTree.ht],
        hm1_saved, hpl1, fun _ => ⟨hpP1, hpH1, hpS1, hpM1, by cases isLeft <;> simp [hpL1, hpR1]⟩⟩

/-- Parent node ID at the bottom of a zipper (`0` if root). -/
@[expose] def ctxParent : List ZipperFrame → ℕ
  | [] => 0
  | f :: _ => f.node

/-- Whether the bottom frame of a zipper descends left (`true` if root). -/
private def ctxIsLeft : List ZipperFrame → Bool
  | [] => true
  | f :: _ => f.side == .left

/-- All node IDs belonging to the zipper frames `ctx` (spine nodes + sibling subtrees). -/
private def zipperNodes : List ZipperFrame → List ℕ
  | [] => []
  | f :: ctx => f.node :: f.sibling.inorder ++ zipperNodes ctx

private theorem mem_plug_inorder_iff (ctx : List ZipperFrame) (sub : NodeTree) (i : ℕ) :
    i ∈ (plug ctx sub).inorder ↔ i ∈ sub.inorder ∨ i ∈ zipperNodes ctx := by
  induction ctx generalizing sub with
  | nil => simp [plug, zipperNodes]
  | cons f ctx ih =>
    cases f with
    | mk side id sib =>
      cases side <;> simp only [plug, zipperNodes, ih, NodeTree.inorder, List.mem_append,
        List.mem_cons] <;> tauto

private theorem disjoint_sub_zipperNodes {ctx : List ZipperFrame} {sub : NodeTree}
    (hnd : (plug ctx sub).inorder.Nodup) :
    ∀ i ∈ sub.inorder, i ∉ zipperNodes ctx := by
  induction ctx generalizing sub with
  | nil => intro _ _ h; simp [zipperNodes] at h
  | cons f ctx ih =>
    cases f with
    | mk side id sib =>
      let t' : NodeTree :=
        match side with | .left => .node id sub sib | .right => .node id sib sub
      have hnd' : (plug ctx t').inorder.Nodup := by cases side <;> exact hnd
      have hnd_mid : t'.inorder.Nodup := by
        obtain ⟨pre, suf, heq⟩ := plug_inorder ctx t'
        rw [heq] at hnd'; exact (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.1
      intro i hi hiz
      simp only [zipperNodes, List.mem_append, List.mem_cons] at hiz
      rcases hiz with (h_eq | h_sib) | h_rest
      · cases side with
        | left => exact (NodeTree.nodup_node_iff.mp hnd_mid).1 (h_eq ▸ hi)
        | right => exact (NodeTree.nodup_node_iff.mp hnd_mid).2.1 (h_eq ▸ hi)
      · cases side with
        | left => exact (NodeTree.nodup_node_iff.mp hnd_mid).2.2.2.2 i hi h_sib
        | right => exact (NodeTree.nodup_node_iff.mp hnd_mid).2.2.2.2 i h_sib hi
      · exact ih hnd' i (by cases side <;> simp [t', NodeTree.inorder, hi]) h_rest

private theorem plug_inorder_congr (c : List ZipperFrame) {a b : NodeTree}
    (hab : a.inorder = b.inorder) : (plug c a).inorder = (plug c b).inorder := by
  induction c generalizing a b with
  | nil => exact hab
  | cons g cs ihc =>
    cases g with
    | mk gs gid gsib => cases gs <;> exact ihc (by simp [NodeTree.inorder, hab])

private theorem vertCount_eq_filter_inorder (n : ℕ) (u : NodeTree) :
    u.vertCount n = (u.inorder.filter fun i => 1 ≤ i ∧ i ≤ n).length := by
  induction u with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [NodeTree.vertCount, NodeTree.inorder, List.filter_append,
      List.length_append, List.filter_cons, List.filter_nil, ihl, ihr]
    by_cases hx : 1 ≤ x ∧ x ≤ n <;> simp [hx]

/-- Zipper invariant for `joinAscStepP`, indexed only by the child root ID `childRoot` and the
original height `origHt` of the subtree replaced by `sub`. -/
@[expose] def JoinAscInv (n : ℕ) (M : LevelMem n) : List ZipperFrame → ℕ → ℕ → Prop
  | [], _, _ => True
  | ⟨.left, id, sib⟩ :: ctx, childRoot, origHt =>
    1 ≤ id ∧ id ≤ 3 * n ∧ sib.Balanced ∧
    origHt ≤ sib.ht + 1 ∧ sib.ht ≤ origHt + 1 ∧
    M.left id = childRoot ∧ M.right id = sib.root ∧
    M.parent id = ctxParent ctx ∧
    sib.Matches n M id ∧
    JoinAscInv n M ctx id (max origHt sib.ht + 1)
  | ⟨.right, id, sib⟩ :: ctx, childRoot, origHt =>
    1 ≤ id ∧ id ≤ 3 * n ∧ sib.Balanced ∧
    origHt ≤ sib.ht + 1 ∧ sib.ht ≤ origHt + 1 ∧
    M.left id = sib.root ∧ M.right id = childRoot ∧
    M.parent id = ctxParent ctx ∧
    sib.Matches n M id ∧
    JoinAscInv n M ctx id (max origHt sib.ht + 1)

/-- Original tree height obtained by plugging height `h` into zipper `ctx`. -/
@[expose] def plugOrigHt : List ZipperFrame → ℕ → ℕ
  | [], h => h
  | f :: ctx, h => plugOrigHt ctx (max h f.sibling.ht + 1)

private theorem plugOrigHt_eq_plug_ht (ctx : List ZipperFrame) (sub : NodeTree) :
    plugOrigHt ctx sub.ht = (plug ctx sub).ht := by
  induction ctx generalizing sub with
  | nil => rfl
  | cons f ctx ih =>
    cases f with
    | mk side id sib =>
      cases side <;> simp only [plugOrigHt, plug]
      · exact ih (.node id sub sib)
      · rw [Nat.max_comm]; exact ih (.node id sib sub)

private theorem joinAscInv_pres {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    ∀ {ctx : List ZipperFrame} {r oh : ℕ},
      (∀ i ∈ zipperNodes ctx, i ∉ S) →
      JoinAscInv n (LevelMem.ofMem n base ℓ m₁) ctx r oh →
      JoinAscInv n (LevelMem.ofMem n base ℓ m₂) ctx r oh
  | [], _, _, _, _ => trivial
  | ⟨.left, id, sib⟩ :: ctx, r, oh, hdisj, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by
    obtain ⟨hL, hR, hP, _, _, _, _⟩ := hmod.ofMem_eq_of_notMem hS
      (hdisj id (by simp [zipperNodes]))
    refine ⟨h1, h2, h3, h4, h5, hL.trans h6, hR.trans h7, hP.trans h8,
      hmod.preserves_tree hS (fun i hi => hdisj i (by simp [zipperNodes, hi])) h9,
      joinAscInv_pres hS hmod (fun i hi => hdisj i (by simp [zipperNodes, hi])) h10⟩
  | ⟨.right, id, sib⟩ :: ctx, r, oh, hdisj, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by
    obtain ⟨hL, hR, hP, _, _, _, _⟩ := hmod.ofMem_eq_of_notMem hS
      (hdisj id (by simp [zipperNodes]))
    refine ⟨h1, h2, h3, h4, h5, hL.trans h6, hR.trans h7, hP.trans h8,
      hmod.preserves_tree hS (fun i hi => hdisj i (by simp [zipperNodes, hi])) h9,
      joinAscInv_pres hS hmod (fun i hi => hdisj i (by simp [zipperNodes, hi])) h10⟩

/-- Realization safety precondition for `joinAscStepP`, matching `realizes_rebalance`. -/
@[expose] def JoinAscSafe (w : ℕ) (d : (Fin 3 → ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (env, (cur, _)) := d
  Fits w 32 ∧
  let d4 := ![env 0, env 1, env 2, cur]
  let s1 := (Memory.spec 0).clientState s (recomputeNodeP d4)
  let l := s1.mem (env 0 + cur)
  let r := s1.mem (env 0 + env 1 + cur)
  Fits w (s1.mem (env 0 + 3 * env 1 + l) + 1) ∧ Fits w (s1.mem (env 0 + 3 * env 1 + r) + 1)

/-- Rebalancing ascent loop of `joinP`: walks `ctx` upward calling `rebalanceP`, restoring a
balanced tree with height in `[plugOrigHt ctx oh, plugOrigHt ctx oh + 1]` in `≤ 97 * ctx.length`
memory operations. -/
private theorem joinAscLoop_spec {w base n ℓ : ℕ} (hn : 0 < n) (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel : ℕ) (sub : NodeTree) (oh lastR : ℕ) (s : Memory.State),
      ctx.length ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      sub.Balanced → oh ≤ sub.ht → sub.ht ≤ oh + 1 →
      (plug ctx sub).inorder.Nodup →
      plugOrigHt ctx oh ≤ 3 * n + 6 →
      (plug ctx sub).vertCount n + 2 ≤ 4 * n + 32 →
      sub.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx sub.root oh →
      ProgSpec w (boundedWhile (fun _ st => 0 < st.1) joinAscStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel (ctxParent ctx, lastR)) s (97 * ctx.length)
        fun res s' =>
        res.1 = 0 ∧
        whileSafe (fun _ st => 0 < st.1) joinAscStepP JoinAscSafe w
          ![levelBase base n ℓ, nodeCount n, n] fuel (ctxParent ctx, lastR) s ∧
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (plug ctx sub).inorder s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (plug ctx sub).inorder ∧
          (if ctx = [] then t' = sub ∧ res.2 = lastR else t'.root = res.2) ∧
          plugOrigHt ctx oh ≤ t'.ht ∧ t'.ht ≤ plugOrigHt ctx oh + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel sub oh lastR s _ _ _ _ hsb hlo hhi _ _ _ hm _
    have hbw : boundedWhile (fun (_ : Fin 3 → ℕ) (st : ℕ × ℕ) => 0 < st.1) joinAscStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel (0, lastR) = pure (0, lastR) := by
      cases fuel with
      | zero => rfl
      | succ k => exact boundedWhile_of_not _ _ _ (k + 1) (0, lastR) (by simp)
    have hws0 : whileSafe (fun _ st => 0 < st.1) joinAscStepP JoinAscSafe w
        ![levelBase base n ℓ, nodeCount n, n] fuel (0, lastR) s := by
      cases fuel <;> simp [whileSafe]
    dsimp only [ctxParent]; rw [hbw]
    exact ProgSpec.pure ⟨rfl, hws0, rfl, OnlyModNodes.refl s.mem, sub, hsb, rfl, ⟨rfl, rfl⟩,
      hlo, hhi, hm⟩
  | cons f ctx' ih =>
    intro fuel sub oh lastR s hle hfr hnil hown hsb hlo hhi hnd hht_lim hsz_lim hm hinv
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      have horig_le : ∀ (c : List ZipperFrame) (h : ℕ), h ≤ plugOrigHt c h := by
        intro c; induction c with
        | nil => intro h; exact le_rfl
        | cons g cs ihc =>
          intro h; exact (by omega : h ≤ max h g.sibling.ht + 1).trans (ihc _)
      have hvc_le : ∀ (c : List ZipperFrame) (u : NodeTree),
          u.vertCount n ≤ (plug c u).vertCount n := by
        intro c; induction c with
        | nil => intro _; exact le_rfl
        | cons g cs ihc =>
          intro u; cases g with
          | mk side gid gsib =>
            cases side <;>
              exact (by simp only [NodeTree.vertCount]; omega :
                u.vertCount n ≤ _).trans (ihc _)
      let d3 : Fin 3 → ℕ := ![levelBase base n ℓ, nodeCount n, n]
      have hd0 : d3 0 = levelBase base n ℓ := rfl
      have hd1 : d3 1 = nodeCount n := rfl
      have hd2 : d3 2 = n := rfl
      have hstep_run : ∀ (fid : ℕ) (sib curTree : NodeTree) (isL : Bool),
          1 ≤ fid → fid ≤ 3 * n → sib.Balanced →
          oh ≤ sib.ht + 1 → sib.ht ≤ oh + 1 →
          (if isL then curTree = .node fid sub sib else curTree = .node fid sib sub) →
          (LevelMem.ofMem n base ℓ s.mem).left fid = (if isL then sub.root else sib.root) →
          (LevelMem.ofMem n base ℓ s.mem).right fid = (if isL then sib.root else sub.root) →
          (LevelMem.ofMem n base ℓ s.mem).parent fid = ctxParent ctx' →
          sub.Matches n (LevelMem.ofMem n base ℓ s.mem) fid →
          sib.Matches n (LevelMem.ofMem n base ℓ s.mem) fid →
          (plug ctx' curTree).inorder.Nodup →
          plugOrigHt ctx' (max oh sib.ht + 1) ≤ 3 * n + 6 →
          (plug ctx' curTree).vertCount n + 2 ≤ 4 * n + 32 →
          JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' fid (max oh sib.ht + 1) →
          ProgSpec w (boundedWhile (fun _ st => 0 < st.1) joinAscStepP d3 (fuel' + 1) (fid, lastR))
            s (97 * (ctx'.length + 1)) fun res s' =>
              res.1 = 0 ∧
              whileSafe (fun _ st => 0 < st.1) joinAscStepP JoinAscSafe w d3 (fuel' + 1) (fid,
                lastR) s ∧
              s'.frontier = s.frontier ∧
              OnlyModNodes base n ℓ (plug ctx' curTree).inorder s.mem s'.mem ∧
              ∃ t' : NodeTree,
                t'.Balanced ∧ t'.inorder = (plug ctx' curTree).inorder ∧ t'.root = res.2 ∧
                plugOrigHt ctx' (max oh sib.ht + 1) ≤ t'.ht ∧
                t'.ht ≤ plugOrigHt ctx' (max oh sib.ht + 1) + 1 ∧
                t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
        intro fid sib curTree isL hf1 hf2 hsib_b h1 h2 hct hLf hRf hPf hm_sub hmsib hnd' hht' hsz'
          hinv'
        have hfpos : 0 < fid := by omega
        have hbw : boundedWhile (fun (_ : Fin 3 → ℕ) (st : ℕ × ℕ) => 0 < st.1) joinAscStepP
            d3 (fuel' + 1) (fid, lastR) =
            (joinAscStepP (d3, (fid, lastR)) >>=
              boundedWhile (fun _ st => 0 < st.1) joinAscStepP d3 fuel') := by
          simp [boundedWhile, hfpos, ← PFunctor.FreeM.bind_eq_bind]
        rw [hbw]
        have hnd_cur : curTree.inorder.Nodup := by
          obtain ⟨pre, suf, heq⟩ := plug_inorder ctx' curTree
          rw [heq] at hnd'; exact (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.1
        have hoh_bound : max oh sib.ht + 1 ≤ 3 * n + 6 := (horig_le ctx' _).trans hht'
        have hvc_cur : curTree.vertCount n + 2 ≤ 4 * n + 32 :=
          Nat.add_le_add_right (hvc_le ctx' curTree) 2 |>.trans hsz'
        let par := ctxParent ctx'
        let parIsL : Bool := ctxIsLeft ctx'
        have hpl_cur : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par curTree parIsL := by
          cases ctx' with
          | nil => exact Or.inl rfl
          | cons g ctx'' =>
            have hdisj := disjoint_sub_zipperNodes hnd'
            have hgn : g.node ∉ curTree.inorder := fun h => hdisj g.node h (by simp [zipperNodes])
            cases g with
            | mk gs gid gsib =>
              cases gs with
              | left =>
                obtain ⟨hg1, hg2, _, _, _, hgL, _, _, _, _⟩ := hinv'
                right; refine ⟨hg1, hg2, hgn, ?_⟩
                have hrt : curTree.root = fid := by
                  cases isL <;> simp at hct <;> simp [hct, NodeTree.root]
                have hpl_t : parIsL = true := rfl
                have hpar_eq : par = gid := rfl
                simp only [hpl_t, ↓reduceIte, hrt, hpar_eq]; exact hgL
              | right =>
                obtain ⟨hg1, hg2, _, _, _, hgL, hgR, _, _, _⟩ := hinv'
                right; refine ⟨hg1, hg2, hgn, ?_⟩
                have hrt : curTree.root = fid := by
                  cases isL <;> simp at hct <;> simp [hct, NodeTree.root]
                have hpl_f : parIsL = false := rfl
                have hpar_eq : par = gid := rfl
                simp only [hpl_f, Bool.false_eq_true, ↓reduceIte, hrt, hpar_eq]
                refine ⟨hgR, fun hmem => ?_⟩
                cases gsib with
                | nil =>
                  have hmb : ∀ i ∈ curTree.inorder, 1 ≤ i := by
                    cases isL <;>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hct <;>
                      subst hct <;> intro i hi <;>
                      simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hi
                    · rcases hi with (ha | rfl) | hb
                      · exact (hmsib.mem_bounds ha).1
                      · exact hf1
                      · exact (hm.mem_bounds hb).1
                    · rcases hi with (ha | rfl) | hb
                      · exact (hm.mem_bounds ha).1
                      · exact hf1
                      · exact (hmsib.mem_bounds hb).1
                  have h1_le := hmb _ hmem
                  rw [hgL] at h1_le; simp [NodeTree.root] at h1_le
                | node gsid gsl gsr =>
                  have hgs_in : gsid ∈ curTree.inorder := by
                    have hroot : (NodeTree.node gsid gsl gsr).root = gsid := rfl
                    rwa [hgL, hroot] at hmem
                  exact hdisj gsid hgs_in (by simp [zipperNodes, NodeTree.inorder])
        let RebPost (nr : ℕ) (s₁ : Memory.State) : Prop :=
          s₁.frontier = s.frontier ∧
          OnlyModNodes base n ℓ (curTree.inorder ++ [par].filter (· ≠ 0)) s.mem s₁.mem ∧
          ∃ t₁ : NodeTree,
            t₁.Balanced ∧ t₁.inorder = curTree.inorder ∧ t₁.root = nr ∧
            max oh sib.ht + 1 ≤ t₁.ht ∧ t₁.ht ≤ max oh sib.ht + 1 + 1 ∧
            t₁.Matches n (LevelMem.ofMem n base ℓ s₁.mem) par ∧
            ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par t₁ parIsL ∧
            (par ≠ 0 →
              (LevelMem.ofMem n base ℓ s₁.mem).parent par =
                (LevelMem.ofMem n base ℓ s.mem).parent par ∧
              (if parIsL then (LevelMem.ofMem n base ℓ s₁.mem).right par =
                  (LevelMem.ofMem n base ℓ s.mem).right par
               else (LevelMem.ofMem n base ℓ s₁.mem).left par =
                  (LevelMem.ofMem n base ℓ s.mem).left par))
        have hreb : ProgSpec w (rebalanceP ![levelBase base n ℓ, nodeCount n, n, fid]) s 96
            RebPost := by
          have hcall : ∀ (tl tr : NodeTree), curTree = .node fid tl tr →
              tl.Balanced → tr.Balanced → tl.ht ≤ tr.ht + 2 ∧ tr.ht ≤ tl.ht + 2 →
              (LevelMem.ofMem n base ℓ s.mem).left fid = tl.root →
              (LevelMem.ofMem n base ℓ s.mem).right fid = tr.root →
              tl.Matches n (LevelMem.ofMem n base ℓ s.mem) fid →
              tr.Matches n (LevelMem.ofMem n base ℓ s.mem) fid →
              tl.ht ≤ 3 * n + 7 ∧ tr.ht ≤ 3 * n + 7 →
              (max oh sib.ht + 1 ≤ max tl.ht tr.ht ∨
                (¬(tl.ht + 1 < tr.ht ∨ tr.ht + 1 < tl.ht) ∧
                  max oh sib.ht + 1 ≤ max tl.ht tr.ht + 1)) →
              max tl.ht tr.ht + 1 ≤ max oh sib.ht + 1 + 1 →
              ProgSpec w (rebalanceP ![levelBase base n ℓ, nodeCount n, n, fid]) s 96 RebPost := by
            intro tl tr hce hbl hbr hbd hLf' hRf' hml' hmr' hht' hlo_ok hhi_ok
            subst hce
            refine (rebalanceP_spec hn hfr hwords hnil hown hbl hbr hbd hnd_cur hpl_cur hf1 hf2
              hLf' hRf' hPf hml' hmr' hht'
              (by simp only [NodeTree.vertCount] at hvc_cur; split_ifs at hvc_cur <;> omega)).weaken
              le_rfl ?_
            rintro nr s₁ ⟨hfr1, hmod1, t₁, hb1, hin1, hrt1, hlo1, hhi1, hm1, hpl1, hpres1⟩
            refine ⟨hfr1, hmod1, t₁, hb1, hin1, hrt1, ?_, by omega, hm1, hpl1,
              fun hp0 => ⟨(hpres1 hp0).1, (hpres1 hp0).2.2.2.2⟩⟩
            split_ifs at hlo1 with hbig
            · rcases hlo_ok with h | ⟨hn', _⟩
              · omega
              · exact absurd hbig hn'
            · omega
          cases isL with
          | true =>
            simp only [↓reduceIte] at hct hLf hRf
            exact hcall sub sib hct hsb hsib_b ⟨by omega, by omega⟩ hLf hRf hm_sub hmsib
              ⟨by omega, by omega⟩ (by omega) (by omega)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hct hLf hRf
            exact hcall sib sub hct hsib_b hsb ⟨by omega, by omega⟩ hLf hRf hmsib hm_sub
              ⟨by omega, by omega⟩ (by omega) (by omega)
        have hstep_asc : ProgSpec w (joinAscStepP (d3, (fid, lastR))) s (96 + (1 + 0))
            fun q s₁ =>
              s₁.frontier = s.frontier ∧
              OnlyModNodes base n ℓ (curTree.inorder ++ [par].filter (· ≠ 0)) s.mem s₁.mem ∧
              ∃ t₁ : NodeTree,
                q = (par, t₁.root) ∧ t₁.Balanced ∧ t₁.inorder = curTree.inorder ∧
                max oh sib.ht + 1 ≤ t₁.ht ∧ t₁.ht ≤ max oh sib.ht + 1 + 1 ∧
                t₁.Matches n (LevelMem.ofMem n base ℓ s₁.mem) par ∧
                ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par t₁ parIsL ∧
                (par ≠ 0 →
                  (LevelMem.ofMem n base ℓ s₁.mem).parent par =
                    (LevelMem.ofMem n base ℓ s.mem).parent par ∧
                  (if parIsL then (LevelMem.ofMem n base ℓ s₁.mem).right par =
                      (LevelMem.ofMem n base ℓ s.mem).right par
                   else (LevelMem.ofMem n base ℓ s₁.mem).left par =
                      (LevelMem.ofMem n base ℓ s.mem).left par)) := by
          dsimp only [joinAscStepP]; simp only [hd0, hd1, hd2]
          refine ProgSpec.bind hreb ?_
          rintro nr s₁ ⟨hfr1, hmod1, t₁, hb1, hin1, hrt1, hlo1, hhi1, hm1, hpl1, hpres1⟩
          have hnrN : nr < nodeCount n := hrt1 ▸ hm1.root_lt_nodeCount
          have hlt_nr : levelBase base n ℓ + 2 * nodeCount n + nr < s₁.frontier := by
            have := field_addr_lt_levelStride (k := 2) (by decide) hnrN; omega
          refine ProgSpec.read_bind hlt_nr ?_
          have hgp_eq : s₁.mem (levelBase base n ℓ + 2 * nodeCount n + nr) = par := by
            cases t₁ with
            | nil =>
              have : curTree.inorder = [] := hin1.symm
              cases isL <;> simp at hct <;> simp [hct, NodeTree.inorder] at this
            | node y _ _ =>
              simp only [NodeTree.root] at hrt1; subst hrt1
              have := hm1.2.2.2.2.1; simpa only [LevelMem.ofMem, hnrN, ↓reduceIte] using this
          rw [hgp_eq]
          exact ProgSpec.pure ⟨hfr1, hmod1, t₁, by rw [hrt1], hb1, hin1, hlo1, hhi1, hm1, hpl1,
            hpres1⟩
        have hjas : JoinAscSafe w (d3, (fid, lastR)) s := by
          dsimp only [JoinAscSafe]; simp only [hd0, hd1, hd2]
          refine ⟨hwords.of_le (by omega), ?_⟩
          have hrec_check : ∀ (lT rT : NodeTree),
              (LevelMem.ofMem n base ℓ s.mem).left fid = lT.root →
              (LevelMem.ofMem n base ℓ s.mem).right fid = rT.root →
              lT.Matches n (LevelMem.ofMem n base ℓ s.mem) fid →
              rT.Matches n (LevelMem.ofMem n base ℓ s.mem) fid →
              (NodeTree.node fid lT rT).inorder.Nodup →
              lT.ht ≤ 3 * n + 8 → rT.ht ≤ 3 * n + 8 →
              lT.vertCount n + rT.vertCount n + 1 ≤ 4 * n + 32 →
              let s1 := (Memory.spec 0).clientState s (recomputeNodeP ![levelBase base n ℓ,
                nodeCount n, n, fid])
              let l := s1.mem (levelBase base n ℓ + fid)
              let r := s1.mem (levelBase base n ℓ + nodeCount n + fid)
              Fits w (s1.mem (levelBase base n ℓ + 3 * nodeCount n + l) + 1) ∧
              Fits w (s1.mem (levelBase base n ℓ + 3 * nodeCount n + r) + 1) := by
            intro lT rT hlT hrT hmlT hmrT hndT hhlT hhrT hszT
            have hf_nl : fid ∉ lT.inorder := fun h => by
              simp only [NodeTree.inorder, List.nodup_append, List.mem_singleton] at hndT
              exact hndT.1.2.2 fid h fid rfl rfl
            have hf_nr : fid ∉ rT.inorder := fun h => by
              simp only [NodeTree.inorder, List.nodup_append, List.mem_singleton] at hndT
              exact hndT.2.2 fid (by simp) fid h rfl
            have hrec := recomputeNodeP_spec (w := w) hn hfr hwords hnil hown hf1 hf2 hlT hrT hPf
              hmlT hmrT hf_nl hf_nr hhlT hhrT hszT
            have hm_node := hrec.2.2.2.2
            have hnil_rec := hrec.2.2.2.1.preserves_nilZero
              (fun i hi => by
                simp only [List.mem_singleton] at hi; subst hi; unfold nodeCount; omega)
              (by simp; omega) hnil
            have hfN : fid < nodeCount n := by unfold nodeCount; omega
            have hl_eq : ((Memory.spec 0).clientState s (recomputeNodeP ![levelBase base n ℓ,
              nodeCount n, n, fid])).mem
                (levelBase base n ℓ + fid) = lT.root := by
              have := hm_node.2.2.1; simpa only [LevelMem.ofMem, hfN, ↓reduceIte] using this
            have hr_eq : ((Memory.spec 0).clientState s (recomputeNodeP ![levelBase base n ℓ,
              nodeCount n, n, fid])).mem
                (levelBase base n ℓ + nodeCount n + fid) = rT.root := by
              have := hm_node.2.2.2.1; simpa only [LevelMem.ofMem, hfN, ↓reduceIte] using this
            have hhl_eq : ((Memory.spec 0).clientState s (recomputeNodeP ![levelBase base n ℓ,
              nodeCount n, n, fid])).mem
                (levelBase base n ℓ + 3 * nodeCount n + lT.root) = lT.ht := by
              have := hm_node.2.2.2.2.2.2.2.2.1.root_height hnil_rec
              have hN := hm_node.2.2.2.2.2.2.2.2.1.root_lt_nodeCount
              simpa only [LevelMem.ofMem, hN, ↓reduceIte] using this
            have hhr_eq : ((Memory.spec 0).clientState s (recomputeNodeP ![levelBase base n ℓ,
              nodeCount n, n, fid])).mem
                (levelBase base n ℓ + 3 * nodeCount n + rT.root) = rT.ht := by
              have := hm_node.2.2.2.2.2.2.2.2.2.root_height hnil_rec
              have hN := hm_node.2.2.2.2.2.2.2.2.2.root_lt_nodeCount
              simpa only [LevelMem.ofMem, hN, ↓reduceIte] using this
            dsimp only; rw [hl_eq, hr_eq, hhl_eq, hhr_eq]
            exact ⟨hwords.of_le (by omega), hwords.of_le (by omega)⟩
          cases isL with
          | true =>
            simp only [↓reduceIte] at hct hLf hRf; subst hct
            exact hrec_check sub sib hLf hRf hm_sub hmsib hnd_cur (by omega) (by omega)
              (by simp only [NodeTree.vertCount] at hvc_cur; split_ifs at hvc_cur <;> omega)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hct hLf hRf; subst hct
            exact hrec_check sib sub hLf hRf hmsib hm_sub hnd_cur (by omega) (by omega)
              (by simp only [NodeTree.vertCount] at hvc_cur; split_ifs at hvc_cur <;> omega)
        refine ProgSpec.weaken (C₁ := (96 + (1 + 0)) + 97 * ctx'.length) (by omega)
          (fun _ _ h => h) ?_
        refine ProgSpec.bind_exact hstep_asc ?_
        rintro ⟨gp, nr⟩ s₁ hq_eq hs1_eq ⟨hfr1, hmod1, t₁, heq, hb1, hin1, hlo1, hhi1, hm1, hpl1,
          hpres1⟩
        injection heq with hgp_e hnr_e; subst hgp_e; subst hnr_e
        set S₁ := curTree.inorder ++ [par].filter (· ≠ 0)
        have hS1_sub : ∀ i ∈ S₁, i < nodeCount n := fun i hi => by
          simp only [S₁, List.mem_append, List.mem_filter, List.mem_singleton,
            decide_eq_true_eq] at hi
          rcases hi with hcur | ⟨rfl, hne⟩
          · have := (hm1.mem_bounds (hin1.symm ▸ hcur)).2; unfold nodeCount; omega
          · cases ctx' with
            | nil => exact absurd rfl hne
            | cons g _ =>
              cases g with
              | mk gs gid gsib =>
                have hg2 : gid ≤ 3 * n := by cases gs <;> exact hinv'.2.1
                dsimp only [par, ctxParent]; unfold nodeCount; omega
        have h0_nS1 : 0 ∉ S₁ := fun h => by
          simp only [S₁, List.mem_append, List.mem_filter, List.mem_singleton,
            decide_eq_true_eq] at h
          rcases h with hcur | ⟨_, hne⟩
          · have := (hm1.mem_bounds (hin1.symm ▸ hcur)).1; omega
          · exact hne rfl
        have hnil1 := hmod1.preserves_nilZero hS1_sub h0_nS1 hnil
        have hown1 : ∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3 := by
          rw [hmod1.preserves_ownMask hS1_sub]; exact hown
        have hplug_in_eq : (plug ctx' t₁).inorder = (plug ctx' curTree).inorder :=
          plug_inorder_congr ctx' hin1
        have hvc_eq : (plug ctx' t₁).vertCount n = (plug ctx' curTree).vertCount n := by
          rw [vertCount_eq_filter_inorder, vertCount_eq_filter_inorder, hplug_in_eq]
        have hinv1 : JoinAscInv n (LevelMem.ofMem n base ℓ s₁.mem) ctx' t₁.root (max oh sib.ht +
          1) := by
          cases ctx' with
          | nil => trivial
          | cons g ctx'' =>
            have hdisj := disjoint_sub_zipperNodes hnd'
            cases g with
            | mk gs gid gsib =>
              have hgid0 : gid ≠ 0 := by cases gs <;> (have := hinv'.1; omega)
              obtain ⟨hgP, hother⟩ := hpres1 hgid0
              have hnsib : ∀ i ∈ gsib.inorder, i ∉ S₁ := fun i hi hiS => by
                simp only [S₁, List.mem_append, List.mem_filter, List.mem_singleton] at hiS
                rcases hiS with hcur | ⟨rfl, _⟩
                · exact hdisj i hcur (by simp [zipperNodes, hi])
                · obtain ⟨pre, suf, heq⟩ := plug_inorder ctx''
                    (match gs with | .left => .node i curTree gsib | .right => .node i gsib curTree)
                  have hnd_g : (match gs with
                      | .left => NodeTree.node i curTree gsib
                      | .right => NodeTree.node i gsib curTree).inorder.Nodup := by
                    cases gs
                    · rw [plug, heq] at hnd'
                      exact (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.1
                    · rw [plug, heq] at hnd'
                      exact (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.1
                  cases gs
                  · exact (NodeTree.nodup_node_iff.mp hnd_g).2.1 hi
                  · exact (NodeTree.nodup_node_iff.mp hnd_g).1 hi
              have hnc'' : ∀ i ∈ zipperNodes ctx'', i ∉ S₁ := fun i hi hiS => by
                simp only [S₁, List.mem_append, List.mem_filter, List.mem_singleton] at hiS
                rcases hiS with hcur | ⟨rfl, _⟩
                · exact hdisj i hcur (by simp [zipperNodes, hi])
                · have hnd_p : (plug ctx'' (match gs with
                      | .left => .node i curTree gsib | .right => .node i gsib
                        curTree)).inorder.Nodup := by
                    cases gs <;> exact hnd'
                  exact disjoint_sub_zipperNodes hnd_p i (by cases gs <;> simp [NodeTree.inorder])
                    hi
              cases gs with
              | left =>
                obtain ⟨hg1, hg2, hgb, hgd1, hgd2, _, hgR, hgP0, hm_gsib, hinv''⟩ := hinv'
                have hpl_t : parIsL = true := rfl
                have hpar_eq : par = gid := rfl
                have hgL1 : (LevelMem.ofMem n base ℓ s₁.mem).left gid = t₁.root := by
                  rcases hpl1 with h0 | ⟨_, _, _, hpe⟩; · exact absurd h0 hgid0
                  · simpa only [hpl_t, hpar_eq, ↓reduceIte] using hpe
                simp only [hpl_t, hpar_eq, ↓reduceIte] at hother
                exact ⟨hg1, hg2, hgb, hgd1, hgd2, hgL1, hother.trans hgR, hgP.trans hgP0,
                  hmod1.preserves_tree hS1_sub hnsib hm_gsib,
                  joinAscInv_pres hS1_sub hmod1 hnc'' hinv''⟩
              | right =>
                obtain ⟨hg1, hg2, hgb, hgd1, hgd2, hgL, _, hgP0, hm_gsib, hinv''⟩ := hinv'
                have hpl_f : parIsL = false := rfl
                have hpar_eq : par = gid := rfl
                have hgR1 : (LevelMem.ofMem n base ℓ s₁.mem).right gid = t₁.root := by
                  rcases hpl1 with h0 | ⟨_, _, _, hpe⟩; · exact absurd h0 hgid0
                  · simpa only [hpl_f, hpar_eq, Bool.false_eq_true, ↓reduceIte] using hpe.1
                simp only [hpl_f, hpar_eq, Bool.false_eq_true, ↓reduceIte] at hother
                exact ⟨hg1, hg2, hgb, hgd1, hgd2, hother.trans hgL, hgR1, hgP.trans hgP0,
                  hmod1.preserves_tree hS1_sub hnsib hm_gsib,
                  joinAscInv_pres hS1_sub hmod1 hnc'' hinv''⟩
        have hih := ih fuel' t₁ (max oh sib.ht + 1) t₁.root s₁ (by simp at hle; omega)
          (hfr1 ▸ hfr) hnil1 hown1 hb1 hlo1 hhi1 (hplug_in_eq ▸ hnd') hht' (hvc_eq ▸ hsz')
          hm1 hinv1
        refine hih.weaken le_rfl ?_
        rintro res s₂ ⟨hz2, hws2, hfr2, hmod2, t₂, hb2, hin2, hrt2, hlo2, hhi2, hm2⟩
        have hws1 : whileSafe (fun _ st => 0 <
          st.1) joinAscStepP JoinAscSafe w d3 (fuel' + 1) (fid, lastR) s := by
          simp only [whileSafe, hfpos, ↓reduceIte]
          exact ⟨hjas, by rw [← hq_eq, ← hs1_eq]; exact hws2⟩
        refine ⟨hz2, hws1, hfr2.trans hfr1, ?_, t₂, hb2, hin2.trans hplug_in_eq, ?_, hlo2, hhi2,
          hm2⟩
        · refine (hmod1.trans hmod2).mono fun i hi => ?_
          simp only [List.mem_append, S₁, List.mem_filter, List.mem_singleton,
            decide_eq_true_eq] at hi
          rcases hi with (hcur | ⟨rfl, hne⟩) | h2
          · exact (mem_plug_inorder_iff ctx' curTree i).mpr (Or.inl hcur)
          · cases ctx' with
            | nil => exact absurd rfl hne
            | cons g _ =>
              exact (mem_plug_inorder_iff (g :: _) curTree _).mpr
                (Or.inr (by simp [zipperNodes, par, ctxParent]))
          · exact hplug_in_eq ▸ h2
        · cases ctx' with
          | nil =>
            simp only [↓reduceIte] at hrt2; rw [hrt2.1, hrt2.2]
          | cons _ _ =>
            simp only [List.cons_ne_nil, ↓reduceIte] at hrt2; exact hrt2
      cases f with
      | mk side fid sib =>
        cases side with
        | left =>
          obtain ⟨hf1, hf2, hsb_sib, h1, h2, hLf, hRf, hPf, hmsib, hinv'⟩ := hinv
          have h := hstep_run fid sib (.node fid sub sib) true hf1 hf2 hsb_sib h1 h2 rfl
            hLf hRf hPf hm hmsib hnd hht_lim hsz_lim hinv'
          refine h.weaken le_rfl ?_
          rintro res s' ⟨hz', hws', hfr', hmod', t', hb', hin', hrt', hlo', hhi', hm'⟩
          exact ⟨hz', hws', hfr', hmod', t', hb', hin', by simp [hrt'], hlo', hhi', hm'⟩
        | right =>
          obtain ⟨hf1, hf2, hsb_sib, h1, h2, hLf, hRf, hPf, hmsib, hinv'⟩ := hinv
          have h := hstep_run fid sib (.node fid sib sub) false hf1 hf2 hsb_sib h1 h2 rfl
            hLf hRf hPf hm hmsib hnd hht_lim hsz_lim hinv'
          refine h.weaken le_rfl ?_
          rintro res s' ⟨hz', hws', hfr', hmod', t', hb', hin', hrt', hlo', hhi', hm'⟩
          exact ⟨hz', hws', hfr', hmod', t', hb', hin', by simp [hrt'], hlo', hhi', hm'⟩

private theorem joinDescLoop_spec_aux {w base n ℓ hT : ℕ} {s : Memory.State} (side : Side)
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) :
    let stepP := match side with | .right => joinDescRStepP | .left => joinDescLStepP
    ∀ (t : NodeTree) (fuel : ℕ) (ctx : List ZipperFrame),
      t.ht ≤ fuel → t.Balanced →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx t.root t.ht →
      (∀ f ∈ ctx, f.side = side) →
      (ctx = [] ∨ hT ≤ t.ht + 1) →
      Memory.Triple w s (boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc)
        stepP (levelBase base n ℓ, nodeCount n, n, hT) fuel
        (t.root, ctxParent ctx, t.ht)) (2 * (t.ht - hT)) fun res s' =>
        let (rc, rp, _) := res
        s' = s ∧ ∃ c ctx',
          c.Balanced ∧ c.ht ≤ hT ∧ (∀ f ∈ ctx', f.side = side) ∧
          ((ctx ≠ [] ∨ hT < t.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
          rc = c.root ∧ rp = ctxParent ctx' ∧
          ctx'.length ≤ ctx.length + (t.ht - hT) ∧
          plug ctx' c = plug ctx t ∧
          c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
          JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
  intro stepP t fuel ctx hle hb hm hinv hall hlow
  refine ProgSpec.to_triple ?_
  revert fuel ctx hle hb hm hinv hall hlow
  induction t with
  | nil =>
    intro fuel ctx _ _ hm hinv hall hlow
    have hbw : boundedWhile (fun (e : ℕ × ℕ × ℕ × ℕ) (st : ℕ × ℕ × ℕ) => e.2.2.2 <
      st.2.2) stepP
        (levelBase base n ℓ, nodeCount n, n, hT) fuel (0, ctxParent ctx, 0) =
        pure (0, ctxParent ctx, 0) := by
      cases fuel with
      | zero => rfl
      | succ k => exact boundedWhile_of_not _ _ _ (k + 1) _ (by simp)
    dsimp only [NodeTree.root, NodeTree.ht]; rw [hbw]
    exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h) (ProgSpec.pure
      ⟨rfl, .nil, ctx, trivial, Nat.zero_le _, hall,
        fun h => by rcases hlow with rfl | h1
                    · rcases h with hc | hlt
                      · exact absurd rfl hc
                      · omega
                    · exact ⟨h.elim id (by omega), h1⟩,
        rfl, rfl, Nat.le_add_right _ _, rfl, hm, hinv⟩)
  | node x l r ihl ihr =>
    intro fuel ctx hle hb hm hinv hall hlow
    by_cases hgt : hT < (NodeTree.node x l r).ht
    · cases fuel with
      | zero => simp [NodeTree.ht] at hle
      | succ fuel' =>
        obtain ⟨hbl, hbr, hbd⟩ := hb
        obtain ⟨hx1, hx2, hLx, hRx, hPx, _, _, _, hml, hmr⟩ := hm
        have hxN : x < nodeCount n := by unfold nodeCount; omega
        let d4 : ℕ × ℕ × ℕ × ℕ := (levelBase base n ℓ, nodeCount n, n, hT)
        have hbw : boundedWhile (fun e st => e.2.2.2 < st.2.2) stepP d4 (fuel' + 1)
            (x, ctxParent ctx, (NodeTree.node x l r).ht) =
            (stepP (d4, (x, ctxParent ctx, (NodeTree.node x l r).ht)) >>=
              boundedWhile (fun e st => e.2.2.2 < st.2.2) stepP d4 fuel') := by
          simp [boundedWhile, d4, hgt, ← PFunctor.FreeM.bind_eq_bind]
        dsimp only [NodeTree.root]; rw [hbw]
        let child : NodeTree := match side with | .right => r | .left => l
        let sib : NodeTree := match side with | .right => l | .left => r
        have hstep : ProgSpec w (stepP (d4, (x, ctxParent ctx, (NodeTree.node x l r).ht))) s 2
            (fun q s₁ => q = (child.root, x, child.ht) ∧ s₁ = s) := by
          cases side with
          | right =>
            dsimp only [stepP, joinDescRStepP, d4, child]
            refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h) ?_
            refine ProgSpec.read_bind
              (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) x hxN) ?_
            rw [mem_right_of_ofMem hxN hRx]
            refine ProgSpec.read_bind
              (field_addr_lt_frontier hfr 3 (by decide) r.root hmr.root_lt_nodeCount) ?_
            rw [mem_height_of_matches hnil hmr]; exact ProgSpec.pure ⟨rfl, rfl⟩
          | left =>
            dsimp only [stepP, joinDescLStepP, d4, child]
            refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h) ?_
            refine ProgSpec.read_bind
              (by simpa only [Nat.zero_mul, Nat.add_zero] using
                field_addr_lt_frontier hfr 0 (by decide) x hxN) ?_
            rw [mem_left_of_ofMem hxN hLx]
            refine ProgSpec.read_bind
              (field_addr_lt_frontier hfr 3 (by decide) l.root hml.root_lt_nodeCount) ?_
            rw [mem_height_of_matches hnil hml]; exact ProgSpec.pure ⟨rfl, rfl⟩
        have hih : ProgSpec w (boundedWhile (fun e st => e.2.2.2 < st.2.2) stepP d4 fuel'
            (child.root, x, child.ht)) s (2 * (child.ht - hT)) fun res s' =>
            let (rc, rp, _) := res
            s' = s ∧ ∃ c ctx',
              c.Balanced ∧ c.ht ≤ hT ∧ (∀ f ∈ ctx', f.side = side) ∧
              ((⟨side, x, sib⟩ :: ctx ≠ [] ∨ hT < child.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
              rc = c.root ∧ rp = ctxParent ctx' ∧
              ctx'.length ≤ (⟨side, x, sib⟩ :: ctx).length + (child.ht - hT) ∧
              plug ctx' c = plug (⟨side, x, sib⟩ :: ctx) child ∧
              c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
              JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
          have hall' : ∀ g ∈ (⟨side, x, sib⟩ :: ctx), g.side = side := fun g hg => by
            simp only [List.mem_cons] at hg; rcases hg with rfl | h; · exact rfl
            · exact hall g h
          cases side with
          | right =>
            exact ihr fuel' (⟨.right, x, l⟩ :: ctx) (by simp [NodeTree.ht] at hle; omega) hbr hmr
              ⟨hx1, hx2, hbl, by omega, by omega, hLx, hRx, hPx, hml,
                by simpa only [NodeTree.root, NodeTree.ht, Nat.max_comm] using hinv⟩
              hall' (Or.inr (by simp [NodeTree.ht] at hgt hbd; omega))
          | left =>
            exact ihl fuel' (⟨.left, x, r⟩ :: ctx) (by simp [NodeTree.ht] at hle; omega) hbl hml
              ⟨hx1, hx2, hbr, by omega, by omega, hLx, hRx, hPx, hmr,
                by simpa only [NodeTree.root, NodeTree.ht] using hinv⟩
              hall' (Or.inr (by simp [NodeTree.ht] at hgt hbd; omega))
        refine ProgSpec.weaken (C₁ := 2 + 2 * (child.ht - hT))
          (by cases side <;> simp [child, NodeTree.ht] at hgt ⊢ <;> omega) (fun _ _ h => h) ?_
        refine ProgSpec.bind hstep ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine hih.weaken le_rfl ?_
        rintro res s' ⟨rfl, c, ctx', hcb, hcle, hall', hgt_c, hr1, hr2, hlen, hplg, hcm, hci⟩
        refine ⟨rfl, c, ctx', hcb, hcle, hall', fun _ => hgt_c (Or.inl (by simp)), hr1, hr2,
          by cases side <;>
               simp only [child, List.length_cons, NodeTree.ht] at hlen hgt ⊢ <;> omega,
          by cases side <;> exact hplg, hcm, hci⟩
    · have hbw : boundedWhile (fun (e : ℕ × ℕ × ℕ × ℕ) (st : ℕ × ℕ × ℕ) => e.2.2.2 <
      st.2.2) stepP
          (levelBase base n ℓ, nodeCount n, n, hT) fuel
          (x, ctxParent ctx, (NodeTree.node x l r).ht) =
          pure (x, ctxParent ctx, (NodeTree.node x l r).ht) := by
        cases fuel with
        | zero => rfl
        | succ k => exact boundedWhile_of_not _ _ _ (k + 1) _ (by simpa using hgt)
      dsimp only [NodeTree.root]; rw [hbw]
      exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
        (ProgSpec.pure ⟨rfl, .node x l r, ctx, hb, by omega, hall,
          fun h => by rcases hlow with rfl | h1
                      · rcases h with hc | hlt
                        · exact absurd rfl hc
                        · exact absurd hlt hgt
                      · exact ⟨h.elim id (fun hlt => absurd hlt hgt), h1⟩,
          rfl, rfl, Nat.le_add_right _ _, rfl, hm, hinv⟩)

/-- Right-spine descent of `joinP`: descends `t` while `hT < c.ht` (`hT = hB + 1`), producing an
all-right zipper `ctx'` of length `≤ ctx.length + (t.ht - hT)` with `hT - 1 ≤ c.ht ≤ hT`. -/
theorem joinDescRLoop_spec {w base n ℓ hT : ℕ} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) :
    ∀ (t : NodeTree) (fuel : ℕ) (ctx : List ZipperFrame),
      t.ht ≤ fuel → t.Balanced →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx t.root t.ht →
      (∀ f ∈ ctx, f.side = .right) →
      (ctx = [] ∨ hT ≤ t.ht + 1) →
      Memory.Triple w s (boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc)
        joinDescRStepP (levelBase base n ℓ, nodeCount n, n, hT) fuel
        (t.root, ctxParent ctx, t.ht)) (2 * (t.ht - hT)) fun res s' =>
        let (rc, rp, _) := res
        s' = s ∧ ∃ c ctx',
          c.Balanced ∧ c.ht ≤ hT ∧ (∀ f ∈ ctx', f.side = .right) ∧
          ((ctx ≠ [] ∨ hT < t.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
          rc = c.root ∧ rp = ctxParent ctx' ∧
          ctx'.length ≤ ctx.length + (t.ht - hT) ∧
          plug ctx' c = plug ctx t ∧
          c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
          JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
  exact joinDescLoop_spec_aux .right hfr hnil

/-- Left-spine descent of `joinP`, mirror of `joinDescRLoop_spec`. -/
theorem joinDescLLoop_spec {w base n ℓ hT : ℕ} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) :
    ∀ (t : NodeTree) (fuel : ℕ) (ctx : List ZipperFrame),
      t.ht ≤ fuel → t.Balanced →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx t.root t.ht →
      (∀ f ∈ ctx, f.side = .left) →
      (ctx = [] ∨ hT ≤ t.ht + 1) →
      Memory.Triple w s (boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc)
        joinDescLStepP (levelBase base n ℓ, nodeCount n, n, hT) fuel
        (t.root, ctxParent ctx, t.ht)) (2 * (t.ht - hT)) fun res s' =>
        let (rc, rp, _) := res
        s' = s ∧ ∃ c ctx',
          c.Balanced ∧ c.ht ≤ hT ∧ (∀ f ∈ ctx', f.side = .left) ∧
          ((ctx ≠ [] ∨ hT < t.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
          rc = c.root ∧ rp = ctxParent ctx' ∧
          ctx'.length ≤ ctx.length + (t.ht - hT) ∧
          plug ctx' c = plug ctx t ∧
          c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
          JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
  exact joinDescLoop_spec_aux .left hfr hnil

/-- Shared splice block inside `joinP`: wires `m`'s children `(tL, tR)` and parent `par`, updates
children's parent pointers, and recomputes `m`'s metadata (`memoryCost ≤ 17`). -/
private theorem joinLinkBlock_spec {w base n ℓ m par parL parR : ℕ} {tL tR : NodeTree}
    {s : Memory.State} (hn : 0 < n) (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n) (hpar : par ≤ 3 * n)
    (hnd : (NodeTree.node m tL tR).inorder.Nodup)
    (hml : tL.Matches n (LevelMem.ofMem n base ℓ s.mem) parL)
    (hmr : tR.Matches n (LevelMem.ofMem n base ℓ s.mem) parR)
    (hhl : tL.ht ≤ 3 * n + 8) (hhr : tR.ht ≤ 3 * n + 8)
    (hsz : tL.vertCount n + tR.vertCount n + 1 ≤ 4 * n + 32) :
    ProgSpec w (joinLinkBlockP ![levelBase base n ℓ, nodeCount n, n, tL.root, m, tR.root, par])
      s 17 fun _ s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ ([m, tL.root, tR.root].filter (· ≠ 0)) s.mem s'.mem ∧
      (NodeTree.node m tL tR).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  obtain ⟨hnm_l, hnm_r, hnd_l, hnd_r, hl_r⟩ := NodeTree.nodup_node_iff.mp hnd
  have hmN : m < nodeCount n := by unfold nodeCount; omega
  have hlN := hml.root_lt_nodeCount
  have hrN := hmr.root_lt_nodeCount
  have hlt : ∀ {t : Memory.State}, levelBase base n ℓ + levelStride n ≤ t.frontier →
      ∀ k < 7, ∀ i < nodeCount n, levelBase base n ℓ + k * nodeCount n + i < t.frontier :=
    fun ht k hk i hi => by have := field_addr_lt_levelStride hk hi; omega
  have hfit_l : Fits w tL.root := hwords.of_le (by unfold nodeCount at hlN; omega)
  have hfit_r : Fits w tR.root := hwords.of_le (by unfold nodeCount at hrN; omega)
  have hfit_p : Fits w par := hwords.of_le (by omega)
  have hfit_m : Fits w m := hwords.of_le (by omega)
  let lb := levelBase base n ℓ
  let N := nodeCount n
  let d7 : Fin 7 → ℕ := ![lb, N, n, tL.root, m, tR.root, par]
  have hd0 : d7 0 = lb := rfl; have hd1 : d7 1 = N := rfl; have hd2 : d7 2 = n := rfl
  have hd3 : d7 3 = tL.root := rfl; have hd4 : d7 4 = m := rfl; have hd5 : d7 5 = tR.root := rfl
  have hd6 : d7 6 = par := rfl
  change ProgSpec w (joinLinkBlockP d7) s 17 _
  dsimp only [joinLinkBlockP]; simp only [hd0, hd1, hd2, hd3, hd4, hd5, hd6]
  set S := [m, tL.root, tR.root].filter (· ≠ 0)
  have hmS : m ∈ S := by simp [S]; omega
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + 12))))) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.write_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt hfr 0 (by decide) m hmN) hfit_l ?_
  refine ProgSpec.write_bind
    (by simpa only [Nat.one_mul] using hlt hfr 1 (by decide) m hmN) hfit_r ?_
  refine ProgSpec.write_bind (hlt hfr 2 (by decide) m hmN) hfit_p ?_
  set m3 := Function.update (Function.update (Function.update s.mem (lb + m) tL.root)
    (lb + N + m) tR.root) (lb + 2 * N + m) par
  have hM3 : LevelMem.ofMem n base ℓ m3 =
      (((LevelMem.ofMem n base ℓ s.mem).setF 0 m tL.root).setF 1 m tR.root).setF 2 m par := by
    have h0 := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 0) (i := m)
      (v := tL.root) (mem := s.mem) (by decide) hmN
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    have h1 := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 1) (i := m)
      (v := tR.root) (mem := Function.update s.mem (lb + m) tL.root) (by decide) hmN
    simp only [Nat.one_mul] at h1
    rw [LevelMem.ofMem_update_field (by decide) hmN, h1, h0]
  have hmod3 : OnlyModNodes base n ℓ S s.mem m3 :=
    onlyModNodes_write3.mono (by simp [hmS])
  set M3 := (((LevelMem.ofMem n base ℓ s.mem).setF 0 m tL.root).setF 1 m tR.root).setF 2 m par
  have hml3 : tL.Matches n (LevelMem.ofMem n base ℓ m3) parL := by
    rw [hM3]
    exact LevelMem.matches_setF_of_notMem (k := 2) (v := par) (by decide) hnm_l
      (LevelMem.matches_setF_of_notMem (k := 1) (v := tR.root) (by decide) hnm_l
        (LevelMem.matches_setF_of_notMem (k := 0) (v := tL.root) (by decide) hnm_l hml))
  have hmr3 : tR.Matches n (LevelMem.ofMem n base ℓ m3) parR := by
    rw [hM3]
    exact LevelMem.matches_setF_of_notMem (k := 2) (v := par) (by decide) hnm_r
      (LevelMem.matches_setF_of_notMem (k := 1) (v := tR.root) (by decide) hnm_r
        (LevelMem.matches_setF_of_notMem (k := 0) (v := tL.root) (by decide) hnm_r hmr))
  refine ProgSpec.bind (setRootParent_spec (s := ⟨m3, s.frontier⟩) (S := S) hfr hfit_m hnd_l hml3
    (fun h => by simp [S, h])) ?_
  rintro _ s₄ ⟨hfr4, hmodL, hM4, hml4⟩
  have hmr4 : tR.Matches n (LevelMem.ofMem n base ℓ s₄.mem) parR := by
    rw [hM4]; by_cases hl0 : tL.root = 0
    · simp only [hl0, ↓reduceIte]; exact hmr3
    · simp only [hl0, ↓reduceIte]
      exact LevelMem.matches_setF_of_notMem (k := 2) (v := m) (by decide)
        (fun h => hl_r _ (root_mem_inorder_of_ne_zero hl0) h) hmr3
  refine ProgSpec.bind (setRootParent_spec (S := S) (hfr4 ▸ hfr) hfit_m hnd_r hmr4
    (fun h => by simp [S, h])) ?_
  rintro _ s₅ ⟨hfr5, hmodR, hM5, hmr5⟩
  have hmod5 : OnlyModNodes base n ℓ S s.mem s₅.mem :=
    ((hmod3.trans hmodL).trans hmodR).mono (by simp)
  have hfr5 : s₅.frontier = s.frontier := hfr5.trans hfr4
  have hS_sub : ∀ i ∈ S, i < nodeCount n := fun i hi => by
    simp only [S, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi.1 with rfl | rfl | rfl <;> assumption
  have hnil5 := hmod5.preserves_nilZero hS_sub (by simp [S]) hnil
  have hown5 : ∀ i, (LevelMem.ofMem n base ℓ s₅.mem).ownMask i ≤ 3 := by
    rw [hmod5.preserves_ownMask hS_sub]; exact hown
  have hne_lm : tL.root ≠ m := fun h =>
    hnm_l (h ▸ root_mem_inorder_of_ne_zero (by omega))
  have hne_rm : tR.root ≠ m := fun h =>
    hnm_r (h ▸ root_mem_inorder_of_ne_zero (by omega))
  have hml5 : tL.Matches n (LevelMem.ofMem n base ℓ s₅.mem) m := by
    rw [hM5]; by_cases hr0 : tR.root = 0
    · simp only [hr0, ↓reduceIte]; exact hml4
    · simp only [hr0, ↓reduceIte]
      exact LevelMem.matches_setF_of_notMem (k := 2) (v := m) (by decide)
        (fun h => hl_r _ h (root_mem_inorder_of_ne_zero hr0)) hml4
  obtain ⟨hv6, hfr6, hc6, hmod6, hm6⟩ := recomputeNodeP_spec (w := w) (par := par) hn (hfr5 ▸ hfr)
    hwords hnil5 hown5 hm1 hm2
    (by rw [hM5, hM4, hM3]; by_cases h1 : tR.root = 0 <;> by_cases h2 : tL.root = 0 <;>
        simp [M3, h1, h2, LevelMem.setF])
    (by rw [hM5, hM4, hM3]; by_cases h1 : tR.root = 0 <;> by_cases h2 : tL.root = 0 <;>
        simp [M3, h1, h2, LevelMem.setF])
    (by rw [hM5, hM4, hM3]; by_cases h1 : tR.root = 0 <;> by_cases h2 : tL.root = 0 <;>
        simp [M3, h1, h2, LevelMem.setF, hne_lm.symm, hne_rm.symm])
    hml5 hmr5 hnm_l hnm_r hhl hhr hsz
  exact ⟨hv6, hc6.le, ⟨hfr6.trans hfr5,
    (hmod5.trans hmod6).mono fun i hi => by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with h | rfl
      · exact h
      · exact hmS,
    hm6⟩⟩

/-- Ascent `whileSafe` obligations for `joinP`, directly exposed by `joinP_spec_full`. -/
@[expose] def JoinPAscSafe (w : ℕ) (d : Fin 6 → ℕ) (s : Memory.State) : Prop :=
  let lb := d 0; let N := d 1; let n := d 2; let rA := d 3; let m := d 4; let rB := d 5
  let hA := s.mem (lb + 3 * N + rA); let hB := s.mem (lb + 3 * N + rB)
  if hB + 1 < hA then
    let descP := boundedWhile (fun (_, _, _, hT) (_, _, hc) => hT < hc) joinDescRStepP
      (lb, N, n, hB + 1) (3 * n + 1) (rA, 0, hA)
    let (dc, dp, _) := (Memory.spec 0).clientResult s descP
    let s1 := (Memory.spec 0).clientState s descP
    let s2 := (Memory.spec 0).clientState s1 (joinLinkBlockP ![lb, N, n, dc, m, rB, dp])
    let s3 : Memory.State := ⟨Function.update s2.mem (lb + N + dp) m, s2.frontier⟩
    whileSafe (fun _ st => 0 < st.1) joinAscStepP JoinAscSafe w ![lb, N, n] (3 * n + 1) (dp, dp) s3
  else if hA + 1 < hB then
    let descP := boundedWhile (fun (_, _, _, hT) (_, _, hc) => hT < hc) joinDescLStepP
      (lb, N, n, hA + 1) (3 * n + 1) (rB, 0, hB)
    let (dc, dp, _) := (Memory.spec 0).clientResult s descP
    let s1 := (Memory.spec 0).clientState s descP
    let s2 := (Memory.spec 0).clientState s1 (joinLinkBlockP ![lb, N, n, rA, m, dc, dp])
    let s3 : Memory.State := ⟨Function.update s2.mem (lb + dp) m, s2.frontier⟩
    whileSafe (fun _ st => 0 < st.1) joinAscStepP JoinAscSafe w ![lb, N, n] (3 * n + 1) (dp, dp) s3
  else True

/-- Full canonical `Memory.Triple` specification of `joinP`, also exposing `JoinPAscSafe`. -/
theorem joinP_spec_full {w base n ℓ m : ℕ} {tA tB : NodeTree} {s : Memory.State}
    (hn : 0 < n) (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n)
    (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hhtA : tA.ht ≤ 3 * n + 1) (hhtB : tB.ht ≤ 3 * n + 1)
    (hsz : tA.vertCount n + tB.vertCount n + 3 ≤ 4 * n + 32) :
    Memory.Triple w s (joinP ![levelBase base n ℓ, nodeCount n, n, tA.root, m, tB.root])
      (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))) fun res s' =>
        JoinPAscSafe w ![levelBase base n ℓ, nodeCount n, n, tA.root, m, tB.root] s ∧
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  have hlt : ∀ {t : Memory.State}, levelBase base n ℓ + levelStride n ≤ t.frontier →
      ∀ k < 7, ∀ i < nodeCount n, levelBase base n ℓ + k * nodeCount n + i < t.frontier :=
    fun ht k hk i hi => by have := field_addr_lt_levelStride hk hi; omega
  have hAN := hmA.root_lt_nodeCount
  have hBN := hmB.root_lt_nodeCount
  have hmN : m < nodeCount n := by unfold nodeCount; omega
  have hfit_m : Fits w m := hwords.of_le (by omega)
  let lb := levelBase base n ℓ
  let N := nodeCount n
  have hAht : s.mem (lb + 3 * N + tA.root) = tA.ht := by
    have := hmA.root_height hnil; simpa only [LevelMem.ofMem, hAN, ↓reduceIte] using this
  have hBht : s.mem (lb + 3 * N + tB.root) = tB.ht := by
    have := hmB.root_height hnil; simpa only [LevelMem.ofMem, hBN, ↓reduceIte] using this
  let d6 : Fin 6 → ℕ := ![lb, N, n, tA.root, m, tB.root]
  have hd0 : d6 0 = lb := rfl; have hd1 : d6 1 = N := rfl; have hd2 : d6 2 = n := rfl
  have hd3 : d6 3 = tA.root := rfl; have hd4 : d6 4 = m := rfl; have hd5 : d6 5 = tB.root := rfl
  change ProgSpec w (joinP d6) s _ _
  dsimp only [joinP]; simp only [hd0, hd1, hd2, hd3, hd4, hd5]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht)) - 2)))
    (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind (hlt hfr 3 (by decide) tA.root hAN) ?_
  rw [hAht]
  refine ProgSpec.read_bind (hlt hfr 3 (by decide) tB.root hBN) ?_
  rw [hBht]
  have hplug_side_in : ∀ (side : Side) (ctx : List ZipperFrame) (u v : NodeTree),
      (∀ f ∈ ctx, f.side = side) →
      (plug ctx (.node m u v)).inorder =
        match side with
        | .right => (plug ctx u).inorder ++ [m] ++ v.inorder
        | .left => u.inorder ++ [m] ++ (plug ctx v).inorder := by
    intro side ctx; induction ctx with
    | nil => intro u v _; cases side <;> rfl
    | cons f cs ih =>
      intro u v hall; cases f with
      | mk fs fid sib =>
        have hfs : fs = side := hall _ (List.mem_cons_self ..); subst fs
        have hcs : ∀ g ∈ cs, g.side = side := fun g hg => hall g (List.mem_cons_of_mem _ hg)
        cases side with
        | right =>
          exact (plug_inorder_congr cs (by simp [NodeTree.inorder, List.append_assoc])).trans
            (ih (.node fid sib u) v hcs)
        | left =>
          exact (plug_inorder_congr cs (by simp [NodeTree.inorder, List.append_assoc])).trans
            (ih u (.node fid v sib) hcs)
  have hsplice_asc : ∀ (side : Side) (k addr p hT : ℕ) (sib c tL tR tDeep : NodeTree)
      (ctx' : List ZipperFrame) (s₁ : Memory.State) (hfr1 : s₁.frontier = s.frontier)
      (hmem1 : s₁.mem = s.mem) (parL parR : ℕ),
      (side = .right ∧ k = 1 ∧ addr = lb + N + p ∧ hT = tB.ht + 1 ∧ tL = c ∧ tR = tB ∧
        tDeep = tA ∧ parL = p ∧ parR = 0 ∧ tB.ht + 1 < tA.ht) ∨
      (side = .left ∧ k = 0 ∧ addr = lb + p ∧ hT = tA.ht + 1 ∧ tL = tA ∧ tR = c ∧
        tDeep = tB ∧ parL = 0 ∧ parR = p ∧ tA.ht + 1 < tB.ht) →
      c.Balanced → c.ht ≤ hT → hT ≤ c.ht + 1 →
      (∀ f ∈ (⟨side, p, sib⟩ :: ctx'), f.side = side) →
      (⟨side, p, sib⟩ :: ctx').length ≤ tDeep.ht - hT →
      plug (⟨side, p, sib⟩ :: ctx') c = tDeep →
      c.Matches n (LevelMem.ofMem n base ℓ s.mem) p →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, p, sib⟩ :: ctx') c.root c.ht →
      ProgSpec w (do
        joinLinkBlockP ![lb, N, n, tL.root, m, tR.root, p]
        Memory.write addr m
        let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP ![lb, N, n] (3 * n + 1) (p, p)
        pure asc.2)
        s₁ (17 + (1 + (97 * (tDeep.ht - hT) + 0)))
        fun res s₄ =>
          whileSafe (fun _ st => 0 < st.1) joinAscStepP JoinAscSafe w ![lb, N, n] (3 * n + 1)
            (p, p)
            ⟨Function.update ((Memory.spec 0).clientState s₁
                (joinLinkBlockP ![lb, N, n, tL.root, m, tR.root, p])).mem addr m,
             ((Memory.spec 0).clientState s₁
                (joinLinkBlockP ![lb, N, n, tL.root, m, tR.root, p])).frontier⟩ ∧
          s₄.frontier = s.frontier ∧
          OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s₄.mem ∧
          ∃ t' : NodeTree,
            t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
            max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
            t'.Matches n (LevelMem.ofMem n base ℓ s₄.mem) 0 := by
    intro side k addr p hT sib c tL tR tDeep ctx' s₁ hfr1 hmem1 parL parR hcfg
      hcb hcle hcge hall hlen hplg hcm hci
    have hs1_eq : s₁ = s := by cases s₁; cases s; simp_all
    subst s₁
    have hside_info : (k = 1 ∧ addr = lb + N + p ∧ side = .right) ∨
        (k = 0 ∧ addr = lb + p ∧ side = .left) := by
      rcases hcfg with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
    have hin_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder =
        (NodeTree.node m tA tB).inorder := by
      rcases hcfg with ⟨rfl, _, _, _, htL, htR, htD, _⟩ | ⟨rfl, _, _, _, htL, htR, htD, _⟩
      · subst htL htR htD; rw [hplug_side_in .right _ _ _ hall, hplg]; rfl
      · subst htL htR htD; rw [hplug_side_in .left _ _ _ hall, hplg]; rfl
    have hnd_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder.Nodup := hin_all ▸ hnd
    have hnd_m : (NodeTree.node m tL tR).inorder.Nodup := by
      obtain ⟨pre, suf, heq⟩ := plug_inorder (⟨side, p, sib⟩ :: ctx') (.node m tL tR)
      rw [heq] at hnd_all; exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
    have hp1 : 1 ≤ p := by cases side <;> exact hci.1
    have hp2 : p ≤ 3 * n := by cases side <;> exact hci.2.1
    have hpN : p < nodeCount n := by unfold nodeCount; omega
    have hvc_c : c.vertCount n ≤ tDeep.vertCount n := by
      rw [vertCount_eq_filter_inorder, vertCount_eq_filter_inorder, ← hplg]
      obtain ⟨pre, suf, heq⟩ := plug_inorder (⟨side, p, sib⟩ :: ctx') c
      rw [heq]; simp only [List.filter_append, List.length_append]; omega
    have hht_c : c.ht ≤ tDeep.ht := by
      have := length_add_ht_le_plug_ht (⟨side, p, sib⟩ :: ctx') c; rw [hplg] at this; omega
    have hlink := joinLinkBlock_spec (w := w) (m := m) (par := p) (parL := parL) (parR := parR)
      hn hfr hwords hnil hown hm1 hm2 hp2 hnd_m
      (by rcases hcfg with ⟨_, _, _, _, htL, _, _, hpL, _⟩ | ⟨_, _, _, _, htL, _, _, hpL, _⟩
          · rw [htL, hpL]; exact hcm
          · rw [htL, hpL]; exact hmA)
      (by rcases hcfg with ⟨_, _, _, _, _, htR, _, _, hpR, _⟩ | ⟨_, _, _, _, _, htR, _, _, hpR, _⟩
          · rw [htR, hpR]; exact hmB
          · rw [htR, hpR]; exact hcm)
      (by rcases hcfg with ⟨_, _, _, _, htL, _, htD, _⟩ | ⟨_, _, _, _, htL, _, _, _⟩
          · rw [htL]; rw [htD] at hht_c; omega
          · rw [htL]; omega)
      (by rcases hcfg with ⟨_, _, _, _, _, htR, _, _⟩ | ⟨_, _, _, _, _, htR, htD, _⟩
          · rw [htR]; omega
          · rw [htR]; rw [htD] at hht_c; omega)
      (by rcases hcfg with ⟨_, _, _, _, htL, htR, htD, _⟩ | ⟨_, _, _, _, htL, htR, htD, _⟩ <;>
            (rw [htL, htR]; rw [htD] at hvc_c; omega))
    refine ProgSpec.bind_exact hlink ?_
    rintro _ s₂ _ hs2_eq ⟨hfr2, hmod2, hm_m2⟩
    have haddr_eq : addr = lb + k * N + p := by
      rcases hside_info with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp [lb, N]
    have hk_lt : k < 6 := by rcases hside_info with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    refine ProgSpec.write_bind
      (haddr_eq ▸ field_addr_lt_frontier (hfr2 ▸ hfr) k (by omega) p hpN) hfit_m ?_
    set s₃ : Memory.State := ⟨Function.update s₂.mem addr m, s₂.frontier⟩
    set S₂ := [m, tL.root, tR.root].filter (· ≠ 0)
    have hS2_sub : ∀ i ∈ S₂, i < nodeCount n := fun i hi => by
      simp only [S₂, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hi
      have hcN := hcm.root_lt_nodeCount
      rcases hcfg with ⟨_, _, _, _, htL, htR, _⟩ | ⟨_, _, _, _, htL, htR, _⟩ <;>
        (rw [htL, htR] at hi; rcases hi.1 with rfl | rfl | rfl <;> assumption)
    have hdisj2 := disjoint_sub_zipperNodes hnd_all
    have hS2_nz : ∀ i ∈ zipperNodes (⟨side, p, sib⟩ :: ctx'), i ∉ S₂ := fun i hi hiS => by
      simp only [S₂, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hiS
      rcases hiS.1 with rfl | rfl | rfl
      · exact hdisj2 _ (by simp [NodeTree.inorder]) hi
      · exact hdisj2 _ (by simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hiS.2]) hi
      · exact hdisj2 _ (by simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hiS.2]) hi
    have hu_mod : OnlyModNodes base n ℓ [p] s₂.mem s₃.mem := by
      dsimp only [s₃]; rw [haddr_eq]
      exact OnlyModNodes.of_update hk_lt (List.mem_singleton.mpr rfl)
    have hmod23 : OnlyModNodes base n ℓ (p :: S₂) s.mem s₃.mem :=
      (hmod2.trans hu_mod).mono fun i hi => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
        rcases hi with h | rfl
        · exact Or.inr h
        · exact Or.inl rfl
    have hS23_sub : ∀ i ∈ p :: S₂, i < nodeCount n := fun i hi => by
      simp only [List.mem_cons] at hi; rcases hi with rfl | h
      · exact hpN
      · exact hS2_sub i h
    have hnil3 := hmod23.preserves_nilZero hS23_sub (by simp [S₂]; omega) hnil
    have hown3 : ∀ i, (LevelMem.ofMem n base ℓ s₃.mem).ownMask i ≤ 3 := by
      rw [hmod23.preserves_ownMask hS23_sub]; exact hown
    have hu : LevelMem.ofMem n base ℓ s₃.mem = (LevelMem.ofMem n base ℓ s₂.mem).setF k p m := by
      dsimp only [s₃]; rw [haddr_eq]; exact LevelMem.ofMem_update_field (by omega) hpN
    have hp_nm : p ∉ (NodeTree.node m tL tR).inorder :=
      fun h => hdisj2 p h (by simp [zipperNodes])
    have hm_m3 : (NodeTree.node m tL tR).Matches n (LevelMem.ofMem n base ℓ s₃.mem) p := by
      rw [hu]; exact LevelMem.matches_setF_of_notMem hk_lt hp_nm hm_m2
    have hinv3 : JoinAscInv n (LevelMem.ofMem n base ℓ s₃.mem) (⟨side, p, sib⟩ :: ctx') m c.ht := by
      have hinv2 := joinAscInv_pres hS2_sub hmod2 hS2_nz hci
      have hp_nc' : ∀ i ∈ zipperNodes ctx', i ∉ [p] := fun i hi hip => by
        simp only [List.mem_singleton] at hip
        cases side with
        | right =>
          exact disjoint_sub_zipperNodes (ctx := ctx') (sub := .node p sib (.node m tL tR))
            hnd_all i (by simp [NodeTree.inorder, hip]) hi
        | left =>
          exact disjoint_sub_zipperNodes (ctx := ctx') (sub := .node p (.node m tL tR) sib)
            hnd_all i (by simp [NodeTree.inorder, hip]) hi
      rcases hside_info with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
      · obtain ⟨_, _, hsb_sib, hpd1, hpd2, hpL2, _, hpP2, hmsib2, hci2'⟩ := hinv2
        have hnd_p : (NodeTree.node p sib (.node m tL tR)).inorder.Nodup := by
          obtain ⟨pre, suf, heq⟩ := plug_inorder ctx' (.node p sib (.node m tL tR))
          rw [plug, heq] at hnd_all
          exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
        rw [hu]
        refine ⟨hp1, hp2, hsb_sib, hpd1, hpd2, by simp [LevelMem.setF, hpL2],
          by simp [LevelMem.setF], by simp [LevelMem.setF, hpP2],
          LevelMem.matches_setF_of_notMem (k := 1) (v := m) (by decide)
            (NodeTree.nodup_node_iff.mp hnd_p).1 hmsib2, ?_⟩
        rw [← hu]
        exact joinAscInv_pres
          (fun i hi => by simp only [List.mem_singleton] at hi; exact hi ▸ hpN) hu_mod hp_nc' hci2'
      · obtain ⟨_, _, hsb_sib, hpd1, hpd2, _, hpR2, hpP2, hmsib2, hci2'⟩ := hinv2
        have hnd_p : (NodeTree.node p (.node m tL tR) sib).inorder.Nodup := by
          obtain ⟨pre, suf, heq⟩ := plug_inorder ctx' (.node p (.node m tL tR) sib)
          rw [plug, heq] at hnd_all
          exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
        rw [hu]
        refine ⟨hp1, hp2, hsb_sib, hpd1, hpd2, by simp [LevelMem.setF],
          by simp [LevelMem.setF, hpR2], by simp [LevelMem.setF, hpP2],
          LevelMem.matches_setF_of_notMem (k := 0) (v := m) (by decide)
            (NodeTree.nodup_node_iff.mp hnd_p).2.1 hmsib2, ?_⟩
        rw [← hu]
        exact joinAscInv_pres
          (fun i hi => by simp only [List.mem_singleton] at hi; exact hi ▸ hpN) hu_mod hp_nc' hci2'
    have horig : plugOrigHt (⟨side, p, sib⟩ :: ctx') c.ht = tDeep.ht := by
      rw [plugOrigHt_eq_plug_ht, hplg]
    have hm_bal : (NodeTree.node m tL tR).Balanced := by
      rcases hcfg with ⟨_, _, _, hhT, htL, htR, _⟩ | ⟨_, _, _, hhT, htL, htR, _⟩
      · rw [htL, htR]; exact ⟨hcb, hbB, by omega⟩
      · rw [htL, htR]; exact ⟨hbA, hcb, by omega⟩
    have hm_ht_hi : (NodeTree.node m tL tR).ht ≤ c.ht + 1 := by
      rcases hcfg with ⟨_, _, _, hhT, htL, htR, _⟩ | ⟨_, _, _, hhT, htL, htR, _⟩ <;>
        (rw [htL, htR]; simp only [NodeTree.ht]; omega)
    have htD_ht : tDeep.ht ≤ 3 * n + 1 := by
      rcases hcfg with ⟨_, _, _, _, _, _, htD, _⟩ | ⟨_, _, _, _, _, _, htD, _⟩ <;>
        (rw [htD]; omega)
    have hasc := joinAscLoop_spec (w := w) hn hwords (⟨side, p, sib⟩ :: ctx') (3 * n + 1)
      (.node m tL tR) c.ht p s₃ (by omega)
      (hfr2 ▸ hfr) hnil3 hown3 hm_bal
      (by rcases hcfg with ⟨_, _, _, _, htL, _, _⟩ | ⟨_, _, _, _, _, htR, _⟩
          · rw [htL]; simp only [NodeTree.ht]; omega
          · rw [htR]; simp only [NodeTree.ht]; omega) hm_ht_hi hnd_all
      (by rcases hcfg with ⟨_, _, _, _, _, _, htD, _⟩ | ⟨_, _, _, _, _, _, htD, _⟩ <;>
            (rw [htD] at horig; omega))
      (by rw [vertCount_eq_filter_inorder, hin_all, ← vertCount_eq_filter_inorder]
          simp only [NodeTree.vertCount]; split_ifs <;> omega)
      hm_m3 hinv3
    dsimp only [ctxParent] at hasc
    refine ProgSpec.weaken (C₁ := 97 * (⟨side, p, sib⟩ :: ctx').length + 0)
      (by omega) (fun _ _ h => h) ?_
    refine ProgSpec.bind hasc ?_
    rintro asc s₄ ⟨_, hws_asc, hfr4, hmod4, t', hb', hin', hrt', hlo', hhi', hm'⟩
    simp only [List.cons_ne_nil, ↓reduceIte] at hrt'
    refine ProgSpec.pure ⟨by rw [← hs2_eq]; exact hws_asc, hfr4.trans hfr2, ?_, t', hb',
      hin'.trans hin_all, hrt',
      by rw [horig] at hlo'
         rcases hcfg with ⟨_, _, _, _, _, _, htD, _⟩ | ⟨_, _, _, _, _, _, htD, _⟩ <;>
           (rw [htD] at hlo'; omega),
      by rw [horig] at hhi'
         rcases hcfg with ⟨_, _, _, _, _, _, htD, _⟩ | ⟨_, _, _, _, _, _, htD, _⟩ <;>
           (rw [htD] at hhi'; omega),
      hm'⟩
    refine (hmod23.trans hmod4).mono fun i hi => ?_
    simp only [List.mem_append, List.mem_cons, S₂, List.mem_filter, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hi
    rcases hi with (rfl | ⟨h2, hne⟩) | h4
    · rw [← hin_all]; exact (mem_plug_inorder_iff _ _ _).mpr (Or.inr (by simp [zipperNodes]))
    · rw [← hin_all]; refine (mem_plug_inorder_iff _ _ _).mpr (Or.inl ?_)
      rcases h2 with rfl | rfl | rfl
      · simp [NodeTree.inorder]
      · simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hne]
      · simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hne]
    · exact hin_all ▸ h4
  by_cases hAbig : tB.ht + 1 < tA.ht
  · simp only [hAbig, ↓reduceIte]
    have hdesc := ProgSpec.of_triple
      (joinDescRLoop_spec (w := w) (hT := tB.ht + 1) hfr hnil tA (3 * n + 1) []
        hhtA hbA hmA trivial (fun _ h => nomatch h) (Or.inl rfl))
    refine ProgSpec.weaken (C₁ := 2 * (tA.ht - (tB.ht + 1)) +
      (17 + (1 + (97 * (tA.ht - (tB.ht + 1)) + 0)))) (by omega) (fun _ _ h => h) ?_
    refine ProgSpec.bind_exact hdesc ?_
    rintro desc s₁ hdesc_eq hs1_eq ⟨rfl, c, ctx, hcb, hcle, hall, hgt_c, hr1, hr2, hlen, hplg, hcm,
      hci⟩
    obtain ⟨hctx_ne, hcge⟩ := hgt_c (Or.inr hAbig)
    cases ctx with
    | nil => exact absurd rfl hctx_ne
    | cons f ctx' =>
      cases f with
      | mk fs p sib =>
        have hfs : fs = .right := hall _ (List.mem_cons_self ..); subst hfs
        simp only [List.length_nil, Nat.zero_add] at hlen
        dsimp only [ctxParent] at hr2 hcm; rw [hr1, hr2]
        refine (hsplice_asc .right 1 (lb + N + p) p (tB.ht + 1) sib c c tB tA ctx' s₁ rfl rfl p 0
          (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hAbig⟩)
          hcb hcle hcge hall hlen hplg hcm hci).weaken le_rfl ?_
        rintro asc s₄ ⟨hws_asc, hfr4, hmod4, t', hb', hin', hrt', hlo', hhi', hm'⟩
        have hjp_safe : JoinPAscSafe w d6 s₁ := by
          dsimp only [JoinPAscSafe]
          simp only [hd0, hd1, hd2, hd3, hd4, hd5, hAht, hBht, hAbig, ↓reduceIte]
          have h1 : ∀ (d1 : ℕ × ℕ × ℕ) (sA : Memory.State), d1 = desc → sA = s₁ →
              whileSafe (fun _ st => 0 < st.1) joinAscStepP JoinAscSafe w ![lb, N, n] (3 * n + 1)
                (d1.2.1, d1.2.1)
                ⟨Function.update ((Memory.spec 0).clientState sA
                    (joinLinkBlockP ![lb, N, n, d1.1, m, tB.root, d1.2.1])).mem
                    (lb + N + d1.2.1) m,
                 ((Memory.spec 0).clientState sA
                    (joinLinkBlockP ![lb, N, n, d1.1, m, tB.root, d1.2.1])).frontier⟩ := by
            rintro _ _ rfl rfl; rw [hr1, hr2]; exact hws_asc
          exact h1 _ _ (by convert hdesc_eq.symm) (by convert hs1_eq.symm)
        exact ⟨hjp_safe, hfr4, hmod4, t', hb', hin', hrt', hlo', hhi', hm'⟩
  · simp only [hAbig, ↓reduceIte]
    by_cases hBbig : tA.ht + 1 < tB.ht
    · simp only [hBbig, ↓reduceIte]
      have hdesc := ProgSpec.of_triple
        (joinDescLLoop_spec (w := w) (hT := tA.ht + 1) hfr hnil tB (3 * n + 1) []
          hhtB hbB hmB trivial (fun _ h => nomatch h) (Or.inl rfl))
      refine ProgSpec.weaken (C₁ := 2 * (tB.ht - (tA.ht + 1)) +
        (17 + (1 + (97 * (tB.ht - (tA.ht + 1)) + 0)))) (by omega) (fun _ _ h => h) ?_
      refine ProgSpec.bind_exact hdesc ?_
      rintro desc s₁ hdesc_eq hs1_eq ⟨rfl, c, ctx, hcb, hcle, hall, hgt_c, hr1, hr2, hlen, hplg,
        hcm, hci⟩
      obtain ⟨hctx_ne, hcge⟩ := hgt_c (Or.inr hBbig)
      cases ctx with
      | nil => exact absurd rfl hctx_ne
      | cons f ctx' =>
        cases f with
        | mk fs p sib =>
          have hfs : fs = .left := hall _ (List.mem_cons_self ..); subst hfs
          simp only [List.length_nil, Nat.zero_add] at hlen
          dsimp only [ctxParent] at hr2 hcm; rw [hr1, hr2]
          refine (hsplice_asc .left 0 (lb + p) p (tA.ht + 1) sib c tA c tB ctx' s₁ rfl rfl 0 p
            (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hBbig⟩)
            hcb hcle hcge hall hlen hplg hcm hci).weaken le_rfl ?_
          rintro asc s₄ ⟨hws_asc, hfr4, hmod4, t', hb', hin', hrt', hlo', hhi', hm'⟩
          have hjp_safe : JoinPAscSafe w d6 s₁ := by
            dsimp only [JoinPAscSafe]
            simp only [hd0, hd1, hd2, hd3, hd4, hd5, hAht, hBht, hAbig, hBbig, ↓reduceIte]
            have h1 : ∀ (d1 : ℕ × ℕ × ℕ) (sA : Memory.State), d1 = desc → sA = s₁ →
                whileSafe (fun _ st => 0 < st.1) joinAscStepP JoinAscSafe w ![lb, N, n] (3 * n + 1)
                  (d1.2.1, d1.2.1)
                  ⟨Function.update ((Memory.spec 0).clientState sA
                      (joinLinkBlockP ![lb, N, n, tA.root, m, d1.1, d1.2.1])).mem
                      (lb + d1.2.1) m,
                   ((Memory.spec 0).clientState sA
                      (joinLinkBlockP ![lb, N, n, tA.root, m, d1.1, d1.2.1])).frontier⟩ := by
              rintro _ _ rfl rfl; rw [hr1, hr2]; exact hws_asc
            exact h1 _ _ (by convert hdesc_eq.symm) (by convert hs1_eq.symm)
          exact ⟨hjp_safe, hfr4, hmod4, t', hb', hin', hrt', hlo', hhi', hm'⟩
    · simp only [hBbig, ↓reduceIte]
      have hlink := joinLinkBlock_spec (w := w) (m := m) (par := 0) (parL := 0) (parR := 0)
        hn hfr hwords hnil hown hm1 hm2 (Nat.zero_le _) hnd hmA hmB (by omega) (by omega) (by omega)
      refine ProgSpec.weaken (C₁ := 17 + 0) (by omega) (fun _ _ h => h) ?_
      refine ProgSpec.bind hlink ?_
      rintro _ s₁ ⟨hfr1, hmod1, hm1'⟩
      have hjp_safe : JoinPAscSafe w d6 s := by
        dsimp only [JoinPAscSafe]
        simp only [hd0, hd1, hd3, hd5, hAht, hBht, hAbig, hBbig, ↓reduceIte]
      refine ProgSpec.pure ⟨hjp_safe, hfr1, hmod1.mono fun i hi => ?_, .node m tA tB,
        ⟨hbA, hbB, by omega⟩, rfl, rfl, by simp [NodeTree.ht], by simp [NodeTree.ht], hm1'⟩
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hi
      rcases hi.1 with rfl | rfl | rfl
      · simp [NodeTree.inorder]
      · cases tA with | nil => exact absurd rfl hi.2 | node _ _ _ => simp [NodeTree.root,
        NodeTree.inorder]
      · cases tB with | nil => exact absurd rfl hi.2 | node _ _ _ => simp [NodeTree.root,
        NodeTree.inorder]

/-- Canonical `Memory.Triple` specification of `joinP`: joins balanced trees `tA` and `tB` around
`m` in `≤ 105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))` memory operations. -/
theorem joinP_spec {w base n ℓ m : ℕ} {tA tB : NodeTree} {s : Memory.State}
    (hn : 0 < n) (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n)
    (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hhtA : tA.ht ≤ 3 * n + 1) (hhtB : tB.ht ≤ 3 * n + 1)
    (hsz : tA.vertCount n + tB.vertCount n + 3 ≤ 4 * n + 32) :
    Memory.Triple w s (joinP ![levelBase base n ℓ, nodeCount n, n, tA.root, m, tB.root])
      (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))) fun res s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 :=
  (joinP_spec_full hn hfr hwords hnil hown hm1 hm2 hbA hbB hnd hmA hmB hhtA hhtB hsz).mono
    le_rfl (fun _ _ h => h.2)

/-- Extract `JoinAscInv` from a balanced matching tree along any zipper decomposition. -/
private theorem balanced_matches_to_joinAscInv {n : ℕ} {M : LevelMem n} :
    ∀ (ctx : List ZipperFrame) (sub : NodeTree),
      (plug ctx sub).Balanced → (plug ctx sub).Matches n M 0 →
      sub.Balanced ∧ sub.Matches n M (ctxParent ctx) ∧ JoinAscInv n M ctx sub.root sub.ht
  | [], sub, hb, hm => ⟨hb, hm, trivial⟩
  | ⟨.left, id, sib⟩ :: ctx, sub, hb, hm => by
    obtain ⟨hb', hm', hinv'⟩ := balanced_matches_to_joinAscInv ctx (.node id sub sib) hb hm
    obtain ⟨hbl, hbr, hbd⟩ := hb'
    obtain ⟨h1, h2, hL, hR, hP, _, _, _, hml, hmr⟩ := hm'
    exact ⟨hbl, hml, h1, h2, hbr, by omega, by omega, hL, hR, hP, hmr,
      by simpa only [NodeTree.root, NodeTree.ht] using hinv'⟩
  | ⟨.right, id, sib⟩ :: ctx, sub, hb, hm => by
    obtain ⟨hb', hm', hinv'⟩ := balanced_matches_to_joinAscInv ctx (.node id sib sub) hb hm
    obtain ⟨hbl, hbr, hbd⟩ := hb'
    obtain ⟨h1, h2, hL, hR, hP, _, _, _, hml, hmr⟩ := hm'
    exact ⟨hbr, hmr, h1, h2, hbl, by omega, by omega, hL, hR, hP, hml,
      by simpa only [NodeTree.root, NodeTree.ht, Nat.max_comm] using hinv'⟩

/-- Semantic precondition of `joinP`, directly matching `joinP_spec`. -/
@[expose] def JoinSafe (w : ℕ) (d : Fin 6 → ℕ) (s : Memory.State) : Prop :=
  ∃ (base n ℓ : ℕ) (tA tB : NodeTree),
    0 < n ∧ Fits w (4 * n + 32) ∧
    d = ![levelBase base n ℓ, nodeCount n, n, tA.root, d 4, tB.root] ∧
    levelBase base n ℓ + levelStride n ≤ s.frontier ∧
    (LevelMem.ofMem n base ℓ s.mem).NilZero ∧
    (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) ∧
    1 ≤ d 4 ∧ d 4 ≤ 3 * n ∧
    tA.Balanced ∧ tB.Balanced ∧
    tA.ht ≤ 3 * n + 1 ∧ tB.ht ≤ 3 * n + 1 ∧
    (NodeTree.node (d 4) tA tB).inorder.Nodup ∧
    tA.vertCount n + tB.vertCount n + 3 ≤ 4 * n + 32 ∧
    tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0 ∧
    tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0

/-- Realization safety precondition for `splitAtStepP`. -/
@[expose] def SplitStepSafe (w : ℕ) (d : (Fin 3 → ℕ) × (ℕ × ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (env, (sL, sR, cur, p)) := d
  Fits w 32 ∧
  let lb := env 0; let N := env 1; let n := env 2
  let pL := s.mem (lb + p); let pR := s.mem (lb + N + p)
  let s1 : Memory.State := ⟨Function.update (Function.update (Function.update s.mem
    (lb + p) 0) (lb + N + p) 0) (lb + 2 * N + p) 0, s.frontier⟩
  if cur = pR then
    JoinSafe w ![lb, N, n, pL, p, sL]
      ((Memory.spec 0).clientState s1 (if 0 <
        pL then Memory.write (lb + 2 * N + pL) 0 else pure ()))
  else
    JoinSafe w ![lb, N, n, sR, p, pR]
      ((Memory.spec 0).clientState s1 (if 0 <
        pR then Memory.write (lb + 2 * N + pR) 0 else pure ()))

/-- Bottom-up split loop of `splitAtP`: ascends `ctx` joining siblings into `(tL, tR)` with
telescoping cost `≤ 220 * ctx.length + 105 * (H - tL.ht) + 105 * (H - tR.ht)` where
`H = (plug ctx orig).ht`. -/
private theorem splitAtLoop_spec {w base n ℓ : ℕ} (hn : 0 < n) (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel : ℕ) (tL tR orig : NodeTree) (xMid : ℕ) (s : Memory.State),
      ctx.length ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      1 ≤ xMid → orig ≠ .nil →
      tL.Balanced → tR.Balanced →
      tL.ht ≤ orig.ht → tR.ht ≤ orig.ht →
      (plug ctx orig).ht ≤ 3 * n + 1 →
      (plug ctx orig).inorder.Nodup →
      tL.inorder ++ [xMid] ++ tR.inorder = orig.inorder →
      (plug ctx orig).vertCount n + 3 ≤ 4 * n + 32 →
      tL.Matches n (LevelMem.ofMem n base ℓ s.mem) 0 →
      tR.Matches n (LevelMem.ofMem n base ℓ s.mem) 0 →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx orig.root orig.ht →
      let H := (plug ctx orig).ht
      ProgSpec w (boundedWhile (fun _ st => 0 < st.2.2.2) splitAtStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel (tL.root, tR.root, orig.root, ctxParent ctx)) s
        (220 * ctx.length + 105 * (H - tL.ht) + 105 * (H - tR.ht)) fun res s' =>
          whileSafe (fun _ st => 0 < st.2.2.2) splitAtStepP SplitStepSafe w
            ![levelBase base n ℓ, nodeCount n, n] fuel (tL.root, tR.root, orig.root,
              ctxParent ctx) s ∧
          s'.frontier = s.frontier ∧
          OnlyModNodes base n ℓ (plug ctx orig).inorder s.mem s'.mem ∧
          ∃ Lf Rf : NodeTree,
            Lf.Balanced ∧ Rf.Balanced ∧ Lf.root = res.1 ∧ Rf.root = res.2.1 ∧
            Lf.ht ≤ H ∧ Rf.ht ≤ H ∧
            Lf.inorder ++ [xMid] ++ Rf.inorder = (plug ctx orig).inorder ∧
            Lf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 ∧
            Rf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel tL tR orig xMid s _ _ _ _ _ _ hbL hbR hLle hRle _ _ hin _ hmL hmR _
    have hbw : boundedWhile (fun (_ : Fin 3 → ℕ) (st : ℕ × ℕ × ℕ × ℕ) => 0 < st.2.2.2) splitAtStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel (tL.root, tR.root, orig.root, 0) =
        pure (tL.root, tR.root, orig.root, 0) := by
      cases fuel with
      | zero => rfl
      | succ k => exact boundedWhile_of_not _ _ _ (k + 1) _ (by simp)
    have hws0 : whileSafe (fun _ st => 0 < st.2.2.2) splitAtStepP SplitStepSafe w
        ![levelBase base n ℓ, nodeCount n, n] fuel (tL.root, tR.root, orig.root, 0) s := by
      cases fuel <;> simp [whileSafe]
    dsimp only [ctxParent]; rw [hbw]
    exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
      (ProgSpec.pure ⟨hws0, rfl, OnlyModNodes.refl s.mem, tL, tR, hbL, hbR, rfl, rfl,
        hLle, hRle, hin, hmL, hmR⟩)
  | cons f ctx' ih =>
    intro fuel tL tR orig xMid s hle hfr hnil hown hxMid1 horig_ne hbL hbR hLle hRle hH hnd hin hsz
      hmL hmR hinv
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      have hlt : ∀ {t : Memory.State}, levelBase base n ℓ + levelStride n ≤ t.frontier →
          ∀ k < 7, ∀ i < nodeCount n, levelBase base n ℓ + k * nodeCount n + i < t.frontier :=
        fun ht k hk i hi => by have := field_addr_lt_levelStride hk hi; omega
      have hfit0 : Fits w 0 := hwords.of_le (Nat.zero_le _)
      let lb := levelBase base n ℓ
      let N := nodeCount n
      let d3 : Fin 3 → ℕ := ![lb, N, n]
      have hd0 : d3 0 = lb := rfl; have hd1 : d3 1 = N := rfl; have hd2 : d3 2 = n := rfl
      cases f with
      | mk side p sib =>
        have hp1 : 1 ≤ p := by cases side <;> exact hinv.1
        have hp2 : p ≤ 3 * n := by cases side <;> exact hinv.2.1
        have hsb_sib : sib.Balanced := by cases side <;> exact hinv.2.2.1
        have hpd1 : orig.ht ≤ sib.ht + 1 := by cases side <;> exact hinv.2.2.2.1
        have hpd2 : sib.ht ≤ orig.ht + 1 := by cases side <;> exact hinv.2.2.2.2.1
        have hpP : (LevelMem.ofMem n base ℓ s.mem).parent p = ctxParent ctx' := by
          cases side <;> exact hinv.2.2.2.2.2.2.2.1
        have hmsib : sib.Matches n (LevelMem.ofMem n base ℓ s.mem) p := by
          cases side <;> exact hinv.2.2.2.2.2.2.2.2.1
        have hpN : p < nodeCount n := by unfold nodeCount; omega
        have hsibN := hmsib.root_lt_nodeCount
        have hpos : 0 < p := by omega
        have hbw : boundedWhile (fun (_ : Fin 3 → ℕ) (st : ℕ × ℕ × ℕ × ℕ) => 0 < st.2.2.2)
            splitAtStepP d3 (fuel' + 1) (tL.root, tR.root, orig.root, p) =
            (splitAtStepP (d3, (tL.root, tR.root, orig.root, p)) >>=
              boundedWhile (fun _ st => 0 < st.2.2.2) splitAtStepP d3 fuel') := by
          simp [boundedWhile, hpos, ← PFunctor.FreeM.bind_eq_bind]
        dsimp only [ctxParent]
        change ProgSpec w (boundedWhile _ splitAtStepP d3 (fuel' + 1) _) s _ _
        rw [hbw]
        have hgp' : s.mem (lb + 2 * N + p) = ctxParent ctx' := by
          simpa only [LevelMem.ofMem, hpN, ↓reduceIte] using hpP
        set s₁ : Memory.State := ⟨Function.update (Function.update (Function.update s.mem
          (lb + p) 0) (lb + N + p) 0) (lb + 2 * N + p) 0, s.frontier⟩
        have hM1 : LevelMem.ofMem n base ℓ s₁.mem =
            (((LevelMem.ofMem n base ℓ s.mem).setF 0 p 0).setF 1 p 0).setF 2 p 0 := by
          have h0 := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 0) (i := p)
            (v := 0) (mem := s.mem) (by decide) hpN
          simp only [Nat.zero_mul, Nat.add_zero] at h0
          have h1 := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 1) (i := p)
            (v := 0) (mem := Function.update s.mem (lb + p) 0) (by decide) hpN
          simp only [Nat.one_mul] at h1
          exact (LevelMem.ofMem_update_field (by decide) hpN).trans (by rw [h1, h0])
        have hmod1 : OnlyModNodes base n ℓ [p] s.mem s₁.mem := onlyModNodes_write3
        have hSp : ∀ i ∈ [p], i < nodeCount n := fun i hi => by
          simp only [List.mem_singleton] at hi; exact hi ▸ hpN
        have hdisj := disjoint_sub_zipperNodes hnd
        have hp_norig : p ∉ orig.inorder := fun h => hdisj p h (by simp [zipperNodes])
        have hp_nL : p ∉ tL.inorder := fun h => hp_norig (by rw [← hin]; simp [h])
        have hp_nR : p ∉ tR.inorder := fun h => hp_norig (by rw [← hin]; simp [h])
        have hnil1 := hmod1.preserves_nilZero hSp (by simp; omega) hnil
        have hown1 : ∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3 := by
          rw [hmod1.preserves_ownMask hSp]; exact hown
        have hmL1 := hmod1.preserves_tree hSp (fun i hi h => by
          simp only [List.mem_singleton] at h; exact hp_nL (h ▸ hi)) hmL
        have hmR1 := hmod1.preserves_tree hSp (fun i hi h => by
          simp only [List.mem_singleton] at h; exact hp_nR (h ▸ hi)) hmR
        let pTree : NodeTree :=
          match side with | .right => .node p sib orig | .left => .node p orig sib
        have hnd_p : pTree.inorder.Nodup := by
          obtain ⟨pre, suf, heq⟩ := plug_inorder ctx' pTree
          have hnd' : (plug ctx' pTree).inorder.Nodup := by cases side <;> exact hnd
          rw [heq] at hnd'; exact (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.1
        have hp_nsib : p ∉ sib.inorder := by
          cases side with
          | right => exact (NodeTree.nodup_node_iff.mp hnd_p).1
          | left => exact (NodeTree.nodup_node_iff.mp hnd_p).2.1
        have hnd_orig : orig.inorder.Nodup := by
          cases side with
          | right => exact (NodeTree.nodup_node_iff.mp hnd_p).2.2.2.1
          | left => exact (NodeTree.nodup_node_iff.mp hnd_p).2.2.1
        have hnd_sib : sib.inorder.Nodup := by
          cases side with
          | right => exact (NodeTree.nodup_node_iff.mp hnd_p).2.2.1
          | left => exact (NodeTree.nodup_node_iff.mp hnd_p).2.2.2.1
        have hdisj_so : ∀ i, i ∈ sib.inorder → i ∈ orig.inorder → False := fun i hs ho => by
          cases side with
          | right => exact (NodeTree.nodup_node_iff.mp hnd_p).2.2.2.2 i hs ho
          | left => exact (NodeTree.nodup_node_iff.mp hnd_p).2.2.2.2 i ho hs
        have hmsib1 := hmod1.preserves_tree hSp (fun i hi h => by
          simp only [List.mem_singleton] at h; exact hp_nsib (h ▸ hi)) hmsib
        have hH' : (plug ctx' pTree).ht ≤ 3 * n + 1 := by cases side <;> exact hH
        have hH_ge : pTree.ht ≤ (plug ctx' pTree).ht := by
          have := length_add_ht_le_plug_ht ctx' pTree; omega
        have hsib_ht : sib.ht ≤ 3 * n + 1 := by
          cases side <;> simp only [pTree, NodeTree.ht, plug] at hH_ge hH <;> omega
        have hvc_p : pTree.vertCount n ≤ (plug ctx' pTree).vertCount n := by
          rw [vertCount_eq_filter_inorder, vertCount_eq_filter_inorder]
          obtain ⟨pre, suf, heq⟩ := plug_inorder ctx' pTree
          rw [heq]; simp only [List.filter_append, List.length_append]; omega
        have hclr_sib : ProgSpec w (if 0 < sib.root then Memory.write (lb + 2 * N + sib.root) 0
            else pure ()) s₁ 1 fun _ s₂ =>
            s₂.frontier = s.frontier ∧
            OnlyModNodes base n ℓ (p :: [sib.root].filter (· ≠ 0)) s.mem s₂.mem ∧
            (LevelMem.ofMem n base ℓ s₂.mem).NilZero ∧
            (∀ i, (LevelMem.ofMem n base ℓ s₂.mem).ownMask i ≤ 3) ∧
            sib.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 ∧
            tL.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 ∧
            tR.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 := by
          refine (setRootParent_spec (s := s₁) (S := [sib.root].filter (· ≠ 0)) hfr hfit0 hnd_sib
            hmsib1 (fun h => by simp [h])).weaken le_rfl ?_
          rintro _ s₂ ⟨hfr2, hmodu, hM2, hmsib2⟩
          have hS_sub : ∀ i ∈ [sib.root].filter (· ≠ 0), i < nodeCount n := fun i hi => by
            simp only [List.mem_filter, List.mem_singleton] at hi; exact hi.1 ▸ hsibN
          have hpres_t : ∀ (u : NodeTree), (∀ i ∈ u.inorder, i ∈ orig.inorder) →
              u.Matches n (LevelMem.ofMem n base ℓ s₁.mem) 0 →
              u.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 := fun u hu hmu => by
            rw [hM2]; by_cases h0 : sib.root = 0
            · simp only [h0, ↓reduceIte]; exact hmu
            · simp only [h0, ↓reduceIte]
              exact LevelMem.matches_setF_of_notMem (k := 2) (v := 0) (by decide)
                (fun h => hdisj_so _ (root_mem_inorder_of_ne_zero h0) (hu _ h)) hmu
          refine ⟨hfr2, (hmod1.trans hmodu).mono (by simp),
            hmodu.preserves_nilZero hS_sub (by simp) hnil1,
            by rw [hmodu.preserves_ownMask hS_sub]; exact hown1, hmsib2,
            hpres_t tL (fun _ h => by rw [← hin]; simp [h]) hmL1,
            hpres_t tR (fun _ h => by rw [← hin]; simp [h]) hmR1⟩
        have horig_le_p : orig.ht ≤ pTree.ht := by
          cases side <;> (simp only [pTree, NodeTree.ht]; omega)
        have hstep_pre {C : ℕ} {P : ℕ × ℕ × ℕ × ℕ → Memory.State → Prop} {pL pR : ℕ}
            (hpL' : s.mem (lb + p) = pL) (hpR' : s.mem (lb + N + p) = pR)
            (hcont : ProgSpec w (if orig.root = pR then do
                let _ ← (if 0 < pL then Memory.write (lb + 2 * N + pL) 0 else pure ())
                let l' ← joinP ![lb, N, n, pL, p, tL.root]
                pure (l', tR.root, p, ctxParent ctx')
              else do
                let _ ← (if 0 < pR then Memory.write (lb + 2 * N + pR) 0 else pure ())
                let r' ← joinP ![lb, N, n, tR.root, p, pR]
                pure (tL.root, r', p, ctxParent ctx')) s₁ C P) :
            ProgSpec w (splitAtStepP (d3, (tL.root, tR.root, orig.root, p))) s (6 + C) P := by
          dsimp only [splitAtStepP]; simp only [hd0, hd1, hd2]
          refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + C)))))) (by omega)
            (fun _ _ h => h) ?_
          refine ProgSpec.read_bind (hlt hfr 2 (by decide) p hpN) ?_; rw [hgp']
          refine ProgSpec.read_bind
            (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt hfr 0 (by decide) p hpN) ?_
          rw [hpL']
          refine ProgSpec.read_bind
            (by simpa only [Nat.one_mul] using hlt hfr 1 (by decide) p hpN) ?_; rw [hpR']
          refine ProgSpec.write_bind
            (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt hfr 0 (by decide) p hpN)
            hfit0 ?_
          refine ProgSpec.write_bind
            (by simpa only [Nat.one_mul] using hlt hfr 1 (by decide) p hpN) hfit0 ?_
          refine ProgSpec.write_bind (hlt hfr 2 (by decide) p hpN) hfit0 ?_
          exact hcont
        have hstep_to_ih : ∀ (aTree bTree otherTree : NodeTree)
            (hinv' : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' p pTree.ht)
            (hjoin_in_p : ∀ i ∈ (NodeTree.node p aTree bTree).inorder, i ∈ pTree.inorder)
            (hdisj_other : ∀ i ∈ otherTree.inorder, i ∉ (NodeTree.node p aTree bTree).inorder)
            (hin_new : ∀ J' : NodeTree, J'.inorder = (NodeTree.node p aTree bTree).inorder →
              (if side = .right then J'.inorder else tL.inorder) ++ [xMid] ++
              (if side = .right then tR.inorder else J'.inorder) = pTree.inorder)
            (hm_other : otherTree.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
            (hother_eq : otherTree = if side = .right then tR else tL)
            (hjoin_ht : (if side = .right then tL.ht else tR.ht) ≤ pTree.ht)
            (hstep : ProgSpec w (splitAtStepP (d3, (tL.root, tR.root, orig.root, p))) s
              (7 + 105 * (1 + (aTree.ht - bTree.ht) + (bTree.ht - aTree.ht))) fun q s₃ =>
                SplitStepSafe w (d3, (tL.root, tR.root, orig.root, p)) s ∧
                s₃.frontier = s.frontier ∧
                OnlyModNodes base n ℓ (NodeTree.node p aTree bTree).inorder s.mem s₃.mem ∧
                ∃ J' : NodeTree,
                  J'.Balanced ∧ J'.inorder = (NodeTree.node p aTree bTree).inorder ∧
                  q = ((if side = .right then J'.root else tL.root),
                       (if side = .right then tR.root else J'.root), p, ctxParent ctx') ∧
                  max aTree.ht bTree.ht ≤ J'.ht ∧ J'.ht ≤ max aTree.ht bTree.ht + 1 ∧
                  J'.Matches n (LevelMem.ofMem n base ℓ s₃.mem) 0)
            (hcost_side : 7 + 105 * (1 + (aTree.ht - bTree.ht) + (bTree.ht - aTree.ht)) +
              (220 * ctx'.length +
                105 * ((plug ctx' pTree).ht -
                  (if side = .right then max aTree.ht bTree.ht else tL.ht)) +
                105 * ((plug ctx' pTree).ht -
                  (if side = .right then tR.ht else max aTree.ht bTree.ht))) ≤
              220 * (ctx'.length + 1) + 105 * ((plug ctx' pTree).ht - tL.ht) +
                105 * ((plug ctx' pTree).ht - tR.ht))
            (hab_ht : max aTree.ht bTree.ht + 1 ≤ pTree.ht),
            ProgSpec w (splitAtStepP (d3, (tL.root, tR.root, orig.root, p)) >>=
                boundedWhile (fun _ st => 0 < st.2.2.2) splitAtStepP d3 fuel') s
              (220 * (⟨side, p, sib⟩ :: ctx').length +
                105 * ((plug (⟨side, p, sib⟩ :: ctx') orig).ht - tL.ht) +
                105 * ((plug (⟨side, p, sib⟩ :: ctx') orig).ht - tR.ht))
              fun res s' =>
                whileSafe (fun _ st => 0 < st.2.2.2) splitAtStepP SplitStepSafe w d3 (fuel' + 1)
                  (tL.root, tR.root, orig.root, p) s ∧
                s'.frontier = s.frontier ∧
                OnlyModNodes base n ℓ (plug (⟨side, p, sib⟩ :: ctx') orig).inorder s.mem s'.mem ∧
                ∃ Lf Rf : NodeTree,
                  Lf.Balanced ∧ Rf.Balanced ∧ Lf.root = res.1 ∧ Rf.root = res.2.1 ∧
                  Lf.ht ≤ (plug (⟨side, p, sib⟩ :: ctx') orig).ht ∧
                  Rf.ht ≤ (plug (⟨side, p, sib⟩ :: ctx') orig).ht ∧
                  Lf.inorder ++ [xMid] ++ Rf.inorder =
                    (plug (⟨side, p, sib⟩ :: ctx') orig).inorder ∧
                  Lf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 ∧
                  Rf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
          intro aTree bTree otherTree hinv' hjoin_in_p hdisj_other hin_new hm_other hother_eq
            hjoin_ht hstep hcost_side hab_ht
          refine ProgSpec.bind_dep_exact hstep ?_
          rintro q s₃ hq_eq hs3_eq ⟨hsss, hfr3, hmod3, J', hbJ', hinJ', hq, hloJ', hhiJ', hmJ'⟩
          rw [hq]
          have hS3_sub : ∀ i ∈ (NodeTree.node p aTree bTree).inorder, i < nodeCount n :=
            fun i hi => by
              have := (hmJ'.mem_bounds (hinJ'.symm ▸ hi)).2; unfold nodeCount; omega
          have h0_nS3 : 0 ∉ (NodeTree.node p aTree bTree).inorder := fun h => by
            have := (hmJ'.mem_bounds (hinJ'.symm ▸ h)).1; omega
          have hnil3 := hmod3.preserves_nilZero hS3_sub h0_nS3 hnil
          have hown3 : ∀ i, (LevelMem.ofMem n base ℓ s₃.mem).ownMask i ≤ 3 := by
            rw [hmod3.preserves_ownMask hS3_sub]; exact hown
          have hmOther3 := hmod3.preserves_tree hS3_sub hdisj_other hm_other
          have hdisj_ctx : ∀ i ∈ zipperNodes ctx', i ∉ (NodeTree.node p aTree bTree).inorder :=
            fun i hi h3 =>
              disjoint_sub_zipperNodes (ctx := ctx') (sub := pTree)
                (by cases side <;> exact hnd) i (hjoin_in_p i h3) hi
          have hinv3 := joinAscInv_pres hS3_sub hmod3 hdisj_ctx hinv'
          have hplug_eq : plug (⟨side, p, sib⟩ :: ctx') orig = plug ctx' pTree := by
            cases side <;> rfl
          let L' : NodeTree := if side = .right then J' else tL
          let R' : NodeTree := if side = .right then tR else J'
          have hih := ih fuel' L' R' pTree xMid s₃ (by simp at hle; omega)
            (hfr3 ▸ hfr) hnil3 hown3 hxMid1 (by cases side <;> simp [pTree])
            (by cases side <;> simp only [L', ↓reduceIte]
                · exact hbL
                · exact hbJ')
            (by cases side <;> simp only [R', ↓reduceIte]
                · exact hbJ'
                · exact hbR)
            (by cases side <;> simp only [L', reduceCtorEq, ↓reduceIte] <;> omega)
            (by cases side <;> simp only [R', reduceCtorEq, ↓reduceIte] <;> omega)
            (hplug_eq ▸ hH) (hplug_eq ▸ hnd)
            (by cases side <;> simpa only [L', R', reduceCtorEq, ↓reduceIte] using hin_new J' hinJ')
            (hplug_eq ▸ hsz)
            (by cases side <;> simp only [L', reduceCtorEq, ↓reduceIte] at hother_eq ⊢
                · exact hother_eq ▸ hmOther3
                · exact hmJ')
            (by cases side <;> simp only [R', reduceCtorEq, ↓reduceIte] at hother_eq ⊢
                · exact hmJ'
                · exact hother_eq ▸ hmOther3)
            (by simpa only [show pTree.root = p by cases side <;> rfl] using hinv3)
          have hcost_final : 7 + 105 * (1 + (aTree.ht - bTree.ht) + (bTree.ht - aTree.ht)) +
              (220 * ctx'.length + 105 * ((plug ctx' pTree).ht - L'.ht) +
                105 * ((plug ctx' pTree).ht - R'.ht)) ≤
              220 * (⟨side, p, sib⟩ :: ctx').length +
                105 * ((plug (⟨side, p, sib⟩ :: ctx') orig).ht - tL.ht) +
                105 * ((plug (⟨side, p, sib⟩ :: ctx') orig).ht - tR.ht) := by
            rw [hplug_eq]; simp only [List.length_cons]
            cases side <;> simp only [L', R', reduceCtorEq, ↓reduceIte] at hcost_side ⊢ <;> omega
          refine ⟨_, hcost_final, ?_⟩
          have hpTree_rt : pTree.root = p := by cases side <;> rfl
          refine (show ProgSpec w (boundedWhile (fun _ st => 0 < st.2.2.2) splitAtStepP d3 fuel'
              ((if side = .right then J'.root else tL.root),
               (if side = .right then tR.root else J'.root), p, ctxParent ctx')) s₃
              (220 * ctx'.length + 105 * ((plug ctx' pTree).ht - L'.ht) +
                105 * ((plug ctx' pTree).ht - R'.ht))
              (fun res s' =>
                whileSafe (fun _ st => 0 < st.2.2.2) splitAtStepP SplitStepSafe w d3 fuel'
                  ((if side = .right then J'.root else tL.root),
                   (if side = .right then tR.root else J'.root), p, ctxParent ctx') s₃ ∧
                s'.frontier = s₃.frontier ∧
                OnlyModNodes base n ℓ (plug ctx' pTree).inorder s₃.mem s'.mem ∧
                ∃ Lf Rf : NodeTree,
                  Lf.Balanced ∧ Rf.Balanced ∧ Lf.root = res.1 ∧ Rf.root = res.2.1 ∧
                  Lf.ht ≤ (plug ctx' pTree).ht ∧ Rf.ht ≤ (plug ctx' pTree).ht ∧
                  Lf.inorder ++ [xMid] ++ Rf.inorder = (plug ctx' pTree).inorder ∧
                  Lf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 ∧
                  Rf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0) by
            cases side <;>
              simpa only [L', R', hpTree_rt, reduceCtorEq, ↓reduceIte] using hih).weaken
            le_rfl ?_
          rintro res s₄ ⟨hws4, hfr4, hmod4, Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf, hin4,
            hmLf, hmRf⟩
          have hws_now : whileSafe (fun _ st => 0 < st.2.2.2) splitAtStepP SplitStepSafe w d3
              (fuel' + 1) (tL.root, tR.root, orig.root, p) s := by
            simp only [whileSafe, hpos, ↓reduceIte]
            refine ⟨hsss, ?_⟩
            rw [← hq_eq, ← hs3_eq, hq]; exact hws4
          rw [hplug_eq]
          refine ⟨hws_now, hfr4.trans hfr3, ?_, Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf,
            hin4, hmLf, hmRf⟩
          exact (hmod3.trans hmod4).mono fun i hi => by
            simp only [List.mem_append] at hi
            rcases hi with h3 | h4
            · exact (mem_plug_inorder_iff ctx' pTree i).mpr (Or.inl (hjoin_in_p i h3))
            · exact h4
        have hjoin_after_clr : ∀ (aT bT : NodeTree)
            (hba : aT.Balanced) (hbb : bT.Balanced)
            (hha : aT.ht ≤ 3 * n + 1) (hhb : bT.ht ≤ 3 * n + 1)
            (hndJ : (NodeTree.node p aT bT).inorder.Nodup)
            (hvcJ : aT.vertCount n + bT.vertCount n + 3 ≤ 4 * n + 32)
            (hsib_in : sib.root ≠ 0 → sib.root ∈ (NodeTree.node p aT bT).inorder)
            (hm_of : ∀ s₂ : Memory.State, sib.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 →
              tL.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 →
              tR.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 →
              aT.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 ∧
              bT.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0)
            (hsss_of : ∀ s₂ : Memory.State, s₂ = (Memory.spec 0).clientState s₁
                (if 0 < sib.root then Memory.write (lb + 2 * N + sib.root) 0 else pure ()) →
              JoinSafe w ![lb, N, n, aT.root, p, bT.root] s₂ →
              SplitStepSafe w (d3, (tL.root, tR.root, orig.root, p)) s),
            ProgSpec w (do
              let _ ← (if 0 < sib.root then Memory.write (lb + 2 * N + sib.root) 0 else pure ())
              let j' ← joinP ![lb, N, n, aT.root, p, bT.root]
              pure ((if side = .right then j' else tL.root),
                (if side = .right then tR.root else j'), p, ctxParent ctx')) s₁
              (1 + (105 * (1 + (aT.ht - bT.ht) + (bT.ht - aT.ht)) + 0)) fun q s₃ =>
                SplitStepSafe w (d3, (tL.root, tR.root, orig.root, p)) s ∧
                s₃.frontier = s.frontier ∧
                OnlyModNodes base n ℓ (NodeTree.node p aT bT).inorder s.mem s₃.mem ∧
                ∃ J' : NodeTree,
                  J'.Balanced ∧ J'.inorder = (NodeTree.node p aT bT).inorder ∧
                  q = ((if side = .right then J'.root else tL.root),
                       (if side = .right then tR.root else J'.root), p, ctxParent ctx') ∧
                  max aT.ht bT.ht ≤ J'.ht ∧ J'.ht ≤ max aT.ht bT.ht + 1 ∧
                  J'.Matches n (LevelMem.ofMem n base ℓ s₃.mem) 0 := by
          intro aT bT hba hbb hha hhb hndJ hvcJ hsib_in hm_of hsss_of
          refine ProgSpec.bind_exact hclr_sib ?_
          rintro _ s₂ _ hs2_eq ⟨hfr2, hmod2, hnil2, hown2, hmsib2, hmL2, hmR2⟩
          obtain ⟨hma2, hmb2⟩ := hm_of s₂ hmsib2 hmL2 hmR2
          have hsss := hsss_of s₂ hs2_eq ⟨base, n, ℓ, aT, bT, hn, hwords, rfl, hfr2 ▸ hfr,
            hnil2, hown2, hp1, hp2, hba, hbb, hha, hhb, hndJ, hvcJ, hma2, hmb2⟩
          have hj := ProgSpec.of_triple
            (joinP_spec (w := w) hn (hfr2 ▸ hfr) hwords hnil2 hown2 hp1 hp2 hba hbb
              hndJ hma2 hmb2 hha hhb hvcJ)
          refine ProgSpec.bind hj ?_
          rintro j' s₃ ⟨hfr3, hmod3, J', hbJ', hinJ', hrtJ', hloJ', hhiJ', hmJ'⟩
          refine ProgSpec.pure ⟨hsss, hfr3.trans hfr2, ?_, J', hbJ', hinJ',
            by rw [hrtJ'], hloJ', hhiJ', hmJ'⟩
          refine (hmod2.trans hmod3).mono fun i hi => ?_
          simp only [List.mem_append, List.mem_cons, List.mem_filter, List.not_mem_nil, or_false,
            decide_eq_true_eq] at hi
          rcases hi with (rfl | ⟨rfl, hne⟩) | h3
          · simp [NodeTree.inorder]
          · exact hsib_in hne
          · exact h3
        cases side with
        | right =>
          obtain ⟨_, _, _, _, _, hpL, hpR, _, _, hinv'⟩ := hinv
          have hpL' := mem_left_of_ofMem hpN hpL
          have hpR' := mem_right_of_ofMem hpN hpR
          have hnd_L' : (NodeTree.node p sib tL).inorder.Nodup := by
            rw [NodeTree.nodup_node_iff]
            have hnd_L : tL.inorder.Nodup := by
              rw [← hin] at hnd_orig
              exact (List.nodup_append.mp (List.nodup_append.mp hnd_orig).1).1
            exact ⟨hp_nsib, hp_nL, hnd_sib, hnd_L,
              fun i hi hL => hdisj_so i hi (by rw [← hin]; simp [hL])⟩
          have hvc_le : sib.vertCount n + tL.vertCount n + 3 ≤ 4 * n + 32 := by
            have h2 : tL.vertCount n ≤ orig.vertCount n := by
              rw [vertCount_eq_filter_inorder, vertCount_eq_filter_inorder, ← hin]
              simp only [List.filter_append, List.length_append]; omega
            simp only [pTree, NodeTree.vertCount, plug] at hvc_p hsz; split_ifs at hvc_p <;> omega
          have hstep : ProgSpec w (splitAtStepP (d3, (tL.root, tR.root, orig.root, p))) s
              (7 + 105 * (1 + (sib.ht - tL.ht) + (tL.ht - sib.ht))) _ :=
            ProgSpec.weaken (C₁ := 6 + (1 + (105 * (1 + (sib.ht - tL.ht) +
              (tL.ht - sib.ht)) + 0))) (by omega) (fun _ _ h => h) (hstep_pre hpL' hpR' (by
              simp only [↓reduceIte]
              exact hjoin_after_clr sib tL hsb_sib hbL hsib_ht (by omega) hnd_L' hvc_le
                (fun hne => by simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hne])
                (fun _ h1 h2 _ => ⟨h1, h2⟩)
                (fun s₂ hs2 hj => ⟨hwords.of_le (by omega), by
                  dsimp only [SplitStepSafe]
                  simp only [hd0, hd1, hd2, lb, N, hpL', hpR', ↓reduceIte]
                  change JoinSafe w ![lb, N, n, sib.root, p, tL.root]
                    ((Memory.spec 0).clientState s₁ (if 0 < sib.root then
                      Memory.write (lb + 2 * N + sib.root) 0 else pure ()))
                  rw [← hs2]; exact hj⟩)))
          exact hstep_to_ih sib tL tR (by simpa only [pTree, NodeTree.ht, Nat.max_comm] using hinv')
            (fun i h3 => by
              simp only [pTree, NodeTree.inorder, List.mem_append, List.mem_singleton] at h3 ⊢
              rcases h3 with (h1 | rfl) | h2
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr (by rw [← hin]; simp [h2]))
            (fun i hi h3 => by
              simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at h3
              rcases h3 with (h1 | rfl) | h2
              · exact hdisj_so i h1 (by rw [← hin]; simp [hi])
              · exact hp_nR hi
              · rw [← hin] at hnd_orig
                exact (List.nodup_append.mp hnd_orig).2.2 i (by simp [h2]) i hi rfl)
            (fun L' hinL' => by simp [pTree, hinL', NodeTree.inorder, List.append_assoc, ← hin])
            hmR rfl (by simp only [↓reduceIte]; omega) hstep
            (by simp only [pTree, NodeTree.ht, ↓reduceIte] at hH_ge ⊢; omega)
            (by simp only [pTree, NodeTree.ht]; omega)
        | left =>
          obtain ⟨_, _, _, _, _, hpL, hpR, _, _, hinv'⟩ := hinv
          have hpL' := mem_left_of_ofMem hpN hpL
          have hpR' := mem_right_of_ofMem hpN hpR
          have hne_or_sib : orig.root ≠ sib.root := fun h => by
            cases orig with
            | nil => exact absurd rfl horig_ne
            | node oid ol or_ =>
              cases sib with
              | nil =>
                have hmem_o : oid ∈ (NodeTree.node oid ol or_).inorder := by simp [NodeTree.inorder]
                rw [← hin] at hmem_o
                have h1 : 1 ≤ oid := by
                  simp only [List.mem_append, List.mem_singleton] at hmem_o
                  rcases hmem_o with (hL | rfl) | hR
                  · exact (hmL.mem_bounds hL).1
                  · exact hxMid1
                  · exact (hmR.mem_bounds hR).1
                simp only [NodeTree.root] at h; omega
              | node sid _ _ =>
                simp only [NodeTree.root] at h
                exact hdisj_so oid (by simp [NodeTree.inorder, h]) (by simp [NodeTree.inorder])
          have hnd_R' : (NodeTree.node p tR sib).inorder.Nodup := by
            rw [NodeTree.nodup_node_iff]
            have hnd_R : tR.inorder.Nodup := by
              rw [← hin] at hnd_orig; exact (List.nodup_append.mp hnd_orig).2.1
            exact ⟨hp_nR, hp_nsib, hnd_R, hnd_sib,
              fun i hR hi => hdisj_so i hi (by rw [← hin]; simp [hR])⟩
          have hvc_le : tR.vertCount n + sib.vertCount n + 3 ≤ 4 * n + 32 := by
            have h2 : tR.vertCount n ≤ orig.vertCount n := by
              rw [vertCount_eq_filter_inorder, vertCount_eq_filter_inorder, ← hin]
              simp only [List.filter_append, List.length_append]; omega
            simp only [pTree, NodeTree.vertCount, plug] at hvc_p hsz; split_ifs at hvc_p <;> omega
          have hstep : ProgSpec w (splitAtStepP (d3, (tL.root, tR.root, orig.root, p))) s
              (7 + 105 * (1 + (tR.ht - sib.ht) + (sib.ht - tR.ht))) _ :=
            ProgSpec.weaken (C₁ := 6 + (1 + (105 * (1 + (tR.ht - sib.ht) +
              (sib.ht - tR.ht)) + 0))) (by omega) (fun _ _ h => h) (hstep_pre hpL' hpR' (by
              simp only [hne_or_sib, ↓reduceIte]
              exact hjoin_after_clr tR sib hbR hsb_sib (by omega) hsib_ht hnd_R' hvc_le
                (fun hne => by simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hne])
                (fun _ h1 _ h3 => ⟨h3, h1⟩)
                (fun s₂ hs2 hj => ⟨hwords.of_le (by omega), by
                  dsimp only [SplitStepSafe]
                  simp only [hd0, hd1, hd2, lb, N, hpR', hne_or_sib, ↓reduceIte]
                  change JoinSafe w ![lb, N, n, tR.root, p, sib.root]
                    ((Memory.spec 0).clientState s₁ (if 0 < sib.root then
                      Memory.write (lb + 2 * N + sib.root) 0 else pure ()))
                  rw [← hs2]; exact hj⟩)))
          exact hstep_to_ih tR sib tL (by simpa only [pTree, NodeTree.ht] using hinv')
            (fun i h3 => by
              simp only [pTree, NodeTree.inorder, List.mem_append, List.mem_singleton] at h3 ⊢
              rcases h3 with (h1 | rfl) | h2
              · exact Or.inl (Or.inl (by rw [← hin]; simp [h1]))
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr h2)
            (fun i hi h3 => by
              simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at h3
              rcases h3 with (h1 | rfl) | h2
              · rw [← hin] at hnd_orig
                exact (List.nodup_append.mp hnd_orig).2.2 i (by simp [hi]) i h1 rfl
              · exact hp_nL hi
              · exact hdisj_so i h2 (by rw [← hin]; simp [hi]))
            (fun R' hinR' => by simp [pTree, hinR', NodeTree.inorder, List.append_assoc, ← hin])
            hmL rfl (by simp only [reduceCtorEq, ↓reduceIte]; omega) hstep
            (by simp only [pTree, NodeTree.ht, reduceCtorEq, ↓reduceIte] at hH_ge ⊢; omega)
            (by simp only [pTree, NodeTree.ht]; omega)

/-- Full canonical `Memory.Triple` specification of `splitAtP`, also exposing `whileSafe` of the
ascent loop. -/
theorem splitAtP_spec_full {w base n ℓ x : ℕ} {t : NodeTree} {s : Memory.State}
    (hn : 0 < n) (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hbt : t.Balanced) (hnd : t.inorder.Nodup) (hx : x ∈ t.inorder)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hht : t.ht ≤ 3 * n + 1) (hsz : t.vertCount n + 3 ≤ 4 * n + 32) :
    let lb := levelBase base n ℓ; let N := nodeCount n
    let l := s.mem (lb + x); let r := s.mem (lb + N + x); let p := s.mem (lb + 2 * N + x)
    let s1 := (Memory.spec 0).clientState s (if 0 <
      l then Memory.write (lb + 2 * N + l) 0 else pure ())
    let s2 := (Memory.spec 0).clientState s1 (if 0 <
      r then Memory.write (lb + 2 * N + r) 0 else pure ())
    let s3 : Memory.State := ⟨Function.update (Function.update (Function.update s2.mem
      (lb + x) 0) (lb + N + x) 0) (lb + 2 * N + x) 0, s2.frontier⟩
    Memory.Triple w s (splitAtP ![lb, N, n, x]) (440 * t.ht + 10)
      fun res s' =>
        whileSafe (fun _ (_, _, _, p') => 0 < p') splitAtStepP SplitStepSafe w ![lb, N, n]
          (3 * n + 1) (l, r, x, p) s3 ∧
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ t.inorder s.mem s'.mem ∧
        ∃ Lf Rf : NodeTree,
          Lf.Balanced ∧ Rf.Balanced ∧ Lf.root = res.1 ∧ Rf.root = res.2 ∧
          Lf.ht ≤ t.ht ∧ Rf.ht ≤ t.ht ∧
          Lf.inorder ++ [x] ++ Rf.inorder = t.inorder ∧
          Lf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 ∧
          Rf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  obtain ⟨ctx, l, r, hplug⟩ := exists_zipper_of_mem_inorder hx
  subst hplug
  obtain ⟨hb_x, hm_x, hinv_x⟩ := balanced_matches_to_joinAscInv ctx (.node x l r) hbt hm
  obtain ⟨hbl, hbr, _⟩ := hb_x
  obtain ⟨hx1, hx2, hLx, hRx, hPx, _, _, _, hml, hmr⟩ := hm_x
  have hxN : x < nodeCount n := by unfold nodeCount; omega
  have hlN := hml.root_lt_nodeCount
  have hrN := hmr.root_lt_nodeCount
  have hlt := field_addr_lt_frontier hfr
  have hfit0 : Fits w 0 := hwords.of_le (Nat.zero_le _)
  let lb := levelBase base n ℓ; let N := nodeCount n
  let d4 : Fin 4 → ℕ := ![lb, N, n, x]
  have hd0 : d4 0 = lb := rfl; have hd1 : d4 1 = N := rfl
  have hd2 : d4 2 = n := rfl; have hd3 : d4 3 = x := rfl
  have hLx' := mem_left_of_ofMem hxN hLx
  have hRx' := mem_right_of_ofMem hxN hRx
  have hPx' := mem_parent_of_ofMem hxN hPx
  have hnd_x : (NodeTree.node x l r).inorder.Nodup := by
    obtain ⟨pre, suf, heq⟩ := plug_inorder ctx (.node x l r)
    rw [heq] at hnd; exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  obtain ⟨hx_nl, hx_nr, hnd_l, hnd_r, hl_r⟩ := NodeTree.nodup_node_iff.mp hnd_x
  have hlen : ctx.length + (NodeTree.node x l r).ht ≤ (plug ctx (.node x l r)).ht :=
    length_add_ht_le_plug_ht ctx (.node x l r)
  change ProgSpec w (splitAtP d4) s _ _
  dsimp only [splitAtP]; simp only [hd0, hd1, hd2, hd3]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
    ((220 * ctx.length + 105 * ((plug ctx (.node x l r)).ht - l.ht) +
      105 * ((plug ctx (.node x l r)).ht - r.ht)) + 0))))))))) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) x hxN) ?_; rw [hLx']
  refine ProgSpec.read_bind
    (by simpa only [Nat.one_mul] using hlt 1 (by decide) x hxN) ?_; rw [hRx']
  refine ProgSpec.read_bind (hlt 2 (by decide) x hxN) ?_; rw [hPx']
  set S0 := [l.root, r.root, x].filter (· ≠ 0)
  have hS0_sub : ∀ i ∈ S0, i < nodeCount n := fun i hi => by
    simp only [S0, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi.1 with rfl | rfl | rfl <;> assumption
  refine ProgSpec.bind_exact (setRootParent_spec (S := S0) hfr hfit0 hnd_l hml
    (fun h => by simp [S0, h])) ?_
  rintro _ s₁ _ hs1_eq ⟨hfr1, hmod1, hM1, hmL1⟩
  have hmR1 : r.Matches n (LevelMem.ofMem n base ℓ s₁.mem) x := by
    rw [hM1]; by_cases hl0 : l.root = 0
    · simp only [hl0, ↓reduceIte]; exact hmr
    · simp only [hl0, ↓reduceIte]
      exact LevelMem.matches_setF_of_notMem (k := 2) (v := 0) (by decide)
        (fun h => hl_r _ (root_mem_inorder_of_ne_zero hl0) h) hmr
  refine ProgSpec.bind_exact (setRootParent_spec (S := S0) (hfr1 ▸ hfr) hfit0 hnd_r hmR1
    (fun h => by simp [S0, h])) ?_
  rintro _ s₂ _ hs2_eq ⟨hfr2, hmodR, hM2, hmR2⟩
  have hfr2 : s₂.frontier = s.frontier := hfr2.trans hfr1
  have hmod2 : OnlyModNodes base n ℓ S0 s.mem s₂.mem := (hmod1.trans hmodR).mono (by simp)
  have hmL2 : l.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 := by
    rw [hM2]; by_cases hr0 : r.root = 0
    · simp only [hr0, ↓reduceIte]; exact hmL1
    · simp only [hr0, ↓reduceIte]
      exact LevelMem.matches_setF_of_notMem (k := 2) (v := 0) (by decide)
        (fun h => hl_r _ h (root_mem_inorder_of_ne_zero hr0)) hmL1
  refine ProgSpec.write_bind
    (hfr2.symm ▸ by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) x hxN) hfit0 ?_
  refine ProgSpec.write_bind
    (hfr2.symm ▸ by simpa only [Nat.one_mul] using hlt 1 (by decide) x hxN) hfit0 ?_
  refine ProgSpec.write_bind (hfr2.symm ▸ hlt 2 (by decide) x hxN) hfit0 ?_
  set s₃ : Memory.State := ⟨Function.update (Function.update (Function.update s₂.mem (lb + x) 0)
    (lb + N + x) 0) (lb + 2 * N + x) 0, s₂.frontier⟩
  have hmod23 : OnlyModNodes base n ℓ [x] s₂.mem s₃.mem := onlyModNodes_write3
  have hmod03 : OnlyModNodes base n ℓ S0 s.mem s₃.mem :=
    (hmod2.trans hmod23).mono fun i hi => by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with h | rfl
      · exact h
      · simp [S0]; omega
  have hnil3 := hmod03.preserves_nilZero hS0_sub (by simp [S0]) hnil
  have hown3 : ∀ i, (LevelMem.ofMem n base ℓ s₃.mem).ownMask i ≤ 3 := by
    rw [hmod03.preserves_ownMask hS0_sub]; exact hown
  have hSx : ∀ i ∈ [x], i < nodeCount n := fun i hi => by
    simp only [List.mem_singleton] at hi; exact hi ▸ hxN
  have hmL3 := hmod23.preserves_tree hSx (fun i hi h => by
    simp only [List.mem_singleton] at h; exact hx_nl (h ▸ hi)) hmL2
  have hmR3 := hmod23.preserves_tree hSx (fun i hi h => by
    simp only [List.mem_singleton] at h; exact hx_nr (h ▸ hi)) hmR2
  have hS0_nz : ∀ i ∈ zipperNodes ctx, i ∉ S0 := fun i hi hiS => by
    simp only [S0, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hiS
    have hdisj := disjoint_sub_zipperNodes hnd
    rcases hiS.1 with rfl | rfl | rfl
    · exact hdisj _ (by simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hiS.2]) hi
    · exact hdisj _ (by simp [NodeTree.inorder, root_mem_inorder_of_ne_zero hiS.2]) hi
    · exact hdisj _ (by simp [NodeTree.inorder]) hi
  have hinv3 := joinAscInv_pres hS0_sub hmod03 hS0_nz hinv_x
  have hloop := splitAtLoop_spec (w := w) hn hwords ctx (3 * n + 1) l r (.node x l r) x s₃
    (by omega) (hfr2 ▸ hfr) hnil3 hown3 hx1 (by simp) hbl hbr
    (by simp only [NodeTree.ht]; omega) (by simp only [NodeTree.ht]; omega) hht hnd rfl hsz hmL3
      hmR3 hinv3
  refine ProgSpec.bind hloop ?_
  rintro res s₄ ⟨hws4, hfr4, hmod4, Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf, hin4, hmLf,
    hmRf⟩
  have hws4' : whileSafe (fun _ st => 0 < st.2.2.2) splitAtStepP SplitStepSafe w ![lb, N, n]
      (3 * n + 1) (l.root, r.root, x, ctxParent ctx)
      ⟨Function.update (Function.update (Function.update
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (if 0 <
            l.root then Memory.write (lb + 2 * N + l.root) 0 else pure ()))
          (if 0 < r.root then Memory.write (lb + 2 * N + r.root) 0 else pure ())).mem
        (lb + x) 0) (lb + N + x) 0) (lb + 2 * N + x) 0,
       ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (if 0 <
            l.root then Memory.write (lb + 2 * N + l.root) 0 else pure ()))
          (if 0 < r.root then Memory.write (lb + 2 * N + r.root) 0 else pure ())).frontier⟩ := by
    rw [hs1_eq.symm, hs2_eq.symm]; exact hws4
  refine ProgSpec.pure ⟨hws4', hfr4.trans hfr2, ?_, Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf,
    hin4, hmLf, hmRf⟩
  refine (hmod03.trans hmod4).mono fun i hi => ?_
  simp only [List.mem_append, S0, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq] at hi
  rcases hi with ⟨h1, hne⟩ | h4
  · refine (mem_plug_inorder_iff ctx (.node x l r) i).mpr (Or.inl ?_)
    rcases h1 with rfl | rfl | rfl
    · cases l with | nil => exact absurd rfl hne | node _ _ _ => simp [NodeTree.root,
      NodeTree.inorder]
    · cases r with | nil => exact absurd rfl hne | node _ _ _ => simp [NodeTree.root,
      NodeTree.inorder]
    · simp [NodeTree.inorder]
  · exact h4

/-- Canonical `Memory.Triple` specification of `splitAtP`: isolates `x` and splits `t` into
balanced `(L, R)` with `L.inorder ++ [x] ++ R.inorder = t.inorder` in `≤ 440 * t.ht + 10`
memory operations. -/
theorem splitAtP_spec {w base n ℓ x : ℕ} {t : NodeTree} {s : Memory.State}
    (hn : 0 < n) (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hbt : t.Balanced) (hnd : t.inorder.Nodup) (hx : x ∈ t.inorder)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hht : t.ht ≤ 3 * n + 1) (hsz : t.vertCount n + 3 ≤ 4 * n + 32) :
    Memory.Triple w s (splitAtP ![levelBase base n ℓ, nodeCount n, n, x]) (440 * t.ht + 10)
      fun res s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ t.inorder s.mem s'.mem ∧
        ∃ Lf Rf : NodeTree,
          Lf.Balanced ∧ Rf.Balanced ∧ Lf.root = res.1 ∧ Rf.root = res.2 ∧
          Lf.ht ≤ t.ht ∧ Rf.ht ≤ t.ht ∧
          Lf.inorder ++ [x] ++ Rf.inorder = t.inorder ∧
          Lf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 ∧
          Rf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 :=
  (splitAtP_spec_full hn hfr hwords hnil hown hbt hnd hx hm hht hsz).mono le_rfl
    (fun _ _ h => h.2)

/-- Rightmost-node descent loop of `join2P`: finds the last node of `t.inorder` in `≤ t.ht` reads.
-/
theorem rightmostLoop_spec {w base n ℓ : ℕ} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) :
    ∀ (t : NodeTree) (fuel par : ℕ), t ≠ .nil → t.ht ≤ fuel →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) par →
      Memory.Triple w s (boundedWhile (fun _ st => 0 < st.2) rightmostStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel
        (t.root, s.mem (levelBase base n ℓ + nodeCount n + t.root))) t.ht fun res s' =>
          res.2 = 0 ∧ s' = s ∧ res.1 ∈ t.inorder ∧ ∃ pre, t.inorder = pre ++ [res.1] := by
  intro t fuel par hne hle hm
  refine ProgSpec.to_triple ?_
  revert fuel par hne hle hm
  induction t with
  | nil => intro _ _ h; exact absurd rfl h
  | node x l r _ ihr =>
    intro fuel par _ hle hm
    obtain ⟨hx1, hx2, _, hRx, _, _, _, _, _, hmr⟩ := hm
    have hxN : x < nodeCount n := by unfold nodeCount; omega
    have hRx' : s.mem (levelBase base n ℓ + nodeCount n + x) = r.root := by
      simpa only [LevelMem.ofMem, hxN, ↓reduceIte] using hRx
    cases r with
    | nil =>
      have hbw : boundedWhile (fun (_ : Fin 3 → ℕ) (st : ℕ × ℕ) => 0 < st.2) rightmostStepP
          ![levelBase base n ℓ, nodeCount n, n] fuel (x, 0) = pure (x, 0) := by
        cases fuel with
        | zero => rfl
        | succ k => exact boundedWhile_of_not _ _ _ (k + 1) _ (by simp)
      dsimp only [NodeTree.root]; rw [hRx', show NodeTree.nil.root = 0 from rfl, hbw]
      exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
        (ProgSpec.pure ⟨rfl, rfl, by simp [NodeTree.inorder], l.inorder,
          by simp [NodeTree.inorder]⟩)
    | node rx rl rr =>
      cases fuel with
      | zero => simp [NodeTree.ht] at hle
      | succ fuel' =>
        have hrx1 : 1 ≤ rx := hmr.1
        have hrxN : rx < nodeCount n := by have := hmr.2.1; unfold nodeCount; omega
        have hlt_rx : levelBase base n ℓ + nodeCount n + rx < s.frontier := by
          have := field_addr_lt_levelStride (k := 1) (by decide) hrxN; omega
        let d3 : Fin 3 → ℕ := ![levelBase base n ℓ, nodeCount n, n]
        have hbw : boundedWhile (fun _ st => 0 < st.2) rightmostStepP d3 (fuel' + 1) (x, rx) =
            (rightmostStepP (d3, (x, rx)) >>=
              boundedWhile (fun _ st => 0 < st.2) rightmostStepP d3 fuel') := by
          simp [boundedWhile, show 0 < rx by omega, ← PFunctor.FreeM.bind_eq_bind]
        dsimp only [NodeTree.root]; rw [hRx', show (NodeTree.node rx rl rr).root = rx from rfl]
        change ProgSpec w (boundedWhile _ rightmostStepP d3 (fuel' + 1) (x, rx)) s _ _
        rw [hbw]
        have hstep : ProgSpec w (rightmostStepP (d3, (x, rx))) s 1
            (fun q s₁ => q = (rx, s.mem (levelBase base n ℓ + nodeCount n + rx)) ∧ s₁ = s) := by
          dsimp only [rightmostStepP, d3]
          refine ProgSpec.weaken (C₁ := 1 + 0) (by decide) (fun _ _ h => h) ?_
          exact ProgSpec.read_bind hlt_rx (ProgSpec.pure ⟨rfl, rfl⟩)
        have hle' : (NodeTree.node rx rl rr).ht ≤ fuel' := by
          have h1 : (NodeTree.node x l (NodeTree.node rx rl rr)).ht =
              max l.ht (NodeTree.node rx rl rr).ht + 1 := rfl
          omega
        have hih := ihr fuel' x (by simp) hle' hmr
        refine ProgSpec.weaken (C₁ := 1 + (NodeTree.node rx rl rr).ht)
          (by have h1 : (NodeTree.node x l (NodeTree.node rx rl rr)).ht =
                max l.ht (NodeTree.node rx rl rr).ht + 1 := rfl; omega) (fun _ _ h => h) ?_
        refine ProgSpec.bind hstep ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine hih.weaken le_rfl ?_
        rintro res s' ⟨hz, rfl, hmem, pre, hpre⟩
        exact ⟨hz, rfl, List.mem_append_right _ hmem, l.inorder ++ [x] ++ pre,
          by rw [NodeTree.inorder, hpre]; simp only [List.append_assoc]⟩

/-- Canonical `Memory.Triple` specification of `join2P`: joins balanced trees `tA` and `tB`
without a middle node in `≤ 550 * (tA.ht + tB.ht + 1) + 20` memory operations. -/
theorem join2P_spec {w base n ℓ : ℕ} {tA tB : NodeTree} {s : Memory.State}
    (hn : 0 < n) (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (tA.inorder ++ tB.inorder).Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hhtA : tA.ht ≤ 3 * n + 1) (hhtB : tB.ht ≤ 3 * n + 1)
    (hsz : tA.vertCount n + tB.vertCount n + 3 ≤ 4 * n + 32) :
    Memory.Triple w s (join2P ![levelBase base n ℓ, nodeCount n, n, tA.root, tB.root])
      (550 * (tA.ht + tB.ht + 1) + 20) fun res s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (tA.inorder ++ tB.inorder) s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = tA.inorder ++ tB.inorder ∧ t'.root = res ∧
          t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  let lb := levelBase base n ℓ; let N := nodeCount n
  let d5 : Fin 5 → ℕ := ![lb, N, n, tA.root, tB.root]
  have hd0 : d5 0 = lb := rfl; have hd1 : d5 1 = N := rfl; have hd2 : d5 2 = n := rfl
  have hd3 : d5 3 = tA.root := rfl; have hd4 : d5 4 = tB.root := rfl
  change ProgSpec w (join2P d5) s _ _
  dsimp only [join2P]; simp only [hd0, hd1, hd2, hd3, hd4]
  cases tA with
  | nil =>
    simp only [NodeTree.root, ↓reduceIte]
    exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, tB, hbB, rfl, rfl,
        by simp [NodeTree.ht], hmB⟩)
  | node aid al ar =>
    have ha0 : aid ≠ 0 := by have := hmA.1; omega
    simp only [NodeTree.root, ha0, ↓reduceIte]
    cases tB with
    | nil =>
      simp only [↓reduceIte]
      exact ProgSpec.weaken (C₁ := 0) (Nat.zero_le _) (fun _ _ h => h)
        (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, .node aid al ar, hbA,
          by simp [NodeTree.inorder], rfl, by simp [NodeTree.ht], hmA⟩)
    | node bid bl br =>
      have hb0 : bid ≠ 0 := by have := hmB.1; omega
      simp only [hb0, ↓reduceIte]
      set tA' := NodeTree.node aid al ar
      set tB' := NodeTree.node bid bl br
      have haN : aid < nodeCount n := by have := hmA.2.1; unfold nodeCount; omega
      have hlt_a : lb + N + aid < s.frontier := by
        have := field_addr_lt_levelStride (k := 1) (by decide) haN; omega
      have hnd_A : tA'.inorder.Nodup := (List.nodup_append.mp hnd).1
      have hnd_B : tB'.inorder.Nodup := (List.nodup_append.mp hnd).2.1
      have hAB_disj : ∀ i ∈ tA'.inorder, i ∉ tB'.inorder :=
        fun i hA hB => (List.nodup_append.mp hnd).2.2 i hA i hB rfl
      refine ProgSpec.weaken (C₁ := 1 + (tA'.ht + ((440 * tA'.ht + 10) +
        (105 * (1 + tA'.ht + tB'.ht))))) (by omega) (fun _ _ h => h) ?_
      refine ProgSpec.read_bind hlt_a ?_
      have hrm := ProgSpec.of_triple
        (rightmostLoop_spec (w := w) hfr tA' (3 * n + 1) 0 (by simp [tA']) hhtA hmA)
      refine ProgSpec.bind hrm ?_
      rintro rm _ ⟨_, rfl, hrm_mem, pre, hpre⟩
      have hsp := ProgSpec.of_triple
        (splitAtP_spec (w := w) hn hfr hwords hnil hown hbA hnd_A hrm_mem hmA hhtA (by omega))
      refine ProgSpec.bind hsp ?_
      rintro sp s₁ ⟨hfr1, hmod1, Lf, Rf, hbLf, hbRf, hrtLf, _, hleLf, _, hin_sp, hmLf, _⟩
      have hRf_nil : Rf = .nil := by
        cases Rf with
        | nil => rfl
        | node z zl zr =>
          exfalso
          have hnod : (Lf.inorder ++ [rm.1] ++ (NodeTree.node z zl zr).inorder).Nodup :=
            hin_sp.symm ▸ hnd_A
          have hne_all : Lf.inorder ++ [rm.1] ++ (NodeTree.node z zl zr).inorder ≠ [] := by
            simp [NodeTree.inorder]
          have hlast_eq : (Lf.inorder ++ [rm.1] ++ (NodeTree.node z zl zr).inorder).getLast
              hne_all = rm.1 := by
            have h1 := congrArg (fun l => l.getLast?) (hin_sp.trans hpre)
            rw [List.getLast?_eq_some_getLast hne_all,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton] at h1
            exact Option.some.inj h1
          have hlast_in : (Lf.inorder ++ [rm.1] ++ (NodeTree.node z zl zr).inorder).getLast
              hne_all ∈ (NodeTree.node z zl zr).inorder := by
            rw [List.getLast_append_of_ne_nil _ (by simp [NodeTree.inorder])]
            exact List.getLast_mem _
          rw [hlast_eq] at hlast_in
          exact (List.nodup_append.mp hnod).2.2 rm.1 (by simp) rm.1 hlast_in rfl
      have hLf_in : Lf.inorder ++ [rm.1] = tA'.inorder := by
        simpa [hRf_nil, NodeTree.inorder] using hin_sp
      have hSA_sub : ∀ i ∈ tA'.inorder, i < nodeCount n := fun i hi => by
        have := (hmA.mem_bounds hi).2; unfold nodeCount; omega
      have h0_nSA : 0 ∉ tA'.inorder := fun h => by have := (hmA.mem_bounds h).1; omega
      have hnil1 := hmod1.preserves_nilZero hSA_sub h0_nSA hnil
      have hown1 : ∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3 := by
        rw [hmod1.preserves_ownMask hSA_sub]; exact hown
      have hmB1 := hmod1.preserves_tree hSA_sub (fun i hi hA => hAB_disj i hA hi) hmB
      have hrm_b := hmA.mem_bounds hrm_mem
      have hnd_j : (NodeTree.node rm.1 Lf tB').inorder.Nodup := by
        simpa only [NodeTree.inorder, hLf_in] using hnd
      have hvc_in : ∀ u : NodeTree,
          u.vertCount n = (u.inorder.filter fun i => 1 ≤ i ∧ i ≤ n).length := by
        intro u; induction u with
        | nil => rfl
        | node x l r ihl ihr =>
          simp only [NodeTree.vertCount, NodeTree.inorder, List.filter_append,
            List.length_append, List.filter_cons, List.filter_nil, ihl, ihr]
          by_cases hx : 1 ≤ x ∧ x ≤ n <;> simp [hx]
      have hvc_Lf : Lf.vertCount n ≤ tA'.vertCount n := by
        rw [hvc_in, hvc_in, ← hLf_in]; simp only [List.filter_append, List.length_append]; omega
      rw [← hrtLf]
      have hj := ProgSpec.of_triple
        (joinP_spec (w := w) hn (hfr1 ▸ hfr) hwords hnil1 hown1 hrm_b.1 hrm_b.2
          hbLf hbB hnd_j hmLf hmB1 (by omega) hhtB (by omega))
      refine hj.weaken (by omega) ?_
      rintro res s₂ ⟨hfr2, hmod2, t', hb', hin', hrt', _, hhi', hm'⟩
      refine ⟨hfr2.trans hfr1, ?_, t', hb', by simpa [NodeTree.inorder, hLf_in] using hin',
        hrt', by omega, hm'⟩
      exact (hmod1.trans hmod2).mono fun i hi => by
        simp only [List.mem_append, NodeTree.inorder, hLf_in] at hi ⊢
        rcases hi with h1 | (h2 | h3)
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr h3

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
