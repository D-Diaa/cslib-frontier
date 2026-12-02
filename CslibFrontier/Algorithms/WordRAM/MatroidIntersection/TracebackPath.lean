/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Search
import CslibFrontier.Algorithms.WordRAM.ResidualBfs.Semantics
import Mathlib.Data.Set.List

/-!
# Shortest exchange walks in a physical predecessor array

The predecessors written by dense BFS determine a shortest walk in the exchange tables.
Deleting the two added endpoints gives the forward exchange walk. Reading its vertices
backwards follows exactly the words stored at the predecessor base.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.Reachability Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.ResidualBfs

private theorem walk_iff_residual_chain {n : ℕ} (T : ExchTables (Fin n)) (p : List (Fin n)) :
    let N := searchNetwork T
    let f := Network.Flow.zero N
    IsSrcTgtWalk (List.finRange n) T.arc T.src T.tgt p ↔
      (N.s :: (p.map (Fin.natAdd 2) ++ [N.t])).IsChain (fun a b => 0 < f.resCap a b) := by
  intro N f
  cases p with
  | nil => simp [IsSrcTgtWalk, N, f, Network.Flow.resCap, searchNetwork]
  | cons a l =>
    simp only [List.map_cons, List.cons_append, List.isChain_cons_cons]
    rw [← List.cons_append, ← List.map_cons, List.isChain_append, List.isChain_map]
    rw [List.getLast?_map, List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]
    simp [IsSrcTgtWalk, IsWalk, N, f, Network.Flow.resCap, searchNetwork, Nat.pos_iff_ne_zero]
    tauto

private theorem path_eq_lift {n : ℕ} (T : ExchTables (Fin n)) (q : List (Fin (2 + n)))
    (hs : q.head? = some (searchNetwork T).s) (ht : q.getLast? = some (searchNetwork T).t)
    (hnd : q.Nodup) :
    ∃ p : List (Fin n),
      q = (searchNetwork T).s :: (p.map (Fin.natAdd 2) ++ [(searchNetwork T).t]) := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hs
  have hne : l ≠ [] := by
    rintro rfl
    exact Nat.zero_ne_one (congrArg Fin.val (Option.some.inj ht))
  rw [List.getLast?_cons_of_ne_nil hne] at ht
  obtain ⟨middle, hm⟩ := List.getLast?_eq_some_iff.mp ht
  subst l
  obtain ⟨hsrc, hrest⟩ := List.nodup_cons.mp hnd
  have htgt := hrest.disjoint
  have hlift : middle ∈ Set.range (List.map (Fin.natAdd 2)) := by
    rw [Set.range_list_map]
    intro v hv
    have h₀ : v.val ≠ 0 := fun h =>
      hsrc (List.mem_append_left _ ((Fin.ext h : v = (searchNetwork T).s) ▸ hv))
    have h₁ : v.val ≠ 1 := fun h => htgt hv (List.mem_singleton.mpr (Fin.ext h))
    exact ⟨_, Fin.natAdd_subNat_cast (by omega : 2 ≤ v.val)⟩
  obtain ⟨p, rfl⟩ := hlift
  exact ⟨p, rfl⟩

/-- On a successful dense search, the predecessor words encode the reverse of a simple shortest
walk in the original exchange tables, between the extra sink word one and source word zero. -/
theorem exists_shortestWalk_of_predecessors {n : ℕ} (T : ExchTables (Fin n)) (mem : ℕ → ℕ)
    (P : ℕ) :
    let N := searchNetwork T
    let f := Network.Flow.zero N
    f.resDist N.t < 2 + n →
    (∀ v, 0 < f.resDist v → f.resDist v < 2 + n →
      ∃ u, mem (P + v.val) = u.val ∧ f.resDist u + 1 = f.resDist v ∧ 0 < N.cap u v) →
    ∃ p : List (Fin n), IsShortestSrcTgtWalk (List.finRange n) T.arc T.src T.tgt p ∧
      p.Nodup ∧ (1 :: (p.reverse.map (fun i => i.val + 2) ++ [0])).IsChain
        (fun a b => mem (P + a) = b) := by
  intro N f hreach hpred
  let par (v : Fin (2 + n)) : Fin (2 + n) :=
    if h : mem (P + v.val) < 2 + n then ⟨mem (P + v.val), h⟩ else v
  have hp (v : Fin (2 + n)) (hv : 0 < f.resDist v) (hl : f.resDist v < 2 + n) :
      mem (P + v.val) = (par v).val ∧
      f.resDist (par v) + 1 = f.resDist v ∧ 0 < f.resCap (par v) v := by
    obtain ⟨u, hu, hd, hc⟩ := hpred v hv hl
    have hpu : par v = u := by simp [par, hu, u.isLt]
    rw [hpu]
    exact ⟨hu, hd, by simpa [f, Network.Flow.resCap] using hc⟩
  obtain ⟨hs, -, hnd, harcs⟩ := buildPath_props f par (fun x hx hl => (hp x hx hl).2)
    _ N.t hreach rfl
  obtain ⟨p, heq⟩ := path_eq_lift T _ hs (buildPath_getLast? par _ N.t) hnd
  have length_eq := length_pathArcs_buildPath par (f.resDist N.t) N.t
  rw [heq] at length_eq hnd harcs
  refine ⟨p, ⟨(walk_iff_residual_chain T p).mpr
    (List.isChain_iff_forall_mem_consecutivePairs.mpr harcs), ?_⟩,
    List.Nodup.of_map _ (List.nodup_append.mp hnd.tail).1, ?_⟩
  · intro q hq
    have bound := f.resDist_le_add_length_pathArcs (u := N.s) (w := N.t)
      (q := N.s :: (q.map (Fin.natAdd 2) ++ [N.t])) rfl
      (List.getLast?_eq_some_iff.mpr ⟨N.s :: _, rfl⟩)
      (List.isChain_iff_forall_mem_consecutivePairs.mp ((walk_iff_residual_chain T q).mp hq))
    rw [f.resDist_source, Nat.zero_add] at bound
    simp only [List.length_consecutivePairs, List.length_cons, List.length_append, List.length_map,
      Nat.add_sub_cancel] at length_eq bound
    omega
  · have stored (k : ℕ) (v : Fin (2 + n)) (hk : k < 2 + n) (hv : f.resDist v = k) :
        (buildPath par k v).IsChain (fun a b => mem (P + b.val) = a.val) := by
      induction k generalizing v with
      | zero => exact .singleton _
      | succ k ih =>
        obtain ⟨hmem, hd, -⟩ := hp v (by omega) (by omega)
        rw [buildPath]
        apply (ih (par v) (by omega) (by omega)).append (.singleton _)
        simpa [buildPath_getLast?] using hmem
    have hc := stored _ N.t hreach rfl
    rw [heq] at hc
    have words := (List.isChain_map (R := fun a b => mem (P + b) = a) Fin.val).mpr hc
    have backwards := List.isChain_reverse.mpr words
    simpa [N, searchNetwork, List.map_reverse, Function.comp_def, Nat.add_comm] using backwards

end Cslib.Algorithms.WordRAM.MatroidIntersection
