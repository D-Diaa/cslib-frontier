/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DisjointSet.UnionFind
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
import CslibFrontier.DataStructure.DisjointSet.Tarjan
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Iterate

/-!
# Zero-`Real` `Ω(m · α(m, n))` Lower Bound and Two-Parameter Pincer for Disjoint Sets

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` matching inverse-Ackermann lower bound
complementing the amortized upper bound of [Tarjan1975] and [CLRS2009] across separable
ancestor-rewiring pointer forests ([Tarjan1979]; Tarjan and van Leeuwen, *J. ACM* 31:245–281, 1984;
Seidel, 2006):

1. **Separable Ancestor-Rewiring Colored Pointer Forests:** explicit full path compression,
   Tarjan–van Leeuwen path halving, and path splitting, the coarsened-color star-lift lemma, and
   the primitive-recursive adversarial schedule forcing `k * hardFindCount k d` color-changing
   pointer traversals under every adversarial tie-breaking and path-rewiring policy.
2. **Exact Two-Parameter `Θ(m · Nat.inverseAckermannTwo m n)` Pincer and Pure-Query Contrast:**
   tight two-sided inverse-Ackermann sandwich `k + 1 ≤ α(m, N) ≤ k + 2`, matching lower bound
   `m * α(m, N) ≤ 2 * steps` on concrete `UnionFind.run (UnionFind.init N)`, superlinearity at
   every density `q ≥ 1`, and linear `4 * qs.length + n` pure-query upper bound ([CLRS2009],
   Exercise 21.4-6).

## Main definitions

* `ColoredPointerForest`: separable colored parent-pointer forest on `Fin V` colored by `Fin K`.
* `rootChain`: fuel-bounded root-directed parent chain from a query node.
* `colorCrossings`: count of color-changing parent edges along a node chain.
* `IsValidPathRewire`: valid strict-ancestor rewiring relation along a find chain.
* `fullCompressParent`: computable parent map produced by full path compression.
* `pathHalveChain`: computable parent map produced by single-pass path halving.
* `pathSplitParent`: computable parent map produced by single-pass path splitting.
* `hardRank`: primitive-recursive log-size schedule for the adversarial forest construction.
* `hardFindCount`: exact find-query count `d * 2 ^ hardRank k d / 4 ^ (k - 1)` at level `(k, d)`.
* `AdversaryPolicy`: adversarial root-link tie-breaker paired with a valid path rewirer.
* `IsValidForestExec`: operational trace of root links and find queries tracking color crossings.
* `runSameList`: client executing a sequence of pure equivalence queries.

## Main results

* `exists_standardCompressions_valid`: full compression, path halving, and path splitting preserve
  acyclicity and satisfy `IsValidPathRewire`.
* `colorCrossings_coarse_add_one_le`: pointwise coarsened-coloring star-lift inequality.
* `exists_validForestExec_hardSchedule`: universal `k * hardFindCount k d` crossing lower bound
  across every multi-token forest and `AdversaryPolicy`.
* `pathHalving_and_pathSplitting_omega_inverseAckermann`: two-parameter `Ω(m · α(m, N))` lower
  bound for exact path halving and exact path splitting.
* `inverseAckermannTwo_hardParams_le`: upper sandwich bound `α(m, N) ≤ k + 2`.
* `le_inverseAckermannTwo_hardParams`: lower sandwich bound `k + 1 ≤ α(m, N)` for `k ≥ 2`.
* `unionFind_twoParam_inverseAckermann_pincer`: tight two-parameter `Θ(m · α(m, N))` pincer on
  concrete `UnionFind.run`.
* `not_exists_linear_bound_unionFind`: superlinearity of `UnionFind.run` at every density `q ≥ 1`.
* `runSameList_total_le_linear`: linear `4 * qs.length + n` step bound for pure `same` sequences.

## References

* [CLRS2009]
* [Tarjan1975]
* [Tarjan1979]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.DisjointSet.LowerBound

open Cslib.DataStructure Cslib.DataStructure.DisjointSet

/-! ### 1. Separable Ancestor-Rewiring Colored Pointer Forests -/

/-- Separable colored parent-pointer forest on physical nodes `Fin V` colored by `Fin K`. -/
@[ext]
structure ColoredPointerForest (K V : ℕ) where
  /-- Parent pointer array on physical nodes `Fin V`. -/
  parent : Fin V → Fin V
  /-- Color assignment mapping each physical node to an abstract element of `Fin K`. -/
  col : Fin V → Fin K
  /-- Acyclicity: iterating `parent` `V` times reaches a fixed-point root from every node. -/
  acyclic : ∀ v : Fin V, parent (parent^[V] v) = parent^[V] v

/-- Root-directed chain starting at `v` (with fuel `f`), ending at the reached root. -/
@[expose] def rootChain {K V : ℕ} (F : ColoredPointerForest K V) : ℕ → Fin V → List (Fin V)
  | 0, v => [v]
  | f + 1, v => if F.parent v = v then [v] else v :: rootChain F f (F.parent v)

/-- Count of color-changing parent edges `col u ≠ col w` along a node chain. -/
@[expose] def colorCrossings {K V : ℕ} (col : Fin V → Fin K) : List (Fin V) → ℕ
  | [] => 0
  | [_] => 0
  | u :: (w :: rest) => (if col u = col w then 0 else 1) + colorCrossings col (w :: rest)

/-- `F'` arises from `F` by valid ancestor rewiring along `rootChain F V v`: nodes outside the
chain keep their parent, the root `F.parent^[V] v` remains fixed, and every non-root chain node
re-parents to a strict chain ancestor. -/
@[expose] def IsValidPathRewire {K V : ℕ} (F F' : ColoredPointerForest K V) (v : Fin V) : Prop :=
  F'.col = F.col ∧
  F'.parent (F.parent^[V] v) = F.parent^[V] v ∧
  let chain := rootChain F V v
  (∀ u : Fin V, u ∉ chain → F'.parent u = F.parent u) ∧
  ∀ (i : ℕ) (hi : i + 1 < chain.length),
    ∃ (j : ℕ) (hj : j < chain.length), i < j ∧
      F'.parent (chain[i]'(Nat.lt_of_succ_lt hi)) = chain[j]'hj

/-- Computable parent array produced by full path compression on `rootChain F V v`. -/
@[expose] def fullCompressParent {K V : ℕ} (F : ColoredPointerForest K V)
    (v u : Fin V) : Fin V :=
  if u ∈ rootChain F V v then F.parent^[V] v else F.parent u

/-- Computable parent array of Tarjan–van Leeuwen single-pass path halving along a node chain. -/
@[expose] def pathHalveChain {V : ℕ} (parent : Fin V → Fin V) :
    List (Fin V) → (Fin V → Fin V)
  | u :: _ :: z :: rest => Function.update (pathHalveChain parent (z :: rest)) u z
  | _ => parent

/-- Computable parent array produced by Tarjan–van Leeuwen single-pass path splitting on `v`. -/
@[expose] def pathSplitParent {K V : ℕ} (F : ColoredPointerForest K V)
    (v u : Fin V) : Fin V :=
  if u ∈ rootChain F V v then F.parent (F.parent u) else F.parent u

private theorem measure_iterate_lt {V : ℕ} {p : Fin V → Fin V} {μ : Fin V → ℕ}
    (hstep : ∀ u, p u = u ∨ μ (p u) < μ u) {w : Fin V} (hpw : p w ≠ w) :
    ∀ {k : ℕ}, 1 ≤ k → μ (p^[k] w) < μ w
  | 0, hk => absurd hk (by decide)
  | 1, _ => (hstep w).resolve_left hpw
  | k + 2, _ => by
    have ih := measure_iterate_lt hstep hpw (Nat.succ_pos k)
    rw [Function.iterate_succ_apply']
    rcases hstep (p^[k + 1] w) with hfix | hlt
    · rwa [hfix]
    · exact hlt.trans ih

private theorem acyclic_of_measure {V : ℕ} (p : Fin V → Fin V) (μ : Fin V → ℕ)
    (hstep : ∀ u, p u = u ∨ μ (p u) < μ u) (v : Fin V) :
    p (p^[V] v) = p^[V] v := by
  have hcard : Fintype.card (Fin V) < Fintype.card (Fin (V + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (V + 1) => p^[t.val] v) hcard
  have hex : ∃ a b : ℕ, a < b ∧ b ≤ V ∧ p^[a] v = p^[b] v := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, heq⟩
    · exact ⟨j.val, i.val, hgt, Nat.le_of_lt_succ i.isLt, heq.symm⟩
  obtain ⟨a, b, hab, hbV, hab_eq⟩ := hex
  have hiter : p^[b - a] (p^[a] v) = p^[a] v := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hab)]
    exact hab_eq.symm
  have hfix : p (p^[a] v) = p^[a] v := by
    by_contra hne
    have hlt := measure_iterate_lt hstep hne (Nat.sub_pos_of_lt hab)
    rw [hiter] at hlt
    exact Nat.lt_irrefl _ hlt
  have haV : a ≤ V := (Nat.le_of_lt hab).trans hbV
  have hV : p^[V] v = p^[a] v := by
    have hsplit : ∀ t : ℕ, a ≤ t → p^[t] v = p^[a] v := fun t ht => by
      rw [show t = (t - a) + a by omega, Function.iterate_add_apply,
        Function.iterate_fixed hfix]
    exact hsplit V haV
  rwa [hV]

private theorem eq_self_of_iterate_eq {K V : ℕ} (F : ColoredPointerForest K V) {u : Fin V}
    {k : ℕ} (hk : 1 ≤ k) (h : F.parent^[k] u = u) : F.parent u = u := by
  have hmul : ∀ m : ℕ, F.parent^[m * k] u = u := by
    intro m
    induction m with
    | zero => simp only [Nat.zero_mul, Function.iterate_zero_apply]
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, h]
  have hle : V ≤ V * k := Nat.le_mul_of_pos_right V hk
  have hu : u = F.parent^[V] u :=
    (hmul V).symm.trans <|
      (congrArg (fun n => F.parent^[n] u) (show V * k = (V * k - V) + V by omega)).trans <|
        (Function.iterate_add_apply F.parent (V * k - V) V u).trans <|
          Function.iterate_fixed (F.acyclic u) (V * k - V)
  exact hu.symm ▸ F.acyclic u

private theorem rootChain_length_pos {K V : ℕ} (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V), 0 < (rootChain F f v).length
  | 0, _ => Nat.one_pos
  | _ + 1, v => by
    rw [rootChain]
    split
    · exact Nat.one_pos
    · exact Nat.succ_pos _

private theorem rootChain_getElem_eq_iterate {K V : ℕ} (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V) (i : ℕ) (hi : i < (rootChain F f v).length),
      (rootChain F f v)[i]'hi = F.parent^[i] v
  | 0, v, i, hi => by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rfl
  | f + 1, v, i, hi => by
    unfold rootChain at hi ⊢
    split
    · next hp =>
      rw [ite_eq_left hp] at hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      rfl
    · next hp =>
      rw [ite_eq_right hp] at hi
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.getElem_cons_succ, Function.iterate_succ_apply]
        exact rootChain_getElem_eq_iterate F f (F.parent v) i (Nat.lt_of_succ_lt_succ hi)

private theorem rootChain_step {K V : ℕ} (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V) (i : ℕ) (hi : i + 1 < (rootChain F f v).length),
      F.parent ((rootChain F f v)[i]'(Nat.lt_of_succ_lt hi)) = (rootChain F f v)[i + 1]'hi ∧
      F.parent ((rootChain F f v)[i]'(Nat.lt_of_succ_lt hi)) ≠
        (rootChain F f v)[i]'(Nat.lt_of_succ_lt hi)
  | 0, _, _, hi => by simp only [rootChain, List.length_singleton] at hi; omega
  | f + 1, v, i, hi => by
    by_cases hp : F.parent v = v
    · simp only [rootChain, hp, ↓reduceIte, List.length_singleton] at hi
      omega
    · have hi' : i + 1 < (v :: rootChain F f (F.parent v)).length := by
        simpa only [rootChain, hp, ↓reduceIte] using hi
      simp only [rootChain, hp, ↓reduceIte]
      cases i with
      | zero =>
        have hpos := rootChain_length_pos F f (F.parent v)
        have h0 := rootChain_getElem_eq_iterate F f (F.parent v) 0 hpos
        exact ⟨h0.symm, hp⟩
      | succ i =>
        exact rootChain_step F f (F.parent v) i (Nat.lt_of_succ_lt_succ hi')

private theorem rootChain_last_eq_iterate {K V : ℕ} (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V), F.parent (F.parent^[f] v) = F.parent^[f] v →
      (rootChain F f v)[(rootChain F f v).length - 1]'(Nat.sub_lt
        (rootChain_length_pos F f v) Nat.one_pos) = F.parent^[f] v
  | 0, _, _ => rfl
  | f + 1, v, hfix => by
    by_cases hp : F.parent v = v
    · simp only [rootChain, hp, ↓reduceIte, List.length_singleton, Nat.sub_self,
        List.getElem_cons_zero]
      exact (Function.iterate_fixed hp (f + 1)).symm
    · simp only [rootChain, hp, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
      have hpos := rootChain_length_pos F f (F.parent v)
      have hfix' : F.parent (F.parent^[f] (F.parent v)) = F.parent^[f] (F.parent v) := by
        simpa only [← Function.iterate_succ_apply] using hfix
      have ih := rootChain_last_eq_iterate F f (F.parent v) hfix'
      have hget : ∀ (l : List (Fin V)) (hl : 0 < l.length),
          (v :: l)[l.length]'(Nat.lt_succ_self _) =
            l[l.length - 1]'(Nat.sub_lt hl Nat.one_pos) := by
        intro l hl
        obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, (Nat.sub_add_cancel hl).symm⟩
        simp only [hk, Nat.add_sub_cancel, List.getElem_cons_succ]
      rw [hget _ hpos, ih, ← Function.iterate_succ_apply]

private theorem rootChain_nodup {K V : ℕ} (F : ColoredPointerForest K V) :
    ∀ (f : ℕ) (v : Fin V), (rootChain F f v).Nodup
  | 0, _ => List.nodup_singleton _
  | f + 1, v => by
    rw [rootChain]
    split
    · exact List.nodup_singleton _
    · next hp =>
      refine List.nodup_cons.mpr ⟨fun hmem => hp ?_, rootChain_nodup F f (F.parent v)⟩
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      rw [rootChain_getElem_eq_iterate, ← Function.iterate_succ_apply] at hj_eq
      exact eq_self_of_iterate_eq F (Nat.succ_pos j) hj_eq

private theorem rootChain_indep {K V : ℕ} (F : ColoredPointerForest K V) :
    ∀ (f₁ f₂ : ℕ) (v : Fin V),
      F.parent (F.parent^[f₁] v) = F.parent^[f₁] v →
      F.parent (F.parent^[f₂] v) = F.parent^[f₂] v →
      rootChain F f₁ v = rootChain F f₂ v
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, v, h₁, _ => by
    simp only [Function.iterate_zero_apply] at h₁
    simp only [rootChain, h₁, ↓reduceIte]
  | _ + 1, 0, v, _, h₂ => by
    simp only [Function.iterate_zero_apply] at h₂
    simp only [rootChain, h₂, ↓reduceIte]
  | f₁ + 1, f₂ + 1, v, h₁, h₂ => by
    by_cases hp : F.parent v = v
    · simp only [rootChain, hp, ↓reduceIte]
    · simp only [rootChain, hp, ↓reduceIte, List.cons.injEq, true_and]
      exact rootChain_indep F f₁ f₂ (F.parent v)
        (by simpa only [← Function.iterate_succ_apply] using h₁)
        (by simpa only [← Function.iterate_succ_apply] using h₂)

private theorem rootChain_eq_of_parent_eq {K V : ℕ} (F : ColoredPointerForest K V)
    {v : Fin V} (hp : F.parent v = v) : rootChain F V v = [v] := by
  cases V with
  | zero => exact Fin.elim0 v
  | succ f => simp only [rootChain, hp, ↓reduceIte]

private theorem rootChain_eq_cons_of_ne {K V : ℕ} (F : ColoredPointerForest K V)
    {v : Fin V} (hp : F.parent v ≠ v) :
    rootChain F V v = v :: rootChain F V (F.parent v) := by
  cases V with
  | zero => exact Fin.elim0 v
  | succ f =>
    have hfix : F.parent (F.parent^[f] (F.parent v)) = F.parent^[f] (F.parent v) := by
      simpa only [← Function.iterate_succ_apply] using F.acyclic v
    simp only [rootChain, hp, ↓reduceIte, List.cons.injEq, true_and]
    exact rootChain_indep F f (f + 1) (F.parent v) hfix (F.acyclic (F.parent v))

private theorem rootChain_drop {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V) :
    ∀ (i : ℕ) (hi : i < (rootChain F V v).length),
      rootChain F V ((rootChain F V v)[i]'hi) = (rootChain F V v).drop i
  | 0, hi => by
    rw [List.drop_zero, rootChain_getElem_eq_iterate F V v 0 hi, Function.iterate_zero_apply]
  | i + 1, hi => by
    obtain ⟨hpar, hne⟩ := rootChain_step F V v i hi
    have ih := rootChain_drop F v i (Nat.lt_of_succ_lt hi)
    rw [rootChain_eq_cons_of_ne F hne, hpar, List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hi)] at ih
    exact (List.cons.inj ih).2

private theorem rootChain_parent_independent {K₁ K₂ V : ℕ}
    (F₁ : ColoredPointerForest K₁ V) (F₂ : ColoredPointerForest K₂ V)
    (hp : F₁.parent = F₂.parent) :
    ∀ (f : ℕ) (v : Fin V), rootChain F₁ f v = rootChain F₂ f v
  | 0, _ => rfl
  | f + 1, v => by
    simp only [rootChain, hp, rootChain_parent_independent F₁ F₂ hp f]

private theorem acyclic_of_rewire_spec {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V)
    (p : Fin V → Fin V)
    (hroot : p (F.parent^[V] v) = F.parent^[V] v)
    (hout : ∀ u : Fin V, u ∉ rootChain F V v → p u = F.parent u)
    (hin : ∀ (i : ℕ) (hi : i + 1 < (rootChain F V v).length),
      ∃ (j : ℕ) (hj : j < (rootChain F V v).length), i < j ∧
        p ((rootChain F V v)[i]'(Nat.lt_of_succ_lt hi)) = (rootChain F V v)[j]'hj) :
    ∀ u : Fin V, p (p^[V] u) = p^[V] u := by
  refine acyclic_of_measure p (fun u => (rootChain F V u).length) fun u => ?_
  by_cases hu : u ∈ rootChain F V v
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    by_cases hi1 : i + 1 < (rootChain F V v).length
    · obtain ⟨j, hj, hij, hpij⟩ := hin i hi1
      refine Or.inr ?_
      rw [hpij, rootChain_drop F v j hj, rootChain_drop F v i hi, List.length_drop,
        List.length_drop]
      omega
    · have hilast : i = (rootChain F V v).length - 1 := by omega
      subst hilast
      rw [rootChain_last_eq_iterate F V v (F.acyclic v)]
      exact Or.inl hroot
  · rw [hout u hu]
    by_cases hp : F.parent u = u
    · exact Or.inl hp
    · refine Or.inr ?_
      conv_rhs => rw [rootChain_eq_cons_of_ne F hp]
      exact Nat.lt_succ_self _

private theorem pathHalveChain_of_notMem {V : ℕ} (parent : Fin V → Fin V) :
    ∀ (l : List (Fin V)) {u : Fin V}, u ∉ l → pathHalveChain parent l u = parent u
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | a :: b :: z :: rest, u, hu => by
    have hua : u ≠ a := fun h => hu (List.mem_cons.mpr (Or.inl h))
    have huz : u ∉ z :: rest := fun h =>
      hu (List.mem_cons_of_mem a (List.mem_cons_of_mem b h))
    rw [pathHalveChain, Function.update_of_ne hua]
    exact pathHalveChain_of_notMem parent (z :: rest) huz

private theorem pathHalveChain_last {V : ℕ} (parent : Fin V → Fin V) :
    ∀ (l : List (Fin V)) (hpos : 0 < l.length), l.Nodup →
      pathHalveChain parent l (l[l.length - 1]'(Nat.sub_lt hpos Nat.one_pos)) =
        parent (l[l.length - 1]'(Nat.sub_lt hpos Nat.one_pos))
  | [], hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | a :: b :: z :: rest, _, hnd => by
    have hnd_a : a ∉ b :: z :: rest := (List.nodup_cons.mp hnd).1
    have hnd_z : (z :: rest).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    have hlast_eq : (a :: b :: z :: rest)[rest.length + 2] = (z :: rest)[rest.length] := rfl
    have hne : (z :: rest)[rest.length] ≠ a := fun heq =>
      hnd_a (List.mem_cons_of_mem b (heq ▸ List.getElem_mem _))
    change Function.update (pathHalveChain parent (z :: rest)) a z
        ((a :: b :: z :: rest)[rest.length + 2]) =
      parent ((a :: b :: z :: rest)[rest.length + 2])
    rw [hlast_eq, Function.update_of_ne hne]
    exact pathHalveChain_last parent (z :: rest) (Nat.succ_pos _) hnd_z

private theorem pathHalveChain_step {V : ℕ} (parent : Fin V → Fin V) :
    ∀ (l : List (Fin V)), l.Nodup →
      (∀ (k : ℕ) (hk : k + 1 < l.length), parent (l[k]'(Nat.lt_of_succ_lt hk)) = l[k + 1]'hk) →
      ∀ (i : ℕ) (hi : i + 1 < l.length),
        ∃ (j : ℕ) (hj : j < l.length), i < j ∧
          pathHalveChain parent l (l[i]'(Nat.lt_of_succ_lt hi)) = l[j]'hj
  | [], _, _, _, hi => by simp only [List.length_nil] at hi; omega
  | [_], _, _, _, hi => by simp only [List.length_singleton] at hi; omega
  | [a, b], _, hstep, i, hi => by
    have hi0 : i = 0 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    subst hi0
    exact ⟨1, Nat.lt_succ_self 1, Nat.one_pos, hstep 0 (Nat.lt_succ_self 1)⟩
  | a :: b :: z :: rest, hnd, hstep, i, hi => by
    obtain ⟨ha, hnd1⟩ := List.nodup_cons.mp hnd
    obtain ⟨hb, hnd2⟩ := List.nodup_cons.mp hnd1
    cases i with
    | zero =>
      exact ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)), by decide, by
        simp only [List.getElem_cons_zero, pathHalveChain, Function.update_self,
          List.getElem_cons_succ]⟩
    | succ i =>
      cases i with
      | zero =>
        have hba : b ≠ a := fun h => ha (h ▸ List.mem_cons_self)
        refine ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)), by decide, ?_⟩
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, pathHalveChain,
          Function.update_of_ne hba, pathHalveChain_of_notMem parent (z :: rest) hb]
        exact hstep 1 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)))
      | succ k =>
        have hk : k + 1 < (z :: rest).length := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
        have hstep' : ∀ (m : ℕ) (hm : m + 1 < (z :: rest).length),
            parent ((z :: rest)[m]'(Nat.lt_of_succ_lt hm)) = (z :: rest)[m + 1]'hm := fun m hm =>
          hstep (m + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ hm))
        obtain ⟨j', hj', hkj', heq⟩ := pathHalveChain_step parent (z :: rest) hnd2 hstep' k hk
        have hne : (z :: rest)[k]'(Nat.lt_of_succ_lt hk) ≠ a := fun h =>
          ha (List.mem_cons_of_mem b (h ▸ List.getElem_mem _))
        refine ⟨j' + 2, Nat.succ_lt_succ (Nat.succ_lt_succ hj'),
          Nat.succ_lt_succ (Nat.succ_lt_succ hkj'), ?_⟩
        simp only [List.getElem_cons_succ, pathHalveChain, Function.update_of_ne hne, heq]

private theorem fullCompressParent_valid_aux {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V) :
    fullCompressParent F v (F.parent^[V] v) = F.parent^[V] v ∧
    (∀ u : Fin V, u ∉ rootChain F V v → fullCompressParent F v u = F.parent u) ∧
    ∀ (i : ℕ) (hi : i + 1 < (rootChain F V v).length),
      ∃ (j : ℕ) (hj : j < (rootChain F V v).length), i < j ∧
        fullCompressParent F v ((rootChain F V v)[i]'(Nat.lt_of_succ_lt hi)) =
          (rootChain F V v)[j]'hj := by
  have hlast := rootChain_last_eq_iterate F V v (F.acyclic v)
  have hroot_mem : F.parent^[V] v ∈ rootChain F V v := hlast ▸ List.getElem_mem _
  refine ⟨by simp only [fullCompressParent, hroot_mem, ↓reduceIte],
    fun u hu => by simp only [fullCompressParent, hu, ↓reduceIte], fun i hi => ?_⟩
  have hmem : (rootChain F V v)[i]'(Nat.lt_of_succ_lt hi) ∈ rootChain F V v := List.getElem_mem _
  exact ⟨(rootChain F V v).length - 1, Nat.sub_lt (rootChain_length_pos F V v) Nat.one_pos,
    by omega, by simp only [fullCompressParent, hmem, ↓reduceIte, hlast]⟩

private theorem fullCompressParent_acyclic {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V) :
    ∀ u : Fin V, fullCompressParent F v ((fullCompressParent F v)^[V] u) =
      (fullCompressParent F v)^[V] u := by
  obtain ⟨hr, hout, hin⟩ := fullCompressParent_valid_aux F v
  exact acyclic_of_rewire_spec F v (fullCompressParent F v) hr hout hin

private theorem pathHalveChain_valid_aux {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V) :
    pathHalveChain F.parent (rootChain F V v) (F.parent^[V] v) = F.parent^[V] v ∧
    (∀ u : Fin V, u ∉ rootChain F V v →
      pathHalveChain F.parent (rootChain F V v) u = F.parent u) ∧
    ∀ (i : ℕ) (hi : i + 1 < (rootChain F V v).length),
      ∃ (j : ℕ) (hj : j < (rootChain F V v).length), i < j ∧
        pathHalveChain F.parent (rootChain F V v)
          ((rootChain F V v)[i]'(Nat.lt_of_succ_lt hi)) = (rootChain F V v)[j]'hj := by
  have hnd := rootChain_nodup F V v
  have hlast := rootChain_last_eq_iterate F V v (F.acyclic v)
  have hroot : pathHalveChain F.parent (rootChain F V v) (F.parent^[V] v) = F.parent^[V] v := by
    rw [← hlast, pathHalveChain_last F.parent (rootChain F V v) (rootChain_length_pos F V v) hnd,
      hlast]
    exact F.acyclic v
  exact ⟨hroot, fun u hu => pathHalveChain_of_notMem F.parent (rootChain F V v) hu,
    pathHalveChain_step F.parent (rootChain F V v) hnd fun k hk => (rootChain_step F V v k hk).1⟩

private theorem pathHalveChain_acyclic {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V) :
    ∀ u : Fin V,
      pathHalveChain F.parent (rootChain F V v)
        ((pathHalveChain F.parent (rootChain F V v))^[V] u) =
        (pathHalveChain F.parent (rootChain F V v))^[V] u := by
  obtain ⟨hr, hout, hin⟩ := pathHalveChain_valid_aux F v
  exact acyclic_of_rewire_spec F v _ hr hout hin

private theorem pathSplitParent_valid_aux {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V) :
    pathSplitParent F v (F.parent^[V] v) = F.parent^[V] v ∧
    (∀ u : Fin V, u ∉ rootChain F V v → pathSplitParent F v u = F.parent u) ∧
    ∀ (i : ℕ) (hi : i + 1 < (rootChain F V v).length),
      ∃ (j : ℕ) (hj : j < (rootChain F V v).length), i < j ∧
        pathSplitParent F v ((rootChain F V v)[i]'(Nat.lt_of_succ_lt hi)) =
          (rootChain F V v)[j]'hj := by
  have hroot : pathSplitParent F v (F.parent^[V] v) = F.parent^[V] v := by
    simp only [pathSplitParent, F.acyclic v, ite_self]
  refine ⟨hroot, fun u hu => by simp only [pathSplitParent, hu, ↓reduceIte], fun i hi => ?_⟩
  have hmem : (rootChain F V v)[i]'(Nat.lt_of_succ_lt hi) ∈ rootChain F V v := List.getElem_mem _
  have h1 := (rootChain_step F V v i hi).1
  by_cases hi2 : i + 2 < (rootChain F V v).length
  · refine ⟨i + 2, hi2, by omega, ?_⟩
    simp only [pathSplitParent, hmem, ↓reduceIte, h1, (rootChain_step F V v (i + 1) hi2).1]
  · have hilast : i + 1 = (rootChain F V v).length - 1 := by omega
    refine ⟨i + 1, hi, Nat.lt_succ_self i, ?_⟩
    simp only [pathSplitParent, hmem, ↓reduceIte, h1]
    have heq : (rootChain F V v)[i + 1]'hi = F.parent^[V] v := by
      simpa only [← hilast] using rootChain_last_eq_iterate F V v (F.acyclic v)
    rw [heq]
    exact F.acyclic v

private theorem pathSplitParent_acyclic {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V) :
    ∀ u : Fin V, pathSplitParent F v ((pathSplitParent F v)^[V] u) =
      (pathSplitParent F v)^[V] u := by
  obtain ⟨hr, hout, hin⟩ := pathSplitParent_valid_aux F v
  exact acyclic_of_rewire_spec F v (pathSplitParent F v) hr hout hin

/-- Full path compression, path halving, and path splitting each preserve acyclicity and satisfy
`IsValidPathRewire` with their exact computable parent arrays. -/
theorem exists_standardCompressions_valid {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V) :
    (∃ F' : ColoredPointerForest K V,
      F'.parent = fullCompressParent F v ∧ IsValidPathRewire F F' v) ∧
    (∃ F' : ColoredPointerForest K V,
      F'.parent = pathHalveChain F.parent (rootChain F V v) ∧ IsValidPathRewire F F' v) ∧
    (∃ F' : ColoredPointerForest K V,
      F'.parent = pathSplitParent F v ∧ IsValidPathRewire F F' v) :=
  ⟨⟨⟨fullCompressParent F v, F.col, fullCompressParent_acyclic F v⟩, rfl, rfl,
      fullCompressParent_valid_aux F v⟩,
   ⟨⟨pathHalveChain F.parent (rootChain F V v), F.col, pathHalveChain_acyclic F v⟩, rfl, rfl,
      pathHalveChain_valid_aux F v⟩,
   ⟨⟨pathSplitParent F v, F.col, pathSplitParent_acyclic F v⟩, rfl, rfl,
      pathSplitParent_valid_aux F v⟩⟩

private theorem colorCrossings_map_le {K₁ K₂ V : ℕ} (col : Fin V → Fin K₁) (g : Fin K₁ → Fin K₂) :
    ∀ l : List (Fin V), colorCrossings (g ∘ col) l ≤ colorCrossings col l
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 0
  | u :: w :: rest => by
    simp only [colorCrossings, Function.comp_apply]
    have ih := colorCrossings_map_le col g (w :: rest)
    by_cases h : col u = col w
    · simp only [h, ↓reduceIte, Nat.zero_add, ih]
    · split <;> omega

private theorem colorCrossings_congr_on {K₁ K₂ V : ℕ} (c₁ : Fin V → Fin K₁) (c₂ : Fin V → Fin K₂) :
    ∀ {l : List (Fin V)},
      (∀ u ∈ l, ∀ w ∈ l, c₁ u = c₁ w ↔ c₂ u = c₂ w) →
      colorCrossings c₁ l = colorCrossings c₂ l
  | [], _ => rfl
  | [_], _ => rfl
  | u :: w :: rest, h => by
    have huw : c₁ u = c₁ w ↔ c₂ u = c₂ w :=
      h u List.mem_cons_self w (List.mem_cons_of_mem u List.mem_cons_self)
    have htail := colorCrossings_congr_on c₁ c₂ (l := w :: rest) fun a ha b hb =>
      h a (List.mem_cons_of_mem u ha) b (List.mem_cons_of_mem u hb)
    simp only [colorCrossings, huw, htail]

private theorem colorCrossings_coarse_chain_aux {K₁ K₂ V : ℕ} (parent : Fin V → Fin V)
    (col : Fin V → Fin K₁) (g : Fin K₁ → Fin K₂) (c₀ : Fin K₁)
    (hlocal : ∀ u : Fin V, col u = c₀ → g (col (parent u)) = g c₀) :
    ∀ (l : List (Fin V)) (hpos : 0 < l.length),
      (∀ (k : ℕ) (hk : k + 1 < l.length), parent (l[k]'(Nat.lt_of_succ_lt hk)) = l[k + 1]'hk) →
      col (l[0]'hpos) = c₀ →
      col (l[l.length - 1]'(Nat.sub_lt hpos Nat.one_pos)) ≠ c₀ →
      colorCrossings (g ∘ col) l + 1 ≤ colorCrossings col l
  | [], hpos, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | [_], _, _, h0, hlast => absurd h0 hlast
  | u :: w :: rest, _, hstep, h0, hlast => by
    simp only [List.getElem_cons_zero] at h0
    have hw : parent u = w := hstep 0 (Nat.succ_lt_succ (Nat.succ_pos _))
    by_cases hcw : col w = c₀
    · have ih := colorCrossings_coarse_chain_aux parent col g c₀ hlocal (w :: rest)
        (Nat.succ_pos _) (fun k hk => hstep (k + 1) (Nat.succ_lt_succ hk)) hcw
        (by simpa only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] using hlast)
      have heq : col u = col w := h0.trans hcw.symm
      simpa only [colorCrossings, Function.comp_apply, heq, ↓reduceIte, Nat.zero_add] using ih
    · have hne : col u ≠ col w := fun h => hcw (h.symm.trans h0)
      have hgeq : g (col u) = g (col w) := by
        rw [h0, ← hw, hlocal u h0]
      have hmono := colorCrossings_map_le col g (w :: rest)
      simp only [colorCrossings, Function.comp_apply, hgeq, hne, ↓reduceIte]
      omega

/-- **Pointwise Coarsened-Coloring Star-Lift Lemma:** when every node of fine color `F.col v` has
its parent in the same coarse `blockSize`-block while the root of `v` has a distinct fine color,
fine color crossings exceed coarse block crossings by at least `1`. -/
theorem colorCrossings_coarse_add_one_le {numBlocks blockSize V : ℕ}
    (F : ColoredPointerForest (numBlocks * blockSize) V) (v : Fin V)
    (hlocal : ∀ u : Fin V, F.col u = F.col v →
      (F.col (F.parent u)).val / blockSize = (F.col v).val / blockSize)
    (hne_root : F.col (F.parent^[V] v) ≠ F.col v) :
    let coarseCol : Fin V → Fin numBlocks := fun u =>
      ⟨(F.col u).val / blockSize,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm blockSize numBlocks]; exact (F.col u).isLt)⟩
    colorCrossings coarseCol (rootChain F V v) + 1 ≤ colorCrossings F.col (rootChain F V v) := by
  let g : Fin (numBlocks * blockSize) → Fin numBlocks := fun c =>
    ⟨c.val / blockSize,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm blockSize numBlocks]; exact c.isLt)⟩
  refine colorCrossings_coarse_chain_aux F.parent F.col g (F.col v)
    (fun u hu => Fin.ext (hlocal u hu)) (rootChain F V v) (rootChain_length_pos F V v)
    (fun k hk => (rootChain_step F V v k hk).1) ?_ ?_
  · rw [rootChain_getElem_eq_iterate, Function.iterate_zero_apply]
  · rwa [rootChain_last_eq_iterate F V v (F.acyclic v)]

/-! ### 2. Primitive-Recursive Hard Schedule `hardRank k d` and Universal `k * M` Bound -/

/-- Primitive-recursive log-size `hardRank k d` (`2 ^ hardRank k d` colors). -/
@[expose] def hardRank : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, d => 2 * d
  | _ + 2, 0 => 2
  | k + 2, d + 1 =>
    let s := hardRank (k + 2) d
    s + hardRank (k + 1) (2 ^ (s - 2))

/-- Exact find-query count `d * 2 ^ hardRank k d / 4 ^ (k - 1)` of level `(k, d)`. -/
@[expose] def hardFindCount (k d : ℕ) : ℕ :=
  d * 2 ^ hardRank k d / 4 ^ (k - 1)

/-- Memoryless-on-forest-state adversarial policy packaging a root-link tie-breaker (function of
current parent pointers) and a strict-ancestor find-path rewirer (`IsValidPathRewire`). Compared
with general separable pointer machines in [Tarjan1979], this restricts restructuring to ancestor
rewiring without auxiliary state; note `hardSchedule_aux` only links equal-size, equal-rank
components so rank/size heuristics always encounter ties. -/
structure AdversaryPolicy (K V : ℕ) where
  /-- Tie-breaker given current parent pointers and two distinct component roots. -/
  firstWins : (Fin V → Fin V) → Fin V → Fin V → Bool
  /-- Find-path ancestor rewirer applied whenever node `v` is queried. -/
  rewire : ColoredPointerForest K V → Fin V → ColoredPointerForest K V
  /-- Every rewiring step satisfies `IsValidPathRewire`. -/
  valid_rewire : ∀ F v, IsValidPathRewire F (rewire F v) v

/-- Operational trace of root links (governed by `pol.firstWins`) and find queries (governed by
`pol.rewire`), recording exact query count and total `colorCrossings` traversed. -/
inductive IsValidForestExec {K V : ℕ} (pol : AdversaryPolicy K V) :
    ColoredPointerForest K V → ColoredPointerForest K V → ℕ → ℕ → Prop
  /-- Empty execution with `0` queries and `0` color crossings. -/
  | refl (F : ColoredPointerForest K V) : IsValidForestExec pol F F 0 0
  /-- Link two distinct current roots according to `pol.firstWins F.parent r₁ r₂`. -/
  | link {F F₁ F₂ : ColoredPointerForest K V} {r₁ r₂ : Fin V} {q c : ℕ}
      (hr₁ : F.parent r₁ = r₁) (hr₂ : F.parent r₂ = r₂) (hne : r₁ ≠ r₂)
      (hcol : F₁.col = F.col)
      (hpar : F₁.parent = if pol.firstWins F.parent r₁ r₂ then Function.update F.parent r₂ r₁
        else Function.update F.parent r₁ r₂)
      (hrest : IsValidForestExec pol F₁ F₂ q c) :
      IsValidForestExec pol F F₂ q c
  /-- Query `v`, charging `colorCrossings F.col (rootChain F V v)` and rewiring via `pol.rewire`. -/
  | find {F F₂ : ColoredPointerForest K V} (v : Fin V) {q c : ℕ}
      (hrest : IsValidForestExec pol (pol.rewire F v) F₂ q c) :
      IsValidForestExec pol F F₂ (q + 1) (colorCrossings F.col (rootChain F V v) + c)

@[simp] private theorem hardRank_zero (d : ℕ) : hardRank 0 d = 0 := by rw [hardRank]

@[simp] private theorem hardRank_one (d : ℕ) : hardRank 1 d = 2 * d := by rw [hardRank]

@[simp] private theorem hardRank_succ_succ_zero (k : ℕ) : hardRank (k + 2) 0 = 2 := by
  rw [hardRank]

@[simp] private theorem hardRank_succ_succ_succ (k d : ℕ) :
    hardRank (k + 2) (d + 1) =
      hardRank (k + 2) d + hardRank (k + 1) (2 ^ (hardRank (k + 2) d - 2)) := by
  rw [hardRank]

private theorem two_le_hardRank_succ_succ (k : ℕ) : ∀ d : ℕ, 2 ≤ hardRank (k + 2) d
  | 0 => by simp only [hardRank_succ_succ_zero, le_refl]
  | d + 1 => by
    rw [hardRank_succ_succ_succ]
    exact (two_le_hardRank_succ_succ k d).trans (Nat.le_add_right _ _)

private theorem hardRank_mono_right : ∀ (k : ℕ), Monotone (hardRank k)
  | 0 => fun _ _ _ => by simp only [hardRank_zero, le_refl]
  | 1 => fun _ _ h => by simp only [hardRank_one]; exact Nat.mul_le_mul_left 2 h
  | k + 2 => monotone_nat_of_le_succ fun d => by
    rw [hardRank_succ_succ_succ]
    exact Nat.le_add_right _ _

private theorem two_mul_le_hardRank :
    ∀ {k d : ℕ}, 1 ≤ k → 1 ≤ d → 2 * k ≤ hardRank k d
  | 0, _, hk, _ => absurd hk (by decide)
  | 1, d, _, hd => by rw [hardRank_one]; exact Nat.mul_le_mul_left 2 hd
  | k + 2, d + 1, _, _ => by
    have h1 : 2 * (k + 2) ≤ hardRank (k + 2) 1 := by
      have ih := two_mul_le_hardRank (k := k + 1) (d := 1) (Nat.succ_pos k) (Nat.le_refl 1)
      simp only [hardRank_succ_succ_succ, hardRank_succ_succ_zero, Nat.sub_self, Nat.pow_zero]
      omega
    exact h1.trans (hardRank_mono_right (k + 2) (Nat.succ_le_succ (Nat.zero_le d)))

private theorem four_pow_dvd_two_pow_hardRank {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    4 ^ (k - 1) ∣ 2 ^ hardRank k d := by
  have hle : 2 * (k - 1) ≤ hardRank k d := by
    have h := two_mul_le_hardRank hk hd
    omega
  have h4 : 4 ^ (k - 1) = 2 ^ (2 * (k - 1)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  rw [h4]
  exact Nat.pow_dvd_pow 2 hle

private theorem hardFindCount_succ_succ_succ (k d : ℕ) :
    let s := hardRank (k + 2) d
    let b := 2 ^ (s - 2)
    2 ^ hardRank (k + 1) b * hardFindCount (k + 2) d + hardFindCount (k + 1) b =
      hardFindCount (k + 2) (d + 1) := by
  intro s b
  have hs : 2 ≤ s := two_le_hardRank_succ_succ k d
  have hb_pos : 1 ≤ b := Nat.one_le_pow _ 2 (by decide)
  have hS_eq : 2 ^ s = 4 * b := by
    rw [show s = 2 + (s - 2) by omega, Nat.pow_add]
  set K := 2 ^ hardRank (k + 1) b
  obtain ⟨qK, hqK⟩ := show 4 ^ k ∣ K by
    simpa only [Nat.add_sub_cancel] using
      four_pow_dvd_two_pow_hardRank (k := k + 1) (d := b) (Nat.succ_pos k) hb_pos
  have h4pos : 0 < 4 ^ (k + 1) := Nat.pow_pos (by decide)
  have hpow_add : 2 ^ hardRank (k + 2) (d + 1) = 2 ^ s * K := by
    rw [hardRank_succ_succ_succ]
    exact Nat.pow_add 2 s _
  have hSK_mul : 2 ^ s * K = 4 ^ (k + 1) * (b * qK) := by
    calc 2 ^ s * K = 4 * b * (4 ^ k * qK) := by rw [hS_eq, hqK]
      _ = 4 * (b * (4 ^ k * qK)) := Nat.mul_assoc 4 b _
      _ = 4 * (4 ^ k * (b * qK)) := by rw [Nat.mul_left_comm b (4 ^ k) qK]
      _ = 4 * 4 ^ k * (b * qK) := (Nat.mul_assoc 4 (4 ^ k) _).symm
      _ = 4 ^ (k + 1) * (b * qK) := by rw [Nat.pow_succ']
  have hout : hardFindCount (k + 1) b = b * qK := by
    simp only [hardFindCount, Nat.add_sub_cancel]
    change b * K / 4 ^ k = b * qK
    rw [hqK, ← Nat.mul_assoc, Nat.mul_comm b (4 ^ k), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  have hin : K * hardFindCount (k + 2) d = d * (b * qK) := by
    cases d with
    | zero => simp [hardFindCount]
    | succ d' =>
      obtain ⟨qS, hqS⟩ := show 4 ^ (k + 1) ∣ 2 ^ s from
        four_pow_dvd_two_pow_hardRank (k := k + 2) (d := d' + 1) (by omega) (Nat.succ_pos d')
      have hdivS : hardFindCount (k + 2) (d' + 1) = (d' + 1) * qS := by
        simp only [hardFindCount, show k + 2 - 1 = k + 1 by omega]
        change (d' + 1) * 2 ^ s / 4 ^ (k + 1) = (d' + 1) * qS
        rw [hqS, ← Nat.mul_assoc, Nat.mul_comm (d' + 1) (4 ^ (k + 1)), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ h4pos]
      have hqSK : qS * K = b * qK := Nat.eq_of_mul_eq_mul_left h4pos (by
        rw [← hSK_mul, hqS, Nat.mul_assoc])
      rw [hdivS, Nat.mul_left_comm, Nat.mul_comm K qS, hqSK]
  have hrhs : hardFindCount (k + 2) (d + 1) = (d + 1) * (b * qK) := by
    simp only [hardFindCount, show k + 2 - 1 = k + 1 by omega, hpow_add]
    rw [hSK_mul, ← Nat.mul_assoc, Nat.mul_comm (d + 1) (4 ^ (k + 1)), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ h4pos]
  rw [hin, hout, hrhs, Nat.add_mul, Nat.one_mul]

private theorem rewire_iterate_root_eq {K V : ℕ} {F F' : ColoredPointerForest K V} {v : Fin V}
    (hrw : IsValidPathRewire F F' v) :
    ∀ u : Fin V, F'.parent^[V] u = F.parent^[V] u := by
  obtain ⟨_, hroot, hout, hin⟩ := hrw
  suffices ∀ (m : ℕ) (u : Fin V), (rootChain F V u).length ≤ m →
      F'.parent^[V] u = F.parent^[V] u from fun u => this _ u (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro u hle
    exact absurd (rootChain_length_pos F V u) (Nat.not_lt_of_ge hle)
  | succ m ih =>
    intro u hle
    have hstep_iter : ∀ (G : ColoredPointerForest K V) (x : Fin V),
        G.parent^[V] (G.parent x) = G.parent^[V] x := fun G x => by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', G.acyclic x]
    by_cases hu : u ∈ rootChain F V v
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      by_cases hi1 : i + 1 < (rootChain F V v).length
      · obtain ⟨j, hj, hij, hpij⟩ := hin i hi1
        have hlen_i : (rootChain F V ((rootChain F V v)[i]'hi)).length =
            (rootChain F V v).length - i := by
          rw [rootChain_drop, List.length_drop]
        have hlen_j : (rootChain F V ((rootChain F V v)[j]'hj)).length ≤ m := by
          rw [rootChain_drop, List.length_drop]
          omega
        have hchain_rt : ∀ (t : ℕ) (ht : t < (rootChain F V v).length),
            F.parent^[V] ((rootChain F V v)[t]'ht) = F.parent^[V] v := by
          intro t ht
          rw [rootChain_getElem_eq_iterate, ← Function.iterate_add_apply,
            show V + t = t + V from Nat.add_comm V t, Function.iterate_add_apply,
            Function.iterate_fixed (F.acyclic v)]
        rw [← hstep_iter F', hpij, ih _ hlen_j, hchain_rt j hj, hchain_rt i hi]
      · have hilast : i = (rootChain F V v).length - 1 := by omega
        subst hilast
        rw [rootChain_last_eq_iterate F V v (F.acyclic v),
          Function.iterate_fixed hroot, Function.iterate_fixed (F.acyclic v)]
    · have hpu := hout u hu
      by_cases hp : F.parent u = u
      · rw [Function.iterate_fixed (hpu.trans hp), Function.iterate_fixed hp]
      · have hlen' : (rootChain F V (F.parent u)).length ≤ m := by
          rw [rootChain_eq_cons_of_ne F hp, List.length_cons] at hle
          omega
        rw [← hstep_iter F', hpu, ih _ hlen', hstep_iter F]

private theorem chain_mem_closed {K V : ℕ} (F : ColoredPointerForest K V) {S : Fin V → Prop}
    (hclosed : ∀ u, S u → S (F.parent u)) {v : Fin V} (hv : S v)
    {u : Fin V} (hu : u ∈ rootChain F V v) : S u := by
  have hiter : ∀ t : ℕ, S (F.parent^[t] v) := by
    intro t
    induction t with
    | zero => exact hv
    | succ t ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  rw [rootChain_getElem_eq_iterate]
  exact hiter i

private theorem rewire_notMem_of_no_enter {K V : ℕ} {α : Type}
    (F : ColoredPointerForest K V) (f : Fin K → α) (c₀ : α)
    (hno : ∀ x : Fin V, f (F.col x) ≠ c₀ → f (F.col (F.parent x)) ≠ c₀)
    {v : Fin V} (hv : f (F.col v) ≠ c₀) {u : Fin V} (hu : u ∈ rootChain F V v) :
    f (F.col u) ≠ c₀ :=
  chain_mem_closed F hno hv hu

private theorem rewire_no_enter {K V : ℕ} {α : Type} {F F' : ColoredPointerForest K V}
    {v : Fin V} (hrw : IsValidPathRewire F F' v) (f : Fin K → α) (c₀ : α)
    (hno : ∀ x : Fin V, f (F.col x) ≠ c₀ → f (F.col (F.parent x)) ≠ c₀) :
    ∀ x : Fin V, f (F'.col x) ≠ c₀ → f (F'.col (F'.parent x)) ≠ c₀ := by
  obtain ⟨hcol, hroot, hout, hin⟩ := hrw
  rw [hcol]
  intro x hx
  by_cases hmem : x ∈ rootChain F V v
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    by_cases hi1 : i + 1 < (rootChain F V v).length
    · obtain ⟨j, hj, hij, hpij⟩ := hin i hi1
      rw [hpij, rootChain_getElem_eq_iterate]
      have hiter : ∀ t : ℕ, f (F.col (F.parent^[i + t] v)) ≠ c₀ := by
        intro t
        induction t with
        | zero => simpa only [Nat.add_zero, ← rootChain_getElem_eq_iterate F V v i hi] using hx
        | succ t iht =>
          rw [Nat.add_succ, Function.iterate_succ_apply']
          exact hno _ iht
      simpa only [show i + (j - i) = j by omega] using hiter (j - i)
    · have hilast : i = (rootChain F V v).length - 1 := by omega
      subst hilast
      have heq := rootChain_last_eq_iterate F V v (F.acyclic v)
      rw [heq, hroot, ← heq]
      exact hx
  · rw [hout x hmem]
    exact hno x hx

private theorem linkParent_acyclic_of_roots {K V : ℕ} (F : ColoredPointerForest K V)
    {win lose : Fin V} (hwin : F.parent win = win) (hlose : F.parent lose = lose)
    (hne : win ≠ lose) :
    ∀ u : Fin V,
      Function.update F.parent lose win ((Function.update F.parent lose win)^[V] u) =
        (Function.update F.parent lose win)^[V] u := by
  have hposV : 1 ≤ V := Nat.one_le_of_lt win.isLt
  refine acyclic_of_measure (Function.update F.parent lose win)
    (fun u => (rootChain F V u).length + if F.parent^[V] u = lose then V else 0) fun u => ?_
  by_cases hul : u = lose
  · subst hul
    refine Or.inr ?_
    simp only [Function.update_self, Function.iterate_fixed hwin V,
      Function.iterate_fixed hlose V, hne, ↓reduceIte, Nat.add_zero,
      rootChain_eq_of_parent_eq F hwin, List.length_singleton]
    have hlen := rootChain_length_pos F V u
    omega
  · rw [Function.update_of_ne hul]
    by_cases hpu : F.parent u = u
    · exact Or.inl hpu
    · refine Or.inr ?_
      have hrt : F.parent^[V] (F.parent u) = F.parent^[V] u := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', F.acyclic u]
      rw [hrt]
      conv_rhs => rw [rootChain_eq_cons_of_ne F hpu]
      simp only [List.length_cons]
      omega

private theorem linkParent_iterate_root {K V : ℕ} (F F' : ColoredPointerForest K V)
    {win lose : Fin V} (hwin : F.parent win = win) (hlose : F.parent lose = lose)
    (hne : win ≠ lose) (hpar : F'.parent = Function.update F.parent lose win) :
    ∀ u : Fin V, F'.parent^[V] u = if F.parent^[V] u = lose then win else F.parent^[V] u := by
  have hwin' : F'.parent win = win := by
    rw [hpar, Function.update_of_ne hne, hwin]
  have hlose' : F'.parent lose = win := by
    rw [hpar, Function.update_self]
  suffices ∀ (m : ℕ) (u : Fin V), (rootChain F V u).length ≤ m →
      F'.parent^[V] u = if F.parent^[V] u = lose then win else F.parent^[V] u from
    fun u => this _ u (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro u hle
    exact absurd (rootChain_length_pos F V u) (Nat.not_lt_of_ge hle)
  | succ m ih =>
    intro u hle
    by_cases hul : u = lose
    · subst hul
      cases V with
      | zero => exact Fin.elim0 u
      | succ f =>
        rw [Function.iterate_succ_apply, hlose', Function.iterate_fixed hwin',
          Function.iterate_fixed hlose, ite_eq_left rfl]
    · have hpu' : F'.parent u = F.parent u := by rw [hpar, Function.update_of_ne hul]
      by_cases hpu : F.parent u = u
      · rw [Function.iterate_fixed (hpu'.trans hpu), Function.iterate_fixed hpu,
          ite_eq_right hul]
      · have hlen' : (rootChain F V (F.parent u)).length ≤ m := by
          rw [rootChain_eq_cons_of_ne F hpu, List.length_cons] at hle
          omega
        have hstep' : F'.parent^[V] u = F'.parent^[V] (F'.parent u) := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', F'.acyclic u]
        have hstep : F.parent^[V] (F.parent u) = F.parent^[V] u := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', F.acyclic u]
        rw [hstep', hpu', ih _ hlen', hstep]

/-- Rich execution trace recording active root pool `R`, ghost union-by-rank array `grk`,
link count, exact queried-node list, and total `colorCrossings`. -/
private inductive ForestTrace {K V : ℕ} (pol : AdversaryPolicy K V) (R : Fin V → Prop) :
    ColoredPointerForest K V → (Fin V → ℕ) → ColoredPointerForest K V → (Fin V → ℕ) →
    ℕ → List (Fin V) → ℕ → Prop
  | refl (F : ColoredPointerForest K V) (grk : Fin V → ℕ) :
      ForestTrace pol R F grk F grk 0 [] 0
  | link {F F₁ F₂ : ColoredPointerForest K V} {grk grk₂ : Fin V → ℕ}
      {r₁ r₂ : Fin V} {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
      (hR₁ : R r₁) (hR₂ : R r₂)
      (hr₁ : F.parent r₁ = r₁) (hr₂ : F.parent r₂ = r₂) (hne : r₁ ≠ r₂)
      (hgrk : grk r₁ = grk r₂) (hcol : F₁.col = F.col)
      (hpar : F₁.parent = if pol.firstWins F.parent r₁ r₂ then Function.update F.parent r₂ r₁
        else Function.update F.parent r₁ r₂)
      (hrest : ForestTrace pol R F₁
        (let w := if pol.firstWins F.parent r₁ r₂ then r₁ else r₂
         Function.update grk w (grk w + 1)) F₂ grk₂ nl qs c) :
      ForestTrace pol R F grk F₂ grk₂ (nl + 1) qs c
  | find {F F₂ : ColoredPointerForest K V} {grk grk₂ : Fin V → ℕ}
      (v : Fin V) {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
      (hne_root : F.col (F.parent^[V] v) ≠ F.col v)
      (hrest : ForestTrace pol R (pol.rewire F v) grk F₂ grk₂ nl qs c) :
      ForestTrace pol R F grk F₂ grk₂ nl (v :: qs)
        (colorCrossings F.col (rootChain F V v) + c)

private theorem ForestTrace.toExec {K V : ℕ} {pol : AdversaryPolicy K V} {R : Fin V → Prop}
    {F₀ F₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c) :
    IsValidForestExec pol F₀ F₁ qs.length c := by
  induction ht with
  | refl F => exact .refl F
  | link _ _ hr₁ hr₂ hne _ hcol hpar _ ih => exact .link hr₁ hr₂ hne hcol hpar ih
  | find v _ _ ih => exact .find v ih

private theorem ForestTrace.col_eq {K V : ℕ} {pol : AdversaryPolicy K V} {R : Fin V → Prop}
    {F₀ F₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c) : F₁.col = F₀.col := by
  induction ht with
  | refl => rfl
  | link _ _ _ _ _ _ hcol _ _ ih => exact ih.trans hcol
  | @find F _ _ _ v _ _ _ _ _ ih => exact ih.trans (pol.valid_rewire F v).1

private theorem ForestTrace.mono {K V : ℕ} {pol : AdversaryPolicy K V} {R₁ R₂ : Fin V → Prop}
    (hR : ∀ u, R₁ u → R₂ u) {F₀ F₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace pol R₁ F₀ grk₀ F₁ grk₁ nl qs c) :
    ForestTrace pol R₂ F₀ grk₀ F₁ grk₁ nl qs c := by
  induction ht with
  | refl F grk => exact .refl F grk
  | link hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    exact .link (hR _ hR₁) (hR _ hR₂) hr₁ hr₂ hne hgrk hcol hpar ih
  | find v hne_root _ ih => exact .find v hne_root ih

private theorem ForestTrace.trans {K V : ℕ} {pol : AdversaryPolicy K V} {R : Fin V → Prop}
    {F₀ F₁ F₂ : ColoredPointerForest K V} {grk₀ grk₁ grk₂ : Fin V → ℕ}
    {nl₁ nl₂ : ℕ} {qs₁ qs₂ : List (Fin V)} {c₁ c₂ : ℕ}
    (h₁ : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl₁ qs₁ c₁)
    (h₂ : ForestTrace pol R F₁ grk₁ F₂ grk₂ nl₂ qs₂ c₂) :
    ForestTrace pol R F₀ grk₀ F₂ grk₂ (nl₁ + nl₂) (qs₁ ++ qs₂) (c₁ + c₂) := by
  induction h₁ with
  | refl =>
    simpa only [Nat.zero_add, List.nil_append] using h₂
  | link hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    rw [Nat.succ_add]
    exact .link hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar (ih h₂)
  | find v hne_root _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .find v hne_root (ih h₂)

private theorem ForestTrace.same_root {K V : ℕ} {pol : AdversaryPolicy K V} {R : Fin V → Prop}
    {F₀ F₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c)
    {a b : Fin V} (hab : F₀.parent^[V] a = F₀.parent^[V] b) :
    F₁.parent^[V] a = F₁.parent^[V] b := by
  induction ht with
  | refl => exact hab
  | @link F F_mid _ _ _ r₁ r₂ _ _ _ _ _ hr₁ hr₂ hne _ _ hpar _ ih =>
    apply ih
    cases hfw : pol.firstWins F.parent r₁ r₂
    · simp only [hfw, Bool.false_eq_true, ↓reduceIte] at hpar
      rw [linkParent_iterate_root F F_mid hr₂ hr₁ hne.symm hpar a,
        linkParent_iterate_root F F_mid hr₂ hr₁ hne.symm hpar b, hab]
    · simp only [hfw, ↓reduceIte] at hpar
      rw [linkParent_iterate_root F F_mid hr₁ hr₂ hne hpar a,
        linkParent_iterate_root F F_mid hr₁ hr₂ hne hpar b, hab]
  | @find F _ _ _ v _ _ _ _ _ ih =>
    apply ih
    rw [rewire_iterate_root_eq (pol.valid_rewire F v) a,
      rewire_iterate_root_eq (pol.valid_rewire F v) b, hab]

private theorem ForestTrace.grk_of_not_R {K V : ℕ} {pol : AdversaryPolicy K V} {R : Fin V → Prop}
    {F₀ F₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c) {u : Fin V} (hu : ¬ R u) :
    grk₁ u = grk₀ u := by
  induction ht with
  | refl => rfl
  | @link F _ _ _ _ r₁ r₂ _ _ _ hR₁ hR₂ _ _ _ _ _ _ _ ih =>
    rw [ih]
    cases pol.firstWins F.parent r₁ r₂
    · exact Function.update_of_ne (fun h => hu (by rwa [h])) _ _
    · exact Function.update_of_ne (fun h => hu (by rwa [h])) _ _
  | find _ _ _ ih => exact ih

private theorem linkStep_preserve {V : ℕ} {p p' : Fin V → Fin V} {r₁ r₂ : Fin V} {fw : Bool}
    {S : Fin V → Prop}
    (hpar : p' = if fw then Function.update p r₂ r₁ else Function.update p r₁ r₂)
    (h₁ : S r₁) (h₂ : S r₂) (hcl : ∀ u, S u → S (p u)) :
    ∀ u, S u → S (p' u) := by
  intro u hu
  rw [hpar]
  cases fw <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases h : u = r₁
    · subst h; rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hcl u hu
  · by_cases h : u = r₂
    · subst h; rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hcl u hu

private theorem rewire_preserve {K V : ℕ} {F F' : ColoredPointerForest K V} {v : Fin V}
    {S : Fin V → Prop} (hrw : IsValidPathRewire F F' v)
    (hcl : ∀ u, S u → S (F.parent u)) (hv : S v) :
    ∀ u, S u → S (F'.parent u) := by
  obtain ⟨_, hroot, hout, hin⟩ := hrw
  intro u hu
  by_cases hm : u ∈ rootChain F V v
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    by_cases hi1 : i + 1 < (rootChain F V v).length
    · obtain ⟨j, hj, _, hpij⟩ := hin i hi1
      rw [hpij]
      exact chain_mem_closed F hcl hv (List.getElem_mem hj)
    · have hilast : i = (rootChain F V v).length - 1 := by omega
      subst hilast
      have heq := rootChain_last_eq_iterate F V v (F.acyclic v)
      rwa [heq, hroot, ← heq]
  · rw [hout u hm]
    exact hcl u hu

private theorem ForestTrace.no_enter {K V : ℕ} {α : Type} {pol : AdversaryPolicy K V}
    {R : Fin V → Prop} {F₀ F₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c) (f : Fin K → α) (c₀ : α)
    (hR : ∀ r, R r → f (F₀.col r) ≠ c₀)
    (hno : ∀ u : Fin V, f (F₀.col u) ≠ c₀ → f (F₀.col (F₀.parent u)) ≠ c₀) :
    ∀ u : Fin V, f (F₁.col u) ≠ c₀ → f (F₁.col (F₁.parent u)) ≠ c₀ := by
  induction ht with
  | refl => exact hno
  | link hR₁ hR₂ _ _ _ _ hcol hpar _ ih =>
    refine ih (by rwa [hcol]) fun u hu => ?_
    rw [hcol] at hu ⊢
    exact linkStep_preserve hpar (hR _ hR₁) (hR _ hR₂) hno u hu
  | @find F _ _ _ v _ _ _ _ _ ih =>
    exact ih (by rwa [(pol.valid_rewire F v).1])
      (rewire_no_enter (pol.valid_rewire F v) f c₀ hno)

private theorem ForestTrace.closed_outside {K V : ℕ} {pol : AdversaryPolicy K V}
    {R S : Fin V → Prop} {F₀ F₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c)
    (hclosed : ∀ u, S u → S (F₀.parent u))
    (hR : ∀ r, R r → S r) (hqs : ∀ v ∈ qs, S v) :
    (∀ u, S u → S (F₁.parent u)) ∧ (∀ u, ¬ S u → F₁.parent u = F₀.parent u) := by
  induction ht with
  | refl => exact ⟨hclosed, fun _ _ => rfl⟩
  | @link F F_mid _ _ _ r₁ r₂ _ _ _ hR₁ hR₂ _ _ _ _ _ hpar _ ih =>
    have hstep_cl := linkStep_preserve hpar (hR _ hR₁) (hR _ hR₂) hclosed
    have hstep_out : ∀ u, ¬ S u → F_mid.parent u = F.parent u := fun u hu => by
      rw [hpar]
      cases pol.firstWins F.parent r₁ r₂
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Function.update_of_ne (fun h => hu (by subst h; exact hR u hR₁)) _ _
      · simp only [↓reduceIte]
        exact Function.update_of_ne (fun h => hu (by subst h; exact hR u hR₂)) _ _
    obtain ⟨hcl₁, hout₁⟩ := ih hstep_cl hqs
    exact ⟨hcl₁, fun u hu => (hout₁ u hu).trans (hstep_out u hu)⟩
  | @find F _ _ _ v _ qs' _ _ _ ih =>
    have hv : S v := hqs v List.mem_cons_self
    have hrw := pol.valid_rewire F v
    have hstep_cl := rewire_preserve hrw hclosed hv
    have hstep_out : ∀ u, ¬ S u → (pol.rewire F v).parent u = F.parent u := fun u hu =>
      hrw.2.2.1 u fun hm => hu (chain_mem_closed F hclosed hv hm)
    obtain ⟨hcl₁, hout₁⟩ := ih hstep_cl (fun w hw => hqs w (List.mem_cons_of_mem v hw))
    exact ⟨hcl₁, fun u hu => (hout₁ u hu).trans (hstep_out u hu)⟩

private def recolorPolicy {K₁ K₂ V : ℕ} (pol : AdversaryPolicy K₁ V) (col₀ : Fin V → Fin K₁) :
    AdversaryPolicy K₂ V where
  firstWins := pol.firstWins
  rewire G v :=
    let F' := pol.rewire ⟨G.parent, col₀, G.acyclic⟩ v
    ⟨F'.parent, G.col, F'.acyclic⟩
  valid_rewire G v := by
    let F : ColoredPointerForest K₁ V := ⟨G.parent, col₀, G.acyclic⟩
    obtain ⟨_, hroot, hout, hin⟩ := pol.valid_rewire F v
    have hch : rootChain G V v = rootChain F V v := rootChain_parent_independent G F rfl V v
    refine ⟨rfl, hroot, fun u hu => hout u (hch ▸ hu), fun i hi => ?_⟩
    obtain ⟨j, hj, hij, hpij⟩ := hin i (hch ▸ hi)
    refine ⟨j, hch.symm ▸ hj, hij, ?_⟩
    simpa only [hch] using hpij

private theorem ForestTrace.starLift {K S V : ℕ} (pol : AdversaryPolicy (K * S) V)
    (col₀ : Fin V → Fin (K * S)) {R : Fin V → Prop}
    {G₀ G₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {cCoarse : ℕ}
    (ht : ForestTrace (recolorPolicy pol col₀) R G₀ grk₀ G₁ grk₁ nl qs cCoarse)
    (hG₀ : G₀.col = fun u =>
      ⟨(col₀ u).val / S,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S K]; exact (col₀ u).isLt)⟩)
    (hnd : (qs.map col₀).Nodup)
    (hR : ∀ v ∈ qs, ∀ r, R r → col₀ r ≠ col₀ v)
    (hno : ∀ v ∈ qs, ∀ u : Fin V, col₀ u ≠ col₀ v → col₀ (G₀.parent u) ≠ col₀ v)
    (hloc : ∀ v ∈ qs, ∀ u : Fin V, col₀ u = col₀ v →
      (col₀ (G₀.parent u)).val / S = (col₀ v).val / S) :
    ∃ cFine : ℕ,
      ForestTrace pol R ⟨G₀.parent, col₀, G₀.acyclic⟩ grk₀
        ⟨G₁.parent, col₀, G₁.acyclic⟩ grk₁ nl qs cFine ∧
      cCoarse + qs.length ≤ cFine := by
  induction ht with
  | refl G grk => exact ⟨0, .refl _ grk, Nat.le_refl 0⟩
  | @link G G_mid _ _ _ r₁ r₂ _ qsl _ hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    have hno' : ∀ v ∈ qsl, ∀ u : Fin V, col₀ u ≠ col₀ v → col₀ (G_mid.parent u) ≠ col₀ v :=
      fun v hv => linkStep_preserve hpar (hR v hv r₁ hR₁) (hR v hv r₂ hR₂) (hno v hv)
    have hloc' : ∀ v ∈ qsl, ∀ u : Fin V, col₀ u = col₀ v →
        (col₀ (G_mid.parent u)).val / S = (col₀ v).val / S := by
      intro v hv u hu
      have hur₁ : u ≠ r₁ := fun h => hR v hv r₁ hR₁ (h ▸ hu)
      have hur₂ : u ≠ r₂ := fun h => hR v hv r₂ hR₂ (h ▸ hu)
      rw [hpar]
      change (col₀ ((if pol.firstWins G.parent r₁ r₂ then Function.update G.parent r₂ r₁
        else Function.update G.parent r₁ r₂) u)).val / S = (col₀ v).val / S
      cases pol.firstWins G.parent r₁ r₂
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hur₁]
        exact hloc v hv u hu
      · simp only [↓reduceIte, Function.update_of_ne hur₂]
        exact hloc v hv u hu
    obtain ⟨cFine, htr, hle⟩ := ih (hcol.trans hG₀) hnd hR hno' hloc'
    exact ⟨cFine, .link (F₁ := ⟨G_mid.parent, col₀, G_mid.acyclic⟩)
      hR₁ hR₂ hr₁ hr₂ hne hgrk rfl hpar htr, hle⟩
  | @find G _ _ _ v _ qs' cRest hne_root _ ih =>
    let F : ColoredPointerForest (K * S) V := ⟨G.parent, col₀, G.acyclic⟩
    obtain ⟨hv_notMem, hnd'⟩ := List.nodup_cons.mp hnd
    have hne_fine : col₀ (G.parent^[V] v) ≠ col₀ v := fun heq =>
      hne_root (by simp only [hG₀, heq])
    have hch : rootChain G V v = rootChain F V v := rootChain_parent_independent G F rfl V v
    have hlift : colorCrossings G.col (rootChain G V v) + 1 ≤
        colorCrossings F.col (rootChain F V v) := by
      rw [hG₀, hch]
      exact colorCrossings_coarse_add_one_le F v (hloc v List.mem_cons_self) hne_fine
    have hrw := pol.valid_rewire F v
    have hF'_eq : pol.rewire F v = ⟨(pol.rewire F v).parent, col₀, (pol.rewire F v).acyclic⟩ := by
      ext u <;> simp only [hrw.1, F]
    have hno' : ∀ w ∈ qs', ∀ u : Fin V,
        col₀ u ≠ col₀ w → col₀ ((pol.rewire F v).parent u) ≠ col₀ w := by
      intro w hw
      have h := rewire_no_enter hrw id (col₀ w) (hno w (List.mem_cons_of_mem v hw))
      simpa only [hrw.1, F, id_eq] using h
    have hloc' : ∀ w ∈ qs', ∀ u : Fin V, col₀ u = col₀ w →
        (col₀ ((pol.rewire F v).parent u)).val / S = (col₀ w).val / S := by
      intro w hw u hu
      have hvw : col₀ v ≠ col₀ w := fun h => hv_notMem (h ▸ List.mem_map_of_mem hw)
      have hnot : u ∉ rootChain F V v := fun hm =>
        rewire_notMem_of_no_enter F id (col₀ w)
          (hno w (List.mem_cons_of_mem v hw)) hvw hm hu
      rw [hrw.2.2.1 u hnot]
      exact hloc w (List.mem_cons_of_mem v hw) u hu
    obtain ⟨cFineRest, htr, hle⟩ := ih hG₀ hnd'
      (fun w hw => hR w (List.mem_cons_of_mem v hw)) hno' hloc'
    refine ⟨colorCrossings F.col (rootChain F V v) + cFineRest,
      .find v hne_fine (hF'_eq.symm ▸ htr), ?_⟩
    simp only [List.length_cons]
    omega

private theorem ForestTrace.blockLift {K S V : ℕ} (pol : AdversaryPolicy (K * S) V)
    (col₀ : Fin V → Fin (K * S)) (B : Fin K) (hS : 0 < S) {R : Fin V → Prop}
    {G₀ G₁ : ColoredPointerForest S V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace (recolorPolicy pol col₀) R G₀ grk₀ G₁ grk₁ nl qs c)
    (hG₀ : G₀.col = fun u =>
      if (col₀ u).val / S = B.val then ⟨(col₀ u).val % S, Nat.mod_lt _ hS⟩ else ⟨0, hS⟩)
    (hclosed : ∀ u : Fin V, (col₀ u).val / S = B.val → (col₀ (G₀.parent u)).val / S = B.val)
    (hR : ∀ r, R r → (col₀ r).val / S = B.val)
    (hqs : ∀ v ∈ qs, (col₀ v).val / S = B.val) :
    ForestTrace pol R ⟨G₀.parent, col₀, G₀.acyclic⟩ grk₀
      ⟨G₁.parent, col₀, G₁.acyclic⟩ grk₁ nl qs c := by
  induction ht with
  | refl G grk => exact .refl _ grk
  | @link G G_mid _ _ _ r₁ r₂ _ qsl _ hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    have hcl' := linkStep_preserve hpar (hR r₁ hR₁) (hR r₂ hR₂) hclosed
    exact .link (F₁ := ⟨G_mid.parent, col₀, G_mid.acyclic⟩)
      hR₁ hR₂ hr₁ hr₂ hne hgrk rfl hpar (ih (hcol.trans hG₀) hcl' hqs)
  | @find G _ _ _ v _ qs' _ hne_root _ ih =>
    let F : ColoredPointerForest (K * S) V := ⟨G.parent, col₀, G.acyclic⟩
    have hv : (col₀ v).val / S = B.val := hqs v List.mem_cons_self
    have hrw := pol.valid_rewire F v
    have hF'_eq : pol.rewire F v = ⟨(pol.rewire F v).parent, col₀, (pol.rewire F v).acyclic⟩ := by
      ext u <;> simp only [hrw.1, F]
    have hch : rootChain G V v = rootChain F V v := rootChain_parent_independent G F rfl V v
    have hmem_B : ∀ u ∈ rootChain F V v, (col₀ u).val / S = B.val :=
      fun u hu => chain_mem_closed F hclosed hv hu
    have hcc : colorCrossings G.col (rootChain G V v) = colorCrossings F.col (rootChain F V v) := by
      rw [hch]
      refine colorCrossings_congr_on G.col col₀ fun a ha b hb => ?_
      have haB := hmem_B a ha
      have hbB := hmem_B b hb
      simp only [hG₀, haB, hbB, ↓reduceIte, Fin.ext_iff]
      refine ⟨fun hmod => ?_, fun h => by rw [h]⟩
      rw [← Nat.div_add_mod (col₀ a).val S, ← Nat.div_add_mod (col₀ b).val S, haB, hbB, hmod]
    have hne_fine : col₀ (G.parent^[V] v) ≠ col₀ v := fun heq =>
      hne_root (by simp only [hG₀, heq])
    have hcl' := rewire_preserve hrw hclosed hv
    rw [hcc]
    exact .find v hne_fine
      (hF'_eq.symm ▸ ih hG₀ hcl' fun w hw => hqs w (List.mem_cons_of_mem v hw))

private theorem ForestTrace.parent_of_not_R_nil {K V : ℕ} {pol : AdversaryPolicy K V}
    {R : Fin V → Prop} {F₀ F₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ}
    {nl c : ℕ} (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl [] c)
    {u : Fin V} (hu : ¬ R u) : F₁.parent u = F₀.parent u := by
  generalize hqs : ([] : List (Fin V)) = qs at ht
  induction ht with
  | refl => rfl
  | @link F _ _ _ _ r₁ r₂ _ _ _ hR₁ hR₂ _ _ _ _ _ hpar _ ih =>
    rw [ih hqs, hpar]
    cases pol.firstWins F.parent r₁ r₂
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Function.update_of_ne (fun h => hu (by rwa [h])) _ _
    · simp only [↓reduceIte]
      exact Function.update_of_ne (fun h => hu (by rwa [h])) _ _
  | find _ _ _ _ => cases hqs

private theorem pairRound {K V : ℕ} (pol : AdversaryPolicy K V) {r₀ : ℕ} :
    ∀ (M : ℕ) (F₀ : ColoredPointerForest K V) (grk₀ : Fin V → ℕ) (rt : Fin (2 * M) → Fin V),
      Function.Injective (F₀.col ∘ rt) →
      (∀ i, F₀.parent (rt i) = rt i) →
      (∀ i, grk₀ (rt i) = r₀) →
      ∃ (F₁ : ColoredPointerForest K V) (grk₁ : Fin V → ℕ) (win lose : Fin M → Fin (2 * M)),
        ForestTrace pol (fun u => ∃ i, u = rt i) F₀ grk₀ F₁ grk₁ M [] 0 ∧
        (∀ j : Fin M,
          let a : Fin (2 * M) := ⟨2 * j.val, by omega⟩
          let b : Fin (2 * M) := ⟨2 * j.val + 1, by omega⟩
          (win j = a ∧ lose j = b) ∨ (win j = b ∧ lose j = a)) ∧
        (∀ j : Fin M, F₁.parent (rt (win j)) = rt (win j)) ∧
        (∀ j : Fin M, grk₁ (rt (win j)) = r₀ + 1) ∧
        (∀ j : Fin M,
          F₁.parent^[V] (rt ⟨2 * j.val, by omega⟩) = rt (win j) ∧
          F₁.parent^[V] (rt ⟨2 * j.val + 1, by omega⟩) = rt (win j)) ∧
        (∀ j : Fin M,
          (∀ u : Fin V, F₀.col u ≠ F₀.col (rt (lose j)) →
            F₀.col (F₀.parent u) ≠ F₀.col (rt (lose j))) →
          ∀ u : Fin V, F₁.col u ≠ F₀.col (rt (lose j)) →
            F₁.col (F₁.parent u) ≠ F₀.col (rt (lose j)))
  | 0, F₀, grk₀, _, _, _, _ =>
    ⟨F₀, grk₀, Fin.elim0, Fin.elim0, .refl F₀ grk₀, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | M + 1, F₀, grk₀, rt, hcol_inj, hpar, hgrk => by
    have hrt_inj : Function.Injective rt := fun _ _ h => hcol_inj (congrArg F₀.col h)
    let a₀ : Fin (2 * (M + 1)) := ⟨2 * M, by omega⟩
    let b₀ : Fin (2 * (M + 1)) := ⟨2 * M + 1, by omega⟩
    have hab : a₀ ≠ b₀ := by simp [a₀, b₀, Fin.ext_iff]
    have hrab : rt a₀ ≠ rt b₀ := fun h => hab (hrt_inj h)
    set fw := pol.firstWins F₀.parent (rt a₀) (rt b₀)
    let w₀ : Fin (2 * (M + 1)) := if fw then a₀ else b₀
    let l₀ : Fin (2 * (M + 1)) := if fw then b₀ else a₀
    have hwl_idx : w₀ ≠ l₀ := by
      simp only [w₀, l₀]
      cases fw <;> [exact hab.symm; exact hab]
    have hwl_ne : rt w₀ ≠ rt l₀ := fun h => hwl_idx (hrt_inj h)
    let p₁ : Fin V → Fin V :=
      if fw then Function.update F₀.parent (rt b₀) (rt a₀)
      else Function.update F₀.parent (rt a₀) (rt b₀)
    have hp₁_eq : p₁ = Function.update F₀.parent (rt l₀) (rt w₀) := by
      simp only [p₁, w₀, l₀]
      cases fw <;> rfl
    let F_mid : ColoredPointerForest K V :=
      ⟨p₁, F₀.col, hp₁_eq ▸ linkParent_acyclic_of_roots F₀ (hpar w₀) (hpar l₀) hwl_ne⟩
    let grk_mid : Fin V → ℕ := Function.update grk₀ (rt w₀) (grk₀ (rt w₀) + 1)
    let castSub : Fin (2 * M) → Fin (2 * (M + 1)) := fun i => ⟨i.val, by omega⟩
    let rt' : Fin (2 * M) → Fin V := rt ∘ castSub
    have hsub_ne_ge : ∀ (i : Fin (2 * M)) (x : Fin (2 * (M + 1))),
        2 * M ≤ x.val → castSub i ≠ x := fun i x hx h =>
      Nat.not_le_of_gt i.isLt (congrArg Fin.val h ▸ hx)
    have hge_ite : ∀ (x y : Fin (2 * (M + 1))), 2 * M ≤ x.val → 2 * M ≤ y.val →
        2 * M ≤ (if fw then x else y).val := fun x y hx hy => by
      by_cases hfw : fw = true
      · rwa [ite_eq_left hfw]
      · rwa [ite_eq_right hfw]
    have hsub_ne_l₀ : ∀ i : Fin (2 * M), castSub i ≠ l₀ := fun i =>
      hsub_ne_ge i l₀ (hge_ite b₀ a₀ (Nat.le_succ _) (Nat.le_refl _))
    have hsub_ne_w₀ : ∀ i : Fin (2 * M), castSub i ≠ w₀ := fun i =>
      hsub_ne_ge i w₀ (hge_ite a₀ b₀ (Nat.le_refl _) (Nat.le_succ _))
    have hne_l₀ : ∀ i : Fin (2 * M), rt' i ≠ rt l₀ := fun i h => hsub_ne_l₀ i (hrt_inj h)
    have hne_w₀ : ∀ i : Fin (2 * M), rt' i ≠ rt w₀ := fun i h => hsub_ne_w₀ i (hrt_inj h)
    obtain ⟨F₁, grk₁, win', lose', htr', hpair', hpar', hgrk', hrt', hno'⟩ :=
      pairRound pol M F_mid grk_mid rt'
        (fun i₁ i₂ h => Fin.ext (Fin.mk.inj (hcol_inj h)))
        (fun i => by
          change p₁ (rt' i) = rt' i
          rw [hp₁_eq, Function.update_of_ne (hne_l₀ i)]
          exact hpar (castSub i))
        (fun i => by
          simp only [grk_mid, Function.update_of_ne (hne_w₀ i)]
          exact hgrk (castSub i))
    let win : Fin (M + 1) → Fin (2 * (M + 1)) := fun j =>
      if hj : j.val < M then castSub (win' ⟨j.val, hj⟩) else w₀
    let lose : Fin (M + 1) → Fin (2 * (M + 1)) := fun j =>
      if hj : j.val < M then castSub (lose' ⟨j.val, hj⟩) else l₀
    have htr_sub : ForestTrace pol (fun u => ∃ i, u = rt i) F_mid grk_mid F₁ grk₁ M [] 0 :=
      htr'.mono fun _ ⟨i, hi⟩ => ⟨castSub i, hi⟩
    have hgrk_mid_eq :
        Function.update grk₀ (if fw then rt a₀ else rt b₀)
          (grk₀ (if fw then rt a₀ else rt b₀) + 1) = grk_mid := by
      simp only [grk_mid, w₀]
      cases fw <;> rfl
    have htr_full : ForestTrace pol (fun u => ∃ i, u = rt i) F₀ grk₀ F₁ grk₁ (M + 1) [] 0 := by
      refine .link (F₁ := F_mid) ⟨a₀, rfl⟩ ⟨b₀, rfl⟩ (hpar a₀) (hpar b₀) hrab
        ((hgrk a₀).trans (hgrk b₀).symm) rfl rfl ?_
      change ForestTrace pol _ F_mid
        (Function.update grk₀ (if fw then rt a₀ else rt b₀)
          (grk₀ (if fw then rt a₀ else rt b₀) + 1)) F₁ grk₁ M [] 0
      rwa [hgrk_mid_eq]
    have hnotR_w₀ : ¬ (∃ i : Fin (2 * M), rt w₀ = rt' i) := fun ⟨i, hi⟩ => hne_w₀ i hi.symm
    have hw₀_par_mid : F_mid.parent (rt w₀) = rt w₀ := by
      change p₁ (rt w₀) = rt w₀
      rw [hp₁_eq, Function.update_of_ne hwl_ne, hpar w₀]
    have hw₀_par₁ : F₁.parent (rt w₀) = rt w₀ :=
      (htr'.parent_of_not_R_nil hnotR_w₀).trans hw₀_par_mid
    refine ⟨F₁, grk₁, win, lose, htr_full, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
      fun j hno₀ => ?_⟩
    · by_cases hj : j.val < M
      · simp only [win, lose, hj, ↓reduceDIte]
        rcases hpair' ⟨j.val, hj⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Fin.ext (congrArg Fin.val h1 : (win' ⟨j.val, hj⟩).val = 2 * j.val),
            Fin.ext (congrArg Fin.val h2 : (lose' ⟨j.val, hj⟩).val = 2 * j.val + 1)⟩
        · exact Or.inr ⟨Fin.ext (congrArg Fin.val h1 : (win' ⟨j.val, hj⟩).val = 2 * j.val + 1),
            Fin.ext (congrArg Fin.val h2 : (lose' ⟨j.val, hj⟩).val = 2 * j.val)⟩
      · have hjM : j.val = M := by omega
        have hwj : win j = w₀ := by simp only [win, hj, ↓reduceDIte]
        have hlj : lose j = l₀ := by simp only [lose, hj, ↓reduceDIte]
        have ha_eq : a₀ = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp only [a₀]; omega)
        have hb_eq : b₀ = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp only [b₀]; omega)
        rw [hwj, hlj]
        by_cases hfw : fw = true
        · exact Or.inl ⟨(ite_eq_left hfw).trans ha_eq, (ite_eq_left hfw).trans hb_eq⟩
        · exact Or.inr ⟨(ite_eq_right hfw).trans hb_eq, (ite_eq_right hfw).trans ha_eq⟩
    · by_cases hj : j.val < M
      · simp only [win, hj, ↓reduceDIte]; exact hpar' ⟨j.val, hj⟩
      · simp only [win, hj, ↓reduceDIte]; exact hw₀_par₁
    · by_cases hj : j.val < M
      · simp only [win, hj, ↓reduceDIte]; exact hgrk' ⟨j.val, hj⟩
      · simp only [win, hj, ↓reduceDIte]
        rw [htr'.grk_of_not_R hnotR_w₀]
        simp only [grk_mid, Function.update_self, hgrk w₀]
    · by_cases hj : j.val < M
      · simp only [win, hj, ↓reduceDIte]; exact hrt' ⟨j.val, hj⟩
      · have hjM : j.val = M := by omega
        have hwj : win j = w₀ := by simp only [win, hj, ↓reduceDIte]
        have ha_eq : (⟨2 * j.val, by omega⟩ : Fin (2 * (M + 1))) = a₀ :=
          Fin.ext (by dsimp only [a₀]; omega)
        have hb_eq : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (M + 1))) = b₀ :=
          Fin.ext (by dsimp only [b₀]; omega)
        rw [hwj, ha_eq, hb_eq]
        have hlink_rt := linkParent_iterate_root F₀ F_mid (hpar w₀) (hpar l₀) hwl_ne hp₁_eq
        have ha_mid : F_mid.parent^[V] (rt a₀) = F_mid.parent^[V] (rt w₀) := by
          rw [hlink_rt, Function.iterate_fixed hw₀_par_mid, Function.iterate_fixed (hpar a₀)]
          by_cases hfw : fw = true
          · rw [show w₀ = a₀ from ite_eq_left hfw, show l₀ = b₀ from ite_eq_left hfw,
              ite_eq_right hrab]
          · rw [show w₀ = b₀ from ite_eq_right hfw, show l₀ = a₀ from ite_eq_right hfw,
              ite_eq_left rfl]
        have hb_mid : F_mid.parent^[V] (rt b₀) = F_mid.parent^[V] (rt w₀) := by
          rw [hlink_rt, Function.iterate_fixed hw₀_par_mid, Function.iterate_fixed (hpar b₀)]
          by_cases hfw : fw = true
          · rw [show w₀ = a₀ from ite_eq_left hfw, show l₀ = b₀ from ite_eq_left hfw,
              ite_eq_left rfl]
          · rw [show w₀ = b₀ from ite_eq_right hfw, show l₀ = a₀ from ite_eq_right hfw,
              ite_eq_right hrab.symm]
        rw [← Function.iterate_fixed hw₀_par₁ V]
        exact ⟨htr'.same_root ha_mid, htr'.same_root hb_mid⟩
    · by_cases hj : j.val < M
      · simp only [lose, hj, ↓reduceDIte] at hno₀ ⊢
        refine hno' ⟨j.val, hj⟩ fun u hu => ?_
        change F₀.col (p₁ u) ≠ F₀.col (rt (castSub (lose' ⟨j.val, hj⟩)))
        rw [hp₁_eq]
        by_cases hul : u = rt l₀
        · subst hul
          rw [Function.update_self]
          exact fun h => hsub_ne_w₀ _ (hcol_inj h.symm)
        · rw [Function.update_of_ne hul]
          exact hno₀ u hu
      · simp only [lose, hj, ↓reduceDIte] at hno₀ ⊢
        refine htr'.no_enter id (F₀.col (rt l₀))
          (fun _ ⟨i, hi⟩ => by
            subst hi
            exact fun h => hsub_ne_l₀ i (hcol_inj h))
          fun u hu => ?_
        change F₀.col (p₁ u) ≠ F₀.col (rt l₀)
        rw [hp₁_eq]
        by_cases hul : u = rt l₀
        · subst hul; rw [Function.update_self]; exact fun h => hwl_idx (hcol_inj h)
        · rw [Function.update_of_ne hul]; exact hno₀ u hu

private theorem tournament {K V : ℕ} (pol : AdversaryPolicy K V) :
    ∀ (m r₀ : ℕ) (F₀ : ColoredPointerForest K V) (grk₀ : Fin V → ℕ) (rt : Fin (2 ^ m) → Fin V),
      Function.Injective (F₀.col ∘ rt) →
      (∀ i, F₀.parent (rt i) = rt i) →
      (∀ i, grk₀ (rt i) = r₀) →
      ∃ (F₁ : ColoredPointerForest K V) (grk₁ : Fin V → ℕ) (w : Fin (2 ^ m)),
        ForestTrace pol (fun u => ∃ i, u = rt i) F₀ grk₀ F₁ grk₁ (2 ^ m - 1) [] 0 ∧
        F₁.parent (rt w) = rt w ∧
        grk₁ (rt w) = r₀ + m ∧
        (∀ i : Fin (2 ^ m), F₁.parent^[V] (rt i) = rt w) ∧
        (1 ≤ m → ∃ lose : Fin (2 ^ (m - 1)) → Fin (2 ^ m),
          Function.Injective lose ∧
          (∀ j, lose j ≠ w) ∧
          (∀ j,
            (∀ u : Fin V, F₀.col u ≠ F₀.col (rt (lose j)) →
              F₀.col (F₀.parent u) ≠ F₀.col (rt (lose j))) →
            ∀ u : Fin V, F₁.col u ≠ F₀.col (rt (lose j)) →
              F₁.col (F₁.parent u) ≠ F₀.col (rt (lose j))))
  | 0, r₀, F₀, grk₀, rt, _, hpar, hgrk =>
    ⟨F₀, grk₀, ⟨0, Nat.one_pos⟩, .refl F₀ grk₀, hpar ⟨0, Nat.one_pos⟩,
      by simp only [Nat.add_zero, hgrk],
      fun i => by
        rw [show i = ⟨0, Nat.one_pos⟩ from Fin.ext (Nat.lt_one_iff.mp i.isLt)]
        exact Function.iterate_fixed (hpar _) V,
      fun hm => absurd hm (by decide)⟩
  | m + 1, r₀, F₀, grk₀, rt, hcol_inj, hpar, hgrk => by
    let castIn : Fin (2 * 2 ^ m) → Fin (2 ^ (m + 1)) := Fin.cast Nat.pow_succ'.symm
    obtain ⟨F_mid, grk_mid, win, lose, htr₁, hpair, hpar₁, hgrk₁, hrt₁, hno₁⟩ :=
      pairRound pol (2 ^ m) F₀ grk₀ (rt ∘ castIn)
        (hcol_inj.comp (Fin.cast_injective _)) (fun i => hpar (castIn i))
        (fun i => hgrk (castIn i))
    have hwin_div : ∀ j : Fin (2 ^ m), (win j).val / 2 = j.val := fun j => by
      rcases hpair j with ⟨hw, _⟩ | ⟨hw, _⟩ <;> simp only [hw] <;> omega
    have hlose_div : ∀ j : Fin (2 ^ m), (lose j).val / 2 = j.val := fun j => by
      rcases hpair j with ⟨_, hl⟩ | ⟨_, hl⟩ <;> simp only [hl] <;> omega
    have hwin_inj : Function.Injective win := fun j₁ j₂ h =>
      Fin.ext (by rw [← hwin_div j₁, h, hwin_div j₂])
    have hlose_inj : Function.Injective lose := fun j₁ j₂ h =>
      Fin.ext (by rw [← hlose_div j₁, h, hlose_div j₂])
    have hwin_ne_lose : ∀ j₁ j₂ : Fin (2 ^ m), win j₁ ≠ lose j₂ := by
      intro j₁ j₂ h
      have hj : j₁ = j₂ := Fin.ext (by rw [← hwin_div j₁, h, hlose_div j₂])
      subst hj
      rcases hpair j₁ with ⟨hw, hl⟩ | ⟨hw, hl⟩ <;> simp only [hw, hl, Fin.ext_iff] at h <;> omega
    obtain ⟨F₁, grk₁, w', htr₂, hpar₂, hgrk₂, hrt₂, _⟩ :=
      tournament pol m (r₀ + 1) F_mid grk_mid (rt ∘ castIn ∘ win)
        (fun j₁ j₂ h => by
          simp only [Function.comp_apply, htr₁.col_eq] at h
          exact hwin_inj (Fin.cast_injective _ (hcol_inj h)))
        hpar₁ hgrk₁
    have hlinks : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
      have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ']
      omega
    have htr_comb : ForestTrace pol (fun u => ∃ i, u = rt i) F₀ grk₀ F₁ grk₁
        (2 ^ (m + 1) - 1) [] 0 := by
      rw [← hlinks]
      exact (htr₁.mono fun _ ⟨i, hi⟩ => ⟨castIn i, hi⟩).trans
        (htr₂.mono fun _ ⟨j, hj⟩ => ⟨castIn (win j), hj⟩)
    refine ⟨F₁, grk₁, castIn (win w'), htr_comb, hpar₂,
      by
        have hg : grk₁ (rt (castIn (win w'))) = r₀ + 1 + m := hgrk₂
        omega,
      fun i => ?_, fun _ => ?_⟩
    · have hi_lt : i.val < 2 * 2 ^ m := Nat.pow_succ' ▸ i.isLt
      let j : Fin (2 ^ m) := ⟨i.val / 2, by omega⟩
      have hmod : i.val = 2 * (i.val / 2) ∨ i.val = 2 * (i.val / 2) + 1 := by omega
      have hmid_eq : F_mid.parent^[V] (rt i) = F_mid.parent^[V] (rt (castIn (win j))) := by
        have hpj : F_mid.parent (rt (castIn (win j))) = rt (castIn (win j)) := hpar₁ j
        rw [Function.iterate_fixed hpj]
        rcases hmod with h0 | h1
        · have hi_eq : i = castIn ⟨2 * j.val, by dsimp only [j]; omega⟩ := Fin.ext h0
          rw [hi_eq]; exact (hrt₁ j).1
        · have hi_eq : i = castIn ⟨2 * j.val + 1, by dsimp only [j]; omega⟩ := Fin.ext h1
          rw [hi_eq]; exact (hrt₁ j).2
      exact (htr₂.same_root hmid_eq).trans (hrt₂ j)
    · refine ⟨castIn ∘ lose, (Fin.cast_injective _).comp hlose_inj,
        fun j h => hwin_ne_lose w' j (Fin.cast_injective _ h.symm), fun j hno₀ => ?_⟩
      exact htr₂.no_enter id (F₀.col (rt (castIn (lose j))))
        (fun _ ⟨j₁, hj₁⟩ => by
          subst hj₁
          rw [htr₁.col_eq]
          exact fun h => hwin_ne_lose j₁ j (Fin.cast_injective _ (hcol_inj h)))
        (hno₁ j hno₀)

private theorem colorCrossings_pos_of_ne {K V : ℕ} (col : Fin V → Fin K) :
    ∀ (l : List (Fin V)) (hpos : 0 < l.length),
      col (l[0]'hpos) ≠ col (l[l.length - 1]'(Nat.sub_lt hpos Nat.one_pos)) →
      1 ≤ colorCrossings col l
  | [], hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | [_], _, hne => absurd rfl hne
  | u :: w :: rest, _, hne => by
    simp only [colorCrossings]
    by_cases huw : col u = col w
    · simp only [huw, ↓reduceIte, Nat.zero_add]
      refine colorCrossings_pos_of_ne col (w :: rest) (Nat.succ_pos _) ?_
      simpa only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ,
        List.getElem_cons_zero, ← huw] using hne
    · simp only [huw, ↓reduceIte]
      omega

private theorem queryList_exec {N V D : ℕ} (pol : AdversaryPolicy N V)
    (supply : Fin N → Fin D → Fin V) (w : Fin N) (rtW : Fin V) :
    ∀ (ps : List (Fin N × Fin D)) (F₀ : ColoredPointerForest N V) (grk : Fin V → ℕ),
      (∀ p ∈ ps, p.1 ≠ w) →
      (∀ c t, F₀.col (supply c t) = c) →
      (∀ c t, F₀.parent^[V] (supply c t) = rtW) →
      F₀.col rtW = w →
      ∃ (F₁ : ColoredPointerForest N V) (c : ℕ),
        ForestTrace pol (fun _ => False) F₀ grk F₁ grk 0 (ps.map fun p => supply p.1 p.2) c ∧
        ps.length ≤ c
  | [], F₀, grk, _, _, _, _ => ⟨F₀, 0, .refl F₀ grk, Nat.le_refl 0⟩
  | p :: rest, F₀, grk, hne, hsup_col, hsup_rt, hw_col => by
    let v := supply p.1 p.2
    have hne_rt : F₀.col (F₀.parent^[V] v) ≠ F₀.col v := by
      rw [hsup_rt p.1 p.2, hw_col, hsup_col p.1 p.2]
      exact (hne p List.mem_cons_self).symm
    have hpos_cc : 1 ≤ colorCrossings F₀.col (rootChain F₀ V v) := by
      refine colorCrossings_pos_of_ne F₀.col (rootChain F₀ V v) (rootChain_length_pos F₀ V v) ?_
      rw [rootChain_getElem_eq_iterate, Function.iterate_zero_apply,
        rootChain_last_eq_iterate F₀ V v (F₀.acyclic v)]
      exact hne_rt.symm
    have hrw := pol.valid_rewire F₀ v
    obtain ⟨F₁, cRest, htr, hle⟩ := queryList_exec pol supply w rtW rest (pol.rewire F₀ v) grk
      (fun q hq => hne q (List.mem_cons_of_mem p hq))
      (fun c t => by rw [hrw.1]; exact hsup_col c t)
      (fun c t => by rw [rewire_iterate_root_eq hrw]; exact hsup_rt c t)
      (by rw [hrw.1]; exact hw_col)
    refine ⟨F₁, colorCrossings F₀.col (rootChain F₀ V v) + cRest, .find v hne_rt htr, ?_⟩
    simp only [List.length_cons]
    omega

private theorem pairProduct_nodup {α β : Type} {as : List α} {bs : List β}
    (ha : as.Nodup) (hb : bs.Nodup) :
    (as.flatMap fun a => bs.map fun b => (a, b)).Nodup := by
  induction ha with
  | nil => exact List.nodup_nil
  | @cons a rest ha_not _ ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hb.map fun b₁ b₂ h => (Prod.mk.inj h).2, ih, fun p₁ hx₁ p₂ hx₂ hpq => ?_⟩
    subst hpq
    obtain ⟨a₂, ha₂, hmem⟩ := List.mem_flatMap.mp hx₂
    obtain ⟨b₂, _, heq⟩ := List.mem_map.mp hmem
    obtain ⟨b₁, _, rfl⟩ := List.mem_map.mp hx₁
    exact ha_not a₂ ha₂ (Prod.mk.inj heq).1.symm

private theorem pairProduct_length {α β : Type} (as : List α) (bs : List β) :
    (as.flatMap fun a => bs.map fun b => (a, b)).length = as.length * bs.length := by
  induction as with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private theorem hardSchedule_level_one_core {V : ℕ} (d r₀ : ℕ)
    (pol : AdversaryPolicy (2 ^ (2 * d)) V)
    (F₀ : ColoredPointerForest (2 ^ (2 * d)) V) (grk₀ : Fin V → ℕ)
    (rt : Fin (2 ^ (2 * d)) → Fin V)
    (supply : Fin (2 ^ (2 * d)) → Fin (2 * d) → Fin V)
    (hrt_col : ∀ c, F₀.col (rt c) = c)
    (hrt_par : ∀ c, F₀.parent (rt c) = rt c)
    (hrt_grk : ∀ c, grk₀ (rt c) = r₀)
    (hsup_col : ∀ c t, F₀.col (supply c t) = c)
    (hsup_rt : ∀ c t, F₀.parent^[V] (supply c t) = rt c)
    (hlocal : ∀ u : Fin V, F₀.col (F₀.parent u) = F₀.col u) :
    let N := 2 ^ (2 * d)
    ∃ (F₁ : ColoredPointerForest N V) (grk₁ : Fin V → ℕ)
      (ps : List (Fin N × Fin (2 * d))) (crossSteps : ℕ) (w : Fin N),
      ForestTrace pol (fun u => ∃ c, u = rt c) F₀ grk₀ F₁ grk₁
        (N - 1) (ps.map fun p => supply p.1 p.2) crossSteps ∧
      ps.Nodup ∧
      ps.length = hardFindCount 1 d ∧
      1 * hardFindCount 1 d ≤ crossSteps ∧
      F₁.parent (rt w) = rt w ∧
      grk₁ (rt w) = r₀ + 2 * d ∧
      (∀ c : Fin N, F₁.parent^[V] (rt c) = rt w) ∧
      (1 ≤ 2 * d →
        ∃ lose : Fin (N / 2) → Fin N,
          Function.Injective lose ∧
          (∀ j, lose j ≠ w) ∧
          (∀ j (u : Fin V), F₁.col u ≠ lose j → F₁.col (F₁.parent u) ≠ lose j)) := by
  obtain ⟨F_mid, grk₁, w, htr₁, hpar_w, hgrk_w, hrt_all, hlose_ex⟩ :=
    tournament pol (2 * d) r₀ F₀ grk₀ rt
      (fun c₁ c₂ h => (hrt_col c₁).symm.trans (h.trans (hrt_col c₂))) hrt_par hrt_grk
  cases d with
  | zero =>
    have hM0 : hardFindCount 1 0 = 0 := by simp [hardFindCount]
    refine ⟨F_mid, grk₁, [], 0, w, htr₁, List.nodup_nil, hM0.symm, by simp [hM0],
      hpar_w, hgrk_w, hrt_all, fun h => absurd h (by decide)⟩
  | succ d' =>
    have hm_pos : 1 ≤ 2 * (d' + 1) := by omega
    obtain ⟨ls, hlose_inj, hlose_ne, hlose_no⟩ := hlose_ex hm_pos
    let L := 2 ^ (2 * (d' + 1) - 1)
    let ps : List (Fin (2 ^ (2 * (d' + 1))) × Fin (2 * (d' + 1))) :=
      ((List.finRange L).map ls).flatMap fun c =>
        (List.finRange (2 * (d' + 1))).map fun t => (c, t)
    have hps_nd : ps.Nodup :=
      pairProduct_nodup ((List.nodup_finRange L).map hlose_inj) (List.nodup_finRange _)
    have hps_len : ps.length = hardFindCount 1 (d' + 1) := by
      rw [pairProduct_length, List.length_map, List.length_finRange, List.length_finRange]
      simp only [hardFindCount, hardRank_one, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      have hpow : 2 ^ (2 * (d' + 1)) = L * 2 := by
        conv_lhs => rw [show 2 * (d' + 1) = (2 * (d' + 1) - 1) + 1 by omega, Nat.pow_succ]
      rw [hpow, ← Nat.mul_assoc L 2 (d' + 1), Nat.mul_comm (L * 2) (d' + 1)]
    have hps_ne : ∀ p ∈ ps, p.1 ≠ w := by
      intro p hp
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm
      exact hlose_ne j
    have hsup_rt_mid : ∀ c t, F_mid.parent^[V] (supply c t) = rt w := fun c t =>
      (htr₁.same_root ((hsup_rt c t).trans (Function.iterate_fixed (hrt_par c) V).symm)).trans
        (hrt_all c)
    obtain ⟨F₁, crossSteps, htr₂, hle⟩ :=
      queryList_exec pol supply w (rt w) ps F_mid grk₁ hps_ne
        (fun c t => by rw [htr₁.col_eq]; exact hsup_col c t)
        hsup_rt_mid (by rw [htr₁.col_eq]; exact hrt_col w)
    have htr_full := htr₁.trans (htr₂.mono fun _ h => False.elim h)
    simp only [List.nil_append, Nat.zero_add, Nat.add_zero] at htr_full
    have hrt_all₁ : ∀ c, F₁.parent^[V] (rt c) = rt w := fun c => by
      have hsame := htr₂.same_root (a := rt c) (b := rt w)
        ((hrt_all c).trans (Function.iterate_fixed hpar_w V).symm)
      have hself : F₁.parent^[V] (rt w) = rt w := by
        have hstep : ∀ {G₀ G₁ : ColoredPointerForest (2 ^ (2 * (d' + 1))) V}
            {g₀ g₁ nl qs c},
            ForestTrace pol (fun _ => False) G₀ g₀ G₁ g₁ nl qs c →
            ∀ u, G₁.parent^[V] u = G₀.parent^[V] u := by
          intro G₀ G₁ g₀ g₁ nl qs c ht
          induction ht with
          | refl => exact fun _ => rfl
          | link hR₁ => exact False.elim hR₁
          | @find G _ _ _ v _ _ _ _ _ ih =>
            exact fun u => (ih u).trans (rewire_iterate_root_eq (pol.valid_rewire G v) u)
        rw [hstep htr₂ (rt w)]
        exact Function.iterate_fixed hpar_w V
      exact hsame.trans hself
    have hpar_w₁ : F₁.parent (rt w) = rt w := by
      have h := F₁.acyclic (rt w)
      rwa [hrt_all₁ w] at h
    have hdiv : 2 ^ (2 * (d' + 1)) / 2 = L := by
      conv_lhs => rw [show 2 * (d' + 1) = (2 * (d' + 1) - 1) + 1 by omega, Nat.pow_succ]
      exact Nat.mul_div_cancel _ (by decide)
    refine ⟨F₁, grk₁, ps, crossSteps, w, htr_full, hps_nd, hps_len,
      by omega, hpar_w₁, hgrk_w, hrt_all₁, fun _ => ?_⟩
    refine ⟨ls ∘ Fin.cast hdiv, hlose_inj.comp (Fin.cast_injective _),
      fun j => hlose_ne _, fun j => ?_⟩
    have hmid_no := hlose_no (Fin.cast hdiv j) fun u hu => by rwa [hlocal u]
    rw [hrt_col] at hmid_no
    exact htr₂.no_enter id (ls (Fin.cast hdiv j)) (fun _ h => False.elim h) hmid_no

private theorem blockJoin_div_mod {K S : ℕ} (B : Fin K) (x : Fin S) :
    B.val * S + x.val < K * S ∧
    (B.val * S + x.val) / S = B.val ∧
    (B.val * S + x.val) % S = x.val := by
  have hS : 0 < S := Nat.zero_lt_of_lt x.isLt
  have hlt : B.val * S + x.val < K * S := by
    have hle : (B.val + 1) * S ≤ K * S := Nat.mul_le_mul_right S (Nat.succ_le_of_lt B.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  have hdiv : (B.val * S + x.val) / S = B.val := by
    rw [Nat.mul_comm B.val S, Nat.mul_add_div hS, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
  have hmod : (B.val * S + x.val) % S = x.val := by
    rw [Nat.mul_comm B.val S, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
  exact ⟨hlt, hdiv, hmod⟩

private def blockJoin {K S : ℕ} (B : Fin K) (x : Fin S) : Fin (K * S) :=
  ⟨B.val * S + x.val, (blockJoin_div_mod B x).1⟩

private theorem blockJoin_injective {K S : ℕ} :
    ∀ {B₁ B₂ : Fin K} {x₁ x₂ : Fin S}, blockJoin B₁ x₁ = blockJoin B₂ x₂ → B₁ = B₂ ∧ x₁ = x₂ := by
  intro B₁ B₂ x₁ x₂ h
  have hv := congrArg Fin.val h
  simp only [blockJoin] at hv
  have h1 := blockJoin_div_mod B₁ x₁
  have h2 := blockJoin_div_mod B₂ x₂
  exact ⟨Fin.ext (by rw [← h1.2.1, hv, h2.2.1]), Fin.ext (by rw [← h1.2.2, hv, h2.2.2])⟩

private theorem hardSchedule_cast {N₁ N₂ V D : ℕ} (hN : N₁ = N₂)
    {pol : AdversaryPolicy N₂ V} {F₀ : ColoredPointerForest N₂ V} {grk₀ : Fin V → ℕ}
    {rt : Fin N₂ → Fin V} {supply : Fin N₂ → Fin D → Fin V} {M k rk r₀ : ℕ}
    (h : ∃ (G₁ : ColoredPointerForest N₁ V) (grk₁ : Fin V → ℕ)
        (ps : List (Fin N₁ × Fin D)) (c : ℕ) (w : Fin N₁),
        ForestTrace
          ⟨pol.firstWins,
           fun G v =>
             let F' := pol.rewire ⟨G.parent, Fin.cast hN ∘ G.col, G.acyclic⟩ v
             ⟨F'.parent, Fin.cast hN.symm ∘ F'.col, F'.acyclic⟩,
           fun G v => by subst hN; exact pol.valid_rewire G v⟩
          (fun u => ∃ x : Fin N₁, u = rt (Fin.cast hN x))
          ⟨F₀.parent, Fin.cast hN.symm ∘ F₀.col, F₀.acyclic⟩ grk₀ G₁ grk₁
          (N₁ - 1) (ps.map fun p => supply (Fin.cast hN p.1) p.2) c ∧
        ps.Nodup ∧ ps.length = M ∧ k * M ≤ c ∧
        G₁.parent (rt (Fin.cast hN w)) = rt (Fin.cast hN w) ∧
        grk₁ (rt (Fin.cast hN w)) = r₀ + rk ∧
        (∀ x : Fin N₁, G₁.parent^[V] (rt (Fin.cast hN x)) = rt (Fin.cast hN w)) ∧
        (1 ≤ rk → ∃ lose : Fin (N₁ / 2) → Fin N₁,
          Function.Injective lose ∧ (∀ j, lose j ≠ w) ∧
          (∀ j u, G₁.col u ≠ lose j → G₁.col (G₁.parent u) ≠ lose j))) :
    ∃ (F₁ : ColoredPointerForest N₂ V) (grk₁ : Fin V → ℕ)
      (ps : List (Fin N₂ × Fin D)) (c : ℕ) (w : Fin N₂),
      ForestTrace pol (fun u => ∃ x, u = rt x) F₀ grk₀ F₁ grk₁
        (N₂ - 1) (ps.map fun p => supply p.1 p.2) c ∧
      ps.Nodup ∧ ps.length = M ∧ k * M ≤ c ∧
      F₁.parent (rt w) = rt w ∧ grk₁ (rt w) = r₀ + rk ∧
      (∀ x : Fin N₂, F₁.parent^[V] (rt x) = rt w) ∧
      (1 ≤ rk → ∃ lose : Fin (N₂ / 2) → Fin N₂,
        Function.Injective lose ∧ (∀ j, lose j ≠ w) ∧
        (∀ j u, F₁.col u ≠ lose j → F₁.col (F₁.parent u) ≠ lose j)) := by
  subst hN
  exact h

private theorem hardSchedule_aux :
    ∀ (k : ℕ) (_ : 1 ≤ k) (d : ℕ) {V : ℕ} (r₀ : ℕ)
      (pol : AdversaryPolicy (2 ^ hardRank k d) V)
      (F₀ : ColoredPointerForest (2 ^ hardRank k d) V) (grk₀ : Fin V → ℕ)
      (rt : Fin (2 ^ hardRank k d) → Fin V)
      (supply : Fin (2 ^ hardRank k d) → Fin (2 * d) → Fin V),
      (∀ c, F₀.col (rt c) = c) →
      (∀ c, F₀.parent (rt c) = rt c) →
      (∀ c, grk₀ (rt c) = r₀) →
      (∀ c t, F₀.col (supply c t) = c) →
      (∀ c t, F₀.parent^[V] (supply c t) = rt c) →
      (∀ u : Fin V, F₀.col (F₀.parent u) = F₀.col u) →
      let N := 2 ^ hardRank k d
      ∃ (F₁ : ColoredPointerForest N V) (grk₁ : Fin V → ℕ)
        (ps : List (Fin N × Fin (2 * d))) (crossSteps : ℕ) (w : Fin N),
        ForestTrace pol (fun u => ∃ c, u = rt c) F₀ grk₀ F₁ grk₁
          (N - 1) (ps.map fun p => supply p.1 p.2) crossSteps ∧
        ps.Nodup ∧
        ps.length = hardFindCount k d ∧
        k * hardFindCount k d ≤ crossSteps ∧
        F₁.parent (rt w) = rt w ∧
        grk₁ (rt w) = r₀ + hardRank k d ∧
        (∀ c : Fin N, F₁.parent^[V] (rt c) = rt w) ∧
        (1 ≤ hardRank k d →
          ∃ lose : Fin (N / 2) → Fin N,
            Function.Injective lose ∧
            (∀ j, lose j ≠ w) ∧
            (∀ j (u : Fin V), F₁.col u ≠ lose j → F₁.col (F₁.parent u) ≠ lose j))
  | 0, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hk (by decide)
  | 1, _, d, V, r₀, pol, F₀, grk₀, rt, supply, hrt_col, hrt_par, hrt_grk, hsup_col, hsup_rt,
      hlocal => by
    have hrk1 : hardRank 1 d = 2 * d := hardRank_one d
    have hN : 2 ^ (2 * d) = 2 ^ hardRank 1 d := by rw [hrk1]
    refine hardSchedule_cast hN ?_
    obtain ⟨G₁, grk₁, ps, cs, w, htr, hnd, hlen, hle, hpw, hgw, hrtw, hl⟩ :=
      hardSchedule_level_one_core d r₀ _
        ⟨F₀.parent, Fin.cast hN.symm ∘ F₀.col, F₀.acyclic⟩ grk₀
        (fun c => rt (Fin.cast hN c)) (fun c t => supply (Fin.cast hN c) t)
        (fun c => Fin.ext (by
          change (Fin.cast hN.symm (F₀.col (rt (Fin.cast hN c)))).val = c.val
          rw [Fin.val_cast, hrt_col, Fin.val_cast]))
        (fun c => hrt_par _) (fun c => hrt_grk _)
        (fun c t => Fin.ext (by
          change (Fin.cast hN.symm (F₀.col (supply (Fin.cast hN c) t))).val = c.val
          rw [Fin.val_cast, hsup_col, Fin.val_cast]))
        (fun c t => hsup_rt _ t)
        (fun u => congrArg (Fin.cast hN.symm) (hlocal u))
    exact ⟨G₁, grk₁, ps, cs, w, htr, hnd, hlen, hle, hpw,
      hgw.trans (congrArg (r₀ + ·) hrk1.symm), hrtw, fun h1 => hl (hrk1 ▸ h1)⟩
  | k + 2, _, 0, V, r₀, pol, F₀, grk₀, rt, _, hrt_col, hrt_par, hrt_grk, _, _, hlocal => by
    have hrk0 : hardRank (k + 2) 0 = 2 := hardRank_succ_succ_zero k
    have hN : 2 ^ 2 = 2 ^ hardRank (k + 2) 0 := by rw [hrk0]
    refine hardSchedule_cast hN ?_
    let G₀ : ColoredPointerForest (2 ^ 2) V := ⟨F₀.parent, Fin.cast hN.symm ∘ F₀.col, F₀.acyclic⟩
    obtain ⟨F₁, grk₁, w, htr, hpar_w, hgrk_w, hrt_all, hlose_ex⟩ :=
      tournament _ 2 r₀ G₀ grk₀ (fun c => rt (Fin.cast hN c))
        (fun c₁ c₂ h => Fin.ext (by
          have hv : (Fin.cast hN.symm (F₀.col (rt (Fin.cast hN c₁)))).val =
              (Fin.cast hN.symm (F₀.col (rt (Fin.cast hN c₂)))).val := congrArg Fin.val h
          simp only [Fin.val_cast, hrt_col] at hv
          exact hv))
        (fun c => hrt_par _) (fun c => hrt_grk _)
    obtain ⟨ls, hlose_inj, hlose_ne, hlose_no⟩ := hlose_ex (by decide)
    have hM0 : hardFindCount (k + 2) 0 = 0 := by simp [hardFindCount]
    refine ⟨F₁, grk₁, [], 0, w, htr, List.nodup_nil, hM0.symm, by simp [hM0],
      hpar_w, hgrk_w.trans (congrArg (r₀ + ·) hrk0.symm), hrt_all,
      fun _ => ⟨ls, hlose_inj, hlose_ne, fun j u hu => ?_⟩⟩
    have hc_lose : G₀.col (rt (Fin.cast hN (ls j))) = ls j := Fin.ext (by
      change (Fin.cast hN.symm (F₀.col (rt (Fin.cast hN (ls j))))).val = (ls j).val
      rw [Fin.val_cast, hrt_col, Fin.val_cast])
    have h := hlose_no j
      (fun x hx => by
        change G₀.col (F₀.parent x) ≠ _
        have hx' : G₀.col (F₀.parent x) = G₀.col x := congrArg (Fin.cast hN.symm) (hlocal x)
        rwa [hx']) u (hc_lose.symm ▸ hu)
    exact hc_lose ▸ h
  | k + 2, _, d + 1, V, r₀, pol, F₀, grk₀, rt, supply, hrt_col, hrt_par, hrt_grk, hsup_col,
      hsup_rt, hlocal => by
    set s := hardRank (k + 2) d
    have hs : 2 ≤ s := two_le_hardRank_succ_succ k d
    set S := 2 ^ s
    have hS_pos : 0 < S := Nat.pow_pos (by decide)
    set b := 2 ^ (s - 2)
    have hS_eq : S = 4 * b := by
      calc S = 2 ^ (2 + (s - 2)) := congrArg (2 ^ ·) (by omega)
        _ = 4 * b := Nat.pow_add 2 2 (s - 2)
    have hS_half : S / 2 = 2 * b := by omega
    set rOut := hardRank (k + 1) b
    set K := 2 ^ rOut
    have hK_pos : 1 ≤ K := Nat.one_le_pow rOut 2 (by decide)
    have hrk_eq : hardRank (k + 2) (d + 1) = s + rOut := hardRank_succ_succ_succ k d
    have hN : K * S = 2 ^ hardRank (k + 2) (d + 1) := by
      rw [hrk_eq, Nat.pow_add, Nat.mul_comm]
    refine hardSchedule_cast hN ?_
    let pol' : AdversaryPolicy (K * S) V :=
      ⟨pol.firstWins,
       fun G v =>
         let F' := pol.rewire ⟨G.parent, Fin.cast hN ∘ G.col, G.acyclic⟩ v
         ⟨F'.parent, Fin.cast hN.symm ∘ F'.col, F'.acyclic⟩,
       fun G v => by
         let Fg : ColoredPointerForest (2 ^ hardRank (k + 2) (d + 1)) V :=
           ⟨G.parent, Fin.cast hN ∘ G.col, G.acyclic⟩
         obtain ⟨hc, hr, ho, hi⟩ := pol.valid_rewire Fg v
         have hch := rootChain_parent_independent G Fg rfl V v
         refine ⟨by ext u; simp only [Fg, Function.comp_apply, hc, Fin.val_cast],
           hr, fun u hu => ho u (hch ▸ hu), fun i hil => ?_⟩
         obtain ⟨j, hj, hij, hpij⟩ := hi i (hch ▸ hil)
         exact ⟨j, hch.symm ▸ hj, hij, by simpa only [hch] using hpij⟩⟩
    let col₀ : Fin V → Fin (K * S) := Fin.cast hN.symm ∘ F₀.col
    let G₀ : ColoredPointerForest (K * S) V := ⟨F₀.parent, col₀, F₀.acyclic⟩
    let rt' : Fin (K * S) → Fin V := fun c => rt (Fin.cast hN c)
    let sup' : Fin (K * S) → Fin (2 * (d + 1)) → Fin V := fun c t => supply (Fin.cast hN c) t
    have hrt'_col : ∀ c, col₀ (rt' c) = c := fun c =>
      Fin.ext (by simp only [col₀, rt', Function.comp_apply, hrt_col, Fin.val_cast])
    have hrt'_par : ∀ c, G₀.parent (rt' c) = rt' c := fun c => hrt_par (Fin.cast hN c)
    have hrt'_grk : ∀ c, grk₀ (rt' c) = r₀ := fun c => hrt_grk (Fin.cast hN c)
    have hsup'_col : ∀ c t, col₀ (sup' c t) = c := fun c t =>
      Fin.ext (by simp only [col₀, sup', Function.comp_apply, hsup_col, Fin.val_cast])
    have hsup'_rt : ∀ c t, G₀.parent^[V] (sup' c t) = rt' c := fun c t =>
      hsup_rt (Fin.cast hN c) t
    have hloc' : ∀ u : Fin V, col₀ (G₀.parent u) = col₀ u := fun u => by
      simp only [col₀, G₀, Function.comp_apply, hlocal u]
    -- Phase 1: run inner `(k + 2, d)` sequentially across blocks `0, ..., t - 1`.
    have hphase1 : ∀ (t : ℕ) (ht : t ≤ K),
        ∃ (Gt : ColoredPointerForest (K * S) V) (grkt : Fin V → ℕ)
          (pst : List (Fin (K * S) × Fin (2 * (d + 1)))) (ct : ℕ)
          (wB : Fin t → Fin S) (loseB : Fin t → Fin (S / 2) → Fin S),
          Gt.col = col₀ ∧
          ForestTrace pol'
            (fun u => ∃ (B : Fin K) (x : Fin S), B.val < t ∧ u = rt' (blockJoin B x))
            G₀ grk₀ Gt grkt (t * (S - 1)) (pst.map fun p => sup' p.1 p.2) ct ∧
          pst.Nodup ∧
          (∀ p ∈ pst, p.1.val / S < t ∧ p.2.val < 2 * d) ∧
          pst.length = t * hardFindCount (k + 2) d ∧
          (k + 2) * pst.length ≤ ct ∧
          (∀ u : Fin V, (col₀ (Gt.parent u)).val / S = (col₀ u).val / S) ∧
          (∀ u : Fin V, t ≤ (col₀ u).val / S → Gt.parent u = G₀.parent u) ∧
          (∀ (bIdx : Fin t),
            let B : Fin K := ⟨bIdx.val, Nat.lt_of_lt_of_le bIdx.isLt ht⟩
            Gt.parent (rt' (blockJoin B (wB bIdx))) = rt' (blockJoin B (wB bIdx)) ∧
            grkt (rt' (blockJoin B (wB bIdx))) = r₀ + s ∧
            (∀ x : Fin S, Gt.parent^[V] (rt' (blockJoin B x)) = rt' (blockJoin B (wB bIdx))) ∧
            Function.Injective (loseB bIdx) ∧
            (∀ j, loseB bIdx j ≠ wB bIdx) ∧
            (∀ j (u : Fin V), col₀ u ≠ blockJoin B (loseB bIdx j) →
              col₀ (Gt.parent u) ≠ blockJoin B (loseB bIdx j))) := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨G₀, grk₀, [], 0, Fin.elim0, Fin.elim0, rfl, ?_,
          List.nodup_nil, (fun _ h => False.elim (List.not_mem_nil h)),
          (Nat.zero_mul _).symm, Nat.le_refl 0,
          (fun u => by rw [hloc' u]), (fun _ _ => rfl), fun i => Fin.elim0 i⟩
        rw [Nat.zero_mul, List.map_nil]
        exact .refl G₀ grk₀
      | succ t iht =>
        obtain ⟨Gt, grkt, pst, ct, wB, loseB, hGt_col, htr_t, hpst_nd, hpst_mem, hpst_len,
          hct_le, hblk_cl, hout_t, hprev⟩ := iht (Nat.le_of_succ_le ht)
        let B₀ : Fin K := ⟨t, ht⟩
        let blkCol : Fin V → Fin S := fun u =>
          if (col₀ u).val / S = t then ⟨(col₀ u).val % S, Nat.mod_lt _ hS_pos⟩ else ⟨0, hS_pos⟩
        let Fblk₀ : ColoredPointerForest S V := ⟨Gt.parent, blkCol, Gt.acyclic⟩
        let rtBlk : Fin S → Fin V := fun x => rt' (blockJoin B₀ x)
        let supBlk : Fin S → Fin (2 * d) → Fin V := fun x q =>
          sup' (blockJoin B₀ x) ⟨q.val, by omega⟩
        have hB₀_div : ∀ x : Fin S, (blockJoin B₀ x).val / S = t :=
          fun x => (blockJoin_div_mod B₀ x).2.1
        have hB₀_mod : ∀ x : Fin S, (blockJoin B₀ x).val % S = x.val :=
          fun x => (blockJoin_div_mod B₀ x).2.2
        have hrtBlk_col : ∀ x, Fblk₀.col (rtBlk x) = x := fun x => by
          simp only [Fblk₀, blkCol, rtBlk, hrt'_col, hB₀_div x, ↓reduceIte, hB₀_mod x]
        have hrtBlk_par : ∀ x, Fblk₀.parent (rtBlk x) = rtBlk x := fun x => by
          change Gt.parent (rtBlk x) = rtBlk x
          rw [hout_t _ (by simp only [rtBlk, hrt'_col, hB₀_div x]; exact Nat.le_refl t)]
          exact hrt'_par _
        have hrtBlk_grk : ∀ x, grkt (rtBlk x) = r₀ := fun x => by
          rw [htr_t.grk_of_not_R fun ⟨B, y, hBt, heq⟩ => by
            have hB := (blockJoin_injective ((hrt'_col _).symm.trans
              ((congrArg col₀ heq).trans (hrt'_col _)))).1
            simp only [B₀, Fin.ext_iff] at hB
            omega]
          exact hrt'_grk _
        have hsupBlk_col : ∀ x q, Fblk₀.col (supBlk x q) = x := fun x q => by
          simp only [Fblk₀, blkCol, supBlk, hsup'_col, hB₀_div x, ↓reduceIte, hB₀_mod x]
        have hsupBlk_rt : ∀ x q, Fblk₀.parent^[V] (supBlk x q) = rtBlk x := fun x q => by
          have h0 : G₀.parent^[V] (supBlk x q) = G₀.parent^[V] (rtBlk x) :=
            (hsup'_rt _ _).trans (Function.iterate_fixed (hrt'_par _) V).symm
          exact (htr_t.same_root h0).trans (Function.iterate_fixed (hrtBlk_par x) V)
        have hblk_local : ∀ u : Fin V, Fblk₀.col (Fblk₀.parent u) = Fblk₀.col u := fun u => by
          simp only [Fblk₀, blkCol, hblk_cl u]
          by_cases hu : (col₀ u).val / S = t
          · simp only [hu, ↓reduceIte, hout_t u (Nat.le_of_eq hu.symm), hloc' u]
          · simp only [hu, ↓reduceIte]
        obtain ⟨Fblk₁, grk₁, psBlk, cBlk, w₀, htrBlk, hpsBlk_nd, hpsBlk_len, hcBlk_le,
          hw₀_par, hw₀_grk, hw₀_rt, hlose₀_ex⟩ :=
          hardSchedule_aux (k + 2) (by omega) d r₀ (recolorPolicy pol' col₀) Fblk₀ grkt
            rtBlk supBlk hrtBlk_col hrtBlk_par hrtBlk_grk hsupBlk_col hsupBlk_rt hblk_local
        obtain ⟨lose₀, hlose₀_inj, hlose₀_ne, hlose₀_no⟩ := hlose₀_ex (by omega)
        let G₁ : ColoredPointerForest (K * S) V := ⟨Fblk₁.parent, col₀, Fblk₁.acyclic⟩
        have htrLift : ForestTrace pol' (fun u => ∃ x : Fin S, u = rtBlk x) Gt grkt G₁ grk₁
            (S - 1) (psBlk.map fun p => supBlk p.1 p.2) cBlk := by
          have hGt_eq : Gt = ⟨Fblk₀.parent, col₀, Fblk₀.acyclic⟩ := by
            ext u <;> simp only [Fblk₀, hGt_col]
          rw [hGt_eq]
          exact ForestTrace.blockLift pol' col₀ B₀ hS_pos htrBlk rfl
            (fun u hu => (hblk_cl u).trans hu)
            (fun _ ⟨x, hx⟩ => by subst hx; exact (hrt'_col _).symm ▸ hB₀_div x)
            (fun v hv => by
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
              simp only [supBlk, hsup'_col]
              exact hB₀_div p.1)
        obtain ⟨hcl_B₀, hout_B₀⟩ := htrLift.closed_outside
          (S := fun u => (col₀ u).val / S = t)
          (fun u hu => (hblk_cl u).trans hu)
          (fun _ ⟨x, hx⟩ => by subst hx; simp only [rtBlk, hrt'_col]; exact hB₀_div x)
          (fun v hv => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
            simp only [supBlk, hsup'_col]
            exact hB₀_div p.1)
        let liftPair : Fin S × Fin (2 * d) → Fin (K * S) × Fin (2 * (d + 1)) :=
          fun p => (blockJoin B₀ p.1, ⟨p.2.val, by omega⟩)
        have hlift_inj : Function.Injective liftPair := fun p₁ p₂ h => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (blockJoin_injective h1).2 (Fin.ext (Fin.mk.inj h2))
        let ps₁ := pst ++ psBlk.map liftPair
        have hmap_eq : (ps₁.map fun p => sup' p.1 p.2) =
            (pst.map fun p => sup' p.1 p.2) ++ (psBlk.map fun p => supBlk p.1 p.2) := by
          simp only [ps₁, List.map_append, List.map_map]
          rfl
        have htr_comb : ForestTrace pol'
            (fun u => ∃ (B : Fin K) (x : Fin S), B.val < t + 1 ∧ u = rt' (blockJoin B x))
            G₀ grk₀ G₁ grk₁ ((t + 1) * (S - 1)) (ps₁.map fun p => sup' p.1 p.2) (ct + cBlk) := by
          rw [Nat.succ_mul, hmap_eq]
          exact (htr_t.mono fun _ ⟨B, x, hB, hu⟩ => ⟨B, x, Nat.lt_succ_of_lt hB, hu⟩).trans
            (htrLift.mono fun _ ⟨x, hu⟩ => ⟨B₀, x, Nat.lt_succ_self t, hu⟩)
        have hps₁_nd : ps₁.Nodup := by
          refine List.nodup_append.mpr
            ⟨hpst_nd, hpsBlk_nd.map hlift_inj, fun p₁ hp₁ p₂ hp₂ hpq => ?_⟩
          subst hpq
          have hlt_t := (hpst_mem p₁ hp₁).1
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp₂
          simp only [liftPair, hB₀_div q.1] at hlt_t
          omega
        have hps₁_mem : ∀ p ∈ ps₁, p.1.val / S < t + 1 ∧ p.2.val < 2 * d := by
          intro p hp
          rcases List.mem_append.mp hp with hp₁ | hp₂
          · obtain ⟨h1, h2⟩ := hpst_mem p hp₁
            exact ⟨Nat.lt_succ_of_lt h1, h2⟩
          · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp₂
            exact ⟨by simp only [liftPair, hB₀_div q.1]; omega, q.2.isLt⟩
        have hps₁_len : ps₁.length = (t + 1) * hardFindCount (k + 2) d := by
          simp only [ps₁, List.length_append, List.length_map, hpst_len, hpsBlk_len, Nat.succ_mul]
        have hblk_cl₁ : ∀ u : Fin V, (col₀ (G₁.parent u)).val / S = (col₀ u).val / S := by
          intro u
          by_cases hu : (col₀ u).val / S = t
          · exact (hcl_B₀ u hu).trans hu.symm
          · rw [hout_B₀ u hu]; exact hblk_cl u
        have hout₁ : ∀ u : Fin V, t + 1 ≤ (col₀ u).val / S → G₁.parent u = G₀.parent u := by
          intro u hu
          rw [hout_B₀ u (by omega)]
          exact hout_t u (by omega)
        let wB' : Fin (t + 1) → Fin S := fun i =>
          if hi : i.val < t then wB ⟨i.val, hi⟩ else w₀
        let loseB' : Fin (t + 1) → Fin (S / 2) → Fin S := fun i =>
          if hi : i.val < t then loseB ⟨i.val, hi⟩ else lose₀
        refine ⟨G₁, grk₁, ps₁, ct + cBlk, wB', loseB', rfl, htr_comb, hps₁_nd, hps₁_mem,
          hps₁_len, ?_, hblk_cl₁, hout₁, fun bIdx => ?_⟩
        · rw [List.length_append, List.length_map, Nat.mul_add, hpsBlk_len]
          exact Nat.add_le_add hct_le hcBlk_le
        · by_cases hi : bIdx.val < t
          · simp only [wB', loseB', hi, ↓reduceDIte]
            let B : Fin K := ⟨bIdx.val, Nat.lt_of_lt_of_le bIdx.isLt ht⟩
            obtain ⟨hp_w, hg_w, hrt_w, hli, hln, hlno⟩ := hprev ⟨bIdx.val, hi⟩
            have hB_ne : ∀ x : Fin S, (col₀ (rt' (blockJoin B x))).val / S ≠ t := fun x => by
              rw [hrt'_col, show (blockJoin B x).val / S = B.val from (blockJoin_div_mod B x).2.1]
              exact Nat.ne_of_lt hi
            have hp_w' : G₁.parent (rt' (blockJoin B (wB ⟨bIdx.val, hi⟩))) =
                rt' (blockJoin B (wB ⟨bIdx.val, hi⟩)) :=
              (hout_B₀ _ (hB_ne _)).trans hp_w
            have hg_w' : grk₁ (rt' (blockJoin B (wB ⟨bIdx.val, hi⟩))) = r₀ + s := by
              rw [htrLift.grk_of_not_R fun ⟨x, hx⟩ =>
                hB_ne _ (by rw [hx]; simp only [rtBlk, hrt'_col, hB₀_div x])]
              exact hg_w
            have hrt_w' : ∀ x : Fin S, G₁.parent^[V] (rt' (blockJoin B x)) =
                rt' (blockJoin B (wB ⟨bIdx.val, hi⟩)) := fun x =>
              (htrLift.same_root ((hrt_w x).trans (Function.iterate_fixed hp_w V).symm)).trans
                (Function.iterate_fixed hp_w' V)
            have hlno' : ∀ j u, col₀ u ≠ blockJoin B (loseB ⟨bIdx.val, hi⟩ j) →
                col₀ (G₁.parent u) ≠ blockJoin B (loseB ⟨bIdx.val, hi⟩ j) := fun j u hu => by
              by_cases hut : (col₀ u).val / S = t
              · intro heq
                have hd := hcl_B₀ u hut
                rw [heq, show (blockJoin B _).val / S = B.val from
                  (blockJoin_div_mod B _).2.1] at hd
                exact Nat.ne_of_lt hi hd
              · rw [hout_B₀ u hut]
                exact hlno j u hu
            exact ⟨hp_w', hg_w', hrt_w', hli, hln, hlno'⟩
          · have hit : bIdx.val = t := by omega
            have hB_eq : (⟨bIdx.val, Nat.lt_of_lt_of_le bIdx.isLt ht⟩ : Fin K) = B₀ := Fin.ext hit
            simp only [wB', loseB', hi, ↓reduceDIte, hB_eq]
            refine ⟨hw₀_par, hw₀_grk, hw₀_rt, hlose₀_inj, hlose₀_ne, fun j u hu => ?_⟩
            by_cases hut : (col₀ u).val / S = t
            · have hblk_ne : Fblk₁.col u ≠ lose₀ j := by
                rw [htrBlk.col_eq]
                intro hmod
                have hmv : (col₀ u).val % S = (lose₀ j).val := by
                  have hv := congrArg Fin.val hmod
                  simpa only [Fblk₀, blkCol, hut, ↓reduceIte] using hv
                apply hu
                apply Fin.ext
                rw [← Nat.div_add_mod (col₀ u).val S,
                  ← Nat.div_add_mod (blockJoin B₀ (lose₀ j)).val S,
                  hut, hmv, hB₀_div, hB₀_mod]
              have hres := hlose₀_no j u hblk_ne
              rw [htrBlk.col_eq] at hres
              intro heq
              apply hres
              change blkCol (G₁.parent u) = lose₀ j
              exact Fin.ext (by simp only [blkCol, heq, hB₀_div, hB₀_mod, ↓reduceIte])
            · intro heq
              have hd := hblk_cl₁ u
              rw [heq, hB₀_div] at hd
              exact hut hd.symm
    obtain ⟨GK, grkK, psK, cK, wB, loseB, _, htrK, hpsK_nd, hpsK_mem, hpsK_len, hcK_le,
      hblkK, _, hblocks⟩ := hphase1 K (Nat.le_refl K)
    -- Phase 2: execute outer `(k + 1, b)` on the `K` coarsened blocks.
    let coarseCol : Fin V → Fin K := fun u =>
      ⟨(col₀ u).val / S,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S K]; exact (col₀ u).isLt)⟩
    let Fout₀ : ColoredPointerForest K V := ⟨GK.parent, coarseCol, GK.acyclic⟩
    let rtOut : Fin K → Fin V := fun B => rt' (blockJoin B (wB B))
    let qSlot : Fin (2 * (d + 1)) := ⟨2 * d, by omega⟩
    let supOut : Fin K → Fin (2 * b) → Fin V := fun B j =>
      sup' (blockJoin B (loseB B (Fin.cast hS_half.symm j))) qSlot
    have hsupOut_rt : ∀ B j, Fout₀.parent^[V] (supOut B j) = rtOut B := fun B j => by
      let c := blockJoin B (loseB B (Fin.cast hS_half.symm j))
      have h0 : G₀.parent^[V] (sup' c qSlot) = G₀.parent^[V] (rt' c) :=
        (hsup'_rt c qSlot).trans (Function.iterate_fixed (hrt'_par c) V).symm
      exact (htrK.same_root h0).trans ((hblocks B).2.2.1 _)
    obtain ⟨Fout₁, grk₂, psOut, cCoarse, Bwin, htrOut, hpsOut_nd, hpsOut_len, hcOut_le,
      hBwin_par, hBwin_grk, hBwin_rt, _⟩ :=
      hardSchedule_aux (k + 1) (Nat.succ_pos k) b (r₀ + s) (recolorPolicy pol' col₀)
        Fout₀ grkK rtOut supOut
        (fun B => Fin.ext (by
          change (col₀ (rtOut B)).val / S = B.val
          rw [show rtOut B = rt' (blockJoin B (wB B)) from rfl, hrt'_col]
          exact (blockJoin_div_mod B _).2.1))
        (fun B => (hblocks B).1)
        (fun B => (hblocks B).2.1)
        (fun B j => Fin.ext (by
          change (col₀ (supOut B j)).val / S = B.val
          simp only [supOut, hsup'_col]
          exact (blockJoin_div_mod B _).2.1))
        hsupOut_rt
        (fun u => Fin.ext (hblkK u))
    have hsupOut_col_inj : Function.Injective (fun p : Fin K × Fin (2 * b) =>
        col₀ (supOut p.1 p.2)) := by
      rintro ⟨B₁, j₁⟩ ⟨B₂, j₂⟩ h
      simp only [supOut, hsup'_col] at h
      obtain ⟨hB, hl⟩ := blockJoin_injective h
      subst hB
      exact Prod.ext rfl (Fin.cast_injective _ ((hblocks B₁).2.2.2.1 hl))
    have hqsOut_nd : ((psOut.map fun p => supOut p.1 p.2).map col₀).Nodup := by
      rw [List.map_map]
      exact hpsOut_nd.map hsupOut_col_inj
    obtain ⟨cFine, htrStar, hcFine_le⟩ := ForestTrace.starLift pol' col₀ htrOut rfl hqsOut_nd
      (fun v hv _ ⟨B', hB'⟩ => by
        subst hB'
        obtain ⟨⟨Bp, jp⟩, _, rfl⟩ := List.mem_map.mp hv
        simp only [rtOut, supOut, hrt'_col, hsup'_col]
        intro heq
        obtain ⟨hBeq, hweq⟩ := blockJoin_injective heq
        subst hBeq
        exact (hblocks B').2.2.2.2.1 _ hweq.symm)
      (fun v hv u hu => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
        simp only [supOut, hsup'_col] at hu ⊢
        exact (hblocks p.1).2.2.2.2.2 _ u hu)
      (fun _ _ u hu => by
        change (col₀ (GK.parent u)).val / S = _
        rw [hblkK u, hu])
    let G₂ : ColoredPointerForest (K * S) V := ⟨Fout₁.parent, col₀, Fout₁.acyclic⟩
    have hGK_eq : GK = ⟨Fout₀.parent, col₀, Fout₀.acyclic⟩ := by
      ext u <;> simp only [Fout₀, htrK.col_eq]; rfl
    let liftOut : Fin K × Fin (2 * b) → Fin (K * S) × Fin (2 * (d + 1)) :=
      fun p => (blockJoin p.1 (loseB p.1 (Fin.cast hS_half.symm p.2)), qSlot)
    let psAll := psK ++ psOut.map liftOut
    have hlinks_eq : K * (S - 1) + (K - 1) = K * S - 1 := by
      have hKS : K ≤ K * S := Nat.le_mul_of_pos_right K hS_pos
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    have hqs_eq : (psAll.map fun p => sup' p.1 p.2) =
        (psK.map fun p => sup' p.1 p.2) ++ (psOut.map fun p => supOut p.1 p.2) := by
      simp only [psAll, List.map_append, List.map_map]
      rfl
    have htrAll : ForestTrace pol' (fun u => ∃ c, u = rt' c) G₀ grk₀ G₂ grk₂
        (K * S - 1) (psAll.map fun p => sup' p.1 p.2) (cK + cFine) := by
      rw [← hlinks_eq, hqs_eq]
      refine (htrK.mono fun _ ⟨B, x, _, hu⟩ => ⟨blockJoin B x, hu⟩).trans ?_
      rw [hGK_eq]
      exact htrStar.mono fun _ ⟨B, hu⟩ => ⟨blockJoin B (wB B), hu⟩
    have hpsAll_nd : psAll.Nodup := by
      refine List.nodup_append.mpr ⟨hpsK_nd, hpsOut_nd.map ?_, fun p₁ hp₁ p₂ hp₂ hpq => ?_⟩
      · rintro ⟨B₁, j₁⟩ ⟨B₂, j₂⟩ h
        obtain ⟨hB, hl⟩ := blockJoin_injective (Prod.mk.inj h).1
        subst hB
        exact Prod.ext rfl (Fin.cast_injective _ ((hblocks B₁).2.2.2.1 hl))
      · subst hpq
        have h2 := (hpsK_mem p₁ hp₁).2
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp₂
        simp only [liftOut, qSlot] at h2
        omega
    have hpsAll_len : psAll.length = hardFindCount (k + 2) (d + 1) := by
      simp only [psAll, List.length_append, List.length_map, hpsK_len, hpsOut_len]
      exact hardFindCount_succ_succ_succ k d
    have hcross_le : (k + 2) * hardFindCount (k + 2) (d + 1) ≤ cK + cFine := by
      rw [← hpsAll_len, List.length_append, List.length_map, Nat.mul_add]
      have h2 : (k + 2) * psOut.length ≤ cFine := by
        have hfl : cCoarse + psOut.length ≤ cFine := by simpa only [List.length_map] using hcFine_le
        have hol : (k + 1) * psOut.length ≤ cCoarse := hpsOut_len.symm ▸ hcOut_le
        rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      exact Nat.add_le_add hcK_le h2
    let wFinal := blockJoin Bwin (wB Bwin)
    have hrt_final : ∀ c : Fin (K * S), G₂.parent^[V] (rt' c) = rt' wFinal := fun c => by
      let B : Fin K :=
        ⟨c.val / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S K]; exact c.isLt)⟩
      let x : Fin S := ⟨c.val % S, Nat.mod_lt _ hS_pos⟩
      have hc_eq : c = blockJoin B x := Fin.ext (by
        simp only [blockJoin, B, x]
        rw [Nat.mul_comm (c.val / S) S, Nat.div_add_mod])
      rw [hc_eq]
      have hmid : GK.parent^[V] (rt' (blockJoin B x)) = GK.parent^[V] (rtOut B) :=
        ((hblocks B).2.2.1 x).trans (Function.iterate_fixed (hblocks B).1 V).symm
      rw [hGK_eq] at hmid
      exact (htrStar.same_root hmid).trans (hBwin_rt B)
    have hhalf_eq : K * (S / 2) = K * S / 2 := by
      rw [hS_half, hS_eq, show 4 * b = 2 * b * 2 by omega, ← Nat.mul_assoc K (2 * b) 2,
        Nat.mul_div_cancel _ (by decide)]
    have hSh_pos : 0 < S / 2 := by omega
    let idxB : Fin (K * S / 2) → Fin K := fun idx =>
      ⟨idx.val / (S / 2),
        Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm (S / 2) K, hhalf_eq]
          exact idx.isLt)⟩
    let idxJ : Fin (K * S / 2) → Fin (S / 2) := fun idx =>
      ⟨idx.val % (S / 2), Nat.mod_lt _ hSh_pos⟩
    let loseAll : Fin (K * S / 2) → Fin (K * S) := fun idx =>
      blockJoin (idxB idx) (loseB (idxB idx) (idxJ idx))
    refine ⟨G₂, grk₂, psAll, cK + cFine, wFinal, htrAll, hpsAll_nd, hpsAll_len, hcross_le,
      hBwin_par, by
        have hg : grk₂ (rtOut Bwin) = r₀ + s + rOut := hBwin_grk
        change grk₂ (rtOut Bwin) = r₀ + hardRank (k + 2) (d + 1)
        rw [hrk_eq]
        omega,
      hrt_final, fun _ => ⟨loseAll, ?_, ?_, ?_⟩⟩
    · intro i₁ i₂ heq
      obtain ⟨hB, hl⟩ := blockJoin_injective heq
      have hBval : i₁.val / (S / 2) = i₂.val / (S / 2) := congrArg Fin.val hB
      have hj_eq : idxJ i₁ = idxJ i₂ := by
        have hl' : ∀ (a b : Fin K) (ja jb : Fin (S / 2)),
            a = b → loseB a ja = loseB b jb → ja = jb := by
          rintro a _ ja jb rfl h
          exact (hblocks a).2.2.2.1 h
        exact hl' _ _ _ _ hB hl
      have hJval : i₁.val % (S / 2) = i₂.val % (S / 2) := congrArg Fin.val hj_eq
      exact Fin.ext (by
        rw [← Nat.div_add_mod i₁.val (S / 2), ← Nat.div_add_mod i₂.val (S / 2), hBval, hJval])
    · intro idx heq
      obtain ⟨hB, hl⟩ := blockJoin_injective heq
      exact (hblocks (idxB idx)).2.2.2.2.1 (idxJ idx) (by cases hB; exact hl)
    · intro idx
      exact htrStar.no_enter id (loseAll idx)
        (fun _ ⟨B', hB'⟩ => by
          subst hB'
          change col₀ (rt' (blockJoin B' (wB B'))) ≠ loseAll idx
          rw [hrt'_col]
          intro heq
          obtain ⟨hBeq, hweq⟩ := blockJoin_injective heq
          exact (hblocks (idxB idx)).2.2.2.2.1 (idxJ idx) (by cases hBeq; exact hweq.symm))
        ((hblocks (idxB idx)).2.2.2.2.2 (idxJ idx))

/-- **Universal Separable Ancestor-Rewiring Lower Bound** (in the memoryless-on-forest-state
strict-ancestor-rewiring model `AdversaryPolicy`, cf. [Tarjan1979]): for all `k ≥ 1`, `d : ℕ`,
every valid multi-token forest `F₀`, and every `AdversaryPolicy`, there exists a valid execution
(linking only equal-size, equal-rank components) issuing `hardFindCount k d` queries and
traversing at least `k * hardFindCount k d` color-changing parent pointers. -/
theorem exists_validForestExec_hardSchedule {k : ℕ} (hk : 1 ≤ k) (d : ℕ) {V : ℕ}
    (pol : AdversaryPolicy (2 ^ hardRank k d) V)
    (F₀ : ColoredPointerForest (2 ^ hardRank k d) V)
    (tok : Fin (2 ^ hardRank k d) → Fin V)
    (htok : ∀ c : Fin (2 ^ hardRank k d), F₀.col (tok c) = c)
    (hinit : ∀ u : Fin V, F₀.col (F₀.parent u) = F₀.col u)
    (hroot : ∀ c : Fin (2 ^ hardRank k d), F₀.parent (tok c) = tok c) :
    ∃ (F₁ : ColoredPointerForest (2 ^ hardRank k d) V) (crossSteps : ℕ),
      IsValidForestExec pol F₀ F₁ (hardFindCount k d) crossSteps ∧
      k * hardFindCount k d ≤ crossSteps := by
  obtain ⟨F₁, _, ps, crossSteps, _, htr, _, hlen, hle, _⟩ :=
    hardSchedule_aux k hk d 0 pol F₀ (fun _ => 0) tok (fun c _ => tok c)
      htok hroot (fun _ => rfl) (fun c _ => htok c)
      (fun c _ => Function.iterate_fixed (hroot c) V) hinit
  have hexec := htr.toExec
  rw [List.length_map, hlen] at hexec
  exact ⟨F₁, crossSteps, hexec, hle⟩

/-! ### 3. Two-Sided Inverse-Ackermann Sandwich, `UnionFind.run` Pincer & Pure-Query Contrast -/

private theorem two_mul_ackermann_lt_succ {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    2 * Nat.ackermann k j + 2 < Nat.ackermann k (j + 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  set A := Nat.ackermann (k' + 2) j
  have h1 : A + 1 ≤ (Nat.ackermann (k' + 1))^[j + 1] (j + 1) :=
    (Nat.ackermann_strictMono_right (k' + 1)).iterate (j + 1) (Nat.lt_succ_self j)
  have h2 : Nat.ackermann (k' + 1) (A + 1) ≤ Nat.ackermann (k' + 2) (j + 1) := by
    calc Nat.ackermann (k' + 1) (A + 1)
        ≤ Nat.ackermann (k' + 1) ((Nat.ackermann (k' + 1))^[j + 1] (j + 1)) :=
          Nat.ackermann_monotone_right (k' + 1) h1
      _ = Nat.ackermann (k' + 2) (j + 1) :=
          (Function.iterate_succ_apply' (Nat.ackermann (k' + 1)) (j + 1) (j + 1)).symm
  have h3 : 2 * (A + 1) + 1 ≤ Nat.ackermann (k' + 1) (A + 1) := by
    have hm : Nat.ackermann 1 (A + 1) ≤ Nat.ackermann (k' + 1) (A + 1) :=
      Nat.ackermann_monotone_left (A + 1) (Nat.succ_le_succ (Nat.zero_le k'))
    rwa [Nat.ackermann_one] at hm
  omega

private theorem self_le_two_pow_pred_add_two : ∀ s : ℕ, 2 ≤ s → s ≤ 2 ^ (s - 1) + 2
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, _ => by decide
  | s + 3, _ => by
    have ih : s + 2 ≤ 2 ^ (s + 1) + 2 := self_le_two_pow_pred_add_two (s + 2) (by omega)
    have hpos : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ 2 (by decide)
    have hp : 2 ^ (s + 2) = 2 ^ (s + 1) * 2 := Nat.pow_succ 2 (s + 1)
    change s + 3 ≤ 2 ^ (s + 2) + 2
    omega

private theorem hardRank_lt_ackermann_upper :
    ∀ (k : ℕ), 1 ≤ k → ∀ d : ℕ, hardRank k d < Nat.ackermann (k + 1) (2 * d + 2)
  | 0, hk, _ => absurd hk (by decide)
  | 1, _, d => by
    have hlt : 2 * d + 2 < Nat.ackermann 2 (2 * d + 2) := Nat.lt_ackermann 2 (2 * d + 2)
    rw [hardRank_one]
    change 2 * d < Nat.ackermann 2 (2 * d + 2)
    omega
  | k + 2, _, d => by
    have ihk := hardRank_lt_ackermann_upper (k + 1) (Nat.succ_pos k)
    have hiter : ∀ t : ℕ, hardRank (k + 2) t ≤ (Nat.ackermann (k + 2))^[2 * t] 2 := by
      intro t
      induction t with
      | zero => simp only [hardRank_succ_succ_zero, Nat.mul_zero, Function.iterate_zero_apply,
          le_refl]
      | succ t iht =>
        set s := hardRank (k + 2) t
        have hs : 2 ≤ s := two_le_hardRank_succ_succ k t
        set x := 2 ^ (s - 2)
        have h2x : 2 * x = 2 ^ (s - 1) := by
          rw [show s - 1 = (s - 2) + 1 by omega, Nat.pow_succ']
        have hstep1 : 2 * x + 3 ≤ Nat.ackermann (k + 2) s := by
          have ha2 : Nat.ackermann 2 s ≤ Nat.ackermann (k + 2) s :=
            Nat.ackermann_monotone_left s (by omega)
          rw [Nat.ackermann_two] at ha2
          have hpow : 2 ^ (s + 1) = 4 * 2 ^ (s - 1) := by
            rw [show s + 1 = 2 + (s - 1) by omega, Nat.pow_add]
          have hp1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ 2 (by decide)
          have hmul : 12 * 2 ^ (s - 1) ≤ 2 ^ (s + 1) * (s + 1) := by
            calc 12 * 2 ^ (s - 1) = 4 * 2 ^ (s - 1) * 3 := by omega
              _ ≤ 4 * 2 ^ (s - 1) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 ^ (s + 1) * (s + 1) := by rw [hpow]
          omega
        have hs_le : s ≤ Nat.ackermann (k + 2) (2 * x + 2) :=
          ((self_le_two_pow_pred_add_two s hs).trans (by omega)).trans
            (Nat.le_of_lt (Nat.lt_ackermann (k + 2) (2 * x + 2)))
        have hsum : s + hardRank (k + 1) x ≤ Nat.ackermann (k + 2) (2 * x + 3) := by
          have hrk : hardRank (k + 1) x < Nat.ackermann (k + 2) (2 * x + 2) := ihk x
          have hdouble : 2 * Nat.ackermann (k + 2) (2 * x + 2) + 2 <
              Nat.ackermann (k + 2) (2 * x + 3) :=
            two_mul_ackermann_lt_succ (k := k + 2) (by omega) (2 * x + 2)
          omega
        have hstep2 : s + hardRank (k + 1) x ≤ (Nat.ackermann (k + 2))^[2] s :=
          hsum.trans (Nat.ackermann_monotone_right (k + 2) hstep1)
        rw [hardRank_succ_succ_succ, Nat.mul_succ, Nat.add_comm (2 * t) 2,
          Function.iterate_add_apply]
        exact hstep2.trans (((Nat.ackermann_monotone_right (k + 2)).iterate 2) iht)
    have hmono : (Nat.ackermann (k + 2))^[2 * d] 2 ≤
        (Nat.ackermann (k + 2))^[2 * d] (2 * d + 2) :=
      ((Nat.ackermann_monotone_right (k + 2)).iterate (2 * d)) (by omega)
    have hlt_it : (Nat.ackermann (k + 2))^[2 * d] (2 * d + 2) <
        Nat.ackermann (k + 3) (2 * d + 2) := by
      rw [Nat.ackermann_succ]
      exact (Nat.ackermann_strictMono_right (k + 2)).strictMono_iterate_of_lt_map
        (Nat.lt_ackermann (k + 2) (2 * d + 2)) (by omega)
    exact ((hiter d).trans hmono).trans_lt hlt_it

private theorem ackermann_apply_le_succ {k q x : ℕ} (hq : 1 ≤ q)
    (hx : x ≤ Nat.ackermann k (q + 1)) :
    Nat.ackermann k x ≤ Nat.ackermann (k + 1) (q + 1) :=
  (Nat.ackermann_monotone_right k hx).trans
    (Function.monotone_iterate_of_id_le
      (fun y => Nat.le_of_lt (Nat.lt_ackermann k y)) (by omega : 2 ≤ q + 2) (q + 1))

private theorem two_mul_four_pow_lt_ackermann {q : ℕ} (hq : 1 ≤ q) :
    ∀ k : ℕ, 2 * (4 ^ k * q) + 3 ≤ Nat.ackermann (k + 2) (q + 1)
  | 0 => by
    rw [Nat.ackermann_two, Nat.pow_zero, Nat.one_mul]
    have hpow : 8 ≤ 2 ^ (q + 2) := by
      calc (8 : ℕ) = 2 ^ 3 := rfl
        _ ≤ 2 ^ (q + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 8 * q + 16 ≤ 2 ^ (q + 2) * (q + 2) := by
      calc 8 * q + 16 = 8 * (q + 2) := by omega
        _ ≤ 2 ^ (q + 2) * (q + 2) := Nat.mul_le_mul_right _ hpow
    change 2 * q + 3 ≤ 2 ^ (q + 2) * (q + 2) - 1
    omega
  | k + 1 => by
    set X := 2 * (4 ^ k * q) + 3
    have ih : X ≤ Nat.ackermann (k + 2) (q + 1) := two_mul_four_pow_lt_ackermann hq k
    have hX : 5 ≤ X := by
      have hp : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      have hm : 1 ≤ 4 ^ k * q := Nat.mul_le_mul hp hq
      omega
    have hstep : 2 ^ (X + 1) * (X + 1) - 1 ≤ Nat.ackermann (k + 3) (q + 1) := by
      rw [← Nat.ackermann_two]
      exact (Nat.ackermann_monotone_left X (by omega)).trans (ackermann_apply_le_succ hq ih)
    have hp6 : 64 ≤ 2 ^ (X + 1) := by
      calc (64 : ℕ) = 2 ^ 6 := rfl
        _ ≤ 2 ^ (X + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 64 * X + 64 ≤ 2 ^ (X + 1) * (X + 1) := by
      calc 64 * X + 64 = 64 * (X + 1) := by omega
        _ ≤ 2 ^ (X + 1) * (X + 1) := Nat.mul_le_mul_right _ hp6
    have htarget : 2 * (4 ^ (k + 1) * q) + 3 ≤ 4 * X := by
      have hexp : 4 ^ (k + 1) * q = 4 * (4 ^ k * q) := by rw [Nat.pow_succ', Nat.mul_assoc]
      rw [hexp]
      omega
    change 2 * (4 ^ (k + 1) * q) + 3 ≤ Nat.ackermann (k + 3) (q + 1)
    omega

private theorem hardParams_div {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    let N := 2 ^ hardRank k (4 ^ (k - 1) * q)
    ((N - 1) + q * N) / N = q := by
  intro N
  have hd : 1 ≤ 4 ^ (k - 1) * q := Nat.mul_le_mul (Nat.one_le_pow _ 4 (by decide)) hq
  have hrk : 2 ≤ hardRank k (4 ^ (k - 1) * q) := by
    have h := two_mul_le_hardRank hk hd
    omega
  have hN : 2 ≤ N := by
    calc (2 : ℕ) = 2 ^ 1 := rfl
      _ ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Upper bound `Nat.inverseAckermannTwo m N ≤ k + 2` for all `k, q ≥ 1`. -/
theorem inverseAckermannTwo_hardParams_le {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    let N := 2 ^ hardRank k (4 ^ (k - 1) * q)
    let m := (N - 1) + q * N
    Nat.inverseAckermannTwo m N ≤ k + 2 := by
  intro N m
  rw [Nat.inverseAckermannTwo, Nat.inverseAckermannAt_le_iff (by omega),
    show m / N = q from hardParams_div hk hq, max_eq_right (Nat.succ_pos q)]
  have hlog : Nat.log 2 N = hardRank k (4 ^ (k - 1) * q) :=
    Nat.log_pow (b := 2) (by decide) _
  rw [hlog]
  set d := 4 ^ (k - 1) * q
  have hrk : hardRank k d < Nat.ackermann (k + 1) (2 * d + 2) :=
    hardRank_lt_ackermann_upper k hk d
  have hd_le : 2 * d + 3 ≤ Nat.ackermann (k + 1) (q + 1) := by
    simpa only [show (k - 1) + 2 = k + 1 by omega] using
      two_mul_four_pow_lt_ackermann hq (k - 1)
  have hq_le : q + 1 < Nat.ackermann (k + 1) (2 * d + 2) := by
    have hqd : q ≤ d := Nat.le_mul_of_pos_left q (Nat.pow_pos (by decide))
    exact lt_of_le_of_lt (by omega) (Nat.lt_ackermann (k + 1) (2 * d + 2))
  have hdouble : 2 * Nat.ackermann (k + 1) (2 * d + 2) + 2 < Nat.ackermann (k + 1) (2 * d + 3) :=
    two_mul_ackermann_lt_succ (k := k + 1) (by omega) (2 * d + 2)
  have hstep : Nat.ackermann (k + 1) (2 * d + 3) ≤ Nat.ackermann (k + 2) (q + 1) :=
    ackermann_apply_le_succ hq hd_le
  omega

/-- **Tarjan–van Leeuwen Path-Halving and Path-Splitting `Ω(m · α(m, N))` Lower Bound:** on the
discrete forest of size `N = 2 ^ hardRank k (4 ^ (k - 1) * q)` (`k, q ≥ 1`), for **every**
root-link tie-breaking rule `firstWins`, both exact path halving and exact path splitting give
valid `AdversaryPolicy` instances and admit valid executions of `q * N` finds whose unpadded
color-changing traversals satisfy `k * (q * N) ≤ crossSteps` and
`m * (Nat.inverseAckermannTwo m N - 2) ≤ 2 * crossSteps`. -/
theorem pathHalving_and_pathSplitting_omega_inverseAckermann {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    let d := 4 ^ (k - 1) * q
    let N := 2 ^ hardRank k d
    let m := (N - 1) + q * N
    let F₀ : ColoredPointerForest N N := ⟨id, id, fun _ => rfl⟩
    (∀ firstWins : (Fin N → Fin N) → Fin N → Fin N → Bool,
      ∃ (polHalve : AdversaryPolicy N N) (F₁ : ColoredPointerForest N N) (crossSteps : ℕ),
        polHalve.firstWins = firstWins ∧
        (∀ F v, (polHalve.rewire F v).parent = pathHalveChain F.parent (rootChain F N v)) ∧
        IsValidForestExec polHalve F₀ F₁ (q * N) crossSteps ∧
        k * (q * N) ≤ crossSteps ∧
        m * (Nat.inverseAckermannTwo m N - 2) ≤ 2 * crossSteps) ∧
    (∀ firstWins : (Fin N → Fin N) → Fin N → Fin N → Bool,
      ∃ (polSplit : AdversaryPolicy N N) (F₁ : ColoredPointerForest N N) (crossSteps : ℕ),
        polSplit.firstWins = firstWins ∧
        (∀ F v, (polSplit.rewire F v).parent = pathSplitParent F v) ∧
        IsValidForestExec polSplit F₀ F₁ (q * N) crossSteps ∧
        k * (q * N) ≤ crossSteps ∧
        m * (Nat.inverseAckermannTwo m N - 2) ≤ 2 * crossSteps) := by
  intro d N m F₀
  have hM : hardFindCount k d = q * N := by
    simp only [hardFindCount, d, N]
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  have halpha0 : Nat.inverseAckermannTwo m N ≤ k + 2 := inverseAckermannTwo_hardParams_le hk hq
  have halpha : Nat.inverseAckermannTwo m N - 2 ≤ k := by omega
  have hm_le : m ≤ 2 * (q * N) := by
    have hN_le : N ≤ q * N := Nat.le_mul_of_pos_left N hq
    have hm_def : m = (N - 1) + q * N := rfl
    omega
  have hbound : ∀ crossSteps : ℕ, k * (q * N) ≤ crossSteps →
      m * (Nat.inverseAckermannTwo m N - 2) ≤ 2 * crossSteps := fun cs hcs => by
    calc m * (Nat.inverseAckermannTwo m N - 2)
        ≤ (2 * (q * N)) * k := Nat.mul_le_mul hm_le halpha
      _ = 2 * (k * (q * N)) := by
          rw [Nat.mul_assoc 2 (q * N) k, Nat.mul_comm (q * N) k]
      _ ≤ 2 * cs := Nat.mul_le_mul_left 2 hcs
  refine ⟨fun firstWins => ?_, fun firstWins => ?_⟩
  · let polHalve : AdversaryPolicy N N :=
      ⟨firstWins,
       fun F v => ⟨pathHalveChain F.parent (rootChain F N v), F.col, pathHalveChain_acyclic F v⟩,
       fun F v => ⟨rfl, pathHalveChain_valid_aux F v⟩⟩
    obtain ⟨F₁h, csh, hexh, hleh⟩ := exists_validForestExec_hardSchedule hk d polHalve F₀ id
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rw [hM] at hexh hleh
    exact ⟨polHalve, F₁h, csh, rfl, fun _ _ => rfl, hexh, hleh, hbound csh hleh⟩
  · let polSplit : AdversaryPolicy N N :=
      ⟨firstWins,
       fun F v => ⟨pathSplitParent F v, F.col, pathSplitParent_acyclic F v⟩,
       fun F v => ⟨rfl, pathSplitParent_valid_aux F v⟩⟩
    obtain ⟨F₁s, css, hexs, hles⟩ := exists_validForestExec_hardSchedule hk d polSplit F₀ id
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rw [hM] at hexs hles
    exact ⟨polSplit, F₁s, css, rfl, fun _ _ => rfl, hexs, hles, hbound css hles⟩

private theorem two_mul_add_two_le_pow : ∀ s : ℕ, 6 ≤ s → 2 * s + 2 ≤ 2 ^ (s - 2)
  | 6, _ => by decide
  | s + 7, _ => by
    have ih := two_mul_add_two_le_pow (s + 6) (by omega)
    rw [show s + 7 - 2 = (s + 6 - 2) + 1 by omega, Nat.pow_succ']
    omega

private theorem hardRank_two_two : hardRank 2 2 = 12 := by
  have h1 : hardRank 2 1 = 4 := by
    calc hardRank 2 1 = hardRank 2 0 + hardRank 1 (2 ^ (hardRank 2 0 - 2)) :=
          hardRank_succ_succ_succ 0 0
      _ = 4 := by rw [hardRank_succ_succ_zero, hardRank_one]; decide
  calc hardRank 2 2 = hardRank 2 1 + hardRank 1 (2 ^ (hardRank 2 1 - 2)) :=
        hardRank_succ_succ_succ 0 1
    _ = 12 := by rw [h1, hardRank_one]; decide

private theorem ackermann_two_le_hardRank : ∀ j : ℕ, Nat.ackermann 2 j ≤ hardRank 2 (j + 2)
  | 0 => by rw [hardRank_two_two, Nat.ackermann_two]; decide
  | j + 1 => by
    have ih := ackermann_two_le_hardRank j
    set s := hardRank 2 (j + 2)
    have hs6 : 6 ≤ s := by
      have hm : hardRank 2 2 ≤ s := hardRank_mono_right 2 (by omega)
      rw [hardRank_two_two] at hm
      omega
    have h4s : 4 * s ≤ hardRank 2 (j + 3) := by
      have hp := two_mul_add_two_le_pow s hs6
      have hstep : hardRank 2 (j + 3) = s + 2 * 2 ^ (s - 2) :=
        (hardRank_succ_succ_succ 0 (j + 2)).trans (by rw [hardRank_one])
      omega
    cases j with
    | zero =>
      have ha1 : Nat.ackermann 2 1 = 7 := by decide
      exact (ha1.trans_le (by omega : 7 ≤ 4 * s)).trans h4s
    | succ j' =>
      have ha : Nat.ackermann 2 (j' + 2) ≤ 4 * Nat.ackermann 2 (j' + 1) := by
        rw [Nat.ackermann_two, Nat.ackermann_two]
        have hp : 4 ≤ 2 ^ (j' + 2) := by
          calc (4 : ℕ) = 2 ^ 2 := rfl
            _ ≤ 2 ^ (j' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow : 2 ^ (j' + 3) * (j' + 3) = 2 ^ (j' + 2) * (2 * j' + 6) := by
          rw [show j' + 3 = (j' + 2) + 1 by omega, Nat.pow_succ, Nat.mul_assoc]
          congr 1
        have hd : 2 ^ (j' + 2) * (4 * (j' + 2)) =
            2 ^ (j' + 2) * (2 * j' + 6) + 2 ^ (j' + 2) * (2 * j' + 2) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        have hrem : 4 ≤ 2 ^ (j' + 2) * (2 * j' + 2) :=
          hp.trans (Nat.le_mul_of_pos_right _ (by omega))
        have hrhs : 4 * (2 ^ (j' + 2) * (j' + 2) - 1) =
            2 ^ (j' + 2) * (4 * (j' + 2)) - 4 := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc,
            Nat.mul_comm 4 (2 ^ (j' + 2)), Nat.mul_assoc]
        change 2 ^ (j' + 1 + 1 + 1) * (j' + 1 + 1 + 1) - 1 ≤
          4 * (2 ^ (j' + 1 + 1) * (j' + 1 + 1) - 1)
        rw [show j' + 1 + 1 = j' + 2 from rfl, hpow, hrhs]
        omega
      exact ha.trans ((Nat.mul_le_mul_left 4 ih).trans h4s)

private theorem ackermann_le_hardRank_ge_three :
    ∀ (k : ℕ) (j : ℕ), Nat.ackermann (k + 3) j ≤ hardRank (k + 3) (2 * j + 2)
  | k => by
    have hprev : ∀ x : ℕ, Nat.ackermann (k + 2) x ≤ hardRank (k + 2) (2 * x + 2) := by
      cases k with
      | zero =>
        exact fun x => (ackermann_two_le_hardRank x).trans (hardRank_mono_right 2 (by omega))
      | succ k' => exact ackermann_le_hardRank_ge_three k'
    have h6 : 6 ≤ hardRank (k + 3) 1 := by
      have h := two_mul_le_hardRank (k := k + 3) (d := 1) (by omega) (Nat.le_refl 1)
      omega
    have hgrow : ∀ t : ℕ, t + 6 ≤ hardRank (k + 3) (t + 1) := by
      intro t
      induction t with
      | zero => exact h6
      | succ t iht =>
        have hstep : hardRank (k + 3) (t + 2) =
            hardRank (k + 3) (t + 1) + hardRank (k + 2) (2 ^ (hardRank (k + 3) (t + 1) - 2)) :=
          hardRank_succ_succ_succ (k + 1) (t + 1)
        have hpos : 1 ≤ hardRank (k + 2) (2 ^ (hardRank (k + 3) (t + 1) - 2)) := by
          have := two_mul_le_hardRank (k := k + 2)
            (d := 2 ^ (hardRank (k + 3) (t + 1) - 2))
            (by omega) (Nat.one_le_pow _ 2 (by decide))
          omega
        change t + 1 + 6 ≤ hardRank (k + 3) (t + 2)
        omega
    have hone : ∀ t : ℕ, 1 ≤ t →
        Nat.ackermann (k + 2) (hardRank (k + 3) t) ≤ hardRank (k + 3) (t + 1) := by
      intro t ht
      set s := hardRank (k + 3) t
      have hs6 : 6 ≤ s := h6.trans (hardRank_mono_right (k + 3) ht)
      rw [hardRank_succ_succ_succ]
      calc Nat.ackermann (k + 2) s
          ≤ hardRank (k + 2) (2 * s + 2) := hprev s
        _ ≤ hardRank (k + 2) (2 ^ (s - 2)) :=
            hardRank_mono_right (k + 2) (two_mul_add_two_le_pow s hs6)
        _ ≤ s + hardRank (k + 2) (2 ^ (s - 2)) := Nat.le_add_left _ _
    have hiter : ∀ (t m : ℕ), 1 ≤ t →
        (Nat.ackermann (k + 2))^[m] (hardRank (k + 3) t) ≤ hardRank (k + 3) (t + m) := by
      intro t m ht
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Nat.add_succ]
        exact ((Nat.ackermann_monotone_right (k + 2)) ihm).trans (hone (t + m) (by omega))
    intro j
    rw [Nat.ackermann_succ]
    calc (Nat.ackermann (k + 2))^[j + 1] j
        ≤ (Nat.ackermann (k + 2))^[j + 1] (hardRank (k + 3) (j + 1)) :=
          ((Nat.ackermann_monotone_right (k + 2)).iterate (j + 1))
            (le_trans (by omega) (hgrow j))
      _ ≤ hardRank (k + 3) ((j + 1) + (j + 1)) := hiter (j + 1) (j + 1) (by omega)
      _ = hardRank (k + 3) (2 * j + 2) := by congr 1; omega

/-- Lower bound `k + 1 ≤ Nat.inverseAckermannTwo m N` for all `k ≥ 2, q ≥ 1`. -/
theorem le_inverseAckermannTwo_hardParams {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    let N := 2 ^ hardRank k (4 ^ (k - 1) * q)
    let m := (N - 1) + q * N
    k + 1 ≤ Nat.inverseAckermannTwo m N := by
  intro N m
  refine Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hle => ?_)
  have hlt := (Nat.inverseAckermannAt_le_iff (k := k) (by omega)).mp hle
  rw [show m / N = q from hardParams_div (by omega) hq, max_eq_right (Nat.succ_pos q),
    show Nat.log 2 N = hardRank k (4 ^ (k - 1) * q) from
      Nat.log_pow (b := 2) (by decide) _] at hlt
  have hge : Nat.ackermann k (q + 1) ≤ hardRank k (4 ^ (k - 1) * q) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    cases k' with
    | zero =>
      exact (ackermann_two_le_hardRank (q + 1)).trans (hardRank_mono_right 2 (by omega))
    | succ k₀ =>
      have hp : 16 ≤ 4 ^ (k₀ + 2) := by
        calc (16 : ℕ) = 4 ^ 2 := rfl
          _ ≤ 4 ^ (k₀ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 16 * q ≤ 4 ^ (k₀ + 2) * q := Nat.mul_le_mul_right q hp
      exact (ackermann_le_hardRank_ge_three k₀ (q + 1)).trans
        (hardRank_mono_right (k₀ + 3) (by
          simp only [show k₀ + 3 - 1 = k₀ + 2 by omega]
          omega))
  omega

/-! ### Coupling `ForestTrace` to `UnionFind.run` and Pure-Query Contrast -/

private theorem uf_parent_compress_chain {N : ℕ} (uf : Batteries.UnionFind)
    (F : ColoredPointerForest N N) (hsz : uf.size = N)
    (hpar : ∀ u : Fin N, uf.parent u.val = (F.parent u).val) :
    ∀ (f : ℕ) (v : Fin N),
      uf.rankMax - uf.rank v.val ≤ f →
      F.parent (F.parent^[f] v) = F.parent^[f] v →
      let v' : Fin uf.size := ⟨v.val, hsz.symm ▸ v.isLt⟩
      UnionFind.findSteps uf v' = (rootChain F f v).length ∧
      uf.rootD v.val = (F.parent^[f] v).val ∧
      ∀ u : Fin N, (uf.find v').1.parent u.val =
        (if u ∈ rootChain F f v then F.parent^[f] v else F.parent u).val
  | 0, v, hle, _ => absurd hle (by have := uf.lt_rankMax v.val; omega)
  | f + 1, v, hle, hfix => by
    have hvlt : v.val < uf.size := hsz.symm ▸ v.isLt
    let v' : Fin uf.size := ⟨v.val, hvlt⟩
    have harr : uf.arr[v.val].parent = (F.parent v).val :=
      (Batteries.UnionFind.parentD_eq hvlt).symm.trans (hpar v)
    by_cases hp : F.parent v = v
    · have harr_self : uf.arr[v.val].parent = v.val := by rw [harr, hp]
      have hrt : uf.rootD v.val = v.val :=
        Batteries.UnionFind.rootD_eq_self.mpr ((hpar v).trans (congrArg Fin.val hp))
      have hfix_it : F.parent^[f + 1] v = v := Function.iterate_fixed hp (f + 1)
      refine ⟨?_, by rw [hrt, hfix_it], fun u => ?_⟩
      · rw [UnionFind.findSteps_eq]
        simp only [harr_self, ↓reduceIte, rootChain, hp, List.length_singleton]
      · rw [UnionFind.find_parent_eq_parentD_findAux, Batteries.UnionFind.findAux_s,
          ite_eq_left harr_self, rootChain, ite_eq_left hp, hfix_it]
        by_cases huv : u = v
        · subst huv; simp only [List.mem_singleton, ↓reduceIte, hpar u, hp]
        · simp only [List.mem_singleton, huv, ↓reduceIte, hpar u]
    · have harr_ne : uf.arr[v.val].parent ≠ v.val := fun h => hp (Fin.ext (harr.symm.trans h))
      have hrank := uf.rank'_lt v.val hvlt harr_ne
      have hmax := uf.lt_rankMax v.val
      have hfuel : uf.rankMax - uf.rank (F.parent v).val ≤ f := by
        rw [← harr]
        omega
      have hfix' : F.parent (F.parent^[f] (F.parent v)) = F.parent^[f] (F.parent v) := by
        simpa only [← Function.iterate_succ_apply] using hfix
      obtain ⟨hsteps, hrt_p, hpar'⟩ :=
        uf_parent_compress_chain uf F hsz hpar f (F.parent v) hfuel hfix'
      have hy_eq : (⟨uf.arr[v.val].parent, uf.parent'_lt v.val hvlt⟩ : Fin uf.size) =
          ⟨(F.parent v).val, hsz.symm ▸ (F.parent v).isLt⟩ := Fin.ext harr
      have hrt_v : uf.rootD v.val = (F.parent^[f + 1] v).val := by
        rw [← Batteries.UnionFind.rootD_parent, hpar v, hrt_p, ← Function.iterate_succ_apply]
      refine ⟨?_, hrt_v, fun u => ?_⟩
      · rw [UnionFind.findSteps_eq]
        simp only [harr_ne, ↓reduceIte, hy_eq, hsteps, rootChain, hp, List.length_cons]
      · rw [UnionFind.find_parent_eq_parentD_findAux, Batteries.UnionFind.parentD_findAux,
          rootChain, ite_eq_right hp]
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte, List.mem_cons_self, hrt_v]
        · have huv_val : u.val ≠ v.val := Fin.val_ne_of_ne huv
          simp only [huv_val, ↓reduceIte, List.mem_cons, huv, false_or, hy_eq]
          rw [← UnionFind.find_parent_eq_parentD_findAux, hpar' u, Function.iterate_succ_apply]

private theorem colorCrossings_id_nodup {N : ℕ} :
    ∀ {l : List (Fin N)}, l.Nodup → colorCrossings id l + 1 = max 1 l.length
  | [], _ => rfl
  | [_], _ => rfl
  | u :: w :: rest, hnd => by
    obtain ⟨hu, hnd'⟩ := List.nodup_cons.mp hnd
    have huw : u ≠ w := fun h => hu (h ▸ List.mem_cons_self)
    have ih := colorCrossings_id_nodup hnd'
    simp only [colorCrossings, id_eq, huw, ↓reduceIte, List.length_cons] at ih ⊢
    omega

private theorem uf_compress_coupled {N : ℕ} (uf : Batteries.UnionFind)
    (F : ColoredPointerForest N N) (hsz : uf.size = N)
    (hpar : ∀ u : Fin N, uf.parent u.val = (F.parent u).val) (v : Fin N) :
    let v' : Fin uf.size := ⟨v.val, hsz.symm ▸ v.isLt⟩
    UnionFind.findSteps uf v' = (rootChain F N v).length ∧
    uf.rootD v.val = (F.parent^[N] v).val ∧
    ∀ u : Fin N, (UnionFind.compressWithSteps uf v').1.parent u.val =
      (fullCompressParent F v u).val := by
  let f := max N (uf.rankMax - uf.rank v.val)
  have hit_eq : F.parent^[f] v = F.parent^[N] v := by
    have hge : N ≤ f := Nat.le_max_left _ _
    obtain ⟨d, hd⟩ : ∃ d, f = d + N := ⟨f - N, by omega⟩
    rw [hd, Function.iterate_add_apply, Function.iterate_fixed (F.acyclic v)]
  have hfix_f : F.parent (F.parent^[f] v) = F.parent^[f] v := by
    rw [hit_eq]
    exact F.acyclic v
  have hch_eq : rootChain F f v = rootChain F N v :=
    rootChain_indep F f N v hfix_f (F.acyclic v)
  obtain ⟨hs, hr, hp⟩ := uf_parent_compress_chain uf F hsz hpar f v (Nat.le_max_right _ _) hfix_f
  exact ⟨hs.trans (congrArg List.length hch_eq), hr.trans (congrArg Fin.val hit_eq), fun u => by
    rw [UnionFind.compressWithSteps_fst, hp u, hch_eq, hit_eq]
    rfl⟩

private theorem uf_compress_of_root {N : ℕ} (uf : Batteries.UnionFind)
    (F : ColoredPointerForest N N) (hsz : uf.size = N)
    (hpar : ∀ u : Fin N, uf.parent u.val = (F.parent u).val)
    {r : Fin N} (hr : F.parent r = r) :
    let r' : Fin uf.size := ⟨r.val, hsz.symm ▸ r.isLt⟩
    (UnionFind.compressWithSteps uf r').2.1.val = r.val ∧
    ∀ u : Fin N, (UnionFind.compressWithSteps uf r').1.parent u.val = (F.parent u).val := by
  intro r'
  obtain ⟨_, hrt, hp⟩ := uf_compress_coupled uf F hsz hpar r
  have hrval : (UnionFind.compressWithSteps uf r').2.1.val = uf.rootD r.val :=
    congrArg (fun x => x.2.1.val) (UnionFind.compressWithSteps_eq uf r')
  refine ⟨by rw [hrval, hrt, Function.iterate_fixed hr N], fun u => ?_⟩
  rw [hp u]
  simp only [fullCompressParent, rootChain_eq_of_parent_eq F hr,
    Function.iterate_fixed hr N, List.mem_singleton]
  by_cases hu : u = r
  · subst hu; simp only [↓reduceIte, hr]
  · simp only [hu, ↓reduceIte]

private theorem prepend_op_client {N : ℕ} (o : Op N) (s : UnionFind.State N) (p : Partition N)
    {targetLen targetCost stepLb : ℕ}
    (hstep : stepLb ≤ (UnionFind.step s o).trace)
    (hrest : ∃ rc : (spec N).Client PUnit,
      ((spec N).clientHistory ((spec N).stepFn p o).1 rc).length = targetLen ∧
      targetCost ≤ total id (UnionFind.run (UnionFind.step s o).state rc).traces) :
    ∃ client : (spec N).Client PUnit,
      ((spec N).clientHistory p client).length = targetLen + 1 ∧
      stepLb + targetCost ≤ total id (UnionFind.run s client).traces := by
  obtain ⟨rc, hlen, hcost⟩ := hrest
  refine ⟨PFunctor.FreeM.lift (P := (spec N).signature) o >>= fun _ => rc, ?_, ?_⟩
  · simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift_bind',
      List.length_cons]
    exact congrArg (· + 1) hlen
  · change stepLb + targetCost ≤
      (UnionFind.step s o).trace + total id (UnionFind.run (UnionFind.step s o).state rc).traces
    exact Nat.add_le_add hstep hcost

private theorem trace_to_unionFind_client {N : ℕ} :
    let polUF : AdversaryPolicy N N :=
      ⟨fun _ _ _ => false,
       fun F v => ⟨fullCompressParent F v, F.col, fullCompressParent_acyclic F v⟩,
       fun F v => ⟨rfl, fullCompressParent_valid_aux F v⟩⟩
    ∀ {F₀ F₁ : ColoredPointerForest N N} {grk₀ grk₁ : Fin N → ℕ}
      {nl : ℕ} {qs : List (Fin N)} {c : ℕ},
      ForestTrace polUF (fun _ => True) F₀ grk₀ F₁ grk₁ nl qs c →
      F₀.col = id →
      ∀ (s : UnionFind.State N) (p : Partition N),
        (∀ u : Fin N, s.uf.parent u.val = (F₀.parent u).val) →
        (∀ u : Fin N, s.uf.rank u.val = grk₀ u) →
        ∃ client : (spec N).Client PUnit,
          ((spec N).clientHistory p client).length = nl + qs.length ∧
          2 * qs.length + c ≤ total id (UnionFind.run s client).traces := by
  intro polUF F₀ F₁ grk₀ grk₁ nl qs c ht
  induction ht with
  | refl =>
    intro _ s p _ _
    exact ⟨pure PUnit.unit, rfl, Nat.le_refl 0⟩
  | @link F F_mid _ grk _ r₁ r₂ nl' qs' c' _ _ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    intro hFcol s p hpar_s hrank_s
    simp only [polUF, Bool.false_eq_true, ↓reduceIte] at hpar ⊢
    let st := UnionFind.step s (.union r₁ r₂)
    have hsz := s.size_eq
    let r₁' : Fin s.uf.size := ⟨r₁.val, hsz.symm ▸ r₁.isLt⟩
    let c₁ := UnionFind.compressWithSteps s.uf r₁'
    have hsz₁ : c₁.1.size = N := (UnionFind.compressWithSteps_size s.uf r₁').trans hsz
    let r₂' : Fin c₁.1.size := ⟨r₂.val, hsz₁.symm ▸ r₂.isLt⟩
    let c₂ := UnionFind.compressWithSteps c₁.1 r₂'
    have hrt₁_val : c₁.2.1.val = r₁.val := (uf_compress_of_root s.uf F hsz hpar_s hr₁).1
    have hpar_c₁ : ∀ u : Fin N, c₁.1.parent u.val = (F.parent u).val :=
      (uf_compress_of_root s.uf F hsz hpar_s hr₁).2
    have hrt₂_val : c₂.2.1.val = r₂.val := (uf_compress_of_root c₁.1 F hsz₁ hpar_c₁ hr₂).1
    have hpar_c₂ : ∀ u : Fin N, c₂.1.parent u.val = (F.parent u).val :=
      (uf_compress_of_root c₁.1 F hsz₁ hpar_c₁ hr₂).2
    have hrank_c₂ : ∀ i : ℕ, c₂.1.rank i = s.uf.rank i := fun i => by
      simp only [c₂, c₁, UnionFind.compressWithSteps_fst, UnionFind.find_rank]
    have hrk_eq : c₂.1.rank r₁.val = c₂.1.rank r₂.val := by
      rw [hrank_c₂, hrank_c₂, hrank_s r₁, hrank_s r₂, hgrk]
    have hne_val : r₁.val ≠ r₂.val := Fin.val_ne_of_ne hne
    have hsz₂ : c₂.1.size = N := (UnionFind.compressWithSteps_size c₁.1 r₂').trans hsz₁
    let rx : Fin c₂.1.size := ⟨c₁.2.1.val, by rw [hrt₁_val, hsz₂]; exact r₁.isLt⟩
    let ry : Fin c₂.1.size := ⟨c₂.2.1.val, by rw [hrt₂_val, hsz₂]; exact r₂.isLt⟩
    have hyroot : c₂.1.parent ry.val = ry.val := by rw [hrt₂_val, hpar_c₂ r₂, hr₂]
    have hpar_st : ∀ u : Fin N, st.state.uf.parent u.val = (F_mid.parent u).val := fun u => by
      change (c₂.1.link rx ry hyroot).parent u.val = _
      rw [Batteries.UnionFind.parent_link hyroot, hpar]
      simp only [rx, ry, hrt₁_val, hrt₂_val, hne_val, hrk_eq, Nat.lt_irrefl, ↓reduceIte,
        hpar_c₂ u]
      by_cases hu : u = r₁
      · subst hu; simp only [↓reduceIte, Function.update_self]
      · simp only [Ne.symm (Fin.val_ne_of_ne hu), ↓reduceIte, Function.update_of_ne hu]
    have hrank_st : ∀ u : Fin N, st.state.uf.rank u.val =
        Function.update grk r₂ (grk r₂ + 1) u := fun u => by
      change (c₂.1.link rx ry hyroot).rank u.val = _
      rw [UnionFind.rank_link]
      simp only [rx, ry, hrt₁_val, hrt₂_val, ne_eq, hne_val, not_false_eq_true, hrk_eq,
        true_and, hrank_c₂, hrank_s]
      by_cases hu : u = r₂
      · subst hu; simp only [↓reduceIte, Function.update_self]
      · simp only [Ne.symm (Fin.val_ne_of_ne hu), ↓reduceIte, Function.update_of_ne hu]
    have ⟨client, hlen, hcost⟩ := prepend_op_client (.union r₁ r₂) s p (Nat.zero_le _)
      (ih (hcol.trans hFcol) st.state _ hpar_st hrank_st)
    exact ⟨client, by omega, by simpa only [Nat.zero_add] using hcost⟩
  | @find F _ grk _ v nl' qs' c' _ _ ih =>
    intro hFcol s p hpar_s hrank_s
    let st := UnionFind.step s (.same v v)
    have hsz := s.size_eq
    let v₁ : Fin s.uf.size := ⟨v.val, hsz.symm ▸ v.isLt⟩
    let c₁ := UnionFind.compressWithSteps s.uf v₁
    have hsz₁ : c₁.1.size = N := (UnionFind.compressWithSteps_size s.uf v₁).trans hsz
    let v₂ : Fin c₁.1.size := ⟨v.val, hsz₁.symm ▸ v.isLt⟩
    let c₂ := UnionFind.compressWithSteps c₁.1 v₂
    let F' := polUF.rewire F v
    obtain ⟨hsteps₁, _, hpar_c₁⟩ := uf_compress_coupled s.uf F hsz hpar_s v
    have hpar_c₂ : ∀ u : Fin N, c₂.1.parent u.val = (F'.parent u).val := fun u => by
      rw [(uf_compress_coupled c₁.1 F' hsz₁ hpar_c₁ v).2.2 u]
      have hrv : F'.parent v = F.parent^[N] v := by
        change fullCompressParent F v v = F.parent^[N] v
        have hv_mem : v ∈ rootChain F N v :=
          List.mem_of_getElem (rootChain_getElem_eq_iterate F N v 0 (rootChain_length_pos F N v))
        simp only [fullCompressParent, hv_mem, ↓reduceIte]
      have hrr : F'.parent (F.parent^[N] v) = F.parent^[N] v :=
        (fullCompressParent_valid_aux F v).1
      have hrt' : F'.parent^[N] v = F.parent^[N] v :=
        rewire_iterate_root_eq (polUF.valid_rewire F v) v
      simp only [fullCompressParent, hrt']
      split
      · next hm =>
        have hch_sub : u = v ∨ u = F.parent^[N] v := by
          by_cases hvr : F'.parent v = v
          · rw [rootChain_eq_of_parent_eq F' hvr, List.mem_singleton] at hm
            exact Or.inl hm
          · rw [rootChain_eq_cons_of_ne F' hvr, hrv, rootChain_eq_of_parent_eq F' hrr,
              List.mem_cons, List.mem_singleton] at hm
            exact hm
        rcases hch_sub with rfl | rfl
        · exact congrArg Fin.val hrv.symm
        · exact congrArg Fin.val hrr.symm
      · rfl
    have hrank_st : ∀ u : Fin N, st.state.uf.rank u.val = grk u := fun u => by
      change c₂.1.rank u.val = grk u
      simp only [c₂, c₁, UnionFind.compressWithSteps_fst, UnionFind.find_rank, hrank_s u]
    have hcc : colorCrossings F.col (rootChain F N v) + 1 = (rootChain F N v).length := by
      rw [hFcol, colorCrossings_id_nodup (rootChain_nodup F N v),
        max_eq_right (rootChain_length_pos F N v)]
    have htrace_ge : colorCrossings F.col (rootChain F N v) + 2 ≤ st.trace := by
      have hc₁_steps : c₁.2.2 = (rootChain F N v).length := hsteps₁
      have hc₂_steps : 0 < c₂.2.2 := UnionFind.findSteps_pos c₁.1 v₂
      change colorCrossings F.col (rootChain F N v) + 2 ≤ c₁.2.2 + c₂.2.2
      omega
    have ⟨client, hlen, hcost⟩ := prepend_op_client (.same v v) s p htrace_ge
      (ih hFcol st.state _ hpar_c₂ hrank_st)
    exact ⟨client, by rw [List.length_cons]; omega, by rw [List.length_cons]; omega⟩

/-- **Exact Two-Parameter `Θ(m · Nat.inverseAckermannTwo m n)` Pincer on Live `UnionFind.run`**
([Tarjan1975]; [Tarjan1979]): for all `k ≥ 2, q ≥ 1`, some client of length `m = (N - 1) + q * N`
achieves `k + 1 ≤ α(m, N) ≤ k + 2` and forces
`m * α(m, N) ≤ 2 * steps` alongside `steps ≤ m * (5 * α(m, N) + 2)`. -/
theorem unionFind_twoParam_inverseAckermann_pincer {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    let N := 2 ^ hardRank k (4 ^ (k - 1) * q)
    ∃ client : (spec N).Client PUnit,
      let hist := (spec N).clientHistory (Partition.discrete N) client
      let steps := total id (UnionFind.run (UnionFind.init N) client).traces
      hist.length = (N - 1) + q * N ∧
      hist.length / N = q ∧
      k + 1 ≤ Nat.inverseAckermannTwo hist.length N ∧
      Nat.inverseAckermannTwo hist.length N ≤ k + 2 ∧
      hist.length * Nat.inverseAckermannTwo hist.length N ≤ 2 * steps ∧
      steps ≤ hist.length * (5 * Nat.inverseAckermannTwo hist.length N + 2) := by
  intro N
  set d := 4 ^ (k - 1) * q
  let polUF : AdversaryPolicy N N :=
    ⟨fun _ _ _ => false,
     fun F v => ⟨fullCompressParent F v, F.col, fullCompressParent_acyclic F v⟩,
     fun F v => ⟨rfl, fullCompressParent_valid_aux F v⟩⟩
  let F₀ : ColoredPointerForest N N := ⟨id, id, fun _ => rfl⟩
  obtain ⟨_, _, ps, crossSteps, _, htr, _, hps_len, hcross_le, _⟩ :=
    hardSchedule_aux k (by omega) d 0 polUF F₀ (fun _ => 0) id (fun c _ => c)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun c _ => Function.iterate_id N ▸ rfl) (fun _ => rfl)
  obtain ⟨client, hlen, hsteps_ge⟩ :=
    trace_to_unionFind_client (htr.mono fun _ _ => trivial) rfl
      (UnionFind.init N) (Partition.discrete N)
      (fun u => UnionFind.parent_ofSize N u.val)
      (fun u => UnionFind.rank_ofSize N u.val)
  have hM : hardFindCount k d = q * N := by
    simp only [hardFindCount, d, N]
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  rw [List.length_map, hps_len, hM] at hlen hsteps_ge
  rw [hM] at hcross_le
  have hlo : k + 1 ≤ Nat.inverseAckermannTwo ((N - 1) + q * N) N :=
    le_inverseAckermannTwo_hardParams hk hq
  have hhi : Nat.inverseAckermannTwo ((N - 1) + q * N) N ≤ k + 2 :=
    inverseAckermannTwo_hardParams_le (by omega) hq
  have hm_le : (N - 1) + q * N ≤ 2 * (q * N) := by
    have hN_le : N ≤ q * N := Nat.le_mul_of_pos_left N hq
    omega
  have hlb : ((N - 1) + q * N) * Nat.inverseAckermannTwo ((N - 1) + q * N) N ≤
      2 * total id (UnionFind.run (UnionFind.init N) client).traces := by
    calc ((N - 1) + q * N) * Nat.inverseAckermannTwo ((N - 1) + q * N) N
        ≤ (2 * (q * N)) * (k + 2) := Nat.mul_le_mul hm_le hhi
      _ = 2 * (2 * (q * N) + k * (q * N)) := by
          rw [Nat.mul_add 2 (2 * (q * N)) (k * (q * N)), Nat.mul_add (2 * (q * N)) k 2,
            Nat.mul_assoc 2 (q * N) k, Nat.mul_comm (q * N) k,
            Nat.mul_comm (2 * (q * N)) 2, Nat.add_comm]
      _ ≤ 2 * (2 * (q * N) + crossSteps) := Nat.mul_le_mul_left 2 (Nat.add_le_add_left hcross_le _)
      _ ≤ 2 * total id (UnionFind.run (UnionFind.init N) client).traces :=
          Nat.mul_le_mul_left 2 hsteps_ge
  have hub := (UnionFind.tarjan_run_two_param client).2.2
  refine ⟨client, hlen, ?_, ?_, ?_, ?_, hub⟩
  · rw [hlen]; exact hardParams_div (by omega) hq
  · rwa [hlen]
  · rwa [hlen]
  · rwa [hlen]

/-- **Tarjan Superlinearity Theorem:** at every fixed density `q ≥ 1`, no linear bound `C * m`
holds on the step cost of `UnionFind.run (UnionFind.init n)` across clients with `q * n ≤ m`. -/
theorem not_exists_linear_bound_unionFind (q : ℕ) (hq : 1 ≤ q) :
    ¬ ∃ C : ℕ, ∀ (n : ℕ) (client : (spec n).Client PUnit),
      let m := ((spec n).clientHistory (Partition.discrete n) client).length
      q * n ≤ m → total id (UnionFind.run (UnionFind.init n) client).traces ≤ C * m := by
  rintro ⟨C, hC⟩
  let k := 2 * C + 2
  let N := 2 ^ hardRank k (4 ^ (k - 1) * q)
  obtain ⟨client, hlen, _, hlo, _, hlb, _⟩ :=
    unionFind_twoParam_inverseAckermann_pincer (k := k) (q := q) (by omega) hq
  let m := ((spec N).clientHistory (Partition.discrete N) client).length
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ 2 (by decide)
  have hqm : q * N ≤ m := by
    change q * N ≤ ((spec N).clientHistory (Partition.discrete N) client).length
    rw [hlen]
    exact Nat.le_add_left _ _
  have hm_pos : 1 ≤ m := (Nat.mul_le_mul hq hN_pos).trans hqm
  have hub := hC N client hqm
  have h1 : m * (2 * C + 3) ≤ 2 * total id (UnionFind.run (UnionFind.init N) client).traces :=
    (Nat.mul_le_mul_left m hlo).trans hlb
  have h2 : 2 * total id (UnionFind.run (UnionFind.init N) client).traces ≤ m * (2 * C) := by
    calc 2 * total id (UnionFind.run (UnionFind.init N) client).traces
        ≤ 2 * (C * m) := Nat.mul_le_mul_left 2 hub
      _ = m * (2 * C) := by rw [← Nat.mul_assoc, Nat.mul_comm _ m]
  have h3 : 2 * C + 3 ≤ 2 * C := Nat.le_of_mul_le_mul_left (h1.trans h2) hm_pos
  omega

/-- Execute a list of pure equivalence queries via `DisjointSet.same`. -/
@[expose] def runSameList {n : ℕ} : List (Fin n × Fin n) → (spec n).Client PUnit
  | [] => pure PUnit.unit
  | (x, y) :: rest => same x y >>= fun _ => runSameList rest

private def deepSet (uf : Batteries.UnionFind) : Finset ℕ :=
  (Finset.range uf.size).filter fun i =>
    uf.parent i ≠ i ∧ uf.parent (uf.parent i) ≠ uf.parent i

private def ufChain (uf : Batteries.UnionFind) : ℕ → Fin uf.size → List ℕ
  | 0, x => [x.val]
  | f + 1, x =>
    let y := uf.arr[x.val].parent
    if y = x.val then [x.val]
    else x.val :: ufChain uf f ⟨y, uf.parent'_lt x.val x.isLt⟩

private theorem ufChain_length (uf : Batteries.UnionFind) :
    ∀ (f : ℕ) (x : Fin uf.size), (ufChain uf f x).length = (UnionFind.findGo uf f x).2
  | 0, _ => rfl
  | f + 1, x => by
    rw [ufChain, UnionFind.findGo]
    dsimp only
    split
    · rfl
    · simp only [List.length_cons, ufChain_length uf f _]

private theorem ufChain_rank_ge (uf : Batteries.UnionFind) :
    ∀ (f : ℕ) (x : Fin uf.size) {u : ℕ}, u ∈ ufChain uf f x → uf.rank x.val ≤ uf.rank u
  | 0, x, _, hu => List.mem_singleton.mp hu ▸ Nat.le_refl _
  | f + 1, x, _, hu => by
    rw [ufChain] at hu
    dsimp only at hu
    split at hu
    · exact List.mem_singleton.mp hu ▸ Nat.le_refl _
    · next h =>
      rcases List.mem_cons.mp hu with rfl | ht
      · exact Nat.le_refl _
      · exact (Nat.le_of_lt (uf.rank'_lt x.val x.isLt h)).trans (ufChain_rank_ge uf f _ ht)

private theorem ufChain_nodup (uf : Batteries.UnionFind) :
    ∀ (f : ℕ) (x : Fin uf.size), (ufChain uf f x).Nodup
  | 0, _ => List.nodup_singleton _
  | f + 1, x => by
    rw [ufChain]
    dsimp only
    split
    · exact List.nodup_singleton _
    · next h =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ufChain_nodup uf f _⟩
      exact Nat.lt_irrefl _ ((uf.rank'_lt x.val x.isLt h).trans_le (ufChain_rank_ge uf f _ hm))

private theorem ufChain_deepPrefix (uf : Batteries.UnionFind) :
    ∀ (f : ℕ) (x : Fin uf.size),
      ∀ u ∈ (ufChain uf f x).dropLast.dropLast, u ∈ deepSet uf
  | 0, _, _, hu => nomatch hu
  | f + 1, x, u, hu => by
    rw [ufChain] at hu
    dsimp only at hu
    split at hu
    · exact nomatch hu
    · next hne₁ =>
      let y : Fin uf.size := ⟨uf.arr[x.val].parent, uf.parent'_lt x.val x.isLt⟩
      have hpy : uf.parent x.val = y.val := Batteries.UnionFind.parentD_eq x.isLt
      cases hl : ufChain uf f y with
      | nil =>
        rw [hl] at hu
        exact nomatch hu
      | cons z rest =>
        rw [hl] at hu
        cases rest with
        | nil => exact nomatch hu
        | cons w rest' =>
          have hcons : (x.val :: z :: w :: rest').dropLast.dropLast =
              x.val :: (z :: w :: rest').dropLast.dropLast := by
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
          rw [hcons] at hu
          rcases List.mem_cons.mp hu with rfl | htail
          · have hy_ne : uf.parent y.val ≠ y.val := by
              cases f with
              | zero => simp only [ufChain] at hl; nomatch hl
              | succ f' =>
                rw [ufChain] at hl
                dsimp only at hl
                split at hl
                · nomatch hl
                · next hne₂ =>
                  exact fun h => hne₂ ((Batteries.UnionFind.parentD_eq y.isLt).symm.trans h)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr x.isLt, by rwa [hpy], by rwa [hpy]⟩
          · exact ufChain_deepPrefix uf f y u (hl.symm ▸ htail)

private theorem ufChain_parent_after (uf : Batteries.UnionFind) :
    ∀ (f : ℕ) (x : Fin uf.size), uf.rankMax - uf.rank x.val ≤ f →
      ∀ u ∈ ufChain uf f x, (uf.find x).1.parent u = uf.rootD x.val
  | 0, x, hle, _, _ => absurd hle (by have := uf.lt_rankMax x.val; omega)
  | f + 1, x, hle, u, hu => by
    rw [ufChain] at hu
    dsimp only at hu
    split at hu
    · rw [List.mem_singleton.mp hu, Batteries.UnionFind.find_parent_1]
    · next hne =>
      rw [UnionFind.find_parent_eq_parentD_findAux, Batteries.UnionFind.parentD_findAux]
      rcases List.mem_cons.mp hu with rfl | ht
      · simp only [↓reduceIte]
      · by_cases hux : u = x.val
        · subst hux; simp only [↓reduceIte]
        · simp only [hux, ↓reduceIte, ← UnionFind.find_parent_eq_parentD_findAux]
          let y : Fin uf.size := ⟨uf.arr[x.val].parent, uf.parent'_lt x.val x.isLt⟩
          have hrank : uf.rank x.val < uf.rank y.val := uf.rank'_lt x.val x.isLt hne
          have hmax := uf.lt_rankMax x.val
          have hfy : uf.rankMax - uf.rank y.val ≤ f := by omega
          have hy_rt : uf.rootD y.val = uf.rootD x.val := by
            change uf.rootD uf.arr[x.val].parent = uf.rootD x.val
            rw [← Batteries.UnionFind.parentD_eq x.isLt, Batteries.UnionFind.rootD_parent]
          exact (ufChain_parent_after uf f y hfy u ht).trans hy_rt

private theorem deepSet_find_subset (uf : Batteries.UnionFind) (x : Fin uf.size) :
    deepSet (uf.find x).1 ⊆ deepSet uf := by
  have hfix_root : ∀ r : ℕ, uf.parent r = r → (uf.find x).1.parent r = r := fun r hr => by
    rcases Batteries.UnionFind.find_parent_or uf x r with ⟨h1, _⟩ | h1
    · rw [h1, Batteries.UnionFind.rootD_eq_self.mpr hr]
    · exact h1.trans hr
  intro i hi
  obtain ⟨hmem, hp1, hp2⟩ := Finset.mem_filter.mp hi
  rw [Finset.mem_range, Batteries.UnionFind.find_size] at hmem
  have hpi : (uf.find x).1.parent i = uf.parent i := by
    rcases Batteries.UnionFind.find_parent_or uf x i with ⟨h1, _⟩ | h1
    · exfalso
      apply hp2
      rw [h1]
      exact hfix_root _ (Batteries.UnionFind.parent_rootD uf i)
    · exact h1
  rw [hpi] at hp1 hp2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem, hp1,
    fun hroot => hp2 (hfix_root _ hroot)⟩

private theorem findSteps_add_deepSet_card (uf : Batteries.UnionFind) (x : Fin uf.size) :
    UnionFind.findSteps uf x + (deepSet (UnionFind.compressWithSteps uf x).1).card ≤
      2 + (deepSet uf).card := by
  rw [UnionFind.compressWithSteps_fst]
  let pref := (ufChain uf (UnionFind.rankBound uf) x).dropLast.dropLast
  have hnd : pref.Nodup :=
    (ufChain_nodup uf (UnionFind.rankBound uf) x).sublist
      ((List.dropLast_sublist _).trans (List.dropLast_sublist _))
  have hpref_sub : pref.toFinset ⊆ deepSet uf := fun u hu =>
    ufChain_deepPrefix uf (UnionFind.rankBound uf) x u (List.mem_toFinset.mp hu)
  have hdisj : Disjoint pref.toFinset (deepSet (uf.find x).1) := by
    refine Finset.disjoint_left.mpr fun u hu hd => ?_
    have hmem_ch : u ∈ ufChain uf (UnionFind.rankBound uf) x :=
      List.dropLast_subset _ (List.dropLast_subset _ (List.mem_toFinset.mp hu))
    have hpu := ufChain_parent_after uf (UnionFind.rankBound uf) x
      (by rw [UnionFind.rankBound_eq_rankMax]; exact Nat.sub_le _ _) u hmem_ch
    have hr := Batteries.UnionFind.parent_rootD uf x.val
    have hpr : (uf.find x).1.parent (uf.rootD x.val) = uf.rootD x.val := by
      rcases Batteries.UnionFind.find_parent_or uf x (uf.rootD x.val) with ⟨h1, _⟩ | h1
      · rw [h1, Batteries.UnionFind.rootD_rootD]
      · exact h1.trans hr
    exact (Finset.mem_filter.mp hd).2.2 (by rw [hpu]; exact hpr)
  have hcard : pref.length + (deepSet (uf.find x).1).card ≤ (deepSet uf).card := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hpref_sub (deepSet_find_subset uf x))
  have hlen : pref.length = UnionFind.findSteps uf x - 2 := by
    simp only [pref, List.length_dropLast, ufChain_length, UnionFind.findSteps]
    omega
  omega

private def pureSameCharge (n : ℕ) (_ : Partition n) : Op n → ℕ
  | .same _ _ => 4
  | .union _ _ => 2 * Nat.log 2 n + 3 + n
  | .numComponents => 1

private theorem pureSame_amortized (n : ℕ) :
    Amortized (UnionFind.impl n) id (fun _ s => (deepSet s.uf).card) (pureSameCharge n) := by
  refine Amortized.ofFn fun {p s o a s' trace} hr _ he => ?_
  have heq : UnionFind.step s o = ⟨s', a, trace⟩ := he
  cases o with
  | same x y =>
    let x' : Fin s.uf.size := ⟨x.val, s.size_eq.symm ▸ x.isLt⟩
    set c₁ := UnionFind.compressWithSteps s.uf x'
    let y' : Fin c₁.1.size :=
      ⟨y.val, ((UnionFind.compressWithSteps_size s.uf x').trans s.size_eq).symm ▸ y.isLt⟩
    set c₂ := UnionFind.compressWithSteps c₁.1 y'
    have h1 : UnionFind.findSteps s.uf x' + (deepSet c₁.1).card ≤ 2 + (deepSet s.uf).card :=
      findSteps_add_deepSet_card s.uf x'
    have h2 : UnionFind.findSteps c₁.1 y' + (deepSet c₂.1).card ≤ 2 + (deepSet c₁.1).card :=
      findSteps_add_deepSet_card c₁.1 y'
    have htr : trace = UnionFind.findSteps s.uf x' + UnionFind.findSteps c₁.1 y' :=
      (congrArg StepResult.trace heq).symm
    have huf : s'.uf = c₂.1 := congrArg (fun r => r.state.uf) heq.symm
    simp only [id_eq, pureSameCharge, htr, huf]
    omega
  | union x y =>
    have hstep : trace ≤ UnionFind.charge n p (.union x y) :=
      UnionFind.stepBound n hr trivial he
    have hdeep : (deepSet s'.uf).card ≤ n :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range, s'.size_eq])
    simp only [id_eq, UnionFind.charge, pureSameCharge] at hstep ⊢
    omega
  | numComponents =>
    have htr : trace = 1 := (congrArg StepResult.trace heq).symm
    have huf : s' = s := (congrArg StepResult.state heq).symm
    simp only [id_eq, pureSameCharge, htr, huf, le_refl]

private theorem totalCost_runSameList {n : ℕ} :
    ∀ (qs : List (Fin n × Fin n)) (p : Partition n),
      (spec n).totalCost (pureSameCharge n) p ((spec n).clientHistory p (runSameList qs)) =
        4 * qs.length
  | [], _ => rfl
  | (x, y) :: rest, p => by
    simp only [runSameList, same, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.totalCost_cons,
      pureSameCharge, List.length_cons]
    have ih := totalCost_runSameList rest ((spec n).stepFn p (.same x y)).1
    simp only [StateTransitionSpec.clientHistory] at ih
    rw [ih]
    omega

/-- **Pure-Query Linear Cost Bound** ([CLRS2009], Exercise 21.4-6): from any valid
`UnionFind.State n`, any sequence `qs` of `same` queries finishes in at most `4 * qs.length + n`
steps, showing that union–find interleaving is necessary for superlinear cost. -/
theorem runSameList_total_le_linear {n : ℕ} {p : Partition n} {s : UnionFind.State n}
    (hrep : UnionFind.Rep p s) (qs : List (Fin n × Fin n)) :
    total id (UnionFind.run s (runSameList qs)).traces ≤ 4 * qs.length + n := by
  have hr : (UnionFind.impl n).rep p s := by rwa [UnionFind.impl_rep]
  have hv := (spec n).validHistory_of_forall_valid (fun _ _ => trivial) p
    ((spec n).clientHistory p (runSameList qs))
  have hcl := (pureSame_amortized n).client hr hv
    (Execution.executes_run UnionFind.step (runSameList qs) s)
  rw [totalCost_runSameList] at hcl
  have hdeep : (deepSet s.uf).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_range, s.size_eq])
  change total id (Execution.run UnionFind.step s (runSameList qs)).traces ≤ 4 * qs.length + n
  omega

end Cslib.DataStructure.DisjointSet.LowerBound

