/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Two-counter evaluation of a compatibility partition

The counting step of [Ye2026DepthTwo], §7.4, Corollary 7.9: each compatible pair
is represented exactly once across the middle gates. The two lists are indexed, so
repeated values are counted with multiplicity. This does not construct Ye's sparse
partition or assert its running time.
-/

public section

namespace Cslib.Complexity

open scoped BigOperators

/-- Given a partition of the ones of a relation matrix into rectangles, the number of
compatible pairs of list positions equals the sum of the products of the two per-gate
counters. Neither the left nor the right list needs to have distinct entries. -/
theorem countPairs_eq_sum_partitionCounters {α β ι κ γ : Type*}
    [Fintype ι] [Fintype κ] [Fintype γ] (x : ι → α) (y : κ → β)
    (rel : α → β → Bool) (left : α → γ → Bool) (right : γ → β → Bool)
    (partition : ∀ a b, (rel a b).toNat =
      ∑ g, (left a g).toNat * (right g b).toNat) :
    (∑ i, ∑ j, (rel (x i) (y j)).toNat) =
      ∑ g, (∑ i, (left (x i) g).toNat) * (∑ j, (right g (y j)).toNat) := by
  simp_rw [partition]
  calc
    _ = ∑ i, ∑ g, ∑ j, (left (x i) g).toNat * (right g (y j)).toNat :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ g, ∑ i, ∑ j, (left (x i) g).toNat * (right g (y j)).toNat :=
      Finset.sum_comm
    _ = _ := by simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- Partitions for two coordinates tensor to a partition for their conjunction, with
middle gates indexed by pairs. This preserves exact multiplicities, not just Boolean support. -/
theorem partitionCounters_tensor {α β α' β' γ γ' : Type*} [Fintype γ] [Fintype γ']
    {r : α → β → Bool} {r' : α' → β' → Bool}
    {l : α → γ → Bool} {h : γ → β → Bool}
    {l' : α' → γ' → Bool} {h' : γ' → β' → Bool}
    (p : ∀ a b, (r a b).toNat = ∑ g, (l a g).toNat * (h g b).toNat)
    (p' : ∀ a b, (r' a b).toNat = ∑ g, (l' a g).toNat * (h' g b).toNat)
    (a : α) (a' : α') (b : β) (b' : β') :
    ((r a b) && (r' a' b')).toNat =
      ∑ g : γ × γ', ((l a g.1) && (l' a' g.2)).toNat *
        ((h g.1 b) && (h' g.2 b')).toNat := by
  have band (u v : Bool) : (u && v).toNat = u.toNat * v.toNat := by
    cases u <;> cases v <;> rfl
  simp only [band, p, p', Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro g' _
  ac_rfl

end Cslib.Complexity
