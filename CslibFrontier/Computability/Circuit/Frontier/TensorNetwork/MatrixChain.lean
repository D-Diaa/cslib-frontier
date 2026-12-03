/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-!
# Matrix chains on open bit tensor networks

A matrix-valued open network becomes a scalar network by connecting consecutive tables in a
specified order, with one wire per bit of the shared matrix index. Fixing both ends to the
same index leaves the exterior wires intact. This is the chain-contraction step in the proof
of [OpenAI2026MatrixExponentNineFourths, Lemma 27.1], before choosing the multiplication
representation or realizing the enlarged tables by trivalent networks.

## Main results

* `OpenBitNetwork.sum_matrixChain` computes the selected product entry at a fixed old assignment.
* `OpenBitNetwork.contraction_matrixChain` sums those entries over all old assignments.
* `OpenBitNetwork.card_port_matrixChain_le`: each station gains at most two ports per index bit.
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

variable {R I V E : Type*} [Finite I] [Finite V] [Finite E] {n w : ℕ}

private def chainIn {A : Type*} (a : A) (z : Fin (n - 1) → A) (j : Fin n) : A :=
  if h : 0 < j.val then z ⟨j.val - 1, by lia⟩ else a

private def chainOut {A : Type*} (b : A) (z : Fin (n - 1) → A) (j : Fin n) : A :=
  if h : j.val < n - 1 then z ⟨j.val, h⟩ else b

/-- Join consecutive matrix-valued tables with `w` bit wires and fix the row index of the
first and the column index of the last to `root`. Old internal and exterior incidences are
kept at their original vertices. -/
def matrixChain
    (N : OpenBitNetwork (Matrix (Fin w → Bool) (Fin w → Bool) R) I V E)
    (order : Fin n ≃ V) (root : Fin w → Bool) :
    OpenBitNetwork R I V (E ⊕ (Fin (n - 1) × Fin w)) where
  src := Sum.elim N.src fun p => order ⟨p.1.val, by lia⟩
  tgt := Sum.elim N.tgt fun p => order ⟨p.1.val + 1, by lia⟩
  site := N.site
  tensor v α x :=
    let z j i := α (.inr (j, i))
    N.tensor v (α ∘ Sum.inl) x
      (chainIn root z (order.symm v)) (chainOut root z (order.symm v))
  tensor_congr v α β h := by
    have hold : N.tensor v (α ∘ Sum.inl) = N.tensor v (β ∘ Sum.inl) :=
      N.tensor_congr v _ _ fun e he => h (.inl e) he
    have hin : chainIn root (fun j i => α (.inr (j, i))) (order.symm v) =
        chainIn root (fun j i => β (.inr (j, i))) (order.symm v) := by
      unfold chainIn
      split
      · funext i
        apply h
        right
        dsimp only [Sum.elim_inr]
        refine (congrArg order (Fin.ext ?_)).trans (order.apply_symm_apply v)
        dsimp only
        lia
      · rfl
    have hout : chainOut root (fun j i => α (.inr (j, i))) (order.symm v) =
        chainOut root (fun j i => β (.inr (j, i))) (order.symm v) := by
      unfold chainOut
      split
      · funext i
        apply h
        left
        dsimp only [Sum.elim_inr]
        exact congrArg order (Fin.ext rfl) |>.trans (order.apply_symm_apply v)
      · rfl
    funext x
    simp only [hold, hin, hout]
  exterior_congr v α x y h := by rw [N.exterior_congr v _ x y h]

private theorem sum_chain_product [CommSemiring R] {A : Type*} [Fintype A] [DecidableEq A]
    (T : Fin n → Matrix A A R) (a b : A) (hzero : n = 0 → a = b) :
    (∑ z : Fin (n - 1) → A, ∏ j, T j (chainIn a z j) (chainOut b z j)) =
      (List.ofFn T).prod a b := by
  cases n with
  | zero => simp [hzero rfl]
  | succ n =>
    clear hzero
    induction n generalizing a b with
    | zero => simp [chainIn, chainOut]
    | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      erw [← (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => A)) _ _
        (fun _ => rfl))]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro c _
      refine Eq.trans ?_ (congrArg (T 0 a c * ·) (ih c b (fun j => T j.succ)))
      refine (Finset.sum_congr rfl ?_).trans (Finset.mul_sum ..).symm
      intro z _
      erw [Fin.prod_univ_succ]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      congr 1
      · cases j using Fin.cases with
        | zero => simp [chainIn, Fin.consEquiv_apply]
        | succ i =>
          simp only [chainIn, Fin.val_succ, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel,
            Fin.consEquiv_apply]
          exact Fin.cons_succ (α := fun _ => A) c z i
      · simp only [chainOut, Fin.val_succ, Nat.add_sub_cancel, Nat.add_lt_add_iff_right]
        split
        · rename_i hj
          exact Fin.cons_succ (α := fun _ => A) c z ⟨j.val, hj⟩
        · rfl

open scoped Classical in
/-- Contracting the extra wires at a fixed assignment of the original wires gives the
`(root, root)` entry of the ordered product. An empty ordering contributes the corresponding
entry of the identity matrix. -/
theorem sum_matrixChain [CommSemiring R] [Fintype V]
    (N : OpenBitNetwork (Matrix (Fin w → Bool) (Fin w → Bool) R) I V E)
    (order : Fin n ≃ V) (root : Fin w → Bool) (α : E → Bool) (x : I → Bool) :
    (∑ z : Fin (n - 1) × Fin w → Bool, ∏ v,
      (N.matrixChain order root).tensor v (Sum.elim α z) x) =
      (List.ofFn fun j => N.tensor (order j) α x).prod root root := by
  rw [← Fintype.sum_equiv (Equiv.curry (Fin (n - 1)) (Fin w) Bool).symm
    _ _ (fun _ => rfl)]
  refine Eq.trans ?_ (sum_chain_product (fun j => N.tensor (order j) α x)
    root root (fun _ => rfl))
  apply Finset.sum_congr rfl
  intro z _
  refine (Fintype.prod_equiv order _ _ fun j => ?_).symm
  simp [matrixChain, Equiv.curry, Function.comp_def]

open scoped Classical in
/-- The exterior tensor is the sum of the selected product entry over all original internal
assignments. -/
theorem contraction_matrixChain [CommSemiring R] [Fintype V] [Fintype E]
    (N : OpenBitNetwork (Matrix (Fin w → Bool) (Fin w → Bool) R) I V E)
    (order : Fin n ≃ V) (root : Fin w → Bool) (x : I → Bool) :
    (N.matrixChain order root).contraction x =
      ∑ α : E → Bool, (List.ofFn fun j => N.tensor (order j) α x).prod root root := by
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply]
  rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow E (Fin (n - 1) × Fin w) Bool).symm
    _ _ (fun _ => rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  exact N.sum_matrixChain order root α x

private theorem card_bundle_le {J W : Type*} (f : J ↪ W) (v : W) :
    Nat.card {p : J × Fin w // f p.1 = v} ≤ w := by
  calc
    _ ≤ Nat.card (Fin w) := Nat.card_le_card_of_injective (fun p => p.val.2)
      (fun p q h => Subtype.ext (Prod.ext (f.injective (p.property.trans q.property.symm)) h))
    _ = w := Nat.card_fin _

/-- The incoming and outgoing chain bundles each add at most `w` ports at a vertex.
An old loop still contributes one source port and one target port. -/
theorem card_port_matrixChain_le
    (N : OpenBitNetwork (Matrix (Fin w → Bool) (Fin w → Bool) R) I V E)
    (order : Fin n ≃ V) (root : Fin w → Bool) (v : V) :
    Nat.card ((N.matrixChain order root).Port v) ≤ Nat.card (N.Port v) + 2 * w := by
  rw [card_port_eq, card_port_eq]
  let B := N.matrixChain order root
  let source : Fin (n - 1) ↪ V :=
    ⟨fun j => order ⟨j.val, by lia⟩,
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) (order.injective h))⟩
  let target : Fin (n - 1) ↪ V :=
    ⟨fun j => order ⟨j.val + 1, by lia⟩,
      fun _ _ h => Fin.ext
        (Nat.add_right_cancel (congrArg (Fin.val : Fin n → ℕ) (order.injective h)))⟩
  have hsrc : Nat.card {e // B.src e = v} ≤ Nat.card {e // N.src e = v} + w := by
    rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
    exact Nat.add_le_add_left (card_bundle_le source v) _
  have htgt : Nat.card {e // B.tgt e = v} ≤ Nat.card {e // N.tgt e = v} + w := by
    rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
    exact Nat.add_le_add_left (card_bundle_le target v) _
  change Nat.card {e // B.src e = v} + Nat.card {e // B.tgt e = v} +
    Nat.card {i // N.site i = v} ≤ Nat.card {e // N.src e = v} +
      Nat.card {e // N.tgt e = v} + Nat.card {i // N.site i = v} + 2 * w
  lia

end Cslib.Circuits.Frontier.OpenBitNetwork
