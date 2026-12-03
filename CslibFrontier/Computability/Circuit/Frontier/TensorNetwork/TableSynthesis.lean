/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Trivalent realization of Boolean-indexed tables

The local construction in [OpenAI2026MatrixExponentNineFourths, Lemma 27.1] uses a
prefix tree with an enable bit. The released formalization implements the recursion in
`OAI/LinearAlgebra/MatrixExponent/Network/Dense.lean`. Each split copies the remaining
address bits and enables only the branch selected by the next address bit. A disabled
branch contributes the multiplicative identity. We count vertices, internal wires and
exterior wires.
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open scoped BigOperators

variable {R : Type} [CommSemiring R]

private def cell {I : Type} [Finite I] (f : (I → Bool) → R) : OpenBitNetwork R I Unit Empty where
  src := Empty.elim
  tgt := Empty.elim
  site _ := ()
  tensor _ _ := f
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ _ _ h := congrArg f (funext fun i => h i rfl)

omit [CommSemiring R] in
private theorem cell_trivalent {I : Type} [Finite I] (f : (I → Bool) → R)
    (hI : Nat.card I ≤ 3) : (cell f).Trivalent := by
  rintro ⟨⟩
  change Nat.card {e : Empty // _} + Nat.card {e : Empty // _} + Nat.card {i : I // () = ()} ≤ 3
  simpa only [Nat.card_of_isEmpty, Nat.card_subtype_true, zero_add] using hI

private theorem cell_contraction {I : Type} [Finite I] (f : (I → Bool) → R) (x : I → Bool) :
    (cell f).contraction x = f x := by
  simp [TensorNetwork.contraction, cell, Finset.sum_apply]

private def branchEnable (enable address branch : Bool) : Bool :=
  enable && (address == branch)

/-- The left vertices copy the two inputs. The right vertices compute the two branch enables. -/
private def splitEnable : OpenBitNetwork R (Bool ⊕ Bool) (Bool ⊕ Bool) (Bool × Bool) where
  src e := .inl e.1
  tgt e := .inr e.2
  site := id
  tensor v α x := match v with
    | .inl i => if α (i, false) = x (.inl i) ∧ α (i, true) = x (.inl i) then 1 else 0
    | .inr b => if x (.inr b) = branchEnable (α (false, b)) (α (true, b)) b then 1 else 0
  tensor_congr v α β h := by
    funext x
    cases v with
    | inl i => simp only []; rw [h (i, false) (.inl rfl), h (i, true) (.inl rfl)]
    | inr b => simp only []; rw [h (false, b) (.inr rfl), h (true, b) (.inr rfl)]
  exterior_congr v α x y h := by
    cases v with
    | inl i => simp only []; rw [h (.inl i) rfl]
    | inr b => simp only []; rw [h (.inr b) rfl]

private theorem splitEnable_trivalent : (splitEnable (R := R)).Trivalent := by
  rintro (i | b) <;> cases ‹Bool› <;>
    change Nat.card {e : Bool × Bool // _} + Nat.card {e : Bool × Bool // _} +
      Nat.card {j : Bool ⊕ Bool // _} ≤ 3 <;>
    simp only [splitEnable, Nat.card_eq_fintype_card] <;> decide

private theorem splitEnable_contraction (x : Bool ⊕ Bool → Bool) :
    (splitEnable (R := R)).contraction x =
      if ∀ b, x (.inr b) = branchEnable (x (.inl false)) (x (.inl true)) b then 1 else 0 := by
  classical
  simp only [TensorNetwork.contraction, Finset.sum_apply, Fintype.prod_sum_type,
    splitEnable, Fintype.prod_bool]
  let expected : Bool × Bool → Bool := fun e => x (.inl e.1)
  rw [Finset.sum_eq_single expected]
  · simp [expected, Bool.forall_bool, ← ite_and, mul_ite]
  · intro α _ h
    have h' : ¬ ((α (false, false) = x (.inl false) ∧ α (false, true) = x (.inl false)) ∧
        (α (true, false) = x (.inl true) ∧ α (true, true) = x (.inl true))) := by
      intro hc
      apply h
      funext ⟨a, b⟩
      cases a <;> cases b
      exacts [hc.1.1, hc.1.2, hc.2.1, hc.2.2]
    by_cases h₁ : α (false, false) = x (.inl false) ∧ α (false, true) = x (.inl false)
    · simp [h₁, show ¬ _ from fun h₂ => h' ⟨h₁, h₂⟩]
    · simp [h₁]
  · simp


private abbrev layerLegs (n : ℕ) : (Option Bool ⊕ Fin n) → Type
  | .inl none => Bool ⊕ Bool
  | .inl (some _) => Option (Fin n)
  | .inr _ => Option Bool

private instance (n : ℕ) (a : Option Bool ⊕ Fin n) : Finite (layerLegs n a) := by
  rcases a with (a | i)
  · cases a <;> dsimp [layerLegs] <;> infer_instance
  · dsimp [layerLegs] ; infer_instance

/-- Each fork or copy output connects to the corresponding subtable input. -/
private def layerWiring (n : ℕ) :
    ((Bool × Option (Fin n)) ⊕ (Bool × Option (Fin n))) ⊕ Option (Option (Fin n)) ≃
      Σ a, layerLegs n a where
  toFun
    | .inl (.inl (b, none)) => ⟨.inl none, .inr b⟩
    | .inl (.inl (b, some i)) => ⟨.inr i, some b⟩
    | .inl (.inr (b, j)) => ⟨.inl (some b), j⟩
    | .inr none => ⟨.inl none, .inl false⟩
    | .inr (some none) => ⟨.inl none, .inl true⟩
    | .inr (some (some i)) => ⟨.inr i, none⟩
  invFun
    | ⟨.inl none, .inl false⟩ => .inr none
    | ⟨.inl none, .inl true⟩ => .inr (some none)
    | ⟨.inl none, .inr b⟩ => .inl (.inl (b, none))
    | ⟨.inl (some b), j⟩ => .inl (.inr (b, j))
    | ⟨.inr i, none⟩ => .inr (some (some i))
    | ⟨.inr i, some b⟩ => .inl (.inl (b, some i))
  left_inv := by
    rintro ((⟨b, j⟩ | ⟨b, j⟩) | j)
    · cases j <;> rfl
    · rfl
    · cases j with
      | none => rfl
      | some j => cases j <;> rfl
  right_inv := by
    rintro ⟨(a | i), j⟩
    · cases a with
      | none =>
        change Bool ⊕ Bool at j
        rcases j with (b | b)
        · cases b <;> rfl
        · rfl
      | some b => rfl
    · change Option Bool at j
      cases j <;> rfl

private abbrev LayerVertices {n : ℕ} (V : Bool → Type) : (Option Bool ⊕ Fin n) → Type
  | .inl none => Bool ⊕ Bool
  | .inl (some b) => V b
  | .inr _ => Unit

private abbrev LayerEdges {n : ℕ} (E : Bool → Type) : (Option Bool ⊕ Fin n) → Type
  | .inl none => Bool × Bool
  | .inl (some b) => E b
  | .inr _ => Empty

private instance {n : ℕ} (V : Bool → Type) [∀ b, Fintype (V b)] (a : Option Bool ⊕ Fin n) :
    Fintype (LayerVertices V a) := by
  rcases a with (a | i)
  · cases a <;> dsimp [LayerVertices] <;> infer_instance
  · dsimp [LayerVertices] ; infer_instance

private instance {n : ℕ} (E : Bool → Type) [∀ b, Fintype (E b)] (a : Option Bool ⊕ Fin n) :
    Fintype (LayerEdges E a) := by
  rcases a with (a | i)
  · cases a <;> dsimp [LayerEdges] <;> infer_instance
  · dsimp [LayerEdges] ; infer_instance

private instance {n : ℕ} (E : Bool → Type) [∀ b, DecidableEq (E b)] (a : Option Bool ⊕ Fin n) :
    DecidableEq (LayerEdges E a) := by
  rcases a with (a | i)
  · cases a <;> dsimp [LayerEdges] <;> infer_instance
  · dsimp [LayerEdges] ; infer_instance

variable {n : ℕ} {V E : Bool → Type} [∀ b, Fintype (V b)] [∀ b, Fintype (E b)]
  [∀ b, DecidableEq (E b)] (B : ∀ b, OpenBitNetwork R (Option (Fin n)) (V b) (E b))

private def layerComponent :
    ∀ a, OpenBitNetwork R (layerLegs n a) (LayerVertices V a) (LayerEdges E a)
  | .inl none => splitEnable
  | .inl (some b) => B b
  | .inr _ => cell fun x => if ∀ b, x (some b) = x none then 1 else 0

omit [∀ b, DecidableEq (E b)] in
private theorem layer_trivalent (h : ∀ b, (B b).Trivalent) :
    ((disjointUnion (layerComponent B)).connect (layerWiring n)).Trivalent := by
  apply Trivalent.connect
  apply trivalent_disjointUnion
  rintro (a | i)
  · cases a with
    | none => exact splitEnable_trivalent (R := R)
    | some b => exact h b
  · apply cell_trivalent
    simp [Nat.card_eq_fintype_card]

omit [∀ b, DecidableEq (E b)] in
private theorem layer_volume :
    ((disjointUnion (layerComponent B)).connect (layerWiring n)).volume =
      (B false).volume + (B true).volume + 2 * n + 10 := by
  have h := volume_connect (disjointUnion (layerComponent B)) (layerWiring n)
  rw [volume_disjointUnion, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool] at h
  have hcopy (i : Fin n) : (layerComponent B (.inr i)).volume = 4 := by
    change Nat.card Unit + Nat.card Empty + Nat.card (Option Bool) = _
    simp [Nat.card_eq_fintype_card]
  have hfork : (layerComponent B (.inl none)).volume = 12 := by
    change Nat.card (Bool ⊕ Bool) + Nat.card (Bool × Bool) + Nat.card (Bool ⊕ Bool) = _
    simp [Nat.card_eq_fintype_card]
  simp only [hcopy, hfork, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_option, Fintype.card_bool] at h
  change _ + 2 * (n + 1) = 12 + ((B true).volume + (B false).volume) + n * 4 at h
  lia

private def branchInput (x : Option (Option (Fin n)) → Bool) (b : Bool) : Option (Fin n) → Bool
  | none => branchEnable (x none) (x (some none)) b
  | some i => x (some (some i))

private theorem layer_contraction (x : Option (Option (Fin n)) → Bool) :
    ((disjointUnion (layerComponent B)).connect (layerWiring n)).contraction x =
      ∏ b, (B b).contraction (branchInput x b) := by
  classical
  rw [contraction_connect]
  simp_rw [contraction_disjointUnion, Fintype.prod_sum_type, Fintype.prod_option]
  let summand (y : Bool × Option (Fin n) → Bool) :=
    (splitEnable (R := R)).contraction (Sum.elim (fun b => match b with
      | false => x none
      | true => x (some none)) (fun b => y (b, none))) *
      (∏ b, (B b).contraction (fun j => y (b, j))) *
      ∏ i : Fin n, (cell (R := R) (fun z : Option Bool → Bool =>
        if ∀ b, z (some b) = z none then 1 else 0)).contraction
        (Option.elim' (x (some (some i))) (fun b => y (b, some i)))
  trans ∑ y, summand y
  · rfl
  dsimp only [summand]
  simp only [splitEnable_contraction, cell_contraction, Sum.elim_inl, Sum.elim_inr,
    Option.elim'_some, Option.elim'_none]
  let expected : Bool × Option (Fin n) → Bool := fun p => branchInput x p.1 p.2
  have heq (y : Bool × Option (Fin n) → Bool) :
      ((∀ b, y (b, none) = branchInput x b none) ∧
        ∀ i : Fin n, ∀ b, y (b, some i) = branchInput x b (some i)) ↔ y = expected := by
    constructor
    · rintro ⟨h₁, h₂⟩
      funext ⟨b, j⟩
      exact j.rec (h₁ b) fun i => h₂ i b
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  simp only [branchInput] at heq
  rw [Finset.sum_eq_single expected]
  · simp [expected, branchInput]; rfl
  · intro y _ hy
    have hn := mt (heq y).1 hy
    by_cases h₁ : ∀ b, y (b, none) = branchEnable (x none) (x (some none)) b
    · have h₂ := not_and.mp hn h₁
      push Not at h₂
      obtain ⟨i, b, hi⟩ := h₂
      have hz : (if ∀ b, y (b, some i) = x (some (some i)) then (1 : R) else 0) = 0 :=
        ite_eq_right fun hb => hi (hb b)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
    · erw [ite_eq_right h₁, zero_mul, zero_mul]
  · simp

private theorem exists_enabled_table (n : ℕ) (f : (Fin n → Bool) → R) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Option (Fin n)) V E), N.Trivalent ∧
      N.volume + 2 * n + 12 ≤ 14 * 2 ^ n ∧
      ∀ x, N.contraction x = if x none then f (x ∘ some) else 1 := by
  induction n with
  | zero =>
    refine ⟨Unit, Empty, inferInstance, inferInstance, inferInstance,
      cell (fun x => if x none then f (x ∘ some) else 1), cell_trivalent _ (by simp), ?_,
      cell_contraction _⟩
    simp [volume, Nat.card_eq_fintype_card]
  | succ n ih =>
    classical
    let e := finSuccEquiv n
    let subtable (b : Bool) (z : Fin n → Bool) := f (Option.elim' b z ∘ e)
    choose V E hV hE dE B htr hvol heval using fun b => ih (subtable b)
    let d := Equiv.optionCongr e
    obtain ⟨N, ht, hv, hc⟩ :=
      exists_reindex _ (layer_trivalent B htr) d
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, N, ht, ?_, fun x => ?_⟩
    · rw [hv, layer_volume, pow_succ]
      have h₀ := hvol false
      have h₁ := hvol true
      lia
    · rw [hc, layer_contraction, Fintype.prod_bool, heval true, heval false]
      have tail (b : Bool) :
          branchInput (x ∘ d.symm) b ∘ some = (fun i => x (some (e.symm (some i)))) := rfl
      simp only [tail]
      change (if branchEnable (x none) (x (some (e.symm none))) true then _ else 1) *
        (if branchEnable (x none) (x (some (e.symm none))) false then _ else 1) = _
      have hinput :
          Option.elim' (x (some (e.symm none))) (fun i => x (some (e.symm (some i)))) ∘ e =
            x ∘ some := by
        funext i
        obtain ⟨j, rfl⟩ := e.symm.surjective i
        cases j <;> simp
      rw [← hinput]
      cases x none <;> cases x (some (e.symm none)) <;> simp [branchEnable, subtable]

/-- Every table on finitely many named exterior bits is the contraction of a trivalent network
with volume at most fourteen times the number of its table entries. This is the local
table-realization step in [OpenAI2026MatrixExponentNineFourths, Lemma 27.1]. -/
theorem exists_trivalent_table {I : Type} [Finite I] (f : (I → Bool) → R) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R I V E), N.Trivalent ∧ N.volume ≤ 14 * 2 ^ Nat.card I ∧
      ∀ x, N.contraction x = f x := by
  classical
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  obtain ⟨V, E, _, _, _, N, ht, hv, hc⟩ := exists_enabled_table (Nat.card I)
    (fun z => f (z ∘ e))
  let leg : I ↪ Option (Fin (Nat.card I)) := ⟨some ∘ e, Option.some_injective _ |>.comp e.injective⟩
  obtain ⟨M, _, _, hm, hv', h⟩ := N.exists_pin ht leg (fun _ => true)
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, M, hm, hv'.trans ?_, fun x => ?_⟩
  · lia
  · rw [h, hc, Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; cases hi)]
    simp only [ite_true]
    apply congrArg f
    funext i
    change Function.extend leg x (fun _ => true) (leg i) = x i
    exact leg.injective.extend_apply x _ i

end Cslib.Circuits.Frontier.OpenBitNetwork
