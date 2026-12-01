/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Right folds over stored lists

A right fold whose step works in linear space and lengthens its state by at most a constant times
the length of the element works in linear space. For instance, a fold of the waiting frames of a
recursion, the first caller first.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.budget_listReverse`: the reverse of a list.
* `Turing.MultiTapeTM.ComputableInSpace.budget_foldr`: a right fold.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpace

variable {α β δ : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {encD : δ ↪ List Bool}
  {S : α → ℕ}

private theorem length_encList_cons (d : δ) (l : List δ) :
    (encList encD (d :: l)).length = 2 * (encD d).length + 1 + (encList encD l).length := by
  rw [encList_cons, List.length_append, length_frame]

private theorem length_encList_append (l l' : List δ) :
    (encList encD (l ++ l')).length = (encList encD l).length + (encList encD l').length := by
  induction l with
  | nil => simp
  | cons d l ih => rw [List.cons_append, length_encList_cons, length_encList_cons, ih]; omega

private theorem length_encList_reverse (l : List δ) :
    (encList encD l.reverse).length = (encList encD l).length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.reverse_cons, length_encList_append, ih, length_encList_cons, length_encList_cons]
    simp
    omega

private theorem length_encList_take (l : List δ) (i : ℕ) :
    (encList encD (l.take i)).length ≤ (encList encD l).length :=
  length_encList_sublist encD (List.take_sublist i l)

/-- The reverse of a list, within a budget. -/
theorem budget_listReverse {l : α → List δ} (hl : ComputableInSpace l enc (encList encD) S) :
    ComputableInSpace (fun x => (l x).reverse) enc (encList encD) S := by
  have hstep : ComputableInSpace (fun p : List δ × δ => p.2 :: p.1) (encPair (encList encD) encD)
      (encList encD) fun p => (encPair (encList encD) encD p).length :=
    budget_cons (snd (encList encD) encD) (fst (encList encD) encD)
  have hfold (w : List δ) (acc : List δ) :
      w.foldl (fun acc d => d :: acc) acc = w.reverse ++ acc := by
    induction w generalizing acc with
    | nil => rfl
    | cons d w ih => simp [ih]
  have hstate (w : List δ) (i : ℕ) :
      (encList encD ((w.take i).foldl (fun acc d => d :: acc) [])).length ≤
        (encList encD w).length := by
    rw [hfold, List.append_nil, length_encList_reverse]
    exact length_encList_take w i
  have h := foldl (encL := encList encD) (step := fun (acc : List δ) d => d :: acc) hl
    (budget_const (Bs := S) []) hstep (Q := fun x => 4 * (encList encD (l x)).length + 1)
    (B := fun x => (encList encD (l x)).length)
    (fun x i hi => by
      have h₁ := hstate (l x) i
      have h₂ := length_le_encList_of_mem encD (List.getElem_mem hi)
      rw [length_encPair]
      dsimp only
      omega)
    (fun x i _ => hstate (l x) i)
  refine (h.weaken ?_).of_enc_eq fun x => by rw [hfold, List.append_nil]
  have hlen := hl.length_le
  exact (((((BigOLe.refl _).add (.refl _)).add ((hlen.const_mul 4).add (.const 1 _))).add hlen).add
    hlen)

/-- **A right fold** within a budget. -/
theorem budget_foldr {step : δ → β → β} {l : α → List δ} {init : α → β} {C : ℕ}
    (hstep : ComputableInSpace (fun p : β × δ => step p.2 p.1) (encPair encB encD) encB
      fun p => (encPair encB encD p).length)
    (hgrow : ∀ d b, (encB (step d b)).length ≤ (encB b).length + C * ((encD d).length + 1))
    (hl : ComputableInSpace l enc (encList encD) S) (hi : ComputableInSpace init enc encB S) :
    ComputableInSpace (fun x => (l x).foldr step (init x)) enc encB S := by
  have hfold (w : List δ) (b : β) : (encB (w.foldl (fun b d => step d b) b)).length ≤
      (encB b).length + C * (encList encD w).length := by
    induction w generalizing b with
    | nil => simp
    | cons d w ih =>
      refine (ih (step d b)).trans ?_
      have h₁ := hgrow d b
      rw [length_encList_cons, Nat.mul_add]
      have h₂ : C * ((encD d).length + 1) ≤ C * (2 * (encD d).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  have hstate (w : List δ) (b : β) (i : ℕ) :
      (encB ((w.take i).foldl (fun b d => step d b) b)).length ≤
        (encB b).length + C * (encList encD w).length :=
    (hfold _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (length_encList_take w i)) _)
  have hr := budget_listReverse hl
  have h := foldl (encL := encList encD) (step := fun b d => step d b) hr hi hstep
    (Q := fun x => 2 * ((encB (init x)).length + C * (encList encD (l x).reverse).length) + 1 +
      (encList encD (l x).reverse).length)
    (B := fun x => (encB (init x)).length + C * (encList encD (l x).reverse).length)
    (fun x i hi => by
      have h₁ := hstate (l x).reverse (init x) i
      have h₂ := length_le_encList_of_mem encD (List.getElem_mem hi)
      rw [length_encPair]
      dsimp only
      omega)
    (fun x i _ => hstate (l x).reverse (init x) i)
  refine (h.weaken ?_).of_enc_eq fun x => by rw [List.foldl_reverse]
  have hlen := hr.length_le
  have hb := hi.length_le.add (hlen.const_mul C)
  exact (((((BigOLe.refl _).add (.refl _)).add (((hb.const_mul 2).add (.const 1 _)).add hlen)).add
    hb).add hlen)

end Turing.MultiTapeTM.ComputableInSpace
