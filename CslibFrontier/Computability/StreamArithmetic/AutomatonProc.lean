/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
public import CslibFrontier.Computability.StreamArithmetic.Interface
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Digits by finite automata

Averages, maxima, minima and shifts of digit streams are computed by a finite automaton that reads
the digits of the operands from the first place on. A digit of the result is a function of two
successive states. As a procedure, the automaton stores its state, the digits of the place that it
reads and the distance of this place to the last one. So the length of a saved frame is logarithmic
in the distance of the requested place to the place of the result.

## Main definitions

* `Cslib.StreamArithmetic.DigitAutomaton`: automata, with their states and digits.
* `Cslib.StreamArithmetic.DigitAutomaton.proc`: the procedure of a digit.

## Main results

* `Cslib.StreamArithmetic.DigitAutomaton.run_proc`: the procedure computes the digit.
* `Cslib.StreamArithmetic.DigitAutomaton.length_saves_le`: the length of its saved frames.
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream

/-- An automaton that reads `n` streams of digits `D` and has the states `X`. -/
structure DigitAutomaton (n : ℕ) (D X : Type) where
  /-- The first state. -/
  init : X
  /-- The next state. -/
  step : X → (Fin n → D) → X
  /-- The residue of the output of a state. -/
  out : X → ℤ

namespace DigitAutomaton

variable {n : ℕ} {D X : Type} (A : DigitAutomaton n D X)

/-- The state after the places below `k`. -/
@[expose] def state (x : Fin n → ℕ → D) : ℕ → X
  | 0 => A.init
  | k + 1 => A.step (state x k) fun i => x i k

/-- The digit at the place `t`, with four guard places. -/
@[expose] def digit (x : Fin n → ℕ → D) (t : ℕ) : ℤ :=
  decodeDiffResidue 4 (A.out (A.state x (t + 5))) (A.out (A.state x (t + 4))) t

/-! ### The procedure -/

variable {encQ : Option (Fin n × ℕ) ↪ List Bool} {encB : D ↪ List Bool}

/-- What the procedure of an automaton knows: the state, the preceding state, and the digits of the
current place. -/
abbrev Store (n : ℕ) (D X : Type) : Type := (X × X) × (Fin n → D)

/-- The items of the loop: the distance to the last place, and a stream. -/
@[expose] def items (n t : ℕ) : List (ℕ × Fin n) :=
  (List.range (t + 5)).reverse.flatMap fun m => (List.finRange n).map fun i => (m, i)

/-- The next stream of the same place. -/
@[expose] def nextStream (i : Fin n) : Option (Fin n) :=
  if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none

/-- The item after an item. -/
@[expose] def nextItem [NeZero n] (q : ℕ × Fin n) : Option (ℕ × Fin n) :=
  (nextStream q.2).elim (if q.1 = 0 then none else some (q.1 - 1, 0)) fun i => some (q.1, i)

/-- The store after a digit. -/
@[expose] def update (s : Store n D X) (i : Fin n) (d : D) : Store n D X :=
  let v := Function.update s.2 i d
  if (nextStream i).isSome then (s.1, v) else ((A.step s.1.1 v, s.1.1), v)

theorem foldl_streams (y : Fin n → D) (c p : X) : ∀ (k : ℕ) (v : Fin n → D), k < n →
    (∀ i : Fin n, i.val < k → v i = y i) →
    ((List.finRange n).drop k).foldl (fun s i => A.update s i (y i)) ((c, p), v) =
      ((A.step c y, c), y) := by
  intro k v hk hv
  induction hd : n - k generalizing k v with
  | zero => omega
  | succ d ih =>
    rw [List.drop_eq_getElem_cons (by simpa using hk), List.foldl_cons, List.getElem_finRange]
    have hcast : (Fin.cast (List.length_finRange (n := n)) ⟨k, by simpa using hk⟩) = ⟨k, hk⟩ := rfl
    rw [hcast]
    have hv' (i : Fin n) (hi : i.val < k + 1) :
        Function.update v ⟨k, hk⟩ (y ⟨k, hk⟩) i = y i := by
      by_cases h : i = ⟨k, hk⟩
      · subst h; simp
      · rw [Function.update_of_ne h]
        exact hv i (by have : i.val ≠ k := fun h' => h (Fin.ext h'); omega)
    by_cases hlast : k + 1 < n
    · have : A.update ((c, p), v) ⟨k, hk⟩ (y ⟨k, hk⟩) =
          ((c, p), Function.update v ⟨k, hk⟩ (y ⟨k, hk⟩)) := by
        simp [update, nextStream, hlast]
      rw [this]
      exact ih (k + 1) _ hlast hv' (by omega)
    · have hy : Function.update v ⟨k, hk⟩ (y ⟨k, hk⟩) = y :=
        funext fun i => hv' i (by omega)
      have hdrop : (List.finRange n).drop (k + 1) = [] := by
        rw [List.drop_eq_nil_iff, List.length_finRange]; omega
      rw [hdrop, List.foldl_nil]
      simp only [update, nextStream, hlast, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, hy]

theorem foldl_items [NeZero n] (x : Fin n → ℕ → D) (t : ℕ) (v : Fin n → D) :
    ((items n t).foldl (fun s q => A.update s q.2 (x q.2 (t + 4 - q.1))) ((A.init, A.init), v)).1 =
      (A.state x (t + 5), A.state x (t + 4)) := by
  have h (k : ℕ) (hk : k < t + 5) :
      ((((List.range (t + 5)).reverse.take (k + 1)).flatMap fun m =>
        (List.finRange n).map fun i => (m, i)).foldl
          (fun s q => A.update s q.2 (x q.2 (t + 4 - q.1))) ((A.init, A.init), v)).1 =
        (A.state x (k + 1), A.state x k) := by
    induction k with
    | zero =>
      rw [List.take_add_one]
      simp only [List.take_zero, List.nil_append]
      rw [List.getElem?_eq_getElem (by simp)]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.foldl_map, List.getElem_reverse, List.getElem_range, List.length_range]
      have h := A.foldl_streams (fun i => x i (t + 4 - (t + 5 - 1 - 0))) A.init A.init 0 v
        (NeZero.pos n) fun i hi => absurd hi (Nat.not_lt_zero _)
      rw [List.drop_zero] at h
      rw [h, show t + 4 - (t + 5 - 1 - 0) = 0 by omega]
      rfl
    | succ k ih =>
      rw [List.take_add_one, List.flatMap_append, List.foldl_append,
        List.getElem?_eq_getElem (by simpa using hk)]
      have hk' := ih (by omega)
      generalize ((((List.range (t + 5)).reverse.take (k + 1)).flatMap fun m =>
        (List.finRange n).map fun i => (m, i)).foldl
          (fun s q => A.update s q.2 (x q.2 (t + 4 - q.1))) ((A.init, A.init), v)) = w at hk' ⊢
      obtain ⟨⟨c, p⟩, v'⟩ := w
      simp only [Prod.mk.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.foldl_map, List.getElem_reverse, List.getElem_range, List.length_range]
      have h := A.foldl_streams (fun i => x i (t + 4 - (t + 5 - 1 - (k + 1)))) (A.state x (k + 1))
        (A.state x k) 0 v' (NeZero.pos n) fun i hi => absurd hi (Nat.not_lt_zero _)
      rw [List.drop_zero] at h
      rw [h, show t + 4 - (t + 5 - 1 - (k + 1)) = k + 1 by omega]
      rfl
  have h' := h (t + 4) (by omega)
  rwa [List.take_of_length_le (by simp)] at h'

theorem items_next [NeZero n] (t : ℕ) (L : List (ℕ × Fin n)) (q : ℕ × Fin n)
    (L' : List (ℕ × Fin n)) (h : items n t = L ++ q :: L') : nextItem q = L'.head? := by
  sorry

theorem items_head [NeZero n] (t : ℕ) : some ((t + 4, 0) : ℕ × Fin n) = (items n t).head? := by
  sorry

end DigitAutomaton

end Cslib.StreamArithmetic
