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

/-- A function enumerates a list. -/
private def Enum {ι : Type} (next : ι → Option ι) : List ι → Prop
  | [] => True
  | q :: L => next q = L.head? ∧ Enum next L

private theorem Enum.next {ι : Type} {next : ι → Option ι} {L : List ι} (h : Enum next L)
    {L₁ : List ι} {q : ι} {L₂ : List ι} (hL : L = L₁ ++ q :: L₂) : next q = L₂.head? := by
  induction L₁ generalizing L with
  | nil => subst hL; exact h.1
  | cons p L₁ ih => subst hL; exact ih h.2 rfl

private theorem enum_rows [NeZero n] (k : ℕ) :
    Enum (nextItem (n := n)) ((List.range k).reverse.flatMap fun m =>
      (List.finRange n).map fun i => (m, i)) ∧
    ((List.range k).reverse.flatMap fun m => (List.finRange n).map fun i => (m, i)).head? =
      if k = 0 then none else some ((k - 1, 0) : ℕ × Fin n) := by
  induction k with
  | zero => exact ⟨trivial, rfl⟩
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons]
    generalize (List.range k).reverse.flatMap (fun m => (List.finRange n).map fun i => (m, i)) = L
      at ih ⊢
    have hrow (d : ℕ) : ∀ j, j + d = n →
        Enum (nextItem (n := n)) ((((List.finRange n).drop j).map fun i => (k, i)) ++ L) := by
      induction d with
      | zero =>
        intro j hj
        rw [List.drop_eq_nil_iff.2 (by simp; omega)]
        exact ih.1
      | succ d hd =>
        intro j hj
        have hjn : j < n := by omega
        rw [List.drop_eq_getElem_cons (by simpa using hjn), List.map_cons, List.cons_append]
        refine ⟨?_, hd (j + 1) (by omega)⟩
        rw [List.getElem_finRange]
        have hcast : (Fin.cast (List.length_finRange (n := n)) ⟨j, by simpa using hjn⟩) =
          ⟨j, hjn⟩ := rfl
        rw [hcast]
        by_cases hlast : j + 1 < n
        · rw [List.drop_eq_getElem_cons (by simpa using hlast), List.map_cons, List.cons_append,
            List.head?_cons, List.getElem_finRange]
          simp only [nextItem, nextStream, hlast, ↓reduceDIte, Option.elim_some]
          rfl
        · rw [List.drop_eq_nil_iff.2 (by simp; omega), List.map_nil, List.nil_append, ih.2]
          simp only [nextItem, nextStream, hlast, ↓reduceDIte, Option.elim_none]
    refine ⟨by simpa using hrow n 0 (by omega), ?_⟩
    have hn := NeZero.pos n
    rw [← List.drop_zero (l := List.finRange n),
      List.drop_eq_getElem_cons (by simpa using hn), List.getElem_finRange]
    simp only [List.map_cons, List.cons_append, List.head?_cons, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    rfl

theorem items_next [NeZero n] (t : ℕ) (L : List (ℕ × Fin n)) (q : ℕ × Fin n)
    (L' : List (ℕ × Fin n)) (h : items n t = L ++ q :: L') : nextItem q = L'.head? :=
  (enum_rows (t + 5)).1.next h

theorem items_head [NeZero n] (t : ℕ) : some ((t + 4, 0) : ℕ × Fin n) = (items n t).head? :=
  (enum_rows (t + 5)).2.symm

section Proc

variable [NeZero n] [Finite D] [Finite X] (encQ : Option (Fin n × ℕ) ↪ List Bool)
  (encB : D ↪ List Bool) (emit : ℤ → D) (d₀ : D)

/-- The parameters of a round. -/
noncomputable abbrev encRound (n : ℕ) (D X : Type) [Finite D] [Finite X] :
    ℕ × Store n D X × ℕ × Fin n ↪ List Bool :=
  encPair encNat (encPair (encFinite (Store n D X)) (encPair encNat (encFinite (Fin n))))

/-- A round: read a digit. -/
noncomputable def round (hQ : ComputableInSpace (fun q : Fin n × ℕ => some q)
      (encPair (encFinite (Fin n)) encNat) encQ
        fun q => (encPair (encFinite (Fin n)) encNat q).length) :
    Proc (encRound n D X) encQ encB (encFinite (Store n D X)) :=
  Proc.ask (fun x => some (x.2.2.2, x.1 + 4 - x.2.2.1)) (fun x => A.update x.1.2.1 x.1.2.2.2 x.2)
    (by
      have ht := fst encNat (encPair (encFinite (Store n D X)) (encPair encNat (encFinite (Fin n))))
      have hr := snd encNat (encPair (encFinite (Store n D X)) (encPair encNat (encFinite (Fin n))))
      exact budget_comp_linear hQ (budget_prod hr.snd'.snd'
        (budget_natSub (budget_natAdd ht (budget_const 4)) hr.snd'.fst')))
    (by
      have hx := fst (encRound n D X) encB
      have hf := budget_prod (budget_prod hx.snd'.fst' hx.snd'.snd'.snd') (snd (encRound n D X)
          encB)
      exact budget_finite (fun q : (Store n D X × Fin n) × D => A.update q.1.1 q.1.2 q.2) hf)

variable (hQ : ComputableInSpace (fun q : Fin n × ℕ => some q)
  (encPair (encFinite (Fin n)) encNat) encQ fun q => (encPair (encFinite (Fin n)) encNat q).length)

/-- **The procedure of a digit.** -/
noncomputable def proc : Proc encNat encQ encB encB :=
  (Proc.loop (A.round encQ encB hQ) none (fun x => nextItem x.2)
    (fun _ => ((A.init, A.init), fun _ => d₀)) (fun t => some (t + 4, 0)) (items n)
    (budget_const _)
    (budget_optionSome (budget_prod (budget_natAdd (budget_id (.refl _)) (budget_const 4))
      (budget_const 0)))
    (by
      have hq := snd encNat (encPair encNat (encFinite (Fin n)))
      have hm := hq.fst'
      have hstay := budget_prod hm (budget_finite
        (encC := encFinite (Fin n)) (fun i : Fin n => (nextStream i).getD 0) hq.snd')
      have hmove := budget_prod (budget_natSub hm (budget_const 1))
        (budget_const (encB := encFinite (Fin n)) 0)
      have hzero := budget_finite (encC := encBool) (fun i : Fin n => (nextStream i).isSome) hq.snd'
      have h := budget_ite hzero (budget_optionSome hstay)
        (budget_ite (budget_natLe hm (budget_const 0)) (budget_const none) (budget_optionSome
          hmove))
      refine h.of_enc_eq fun x => ?_
      obtain ⟨t, m, i⟩ := x
      simp only [nextItem]
      cases hi : nextStream i <;> simp)
    items_head items_next (fun _ _ _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial)).map
    (fun x => emit (decodeDiffResidue 4 (A.out x.2.1.1) (A.out x.2.1.2) x.1))
    (by
      have ht := fst encNat (encFinite (Store n D X))
      have hs := snd encNat (encFinite (Store n D X))
      have h := budget_ite (budget_natLe ht (budget_const 0))
        (budget_finite (encC := encB) (fun s : Store n D X =>
          emit (decodeDiffResidue 4 (A.out s.1.1) (A.out s.1.2) 0)) hs)
        (budget_finite (encC := encB) (fun s : Store n D X =>
          emit (decodeDiffResidue 4 (A.out s.1.1) (A.out s.1.2) 1)) hs)
      refine h.of_enc_eq fun x => ?_
      obtain ⟨t, s⟩ := x
      rcases t with _ | t <;> simp [decodeDiffResidue])

/-- **The procedure computes the digit**, if the requests are answered by the digits of the
operands. -/
theorem run_proc {σ : Type} {oracle : Option (Fin n × ℕ) → σ → D × σ} {s : σ}
    (x : Fin n → ℕ → D) (ho : ∀ i j, oracle (some (i, j)) s = (x i j, s))
    (hn : (oracle none s).2 = s) (t : ℕ) :
    ((A.proc encQ encB emit d₀ hQ).script t).run oracle s = (emit (A.digit x t), s) := by
  have hloop := Proc.run_loopScript (oracle := oracle) (noop := none) (s := s)
    (p := fun r i => (A.round encQ encB hQ).script (t, r, i))
    (g := fun s q => A.update s q.2 (x q.2 (t + 4 - q.1))) hn (items n t)
    (fun r q _ => by simp only [round, Proc.ask, Script.run_ask,
      Script.run_ret, ho]) ((A.init, A.init), fun _ => d₀)
  change Script.run oracle ((Proc.loopScript _ _ _ _).bind fun _ => Script.ret _) s = _
  rw [Script.run_bind, Script.run_ret, hloop]
  have h := A.foldl_items x t fun _ => d₀
  simp only [h, digit]

/-- **The length of a saved frame** is logarithmic in the distance of the requested place to the
last one. -/
theorem length_saves_le (t : ℕ) (z : (A.proc encQ encB emit d₀ hQ).Z) (i : Fin n) (j : ℕ)
    (h : (A.proc encQ encB emit d₀ hQ).Saves t z (some (i, j))) :
    ((A.proc encQ encB emit d₀ hQ).enc z).length ≤
      4 * (encNat (t + 4 - j)).length + 8 * Nat.card (Store n D X) + 2 * n + 20 := by
  obtain ⟨r, ⟨m, i'⟩, _, rfl, hy, -, ⟨-, h⟩ | ⟨z, rfl, h⟩⟩ := h
  · exact absurd h (by simp)
  · have hm : m < t + 5 := by
      obtain ⟨m', hm', hq⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, _, hq⟩ := List.mem_map.1 hq
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, -⟩ := hq
      simpa using hm'
    have hj : j = t + 4 - m := by
      have h' : some (i, j) = some (i', t + 4 - m) := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      exact h'.2
    obtain rfl : m = t + 4 - j := by omega
    have h₁ := length_encFinite_lt r
    have h₂ := length_encFinite_lt i'
    rw [Nat.card_fin] at h₂
    have hu : ∀ z : Unit, (encOption encUnit (some z)).length = 1 := fun _ => rfl
    change (encOption (encPair (encPair (encFinite (Store n D X)) (encPair encNat
      (encFinite (Fin n)))) (encOption encUnit)) (some ((r, t + 4 - j, i'), some ()))).length ≤ _
    rw [encOption_some, List.length_cons, length_encPair, hu]
    simp only [length_encPair]
    omega

end Proc

end DigitAutomaton

end Cslib.StreamArithmetic
