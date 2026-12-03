/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Searches by procedures

Procedures that ask a Boolean question for all numbers below a bound: whether one or all of them
are answered by true, and which is the one with a given position among those that are.

## Main definitions

* `Turing.MultiTapeTM.Proc.anyProc`, `Turing.MultiTapeTM.Proc.allProc`: existence and universality.
* `Turing.MultiTapeTM.Proc.nthProc`, `Turing.MultiTapeTM.Proc.ordinalProc`: positions and indices.

## Main results

* `Turing.MultiTapeTM.Proc.run_anyProc`, `Turing.MultiTapeTM.Proc.run_allProc`,
  `Turing.MultiTapeTM.Proc.run_nthProc`: the results.
* `Turing.MultiTapeTM.Proc.length_anyProc_le`, `Turing.MultiTapeTM.Proc.length_allProc_le`,
  `Turing.MultiTapeTM.Proc.length_nthProc_le`: the frames that are saved.
-/

public section

namespace Turing.MultiTapeTM.Proc

open ComputableInSpace

variable {β : Type} {encQ : Option ℕ ↪ List Bool} {encB : β ↪ List Bool}
  (hQ : ComputableInSpace (fun i : ℕ => some i) encNat encQ fun i => (encNat i).length)
  (tr : β → Bool) (htr : ComputableInSpace tr encB encBool fun b => (encB b).length)

/-! ### Existence and universality -/

/-- A round of a fold of the answers. -/
noncomputable def foldRound (op : Bool → Bool → Bool) :
    Proc (encRound encNat encBool encNat) encQ encB encBool :=
  Proc.ask (fun (_, _, i) => some i) (fun ((_, r, _), b) => op r (tr b))
    (budget_comp_linear hQ (snd encNat (encPair encBool encNat)).snd')
    (by
      have hx := fst (encRound encNat encBool encNat) encB
      exact budget_finite (encC := encBool) (fun q : Bool × Bool => op q.1 q.2)
        (budget_prod hx.snd'.fst' (budget_comp_linear htr (snd _ _))))

/-- A fold of the answers for the numbers below a bound. -/
noncomputable def foldProc (op : Bool → Bool → Bool) (r₀ : Bool) :
    Proc encNat encQ encB encBool :=
  (foldRound hQ tr htr op).forRange none (fun _ => r₀) (fun _ => 0) (fun N => N) (budget_const r₀)
    (budget_const 0) (budget_id (.refl _)) (fun _ _ _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial)

/-- Whether an answer is true. -/
noncomputable def anyProc : Proc encNat encQ encB encBool := foldProc hQ tr htr (· || ·) false

/-- Whether all answers are true. -/
noncomputable def allProc : Proc encNat encQ encB encBool := foldProc hQ tr htr (· && ·) true

variable {σ : Type} {oracle : Option ℕ → σ → β × σ} {s : σ} {v : ℕ → β}

theorem run_foldProc {op : Bool → Bool → Bool} {r₀ : Bool} {N : ℕ}
    (hv : ∀ i < N, oracle (some i) s = (v i, s)) (hn : (oracle none s).2 = s) :
    ((foldProc hQ tr htr op r₀).script N).run oracle s =
      ((List.range N).foldl (fun r i => op r (tr (v i))) r₀, s) := by
  rw [foldProc, run_forRange (g := fun r i => op r (tr (v i))) hn N fun r i _ hi => by
    simp only [foldRound, Proc.ask, Script.run_ask, Script.run_ret, hv i hi], Nat.sub_zero,
    ← List.range_eq_range']

/-- **Existence.** -/
theorem run_anyProc {N : ℕ} (hv : ∀ i < N, oracle (some i) s = (v i, s))
    (hn : (oracle none s).2 = s) : ((anyProc hQ tr htr).script N).run oracle s =
      (decide (∃ i < N, tr (v i) = true), s) := by
  rw [anyProc, run_foldProc hQ tr htr hv hn]
  refine Prod.ext ?_ rfl
  dsimp only
  clear hv
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, ih, Bool.eq_iff_iff]
    simp only [List.foldl_cons, List.foldl_nil, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨?_, fun ⟨i, hi, h⟩ => ?_⟩
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨N, by omega, h⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact .inl ⟨i, hi, h⟩
      · exact .inr h

/-- **Universality.** -/
theorem run_allProc {N : ℕ} (hv : ∀ i < N, oracle (some i) s = (v i, s))
    (hn : (oracle none s).2 = s) : ((allProc hQ tr htr).script N).run oracle s =
      (decide (∀ i < N, tr (v i) = true), s) := by
  rw [allProc, run_foldProc hQ tr htr hv hn]
  refine Prod.ext ?_ rfl
  dsimp only
  clear hv
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, ih, Bool.eq_iff_iff]
    simp only [List.foldl_cons, List.foldl_nil, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨h, h'⟩ i hi => ?_, fun h => ⟨fun i hi => h i (by omega), h N (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact h i hi
    · exact h'

theorem length_foldProc_le {op : Bool → Bool → Bool} {r₀ : Bool} {N : ℕ}
    {z : (foldProc hQ tr htr op r₀).Z} {q : Option ℕ}
    (h : (foldProc hQ tr htr op r₀).Saves N z q) :
    (q = none ∨ ∃ i < N, q = some i) ∧
      ((foldProc hQ tr htr op r₀).enc z).length ≤ 2 * (encNat N).length + 9 := by
  obtain ⟨r, i, -, hi, -, h⟩ := saves_forRange_cases h
  have hlen := length_encNat_mono (Nat.le_of_lt hi)
  have hr : (encBool r).length = 1 := by cases r <;> rfl
  rcases h with ⟨hq, h⟩ | ⟨z', h', h⟩
  · exact ⟨.inl hq, h.le.trans (by omega)⟩
  · have hz : ((foldRound hQ tr htr op).enc z').length = 0 := rfl
    exact ⟨.inr ⟨i, hi, h'⟩, h.le.trans (by omega)⟩

theorem length_anyProc_le {N : ℕ} {z : (anyProc hQ tr htr).Z} {q : Option ℕ}
    (h : (anyProc hQ tr htr).Saves N z q) : (q = none ∨ ∃ i < N, q = some i) ∧
      ((anyProc hQ tr htr).enc z).length ≤ 2 * (encNat N).length + 9 :=
  length_foldProc_le hQ tr htr h

theorem length_allProc_le {N : ℕ} {z : (allProc hQ tr htr).Z} {q : Option ℕ}
    (h : (allProc hQ tr htr).Saves N z q) : (q = none ∨ ∃ i < N, q = some i) ∧
      ((allProc hQ tr htr).enc z).length ≤ 2 * (encNat N).length + 9 :=
  length_foldProc_le hQ tr htr h

/-! ### Positions -/

/-- The number that has been found, and the number of true answers so far. -/
abbrev encFound : Option ℕ × ℕ ↪ List Bool := encPair (encOption encNat) encNat

/-- The parameters: the bound and the position. -/
abbrev encBoundPos : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- The search after an answer. -/
@[expose] def foundNext (o : ℕ) (r : Option ℕ × ℕ) (i : ℕ) (b : Bool) : Option ℕ × ℕ :=
  if b then (if r.2 = o then some i else r.1, r.2 + 1) else r

/-- A round of a search. -/
noncomputable def nthRound : Proc (encRound encBoundPos encFound encNat) encQ encB encFound :=
  Proc.ask (fun (_, _, i) => some i) (fun (((_, o), r, i), b) => foundNext o r i (tr b))
    (budget_comp_linear hQ (snd encBoundPos (encPair encFound encNat)).snd')
    (by
      have hx := fst (encRound encBoundPos encFound encNat) encB
      have hb := budget_comp_linear htr (snd (encRound encBoundPos encFound encNat) encB)
      have ho := hx.fst'.snd'
      have hr := hx.snd'.fst'
      have hi := hx.snd'.snd'
      have h := budget_ite hb (budget_prod (budget_ite (budget_natEq hr.snd' ho)
        (budget_optionSome hi) hr.fst') (budget_natSucc hr.snd')) hr
      refine h.of_enc_eq fun x => ?_
      obtain ⟨⟨⟨N, o⟩, ⟨f, c⟩, i⟩, b⟩ := x
      simp only [foundNext, decide_eq_true_eq])

/-- The loop of a search. -/
noncomputable def nthLoop : Proc encBoundPos encQ encB encFound :=
  (nthRound hQ tr htr).forRange none (fun _ => (none, 0)) (fun _ => 0) (fun x => x.1)
    (budget_const _) (budget_const 0) (fst _ _)
    (fun _ i r => (∀ j, r.1 = some j → j < i) ∧ r.2 ≤ i) (fun _ => ⟨by simp, le_rfl⟩)
    (fun x r i r' _ _ hr hr' => by
      obtain ⟨b, rfl⟩ := hr'
      obtain ⟨h₁, h₂⟩ := hr
      dsimp only [foundNext]
      split_ifs
      · exact ⟨fun j hj => by simp at hj; omega, by omega⟩
      · exact ⟨fun j hj => (h₁ j hj).trans (Nat.lt_succ_self i), by omega⟩
      · exact ⟨fun j hj => (h₁ j hj).trans (Nat.lt_succ_self i), by omega⟩)

/-- **The search of a position** among the true answers. -/
noncomputable def nthProc : Proc encBoundPos encQ encB (encOption encNat) :=
  (nthLoop hQ tr htr).map (fun (_, found, _) => found) (snd encBoundPos encFound).fst'

/-- The number with a position among those that satisfy a test, below a bound. -/
@[expose] def nthTrue (N : ℕ) (p : ℕ → Bool) (o : ℕ) : Option ℕ := ((List.range N).filter p)[o]?

/-- The scan returns both the selected index and the length of the filtered prefix. -/
private theorem run_nthLoop {N o : ℕ} (hv : ∀ i < N, oracle (some i) s = (v i, s))
    (hn : (oracle none s).2 = s) : ((nthLoop hQ tr htr).script (N, o)).run oracle s =
      ((nthTrue N (fun i => tr (v i)) o, ((List.range N).filter fun i => tr (v i)).length), s) := by
  rw [nthLoop, run_forRange (g := fun r i => foundNext o r i (tr (v i))) hn (N, o)
    (fun r i _ hi => by
      simp only [nthRound, Proc.ask, Script.run_ask, Script.run_ret, hv i hi]), Nat.sub_zero,
    ← List.range_eq_range']
  have h (n : ℕ) : (List.range n).foldl (fun r i => foundNext o r i (tr (v i))) (none, 0) =
      (nthTrue n (fun i => tr (v i)) o,
        ((List.range n).filter fun i => tr (v i)).length) := by
    induction n with
    | zero => simp [nthTrue]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, foundNext]
      simp only [nthTrue, List.range_succ, List.filter_append]
      rcases hb : tr (v n) with _ | _
      · simp [hb]
      · simp only [↓reduceIte, List.filter_cons, hb, List.filter_nil, List.length_append,
          List.length_singleton]
        refine Prod.ext ?_ rfl
        dsimp only
        rcases lt_trichotomy ((List.range n).filter fun i => tr (v i)).length o with hlt | heq | hgt
        · rw [ite_eq_right (by omega), List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by simp; omega)]
        · rw [ite_eq_left heq, ← heq]
          simp
        · rw [ite_eq_right (by omega), List.getElem?_append_left hgt]
  rw [h]

/-- **The result of a search.** -/
theorem run_nthProc {N o : ℕ} (hv : ∀ i < N, oracle (some i) s = (v i, s))
    (hn : (oracle none s).2 = s) : ((nthProc hQ tr htr).script (N, o)).run oracle s =
      (nthTrue N (fun i => tr (v i)) o, s) := by
  rw [nthProc, script_map, Script.run_bind, run_nthLoop hQ tr htr hv hn]
  rfl

/-- Even with arbitrary answers, a returned candidate lies below the search bound. -/
theorem lt_of_res_nthProc {N o i : ℕ} (h : (nthProc hQ tr htr).Res (N, o) (some i)) :
    i < N := by
  obtain ⟨r, hr, he⟩ := h
  have hb : ∀ j, r.1 = some j → j < N := by
    simpa [nthLoop, Proc.forRange, Proc.loop] using hr.1
  exact hb i he.symm

/-- Both the selection and counting uses of the scan store the same frame. -/
private theorem length_nthLoop_le {N o : ℕ} {z : (nthLoop hQ tr htr).Z} {q : Option ℕ}
    (h : (nthLoop hQ tr htr).Saves (N, o) z q) : (q = none ∨ ∃ i < N, q = some i) ∧
      ((nthLoop hQ tr htr).enc z).length ≤ 14 * (encNat N).length + 20 := by
  obtain ⟨r, i, -, hi, ⟨h₁, h₂⟩, h⟩ := saves_forRange_cases h
  have hi' : i < N := hi
  have hlen := length_encNat_mono hi'.le
  have hr₂ := length_encNat_mono (h₂.trans hi'.le)
  have hr₁ : (encOption encNat r.1).length ≤ (encNat N).length + 1 := by
    rcases hr : r.1 with _ | j
    · simp
    · have := length_encNat_mono ((h₁ j hr).le.trans hi'.le)
      rw [encOption_some, List.length_cons]
      omega
  have hr : (encFound r).length = 2 * (encOption encNat r.1).length + 1 + (encNat r.2).length :=
    length_encPair _
  rcases h with ⟨hq, h⟩ | ⟨z', h', h⟩
  · exact ⟨.inl hq, h.le.trans (by omega)⟩
  · have hz : ((nthRound hQ tr htr).enc z').length = 0 := rfl
    exact ⟨.inr ⟨i, hi', h'⟩, h.le.trans (by omega)⟩

theorem length_nthProc_le {N o : ℕ} {z : (nthProc hQ tr htr).Z} {q : Option ℕ}
    (h : (nthProc hQ tr htr).Saves (N, o) z q) : (q = none ∨ ∃ i < N, q = some i) ∧
      ((nthProc hQ tr htr).enc z).length ≤ 14 * (encNat N).length + 20 :=
  length_nthLoop_le hQ tr htr h

/-- The position of an accepted index in the filtered sequence of natural numbers. -/
@[expose] def trueOrdinal (p : ℕ → Bool) (i : ℕ) : Option ℕ :=
  if p i then some ((List.range i).filter p).length else none

/-- Selection and ordinal recovery agree at every index in the bounded scan. -/
theorem nthTrue_eq_some_iff {p : ℕ → Bool} {N o i : ℕ} :
    nthTrue N p o = some i ↔ i < N ∧ trueOrdinal p i = some o := by
  have selected (hi : i < N) (hp : p i = true) :
      nthTrue N p ((List.range i).filter p).length = some i := by
    have hN : N = i + 1 + (N - (i + 1)) := by omega
    unfold nthTrue
    rw [hN, List.range_add, List.range_succ, List.filter_append, List.filter_append,
      List.append_assoc, List.getElem?_append_right le_rfl]
    simp [hp]
  constructor
  · intro h
    obtain ⟨hi, hp⟩ := List.mem_filter.mp (List.mem_of_getElem? h)
    have hN := List.mem_range.mp hi
    have hsel := selected hN hp
    obtain ⟨_, ho⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨_, hc⟩ := List.getElem?_eq_some_iff.mp hsel
    have he := (List.nodup_range.filter p).getElem_inj_iff.mp (ho.trans hc.symm)
    exact ⟨hN, by simp [trueOrdinal, hp, he]⟩
  · rintro ⟨hi, ho⟩
    unfold trueOrdinal at ho
    split at ho
    · obtain rfl := Option.some.inj ho
      exact selected hi ‹_›
    · contradiction

private noncomputable def prefixCountProc : Proc encNat encQ encB encNat :=
  ((nthLoop hQ tr htr).map (fun (_, _, count) => count) (snd encBoundPos encFound).snd').comap
    (fun n => (n, 0)) (budget_prod (budget_id (.refl _)) (budget_const 0))

private noncomputable def ordinalCheckProc :
    Proc (encPair encNat encNat) encQ encB (encOption encNat) :=
  Proc.ask (fun (i, _) => some i) (fun ((_, count), b) => if tr b then some count else none)
    (budget_comp_linear hQ (fst encNat encNat))
    (budget_ite (budget_comp_linear htr (snd (encPair encNat encNat) encB))
      (budget_optionSome (fst (encPair encNat encNat) encB).snd') (budget_const none))

/-- Count accepted indices below the given index and check that index itself. -/
noncomputable def ordinalProc : Proc encNat encQ encB (encOption encNat) :=
  (prefixCountProc hQ tr htr).seq (ordinalCheckProc hQ tr htr) none

/-- Recover an accepted index's position without changing the state of a restoring oracle. -/
theorem run_ordinalProc {i : ℕ} (hv : ∀ j ≤ i, oracle (some j) s = (v j, s))
    (hn : (oracle none s).2 = s) : ((ordinalProc hQ tr htr).script i).run oracle s =
      (trueOrdinal (fun j => tr (v j)) i, s) := by
  have hc : ((prefixCountProc hQ tr htr).script i).run oracle s =
      (((List.range i).filter fun j => tr (v j)).length, s) := by
    rw [prefixCountProc, script_comap, script_map, Script.run_bind,
      run_nthLoop hQ tr htr (fun j hj => hv j hj.le) hn]
    rfl
  rw [ordinalProc, script_seq, run_seqScript _ _ hc hn]
  rw [ordinalCheckProc, Proc.run_ask, hv i le_rfl]
  rfl

/-- Every suspended ordinal scan has a bounded index and uses a binary-size frame. -/
theorem length_ordinalProc_le {i : ℕ} {z : (ordinalProc hQ tr htr).Z} {q : Option ℕ}
    (h : (ordinalProc hQ tr htr).Saves i z q) :
    (q = none ∨ ∃ j ≤ i, q = some j) ∧
      ((ordinalProc hQ tr htr).enc z).length ≤ 14 * (encNat i).length + 21 := by
  rcases saves_seq h with ⟨z', hz, hlen⟩ | ⟨count, hc, hbound⟩
  · have hs : (nthLoop hQ tr htr).Saves (i, 0) z' q := hz
    obtain ⟨hq, hf⟩ := length_nthLoop_le hQ tr htr hs
    change ((ordinalProc hQ tr htr).enc z).length =
      ((nthLoop hQ tr htr).enc z').length + 1 at hlen
    exact ⟨hq.imp_right (fun ⟨j, hj, he⟩ => ⟨j, hj.le, he⟩), by omega⟩
  · have hc' : count ≤ i := by
      obtain ⟨r, hr, rfl⟩ := hc
      simpa [nthLoop, Proc.forRange, Proc.loop] using hr.2
    have hl := length_encNat_mono hc'
    rcases hbound with ⟨rfl, hf⟩ | ⟨z', hq, hf⟩
    · change ((ordinalProc hQ tr htr).enc z).length = 2 * (encNat count).length + 2 at hf
      exact ⟨.inl rfl, by omega⟩
    · change ((ordinalProc hQ tr htr).enc z).length =
        2 * (encNat count).length + ((ordinalCheckProc hQ tr htr).enc z').length + 3 at hf
      have hq' : q = some i := hq
      have hz : ((ordinalCheckProc hQ tr htr).enc z').length = 0 := rfl
      exact ⟨.inr ⟨i, le_rfl, hq'⟩, by omega⟩

end Turing.MultiTapeTM.Proc
