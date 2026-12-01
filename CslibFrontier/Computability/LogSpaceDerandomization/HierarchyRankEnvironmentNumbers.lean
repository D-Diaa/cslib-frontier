/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentChannels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The conditional walk of the rank environment as a sum over numbers

The steps of a walk on environments and the wraps in the box `affineWrapBox 4` are a finite
alphabet, so the words of a given length are numbered by the digits of numbers. The conditional
walk becomes a sum over numbers, with a test, divided by the number of words of steps. For three
roles there are `2 ^ 8` steps, so the division is a shift.

## Main definitions

* `Matrix.HierarchyParams.H4RankEnvironment.Letter`: a step and a wrap vector in the box.
* `Matrix.HierarchyParams.H4RankEnvironment.wordOfNat`: the word of a number.
* `Matrix.HierarchyParams.H4RankEnvironment.PairFits`: the test of a word for a pair of identifiers.
* `Matrix.HierarchyParams.H4RankEnvironment.pairMove`: the environment moved by a word.

## Main results

* `Matrix.HierarchyParams.H4RankEnvironment.ofFn_wordEquiv`: the words are in bijection with the
  numbers.
* `Matrix.HierarchyParams.H4RankEnvironment.conditionalWalk_graph_eq_sum`: the walk as a sum over
  numbers.
* `Matrix.HierarchyParams.H4RankEnvironment.conditionalWalk_graph_eq_sum_shift`: for three roles,
  the sum is divided by a power of two.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability RotationMap Matrix Matrix.HierarchyParams
open scoped BigOperators

variable {P J : ℕ} {V : Type*}

/-! ### Words as numbers -/

/-- A letter of a word: a step and a wrap vector in the box. -/
abbrev Letter (J : ℕ) : Type := Step J × affineWrapBox 4

/-- The step with a wrap that is meant by a letter. -/
@[expose] def Letter.wrapped : Letter J → WrappedStep J
  | (e, z) => (e, z.val)

variable (J) in
/-- The number of letters. -/
@[expose] def letterCount : ℕ := 4 * (J + 1) * 4 ^ 2 * 7 ^ 4

theorem card_letter : Fintype.card (Letter J) = letterCount J := by
  rw [Fintype.card_prod, card_componentLazyStep, Fintype.card_coe, card_affineWrapBox, letterCount]

theorem letterCount_pos : 0 < letterCount J := by unfold letterCount; positivity

variable (J) in
/-- The letter of a digit. -/
@[expose] noncomputable def letterOfNat (d : ℕ) : Letter J :=
  (Fintype.equivFinOfCardEq card_letter).symm ⟨d % letterCount J, Nat.mod_lt _ letterCount_pos⟩

variable (J) in
/-- The word of length `n` of a number: the letters of its digits, the lowest one first. -/
@[expose] noncomputable def wordOfNat : ℕ → ℕ → List (Letter J)
  | 0, _ => []
  | n + 1, N => letterOfNat J N :: wordOfNat n (N / letterCount J)

theorem length_wordOfNat (n N : ℕ) : (wordOfNat J n N).length = n := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih => rw [wordOfNat, List.length_cons, ih]

theorem wordOfNat_eq_ofFn (n N : ℕ) :
    wordOfNat J n N = List.ofFn fun i : Fin n ↦ letterOfNat J (N / letterCount J ^ i.val) := by
  induction n generalizing N with
  | zero => simp [wordOfNat]
  | succ n ih =>
    rw [wordOfNat, ih, List.ofFn_succ]
    simp [Nat.div_div_eq_div_mul, pow_succ']

variable (J) in
/-- **The words of length `n` are numbered**, by the numbers with `n` digits. -/
@[expose] noncomputable def wordEquiv (n : ℕ) : Fin (letterCount J ^ n) ≃ (Fin n → Letter J) :=
  finFunctionFinEquiv.symm.trans
    (Equiv.arrowCongr (Equiv.refl _) (Fintype.equivFinOfCardEq card_letter).symm)

/-- **The word of a number**: `wordOfNat` is the bijection `wordEquiv`. -/
theorem ofFn_wordEquiv (n : ℕ) (N : Fin (letterCount J ^ n)) :
    List.ofFn (wordEquiv J n N) = wordOfNat J n N := by
  rw [wordOfNat_eq_ofFn]
  rfl

/-- A sum over words is a sum over numbers. -/
theorem sum_wordOfNat {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List (Letter J) → M) :
    ∑ N ∈ range (letterCount J ^ n), f (wordOfNat J n N) =
      ∑ u : Fin n → Letter J, f (List.ofFn u) := by
  rw [Finset.sum_range]
  simp only [← ofFn_wordEquiv]
  exact (wordEquiv J n).sum_comp fun u ↦ f (List.ofFn u)

/-! ### The test and the move of a pair -/

/-- The test of a word for the identifiers `a` of the source and `b` of the terminal. -/
@[expose] def PairFits (s t : Fin J) (Ls Lt : ℕ) (a b : ZMod P) (l : List (WrappedStep J))
    (σ : Environment P J) : Prop :=
  ChannelFits Ls s a l (σ s) ∧ ChannelFits Lt t b l (σ t) ∧
    ∀ j, j ≠ s → j ≠ t → ChannelFits P j 0 l (σ j)

/-- The environment moved by a word. -/
@[expose] def pairMove (s t : Fin J) (Ls Lt : ℕ) (l : List (WrappedStep J))
    (σ : Environment P J) : Environment P J :=
  fun j ↦ channelWord (if j = s then Ls else if j = t then Lt else P) j l (σ j)

/-! ### The walk -/

private theorem sum_wraps {M : Type*} [AddCommMonoid M] (n : ℕ) (f : (Fin n → Fin 4 → ℤ) → M) :
    ∑ e ∈ wraps n, f e = ∑ e : Fin n → affineWrapBox 4, f fun i ↦ (e i).val :=
  (Finset.sum_bij (fun (e : Fin n → affineWrapBox 4) _ ↦ fun i ↦ (e i).val)
    (fun e _ ↦ Fintype.mem_piFinset.2 fun i ↦ (e i).property)
    (fun _ _ _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i))
    (fun e he ↦ ⟨fun i ↦ ⟨e i, Fintype.mem_piFinset.1 he i⟩, mem_univ _, rfl⟩)
    fun _ _ ↦ rfl).symm

private theorem expect_sum_wraps (n : ℕ) (f : List (WrappedStep J) → ℝ) :
    𝔼 w : Fin n → Step J, ∑ e ∈ wraps n, f (wrappedWord w e) =
      (∑ N ∈ range (letterCount J ^ n), f ((wordOfNat J n N).map Letter.wrapped)) /
        (4 * (J + 1) * 4 ^ 2) ^ n := by
  rw [sum_wordOfNat n fun l ↦ f (l.map Letter.wrapped), Fintype.expect_eq_sum_div_card]
  congr 1
  · simp only [sum_wraps]
    rw [← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Step J)
      fun _ ↦ affineWrapBox 4).sum_comp]
    refine Fintype.sum_congr _ _ fun u ↦ congrArg f ?_
    simp [wrappedWord, Letter.wrapped, List.map_ofFn, Function.comp_def]
  · rw [Fintype.card_fun, card_componentLazyStep, Fintype.card_fin]
    push_cast
    norm_num

open Classical in
/-- **The conditional walk as a sum over numbers.** The number `N` is the word of steps and wraps;
the test splits by channels. -/
theorem conditionalWalk_graph_eq_sum [Fact P.Prime] (s t : Fin J) (hst : s ≠ t) (Ls Lt : ℕ)
    [NeZero Ls] [NeZero Lt] (hs : Ls ≤ P) (ht : Lt ≤ P) (a b : V → ZMod P) (n : V → V → ℕ)
    (F : Environment P J → V → V → ℝ) (σ : Environment P J) (x z : V) :
    conditionalWalk (X s Ls a) (Y t Lt b) (graph s t hst Ls Lt hs ht a b) n F σ x z =
      if X s Ls a σ x ∧ Y t Lt b σ z then
        (∑ N ∈ range (letterCount J ^ (2 * n x z)),
          let l := (wordOfNat J (2 * n x z) N).map Letter.wrapped
          if PairFits s t Ls Lt (a x) (b z) l σ then F (pairMove s t Ls Lt l σ) x z else 0) /
            (4 * (J + 1) * 4 ^ 2) ^ (2 * n x z)
      else 0 := by
  rw [conditionalWalk_graph]
  congr 1
  rw [← expect_sum_wraps (2 * n x z) fun l ↦
    if PairFits s t Ls Lt (a x) (b z) l σ then F (pairMove s t Ls Lt l σ) x z else 0]
  refine expect_congr rfl fun w _ ↦ sum_congr rfl fun e _ ↦ ?_
  refine ite_congr (propext (wordFits_pair_iff hst Ls Lt (a x) (b z) w e σ)) (fun _ ↦ ?_)
    fun _ ↦ rfl
  rw [show wordMove (pairSide (P := P) s t Ls Lt) w e σ =
    pairMove s t Ls Lt (wrappedWord w e) σ from funext fun j ↦ wordMove_apply _ w e σ j]

open Classical in
/-- **The conditional walk for three roles**, with a division by a power of two. -/
theorem conditionalWalk_graph_eq_sum_shift [Fact P.Prime] (s t : Fin 3) (hst : s ≠ t)
    (Ls Lt : ℕ) [NeZero Ls] [NeZero Lt] (hs : Ls ≤ P) (ht : Lt ≤ P) (a b : V → ZMod P)
    (n : V → V → ℕ) (F : Environment P 3 → V → V → ℝ) (σ : Environment P 3) (x z : V) :
    conditionalWalk (X s Ls a) (Y t Lt b) (graph s t hst Ls Lt hs ht a b) n F σ x z =
      if X s Ls a σ x ∧ Y t Lt b σ z then
        (∑ N ∈ range (614656 ^ (2 * n x z)),
          let l := (wordOfNat 3 (2 * n x z) N).map Letter.wrapped
          if PairFits s t Ls Lt (a x) (b z) l σ then F (pairMove s t Ls Lt l σ) x z else 0) /
            2 ^ (16 * n x z)
      else 0 := by
  rw [conditionalWalk_graph_eq_sum, show letterCount 3 = 614656 from rfl,
    show (4 * (((3 : ℕ) : ℝ) + 1) * 4 ^ 2) ^ (2 * n x z) = 2 ^ (16 * n x z) by
      rw [show (4 * (((3 : ℕ) : ℝ) + 1) * 4 ^ 2) = 2 ^ 8 by norm_num, ← pow_mul]; ring]

end Matrix.HierarchyParams.H4RankEnvironment
