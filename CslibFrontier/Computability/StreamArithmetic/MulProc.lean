/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.Automata
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Multiplication
import Mathlib.Tactic.Ring

/-!
# Digits of a product as a procedure

The digits of the product of two streams are computed band by band, as in
`Cslib.SignedDigitStream.mulApprox`. A pair of places of band `k` is given by its smaller place `m`,
by the distance `e` of its sum to the last diagonal, and by a side. So all that a saved frame holds
is short compared to the distance of the larger place to the place of the result.
-/

public section

namespace Cslib.StreamArithmetic

open Cslib.SignedDigitStream Finset

/-! ### The pairs of a band -/

/-- The larger place of a pair with the smaller place `m`. -/
@[expose] def otherPlace (s k m e : ℕ) : ℕ := s + bandMargin k - e - m

/-- The data of a pair of places. -/
@[expose] def ValidPair (s k m e : ℕ) (side : Bool) : Prop :=
  e + m ≤ s + bandMargin k ∧ if side then m < otherPlace s k m e else m ≤ otherPlace s k m e

instance (s k m e : ℕ) (side : Bool) : Decidable (ValidPair s k m e side) := by
  unfold ValidPair; infer_instance

/-- The pair of places. -/
@[expose] def placePair (s k m e : ℕ) (side : Bool) : ℕ × ℕ :=
  if side then (otherPlace s k m e, m) else (m, otherPlace s k m e)

/-- The terms of a band. -/
@[expose] def pairTerm (x y : ℕ → ℤ) (s k m e : ℕ) (side : Bool) : ℤ :=
  if ValidPair s k m e side then
    x (placePair s k m e side).1 * y (placePair s k m e side).2 * 2 ^ e else 0

theorem sum_pairTerm (x y : ℕ → ℤ) (s k : ℕ) :
    ∑ m ∈ Ico (bandStart k) (bandEnd k), ∑ e ∈ range (bandMargin k + 4), ∑ side : Bool,
      pairTerm x y s k m e side = bandWindowSum x y s 4 k := by
  let S : Finset ((ℕ × ℕ) × Bool) := ((Ico (bandStart k) (bandEnd k) ×ˢ range (bandMargin k + 4)) ×ˢ
    univ).filter fun q => ValidPair s k q.1.1 q.1.2 q.2
  have hmem (m e : ℕ) (side : Bool) : ((m, e), side) ∈ S ↔ (bandStart k ≤ m ∧ m < bandEnd k) ∧
      e < bandMargin k + 4 ∧ ValidPair s k m e side := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_univ, and_true, and_assoc]
  have hmem' (i j : ℕ) : (i, j) ∈ bandWindowPairs s 4 k ↔
      (bandStart k ≤ min i j ∧ min i j < bandEnd k ∧ i + j ≤ s + bandMargin k) ∧ s < i + j + 4 := by
    simp only [bandWindowPairs, bandPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hS : ∑ m ∈ Ico (bandStart k) (bandEnd k), ∑ e ∈ range (bandMargin k + 4), ∑ side : Bool,
      pairTerm x y s k m e side = ∑ q ∈ S, x (placePair s k q.1.1 q.1.2 q.2).1 *
        y (placePair s k q.1.1 q.1.2 q.2).2 * 2 ^ q.1.2 := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    rfl
  rw [hS, bandWindowSum]
  refine Finset.sum_bij' (fun q _ => placePair s k q.1.1 q.1.2 q.2)
    (fun p _ => ((min p.1 p.2, s + bandMargin k - (p.1 + p.2)), decide (p.2 < p.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨m, e⟩, side⟩ h
    rw [hmem] at h
    cases side <;>
      simp only [ValidPair, otherPlace, placePair, Bool.false_eq_true, ↓reduceIte, hmem'] at h ⊢ <;>
      omega
  · rintro ⟨i, j⟩ h
    rw [hmem'] at h
    rw [hmem]
    by_cases hij : j < i
    · simp only [hij, decide_true, ValidPair, otherPlace, ↓reduceIte]; omega
    · simp only [hij, decide_false, ValidPair, otherPlace, Bool.false_eq_true, ↓reduceIte]; omega
  · rintro ⟨⟨m, e⟩, side⟩ h
    rw [hmem] at h
    cases side <;>
      simp only [ValidPair, otherPlace, placePair, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
        decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢ <;> omega
  · rintro ⟨i, j⟩ h
    rw [hmem'] at h
    by_cases hij : j < i
    · simp only [hij, decide_true, placePair, otherPlace, ↓reduceIte, Prod.mk.injEq]; omega
    · simp only [hij, decide_false, placePair, otherPlace, Bool.false_eq_true, ↓reduceIte,
        Prod.mk.injEq]; omega
  · rintro ⟨⟨m, e⟩, side⟩ h
    rw [hmem] at h
    congr 2
    cases side <;>
      simp only [ValidPair, otherPlace, placePair, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

end Cslib.StreamArithmetic
