/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Listing
import Mathlib.Tactic.Linarith

/-!
# Clamped rows with increments on a mask

If all increments vanish outside a mask, then the clamped iteration has the outputs of the iteration
at all positions, also outside the mask.

## Main results

* `Cslib.RowCompression.RowFunction.clamped_eq_all`: the outputs agree everywhere.
* `Cslib.RowCompression.abs_clampedIterate_le`: the range of the clamped states.
-/

public section

namespace Cslib.RowCompression

open Finset

variable {ι : Type*} {s : Finset ι} {n K : ℕ → ℕ} {ρ R δ : ℕ → ℝ} {Δ : ℕ → ι → Fin 2 → ℝ}

theorem iterate_default_nonneg {a : State ι} (ha : 0 ≤ a.defaultValue) (j : ℕ) :
    0 ≤ (iterate s n K ρ Δ a j).defaultValue := by
  cases j with
  | zero => exact ha
  | succ j => exact newDefault_nonneg

theorem clampedIterate_default_nonneg {a : State ι} (ha : 0 ≤ a.defaultValue)
    (hR : ∀ j, 0 ≤ R j) (j : ℕ) : 0 ≤ (clampedIterate s n K ρ R Δ a j).defaultValue := by
  cases j with
  | zero => exact ha
  | succ j => exact le_min (hR j) newDefault_nonneg

/-- Outside the mask of the increments the rows are constant. -/
theorem iterate_off {y : ι} (hΔ : ∀ j, Δ j y = 0) (j : ℕ) :
    (iterate s n K ρ Δ ⟨0, 0⟩ j).row y =
      defaultEntry (iterate s n K ρ Δ ⟨0, 0⟩ j).defaultValue := by
  induction j with
  | zero => funext ν; simp [iterate, defaultEntry]
  | succ j ih =>
    refine update_eq_default_of_size_le ?_
    rw [Pi.add_apply, ih, hΔ, add_zero, entrySize_defaultEntry (iterate_default_nonneg le_rfl j)]
    linarith [le_threshold (s := s) (n := n j) (ρ := ρ j)
      (z := (iterate s n K ρ Δ ⟨0, 0⟩ j).defaultValue)
      (w := (iterate s n K ρ Δ ⟨0, 0⟩ j).row + Δ j), threshold_nonneg (s := s) (n := n j)
      (ρ := ρ j) (z := (iterate s n K ρ Δ ⟨0, 0⟩ j).defaultValue)
      (w := (iterate s n K ρ Δ ⟨0, 0⟩ j).row + Δ j)]

/-- Outside the mask of the increments the clamped rows are constant. -/
theorem clampedIterate_off (hR : ∀ j, 0 ≤ R j) {y : ι} (hΔ : ∀ j, Δ j y = 0) (j : ℕ) :
    (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j).row y =
      defaultEntry (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j).defaultValue := by
  induction j with
  | zero => funext ν; simp [clampedIterate, defaultEntry]
  | succ j ih =>
    have hz := clampedIterate_default_nonneg (s := s) (n := n) (K := K) (ρ := ρ) (Δ := Δ)
      (a := ⟨0, 0⟩) le_rfl hR j
    have hy : (advance s (n j) (K j) (ρ j) (Δ j) (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j)).row y =
        defaultEntry (advance s (n j) (K j) (ρ j) (Δ j)
          (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j)).defaultValue := by
      refine update_eq_default_of_size_le ?_
      rw [Pi.add_apply, ih, hΔ, add_zero, entrySize_defaultEntry hz]
      linarith [le_threshold (s := s) (n := n j) (ρ := ρ j)
        (z := (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j).defaultValue)
        (w := (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j).row + Δ j), threshold_nonneg (s := s)
        (n := n j) (ρ := ρ j) (z := (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j).defaultValue)
        (w := (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j).row + Δ j)]
    funext ν
    simp only [clampedIterate, clampState, hy]
    have hz' : 0 ≤ (advance s (n j) (K j) (ρ j) (Δ j)
      (clampedIterate s n K ρ R Δ ⟨0, 0⟩ j)).defaultValue := newDefault_nonneg
    fin_cases ν
    · simp only [defaultEntry]
      exact max_eq_right (le_trans (by linarith [hR j]) (le_min (hR j) hz'))
    · simp [defaultEntry, hR j]

/-- Where the row is the default, a row function vanishes. -/
theorem RowFunction.default_eq_zero {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ Lip : ℝ}
    (h : RowFunction H e g η₀ T R₀ Lip) {z v q : ℝ} (hq : z ≤ q) : H z v q = 0 := by
  have hg : 0 < g := h.flat_pos.trans h.flat_lt
  rcases lt_or_ge q g with hqg | hqg
  · exact h.entry_zero (by linarith [h.margin])
  · exact h.gate_zero hqg

/-- **Clamping does not change the outputs**, at any position: see
`Cslib.RowCompression.RowFunction.clamped_eq`. -/
theorem RowFunction.clamped_eq_all {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ Lip L : ℝ} {m : ℕ}
    (h : RowFunction H e g η₀ T R₀ Lip) (hgL : 3 * g ≤ L) (hTL : T ≤ L)
    (hsat : ∀ x v v' q, (L ≤ v ∧ L ≤ v') ∨ (v ≤ -L ∧ v' ≤ -L) → H x v q = H x v' q)
    (hn : ∀ j, 0 < n j) (hK : ∀ j, 0 < K j) (hδ0 : ∀ j < m, 0 ≤ δ j)
    (hδ : ∀ j < m, ∀ y ∈ s, ∀ ν, |Δ j y ν| ≤ δ j)
    (hR : ∀ j < m, L + ∑ i ∈ Ico (j + 1) m, δ i ≤ R j) (hR0 : ∀ j, 0 ≤ R j)
    (hΔ : ∀ j, ∀ y ∉ s, Δ j y = 0) {k : ℕ} (hk : 0 < k) (y : ι) :
    let b := iterate s n K ρ Δ ⟨0, 0⟩ m
    let c := clampedIterate s n K ρ R Δ ⟨0, 0⟩ m
    H (c.row y 0) (c.row y 1) (firstRank s k c.defaultValue c.row) =
      H (b.row y 0) (b.row y 1) (firstRank s k b.defaultValue b.row) := by
  intro b c
  by_cases hy : y ∈ s
  · exact h.clamped_eq hgL hTL hsat (fun j _ => hn j) (fun j _ => hK j) hδ0 hδ hR hk hy
  · have hb : b.row y = defaultEntry b.defaultValue := iterate_off (fun j => hΔ j y hy) m
    have hc : c.row y = defaultEntry c.defaultValue :=
      clampedIterate_off hR0 (fun j => hΔ j y hy) m
    rw [hb, hc]
    simp only [defaultEntry, ↓reduceIte]
    rw [h.default_eq_zero default_le_firstRank, h.default_eq_zero default_le_firstRank]

/-- The entries of a clamped state are in its range. -/
theorem abs_clampedIterate_le (a : State ι) (j : ℕ) (hR : 0 ≤ R j) (y : ι) (ν : Fin 2) :
    |(clampedIterate s n K ρ R Δ a (j + 1)).row y ν| ≤ R j :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The default of a clamped state is in its range. -/
theorem clampedIterate_default_le (a : State ι) (j : ℕ) :
    (clampedIterate s n K ρ R Δ a (j + 1)).defaultValue ≤ R j := min_le_left _ _

end Cslib.RowCompression
