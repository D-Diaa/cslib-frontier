/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.Data.ZMod.Basic -- shake: keep (for ZMod.natCast_eq_natCast_iff' on main)
import Mathlib.Tactic.Linarith

/-!
# Residue-Class Counting in Integer Intervals

This module provides the elementary interval residue-class counting bound
`card_Ioc_mod_eq_abs_sub_le` shared between the Brun–Titchmarsh prime-in-progression bound and the
twin-prime sieve application.

## Main results

* `Cslib.NumberTheory.SelbergSieve.card_Ioc_mod_eq_abs_sub_le`:
  `|#{n ∈ (M, M + N] | n % d = r % d} - N / d| ≤ 1` for all `d ≥ 1`.
-/

public section

namespace Cslib.NumberTheory.SelbergSieve

open Finset

/-- Remainder bound for counting integers in `(M, M + N]` congruent to `r` modulo `d ≥ 1`. -/
theorem card_Ioc_mod_eq_abs_sub_le (M N r : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  let r₀ := (r + d - (M + 1) % d) % d
  have hr₀ : r₀ < d := Nat.mod_lt _ hd
  have : NeZero d := ⟨hd.ne'⟩
  have hshift (j : ℕ) : (M + 1 + j) % d = r % d ↔ j % d = r₀ := by
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, add_comm, ← eq_sub_iff_add_eq,
      ← ZMod.natCast_add_sub_mod_eq_sub d r (M + 1), ZMod.natCast_eq_natCast_iff', Nat.mod_mod]
  have hcard_eq : ((Ioc M (M + N)).filter (fun n => n % d = r % d)).card =
      ((range N).filter (fun j => j % d = r₀)).card := by
    refine card_nbij' (fun n => n - (M + 1)) (fun j => M + 1 + j) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn_ioc, hn_mod⟩ := mem_filter.mp hn
      obtain ⟨hnM, hnMN⟩ := mem_Ioc.mp hn_ioc
      dsimp only
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), (hshift (n - (M + 1))).mp ?_⟩
      rwa [show M + 1 + (n - (M + 1)) = n by omega]
    · intro j hj
      obtain ⟨hj_lt, hj_mod⟩ := mem_filter.mp hj
      have hjN := mem_range.mp hj_lt
      dsimp only
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, (hshift j).mpr hj_mod⟩
    · intro n hn
      have := (mem_Ioc.mp (mem_filter.mp hn).1).1
      dsimp only
      omega
    · intro j _
      dsimp only
      omega
  have hinj : Function.Injective (fun t => d * t + r₀) := fun _ _ h =>
    mul_left_cancel₀ hd.ne' (Nat.add_right_cancel h)
  have hlo : N / d ≤ ((range N).filter (fun j => j % d = r₀)).card := by
    have himg : (range (N / d)).image (fun t => d * t + r₀) ⊆
        (range N).filter (fun j => j % d = r₀) := by
      intro j hj
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
      have hmul : d * (t + 1) ≤ d * (N / d) := Nat.mul_le_mul_left d (mem_range.mp ht)
      have hdiv : d * (N / d) ≤ N := Nat.mul_div_le N d
      refine mem_filter.mpr ⟨mem_range.mpr (by linarith [mul_add d t 1]), ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀]
    calc N / d = ((range (N / d)).image (fun t => d * t + r₀)).card := by
          rw [card_image_of_injective _ hinj, card_range]
      _ ≤ ((range N).filter (fun j => j % d = r₀)).card := card_le_card himg
  have hhi : ((range N).filter (fun j => j % d = r₀)).card ≤ N / d + 1 := by
    have hsub : (range N).filter (fun j => j % d = r₀) ⊆
        (range (N / d + 1)).image (fun t => d * t + r₀) := by
      intro j hj
      obtain ⟨hjN, hj_mod⟩ := mem_filter.mp hj
      have hlt : j / d < N / d + 1 := (Nat.div_lt_iff_lt_mul hd).mpr <|
        (mem_range.mp hjN).trans (by rw [mul_comm]; exact Nat.lt_mul_div_succ N hd)
      exact mem_image.mpr ⟨j / d, mem_range.mpr hlt, by rw [← hj_mod, Nat.div_add_mod]⟩
    calc ((range N).filter (fun j => j % d = r₀)).card
        ≤ ((range (N / d + 1)).image (fun t => d * t + r₀)).card := card_le_card hsub
      _ ≤ N / d + 1 := card_image_le.trans_eq (card_range _)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo_real : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := (le_div_iff₀ hd_pos).mpr <| by
    exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le N d : (N / d) * d ≤ N)
  have hhi_real : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr <| by
    exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ N hd : N < (N / d + 1) * d)
  have hcard_lo : ((N / d : ℕ) : ℝ) ≤
      (((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℝ) := by
    exact_mod_cast hcard_eq ▸ hlo
  have hcard_hi : (((Ioc M (M + N)).filter (fun n => n % d = r % d)).card : ℝ) ≤
      ((N / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcard_eq ▸ hhi
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Cslib.NumberTheory.SelbergSieve
