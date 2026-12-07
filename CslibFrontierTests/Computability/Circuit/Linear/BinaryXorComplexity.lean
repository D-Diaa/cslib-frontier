/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.BinaryXorComplexity
import Mathlib.Tactic.FinCases

/-!
# Tests for Binary XOR Circuit Complexity and Transposition Duality

Client-level concrete witnesses for
`CslibFrontier.Computability.Circuit.Linear.BinaryXorComplexity`:
exact `1 × 2` complexity via transposition duality, zero-row penalty tightness, and coordinate
projection deduplication.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.BinaryXorComplexity

open Matrix Cslib.Circuits Cslib.Circuits.Linear

/-- Exact `1 × 2` XOR complexity (`1`) by transposition duality and explicit 1-gate witness. -/
example :
    let M : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ _ => 1
    let ch : XorChain 2 1 := XorChain.empty.xor (.input 0) (.input 1)
    ch.ComputesRows M ∧ xorChainComplexity M = 1 ∧ zeroRowPenalty M = 0 ∧
      ∃ c : Circuit (affineSignature (ZMod 2)) 2 1,
        c.FanInAtMost 2 ∧ c.Computes (affineInterpretation (ZMod 2)) (M *ᵥ ·) ∧
        c.multiarySize = 1 ∧ c.size = 1 := by
  intro M ch
  have hcomp : ch.ComputesRows M := fun i _ => ⟨.gate (Fin.last 0), funext fun j => by
    dsimp only [ch]; rw [XorChain.wireVec_xor_last]; fin_cases i; fin_cases j <;> simp [M]⟩
  have hrow : nonzeroRowCount M = 1 :=
    nonzeroRowCount_eq_of_forall_ne_zero fun _ h => one_ne_zero (congrFun h 0)
  have hcol : nonzeroColCount M = 2 :=
    nonzeroColCount_eq_of_forall_ne_zero fun _ h => one_ne_zero (congrFun h 0)
  have hT : xorChainComplexity Mᵀ = 0 := Nat.eq_zero_of_le_zero <|
    xorChainComplexity_le_of_computesRows (c := .empty) fun i _ =>
      ⟨.input 0, funext fun j => by fin_cases i <;> fin_cases j <;> simp [M]⟩
  have hdual := xorChainComplexity_add_nonzeroRowCount_eq_transpose M
  rw [hrow, hcol, hT] at hdual
  have hxc : xorChainComplexity M = 1 := by omega
  have hzp : zeroRowPenalty M = 0 := zeroRowPenalty_eq_zero fun _ h => one_ne_zero (congrFun h 0)
  obtain ⟨c, hfan, hc, hm, hs⟩ := exists_affineCircuit_eq_xorChainComplexity M
  exact ⟨hcomp, hxc, hzp, c, hfan, hc, hm.trans hxc, by omega⟩

/-- Adding a zero row keeps `multiarySize = 1` and raises tight total `size` to `2`, and
dropping coordinate `0` from `x₀ + x₁` needs `0` gates under `XorChain.exists_project_coord`. -/
example :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i _ => if i = 0 then 1 else 0
    xorChainComplexity M = 1 ∧ zeroRowPenalty M = 1 ∧
      (∀ c : Circuit (affineSignature (ZMod 2)) 2 2,
        c.FanInAtMost 2 → c.Computes (affineInterpretation (ZMod 2)) (M *ᵥ ·) →
        1 ≤ c.multiarySize ∧ 2 ≤ c.size) ∧
      (∃ c : Circuit (affineSignature (ZMod 2)) 2 2,
        c.FanInAtMost 2 ∧ c.Computes (affineInterpretation (ZMod 2)) (M *ᵥ ·) ∧
        c.multiarySize = 1 ∧ c.size = 2) ∧
      ∃ c' : XorChain 1 0, ∀ w : Wire 2 1,
        (fun j : Fin 1 => (XorChain.empty.xor (.input 0) (.input 1)).wireVec w
          ((0 : Fin 2).succAbove j)) ≠ 0 →
        ∃ u : Wire 1 0, c'.wireVec u = fun j : Fin 1 =>
          (XorChain.empty.xor (.input 0) (.input 1)).wireVec w ((0 : Fin 2).succAbove j) := by
  classical
  intro M
  have hrow : nonzeroRowCount M = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 => M i ≠ 0) = {0} := by
      ext i; fin_cases i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => rfl, fun _ h => one_ne_zero (congrFun h 0)⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => absurd (funext fun j => by fin_cases j <;> rfl) h, fun h => by cases h⟩
    simp only [nonzeroRowCount, hfilt, Finset.card_singleton]
  have hcol : nonzeroColCount M = 2 :=
    nonzeroColCount_eq_of_forall_ne_zero fun _ h => one_ne_zero (congrFun h 0)
  have hT : xorChainComplexity Mᵀ = 0 := Nat.eq_zero_of_le_zero <|
    xorChainComplexity_le_of_computesRows (c := .empty) fun i _ =>
      ⟨.input 0, funext fun j => by fin_cases i <;> fin_cases j <;> simp [M]⟩
  have hdual := xorChainComplexity_add_nonzeroRowCount_eq_transpose M
  rw [hrow, hcol, hT] at hdual
  have hxc : xorChainComplexity M = 1 := by omega
  have hzp : zeroRowPenalty M = 1 :=
    zeroRowPenalty_eq_one ⟨1, funext fun j => by fin_cases j <;> rfl⟩
  obtain ⟨c, hfan, hc, hm, hs⟩ := exists_affineCircuit_eq_xorChainComplexity M
  obtain ⟨s', c', hs', hcov⟩ := (XorChain.empty.xor (.input 0) (.input 1)).exists_project_coord 0
  have hcard : (Finset.univ.filter fun k : Fin 1 =>
      let π := fun v : Fin 2 → ZMod 2 => fun j : Fin 1 => v ((0 : Fin 2).succAbove j)
      let vk := π ((XorChain.empty.xor (.input 0) (.input 1)).wireVec (.gate k))
      vk ≠ 0 ∧ (∀ j : Fin 1, vk ≠ Pi.single j 1) ∧ ∀ k' : Fin 1, k' < k →
        vk ≠ π ((XorChain.empty.xor (.input 0) (.input 1)).wireVec (.gate k'))).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ h => ?_)
    fin_cases k; refine h.2.1 0 (funext fun j => ?_); fin_cases j
    change (XorChain.empty.xor (.input 0) (.input 1)).wireVec (.gate (Fin.last 0)) 1 = 1
    rw [XorChain.wireVec_xor_last]; simp
  rw [hcard] at hs'; obtain rfl : s' = 0 := Nat.le_zero.mp hs'
  exact ⟨hxc, hzp, fun d hdf hdc => ⟨hxc ▸ xorChainComplexity_le_multiarySize hdf hdc, by
    have := xorChainComplexity_add_zeroRowPenalty_le_size hdf hdc; omega⟩,
    ⟨c, hfan, hc, hm.trans hxc, by omega⟩, ⟨c', hcov⟩⟩

end CslibFrontierTests.Computability.Circuit.Linear.BinaryXorComplexity
