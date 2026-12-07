/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.UniformLowerBound
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WilliamsSeparation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary

/-!
# Tests for `UnboundedCircuitSpace.UniformLowerBound`

Concrete witnesses exercising `LUniformUnboundedXorSize` and `SpaceUniformUnboundedXorSize`
(including a non-vacuity witness for `∅`), the uniform space simulation, the unconditional
`DSPACE(n)` strict separations, and the explicit diagonal separating language.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Complexity.UnboundedCircuitSpace Turing Turing.MultiTapeTM Filter

/-- Non-vacuity witness: the empty language is decided by an `L`-uniform family of single-gate
unbounded-fan-in `{NOT, AND, OR, XOR}` circuits (an arity-0 `OR` gate per input length), and hence
lies in `SpaceUniformUnboundedXorSize (fun n => Nat.log2 n + 1) (fun _ => 1)` and in `DSPACE`. -/
example :
    let L₀ : Language Bool := {_x | False}
    L₀ ∈ LUniformUnboundedXorSize (fun _ => 1) ∧
    L₀ ∈ SpaceUniformUnboundedXorSize (fun n => Nat.log2 n + 1) (fun _ => 1) ∧
    L₀ ∈ DSPACE encBits (fun n => Nat.sqrt (1 * (Nat.log2 1 + 1)) + Nat.log2 n + 1) := by
  intro L₀
  let C : ∀ n, Circuit Unbounded.extSignature n 1 := fun n =>
    ⟨Program.empty.gate ⟨.ac (.or 0), Fin.elim0⟩, fun _ => .gate 0⟩
  have hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) :=
    (ComputableInLogSpace.id.pair
      ((ComputableInLogSpace.const
          (encMid := encList (Circuit.encGate Unbounded.encExtOp))
          [((.ac (.or 0) : Unbounded.ExtOp), ([] : List ℕ))]).pair
        (ComputableInLogSpace.listSingleton.comp
          (ComputableInLogSpace.unaryToBinary ComputableInLogSpace.id)))).congr fun n => by
      simp only [Unbounded.encExtCircuit, Circuit.encCircuit_apply, Circuit.encCode, C,
        Circuit.code, Program.code, Line.code, List.nil_append, List.ofFn_succ, List.ofFn_zero,
        Wire.toNat_gate, Fin.val_zero, Nat.add_zero, Function.comp_apply]
  have hC : ∀ n, (C n).Computes
      (Unbounded.extInterpretation (modGate 2)) (single (L₀.slice n)) := by
    intro n x
    funext i
    fin_cases i
    have hL : (C n).eval (Unbounded.extInterpretation (modGate 2)) x 0 = false := by
      change (Program.empty.gate (σ := Unbounded.extSignature) ⟨.ac (.or 0), Fin.elim0⟩).eval
          (Unbounded.extInterpretation (modGate 2)) x (Fin.last 0) = false
      rw [Program.eval_gate_last]
      simp [Line.eval, Unbounded.extInterpretation, Unbounded.interpretation]
    have hR : single (L₀.slice n) x 0 = false := by
      simp only [L₀, single, Language.slice, decide_eq_false_iff_not]
      exact fun h => h
    exact hL.trans hR.symm
  have hmem : L₀ ∈ LUniformUnboundedXorSize (fun _ => 1) :=
    ⟨C, hgen, hC, Eventually.of_forall fun _ => le_rfl⟩
  exact ⟨hmem, LUniformUnboundedXorSize_subset_SpaceUniformUnboundedXorSize _ hmem,
    LUniformUnboundedXorSize_subset_DSPACE _ hmem⟩

/-- Unconditional `L`-uniform `DSPACE(n)` strict separations at both `n² / (⌊log₂ n⌋ + 1)²` and
`⌊n ^ (2 - 1 / 2)⌋₊` gates. -/
example :
    LUniformUnboundedXorSize (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits (fun n => n) ∧
    LUniformUnboundedXorSize (fun n => ⌊(n : ℝ) ^ (2 - (1 / 2 : ℝ))⌋₊) ⊂
      DSPACE encBits (fun n => n) :=
  ⟨LUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id,
    LUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id (by norm_num)⟩

/-- Explicit diagonal witness separating `DSPACE(n)` from both `L`-uniform circuits of size
`n² / (⌊log₂ n⌋ + 1)²` and `O(1)`-space-uniform circuits of size `⌊n ^ (2 - 1 / 2)⌋₊`. -/
example :
    {x | spaceDiagonal (fun n => 4 * n) x = true} ∈ DSPACE encBits (fun n => n) ∧
    {x | spaceDiagonal (fun n => 4 * n) x = true} ∉
      LUniformUnboundedXorSize (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) ∧
    {x | spaceDiagonal (fun n => 4 * n) x = true} ∉
      SpaceUniformUnboundedXorSize (fun _ => 1) (fun n => ⌊(n : ℝ) ^ (2 - (1 / 2 : ℝ))⌋₊) :=
  ⟨setOf_spaceDiagonal_id_mem_DSPACE,
    setOf_spaceDiagonal_id_notMem_LUniformUnboundedXorSize_sq_div_log2_sq,
    setOf_spaceDiagonal_id_notMem_SpaceUniformUnboundedXorSize_rpow_sub
      (fun c => (eventually_ge_atTop (2 * c)).mono fun _ h => by omega) (by norm_num)⟩

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace
