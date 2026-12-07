/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Non-Hardness of `GapMCSP` under Restricted `AC⁰` Oracle Reductions

This module proves unconditional non-hardness results for `GapMCSP` (approximating minimum circuit
size) under restricted constant-depth oracle circuits (`AC⁰` Turing reductions): `PARITY` cannot be
computed by constant-query adaptive `AC⁰` oracle circuits—nor by sub-cube-root-query
(`q(n) ^ 3 ≤ n`) non-adaptive `AC⁰` oracle circuits—that succeed relative to every valid oracle for
`GapMCSP[s₁, s₂]` when the additive gap `s₂ m - s₁ m` is `Ω(2 ^ m / poly(m))` (e.g.,
`GapMCSP[s₁, 2 ^ m / (5 * m)]` with `s₁ m ≤ 2 ^ m / (10 * m)`).

## Attribution and Source-to-Lean Scope

All asymptotic `GapMCSP` theorems in this module are **original variants after
`[AllenderIlangoVafa2021]`**, proved via
Håstad's switching lemma `[Hastad1986]`. Key differences and modeling conventions relative to
`[AllenderIlangoVafa2021]`:

* **Circuit and oracle model**: non-uniform families `C n : Circuit Unbounded.extSignature n 1`
  evaluated under `Unbounded.extInterpretation O.slice`, where `.ac op` gates are standard `AC⁰`
  gates (`NOT`, unbounded `AND`, unbounded `OR`) and `.gate m` gates are oracle gates of arity `m`.
* **Query count and adaptivity**: query count is the **total number of oracle gates** in the
  circuit program (`(C n).program.cost oracleGateWeight`), bounded by `O(1)` for adaptive
  reductions and by `q(n)` with `q(n) ^ 3 ≤ n` for non-adaptive reductions
  (`(C n).depthWith oracleGateWeight ≤ 1`). The non-adaptive `q(n) ^ 3 ≤ n` theorem is an original
  variant with no cited counterpart in `[AllenderIlangoVafa2021]`.
* **Promise problem and gap**: threshold-pair `GapMCSP[s₁, s₂]` (`GapMCSP.yesSet s₁`,
  `GapMCSP.noSet s₂` using De Morgan gate-count complexity) with an additive gap
  `s₂ m - s₁ m ≥ 2 ^ m / (m + 1) ^ a` (and the Shannon-regime instantiation
  `s₁ m ≤ 2 ^ m / (10 * m)`, `s₂ m = 2 ^ m / (5 * m)`), rather than the paper's superlinear
  approximation formulation.
* **Oracle-generic small-arity collapse**:
  `not_exists_adaptive_constQuery_smallArity_AC0_parity_to_oracle` is an original Håstad-based
  collapse holding for *every* oracle language `O : Language Bool` when all query arities satisfy
  `M ^ 2 ≤ n`; it does not depend on `MCSP`.

## Proof overview

1. **Oracle hardwiring**: replacing every oracle gate of a program
   `p : Program Unbounded.extSignature n g` by a fixed constant bit `a k` yields a plain
   oracle-free `Unbounded.signature` program of the exact same size `g` and no greater gate depth.
2. **Decision-tree constancy under random restrictions
   (`Cslib.MCSP.card_free_mul_card_filter_not_const_le`)**: by an exact natural-number induction
   on tree depth, for any decision tree `t` and partial assignment `ρ₀`, the fraction of
   extensions `ρ ∈ ρ₀.extensions ℓ` on which `t ∘ ρ.fill` is non-constant is at most
   `t.depth * ℓ / #ρ₀.free`. Applying Markov's inequality simultaneously across all queries yields
   a single extension `ρ` bounding the number of non-constant output wires of every query.
3. **Lipschitz bound and pigeonhole-threshold oracle
   (`Cslib.MCSP.exists_threshold_oracle_const_on_queries`)**: because De Morgan circuit complexity
   changes by at most `2 * m + 3` per truth-table bit (`Boolean.complexity_update_le`), a query
   whose `2 ^ m` outputs vary in at most `r` coordinates spans a complexity interval of width at
   most `r * (2 * m + 3)`. Whenever the sum of these interval widths across all queries at arity
   `2 ^ m` is at most `s₂ m - s₁ m`, the pigeonhole principle selects a single threshold
   `τ m ∈ [s₁ m, s₂ m]` missing every interval. The valid oracle `O_τ := GapMCSP.yesSet τ` is
   then simultaneously constant on every query over the entire subcube `ρ`.
4. **Collapse to oracle-free `AC⁰` and Håstad contradiction**:
   * **Adaptive `q`-query circuits**: hardwiring all `2 ^ q` oracle-answer transcripts and
     switching all `2 ^ q` programs simultaneously via
     `Unbounded.two_pow_mul_card_filter_exists_not_shallow_le` collapses the realized transcript
     under `O_τ` into an `s`-shallow function computing restricted `parity n` on `ℓ = s` free bits,
     contradicting `not_shallow_parity`.
   * **Non-adaptive `q`-query circuits** (`C.depthWith oracleGateWeight ≤ 1`): switching the single
     oracle-free bottom subcircuit once avoids the `2 ^ q` factor completely; under `O_τ`, all `q`
     oracle gates collapse to constants on `ℓ = s * (16 * s + 1) ^ (d + 2)` free bits, yielding an
     oracle-free `AC⁰` circuit of size `C.size + 3` and depth `d + 2` computing `parity ℓ`,
     contradicting `Unbounded.two_pow_le_size_of_computes_parity`.

## Main definitions

* `Cslib.MCSP.oracleGateWeight`, `Cslib.MCSP.oracleQueryArity`: oracle-gate count weight and query
  arity in `Unbounded.extSignature`.
* `Cslib.MCSP.ValidGapMCSPOracle`: a language solving the promise problem `GapMCSP[s₁, s₂]`
  (characterized via `PromiseProblem.SolvedBy` in `Cslib.MCSP.validGapMCSPOracle_iff_solvedBy`).

## Main results

* `Cslib.MCSP.card_free_mul_card_filter_not_const_le`: exact counting bound on non-constant
  extensions of a decision tree.
* `Cslib.MCSP.exists_threshold_oracle_const_on_queries`: pigeonhole-threshold valid `GapMCSP`
  oracle making a family of bounded-variation truth-table queries simultaneously constant.
* `Cslib.MCSP.exists_validGapMCSPOracle_not_computes_parity_adaptive`,
  `Cslib.MCSP.exists_validGapMCSPOracle_not_computes_parity_nonAdaptive`: finite non-hardness
  bounds for adaptive and non-adaptive `q`-query `AC⁰` oracle circuits.
* `Cslib.MCSP.not_exists_adaptive_constQuery_quasipoly_AC0_parity_to_gapMCSP`,
  `Cslib.MCSP.not_exists_adaptive_constQuery_AC0_parity_to_gapMCSP_shannon`: original variants
  after `[AllenderIlangoVafa2021]` giving unconditional non-hardness of `GapMCSP` (with additive
  gap `Ω(2 ^ m / poly(m))`) under `O(1)`-oracle-gate adaptive quasipolynomial/polynomial `AC⁰`
  oracle circuits.
* `Cslib.MCSP.not_exists_nonAdaptive_cubeRootQuery_AC0_parity_to_gapMCSP`: original non-adaptive
  variant giving unconditional non-hardness of `GapMCSP` (with additive gap `Ω(2 ^ m / poly(m))`)
  under non-adaptive `AC⁰` oracle circuits with `q(n) ^ 3 ≤ n` oracle gates.
* `Cslib.MCSP.not_exists_adaptive_constQuery_smallArity_AC0_parity_to_oracle`: oracle-generic
  small-arity collapse showing no constant-query adaptive quasipolynomial `AC⁰` oracle circuit
  family with query arities `M ^ 2 ≤ n` computes `parity` relative to any oracle `O`.

## References

* [E. Allender, R. Ilango, N. Vafa, *The Non-Hardness of Approximating Circuit Size*]
  [AllenderIlangoVafa2021]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
-/

public section

namespace Cslib.MCSP

open Finset Filter Cslib Cslib.BitString Cslib.DecisionTree Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### Section 1: `AC⁰` Oracle Circuits and Hardwiring -/

/-- Weight `1` on oracle gates and `0` on `AC⁰` gates, so `Program.cost oracleGateWeight` counts
oracle gates and `Circuit.depthWith oracleGateWeight` measures adaptivity. -/
@[expose] def oracleGateWeight : Unbounded.ExtOp → ℕ
  | .ac _ => 0
  | .gate _ => 1

/-- Arity of an oracle gate, and `0` for an `AC⁰` gate. -/
@[expose] def oracleQueryArity : Unbounded.ExtOp → ℕ
  | .ac _ => 0
  | .gate m => m

@[simp] theorem oracleGateWeight_ac (op : Unbounded.Op) :
    oracleGateWeight (.ac op) = 0 := rfl

@[simp] theorem oracleGateWeight_gate (m : ℕ) :
    oracleGateWeight (.gate m) = 1 := rfl

@[simp] theorem oracleQueryArity_ac (op : Unbounded.Op) :
    oracleQueryArity (.ac op) = 0 := rfl

@[simp] theorem oracleQueryArity_gate (m : ℕ) :
    oracleQueryArity (.gate m) = m := rfl

/-- The number of oracle gates in a program equals its cost under `oracleGateWeight`. -/
theorem cost_oracleGateWeight_eq_card {n g : ℕ} (p : Program Unbounded.extSignature n g) :
    p.cost oracleGateWeight = #{k : Fin g | oracleGateWeight (p.lines k).op = 1} := by
  rw [p.cost_eq_sum, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  cases (p.lines k).op <;> simp [oracleGateWeight]

/-- A language `O` is a valid oracle for `GapMCSP[s₁, s₂]` when it accepts every yes-instance of
`GapMCSP.yesSet s₁` and rejects every no-instance of `GapMCSP.noSet s₂`. -/
@[expose] def ValidGapMCSPOracle (s₁ s₂ : ℕ → ℕ) (O : Language Bool) : Prop :=
  GapMCSP.yesSet s₁ ≤ O ∧ Disjoint O (GapMCSP.noSet s₂)

/-- Any threshold function `τ` pointwise between `s₁` and `s₂` defines a valid `GapMCSP[s₁, s₂]`
oracle `GapMCSP.yesSet τ`. -/
theorem validGapMCSPOracle_yesSet {s₁ s₂ τ : ℕ → ℕ}
    (h₁ : ∀ m, s₁ m ≤ τ m) (h₂ : ∀ m, τ m ≤ s₂ m) :
    ValidGapMCSPOracle s₁ s₂ (GapMCSP.yesSet τ) :=
  ⟨GapMCSP.yesSet_mono h₁, GapMCSP.disjoint_yesSet_noSet h₂⟩

open scoped Classical in
/-- `ValidGapMCSPOracle s₁ s₂ O` holds if and only if the indicator of `O` solves the canonical
promise problem `GapMCSP s₁ s₂ h`. -/
theorem validGapMCSPOracle_iff_solvedBy {s₁ s₂ : ℕ → ℕ} (h : ∀ m, s₁ m ≤ s₂ m)
    (O : Language Bool) :
    ValidGapMCSPOracle s₁ s₂ O ↔ (GapMCSP s₁ s₂ h).SolvedBy (fun w => decide (w ∈ O)) := by
  simp only [ValidGapMCSPOracle, Complexity.PromiseProblem.SolvedBy, GapMCSP.yes_eq, GapMCSP.no_eq,
    decide_eq_true_eq, decide_eq_false_iff_not]
  exact and_congr Iff.rfl Set.disjoint_right

/-- Replace an oracle gate line by a nullary constant gate `b`, keeping `AC⁰` lines unchanged. -/
private def hardwireLine {n g : ℕ} (b : Bool) :
    Line Unbounded.extSignature n g → Line Unbounded.signature n g
  | ⟨.ac op, wires⟩ => ⟨op, wires⟩
  | ⟨.gate _, _⟩ => if b then ⟨.and 0, Fin.elim0⟩ else ⟨.or 0, Fin.elim0⟩

/-- Replace every oracle gate `k` in `p` by the constant `a k`, yielding an oracle-free
`Unbounded.signature` program of the same size. -/
private def hardwireProgram {n : ℕ} :
    {g : ℕ} → Program Unbounded.extSignature n g → (Fin g → Bool) →
      Program Unbounded.signature n g
  | 0, .empty, _ => .empty
  | g + 1, .gate p line, a =>
      (hardwireProgram p (fun k => a k.castSucc)).gate (hardwireLine (a (Fin.last g)) line)

private theorem hardwireLine_mapWires_castSucc {n g : ℕ} (b : Bool)
    (line : Line Unbounded.extSignature n g) :
    hardwireLine b (line.mapWires Wire.Renaming.castSucc) =
      (hardwireLine b line).mapWires Wire.Renaming.castSucc := by
  rcases line with ⟨op, wires⟩
  cases op with
  | ac op =>
    simp only [hardwireLine, Line.mapWires]
  | gate m =>
    cases b <;>
    · simp only [hardwireLine, Line.mapWires, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext a
      exact a.elim0

private theorem lines_hardwireProgram {n g : ℕ} (p : Program Unbounded.extSignature n g)
    (a : Fin g → Bool) (k : Fin g) :
    (hardwireProgram p a).lines k = hardwireLine (a k) (p.lines k) := by
  induction p with
  | empty => exact k.elim0
  | @gate g p line ih =>
    induction k using Fin.lastCases with
    | last =>
      simp only [hardwireProgram, Program.lines_gate_last, hardwireLine_mapWires_castSucc]
    | cast k =>
      simp only [hardwireProgram, Program.lines_gate_castSucc, ih (fun j => a j.castSucc) k,
        hardwireLine_mapWires_castSucc]

private theorem wireDepths_hardwireProgram_le {n g : ℕ} (p : Program Unbounded.extSignature n g)
    (a : Fin g → Bool) (w : Wire n g) :
    (hardwireProgram p a).wireDepths w ≤ p.wireDepths w := by
  refine p.wire_induction (P := fun w => (hardwireProgram p a).wireDepths w ≤ p.wireDepths w)
    (fun _ => le_rfl) (fun j ih => ?_) w
  simp only [Program.wireDepths_gateWire]
  rw [Program.depths_eq_depth_lines, Program.depths_eq_depth_lines, lines_hardwireProgram,
    ← Line.depthWith_one, ← Line.depthWith_one, Line.depthWith_eq_sup, Line.depthWith_eq_sup]
  generalize p.lines j = l at ih ⊢
  rcases l with ⟨op, wires⟩
  cases op with
  | ac op =>
    simp only [hardwireLine, Pi.one_apply]
    refine Nat.add_le_add_right (Finset.sup_le fun s _ => ?_) 1
    exact (ih s).trans (Finset.le_sup (f := fun s => p.wireDepths (wires s)) (mem_univ s))
  | gate m =>
    cases a j <;> simp [hardwireLine]

private theorem eval_hardwireLine_gate {n g : ℕ} (b : Bool) (m : ℕ)
    (wires : Fin m → Wire n g) (v : Wire n g → Bool) :
    Unbounded.interpretation (hardwireLine b ⟨.gate m, wires⟩).op
      (fun s => v ((hardwireLine b ⟨.gate m, wires⟩).wires s)) = b := by
  cases b <;> simp [hardwireLine, Unbounded.interpretation]

private theorem eval_hardwireProgram_of_gate {n g : ℕ} (p : Program Unbounded.extSignature n g)
    (a : Fin g → Bool) (x : BitString n) {k : Fin g} {m : ℕ}
    (hk : (p.lines k).op = .gate m) :
    (hardwireProgram p a).eval Unbounded.interpretation x k = a k := by
  change (hardwireProgram p a).trace Unbounded.interpretation x (.gate k) = a k
  rw [Program.trace_gate, lines_hardwireProgram]
  generalize p.lines k = l at hk ⊢
  rcases l with ⟨op, wires⟩
  simp only at hk
  subst hk
  exact eval_hardwireLine_gate (a k) m wires _

private theorem eval_line_hardwire_ac {n g : ℕ} (b : Bool) (op : Unbounded.Op)
    (wires : Fin op.arity → Wire n g) (v₁ v₂ : Wire n g → Bool) (O : Language Bool)
    (h : ∀ s, v₁ (wires s) = v₂ (wires s)) :
    Unbounded.interpretation (hardwireLine b ⟨.ac op, wires⟩).op
        (fun s => v₁ ((hardwireLine b ⟨.ac op, wires⟩).wires s)) =
      Unbounded.extInterpretation O.slice (Line.op ⟨.ac op, wires⟩) (fun s => v₂ (wires s)) := by
  simp only [hardwireLine, Unbounded.extInterpretation_ac]
  congr 1
  funext s
  exact h s

/-- Any wire with zero oracle depth evaluates identically under `hardwireProgram p a` (for any `a`)
and under `p` with any oracle `O`. -/
private theorem trace_hardwireProgram_eq_of_oracleDepth_zero {n g : ℕ}
    (p : Program Unbounded.extSignature n g) (a : Fin g → Bool) (O : Language Bool)
    (x : BitString n) (w : Wire n g) (hw : p.wireDepthsWith oracleGateWeight w = 0) :
    (hardwireProgram p a).trace Unbounded.interpretation x w =
      p.trace (Unbounded.extInterpretation O.slice) x w := by
  refine p.wire_induction (P := fun w => p.wireDepthsWith oracleGateWeight w = 0 →
      (hardwireProgram p a).trace Unbounded.interpretation x w =
        p.trace (Unbounded.extInterpretation O.slice) x w)
    (fun _ _ => rfl) (fun k ih hk => ?_) w hw
  simp only [Program.wireDepthsWith_gateWire] at hk
  have hzero_arg : ∀ s, p.wireDepthsWith oracleGateWeight ((p.lines k).wires s) = 0 := fun s => by
    have hle := p.wireDepthsWith_lines_add_le oracleGateWeight k s
    omega
  have ih' : ∀ s, (hardwireProgram p a).trace Unbounded.interpretation x ((p.lines k).wires s) =
      p.trace (Unbounded.extInterpretation O.slice) x ((p.lines k).wires s) :=
    fun s => ih s (hzero_arg s)
  have hcost := p.cost_le_depthsWith oracleGateWeight k
  rw [Program.trace_gate, Program.trace_gate, lines_hardwireProgram]
  generalize p.lines k = l at ih' hcost ⊢
  rcases l with ⟨op, wires⟩
  cases op with
  | ac op => exact eval_line_hardwire_ac (a k) op wires _ _ O ih'
  | gate m =>
    simp only [oracleGateWeight_gate] at hcost
    omega

/-! ### Section 2: Decision-Tree Constancy Under Random Restriction Extensions -/

/-- Exact identity `#ρ₀.free * #{ρ ∈ ρ₀.extensions ℓ | ρ i = none} = ℓ * #(ρ₀.extensions ℓ)` for a
free coordinate `i ∈ ρ₀.free`. -/
private theorem card_free_mul_card_filter_none {n : ℕ} (ρ₀ : PartialAssignment (Fin n))
    (ℓ : ℕ) {i : Fin n} (hi : i ∈ ρ₀.free) :
    #ρ₀.free * #{ρ ∈ ρ₀.extensions ℓ | ρ i = none} = ℓ * #(ρ₀.extensions ℓ) := by
  set m := #ρ₀.free
  cases ℓ with
  | zero =>
    have hempty : {ρ ∈ ρ₀.extensions 0 | ρ i = none} = ∅ := by
      ext ρ
      simp only [mem_filter, PartialAssignment.mem_extensions, notMem_empty, iff_false, not_and]
      rintro ⟨-, hcard⟩ hnone
      have hmem : i ∈ ρ.free := PartialAssignment.mem_free.2 hnone
      have hpos : 0 < #ρ.free := card_pos.2 ⟨i, hmem⟩
      omega
    rw [hempty, card_empty, mul_zero, zero_mul]
  | succ ℓ' =>
    let ρ₁ : PartialAssignment (Fin n) := Function.update ρ₀ i (some false)
    have hcount : #{ρ ∈ ρ₀.extensions (ℓ' + 1) | ρ i = none} =
        (m - 1).choose ℓ' * 2 ^ (m - (ℓ' + 1)) := by
      have hbij : #{ρ ∈ ρ₀.extensions (ℓ' + 1) | ρ i = none} = #(ρ₁.extensions ℓ') := by
        refine card_nbij' (fun ρ => Function.update ρ i (some false))
          (fun ρ' => Function.update ρ' i none) (fun ρ hρ => ?_) (fun ρ' hρ' => ?_)
          (fun ρ hρ => ?_) (fun ρ' hρ' => ?_)
        · obtain ⟨hρe, hnone⟩ := mem_filter.1 hρ
          obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 hρe
          refine PartialAssignment.mem_extensions.2 ⟨fun j b hj => ?_, ?_⟩
          · by_cases hji : j = i
            · subst hji
              simp only [ρ₁, Function.update_self, Option.some.injEq] at hj
              subst hj
              simp
            · dsimp only [ρ₁] at hj ⊢
              rw [Function.update_of_ne hji] at hj ⊢
              exact hext j b hj
          · rw [PartialAssignment.free_update,
              card_erase_of_mem (PartialAssignment.mem_free.2 hnone), hcard]
            omega
        · obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 hρ'
          have hρ'i : ρ' i = some false := hext i false (by simp [ρ₁])
          have hnotfree : i ∉ ρ'.free := by simp [PartialAssignment.mem_free, hρ'i]
          refine mem_filter.2 ⟨PartialAssignment.mem_extensions.2 ⟨fun j b hj => ?_, ?_⟩,
            by simp⟩
          · have hji : j ≠ i := by
              rintro rfl
              simp [PartialAssignment.mem_free.1 hi] at hj
            dsimp only
            rw [Function.update_of_ne hji]
            exact hext j b (by simpa [ρ₁, hji] using hj)
          · rw [PartialAssignment.free_update_none, card_insert_of_notMem hnotfree, hcard]
        · obtain ⟨-, hnone⟩ := mem_filter.1 hρ
          dsimp only
          rw [Function.update_idem, Function.update_eq_self_iff.2 hnone.symm]
        · obtain ⟨hext, -⟩ := PartialAssignment.mem_extensions.1 hρ'
          have hρ'i : ρ' i = some false := hext i false (by simp [ρ₁])
          dsimp only
          rw [Function.update_idem, Function.update_eq_self_iff.2 hρ'i.symm]
      rw [hbij, PartialAssignment.card_extensions, PartialAssignment.free_update,
        card_erase_of_mem hi]
      have hsub : m - 1 - ℓ' = m - (ℓ' + 1) := by omega
      rw [hsub]
    rw [hcount, PartialAssignment.card_extensions]
    have hm1 : 1 ≤ m := card_pos.2 ⟨i, hi⟩
    have hchoose : m * (m - 1).choose ℓ' = (ℓ' + 1) * m.choose (ℓ' + 1) := by
      have hmul := Nat.choose_mul (n := m) (k := ℓ' + 1) (s := 1) (by omega)
      simp only [Nat.choose_one_right, Nat.add_sub_cancel] at hmul
      linarith
    calc m * ((m - 1).choose ℓ' * 2 ^ (m - (ℓ' + 1)))
        = (m * (m - 1).choose ℓ') * 2 ^ (m - (ℓ' + 1)) := by ring
      _ = ((ℓ' + 1) * m.choose (ℓ' + 1)) * 2 ^ (m - (ℓ' + 1)) := by rw [hchoose]
      _ = (ℓ' + 1) * (m.choose (ℓ' + 1) * 2 ^ (m - (ℓ' + 1))) := by ring

/-- Exact identity `m * (2 * #((update ρ₀ i (some b)).extensions ℓ)) = (m - ℓ) * #(ρ₀.extensions ℓ)`
for `i ∈ ρ₀.free`. -/
private theorem card_free_mul_two_mul_card_extensions_update {n : ℕ}
    (ρ₀ : PartialAssignment (Fin n)) (ℓ : ℕ) {i : Fin n} (hi : i ∈ ρ₀.free) (b : Bool) :
    #ρ₀.free * (2 * #(PartialAssignment.extensions (Function.update ρ₀ i (some b)) ℓ)) =
      (#ρ₀.free - ℓ) * #(ρ₀.extensions ℓ) := by
  set m := #ρ₀.free
  have hm1 : 1 ≤ m := card_pos.2 ⟨i, hi⟩
  rw [PartialAssignment.card_extensions, PartialAssignment.card_extensions,
    PartialAssignment.free_update, card_erase_of_mem hi]
  by_cases hℓ : ℓ < m
  · have hpow : 2 * 2 ^ (m - 1 - ℓ) = 2 ^ (m - ℓ) := by
      have : m - ℓ = (m - 1 - ℓ) + 1 := by omega
      rw [this, pow_succ']
    have hchoose : m * (m - 1).choose ℓ = (m - ℓ) * m.choose ℓ := by
      have hmul := Nat.choose_mul (n := m) (k := m - ℓ) (s := 1) (by omega)
      simp only [Nat.choose_one_right] at hmul
      rw [Nat.choose_symm (by omega : ℓ ≤ m)] at hmul
      rw [show m - ℓ - 1 = (m - 1) - ℓ by omega, Nat.choose_symm (by omega : ℓ ≤ m - 1)] at hmul
      linarith
    calc m * (2 * ((m - 1).choose ℓ * 2 ^ (m - 1 - ℓ)))
        = (m * (m - 1).choose ℓ) * (2 * 2 ^ (m - 1 - ℓ)) := by ring
      _ = ((m - ℓ) * m.choose ℓ) * 2 ^ (m - ℓ) := by rw [hchoose, hpow]
      _ = (m - ℓ) * (m.choose ℓ * 2 ^ (m - ℓ)) := by ring
  · have hsub0 : m - ℓ = 0 := by omega
    have hch0 : (m - 1).choose ℓ = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hsub0, hch0]
    ring

/-- **Exact decision-tree constancy bound under random restriction extensions**: among all
extensions of `ρ₀` leaving `ℓ` coordinates free, at most a `(t.depth * ℓ) / #ρ₀.free` fraction
leave `t ∘ ρ.fill` non-constant. Proved in pure natural numbers with no approximation loss. -/
theorem card_free_mul_card_filter_not_const_le {n : ℕ}
    (ρ₀ : PartialAssignment (Fin n)) (ℓ : ℕ) (t : DecisionTree (Fin n) Bool) :
    #ρ₀.free * #{ρ ∈ ρ₀.extensions ℓ | ∃ x y, t.eval (ρ.fill x) ≠ t.eval (ρ.fill y)} ≤
      t.depth * ℓ * #(ρ₀.extensions ℓ) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
  · suffices h0 : #{ρ ∈ ρ₀.extensions 0 | ∃ x y, t.eval (ρ.fill x) ≠ t.eval (ρ.fill y)} = 0 by
      simp [h0]
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ρ hρ ⟨x, y, hne⟩
    refine hne (congrArg _ (funext fun j => ?_))
    have hfree0 := card_eq_zero.1 (PartialAssignment.mem_extensions.1 hρ).2
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun h =>
      notMem_empty j (hfree0 ▸ PartialAssignment.mem_free.2 h)
    rw [PartialAssignment.fill_of_eq_some hc, PartialAssignment.fill_of_eq_some hc]
  induction t generalizing ρ₀ with
  | leaf b =>
    simp only [DecisionTree.eval_leaf, ne_eq, not_true_eq_false, exists_false, filter_false,
      card_empty, mul_zero, Nat.zero_le]
  | node i t₀ t₁ ih₀ ih₁ =>
    set m := #ρ₀.free
    rcases hρ₀i : ρ₀ i with _ | b
    · have hi : i ∈ ρ₀.free := PartialAssignment.mem_free.2 hρ₀i
      have hm1 : 1 ≤ m := card_pos.2 ⟨i, hi⟩
      by_cases hm2 : m = 1
      · rw [hm2, one_mul]
        exact (card_filter_le _ _).trans
          (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by simp [DecisionTree.depth]) hℓ1))
      · set k := max t₀.depth t₁.depth
        let ρc (c : Bool) : PartialAssignment (Fin n) := Function.update ρ₀ i (some c)
        set Bad := {ρ ∈ ρ₀.extensions ℓ |
          ∃ x y, (DecisionTree.node i t₀ t₁).eval (ρ.fill x) ≠
            (DecisionTree.node i t₀ t₁).eval (ρ.fill y)}
        set Bnone := {ρ ∈ ρ₀.extensions ℓ | ρ i = none}
        let Bc (c : Bool) := {ρ ∈ (ρc c).extensions ℓ |
          ∃ x y, (cond c t₁ t₀).eval (ρ.fill x) ≠ (cond c t₁ t₀).eval (ρ.fill y)}
        have hBad_sub : Bad ⊆ Bnone ∪ (Bc false ∪ Bc true) := by
          intro ρ hρ
          obtain ⟨hρe, x, y, hne⟩ := mem_filter.1 hρ
          obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 hρe
          rcases hρi : ρ i with _ | c
          · exact mem_union_left _ (mem_filter.2 ⟨hρe, hρi⟩)
          · have hext' : ρ.Extends (ρc c) := fun j d hj => by
              by_cases hji : j = i
              · subst hji
                exact (by simpa [ρc] using hj : c = d) ▸ hρi
              · exact hext j d (by simpa [ρc, hji] using hj)
            have hne' : (cond c t₁ t₀).eval (ρ.fill x) ≠ (cond c t₁ t₀).eval (ρ.fill y) := by
              cases c <;> simpa only [DecisionTree.eval_node,
                PartialAssignment.fill_of_eq_some hρi, Bool.cond_false, Bool.cond_true] using hne
            have hmem : ρ ∈ Bc c :=
              mem_filter.2 ⟨PartialAssignment.mem_extensions.2 ⟨hext', hcard⟩, x, y, hne'⟩
            cases c
            · exact mem_union_right _ (mem_union_left _ hmem)
            · exact mem_union_right _ (mem_union_right _ hmem)
        have hfree_c (c : Bool) : #(ρc c).free = m - 1 := by
          rw [PartialAssignment.free_update, card_erase_of_mem hi]
        have hbc (c : Bool) : (m - 1) * #(Bc c) ≤ k * ℓ * #((ρc false).extensions ℓ) := by
          rw [PartialAssignment.card_extensions, hfree_c, ← hfree_c c,
            ← PartialAssignment.card_extensions]
          cases c
          · exact (ih₀ (ρc false)).trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _)))
          · exact (ih₁ (ρc true)).trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))
        have hft_le : m * (#(Bc false) + #(Bc true)) ≤ k * ℓ * #(ρ₀.extensions ℓ) := by
          refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < m - 1)
          calc (m - 1) * (m * (#(Bc false) + #(Bc true)))
              = m * ((m - 1) * #(Bc false) + (m - 1) * #(Bc true)) := by ring
            _ ≤ m * (k * ℓ * (2 * #((ρc false).extensions ℓ))) :=
                Nat.mul_le_mul_left m (by linarith [hbc false, hbc true])
            _ = k * ℓ * ((m - ℓ) * #(ρ₀.extensions ℓ)) := by
                rw [← card_free_mul_two_mul_card_extensions_update ρ₀ ℓ hi false]
                ring
            _ ≤ (m - 1) * (k * ℓ * #(ρ₀.extensions ℓ)) := by
                rw [show (m - 1) * (k * ℓ * #(ρ₀.extensions ℓ)) =
                  k * ℓ * ((m - 1) * #(ρ₀.extensions ℓ)) by ring]
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        calc m * #Bad ≤ m * #Bnone + m * (#(Bc false) + #(Bc true)) := by
              rw [← mul_add]
              exact Nat.mul_le_mul_left m ((card_le_card hBad_sub).trans
                ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
          _ ≤ (k + 1) * ℓ * #(ρ₀.extensions ℓ) := by
              rw [card_free_mul_card_filter_none ρ₀ ℓ hi]
              linarith
    · have hset : {ρ ∈ ρ₀.extensions ℓ | ∃ x y, (DecisionTree.node i t₀ t₁).eval (ρ.fill x) ≠
            (DecisionTree.node i t₀ t₁).eval (ρ.fill y)} =
          {ρ ∈ ρ₀.extensions ℓ |
            ∃ x y, (cond b t₁ t₀).eval (ρ.fill x) ≠ (cond b t₁ t₀).eval (ρ.fill y)} :=
        filter_congr fun ρ hρ => by
          have hρi := (PartialAssignment.mem_extensions.1 hρ).1 i b hρ₀i
          cases b <;> simp only [DecisionTree.eval_node, PartialAssignment.fill_of_eq_some hρi,
            Bool.cond_false, Bool.cond_true]
      rw [hset]
      cases b
      · exact (ih₀ ρ₀).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (le_max_left _ _))))
      · exact (ih₁ ρ₀).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (le_max_right _ _))))

/-- Corollary of `card_free_mul_card_filter_not_const_le` for any `s`-shallow function under
`ρ₀`. -/
theorem card_free_mul_card_filter_not_const_of_shallow {n s : ℕ}
    {ρ₀ : PartialAssignment (Fin n)} {f : BitString n → Bool}
    (hf : Shallow s ρ₀ f) (ℓ : ℕ) :
    #ρ₀.free * #{ρ ∈ ρ₀.extensions ℓ | ∃ x y, f (ρ.fill x) ≠ f (ρ.fill y)} ≤
      s * ℓ * #(ρ₀.extensions ℓ) := by
  obtain ⟨t, ht, hdt⟩ := hf.exists_tree
  have hset : {ρ ∈ ρ₀.extensions ℓ | ∃ x y, f (ρ.fill x) ≠ f (ρ.fill y)} =
      {ρ ∈ ρ₀.extensions ℓ | ∃ x y, t.eval (ρ.fill x) ≠ t.eval (ρ.fill y)} := by
    refine filter_congr fun ρ hρ => ?_
    have hext := (PartialAssignment.mem_extensions.1 hρ).1
    have hpt (x : BitString n) : t.eval (ρ.fill x) = f (ρ.fill x) := by
      rw [ht (ρ.fill x), PartialAssignment.fill_fill_of_extends hext]
    simp only [hpt]
  rw [hset]
  exact (card_free_mul_card_filter_not_const_le ρ₀ ℓ t).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdt.le))

/-- **Simultaneous Markov existence across a finite family of shallow multi-output queries**:
if every output wire of every query `u : ι` is `s`-shallow under `ρ₀`, then some extension
`ρ ∈ ρ₀.extensions ℓ` leaves at most `(card ι + 1) * M u * s * ℓ / #ρ₀.free` non-constant output
coordinates in every query `u` simultaneously. -/
theorem exists_extension_nonConst_le {n s ℓ : ℕ} {ι : Type*} [Fintype ι]
    {ρ₀ : PartialAssignment (Fin n)} (hℓ : ℓ ≤ #ρ₀.free) (hℓpos : 1 ≤ ℓ) (hs : 1 ≤ s)
    (M : ι → ℕ) (F : (u : ι) → Fin (M u) → BitString n → Bool)
    (hF : ∀ u j, Shallow s ρ₀ (F u j)) :
    ∃ ρ ∈ ρ₀.extensions ℓ, ∀ u : ι,
      #ρ₀.free * #{j : Fin (M u) | ∃ x y, F u j (ρ.fill x) ≠ F u j (ρ.fill y)} ≤
        (Fintype.card ι + 1) * M u * s * ℓ := by
  classical
  set E := ρ₀.extensions ℓ
  set K := Fintype.card ι + 1
  have hEpos : 0 < #E := by
    rw [PartialAssignment.card_extensions]
    exact Nat.mul_pos (Nat.choose_pos hℓ) (by positivity)
  let r (u : ι) (ρ : PartialAssignment (Fin n)) : ℕ :=
    #{j : Fin (M u) | ∃ x y, F u j (ρ.fill x) ≠ F u j (ρ.fill y)}
  let Bad (u : ι) : Finset (PartialAssignment (Fin n)) :=
    {ρ ∈ E | K * M u * s * ℓ < #ρ₀.free * r u ρ}
  have hBad_le (u : ι) : K * #(Bad u) ≤ #E := by
    by_cases hM : M u = 0
    · have hempty : Bad u = ∅ := by
        ext ρ
        simp only [Bad, r, mem_filter, notMem_empty, iff_false, not_and]
        intro _
        have hr0 : #{j : Fin (M u) | ∃ x y, F u j (ρ.fill x) ≠ F u j (ρ.fill y)} = 0 :=
          card_eq_zero.2 (eq_empty_of_forall_notMem fun j _ => (Fin.cast hM j).elim0)
        rw [hr0, hM]
        simp
      rw [hempty, card_empty, mul_zero]
      exact Nat.zero_le _
    · have hMpos : 0 < M u * s * ℓ := Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hM) hs) hℓpos
      have hsum_le : ∑ ρ ∈ E, #ρ₀.free * r u ρ ≤ M u * s * ℓ * #E := by
        have hswap : ∑ ρ ∈ E, #ρ₀.free * r u ρ =
            ∑ j : Fin (M u),
              #ρ₀.free * #{ρ ∈ E | ∃ x y, F u j (ρ.fill x) ≠ F u j (ρ.fill y)} := by
          simp only [r, card_filter, mul_sum]
          rw [sum_comm]
        rw [hswap]
        calc ∑ j : Fin (M u),
                #ρ₀.free * #{ρ ∈ E | ∃ x y, F u j (ρ.fill x) ≠ F u j (ρ.fill y)}
            ≤ ∑ _j : Fin (M u), (s * ℓ * #E) :=
              sum_le_sum fun j _ => card_free_mul_card_filter_not_const_of_shallow (hF u j) ℓ
          _ = M u * s * ℓ * #E := by simp [mul_assoc]
      have hmarkov : (K * M u * s * ℓ) * #(Bad u) ≤ ∑ ρ ∈ E, #ρ₀.free * r u ρ := by
        calc (K * M u * s * ℓ) * #(Bad u)
            = ∑ _ρ ∈ Bad u, K * M u * s * ℓ := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ ρ ∈ Bad u, #ρ₀.free * r u ρ :=
              sum_le_sum fun ρ hρ => (mem_filter.1 hρ).2.le
          _ ≤ ∑ ρ ∈ E, #ρ₀.free * r u ρ :=
              sum_le_sum_of_subset (filter_subset _ _)
      have hmul : (M u * s * ℓ) * (K * #(Bad u)) ≤ (M u * s * ℓ) * #E := by
        calc (M u * s * ℓ) * (K * #(Bad u))
            = (K * M u * s * ℓ) * #(Bad u) := by ring
          _ ≤ M u * s * ℓ * #E := hmarkov.trans hsum_le
      exact Nat.le_of_mul_le_mul_left hmul hMpos
  have hunion_lt : #(univ.biUnion Bad) < #E := by
    have hmul : K * #(univ.biUnion Bad) < K * #E := by
      calc K * #(univ.biUnion Bad)
          ≤ K * ∑ u : ι, #(Bad u) := Nat.mul_le_mul_left K card_biUnion_le
        _ = ∑ u : ι, K * #(Bad u) := mul_sum _ _ _
        _ ≤ ∑ _u : ι, #E := sum_le_sum fun u _ => hBad_le u
        _ = Fintype.card ι * #E := by simp
        _ < K * #E := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hEpos
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨ρ, hρE, hρgood⟩ := exists_mem_notMem_of_card_lt_card hunion_lt
  refine ⟨ρ, hρE, fun u => ?_⟩
  by_contra hgt
  push Not at hgt
  exact hρgood (mem_biUnion.2 ⟨u, mem_univ u, mem_filter.2 ⟨hρE, hgt⟩⟩)

/-! ### Section 3: Lipschitz Bound for Circuit Complexity and Pigeonhole-Threshold Oracle -/

/-- Changing truth-table values on a finite set of coordinates `S` increases De Morgan circuit
complexity by at most `#S * (2 * m + 3)`. -/
private theorem complexity_le_add_card_diff_finset {m : ℕ}
    (S : Finset (Fin (2 ^ m))) (T T' : BitString (2 ^ m))
    (hagree : ∀ j, j ∉ S → T j = T' j) :
    complexity Boolean.interpretation (single ((truthTable m).symm T')) ≤
      complexity Boolean.interpretation (single ((truthTable m).symm T)) +
        #S * (2 * m + 3) := by
  classical
  induction S using Finset.induction_on generalizing T with
  | empty =>
    have hEq : T = T' := funext fun j => hagree j (notMem_empty j)
    subst hEq
    simp
  | @insert j₀ S hj₀ ih =>
    let T₁ : BitString (2 ^ m) := Function.update T j₀ (T' j₀)
    have hagree₁ : ∀ j, j ∉ S → T₁ j = T' j := by
      intro j hj
      by_cases hjj₀ : j = j₀
      · subst hjj₀; simp [T₁]
      · rw [show T₁ j = T j from Function.update_of_ne hjj₀ _ _]
        exact hagree j (by simp [hjj₀, hj])
    have hfn : (truthTable m).symm T₁ =
        Function.update ((truthTable m).symm T) ((BitString.equivFin m).symm j₀) (T' j₀) := by
      funext x
      simp only [truthTable_symm_apply, T₁]
      by_cases hx : x = (BitString.equivFin m).symm j₀
      · subst hx
        simp
      · have hne : BitString.equivFin m x ≠ j₀ := by
          intro h
          apply hx
          rw [← h, Equiv.symm_apply_apply]
        rw [Function.update_of_ne hne, Function.update_of_ne hx]
        rfl
    have hstep : complexity Boolean.interpretation (single ((truthTable m).symm T₁)) ≤
        complexity Boolean.interpretation (single ((truthTable m).symm T)) + (2 * m + 3) := by
      rw [hfn]
      exact Boolean.complexity_update_le _ _ _
    have hih := ih T₁ hagree₁
    rw [card_insert_of_notMem hj₀, add_one_mul]
    omega

/-- **Lipschitz bound for De Morgan circuit complexity on truth tables**: two `2 ^ m`-bit truth
tables differing in at most `r` coordinates have De Morgan circuit complexities within
`r * (2 * m + 3)` of each other. -/
theorem complexity_le_add_card_diff {m : ℕ} (T T' : BitString (2 ^ m)) :
    complexity Boolean.interpretation (single ((truthTable m).symm T')) ≤
      complexity Boolean.interpretation (single ((truthTable m).symm T)) +
        #{j : Fin (2 ^ m) | T j ≠ T' j} * (2 * m + 3) :=
  complexity_le_add_card_diff_finset {j : Fin (2 ^ m) | T j ≠ T' j} T T' fun j hj => by
    simpa only [mem_filter, mem_univ, true_and, ne_eq, not_not] using hj

/-- Any truth table of non-power-of-two length does not belong to `GapMCSP.yesSet τ`. -/
private theorem slice_yesSet_eq_false_of_not_pow {τ : ℕ → ℕ} {M : ℕ}
    (hM : ∀ m, M ≠ 2 ^ m) (T : BitString M) :
    (GapMCSP.yesSet τ).slice M T = false := by
  rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
  rintro ⟨m, hm, -⟩
  rw [List.length_ofFn] at hm
  exact hM m hm

/-- **Pigeonhole-threshold valid `GapMCSP` oracle**: given a finite family of truth-table queries
`Q u : BitString n → BitString (M u)` whose coordinate-variation count is bounded by `r u`, if at
every arity `2 ^ m` occurring among the queries the total Lipschitz width
`∑_{M u = 2 ^ m} r u * (2 * m + 3)` is at most `s₂ m - s₁ m`, then there exists a threshold
function `τ` with `s₁ m ≤ τ m ≤ s₂ m` for all `m` such that the valid `GapMCSP[s₁, s₂]` oracle
`GapMCSP.yesSet τ` is simultaneously constant on every query `Q u`. -/
theorem exists_threshold_oracle_const_on_queries {n : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → ℕ) (Q : (u : ι) → BitString n → BitString (M u)) (r : ι → ℕ)
    (hr : ∀ u : ι, #{j : Fin (M u) | ∃ y₁ y₂, Q u y₁ j ≠ Q u y₂ j} ≤ r u)
    {s₁ s₂ : ℕ → ℕ} (hs : ∀ m, s₁ m ≤ s₂ m)
    (hgap : ∀ m : ℕ,
      s₁ m + ∑ u ∈ (univ : Finset ι).filter (fun u => M u = 2 ^ m), r u * (2 * m + 3) ≤ s₂ m) :
    ∃ τ : ℕ → ℕ, (∀ m, s₁ m ≤ τ m ∧ τ m ≤ s₂ m) ∧
      ∀ u : ι, ∀ y₁ y₂ : BitString n,
        (GapMCSP.yesSet τ).slice (M u) (Q u y₁) = (GapMCSP.yesSet τ).slice (M u) (Q u y₂) := by
  classical
  have hex (m : ℕ) :
      ∃ t : ℕ, s₁ m ≤ t ∧ t ≤ s₂ m ∧
        ∀ (u : ι) (hMu : M u = 2 ^ m), ∀ y₁ y₂ : BitString n,
          (complexity Boolean.interpretation
            (single ((truthTable m).symm (fun j => Q u y₁ (Fin.cast hMu.symm j)))) ≤ t ↔
          complexity Boolean.interpretation
            (single ((truthTable m).symm (fun j => Q u y₂ (Fin.cast hMu.symm j)))) ≤ t) := by
    set Um : Finset ι := univ.filter fun u => M u = 2 ^ m
    let compOf (u : ι) (hMu : M u = 2 ^ m) (y : BitString n) : ℕ :=
      complexity Boolean.interpretation
        (single ((truthTable m).symm (fun j => Q u y (Fin.cast hMu.symm j))))
    let lo (u : ι) : ℕ :=
      if hMu : M u = 2 ^ m then
        (univ : Finset (BitString n)).inf' ⟨fun _ => false, mem_univ _⟩ (compOf u hMu)
      else 0
    let hi (u : ι) : ℕ :=
      if hMu : M u = 2 ^ m then
        (univ : Finset (BitString n)).sup' ⟨fun _ => false, mem_univ _⟩ (compOf u hMu)
      else 0
    have hwidth (u : ι) (hu : u ∈ Um) : hi u - lo u ≤ r u * (2 * m + 3) := by
      have hMu : M u = 2 ^ m := (mem_filter.1 hu).2
      simp only [lo, hi, hMu, ↓reduceDIte]
      obtain ⟨y_min, -, hy_min⟩ :=
        Finset.exists_mem_eq_inf' (s := (univ : Finset (BitString n)))
          ⟨fun _ => false, mem_univ _⟩ (compOf u hMu)
      obtain ⟨y_max, -, hy_max⟩ :=
        Finset.exists_mem_eq_sup' (s := (univ : Finset (BitString n)))
          ⟨fun _ => false, mem_univ _⟩ (compOf u hMu)
      rw [hy_min, hy_max]
      have hlip := complexity_le_add_card_diff
        (fun j : Fin (2 ^ m) => Q u y_min (Fin.cast hMu.symm j))
        (fun j : Fin (2 ^ m) => Q u y_max (Fin.cast hMu.symm j))
      have hdiff_le :
          #{j : Fin (2 ^ m) |
              Q u y_min (Fin.cast hMu.symm j) ≠ Q u y_max (Fin.cast hMu.symm j)} ≤ r u := by
        have hbij :
            #{j : Fin (2 ^ m) |
                Q u y_min (Fin.cast hMu.symm j) ≠ Q u y_max (Fin.cast hMu.symm j)} ≤
              #{j : Fin (M u) | ∃ y₁ y₂, Q u y₁ j ≠ Q u y₂ j} := by
          refine card_le_card_of_injOn (fun j => Fin.cast hMu.symm j) (fun j hj => ?_)
            (fun j₁ _ j₂ _ h => by simpa [Fin.ext_iff] using congrArg Fin.val h)
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
          exact ⟨y_min, y_max, hj⟩
        exact hbij.trans (hr u)
      have hbound : compOf u hMu y_max ≤ compOf u hMu y_min + r u * (2 * m + 3) :=
        hlip.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hdiff_le) _)
      omega
    set Bad : Finset ℕ := Um.biUnion fun u => Finset.Ico (lo u) (hi u)
    have hBad_card : #Bad < #(Finset.Icc (s₁ m) (s₂ m)) := by
      have h1 : #Bad ≤ ∑ u ∈ Um, #(Finset.Ico (lo u) (hi u)) := card_biUnion_le
      have h2 : ∑ u ∈ Um, #(Finset.Ico (lo u) (hi u)) ≤ ∑ u ∈ Um, r u * (2 * m + 3) :=
        sum_le_sum fun u hu => by simpa only [Nat.card_Ico] using hwidth u hu
      have h3 : #(Finset.Icc (s₁ m) (s₂ m)) = s₂ m + 1 - s₁ m := Nat.card_Icc (s₁ m) (s₂ m)
      have h4 : s₁ m + ∑ u ∈ Um, r u * (2 * m + 3) ≤ s₂ m := hgap m
      have h5 := hs m
      omega
    obtain ⟨t, htIcc, htNotBad⟩ := exists_mem_notMem_of_card_lt_card hBad_card
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 htIcc
    refine ⟨t, ht1, ht2, fun u hMu y₁ y₂ => ?_⟩
    have hu : u ∈ Um := mem_filter.2 ⟨mem_univ u, hMu⟩
    have ht_not : t ∉ Finset.Ico (lo u) (hi u) := fun h =>
      htNotBad (mem_biUnion.2 ⟨u, hu, h⟩)
    rw [Finset.mem_Ico] at ht_not
    have hlo_le (y : BitString n) : lo u ≤ compOf u hMu y := by
      simpa only [lo, hMu, ↓reduceDIte] using Finset.inf'_le (compOf u hMu) (mem_univ y)
    have hle_hi (y : BitString n) : compOf u hMu y ≤ hi u := by
      simpa only [hi, hMu, ↓reduceDIte] using Finset.le_sup' (compOf u hMu) (mem_univ y)
    change compOf u hMu y₁ ≤ t ↔ compOf u hMu y₂ ≤ t
    by_cases hlt : t < lo u
    · exact iff_of_false (by have := hlo_le y₁; omega) (by have := hlo_le y₂; omega)
    · exact iff_of_true (by have := hle_hi y₁; omega) (by have := hle_hi y₂; omega)
  choose τ hτ1 hτ2 hτconst using hex
  refine ⟨τ, fun m => ⟨hτ1 m, hτ2 m⟩, fun u y₁ y₂ => ?_⟩
  by_cases hpow : ∃ m, M u = 2 ^ m
  · obtain ⟨m, hMu⟩ := hpow
    have hslice (y : BitString n) :
        (GapMCSP.yesSet τ).slice (M u) (Q u y) = true ↔
          complexity Boolean.interpretation
            (single ((truthTable m).symm (fun j => Q u y (Fin.cast hMu.symm j)))) ≤ τ m := by
      rw [Language.slice_eq_true_iff]
      have hofFn : List.ofFn (Q u y) =
          List.ofFn (fun j : Fin (2 ^ m) => Q u y (Fin.cast hMu.symm j)) := by
        refine List.ext_getElem (by simp [hMu]) fun idx h₁ h₂ => ?_
        simp only [List.getElem_ofFn, Fin.cast_mk]
      rw [hofFn, GapMCSP.ofFn_mem_yesSet_iff]
    rw [Bool.eq_iff_iff, hslice y₁, hslice y₂]
    exact hτconst m u hMu y₁ y₂
  · push Not at hpow
    rw [slice_yesSet_eq_false_of_not_pow hpow, slice_yesSet_eq_false_of_not_pow hpow]

/-! ### Section 4: Core Finite Non-Hardness Bounds (Adaptive and Non-Adaptive) -/

/-- Helper evaluating an oracle gate line directly as `O.slice`. -/
private theorem extInterpretation_eq_slice_of_gate {n g : ℕ} (O : Language Bool)
    (l : Line Unbounded.extSignature n g) (hgate : oracleGateWeight l.op = 1)
    (v : BitString (Unbounded.extSignature.Arity l.op)) :
    Unbounded.extInterpretation O.slice l.op v =
      O.slice (Unbounded.extSignature.Arity l.op) v := by
  rcases l with ⟨op, wires⟩
  cases op with
  | ac op => simp [oracleGateWeight] at hgate
  | gate m => rfl

/-- Shared Stage 1 switching lemma: given a finite family `a : ι → Fin g → Bool` of oracle
hardwirings of `p` with `|ι| * g < 2 ^ s` and `s * (16 * s + 1) ^ d ≤ n`, there exists a
restriction `ρ₀` with `ℓ₀ = n / (16 * s + 1) ^ d` free coordinates making every depth-`≤ d` wire
of every `hardwireProgram p (a i)` `s`-shallow. Shared by adaptive and non-adaptive bounds. -/
private theorem exists_hardwire_shallow_restriction {n g d s : ℕ} {ι : Type*} [Fintype ι]
    (p : Program Unbounded.extSignature n g) (a : ι → Fin g → Bool)
    (hs2 : 2 ≤ s) (hsize : Fintype.card ι * g < 2 ^ s) (hn : s * (16 * s + 1) ^ d ≤ n) :
    ∃ ρ₀ : PartialAssignment (Fin n),
      #ρ₀.free = n / (16 * s + 1) ^ d ∧
      ∀ (i : ι) (w : Wire n g), p.wireDepths w ≤ d →
        Shallow s ρ₀ fun x => (hardwireProgram p (a i)).trace Unbounded.interpretation x w := by
  classical
  set ℓ₀ := n / (16 * s + 1) ^ d
  have hWpos : 0 < #(PartialAssignment.withFree (Fin n) ℓ₀) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos (Nat.div_le_self _ _)) (by positivity)
  let Bad (i : ι) : Finset (PartialAssignment (Fin n)) :=
    {ρ ∈ PartialAssignment.withFree (Fin n) ℓ₀ |
      ∃ k, (hardwireProgram p (a i)).depths k ≤ d ∧
        ¬ Shallow s ρ fun x => (hardwireProgram p (a i)).eval Unbounded.interpretation x k}
  have hunion_lt : #(univ.biUnion Bad) < #(PartialAssignment.withFree (Fin n) ℓ₀) := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ s) ?_
    calc 2 ^ s * #(univ.biUnion Bad)
        ≤ ∑ i : ι, 2 ^ s * #(Bad i) := by
          rw [← mul_sum]; exact Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _i : ι, g * #(PartialAssignment.withFree (Fin n) ℓ₀) := sum_le_sum fun i _ =>
          (Unbounded.two_pow_mul_card_filter_exists_not_shallow_le
            (p := hardwireProgram p (a i)) hs2 hn d le_rfl).trans
            (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp)))
      _ = Fintype.card ι * g * #(PartialAssignment.withFree (Fin n) ℓ₀) := by
          simp [mul_assoc]
      _ < 2 ^ s * #(PartialAssignment.withFree (Fin n) ℓ₀) :=
          Nat.mul_lt_mul_of_pos_right hsize hWpos
  obtain ⟨ρ₀, hρ₀W, hρ₀good⟩ := exists_mem_notMem_of_card_lt_card hunion_lt
  refine ⟨ρ₀, PartialAssignment.mem_withFree.1 hρ₀W, fun i w hw => ?_⟩
  cases w with
  | input j => exact shallow_proj hs2 ρ₀ j
  | gate k =>
    have hk := (wireDepths_hardwireProgram_le p (a i) (.gate k)).trans hw
    by_contra hdeep
    exact hρ₀good (mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨hρ₀W, k, hk, hdeep⟩⟩)

/-- Shared wire-induction agreement: if every oracle gate `k` meeting `P (.gate k)` evaluates to
constant `a k` on the subcube `ρ` (under oracle `O`), then `p` agrees with `hardwireProgram p a`
on every wire meeting `P` across all inputs `ρ.fill y`. Shared by adaptive and non-adaptive
bounds. -/
private theorem trace_eq_hardwireProgram_of_const {n g : ℕ}
    (p : Program Unbounded.extSignature n g) (a : Fin g → Bool)
    (O : Language Bool) (ρ : PartialAssignment (Fin n)) (P : Wire n g → Prop)
    (hP_down : ∀ (k : Fin g) (j : Fin (Unbounded.extSignature.Arity (p.lines k).op)),
      P (.gate k) → P ((p.lines k).wires j))
    (hgate_eq : ∀ (k : Fin g), oracleGateWeight (p.lines k).op = 1 → P (.gate k) →
      (∀ (j : Fin (Unbounded.extSignature.Arity (p.lines k).op)) (y : BitString n),
        p.trace (Unbounded.extInterpretation O.slice) (ρ.fill y) ((p.lines k).wires j) =
          (hardwireProgram p a).trace Unbounded.interpretation (ρ.fill y) ((p.lines k).wires j)) →
      ∀ y : BitString n,
        O.slice (Unbounded.extSignature.Arity (p.lines k).op)
          (fun j => p.trace (Unbounded.extInterpretation O.slice) (ρ.fill y)
            ((p.lines k).wires j)) = a k) :
    ∀ w : Wire n g, P w → ∀ y : BitString n,
      p.trace (Unbounded.extInterpretation O.slice) (ρ.fill y) w =
        (hardwireProgram p a).trace Unbounded.interpretation (ρ.fill y) w := by
  intro w
  refine p.wire_induction (P := fun w => P w → ∀ y : BitString n,
      p.trace (Unbounded.extInterpretation O.slice) (ρ.fill y) w =
        (hardwireProgram p a).trace Unbounded.interpretation (ρ.fill y) w)
    (fun _ _ _ => rfl) (fun k ih hk y => ?_) w
  have ih_arg : ∀ (j : Fin (Unbounded.extSignature.Arity (p.lines k).op)) (y' : BitString n),
      p.trace (Unbounded.extInterpretation O.slice) (ρ.fill y') ((p.lines k).wires j) =
        (hardwireProgram p a).trace Unbounded.interpretation (ρ.fill y') ((p.lines k).wires j) :=
    fun j y' => ih j (hP_down k j hk) y'
  by_cases hgate : oracleGateWeight (p.lines k).op = 1
  · have hex_gate : ∃ m, (p.lines k).op = .gate m := by
      cases hop : (p.lines k).op with
      | ac op => simp [oracleGateWeight, hop] at hgate
      | gate m => exact ⟨m, rfl⟩
    obtain ⟨m, hm⟩ := hex_gate
    change p.trace (Unbounded.extInterpretation O.slice) (ρ.fill y) (.gate k) =
      (hardwireProgram p a).eval Unbounded.interpretation (ρ.fill y) k
    rw [eval_hardwireProgram_of_gate p a (ρ.fill y) hm, Program.trace_gate,
      extInterpretation_eq_slice_of_gate O (p.lines k) hgate]
    exact hgate_eq k hgate hk ih_arg y
  · rw [Program.trace_gate, Program.trace_gate, lines_hardwireProgram]
    have ih_y := fun j => (ih_arg j y).symm
    generalize p.lines k = l at hgate ih_y ⊢
    rcases l with ⟨op, wires⟩
    cases op with
    | ac op => exact (eval_line_hardwire_ac (a k) op wires _ _ O ih_y).symm
    | gate m => simp [oracleGateWeight] at hgate

/-- Shared query-gap summation helper converting a per-arity bound into the sum hypothesis of
`exists_threshold_oracle_const_on_queries`. Shared by adaptive and non-adaptive bounds. -/
private theorem gap_sum_le_of_card_le {ι : Type*} [Fintype ι]
    (M : ι → ℕ) {K B ℓ₀ : ℕ} {s₁ s₂ : ℕ → ℕ}
    (hs_le : ∀ m, s₁ m ≤ s₂ m) (hcard : Fintype.card ι ≤ K)
    (hgap : ∀ m : ℕ, (∃ u : ι, M u = 2 ^ m) →
      s₁ m + K * ((B * 2 ^ m) / ℓ₀) * (2 * m + 3) ≤ s₂ m) (m : ℕ) :
    s₁ m + ∑ u ∈ (univ : Finset ι).filter (fun u => M u = 2 ^ m),
      ((B * M u) / ℓ₀) * (2 * m + 3) ≤ s₂ m := by
  set Um := (univ : Finset ι).filter (fun u => M u = 2 ^ m)
  by_cases hne : Um.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hsum_le : ∑ u ∈ Um, ((B * M u) / ℓ₀) * (2 * m + 3) ≤
        K * ((B * 2 ^ m) / ℓ₀) * (2 * m + 3) := by
      calc ∑ u ∈ Um, ((B * M u) / ℓ₀) * (2 * m + 3)
          = ∑ _u ∈ Um, ((B * 2 ^ m) / ℓ₀) * (2 * m + 3) :=
            sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]
        _ = #Um * (((B * 2 ^ m) / ℓ₀) * (2 * m + 3)) := by rw [sum_const, smul_eq_mul]
        _ ≤ K * (((B * 2 ^ m) / ℓ₀) * (2 * m + 3)) :=
            Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simpa using hcard))
        _ = K * ((B * 2 ^ m) / ℓ₀) * (2 * m + 3) := by ring
    exact (Nat.add_le_add_left hsum_le (s₁ m)).trans (hgap m ⟨u₀, (mem_filter.1 hu₀).2⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, sum_empty, add_zero]
    exact hs_le m

/-- Shared adaptive switching core: given an adaptive `AC⁰` oracle circuit `C` with at most `q`
oracle gates (`2 ≤ s`, `2 ^ q * C.size < 2 ^ s`, `s * (16 * s + 1) ^ d ≤ n`), if every
bounded-variation family of live queries induced by the hardwired transcripts admits a `valid`
oracle `O` that is constant on every query, then some such oracle defeats `C` on `parity n`. -/
private theorem exists_adaptive_oracle_not_computes_parity {n d q s : ℕ}
    (C : Circuit Unbounded.extSignature n 1)
    (hdepth : C.depth ≤ d)
    (hq : C.program.cost oracleGateWeight ≤ q)
    (hs2 : 2 ≤ s)
    (hsize : 2 ^ q * C.size < 2 ^ s)
    (hn : s * (16 * s + 1) ^ d ≤ n)
    {α : Type*} (valid : α → Language Bool → Prop)
    (hchoose :
      ∀ (Qidx : Finset (Fin C.size)),
        #Qidx ≤ q →
        (∀ k ∈ Qidx, oracleGateWeight (C.program.lines k).op = 1 ∧ C.program.depths k ≤ d) →
        ∀ (Q : (u : (Qidx → Bool) × Qidx) → BitString n →
            BitString (Unbounded.extSignature.Arity (C.program.lines u.2.val).op)),
          (∀ u : (Qidx → Bool) × Qidx,
            #{j : Fin (Unbounded.extSignature.Arity (C.program.lines u.2.val).op) |
              ∃ y₁ y₂, Q u y₁ j ≠ Q u y₂ j} ≤
              ((q * 2 ^ q +
                  1) * Unbounded.extSignature.Arity (C.program.lines u.2.val).op * s * s) /
                (n / (16 * s + 1) ^ d)) →
          ∃ (a : α) (O : Language Bool), valid a O ∧
            ∀ (u : (Qidx → Bool) × Qidx) (y₁ y₂ : BitString n),
              O.slice (Unbounded.extSignature.Arity (C.program.lines u.2.val).op) (Q u y₁) =
                O.slice (Unbounded.extSignature.Arity (C.program.lines u.2.val).op) (Q u y₂)) :
    ∃ (a : α) (O : Language Bool), valid a O ∧
      ¬ C.Computes (Unbounded.extInterpretation O.slice) (single (parity n)) := by
  classical
  set g := C.size
  set Qidx : Finset (Fin g) :=
    {k : Fin g | oracleGateWeight (C.program.lines k).op = 1 ∧ C.program.depths k ≤ d}
  have hQcard : #Qidx ≤ q := by
    calc #Qidx ≤ #{k : Fin g | oracleGateWeight (C.program.lines k).op = 1} :=
          card_le_card fun k hk => mem_filter.2 ⟨mem_univ k, (mem_filter.1 hk).2.1⟩
      _ = C.program.cost oracleGateWeight := (cost_oracleGateWeight_eq_card C.program).symm
      _ ≤ q := hq
  have hQmem : ∀ k ∈ Qidx, oracleGateWeight (C.program.lines k).op = 1 ∧ C.program.depths k ≤ d :=
    fun k hk => (mem_filter.1 hk).2
  let extA (a : Qidx → Bool) : Fin g → Bool :=
    fun k => if hk : k ∈ Qidx then a ⟨k, hk⟩ else false
  let prog (a : Qidx → Bool) : Program Unbounded.signature n g :=
    hardwireProgram C.program (extA a)
  set ℓ₀ := n / (16 * s + 1) ^ d
  have hsℓ₀ : s ≤ ℓ₀ := Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hn
  have hℓ₀pos : 0 < ℓ₀ := lt_of_lt_of_le (by omega : 0 < s) hsℓ₀
  have hcard_trans : Fintype.card (Qidx → Bool) * g < 2 ^ s := by
    have h2 : Fintype.card (Qidx → Bool) ≤ 2 ^ q := by
      simpa [Fintype.card_bool] using Nat.pow_le_pow_right two_pos hQcard
    exact (Nat.mul_le_mul_right g h2).trans_lt hsize
  obtain ⟨ρ₀, hρ₀free, hρ₀shallow⟩ :=
    exists_hardwire_shallow_restriction C.program extA hs2 hcard_trans hn
  let ι := (Qidx → Bool) × Qidx
  let M (u : ι) : ℕ := Unbounded.extSignature.Arity (C.program.lines u.2.val).op
  let F (u : ι) (j : Fin (M u)) (x : BitString n) : Bool :=
    (prog u.1).trace Unbounded.interpretation x ((C.program.lines u.2.val).wires j)
  have hFshallow (u : ι) (j : Fin (M u)) : Shallow s ρ₀ (F u j) :=
    hρ₀shallow u.1 ((C.program.lines u.2.val).wires j)
      (by have := C.program.wireDepths_lines_lt u.2.val j
          have := (hQmem u.2.val u.2.property).2
          omega)
  obtain ⟨ρ, hρext, hρbound⟩ := exists_extension_nonConst_le (ρ₀ := ρ₀) (ℓ := s) (s := s)
    (hρ₀free.symm ▸ hsℓ₀) (by omega) (by omega) M F hFshallow
  obtain ⟨hρ_extends, hρ_free⟩ := PartialAssignment.mem_extensions.1 hρext
  let Q (u : ι) (y : BitString n) : BitString (M u) := fun j => F u j (ρ.fill y)
  have hcardι : Fintype.card ι ≤ q * 2 ^ q := by
    dsimp only [ι]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, mul_comm]
    exact Nat.mul_le_mul hQcard (Nat.pow_le_pow_right two_pos hQcard)
  have hr_bound (u : ι) :
      #{j : Fin (M u) | ∃ y₁ y₂, Q u y₁ j ≠ Q u y₂ j} ≤ ((q * 2 ^ q + 1) * M u * s * s) / ℓ₀ := by
    refine (Nat.le_div_iff_mul_le hℓ₀pos).2 ?_
    have h1 := hρbound u
    rw [hρ₀free, mul_comm] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcardι 1))))
  obtain ⟨a, O, hOvalid, hOconst⟩ := hchoose Qidx hQcard hQmem Q hr_bound
  refine ⟨a, O, hOvalid, fun hcomp => ?_⟩
  let y₀ : BitString n := fun _ => false
  let astar : Qidx → Bool :=
    fun k => C.program.eval (Unbounded.extInterpretation O.slice) (ρ.fill y₀) k.val
  have hagree := trace_eq_hardwireProgram_of_const C.program (extA astar) O ρ
    (fun w => C.program.wireDepths w ≤ d)
    (fun k j hk => by
      rw [Program.wireDepths_gateWire] at hk
      have := C.program.wireDepths_lines_lt k j
      omega)
    (fun k hgate hk ih_arg y => by
      rw [Program.wireDepths_gateWire] at hk
      have hkQ : k ∈ Qidx := mem_filter.2 ⟨mem_univ k, hgate, hk⟩
      dsimp only [extA]
      rw [dite_eq_left hkQ]
      dsimp only [astar]
      change O.slice _ _ =
        C.program.trace (Unbounded.extInterpretation O.slice) (ρ.fill y₀) (.gate k)
      rw [Program.trace_gate, extInterpretation_eq_slice_of_gate O (C.program.lines k) hgate]
      have hvec (y' : BitString n) :
          (fun j => C.program.trace (Unbounded.extInterpretation O.slice) (ρ.fill y')
            ((C.program.lines k).wires j)) = Q (astar, ⟨k, hkQ⟩) y' :=
        funext fun j => ih_arg j y'
      rw [hvec y, hvec y₀]
      exact hOconst (astar, ⟨k, hkQ⟩) y y₀)
  have hout_shallow : Shallow s ρ fun x =>
      (prog astar).trace Unbounded.interpretation x (C.outputs 0) :=
    (hρ₀shallow astar (C.outputs 0) ((C.outputDepths_le_depth 0).trans hdepth)).mono hρ_extends
  have hpar_eq : (fun y => (prog astar).trace Unbounded.interpretation (ρ.fill y) (C.outputs 0)) =
      fun y => parity n (ρ.fill y) := funext fun y => by
    rw [← hagree (C.outputs 0) ((C.outputDepths_le_depth 0).trans hdepth) y]
    exact congrFun (hcomp (ρ.fill y)) 0
  exact not_shallow_parity (s := s) (ρ := ρ) (by omega)
    (by unfold Shallow at hout_shallow ⊢; rwa [hpar_eq] at hout_shallow)

/-- **Finite Adaptive `q`-Query `AC⁰` Non-Hardness of `GapMCSP` (threshold-oracle form)**:
any adaptive `AC⁰` oracle circuit `C` of depth at most `d`, size `C.size`, and at most `q` oracle
gates (`2 ≤ s`, `2 ^ q * C.size < 2 ^ s`, `s * (16 * s + 1) ^ d ≤ n`) whose live power-of-two
queries satisfy the Lipschitz-pigeonhole gap condition fails to compute `parity n` for some
threshold oracle `GapMCSP.yesSet τ` with `s₁ m ≤ τ m ≤ s₂ m` for every `m`. -/
theorem exists_threshold_not_computes_parity_adaptive {n d q s : ℕ}
    {s₁ s₂ : ℕ → ℕ} (hs_le : ∀ m, s₁ m ≤ s₂ m)
    (C : Circuit Unbounded.extSignature n 1)
    (hdepth : C.depth ≤ d)
    (hq : C.program.cost oracleGateWeight ≤ q)
    (hs2 : 2 ≤ s)
    (hsize : 2 ^ q * C.size < 2 ^ s)
    (hn : s * (16 * s + 1) ^ d ≤ n)
    (hgap : ∀ m : ℕ,
      (∃ k : Fin C.size, C.program.depths k ≤ d ∧ (C.program.lines k).op = .gate (2 ^ m)) →
        s₁ m + (q * 2 ^ q) *
          (((q * 2 ^ q + 1) * 2 ^ m * s * s) / (n / (16 * s + 1) ^ d)) * (2 * m + 3) ≤ s₂ m) :
    ∃ τ : ℕ → ℕ, (∀ m, s₁ m ≤ τ m ∧ τ m ≤ s₂ m) ∧
      ¬ C.Computes (Unbounded.extInterpretation (GapMCSP.yesSet τ).slice) (single (parity n)) := by
  classical
  obtain ⟨τ, _, ⟨hτ, rfl⟩, hnot⟩ := exists_adaptive_oracle_not_computes_parity C hdepth hq hs2 hsize
    hn (fun τ O => (∀ m, s₁ m ≤ τ m ∧ τ m ≤ s₂ m) ∧ O = GapMCSP.yesSet τ) fun Qidx hQcard hQmem Q
      hr_bound => by
    let ι := (Qidx → Bool) × Qidx
    let M (u : ι) : ℕ := Unbounded.extSignature.Arity (C.program.lines u.2.val).op
    let B := (q * 2 ^ q + 1) * s * s
    have hcardι : Fintype.card ι ≤ q * 2 ^ q := by
      dsimp only [ι]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, mul_comm]
      exact Nat.mul_le_mul hQcard (Nat.pow_le_pow_right two_pos hQcard)
    have hgap_sum := gap_sum_le_of_card_le M (B := B) (ℓ₀ := n / (16 * s + 1) ^ d)
      hs_le hcardι fun m ⟨u₀, hMu₀⟩ => by
        have hgate_u₀ : ∃ k : Fin C.size, C.program.depths k ≤ d ∧
            (C.program.lines k).op = .gate (2 ^ m) := by
          refine ⟨u₀.2.val, (hQmem u₀.2.val u₀.2.property).2, ?_⟩
          have his := (hQmem u₀.2.val u₀.2.property).1
          cases hop : (C.program.lines u₀.2.val).op with
          | ac op => simp [oracleGateWeight, hop] at his
          | gate m' => simp only [M, hop] at hMu₀; simp [hMu₀]
        simpa only [show B * 2 ^ m = (q * 2 ^ q + 1) * 2 ^ m * s * s by dsimp only [B]; ring] using
          hgap m hgate_u₀
    obtain ⟨τ, hτ, hτconst⟩ := exists_threshold_oracle_const_on_queries M Q
      (fun u => (B * M u) / (n / (16 * s + 1) ^ d))
      (fun u => by
        simpa only [show B * M u = (q * 2 ^ q + 1) * M u * s * s by dsimp only [B]; ring] using
          hr_bound u)
      hs_le hgap_sum
    exact ⟨τ, GapMCSP.yesSet τ, ⟨hτ, rfl⟩, hτconst⟩
  exact ⟨τ, hτ, hnot⟩

/-- **Finite Adaptive `q`-Query `AC⁰` Non-Hardness of `GapMCSP`**:
any adaptive `AC⁰` oracle circuit `C` of depth at most `d`, size `C.size`, and at most `q` oracle
gates (`2 ≤ s`, `2 ^ q * C.size < 2 ^ s`, `s * (16 * s + 1) ^ d ≤ n`) whose live power-of-two
queries satisfy the Lipschitz-pigeonhole gap condition fails to compute `parity n` for some valid
`GapMCSP[s₁, s₂]` oracle `O`. -/
theorem exists_validGapMCSPOracle_not_computes_parity_adaptive {n d q s : ℕ}
    {s₁ s₂ : ℕ → ℕ} (hs_le : ∀ m, s₁ m ≤ s₂ m)
    (C : Circuit Unbounded.extSignature n 1)
    (hdepth : C.depth ≤ d)
    (hq : C.program.cost oracleGateWeight ≤ q)
    (hs2 : 2 ≤ s)
    (hsize : 2 ^ q * C.size < 2 ^ s)
    (hn : s * (16 * s + 1) ^ d ≤ n)
    (hgap : ∀ m : ℕ,
      (∃ k : Fin C.size, C.program.depths k ≤ d ∧ (C.program.lines k).op = .gate (2 ^ m)) →
        s₁ m + (q * 2 ^ q) *
          (((q * 2 ^ q + 1) * 2 ^ m * s * s) / (n / (16 * s + 1) ^ d)) * (2 * m + 3) ≤ s₂ m) :
    ∃ O : Language Bool, ValidGapMCSPOracle s₁ s₂ O ∧
      ¬ C.Computes (Unbounded.extInterpretation O.slice) (single (parity n)) := by
  obtain ⟨τ, hτ, hnot⟩ :=
    exists_threshold_not_computes_parity_adaptive hs_le C hdepth hq hs2 hsize hn hgap
  exact ⟨GapMCSP.yesSet τ, validGapMCSPOracle_yesSet (fun m => (hτ m).1) (fun m => (hτ m).2), hnot⟩

/-- Håstad's parity lower bound restricted to a subcube: no `Unbounded.signature` circuit of
depth `≤ d` and size `C.size + 3 < 2 ^ s` computes `parity n` on a subcube `ρ` with
`ℓ = s * (16 * s + 1) ^ (d + 2)` free variables. -/
private theorem not_computes_parity_on_subcube {n d s ℓ : ℕ}
    (C : Circuit Unbounded.signature n 1) (ρ : PartialAssignment (Fin n))
    (hfree : #ρ.free = ℓ) (hdepth : C.depth ≤ d) (hs2 : 2 ≤ s)
    (hsize : C.size + 3 < 2 ^ s) (hℓ : s * (16 * s + 1) ^ (d + 2) ≤ ℓ)
    (hcomp : ∀ y : BitString n,
      C.eval Unbounded.interpretation (ρ.fill y) 0 = parity n (ρ.fill y)) :
    False := by
  let iso : Fin ℓ ≃o ρ.free := ρ.free.orderIsoOfFin hfree
  let sub : Fin n → Fin ℓ ⊕ Bool := fun i =>
    if hi : i ∈ ρ.free then .inl (iso.symm ⟨i, hi⟩) else .inr ((ρ i).getD false)
  let b : Bool := parityOn ρ.support fun i => (ρ i).getD false
  have hsub_fill (z : BitString ℓ) : ∃ y : BitString n, substitute sub z = ρ.fill y := by
    refine ⟨fun i => if hi : i ∈ ρ.free then z (iso.symm ⟨i, hi⟩) else false, funext fun i => ?_⟩
    by_cases hi : i ∈ ρ.free
    · rw [PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.1 hi)]
      simp only [sub, substitute, dite_eq_left hi, Sum.elim_inl]
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun h => hi (PartialAssignment.mem_free.2 h)
      rw [PartialAssignment.fill_of_eq_some hc]
      simp only [sub, substitute, dite_eq_right hi, Sum.elim_inr, id_eq, hc, Option.getD_some]
  have hsub_par (z : BitString ℓ) : parity n (substitute sub z) = (parity ℓ z != b) := by
    have huniv : (univ : Finset (Fin n)) = ρ.free ∪ ρ.support := by
      rw [← PartialAssignment.compl_free, Finset.union_compl]
    have hdisj : Disjoint ρ.free ρ.support := by
      rw [← PartialAssignment.compl_free]
      exact disjoint_compl_right
    have hfree_eq : parityOn ρ.free (substitute sub z) = parity ℓ z := by
      rw [parityOn_eq_sum, parity, parityOn_eq_sum]
      refine (Finset.sum_bij (fun (j : Fin ℓ) _ => (iso j).val) (fun j _ => (iso j).property)
        (fun j₁ _ j₂ _ h => iso.injective (Subtype.ext h))
        (fun i hi => ⟨iso.symm ⟨i, hi⟩, mem_univ _, congrArg Subtype.val (iso.apply_symm_apply _)⟩)
        fun j _ => ?_).symm
      simp only [sub, substitute, (iso j).property, ↓reduceDIte, Sum.elim_inl]
      exact congrArg z (iso.symm_apply_apply j).symm
    have hsupp_eq : parityOn ρ.support (substitute sub z) = b := parityOn_congr fun i hi => by
      have hnot : i ∉ ρ.free := fun hmem => by
        have := PartialAssignment.mem_support.1 hi
        rw [PartialAssignment.mem_free.1 hmem] at this
        simp at this
      simp only [sub, substitute, dite_eq_right hnot, Sum.elim_inr, id_eq]
    rw [parity, huniv, parityOn_union hdisj, hfree_eq, hsupp_eq, Bool.bne_eq_xor]
  let Csub : Circuit Unbounded.signature ℓ 1 :=
    C.comp ((substituteCircuit sub).mapOp Unbounded.deMorganToUnbounded)
  let Cfinal : Circuit Unbounded.signature ℓ 1 :=
    if b then Unbounded.notCircuit (Signature.Hom.id _) Csub else Csub
  have hCsub_eval (z : BitString ℓ) :
      Csub.eval Unbounded.interpretation z 0 = (parity ℓ z != b) := by
    obtain ⟨y, hy⟩ := hsub_fill z
    rw [Circuit.eval_comp, Circuit.eval_mapOp (I := Boolean.interpretation), eval_substituteCircuit,
      hy, hcomp y, ← hy, hsub_par z]
  have hCfinal_comp : Cfinal.Computes Unbounded.interpretation (single (parity ℓ)) := fun z =>
    funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim j 0
      cases hb : b
      · simpa only [Cfinal, hb, Bool.false_eq_true, ↓reduceIte, single, Bool.bne_false] using
          hCsub_eval z
      · simpa only [Cfinal, hb, ↓reduceIte, Unbounded.eval_notCircuit, single, Bool.bne_true,
          Bool.not_not] using congrArg Bool.not (hCsub_eval z)
  have hCfinal_size : Cfinal.size ≤ C.size + 3 := by
    have hsub : Csub.size = C.size + 2 := by
      simp only [Csub, Circuit.size_comp, Circuit.size_mapOp, size_substituteCircuit]
      omega
    cases hb : b <;> simp [Cfinal, hb, hsub]
  have hCfinal_depth : Cfinal.depth ≤ d + 2 := by
    have hsub : Csub.depth ≤ d + 1 := by
      refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hdepth ?_)
      rw [Circuit.depth_mapOp]
      exact depth_substituteCircuit_le sub
    cases hb : b
    · simpa [Cfinal, hb] using hsub.trans (Nat.le_succ _)
    · simpa [Cfinal, hb] using (Unbounded.depth_notCircuit_le Csub).trans (by omega)
  have hhastad := Unbounded.two_pow_le_size_of_computes_parity hCfinal_comp hs2
    ((Nat.mul_le_mul_left s (Nat.pow_le_pow_right (by omega) hCfinal_depth)).trans hℓ)
  omega

/-- **Finite Non-Adaptive `q`-Query `AC⁰` Non-Hardness of `GapMCSP` (threshold-oracle form)**:
any non-adaptive (`C.depthWith oracleGateWeight ≤ 1`) `AC⁰` oracle circuit `C` of depth at most
`d`, size `C.size`, and at most `q` oracle gates (`2 ≤ s`, `C.size + 3 < 2 ^ s`,
`s * (16 * s + 1) ^ (2 * d + 2) ≤ n`) whose live power-of-two queries satisfy the
Lipschitz-pigeonhole gap condition (with only a polynomial `q * (q + 1)` dependence on `q`,
independent of `2 ^ q`) fails to compute `parity n` for some threshold oracle `GapMCSP.yesSet τ`
with `s₁ m ≤ τ m ≤ s₂ m` for every `m`. -/
theorem exists_threshold_not_computes_parity_nonAdaptive {n d q s : ℕ}
    {s₁ s₂ : ℕ → ℕ} (hs_le : ∀ m, s₁ m ≤ s₂ m)
    (C : Circuit Unbounded.extSignature n 1)
    (hdepth : C.depth ≤ d)
    (hnonad : C.depthWith oracleGateWeight ≤ 1)
    (hq : C.program.cost oracleGateWeight ≤ q)
    (hs2 : 2 ≤ s)
    (hsize : C.size + 3 < 2 ^ s)
    (hn : s * (16 * s + 1) ^ (2 * d + 2) ≤ n)
    (hgap : ∀ m : ℕ,
      (∃ k : Fin C.size, C.program.depths k ≤ d ∧
          C.program.depthsWith oracleGateWeight k ≤ 1 ∧
          (C.program.lines k).op = .gate (2 ^ m)) →
        s₁ m + q *
          (((q + 1) * 2 ^ m * s * (s * (16 * s + 1) ^ (d + 2))) / (n / (16 * s + 1) ^ d)) *
            (2 * m + 3) ≤ s₂ m) :
    ∃ τ : ℕ → ℕ, (∀ m, s₁ m ≤ τ m ∧ τ m ≤ s₂ m) ∧
      ¬ C.Computes (Unbounded.extInterpretation (GapMCSP.yesSet τ).slice) (single (parity n)) := by
  classical
  set g := C.size
  set Qidx : Finset (Fin g) :=
    {k : Fin g | oracleGateWeight (C.program.lines k).op = 1 ∧
      C.program.depths k ≤ d ∧ C.program.depthsWith oracleGateWeight k ≤ 1}
  have hQcard : #Qidx ≤ q := by
    calc #Qidx ≤ #{k : Fin g | oracleGateWeight (C.program.lines k).op = 1} :=
          card_le_card fun k hk => mem_filter.2 ⟨mem_univ k, (mem_filter.1 hk).2.1⟩
      _ = C.program.cost oracleGateWeight := (cost_oracleGateWeight_eq_card C.program).symm
      _ ≤ q := hq
  let pBot : Program Unbounded.signature n g := hardwireProgram C.program (fun _ => false)
  set ℓ₀ := n / (16 * s + 1) ^ d
  set ℓ := s * (16 * s + 1) ^ (d + 2)
  have hℓ_le_ℓ₀ : ℓ ≤ ℓ₀ := (Nat.le_div_iff_mul_le (by positivity)).2 <| by
    calc ℓ * (16 * s + 1) ^ d = s * ((16 * s + 1) ^ (d + 2) * (16 * s + 1) ^ d) := by
          dsimp only [ℓ]; ring
      _ = s * (16 * s + 1) ^ (2 * d + 2) := by rw [← pow_add, show d + 2 + d = 2 * d + 2 by omega]
      _ ≤ n := hn
  have hsℓ : s ≤ ℓ := Nat.le_mul_of_pos_right s (by positivity)
  have hnd : s * (16 * s + 1) ^ d ≤ n :=
    (Nat.mul_le_mul_left s (Nat.pow_le_pow_right (by omega) (by omega))).trans hn
  have hℓ₀pos : 0 < ℓ₀ := lt_of_lt_of_le (by omega : 0 < s) (hsℓ.trans hℓ_le_ℓ₀)
  obtain ⟨ρ₀, hρ₀free, hρ₀shallow⟩ := exists_hardwire_shallow_restriction C.program
    (fun (_ : Unit) _ => false) hs2 (by simpa using (by omega : g < 2 ^ s)) hnd
  let M (u : Qidx) : ℕ := Unbounded.extSignature.Arity (C.program.lines u.val).op
  let F (u : Qidx) (j : Fin (M u)) (x : BitString n) : Bool :=
    pBot.trace Unbounded.interpretation x ((C.program.lines u.val).wires j)
  obtain ⟨ρ, hρext, hρbound⟩ := exists_extension_nonConst_le (ρ₀ := ρ₀) (ℓ := ℓ) (s := s)
    (hρ₀free.symm ▸ hℓ_le_ℓ₀) (by omega) (by omega) M F fun u j =>
      hρ₀shallow () ((C.program.lines u.val).wires j)
        (by have := C.program.wireDepths_lines_lt u.val j
            have := (mem_filter.1 u.property).2.2.1; omega)
  obtain ⟨-, hρ_free⟩ := PartialAssignment.mem_extensions.1 hρext
  let Q (u : Qidx) (y : BitString n) : BitString (M u) := fun j => F u j (ρ.fill y)
  let B := (q + 1) * s * ℓ
  have hcardQ : Fintype.card Qidx ≤ q := by simpa only [Fintype.card_coe] using hQcard
  have hr_bound (u : Qidx) : #{j : Fin (M u) | ∃ y₁ y₂, Q u y₁ j ≠ Q u y₂ j} ≤ (B * M u) / ℓ₀ := by
    refine (Nat.le_div_iff_mul_le hℓ₀pos).2 ?_
    have h1 := hρbound u
    rw [hρ₀free, mul_comm] at h1
    refine h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcardQ 1)))) (by dsimp only [B]; ring))
  have hgap_sum := gap_sum_le_of_card_le M (B := B) (ℓ₀ := ℓ₀) hs_le hcardQ fun m ⟨u₀, hMu₀⟩ => by
    have hgate_u₀ : ∃ k : Fin g, C.program.depths k ≤ d ∧
        C.program.depthsWith oracleGateWeight k ≤ 1 ∧ (C.program.lines k).op = .gate (2 ^ m) := by
      refine ⟨u₀.val, (mem_filter.1 u₀.property).2.2.1, (mem_filter.1 u₀.property).2.2.2, ?_⟩
      have his := (mem_filter.1 u₀.property).2.1
      cases hop : (C.program.lines u₀.val).op with
      | ac op => simp [oracleGateWeight, hop] at his
      | gate m' => simp only [M, hop] at hMu₀; simp [hMu₀]
    simpa only [show B * 2 ^ m = (q + 1) * 2 ^ m * s * ℓ by dsimp only [B]; ring] using
      hgap m hgate_u₀
  obtain ⟨τ, hτ, hτconst⟩ := exists_threshold_oracle_const_on_queries M Q
    (fun u => (B * M u) / ℓ₀) hr_bound hs_le hgap_sum
  set O : Language Bool := GapMCSP.yesSet τ
  refine ⟨τ, hτ, fun hcomp => ?_⟩
  let y₀ : BitString n := fun _ => false
  let astar : Fin g → Bool :=
    fun k => C.program.eval (Unbounded.extInterpretation O.slice) (ρ.fill y₀) k
  let Cplain : Circuit Unbounded.signature n 1 := ⟨hardwireProgram C.program astar, C.outputs⟩
  have hplain_eq := trace_eq_hardwireProgram_of_const C.program astar O ρ
    (fun w => C.program.wireDepths w ≤ d ∧ C.program.wireDepthsWith oracleGateWeight w ≤ 1)
    (fun k j ⟨hk, hko⟩ => by
      rw [Program.wireDepths_gateWire] at hk
      rw [Program.wireDepthsWith_gateWire] at hko
      have h1 := C.program.wireDepths_lines_lt k j
      have h2 := C.program.wireDepthsWith_lines_add_le oracleGateWeight k j
      exact ⟨by omega, by omega⟩)
    (fun k hgate ⟨hk, hko⟩ _ y => by
      rw [Program.wireDepths_gateWire] at hk
      rw [Program.wireDepthsWith_gateWire] at hko
      have hkQ : k ∈ Qidx := mem_filter.2 ⟨mem_univ k, hgate, hk, hko⟩
      dsimp only [astar]
      change O.slice _ _ =
        C.program.trace (Unbounded.extInterpretation O.slice) (ρ.fill y₀) (.gate k)
      rw [Program.trace_gate, extInterpretation_eq_slice_of_gate O (C.program.lines k) hgate]
      have hvec (y' : BitString n) :
          (fun j => C.program.trace (Unbounded.extInterpretation O.slice) (ρ.fill y')
            ((C.program.lines k).wires j)) = Q ⟨k, hkQ⟩ y' := funext fun j =>
        (trace_hardwireProgram_eq_of_oracleDepth_zero C.program (fun _ => false) O (ρ.fill y') _
          (by have := C.program.wireDepthsWith_lines_add_le oracleGateWeight k j; omega)).symm
      rw [hvec y, hvec y₀]
      exact hτconst ⟨k, hkQ⟩ y y₀)
  have hCplain_depth : Cplain.depth ≤ d := by
    rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
    intro j
    rw [Program.wireDepthsWith_one]
    exact (wireDepths_hardwireProgram_le C.program astar (C.outputs j)).trans
      ((C.outputDepths_le_depth j).trans hdepth)
  refine not_computes_parity_on_subcube Cplain ρ hρ_free hCplain_depth hs2 hsize le_rfl fun y => ?_
  change Cplain.program.trace Unbounded.interpretation (ρ.fill y) (C.outputs 0) = _
  rw [← hplain_eq (C.outputs 0) ⟨(C.outputDepths_le_depth 0).trans hdepth,
    (C.wireDepthsWith_outputs_le_depthWith oracleGateWeight 0).trans hnonad⟩ y]
  exact congrFun (hcomp (ρ.fill y)) 0

/-- **Finite Non-Adaptive `q`-Query `AC⁰` Non-Hardness of `GapMCSP`**:
any non-adaptive (`C.depthWith oracleGateWeight ≤ 1`) `AC⁰` oracle circuit `C` of depth at most
`d`, size `C.size`, and at most `q` oracle gates (`2 ≤ s`, `C.size + 3 < 2 ^ s`,
`s * (16 * s + 1) ^ (2 * d + 2) ≤ n`) whose live power-of-two queries satisfy the
Lipschitz-pigeonhole gap condition fails to compute `parity n` for some valid `GapMCSP[s₁, s₂]`
oracle `O`. -/
theorem exists_validGapMCSPOracle_not_computes_parity_nonAdaptive {n d q s : ℕ}
    {s₁ s₂ : ℕ → ℕ} (hs_le : ∀ m, s₁ m ≤ s₂ m)
    (C : Circuit Unbounded.extSignature n 1)
    (hdepth : C.depth ≤ d)
    (hnonad : C.depthWith oracleGateWeight ≤ 1)
    (hq : C.program.cost oracleGateWeight ≤ q)
    (hs2 : 2 ≤ s)
    (hsize : C.size + 3 < 2 ^ s)
    (hn : s * (16 * s + 1) ^ (2 * d + 2) ≤ n)
    (hgap : ∀ m : ℕ,
      (∃ k : Fin C.size, C.program.depths k ≤ d ∧
          C.program.depthsWith oracleGateWeight k ≤ 1 ∧
          (C.program.lines k).op = .gate (2 ^ m)) →
        s₁ m + q *
          (((q + 1) * 2 ^ m * s * (s * (16 * s + 1) ^ (d + 2))) / (n / (16 * s + 1) ^ d)) *
            (2 * m + 3) ≤ s₂ m) :
    ∃ O : Language Bool, ValidGapMCSPOracle s₁ s₂ O ∧
      ¬ C.Computes (Unbounded.extInterpretation O.slice) (single (parity n)) := by
  obtain ⟨τ, hτ, hnot⟩ :=
    exists_threshold_not_computes_parity_nonAdaptive hs_le C hdepth hnonad hq hs2 hsize hn hgap
  exact ⟨GapMCSP.yesSet τ, validGapMCSPOracle_yesSet (fun m => (hτ m).1) (fun m => (hτ m).2), hnot⟩

/-! ### Section 5: Asymptotic Unconditional Non-Hardness Theorems -/

/-- For `k ≥ 1`, `Nat.log2 (2 ^ k + 1) ≤ k`. -/
private theorem log2_two_pow_add_one_le {k : ℕ} (hk : 1 ≤ k) : Nat.log2 (2 ^ k + 1) ≤ k := by
  have hlt : 2 ^ k + 1 < 2 ^ (k + 1) := by
    have h2 : 2 ≤ 2 ^ k := by simpa only [pow_one] using Nat.pow_le_pow_right two_pos hk
    rw [pow_succ]
    omega
  have := (Nat.log2_lt (by omega : 2 ^ k + 1 ≠ 0)).2 hlt
  omega

/-- Key arithmetic lemma turning a lower bound on `ℓ₀` into the Lipschitz-pigeonhole gap
inequality. -/
private theorem gap_of_mul_le_ell0 {s₁ s₂ A B M E ℓ₀ : ℕ}
    (hs : s₁ ≤ s₂) (hB : 0 < B) (hE : 0 < E) (hgap : M ≤ (s₂ - s₁) * E)
    (hℓ₀ : A * E * B ≤ ℓ₀) :
    s₁ + A * ((B * M) / ℓ₀) ≤ s₂ := by
  have h1 : (B * M) / ℓ₀ * (A * E * B) ≤ B * M :=
    (Nat.mul_le_mul_left _ hℓ₀).trans (Nat.div_mul_le_self (B * M) ℓ₀)
  have h2 : B * (A * ((B * M) / ℓ₀) * E) ≤ B * M := by
    calc B * (A * ((B * M) / ℓ₀) * E)
        = (B * M) / ℓ₀ * (A * E * B) := by ring
      _ ≤ B * M := h1
  have h3 : A * ((B * M) / ℓ₀) * E ≤ (s₂ - s₁) * E :=
    (Nat.le_of_mul_le_mul_left h2 hB).trans hgap
  have h4 : A * ((B * M) / ℓ₀) ≤ s₂ - s₁ := Nat.le_of_mul_le_mul_right h3 hE
  omega

/-- Shared asymptotic gap-discharge lemma: given `ℓ₀` exceeding both the small-arity threshold
`B * 2 ^ m₀` and the large-arity Lipschitz-gap threshold `Q * (2 * Mmax + 3) * (Mmax + 1) ^ a * B`,
every power-of-two query arity `m ≤ Mmax` meets the Lipschitz-pigeonhole gap bound. -/
private theorem gap_cond_of_ell0_bounds {s₁ s₂ : ℕ → ℕ} {a m₀ Mmax Q B ℓ₀ m : ℕ}
    (hs_le : s₁ m ≤ s₂ m) (hB : 0 < B) (hm_le : m ≤ Mmax)
    (hm₀ : ∀ m' ≥ m₀, 2 ^ m' ≤ (s₂ m' - s₁ m') * (m' + 1) ^ a)
    (hsmall : B * 2 ^ m₀ < ℓ₀)
    (hlarge : Q * (2 * Mmax + 3) * (Mmax + 1) ^ a * B ≤ ℓ₀) :
    s₁ m + Q * ((B * 2 ^ m) / ℓ₀) * (2 * m + 3) ≤ s₂ m := by
  by_cases hmlt : m < m₀
  · have hlt : B * 2 ^ m < ℓ₀ :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hmlt.le)).trans_lt hsmall
    rw [Nat.div_eq_of_lt hlt]
    simpa using hs_le
  · have hmul_le : Q * (2 * m + 3) * (m + 1) ^ a * B ≤ ℓ₀ := by
      refine le_trans ?_ hlarge
      have h1 : 2 * m + 3 ≤ 2 * Mmax + 3 := by omega
      have h2 : (m + 1) ^ a ≤ (Mmax + 1) ^ a := Nat.pow_le_pow_left (by omega) a
      gcongr
    have hres := gap_of_mul_le_ell0 hs_le hB (by positivity) (hm₀ m (by omega)) hmul_le
    simpa only [show Q * (B * 2 ^ m / ℓ₀) * (2 * m + 3) =
      (Q * (2 * m + 3)) * (B * 2 ^ m / ℓ₀) by ring] using hres

/-- Every polynomial `(n + 1) ^ c` is bounded by the quasipolynomial
`2 ^ ((Nat.log2 (n + 1) + 1) ^ (c + 1))`. -/
private theorem poly_le_quasipoly (c n : ℕ) :
    (n + 1) ^ c ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ (c + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [zero_add, one_pow]
    exact Nat.one_le_two_pow
  · have hlog1 : 1 ≤ Nat.log2 (n + 1) := (Nat.le_log2 (by omega)).2 (by omega)
    have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
    have h1 : (n + 1) ^ c ≤ 2 ^ (c * (Nat.log2 (n + 1) + 1)) := by
      calc (n + 1) ^ c ≤ (2 ^ (Nat.log2 (n + 1) + 1)) ^ c := Nat.pow_le_pow_left hlt.le c
        _ = 2 ^ (c * (Nat.log2 (n + 1) + 1)) := by rw [← pow_mul, mul_comm]
    have h2 : c * (Nat.log2 (n + 1) + 1) ≤ (Nat.log2 (n + 1) + 1) ^ (c + 1) := by
      have hc : c ≤ (Nat.log2 (n + 1) + 1) ^ c :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Nat.log2 (n + 1) + 1) c)
      calc c * (Nat.log2 (n + 1) + 1)
          ≤ (Nat.log2 (n + 1) + 1) ^ c * (Nat.log2 (n + 1) + 1) := Nat.mul_le_mul_right _ hc
        _ = (Nat.log2 (n + 1) + 1) ^ (c + 1) := (pow_succ _ _).symm
    exact h1.trans (Nat.pow_le_pow_right two_pos h2)

/-- **Unconditional Non-Hardness of `GapMCSP` under Constant-Query Adaptive Quasipolynomial `AC⁰`
Oracle Reductions** (original variant after `[AllenderIlangoVafa2021]`; via `[Hastad1986]`):
whenever `s₁ m ≤ s₂ m` for all `m` and `s₂ m - s₁ m ≥ 2 ^ m / (m + 1) ^ a` eventually, no
non-uniform constant-depth, quasipolynomial-size `Unbounded.extSignature` circuit family with
`O(1)` total oracle gates (`program.cost oracleGateWeight ≤ q`) and quasipolynomially bounded
query arities computes `parity` relative to every valid `GapMCSP[s₁, s₂]` oracle (under De Morgan
gate-count complexity). -/
theorem not_exists_adaptive_constQuery_quasipoly_AC0_parity_to_gapMCSP
    {s₁ s₂ : ℕ → ℕ} (hs_le : ∀ m, s₁ m ≤ s₂ m)
    (hgap : ∃ a m₀, ∀ m ≥ m₀, 2 ^ m ≤ (s₂ m - s₁ m) * (m + 1) ^ a) :
    ¬ ∃ (d c q : ℕ) (C : ∀ n, Circuit Unbounded.extSignature n 1),
        (∀ n, (C n).depth ≤ d ∧
          (C n).size ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ c) ∧
          (C n).program.cost oracleGateWeight ≤ q ∧
          ∀ k : Fin (C n).size,
            oracleQueryArity ((C n).program.lines k).op ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ c)) ∧
        ∀ O : Language Bool, ValidGapMCSPOracle s₁ s₂ O →
          ∀ n, (C n).Computes (Unbounded.extInterpretation O.slice) (single (parity n)) := by
  rintro ⟨d, c, q, C, hbound, hcomp⟩
  obtain ⟨a, m₀, hm₀⟩ := hgap
  let sFun (k : ℕ) : ℕ := q + (k + 1) ^ c + 2
  let Mmax (k : ℕ) : ℕ := (k + 1) ^ c
  let Bfun (k : ℕ) : ℕ := (q * 2 ^ q + 1) * sFun k * sFun k
  let Dfun (k : ℕ) : ℕ := (16 * sFun k + 1) ^ d
  let P (k : ℕ) : ℕ :=
    sFun k * Dfun k +
    (Bfun k * 2 ^ m₀ + 1) * Dfun k +
    ((q * 2 ^ q) * (2 * Mmax k + 3) * (Mmax k + 1) ^ a * Bfun k + 1) * Dfun k
  have hpoly : PolynomiallyBounded P := by
    unfold P Bfun Dfun Mmax sFun
    fun_prop
  obtain ⟨k, hPk, hk1⟩ := (hpoly.eventually_lt_two_pow.and (eventually_ge_atTop 1)).exists
  set n := 2 ^ k
  set s := sFun k
  have hlog : Nat.log2 (n + 1) ≤ k := log2_two_pow_add_one_le hk1
  have hlogpow : (Nat.log2 (n + 1) + 1) ^ c ≤ (k + 1) ^ c :=
    Nat.pow_le_pow_left (by omega) c
  obtain ⟨hCd, hCs, hCq, hCarity⟩ := hbound n
  have hs2 : 2 ≤ s := by dsimp only [s, sFun]; omega
  have hsize : 2 ^ q * (C n).size < 2 ^ s := by
    calc 2 ^ q * (C n).size
        ≤ 2 ^ q * 2 ^ ((Nat.log2 (n + 1) + 1) ^ c) := Nat.mul_le_mul_left _ hCs
      _ ≤ 2 ^ q * 2 ^ ((k + 1) ^ c) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hlogpow)
      _ = 2 ^ (q + (k + 1) ^ c) := (pow_add 2 q _).symm
      _ < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) (by dsimp only [s, sFun]; omega)
  have hDpos : 0 < Dfun k := by dsimp only [Dfun]; positivity
  have hn : s * (16 * s + 1) ^ d ≤ n := by
    have : s * Dfun k ≤ P k := by dsimp only [P, s]; omega
    exact this.trans hPk.le
  have hℓ₀_small : Bfun k * 2 ^ m₀ < n / Dfun k := by
    have h1 : (Bfun k * 2 ^ m₀ + 1) * Dfun k ≤ P k := by dsimp only [P]; omega
    have h2 : Bfun k * 2 ^ m₀ + 1 ≤ n / Dfun k :=
      (Nat.le_div_iff_mul_le hDpos).2 (h1.trans hPk.le)
    omega
  have hℓ₀_large :
      (q * 2 ^ q) * (2 * Mmax k + 3) * (Mmax k + 1) ^ a * Bfun k ≤ n / Dfun k := by
    have h1 : ((q * 2 ^ q) * (2 * Mmax k + 3) * (Mmax k + 1) ^ a * Bfun k + 1) * Dfun k ≤ P k := by
      dsimp only [P]; omega
    have h2 : (q * 2 ^ q) * (2 * Mmax k + 3) * (Mmax k + 1) ^ a * Bfun k + 1 ≤ n / Dfun k :=
      (Nat.le_div_iff_mul_le hDpos).2 (h1.trans hPk.le)
    omega
  have hgap_cond : ∀ m : ℕ,
      (∃ k' : Fin (C n).size, (C n).program.depths k' ≤ d ∧
        ((C n).program.lines k').op = .gate (2 ^ m)) →
        s₁ m + (q * 2 ^ q) *
          (((q * 2 ^ q + 1) * 2 ^ m * s * s) / (n / (16 * s + 1) ^ d)) * (2 * m + 3) ≤ s₂ m := by
    intro m ⟨k', _, hk'op⟩
    have h2m : 2 ^ m ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ c) := by
      simpa only [hk'op, oracleQueryArity_gate] using hCarity k'
    have hm_le : m ≤ Mmax k := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1
      (h2m.trans (Nat.pow_le_pow_right two_pos hlogpow))
    rw [show (q * 2 ^ q + 1) * 2 ^ m * s * s = Bfun k * 2 ^ m by dsimp only [Bfun, s]; ring]
    exact gap_cond_of_ell0_bounds (hs_le m) (by dsimp only [Bfun, sFun]; positivity) hm_le hm₀
      hℓ₀_small hℓ₀_large
  obtain ⟨O, hOvalid, hOnot⟩ :=
    exists_validGapMCSPOracle_not_computes_parity_adaptive hs_le (C n) hCd hCq hs2 hsize hn
      hgap_cond
  exact hOnot (hcomp O hOvalid n)

/-- **Unconditional Non-Hardness of `GapMCSP[s₁, 2 ^ m / (5 * m)]` under Constant-Query Adaptive
Polynomial-Size `AC⁰` Oracle Reductions** (original variant after `[AllenderIlangoVafa2021]`):
for every yes-threshold `s₁` satisfying `s₁ m ≤ 2 ^ m / (10 * m)` (including the constant-factor
gap `s₁ m = 2 ^ m / (10 * m)` as well as subexponential or polynomial thresholds), no non-uniform
constant-depth, polynomial-size `Unbounded.extSignature` circuit family with `O(1)` total oracle
gates (`program.cost oracleGateWeight ≤ q`) and polynomially bounded query arities computes
`parity` relative to every valid `GapMCSP[s₁, 2 ^ m / (5 * m)]` oracle (under De Morgan gate-count
complexity). -/
theorem not_exists_adaptive_constQuery_AC0_parity_to_gapMCSP_shannon
    {s₁ : ℕ → ℕ} (hs₁ : ∀ m, s₁ m ≤ 2 ^ m / (10 * m)) :
    ¬ ∃ (d c q : ℕ) (C : ∀ n, Circuit Unbounded.extSignature n 1),
        (∀ n, (C n).depth ≤ d ∧
          (C n).size ≤ (n + 1) ^ c ∧
          (C n).program.cost oracleGateWeight ≤ q ∧
          ∀ k : Fin (C n).size,
            oracleQueryArity ((C n).program.lines k).op ≤ (n + 1) ^ c) ∧
        ∀ O : Language Bool, ValidGapMCSPOracle s₁ (fun m => 2 ^ m / (5 * m)) O →
          ∀ n, (C n).Computes (Unbounded.extInterpretation O.slice) (single (parity n)) := by
  have hs_le (m : ℕ) : s₁ m ≤ 2 ^ m / (5 * m) := by
    refine (hs₁ m).trans ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · exact Nat.div_le_div_left (by omega) (by omega)
  have hgap : ∃ a m₀, ∀ m ≥ m₀, 2 ^ m ≤ (2 ^ m / (5 * m) - s₁ m) * (m + 1) ^ a := by
    refine ⟨3, 8, fun m hm => ?_⟩
    have h2div : 2 * (2 ^ m / (10 * m)) ≤ 2 ^ m / (5 * m) := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < 5 * m)).2 ?_
      calc 2 * (2 ^ m / (10 * m)) * (5 * m)
          = 2 ^ m / (10 * m) * (10 * m) := by ring
        _ ≤ 2 ^ m := Nat.div_mul_le_self _ _
    have hdiff : 2 ^ m / (10 * m) ≤ 2 ^ m / (5 * m) - s₁ m := by
      have := hs₁ m
      omega
    have h20m : 20 * m ≤ 2 ^ m := by
      have hall : ∀ j ≥ 8, 20 * j ≤ 2 ^ j := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => norm_num
        | succ k hk ih => rw [pow_succ]; omega
      exact hall m hm
    have hquot : 2 ^ m ≤ (2 ^ m / (10 * m)) * (20 * m) := by
      have hdm := Nat.div_add_mod (2 ^ m) (10 * m)
      have hmod := Nat.mod_lt (2 ^ m) (by omega : 0 < 10 * m)
      have hq1 : 1 ≤ 2 ^ m / (10 * m) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 10 * m)).2 (by omega)
      nlinarith
    have h20le : 20 * m ≤ (m + 1) ^ 3 := by
      have : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
      nlinarith
    calc 2 ^ m ≤ (2 ^ m / (10 * m)) * (20 * m) := hquot
      _ ≤ (2 ^ m / (5 * m) - s₁ m) * (m + 1) ^ 3 := Nat.mul_le_mul hdiff h20le
  rintro ⟨d, c, q, C, hbound, hcomp⟩
  refine not_exists_adaptive_constQuery_quasipoly_AC0_parity_to_gapMCSP hs_le hgap
    ⟨d, c + 1, q, C, fun n => ?_, hcomp⟩
  obtain ⟨hCd, hCs, hCq, hCar⟩ := hbound n
  exact ⟨hCd, hCs.trans (poly_le_quasipoly c n), hCq,
    fun k => (hCar k).trans (poly_le_quasipoly c n)⟩

/-- **Unconditional Non-Hardness of `GapMCSP` under Non-Adaptive Sub-Cube-Root-Query `AC⁰` Oracle
Reductions** (original non-adaptive variant, no cited counterpart in `[AllenderIlangoVafa2021]`,
via `[Hastad1986]`):
for any thresholds `s₁ s₂` with `s₁ m ≤ s₂ m` and `s₂ m - s₁ m ≥ 2 ^ m / (m + 1) ^ a` eventually,
no non-uniform, non-adaptive (`depthWith oracleGateWeight ≤ 1`), constant-depth,
quasipolynomial-size `Unbounded.extSignature` circuit family with at most `q(n)` total oracle gates
where `q(n) ^ 3 ≤ n` (and quasipolynomially bounded query arities) computes `parity` relative to
every valid `GapMCSP[s₁, s₂]` oracle (under De Morgan gate-count complexity). -/
theorem not_exists_nonAdaptive_cubeRootQuery_AC0_parity_to_gapMCSP
    {s₁ s₂ : ℕ → ℕ} (hs_le : ∀ m, s₁ m ≤ s₂ m)
    (hgap : ∃ a m₀, ∀ m ≥ m₀, 2 ^ m ≤ (s₂ m - s₁ m) * (m + 1) ^ a) :
    ¬ ∃ (d c : ℕ) (q : ℕ → ℕ) (C : ∀ n, Circuit Unbounded.extSignature n 1),
        (∀ n, q n ^ 3 ≤ n ∧
          (C n).depth ≤ d ∧
          (C n).depthWith oracleGateWeight ≤ 1 ∧
          (C n).size ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ c) ∧
          (C n).program.cost oracleGateWeight ≤ q n ∧
          ∀ k : Fin (C n).size,
            oracleQueryArity ((C n).program.lines k).op ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ c)) ∧
        ∀ O : Language Bool, ValidGapMCSPOracle s₁ s₂ O →
          ∀ n, (C n).Computes (Unbounded.extInterpretation O.slice) (single (parity n)) := by
  rintro ⟨d, c, q, C, hbound, hcomp⟩
  obtain ⟨a, m₀, hm₀⟩ := hgap
  let Mmax (k : ℕ) : ℕ := (3 * k + 1) ^ c
  let sFun (k : ℕ) : ℕ := Mmax k + 4
  let Dfun (k : ℕ) : ℕ := (16 * sFun k + 1) ^ d
  let Lfun (k : ℕ) : ℕ := sFun k * (16 * sFun k + 1) ^ (d + 2)
  let P (k : ℕ) : ℕ :=
    sFun k * (16 * sFun k + 1) ^ (2 * d + 2) +
    (2 * sFun k * Lfun k * 2 ^ m₀ + 1) * Dfun k +
    (2 * (2 * Mmax k + 3) * (Mmax k + 1) ^ a * sFun k * Lfun k + 1) * Dfun k
  have hpoly : PolynomiallyBounded P := by
    unfold P Lfun Dfun sFun Mmax
    fun_prop
  obtain ⟨k, hPk, hk1⟩ := (hpoly.eventually_lt_two_pow.and (eventually_ge_atTop 1)).exists
  set n := 2 ^ (3 * k)
  set s := sFun k
  have hlog : Nat.log2 (n + 1) ≤ 3 * k := log2_two_pow_add_one_le (by omega)
  have hlogpow : (Nat.log2 (n + 1) + 1) ^ c ≤ Mmax k :=
    Nat.pow_le_pow_left (by omega) c
  obtain ⟨hq3, hCd, hCna, hCs, hCq, hCarity⟩ := hbound n
  have hqle : q n ≤ 2 ^ k := by
    by_contra hgt
    push Not at hgt
    have h1 : (2 ^ k) ^ 3 < (q n) ^ 3 := Nat.pow_lt_pow_left hgt (by norm_num)
    have h2 : (2 ^ k) ^ 3 = n := by dsimp only [n]; rw [← pow_mul, mul_comm]
    omega
  have hs2 : 2 ≤ s := by dsimp only [s, sFun]; omega
  have hsize : (C n).size + 3 < 2 ^ s := by
    have h1 : (C n).size ≤ 2 ^ Mmax k := hCs.trans (Nat.pow_le_pow_right two_pos hlogpow)
    have : 1 ≤ 2 ^ Mmax k := Nat.one_le_two_pow
    have : 2 ^ s = 16 * 2 ^ Mmax k := by dsimp only [s, sFun]; rw [pow_add]; ring
    omega
  have hDpos : 0 < Dfun k := by dsimp only [Dfun]; positivity
  have h2k_ge1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  have hn_split : n = 2 ^ k * 2 ^ (2 * k) := by
    dsimp only [n]
    rw [← pow_add, show k + 2 * k = 3 * k by omega]
  have hn : s * (16 * s + 1) ^ (2 * d + 2) ≤ n := by
    have h1 : s * (16 * s + 1) ^ (2 * d + 2) ≤ P k := by dsimp only [P, s]; omega
    exact (h1.trans hPk.le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hq1_le : q n + 1 ≤ 2 * 2 ^ k := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have hqq1_le : q n * (q n + 1) ≤ 2 * 2 ^ (2 * k) := by
    calc q n * (q n + 1) ≤ 2 ^ k * (2 * 2 ^ k) := Nat.mul_le_mul hqle hq1_le
      _ = 2 * 2 ^ (2 * k) := by rw [← mul_assoc, mul_comm (2 ^ k) 2, mul_assoc, ← pow_add,
          show k + k = 2 * k by omega]
  have hℓ₀_small : (q n + 1) * s * Lfun k * 2 ^ m₀ < n / Dfun k := by
    have h1 : (2 * s * Lfun k * 2 ^ m₀ + 1) * Dfun k ≤ P k := by dsimp only [P, s]; omega
    have h2 : ((q n + 1) * s * Lfun k * 2 ^ m₀ + 1) * Dfun k ≤ n := by
      have hq2 : q n + 1 ≤ 2 * 2 ^ (2 * k) :=
        hq1_le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos (by omega)))
      calc ((q n + 1) * s * Lfun k * 2 ^ m₀ + 1) * Dfun k
          ≤ (2 * 2 ^ (2 * k) * s * Lfun k * 2 ^ m₀ + 2 ^ (2 * k)) * Dfun k := by gcongr
        _ = ((2 * s * Lfun k * 2 ^ m₀ + 1) * Dfun k) * 2 ^ (2 * k) := by ring
        _ ≤ 2 ^ k * 2 ^ (2 * k) := Nat.mul_le_mul_right _ (h1.trans hPk.le)
        _ = n := hn_split.symm
    have h3 := (Nat.le_div_iff_mul_le hDpos).2 h2
    omega
  have hℓ₀_large :
      q n * (2 * Mmax k + 3) * (Mmax k + 1) ^ a * ((q n + 1) * s * Lfun k) ≤ n / Dfun k := by
    have h1 : (2 * (2 * Mmax k + 3) * (Mmax k + 1) ^ a * s * Lfun k + 1) * Dfun k ≤ P k := by
      dsimp only [P, s]; omega
    refine (Nat.le_div_iff_mul_le hDpos).2 ?_
    calc (q n * (2 * Mmax k + 3) * (Mmax k + 1) ^ a * ((q n + 1) * s * Lfun k)) * Dfun k
        = (q n * (q n + 1)) * ((2 * Mmax k + 3) * (Mmax k + 1) ^ a * s * Lfun k * Dfun k) := by
          ring
      _ ≤ (2 * 2 ^ (2 * k)) * ((2 * Mmax k + 3) * (Mmax k + 1) ^ a * s * Lfun k * Dfun k) :=
          Nat.mul_le_mul_right _ hqq1_le
      _ ≤ ((2 * (2 * Mmax k + 3) * (Mmax k + 1) ^ a * s * Lfun k + 1) * Dfun k) * 2 ^ (2 * k) := by
          have : 0 ≤ 2 ^ (2 * k) * Dfun k := Nat.zero_le _
          nlinarith
      _ ≤ 2 ^ k * 2 ^ (2 * k) := Nat.mul_le_mul_right _ (h1.trans hPk.le)
      _ = n := hn_split.symm
  obtain ⟨O, hOvalid, hOnot⟩ :=
    exists_validGapMCSPOracle_not_computes_parity_nonAdaptive hs_le (C n) hCd hCna hCq hs2 hsize hn
      fun m ⟨k', _, _, hk'op⟩ => by
        have h2m : 2 ^ m ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ c) := by
          simpa only [hk'op, oracleQueryArity_gate] using hCarity k'
        have hm_le : m ≤ Mmax k := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1
          (h2m.trans (Nat.pow_le_pow_right two_pos hlogpow))
        set B := (q n + 1) * s * Lfun k
        rw [show (q n + 1) * 2 ^ m * s * (s * (16 * s + 1) ^ (d + 2)) = B * 2 ^ m by
          dsimp only [B, Lfun, s]; ring]
        exact gap_cond_of_ell0_bounds (hs_le m) (by dsimp only [B, Lfun, s, sFun]; positivity) hm_le
          hm₀ hℓ₀_small hℓ₀_large
  exact hOnot (hcomp O hOvalid n)

/-- **Oracle-Generic Small-Arity Collapse** (original variant via `[Hastad1986]`):
for *any* oracle language `O : Language Bool`, no non-uniform constant-depth, quasipolynomial-size
`Unbounded.extSignature` circuit family with `O(1)` total oracle gates
(`program.cost oracleGateWeight ≤ q`) whose query arities satisfy `M ^ 2 ≤ n` computes `parity`
relative to `O`. Under the random restriction, every live query has arity small enough (`M ≤ √n`)
that all of its input wires become constant simultaneously, eliminating the oracle regardless of
`O`. -/
theorem not_exists_adaptive_constQuery_smallArity_AC0_parity_to_oracle (O : Language Bool) :
    ¬ ∃ (d c q : ℕ) (C : ∀ n, Circuit Unbounded.extSignature n 1),
        (∀ n, (C n).depth ≤ d ∧
          (C n).size ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ c) ∧
          (C n).program.cost oracleGateWeight ≤ q ∧
          ∀ k : Fin (C n).size,
            oracleQueryArity ((C n).program.lines k).op ^ 2 ≤ n) ∧
        ∀ n, (C n).Computes
          (Unbounded.extInterpretation O.slice) (single (parity n)) := by
  rintro ⟨d, c, q, C, hbound, hcomp⟩
  let sFun (k : ℕ) : ℕ := q + (2 * k + 1) ^ c + 2
  let Dfun (k : ℕ) : ℕ := (16 * sFun k + 1) ^ d
  let P (k : ℕ) : ℕ :=
    sFun k * Dfun k + ((q * 2 ^ q + 1) * sFun k * sFun k + 1) * Dfun k
  have hpoly : PolynomiallyBounded P := by
    unfold P Dfun sFun
    fun_prop
  obtain ⟨k, hPk, hk1⟩ := (hpoly.eventually_lt_two_pow.and (eventually_ge_atTop 1)).exists
  set n := 2 ^ (2 * k)
  set t := sFun k
  have hlog : Nat.log2 (n + 1) ≤ 2 * k := log2_two_pow_add_one_le (by omega)
  have hlogpow : (Nat.log2 (n + 1) + 1) ^ c ≤ (2 * k + 1) ^ c :=
    Nat.pow_le_pow_left (by omega) c
  obtain ⟨hCd, hCs, hCq, hCarity⟩ := hbound n
  have ht2 : 2 ≤ t := by dsimp only [t, sFun]; omega
  have hsize : 2 ^ q * (C n).size < 2 ^ t := by
    calc 2 ^ q * (C n).size
        ≤ 2 ^ q * 2 ^ ((Nat.log2 (n + 1) + 1) ^ c) := Nat.mul_le_mul_left _ hCs
      _ ≤ 2 ^ q * 2 ^ ((2 * k + 1) ^ c) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hlogpow)
      _ = 2 ^ (q + (2 * k + 1) ^ c) := (pow_add 2 q _).symm
      _ < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by dsimp only [t, sFun]; omega)
  have hDpos : 0 < Dfun k := by dsimp only [Dfun]; positivity
  have hn : t * (16 * t + 1) ^ d ≤ n := by
    have h1 : t * Dfun k ≤ P k := by dsimp only [P, t]; omega
    exact (h1.trans hPk.le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hsmall : (q * 2 ^ q + 1) * 2 ^ k * t * t < n / Dfun k := by
    have h1 : ((q * 2 ^ q + 1) * t * t + 1) * Dfun k ≤ P k := by dsimp only [P, t]; omega
    have h2 : ((q * 2 ^ q + 1) * 2 ^ k * t * t + 1) * Dfun k ≤ n := by
      have h2k1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc ((q * 2 ^ q + 1) * 2 ^ k * t * t + 1) * Dfun k
          ≤ ((q * 2 ^ q + 1) * t * t * 2 ^ k + 2 ^ k) * Dfun k := by
            refine Nat.mul_le_mul_right _ ?_
            have hmul : (q * 2 ^ q + 1) * 2 ^ k * t * t = (q * 2 ^ q + 1) * t * t * 2 ^ k := by
              ring
            omega
        _ = (((q * 2 ^ q + 1) * t * t + 1) * Dfun k) * 2 ^ k := by ring
        _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ (h1.trans hPk.le)
        _ = n := by dsimp only [n]; rw [← pow_add, show k + k = 2 * k by omega]
    have h3 := (Nat.le_div_iff_mul_le hDpos).2 h2
    omega
  obtain ⟨_, _, rfl, hnot⟩ := exists_adaptive_oracle_not_computes_parity (C n) hCd hCq ht2 hsize hn
    (fun (_ : Unit) O' => O' = O) fun Qidx _ hQmem Q hr_bound => by
      refine ⟨(), O, rfl, fun u y₁ y₂ => ?_⟩
      have hgate := (hQmem u.2.val u.2.property).1
      have har_eq : Unbounded.extSignature.Arity ((C n).program.lines u.2.val).op =
          oracleQueryArity ((C n).program.lines u.2.val).op := by
        cases hop : ((C n).program.lines u.2.val).op with
        | ac op => simp [oracleGateWeight, hop] at hgate
        | gate m => rfl
      have hm2 : Unbounded.extSignature.Arity ((C n).program.lines u.2.val).op ^ 2 ≤ n := by
        rw [har_eq]
        exact hCarity u.2.val
      have hm_le : Unbounded.extSignature.Arity ((C n).program.lines u.2.val).op ≤ 2 ^ k := by
        by_contra hgt
        push Not at hgt
        have h1 : (2 ^ k) ^ 2 < Unbounded.extSignature.Arity ((C n).program.lines u.2.val).op ^ 2 :=
          Nat.pow_lt_pow_left hgt (by norm_num)
        have h2 : (2 ^ k) ^ 2 = n := by dsimp only [n]; rw [← pow_mul, mul_comm]
        omega
      have hlt :
          (q * 2 ^ q + 1) * Unbounded.extSignature.Arity ((C n).program.lines u.2.val).op * t * t <
            n / Dfun k :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_le))).trans_lt
          hsmall
      have hcard0 :
          #{j : Fin (Unbounded.extSignature.Arity ((C n).program.lines u.2.val).op) |
            ∃ z₁ z₂, Q u z₁ j ≠ Q u z₂ j} = 0 := by
        have hle := hr_bound u
        rw [Nat.div_eq_of_lt hlt] at hle
        exact Nat.eq_zero_of_le_zero hle
      have hQeq : Q u y₁ = Q u y₂ := by
        funext j
        by_contra hne
        have hmem : j ∈ ({j : Fin (Unbounded.extSignature.Arity ((C n).program.lines u.2.val).op) |
            ∃ z₁ z₂, Q u z₁ j ≠ Q u z₂ j} : Finset _) :=
          mem_filter.2 ⟨mem_univ j, y₁, y₂, hne⟩
        have hpos : 0 < #{j : Fin (Unbounded.extSignature.Arity ((C n).program.lines u.2.val).op) |
            ∃ z₁ z₂, Q u z₁ j ≠ Q u z₂ j} := card_pos.2 ⟨j, hmem⟩
        omega
      rw [hQeq]
  exact hnot (hcomp n)

end Cslib.MCSP
