/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.MPC.BGW
public import CslibFrontier.Languages.Probabilistic.Oracle.Tabulate
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.TotalDegree

/-!
# BMR '90 Constant-Round Multiparty Garbled Circuits

Formalizes the Beaver–Micali–Rogaway constant-round multiparty garbled-circuit protocol
[BeaverMicaliRogaway1990], extending Yao's garbled circuits [Yao1986] to `n` parties with
constant-round garbling and 0-round local evaluation.

Each party `i : Fin n` holds wire seed pairs `k i w false, k i w true : BMR90Key κ`
(`Fin κ → ZMod 2`, where `+` is bitwise XOR) and a mask share `mask i w : Bool` for each wire `w`
of `C : BMRCircuit nIn nGates`. With total mask `Λ w = ⊕_i mask i w`, each gate row
`⟨g, α, β⟩ : BMR90RowIdx nGates` encrypts the output super-key `j ↦ k j w χ` and external output
bit `χ = C.op g (α ⊕ Λ u) (β ⊕ Λ v) ⊕ Λ w` under the sum of all `n` parties' PRF values keyed on
`k i u α` (left slot) and `k i v β` (right slot).

## Scope and model boundary

* **Ordered binary circuit representation**: `BMRCircuit nIn nGates` uses `Fin (nIn + g.val)`
  indices for acyclicity in place of `Cslib.Crypto.Garbling` (`PointPermute`/`FreeXOR`/`BMR16`),
  enabling clean fuel-bounded kernel evaluation alongside 0-round local evaluation (`bmr90Eval`).
* **Constant-round garbling and two-round BGW step**: `bmr90_garbleRow_degree_three` expresses
  every garbled row bit as a degree-`≤ 3` polynomial over `ZMod 2` independent of circuit depth `D`;
  `bmr90_bgw_twoRound_rowMul_correct` reuses two sequential 1-round invocations of
  `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReductionProtocol` over any finite field `K` with
  `2 * threshold < n`, leaving end-to-end multi-round `Cslib.Crypto.Protocols.MPC.Protocol`
  garbling-phase composition for future work.
* **Concrete single-instance semi-honest privacy**: `bmr90_semiHonest_privacy_le_sum`
  bounds `Game.advantage (bmr90RealGame ...) (bmr90SimGame ...)` against any proper coalition
  `I ⊂ Fin n` (`∃ h₀ ∉ I`) by the sum of `PRF.advantage F (bmr90Reduction ...)` over
  `BMRCircuit.usedWires`, and `bmr90_semiHonest_privacy_le_two_mul` / `bmr90_semiHonest_privacy_le`
  conclude `(2 * C.numGates) * prfAdv` and `(3 * C.numGates) * prfAdv` under concrete
  `IsQueryBounded`-uniform PRF security of `F` (rather than asymptotic `IsOraclePPT` reductions).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BMRCircuit`, `BMR90Key`, `BMR90Wire`, `BMR90WireSeeds`,
  `BMR90MaskShares`, `BMR90Row`, `BMR90RowIdx`, `BMR90Table`: ordered binary circuits, per-party
  wire keys/masks, and garbled tables.
* `Cslib.Crypto.Protocols.MPC.bmrGarbleRow`, `bmr90GarbleTable`, `bmr90EvalGate`,
  `bmr90EvalWire`, `bmr90Eval`: garbled gate rows and 0-round local circuit evaluation.
* `Cslib.Crypto.Protocols.MPC.bmr90GarbleRowKeyPoly`, `bmr90GarbleRowSignalPoly`: explicit
  degree-`≤ 3` polynomials over `ZMod 2` in the parties' locally computable values.
* `Cslib.Crypto.Protocols.MPC.BMR90View`, `bmr90RealGame`, `bmr90Sim`, `bmr90SimGame`,
  `bmr90Reduction`: semi-honest coalition views, simulator, security games, and PRF hybrid
  reductions.

## Main results

* `Cslib.Crypto.Protocols.MPC.bmr90Gate_eval_correct`, `bmr90Eval_correct`: exact evaluation of
  `C.eval x` on every Boolean circuit `C` and input `x` via 0-round local evaluation.
* `Cslib.Crypto.Protocols.MPC.bmr90_garbleRow_degree_three`, `bmr90_bgw_twoRound_rowMul_correct`:
  depth-independent degree-3 polynomial representation of every garbled row and its
  2-multiplication-round realization via `bgwDegreeReductionProtocol`.
* `Cslib.Crypto.Protocols.MPC.bmr90_semiHonest_privacy_le_sum`, `bmr90_semiHonest_privacy_le`:
  against any proper coalition `I ⊂ Fin n` (`∃ h₀ ∉ I`), simulating inactive rows as uniform random
  entries yields `Game.advantage realGame simGame ≤ (3 * C.numGates) * prfAdv` (via
  `≤ (2 * C.numGates) * prfAdv` over `C.usedWires` and `Cslib.Crypto.PRF.advantage`).

## References

* [D. Beaver, S. Micali, and P. Rogaway, *The Round Complexity of Secure
  Protocols*][BeaverMicaliRogaway1990], STOC 1990, pp. 503–513.
* [A. C.-C. Yao, *How to Generate and Exchange Secrets*][Yao1986], FOCS 1986, pp. 162–167.
* Reuses `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReductionProtocol`
  (`CslibFrontier/Crypto/Protocols/MPC/BGW.lean`) and `Cslib.Crypto.PRF.advantage`
  (`CslibFrontier/Crypto/Primitives/PRF/Finite.lean`); cf.
  `CslibFrontier/Crypto/Protocols/MPC/Yao.lean` and
  `CslibFrontier/Crypto/Primitives/Garbling/Basic.lean`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal
/-! ### 1. Keys, Bit-Vector Algebra, and Ordered Boolean Circuits -/

/-- A `κ`-bit symmetric wire key (seed) modeled as a vector over `ZMod 2`, so `+` is XOR. -/
abbrev BMR90Key (κ : ℕ) : Type := Fin κ → ZMod 2

/-- Wire index in a circuit with `nIn` inputs (`0 .. nIn - 1`) and `nGates` gate outputs. -/
abbrev BMR90Wire (nIn nGates : ℕ) : Type := Fin (nIn + nGates)

/-- Input wire `i : Fin nIn` embedded into `BMR90Wire nIn nGates`. -/
@[expose] def bmr90InputWire {nIn nGates : ℕ} (i : Fin nIn) : BMR90Wire nIn nGates :=
  ⟨i.val, by omega⟩

/-- Output wire of gate `g : Fin nGates` embedded into `BMR90Wire nIn nGates`. -/
@[expose] def bmr90GateWire {nIn nGates : ℕ} (g : Fin nGates) : BMR90Wire nIn nGates :=
  ⟨nIn + g.val, by omega⟩

/-- Embed `Bool` into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def bmr90BoolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Project `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
@[expose] def bmr90ZMod2ToBool (z : ZMod 2) : Bool := decide (z = 1)

private lemma bmr90ZMod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide
private lemma bmr90ZMod2_add_cancel_right (a b : ZMod 2) : (a + b) + b = a := by
  rw [add_assoc, bmr90ZMod2_add_self, add_zero]
private lemma bmr90ZMod2_add_cancel_left (a b : ZMod 2) : a + (a + b) = b := by
  rw [← add_assoc, bmr90ZMod2_add_self, zero_add]
private lemma bmr90Key_add_cancel_right {κ : ℕ} (a b : BMR90Key κ) : (a + b) + b = a :=
  funext fun i => bmr90ZMod2_add_cancel_right (a i) (b i)

/-- Round-trip identity `bmr90ZMod2ToBool (bmr90BoolToZMod2 b) = b`. -/
@[simp] theorem bmr90ZMod2ToBool_boolToZMod2 (b : Bool) :
    bmr90ZMod2ToBool (bmr90BoolToZMod2 b) = b := by cases b <;> rfl

/-- Round-trip identity `bmr90BoolToZMod2 (bmr90ZMod2ToBool z) = z`. -/
@[simp] theorem bmr90BoolToZMod2_zmod2ToBool (z : ZMod 2) :
    bmr90BoolToZMod2 (bmr90ZMod2ToBool z) = z := by fin_cases z <;> rfl

/-- `bmr90BoolToZMod2` sends Boolean `xor` to addition in `ZMod 2`. -/
theorem bmr90BoolToZMod2_xor (a b : Bool) :
    bmr90BoolToZMod2 (xor a b) = bmr90BoolToZMod2 a + bmr90BoolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- An ordered fan-in-2 Boolean circuit with `nIn` inputs and `nGates` binary gates.
Typing gate inputs in `Fin (nIn + g.val)` enforces acyclicity and topological ordering by
construction. -/
structure BMRCircuit (nIn nGates : ℕ) where
  /-- Left input wire index of gate `g`, strictly preceding wire `nIn + g`. -/
  left : (g : Fin nGates) → Fin (nIn + g.val)
  /-- Right input wire index of gate `g`, strictly preceding wire `nIn + g`. -/
  right : (g : Fin nGates) → Fin (nIn + g.val)
  /-- Binary Boolean gate operation computed by gate `g`. -/
  op : Fin nGates → Bool → Bool → Bool
  /-- Designated output wire of the circuit. -/
  outWire : BMR90Wire nIn nGates

section Circuit

variable {nIn nGates : ℕ}

/-- Number of binary gates in a `BMRCircuit`. -/
@[expose] def BMRCircuit.numGates (_ : BMRCircuit nIn nGates) : ℕ := nGates

/-- Left input wire of gate `g`, embedded in `BMR90Wire nIn nGates`. -/
@[expose] def BMRCircuit.leftWire (C : BMRCircuit nIn nGates) (g : Fin nGates) :
    BMR90Wire nIn nGates := ⟨(C.left g).val, by omega⟩

/-- Right input wire of gate `g`, embedded in `BMR90Wire nIn nGates`. -/
@[expose] def BMRCircuit.rightWire (C : BMRCircuit nIn nGates) (g : Fin nGates) :
    BMR90Wire nIn nGates := ⟨(C.right g).val, by omega⟩

/-- Output wire of gate `g` in `C`, embedded in `BMR90Wire nIn nGates`. -/
@[expose] def BMRCircuit.gateWire (_ : BMRCircuit nIn nGates) (g : Fin nGates) :
    BMR90Wire nIn nGates := bmr90GateWire g

/-- The left input wire of gate `g` strictly precedes gate `g`'s output wire. -/
theorem BMRCircuit.leftWire_lt_gateWire (C : BMRCircuit nIn nGates) (g : Fin nGates) :
    (C.leftWire g).val < (C.gateWire g).val := (C.left g).isLt

/-- The right input wire of gate `g` strictly precedes gate `g`'s output wire. -/
theorem BMRCircuit.rightWire_lt_gateWire (C : BMRCircuit nIn nGates) (g : Fin nGates) :
    (C.rightWire g).val < (C.gateWire g).val := (C.right g).isLt

private lemma BMRCircuit.wire_pos_of_not_lt (C : BMRCircuit nIn nGates) {w : BMR90Wire nIn nGates}
    (hIn : ¬ w.val < nIn) : 0 < w.val := by
  have h : (C.left ⟨w.val - nIn, by omega⟩).val < nIn + (w.val - nIn) :=
    (C.left ⟨w.val - nIn, by omega⟩).isLt
  omega

/-- Generic fuel-bounded fold over wires of a `BMRCircuit` (reduces cleanly in kernel `decide`). -/
@[expose] def BMRCircuit.foldWireFuel {α : Type*} (C : BMRCircuit nIn nGates)
    (base : Fin nIn → α) (step : Fin nGates → α → α → α) (default : α) :
    ℕ → BMR90Wire nIn nGates → α
  | 0, w => if hIn : w.val < nIn then base ⟨w.val, hIn⟩ else default
  | fuel + 1, w =>
    if hIn : w.val < nIn then base ⟨w.val, hIn⟩
    else
      let g : Fin nGates := ⟨w.val - nIn, by omega⟩
      step g (C.foldWireFuel base step default fuel (C.leftWire g))
        (C.foldWireFuel base step default fuel (C.rightWire g))

private lemma BMRCircuit.foldWireFuel_eq {α : Type*} (C : BMRCircuit nIn nGates)
    (base : Fin nIn → α) (step : Fin nGates → α → α → α) (default : α) :
    ∀ {f₁ f₂ : ℕ} {w : BMR90Wire nIn nGates}, w.val ≤ f₁ → w.val ≤ f₂ →
      C.foldWireFuel base step default f₁ w = C.foldWireFuel base step default f₂ w
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, w, h₁, _ => by
    by_cases hIn : w.val < nIn
    · simp only [BMRCircuit.foldWireFuel, hIn, ↓reduceDIte]
    · exact absurd (C.wire_pos_of_not_lt hIn) (by omega)
  | _ + 1, 0, _, h₁, h₂ => (C.foldWireFuel_eq base step default h₂ h₁).symm
  | f₁ + 1, f₂ + 1, w, h₁, h₂ => by
    by_cases hIn : w.val < nIn
    · simp only [BMRCircuit.foldWireFuel, hIn, ↓reduceDIte]
    · simp only [BMRCircuit.foldWireFuel, hIn, ↓reduceDIte]
      have hl : (C.leftWire ⟨w.val - nIn, by omega⟩).val < w.val :=
        Nat.lt_of_lt_of_eq (C.left ⟨w.val - nIn, by omega⟩).isLt
          (Nat.add_sub_cancel' (Nat.le_of_not_lt hIn))
      have hr : (C.rightWire ⟨w.val - nIn, by omega⟩).val < w.val :=
        Nat.lt_of_lt_of_eq (C.right ⟨w.val - nIn, by omega⟩).isLt
          (Nat.add_sub_cancel' (Nat.le_of_not_lt hIn))
      rw [C.foldWireFuel_eq base step default (Nat.le_of_lt_succ (hl.trans_le h₁))
            (Nat.le_of_lt_succ (hl.trans_le h₂)),
          C.foldWireFuel_eq base step default (Nat.le_of_lt_succ (hr.trans_le h₁))
            (Nat.le_of_lt_succ (hr.trans_le h₂))]

/-- Fold over wires of `C` in topological order. -/
@[expose] def BMRCircuit.foldWire {α : Type*} (C : BMRCircuit nIn nGates) (base : Fin nIn → α)
    (step : Fin nGates → α → α → α) (default : α) (w : BMR90Wire nIn nGates) : α :=
  C.foldWireFuel base step default w.val w

private lemma BMRCircuit.foldWire_input {α : Type*} (C : BMRCircuit nIn nGates)
    (base : Fin nIn → α) (step : Fin nGates → α → α → α) (default : α) (i : Fin nIn) :
    C.foldWire base step default (bmr90InputWire i) = base i := by
  unfold BMRCircuit.foldWire
  cases (bmr90InputWire (nGates := nGates) i).val <;>
    simp only [BMRCircuit.foldWireFuel, bmr90InputWire, i.isLt, ↓reduceDIte, Fin.eta]

private lemma BMRCircuit.foldWire_gate {α : Type*} (C : BMRCircuit nIn nGates)
    (base : Fin nIn → α) (step : Fin nGates → α → α → α) (default : α) (g : Fin nGates) :
    C.foldWire base step default (bmr90GateWire g) =
      step g (C.foldWire base step default (C.leftWire g))
        (C.foldWire base step default (C.rightWire g)) := by
  have hnot : ¬ nIn + g.val < nIn := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (C.wire_pos_of_not_lt
    (w := bmr90GateWire g) hnot))
  unfold BMRCircuit.foldWire
  rw [hk, BMRCircuit.foldWireFuel]
  have hsub : (⟨nIn + g.val - nIn, by omega⟩ : Fin nGates) = g :=
    Fin.ext (Nat.add_sub_cancel_left nIn g.val)
  simp only [bmr90GateWire, hnot, ↓reduceDIte, hsub]
  have hl : (C.leftWire g).val ≤ k := by
    have := C.leftWire_lt_gateWire g
    dsimp only [BMRCircuit.gateWire] at this
    omega
  have hr : (C.rightWire g).val ≤ k := by
    have := C.rightWire_lt_gateWire g
    dsimp only [BMRCircuit.gateWire] at this
    omega
  rw [C.foldWireFuel_eq base step default hl le_rfl, C.foldWireFuel_eq base step default hr le_rfl]

private lemma BMRCircuit.wire_induction (C : BMRCircuit nIn nGates)
    {P : BMR90Wire nIn nGates → Prop} (hIn : ∀ i, P (bmr90InputWire i))
    (hGate : ∀ g, P (C.leftWire g) → P (C.rightWire g) → P (bmr90GateWire g))
    (w : BMR90Wire nIn nGates) : P w := by
  obtain ⟨idx, hidx⟩ := w
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    by_cases h : idx < nIn
    · exact hIn ⟨idx, h⟩
    · let g : Fin nGates := ⟨idx - nIn, by omega⟩
      have hw : (⟨idx, hidx⟩ : BMR90Wire nIn nGates) = bmr90GateWire g :=
        Fin.ext (by
          dsimp only [bmr90GateWire, g]
          omega)
      have hidxEq : (C.gateWire g).val = idx := by
        dsimp only [BMRCircuit.gateWire, bmr90GateWire, g]
        omega
      rw [hw]
      exact hGate g (ih _ (hidxEq ▸ C.leftWire_lt_gateWire g) (C.leftWire g).isLt)
        (ih _ (hidxEq ▸ C.rightWire_lt_gateWire g) (C.rightWire g).isLt)

/-- Plaintext Boolean value carried by wire `w` of circuit `C` on input `x`. -/
@[expose] def BMRCircuit.evalWire (C : BMRCircuit nIn nGates) (x : Fin nIn → Bool)
    (w : BMR90Wire nIn nGates) : Bool := C.foldWire x C.op false w

/-- Evaluation of circuit `C` on Boolean input `x` (value on `C.outWire`). -/
@[expose] def BMRCircuit.eval (C : BMRCircuit nIn nGates) (x : Fin nIn → Bool) : Bool :=
  C.evalWire x C.outWire

/-- On an input wire `i`, `C.evalWire x` returns `x i`. -/
@[simp] theorem BMRCircuit.evalWire_input (C : BMRCircuit nIn nGates) (x : Fin nIn → Bool)
    (i : Fin nIn) : C.evalWire x (bmr90InputWire i) = x i := C.foldWire_input x C.op false i

/-- On a gate output wire `g`, `C.evalWire x` applies `C.op g` to the left and right wires. -/
theorem BMRCircuit.evalWire_gate (C : BMRCircuit nIn nGates) (x : Fin nIn → Bool)
    (g : Fin nGates) :
    C.evalWire x (bmr90GateWire g) =
      C.op g (C.evalWire x (C.leftWire g)) (C.evalWire x (C.rightWire g)) :=
  C.foldWire_gate x C.op false g

/-- The set of wires that appear as a left or right input to at least one gate of `C`. -/
@[expose] def BMRCircuit.usedWires (C : BMRCircuit nIn nGates) : Finset (BMR90Wire nIn nGates) :=
  Finset.univ.image C.leftWire ∪ Finset.univ.image C.rightWire

/-- Every binary circuit uses at most `2 * C.numGates` distinct gate-input wires. -/
theorem BMRCircuit.card_usedWires_le (C : BMRCircuit nIn nGates) :
    C.usedWires.card ≤ 2 * C.numGates :=
  (Finset.card_union_le _ _).trans <|
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq <| by
      simp only [Finset.card_univ, Fintype.card_fin, BMRCircuit.numGates, two_mul]

end Circuit

/-! ### 2. Per-Party Seeds, Mask Shares, Garbled Rows, and 0-Round Local Evaluation -/

/-- Per-party wire seed pairs: party `i` holds seeds `k i w false` and `k i w true` per wire. -/
abbrev BMR90WireSeeds (n κ nIn nGates : ℕ) : Type :=
  Fin n → BMR90Wire nIn nGates → Bool → BMR90Key κ

/-- Per-party additive wire mask shares `mask i w : Bool` (`λ_w^{(i)}`). -/
abbrev BMR90MaskShares (n nIn nGates : ℕ) : Type := Fin n → BMR90Wire nIn nGates → Bool

/-- A super-key for a wire: the tuple of all `n` parties' active `κ`-bit keys. -/
abbrev BMR90SuperKey (n κ : ℕ) : Type := Fin n → BMR90Key κ

/-- Domain of the BMR '90 PRF: `(g, α, β, side, slot)`, where `side` separates left (`false`) and
right (`true`) gate inputs, and `slot` selects key share `some j` or signal bit `none`. -/
abbrev BMR90PRFInput (n nGates : ℕ) : Type := Fin nGates × Bool × Bool × Bool × Option (Fin n)

/-- A keyed pseudorandom function mapping a `κ`-bit wire seed and domain tag to a `κ`-bit mask. -/
abbrev BMR90PRF (n κ nGates : ℕ) : Type := BMR90Key κ → BMR90PRFInput n nGates → BMR90Key κ

/-- A single garbled gate row: `n` encrypted key shares plus `1` encrypted output signal bit. -/
abbrev BMR90Row (n κ : ℕ) : Type := BMR90SuperKey n κ × ZMod 2

/-- Index of a row in the BMR '90 garbled table: gate `gate` and external bits
`(leftBit, rightBit)`. -/
@[ext] structure BMR90RowIdx (nGates : ℕ) where
  /-- Gate index in the circuit. -/
  gate : Fin nGates
  /-- Masked external bit of the left input wire. -/
  leftBit : Bool
  /-- Masked external bit of the right input wire. -/
  rightBit : Bool
  deriving DecidableEq

instance (nGates : ℕ) : Fintype (BMR90RowIdx nGates) :=
  Fintype.ofEquiv (Fin nGates × Bool × Bool)
    { toFun := fun ⟨g, α, β⟩ => ⟨g, α, β⟩
      invFun := fun r => ⟨r.gate, r.leftBit, r.rightBit⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- The complete BMR '90 garbled table: four rows `(g, α, β)` per gate `g`. -/
abbrev BMR90Table (n κ nGates : ℕ) : Type := BMR90RowIdx nGates → BMR90Row n κ

section GarbleEval

variable {n κ nIn nGates : ℕ} (F : BMR90PRF n κ nGates) (k : BMR90WireSeeds n κ nIn nGates)
  (mask : BMR90MaskShares n nIn nGates) (C : BMRCircuit nIn nGates)

/-- Total wire mask `Λ_w = ⊕_{i : Fin n} mask i w` for wire `w`. -/
@[expose] def bmr90TotalMask (w : BMR90Wire nIn nGates) : Bool :=
  bmr90ZMod2ToBool (∑ i : Fin n, bmr90BoolToZMod2 (mask i w))

/-- Embedding of `bmr90TotalMask` into `ZMod 2` equals the sum of party mask shares. -/
theorem bmr90BoolToZMod2_totalMask (w : BMR90Wire nIn nGates) :
    bmr90BoolToZMod2 (bmr90TotalMask mask w) = ∑ i : Fin n, bmr90BoolToZMod2 (mask i w) :=
  bmr90BoolToZMod2_zmod2ToBool _

/-- Key-share PRF mask for row `(g, α, β)` and target party `j`, given super-keys `(ku, kv)`. -/
@[expose] def bmr90MaskKey (ku kv : BMR90SuperKey n κ) (g : Fin nGates) (α β : Bool) (j : Fin n) :
    BMR90Key κ :=
  ∑ i : Fin n, (F (ku i) (g, α, β, false, some j) + F (kv i) (g, α, β, true, some j))

/-- Signal-bit PRF mask for row `(g, α, β)` (using coordinate `0 : Fin κ`), given `(ku, kv)`. -/
@[expose] def bmr90MaskBit [NeZero κ] (ku kv : BMR90SuperKey n κ) (g : Fin nGates) (α β : Bool) :
    ZMod 2 :=
  ∑ i : Fin n, (F (ku i) (g, α, β, false, none) + F (kv i) (g, α, β, true, none)) ⟨0, NeZero.pos κ⟩

/-- External (masked) output bit `χ(g, α, β) = op_g(α ⊕ Λ_u, β ⊕ Λ_v) ⊕ Λ_w`. -/
@[expose] def bmr90GateOutBit (g : Fin nGates) (α β : Bool) : Bool :=
  xor (C.op g (xor α (bmr90TotalMask mask (C.leftWire g)))
        (xor β (bmr90TotalMask mask (C.rightWire g))))
      (bmr90TotalMask mask (bmr90GateWire g))

/-- BMR '90 garbled gate row `(g, α, β)`: encrypts party `j`'s output wire seed
`k j w (χ g α β)` under `bmr90MaskKey` and encrypts the external output bit `χ g α β` under
`bmr90MaskBit`. -/
@[expose] def bmrGarbleRow [NeZero κ] (g : Fin nGates) (α β : Bool) : BMR90Row n κ :=
  let u := C.leftWire g
  let v := C.rightWire g
  let w := bmr90GateWire g
  let χ := bmr90GateOutBit mask C g α β
  (fun j => bmr90MaskKey F (fun i => k i u α) (fun i => k i v β) g α β j + k j w χ,
   bmr90MaskBit F (fun i => k i u α) (fun i => k i v β) g α β + bmr90BoolToZMod2 χ)

/-- Full BMR '90 garbled table for circuit `C`. -/
@[expose] def bmr90GarbleTable [NeZero κ] : BMR90Table n κ nGates :=
  fun r => bmrGarbleRow F k mask C r.gate r.leftBit r.rightBit

/-- Active external (masked) signal bit `z_w = v_w ⊕ Λ_w` on wire `w` for input `x`. -/
@[expose] def bmr90ActiveBit (x : Fin nIn → Bool) (w : BMR90Wire nIn nGates) : Bool :=
  xor (C.evalWire x w) (bmr90TotalMask mask w)

/-- Active super-key `K_w = (k_0,w,z_w, ..., k_{n-1},w,z_w)` on wire `w` for input `x`. -/
@[expose] def bmr90ActiveKey (x : Fin nIn → Bool) (w : BMR90Wire nIn nGates) : BMR90SuperKey n κ :=
  fun j => k j w (bmr90ActiveBit mask C x w)

/-- On the active input bits `(z_u, z_v)`, `bmr90GateOutBit` equals the active output bit `z_w`. -/
theorem bmr90GateOutBit_active (x : Fin nIn → Bool) (g : Fin nGates) :
    bmr90GateOutBit mask C g (bmr90ActiveBit mask C x (C.leftWire g))
        (bmr90ActiveBit mask C x (C.rightWire g)) = bmr90ActiveBit mask C x (bmr90GateWire g) := by
  simp only [bmr90GateOutBit, bmr90ActiveBit, Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
    C.evalWire_gate]

/-- 0-round local evaluation of a single BMR '90 garbled gate `g`. -/
@[expose] def bmr90EvalGate [NeZero κ] (table : BMR90Table n κ nGates) (g : Fin nGates)
    (zu zv : Bool) (ku kv : BMR90SuperKey n κ) : BMR90SuperKey n κ × Bool :=
  let row := table ⟨g, zu, zv⟩
  (fun j => row.1 j + bmr90MaskKey F ku kv g zu zv j,
   bmr90ZMod2ToBool (row.2 + bmr90MaskBit F ku kv g zu zv))

/-- **Single-gate correctness of BMR '90 evaluation**: evaluating gate `g` on active super-keys
`(K_u, K_v)` and active external bits `(z_u, z_v)` recovers `(K_w, z_w)`. -/
theorem bmr90Gate_eval_correct [NeZero κ] (x : Fin nIn → Bool) (g : Fin nGates) :
    bmr90EvalGate F (bmr90GarbleTable F k mask C) g
        (bmr90ActiveBit mask C x (C.leftWire g)) (bmr90ActiveBit mask C x (C.rightWire g))
        (bmr90ActiveKey k mask C x (C.leftWire g)) (bmr90ActiveKey k mask C x (C.rightWire g)) =
      (bmr90ActiveKey k mask C x (bmr90GateWire g), bmr90ActiveBit mask C x (bmr90GateWire g)) := by
  unfold bmr90EvalGate bmr90GarbleTable bmrGarbleRow bmr90ActiveKey
  dsimp only
  rw [bmr90GateOutBit_active]
  refine Prod.ext (funext fun j => ?_) ?_
  · dsimp only
    rw [add_comm _ (k j _ _), bmr90Key_add_cancel_right]
  · dsimp only
    rw [add_comm _ (bmr90BoolToZMod2 _), bmr90ZMod2_add_cancel_right, bmr90ZMod2ToBool_boolToZMod2]

/-- 0-round local wire evaluation returning `(K_w, z_w)` on wire `w`. -/
@[expose] def bmr90EvalWire [NeZero κ] (table : BMR90Table n κ nGates) (inBits : Fin nIn → Bool)
    (inKeys : Fin nIn → BMR90SuperKey n κ) (w : BMR90Wire nIn nGates) : BMR90SuperKey n κ × Bool :=
  C.foldWire (fun i => (inKeys i, inBits i))
    (fun g lV rV => bmr90EvalGate F table g lV.2 rV.2 lV.1 rV.1) (0, false) w

/-- **0-round local BMR '90 evaluation**: evaluates the garbled circuit purely locally from the
garbled table, active input bits, active input super-keys, and output wire mask. -/
@[expose] def bmr90Eval [NeZero κ] (table : BMR90Table n κ nGates) (inBits : Fin nIn → Bool)
    (inKeys : Fin nIn → BMR90SuperKey n κ) (outMask : Bool) : Bool :=
  xor (bmr90EvalWire F C table inBits inKeys C.outWire).2 outMask

/-- Unfolding `bmr90EvalWire` on an input wire. -/
@[simp] theorem bmr90EvalWire_input [NeZero κ] (table : BMR90Table n κ nGates)
    (inBits : Fin nIn → Bool) (inKeys : Fin nIn → BMR90SuperKey n κ) (i : Fin nIn) :
    bmr90EvalWire F C table inBits inKeys (bmr90InputWire i) = (inKeys i, inBits i) :=
  C.foldWire_input _ _ _ i

/-- Unfolding `bmr90EvalWire` on a gate output wire. -/
theorem bmr90EvalWire_gate [NeZero κ] (table : BMR90Table n κ nGates) (inBits : Fin nIn → Bool)
    (inKeys : Fin nIn → BMR90SuperKey n κ) (g : Fin nGates) :
    bmr90EvalWire F C table inBits inKeys (bmr90GateWire g) =
      bmr90EvalGate F table g
        (bmr90EvalWire F C table inBits inKeys (C.leftWire g)).2
        (bmr90EvalWire F C table inBits inKeys (C.rightWire g)).2
        (bmr90EvalWire F C table inBits inKeys (C.leftWire g)).1
        (bmr90EvalWire F C table inBits inKeys (C.rightWire g)).1 :=
  C.foldWire_gate _ _ _ g

/-- Wire-level correctness: 0-round local evaluation recovers `(K_w, z_w)` on every wire `w`. -/
theorem bmr90EvalWire_correct [NeZero κ] (x : Fin nIn → Bool) (w : BMR90Wire nIn nGates) :
    bmr90EvalWire F C (bmr90GarbleTable F k mask C)
        (fun i => bmr90ActiveBit mask C x (bmr90InputWire i))
        (fun i => bmr90ActiveKey k mask C x (bmr90InputWire i)) w =
      (bmr90ActiveKey k mask C x w, bmr90ActiveBit mask C x w) := by
  apply C.wire_induction _ _ w
  · intro i
    exact bmr90EvalWire_input F C _ _ _ i
  · intro g hl hr
    rw [bmr90EvalWire_gate, hl, hr]
    exact bmr90Gate_eval_correct F k mask C x g

/-- **Full circuit correctness of BMR '90**: for every Boolean circuit `C`, input `x`, PRF `F`,
wire seeds `k`, and mask shares `mask`, 0-round local evaluation `bmr90Eval` returns `C.eval x`. -/
theorem bmr90Eval_correct [NeZero κ] (x : Fin nIn → Bool) :
    bmr90Eval F C (bmr90GarbleTable F k mask C)
        (fun i => bmr90ActiveBit mask C x (bmr90InputWire i))
        (fun i => bmr90ActiveKey k mask C x (bmr90InputWire i))
        (bmr90TotalMask mask C.outWire) = C.eval x := by
  rw [bmr90Eval, bmr90EvalWire_correct]
  simp only [bmr90ActiveBit, BMRCircuit.eval, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

end GarbleEval

/-! ### 3. Constant-Round Garbling: Degree-3 Polynomials and BGW Instantiation -/

/-- Locally computable party inputs for a single garbled gate row bit. -/
inductive BMR90LocalVar (n : ℕ) where
  /-- Party `i`'s mask share `λ_u^{(i)}` on the gate's left input wire. -/
  | maskLeft (i : Fin n)
  /-- Party `i`'s mask share `λ_v^{(i)}` on the gate's right input wire. -/
  | maskRight (i : Fin n)
  /-- Party `i`'s mask share `λ_w^{(i)}` on the gate's output wire. -/
  | maskOut (i : Fin n)
  /-- Party `i`'s locally computed left-slot PRF output bit. -/
  | prfLeft (i : Fin n)
  /-- Party `i`'s locally computed right-slot PRF output bit. -/
  | prfRight (i : Fin n)
  /-- Target party `j`'s output wire seed bit for external bit `false`. -/
  | outSeedFalse
  /-- Target party `j`'s output wire seed bit for external bit `true`. -/
  | outSeedTrue
  deriving DecidableEq

section DegreeThree

open MvPolynomial

/-- Algebraic normal form over `ZMod 2` of any binary Boolean gate `op` composed with `px, py`. -/
@[expose] noncomputable def bmr90GatePoly {σ : Type*} (op : Bool → Bool → Bool)
    (px py : MvPolynomial σ (ZMod 2)) : MvPolynomial σ (ZMod 2) :=
  let c00 := bmr90BoolToZMod2 (op false false)
  let c10 := bmr90BoolToZMod2 (op true false)
  let c01 := bmr90BoolToZMod2 (op false true)
  let c11 := bmr90BoolToZMod2 (op true true)
  C c00 + C (c00 + c10) * px + C (c00 + c01) * py + C (c00 + c10 + c01 + c11) * (px * py)

private lemma bmr90GatePoly_eval {σ : Type*} (op : Bool → Bool → Bool)
    (px py : MvPolynomial σ (ZMod 2)) (env : σ → ZMod 2) :
    eval env (bmr90GatePoly op px py) =
      bmr90BoolToZMod2 (op (bmr90ZMod2ToBool (eval env px)) (bmr90ZMod2ToBool (eval env py))) := by
  have h4 : ∀ (a b c d x y : ZMod 2),
      a + (a + b) * x + (a + c) * y + (a + b + c + d) * (x * y) =
        if x = 1 then (if y = 1 then d else b) else (if y = 1 then c else a) := by
    intro a b c d x y
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      fin_cases x <;> fin_cases y <;> decide
  simp only [bmr90GatePoly, map_add, map_mul, eval_C, h4, bmr90ZMod2ToBool]
  split_ifs with hx hy hy <;> simp only [hx, hy, decide_true, decide_false]

/-- Explicit degree-`≤ 2` polynomial over `ZMod 2` for `χ(g, α, β)` (depth-independent). -/
@[expose] noncomputable def bmr90ChiPoly (n : ℕ) (op : Bool → Bool → Bool) (α β : Bool) :
    MvPolynomial (BMR90LocalVar n) (ZMod 2) :=
  let px := C (bmr90BoolToZMod2 α) + ∑ i : Fin n, X (.maskLeft i)
  let py := C (bmr90BoolToZMod2 β) + ∑ i : Fin n, X (.maskRight i)
  bmr90GatePoly op px py + ∑ i : Fin n, X (.maskOut i)

/-- Explicit degree-`≤ 3` polynomial over `ZMod 2` for bit `b` of party `j`'s encrypted output
key share in row `(g, α, β)` (independent of circuit size and depth). -/
@[expose] noncomputable def bmr90GarbleRowKeyPoly (n : ℕ) (op : Bool → Bool → Bool)
    (α β : Bool) : MvPolynomial (BMR90LocalVar n) (ZMod 2) :=
  (∑ i : Fin n, (X (.prfLeft i) + X (.prfRight i))) + X .outSeedFalse +
    bmr90ChiPoly n op α β * (X .outSeedFalse + X .outSeedTrue)

/-- Explicit degree-`≤ 2` polynomial over `ZMod 2` for the encrypted output signal bit of
row `(g, α, β)` (independent of circuit size and depth). -/
@[expose] noncomputable def bmr90GarbleRowSignalPoly (n : ℕ) (op : Bool → Bool → Bool)
    (α β : Bool) : MvPolynomial (BMR90LocalVar n) (ZMod 2) :=
  (∑ i : Fin n, (X (.prfLeft i) + X (.prfRight i))) + bmr90ChiPoly n op α β

/-- Parties' local variable assignment for bit `b` of party `j`'s key share in row `(g, α, β)`. -/
@[expose] def bmr90LocalKeyAssign {n κ nIn nGates : ℕ} (F : BMR90PRF n κ nGates)
    (k : BMR90WireSeeds n κ nIn nGates) (mask : BMR90MaskShares n nIn nGates)
    (C : BMRCircuit nIn nGates) (g : Fin nGates) (α β : Bool) (j : Fin n) (b : Fin κ) :
    BMR90LocalVar n → ZMod 2
  | .maskLeft i => bmr90BoolToZMod2 (mask i (C.leftWire g))
  | .maskRight i => bmr90BoolToZMod2 (mask i (C.rightWire g))
  | .maskOut i => bmr90BoolToZMod2 (mask i (bmr90GateWire g))
  | .prfLeft i => F (k i (C.leftWire g) α) (g, α, β, false, some j) b
  | .prfRight i => F (k i (C.rightWire g) β) (g, α, β, true, some j) b
  | .outSeedFalse => k j (bmr90GateWire g) false b
  | .outSeedTrue => k j (bmr90GateWire g) true b

/-- Parties' local variable assignment for the encrypted signal bit of row `(g, α, β)`. -/
@[expose] def bmr90LocalSignalAssign {n κ nIn nGates : ℕ} [NeZero κ] (F : BMR90PRF n κ nGates)
    (k : BMR90WireSeeds n κ nIn nGates) (mask : BMR90MaskShares n nIn nGates)
    (C : BMRCircuit nIn nGates) (g : Fin nGates) (α β : Bool) : BMR90LocalVar n → ZMod 2
  | .maskLeft i => bmr90BoolToZMod2 (mask i (C.leftWire g))
  | .maskRight i => bmr90BoolToZMod2 (mask i (C.rightWire g))
  | .maskOut i => bmr90BoolToZMod2 (mask i (bmr90GateWire g))
  | .prfLeft i => F (k i (C.leftWire g) α) (g, α, β, false, none) ⟨0, NeZero.pos κ⟩
  | .prfRight i => F (k i (C.rightWire g) β) (g, α, β, true, none) ⟨0, NeZero.pos κ⟩
  | .outSeedFalse => 0
  | .outSeedTrue => 0

private lemma bmr90ChiPoly_eval_of_masks {n nIn nGates : ℕ} (mask : BMR90MaskShares n nIn nGates)
    (C : BMRCircuit nIn nGates) (g : Fin nGates) (α β : Bool) (env : BMR90LocalVar n → ZMod 2)
    (hl : ∀ i, env (.maskLeft i) = bmr90BoolToZMod2 (mask i (C.leftWire g)))
    (hr : ∀ i, env (.maskRight i) = bmr90BoolToZMod2 (mask i (C.rightWire g)))
    (ho : ∀ i, env (.maskOut i) = bmr90BoolToZMod2 (mask i (bmr90GateWire g))) :
    eval env (bmr90ChiPoly n (C.op g) α β) = bmr90BoolToZMod2 (bmr90GateOutBit mask C g α β) := by
  simp only [bmr90ChiPoly, map_add, bmr90GatePoly_eval, eval_C, map_sum, eval_X, hl, hr, ho,
    ← bmr90BoolToZMod2_totalMask, ← bmr90BoolToZMod2_xor, bmr90ZMod2ToBool_boolToZMod2,
    bmr90GateOutBit]

/-- **Constant-round garbling theorem (BMR '90)**: every garbled gate row bit — both every key
share bit `(bmrGarbleRow ...).1 j b` and the encrypted signal bit `(bmrGarbleRow ...).2` — is an
exact evaluation of an explicit multivariate polynomial over `ZMod 2` in the parties' locally
computable values `(mask, k, F(k))` of total degree at most `3` (and `≤ 2` for the signal bit),
independent of circuit size `nGates` and circuit depth `D`. -/
theorem bmr90_garbleRow_degree_three {n κ nIn nGates : ℕ} [NeZero κ] (F : BMR90PRF n κ nGates)
    (k : BMR90WireSeeds n κ nIn nGates) (mask : BMR90MaskShares n nIn nGates)
    (C : BMRCircuit nIn nGates) (g : Fin nGates) (α β : Bool) (j : Fin n) (b : Fin κ) :
    (bmr90GarbleRowKeyPoly n (C.op g) α β).totalDegree ≤ 3 ∧
    (bmr90GarbleRowSignalPoly n (C.op g) α β).totalDegree ≤ 2 ∧
    eval (bmr90LocalKeyAssign F k mask C g α β j b) (bmr90GarbleRowKeyPoly n (C.op g) α β) =
      (bmrGarbleRow F k mask C g α β).1 j b ∧
    eval (bmr90LocalSignalAssign F k mask C g α β) (bmr90GarbleRowSignalPoly n (C.op g) α β) =
      (bmrGarbleRow F k mask C g α β).2 := by
  have hdegKey : (bmr90GarbleRowKeyPoly n (C.op g) α β).totalDegree ≤ 3 := by
    total_degree [bmr90GarbleRowKeyPoly, bmr90ChiPoly, bmr90GatePoly]
  have hdegSig : (bmr90GarbleRowSignalPoly n (C.op g) α β).totalDegree ≤ 2 := by
    total_degree [bmr90GarbleRowSignalPoly, bmr90ChiPoly, bmr90GatePoly]
  have hevalKey : eval (bmr90LocalKeyAssign F k mask C g α β j b)
      (bmr90GarbleRowKeyPoly n (C.op g) α β) = (bmrGarbleRow F k mask C g α β).1 j b := by
    have hchi := bmr90ChiPoly_eval_of_masks mask C g α β (bmr90LocalKeyAssign F k mask C g α β j b)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    simp only [bmr90GarbleRowKeyPoly, map_add, map_mul, map_sum, eval_X, hchi, bmrGarbleRow,
      bmr90MaskKey, Pi.add_apply, Finset.sum_apply, bmr90LocalKeyAssign]
    rw [add_assoc]
    congr 1
    cases bmr90GateOutBit mask C g α β
    · simp only [bmr90BoolToZMod2, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
    · simp only [bmr90BoolToZMod2, ↓reduceIte, one_mul]
      rw [← add_assoc, bmr90ZMod2_add_self, zero_add]
  have hevalSig : eval (bmr90LocalSignalAssign F k mask C g α β)
      (bmr90GarbleRowSignalPoly n (C.op g) α β) = (bmrGarbleRow F k mask C g α β).2 := by
    have hchi := bmr90ChiPoly_eval_of_masks mask C g α β (bmr90LocalSignalAssign F k mask C g α β)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    simp only [bmr90GarbleRowSignalPoly, map_add, map_sum, eval_X, hchi, bmrGarbleRow,
      bmr90MaskBit, Pi.add_apply, bmr90LocalSignalAssign]
  exact ⟨hdegKey, hdegSig, hevalKey, hevalSig⟩

end DegreeThree

section BGWInstantiation

open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.BGW
open Cslib.Crypto.Protocols.SecretSharing

/-- **2-Multiplication-Round BGW Instantiation of BMR '90 Row Garbling**: over any finite field `K`
with Shamir parameters `params : Shamir.Params K (Fin n)` satisfying `2 * params.threshold < n`,
two sequential 1-round invocations of `bgwDegreeReductionProtocol params` evaluate the two nested
products (`x_u * x_v` for `χ`, then `χ * (s₀ + s₁)` for the selected output key bit) of
`bmr90GarbleRowKeyPoly`, independent of circuit depth `D`. -/
theorem bmr90_bgw_twoRound_rowMul_correct {K : Type} [Field K] [Fintype K] {n : ℕ}
    (params : Shamir.Params K (Fin n)) (h2t : 2 * params.threshold < n)
    (r_u r_v r_χ r_d : Shamir.Randomness params) (x_u x_v c₀ c₁ c₂ c₃ l_w s₀ s₁ prfSum : K)
    {res₁ : ((i : Fin n) → PartyView (fun _ => K × K) (fun _ => Shamir.Randomness params)
        (allToAllSchedule n (spec := noOracleSpec) K) i) × (Fin n → K)}
    (hres₁ : res₁ ∈ ((bgwDegreeReductionProtocol params).evalWith noOracleWorld
        (fun i => (Shamir.share params r_u x_u i, Shamir.share params r_v x_v i))).support)
    {res₂ : ((i : Fin n) → PartyView (fun _ => K × K) (fun _ => Shamir.Randomness params)
        (allToAllSchedule n (spec := noOracleSpec) K) i) × (Fin n → K)}
    (hres₂ : res₂ ∈ ((bgwDegreeReductionProtocol params).evalWith noOracleWorld
        (fun i => (Shamir.share params r_χ
            (c₀ + c₁ * x_u + c₂ * x_v + c₃ * (x_u * x_v) + l_w) i,
          Shamir.share params r_d (s₀ + s₁) i))).support)
    {S : Finset (Fin n)} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S (S.restrict res₁.2) = x_u * x_v ∧
    prfSum + s₀ + Shamir.reconstruct params S (S.restrict res₂.2) =
      prfSum + s₀ + (c₀ + c₁ * x_u + c₂ * x_v + c₃ * (x_u * x_v) + l_w) * (s₀ + s₁) := by
  refine ⟨reconstruct_output_bgwDegreeReductionProtocol_eq_mul
      params h2t r_u r_v x_u x_v hres₁ hS, ?_⟩
  rw [reconstruct_output_bgwDegreeReductionProtocol_eq_mul params h2t r_χ r_d _ (s₀ + s₁) hres₂ hS]

end BGWInstantiation

/-! ### 4. Semi-Honest Privacy Against Any Proper Corrupt Coalition `I ⊂ Fin n` -/

/-- Corrupt parties' wire seed pairs for coalition `I`. -/
abbrev BMR90CorruptSeeds (n κ nIn nGates : ℕ) (I : Finset (Fin n)) : Type :=
  (i : I) → BMR90Wire nIn nGates → Bool → BMR90Key κ

/-- Corrupt parties' wire mask shares for coalition `I`. -/
abbrev BMR90CorruptMasks (n nIn nGates : ℕ) (I : Finset (Fin n)) : Type :=
  (i : I) → BMR90Wire nIn nGates → Bool

/-- Honest parties' active wire keys for coalition `I`. -/
abbrev BMR90HonestActiveKeys (n κ nIn nGates : ℕ) (I : Finset (Fin n)) : Type :=
  {j : Fin n // j ∉ I} → BMR90Wire nIn nGates → BMR90Key κ

/-- External (masked) Boolean bit assignment across all circuit wires. -/
abbrev BMR90WireBits (nIn nGates : ℕ) : Type := BMR90Wire nIn nGates → Bool

/-- The semi-honest view of a corrupt coalition `I : Finset (Fin n)` in the BMR '90 protocol. -/
@[ext] structure BMR90View (n κ nIn nGates : ℕ) (I : Finset (Fin n)) where
  /-- Corrupt parties' full wire seed pairs. -/
  corruptKeys : BMR90CorruptSeeds n κ nIn nGates I
  /-- Corrupt parties' wire mask shares. -/
  corruptMasks : BMR90CorruptMasks n nIn nGates I
  /-- Active external masked bits revealed on input wires. -/
  inputActiveBits : Fin nIn → Bool
  /-- Active super-keys revealed on input wires. -/
  inputActiveKeys : Fin nIn → BMR90SuperKey n κ
  /-- Publicly opened garbled gate table. -/
  table : BMR90Table n κ nGates
  /-- Total mask of the output wire, enabling output decoding. -/
  outputMask : Bool

section Privacy

variable {n κ nIn nGates : ℕ} (F : BMR90PRF n κ nGates) (C : BMRCircuit nIn nGates)
  (I : Finset (Fin n))

/-- Real view of coalition `I` for circuit `C`, input `x`, seeds `k`, and mask shares `mask`. -/
@[expose] def bmr90RealView [NeZero κ] (x : Fin nIn → Bool) (k : BMR90WireSeeds n κ nIn nGates)
    (mask : BMR90MaskShares n nIn nGates) : BMR90View n κ nIn nGates I where
  corruptKeys i := k i.val
  corruptMasks i := mask i.val
  inputActiveBits i := bmr90ActiveBit mask C x (bmr90InputWire i)
  inputActiveKeys i := bmr90ActiveKey k mask C x (bmr90InputWire i)
  table := bmr90GarbleTable F k mask C
  outputMask := bmr90TotalMask mask C.outWire

/-- The real semi-honest privacy experiment for coalition `I` and distinguisher `D`. -/
@[expose] noncomputable def bmr90RealGame [NeZero κ] (x : Fin nIn → Bool)
    (D : BMR90View n κ nIn nGates I → ProbComp Bool) : Game :=
  ProbComp.eval do
    let k ← ProbComp.uniform (BMR90WireSeeds n κ nIn nGates)
    let mask ← ProbComp.uniform (BMR90MaskShares n nIn nGates)
    D (bmr90RealView F C I x k mask)

/-- Active super-key assembled by the simulator from corrupt seeds and honest active keys. -/
@[expose] def bmr90SimActiveKey (cK : BMR90CorruptSeeds n κ nIn nGates I)
    (hK : BMR90HonestActiveKeys n κ nIn nGates I) (z : BMR90WireBits nIn nGates)
    (w : BMR90Wire nIn nGates) : BMR90SuperKey n κ :=
  fun j => if hj : j ∈ I then cK ⟨j, hj⟩ w (z w) else hK ⟨j, hj⟩ w

/-- Deterministic core of the BMR '90 semi-honest simulator: given ONLY the output `y` (no input
`x`), builds active rows from simulated active keys and fills every inactive row
`(α, β) ≠ (z_u, z_v)` with uniform random entries `R (g, α, β)`. -/
@[expose] def bmr90SimViewOf [NeZero κ] (y : Bool) (cK : BMR90CorruptSeeds n κ nIn nGates I)
    (cM : BMR90CorruptMasks n nIn nGates I) (hK : BMR90HonestActiveKeys n κ nIn nGates I)
    (z : BMR90WireBits nIn nGates) (R : BMR90Table n κ nGates) : BMR90View n κ nIn nGates I where
  corruptKeys := cK
  corruptMasks := cM
  inputActiveBits i := z (bmr90InputWire i)
  inputActiveKeys i := bmr90SimActiveKey I cK hK z (bmr90InputWire i)
  table r :=
    let g := r.gate
    let α := r.leftBit
    let β := r.rightBit
    if α = z (C.leftWire g) ∧ β = z (C.rightWire g) then
      let ku := bmr90SimActiveKey I cK hK z (C.leftWire g)
      let kv := bmr90SimActiveKey I cK hK z (C.rightWire g)
      let kw := bmr90SimActiveKey I cK hK z (bmr90GateWire g)
      (fun j => bmr90MaskKey F ku kv g α β j + kw j,
       bmr90MaskBit F ku kv g α β + bmr90BoolToZMod2 (z (bmr90GateWire g)))
    else R r
  outputMask := xor (z C.outWire) y

/-- Simulator correctness: 0-round local evaluation of any simulated view outputs `y`. -/
theorem bmr90Eval_simViewOf [NeZero κ] (y : Bool) (cK : BMR90CorruptSeeds n κ nIn nGates I)
    (cM : BMR90CorruptMasks n nIn nGates I) (hK : BMR90HonestActiveKeys n κ nIn nGates I)
    (z : BMR90WireBits nIn nGates) (R : BMR90Table n κ nGates) :
    let V := bmr90SimViewOf F C I y cK cM hK z R
    bmr90Eval F C V.table V.inputActiveBits V.inputActiveKeys V.outputMask = y := by
  intro V
  have hwire : ∀ w : BMR90Wire nIn nGates,
      bmr90EvalWire F C V.table V.inputActiveBits V.inputActiveKeys w =
        (bmr90SimActiveKey I cK hK z w, z w) :=
    C.wire_induction (fun i => bmr90EvalWire_input F C _ _ _ i) fun g hl hr => by
      rw [bmr90EvalWire_gate, hl, hr]
      simp only [bmr90EvalGate, V, bmr90SimViewOf, and_self, ↓reduceIte]
      refine Prod.ext (funext fun j => ?_) ?_
      · dsimp only
        rw [add_comm _ (bmr90SimActiveKey I cK hK z (bmr90GateWire g) j),
          bmr90Key_add_cancel_right]
      · dsimp only
        rw [add_comm _ (bmr90BoolToZMod2 _), bmr90ZMod2_add_cancel_right,
          bmr90ZMod2ToBool_boolToZMod2]
  rw [bmr90Eval, hwire C.outWire]
  simp only [V, bmr90SimViewOf, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- The BMR '90 semi-honest simulator, depending only on `(F, C, I, y)` and not on `x`. -/
@[expose] noncomputable def bmr90Sim [NeZero κ] (y : Bool) :
    ProbComp (BMR90View n κ nIn nGates I) := do
  let cK ← ProbComp.uniform (BMR90CorruptSeeds n κ nIn nGates I)
  let cM ← ProbComp.uniform (BMR90CorruptMasks n nIn nGates I)
  let hK ← ProbComp.uniform (BMR90HonestActiveKeys n κ nIn nGates I)
  let z ← ProbComp.uniform (BMR90WireBits nIn nGates)
  let R ← ProbComp.uniform (BMR90Table n κ nGates)
  return bmr90SimViewOf F C I y cK cM hK z R

/-- The simulated semi-honest privacy experiment for coalition `I` and distinguisher `D`. -/
@[expose] noncomputable def bmr90SimGame [NeZero κ] (x : Fin nIn → Bool)
    (D : BMR90View n κ nIn nGates I → ProbComp Bool) : Game :=
  ProbComp.eval do
    let V ← bmr90Sim F C I (C.eval x)
    D V

/-- Row `(g, α, β)` is hidden below wire index `j` if some input wire has index `< j` and
carries an inactive colour. -/
@[expose] def BMR90IsHidden (z : BMR90WireBits nIn nGates) (j : ℕ) (g : Fin nGates)
    (α β : Bool) : Prop :=
  (α ≠ z (C.leftWire g) ∧ (C.leftWire g).val < j) ∨
    (β ≠ z (C.rightWire g) ∧ (C.rightWire g).val < j)

instance (z : BMR90WireBits nIn nGates) (j : ℕ) (g : Fin nGates) (α β : Bool) :
    Decidable (BMR90IsHidden C z j g α β) := by
  unfold BMR90IsHidden
  infer_instance

/-- Slot `side` (`false` = left, `true` = right) of row `(g, α, β)` is a target of hybrid step `j`
when it reads wire `j` with its inactive colour. -/
@[expose] def BMR90IsTarget (z : BMR90WireBits nIn nGates) (j : ℕ) (g : Fin nGates)
    (α β side : Bool) : Prop :=
  if side then β ≠ z (C.rightWire g) ∧ (C.rightWire g).val = j
  else α ≠ z (C.leftWire g) ∧ (C.leftWire g).val = j

instance (z : BMR90WireBits nIn nGates) (j : ℕ) (g : Fin nGates) (α β side : Bool) :
    Decidable (BMR90IsTarget C z j g α β side) := by
  unfold BMR90IsTarget
  infer_instance

variable (h₀ : Fin n)

/-- Single party/slot mask term inside `bmr90HybridRow`. -/
@[expose] def bmr90HybridTerm (x : Fin nIn → Bool) (j : ℕ) (k : BMR90WireSeeds n κ nIn nGates)
    (mask : BMR90MaskShares n nIn nGates) (O : BMR90PRFInput n nGates → BMR90Key κ)
    (g : Fin nGates) (α β side : Bool) (i : Fin n) (slot : Option (Fin n)) : BMR90Key κ :=
  if i = h₀ ∧ BMR90IsTarget C (bmr90ActiveBit mask C x) j g α β side then O (g, α, β, side, slot)
  else if side then F (k i (C.rightWire g) β) (g, α, β, true, slot)
  else F (k i (C.leftWire g) α) (g, α, β, false, slot)

/-- Hybrid row `r = (g, α, β)` at step `j` with honest pivot `h₀` and external PRF oracle `O`. -/
@[expose] def bmr90HybridRow [NeZero κ] (x : Fin nIn → Bool) (j : ℕ)
    (k : BMR90WireSeeds n κ nIn nGates) (mask : BMR90MaskShares n nIn nGates)
    (R : BMR90Table n κ nGates) (O : BMR90PRFInput n nGates → BMR90Key κ)
    (r : BMR90RowIdx nGates) : BMR90Row n κ :=
  let g := r.gate
  let α := r.leftBit
  let β := r.rightBit
  if BMR90IsHidden C (bmr90ActiveBit mask C x) j g α β then R r
  else
    let χ := bmr90GateOutBit mask C g α β
    (fun j' => (∑ i : Fin n,
        (bmr90HybridTerm F C h₀ x j k mask O g α β false i (some j') +
          bmr90HybridTerm F C h₀ x j k mask O g α β true i (some j'))) + k j' (bmr90GateWire g) χ,
     (∑ i : Fin n, (bmr90HybridTerm F C h₀ x j k mask O g α β false i none +
        bmr90HybridTerm F C h₀ x j k mask O g α β true i none) ⟨0, NeZero.pos κ⟩) +
      bmr90BoolToZMod2 χ)

/-- Hybrid view `j` with honest pivot `h₀` and external PRF oracle `O`. -/
@[expose] def bmr90HybridView [NeZero κ] (x : Fin nIn → Bool) (j : ℕ)
    (k : BMR90WireSeeds n κ nIn nGates) (mask : BMR90MaskShares n nIn nGates)
    (R : BMR90Table n κ nGates) (O : BMR90PRFInput n nGates → BMR90Key κ) :
    BMR90View n κ nIn nGates I where
  corruptKeys i := k i.val
  corruptMasks i := mask i.val
  inputActiveBits i := bmr90ActiveBit mask C x (bmr90InputWire i)
  inputActiveKeys i := bmr90ActiveKey k mask C x (bmr90InputWire i)
  table := bmr90HybridRow F C h₀ x j k mask R O
  outputMask := bmr90TotalMask mask C.outWire

/-- The real PRF oracle answers for honest pivot `h₀` under seed assignment `k`. -/
@[expose] def bmr90RealOracle (k : BMR90WireSeeds n κ nIn nGates) :
    BMR90PRFInput n nGates → BMR90Key κ
  | (g, α, β, side, slot) =>
    if side then F (k h₀ (C.rightWire g) β) (g, α, β, true, slot)
    else F (k h₀ (C.leftWire g) α) (g, α, β, false, slot)

/-- Hybrid experiment `j`: rows hidden below wire `j` are uniform filler; all other rows are
real BMR '90 rows. -/
@[expose] noncomputable def bmr90HybridGame [NeZero κ] (x : Fin nIn → Bool)
    (D : BMR90View n κ nIn nGates I → ProbComp Bool) (j : ℕ) : Game :=
  ProbComp.eval do
    let k ← ProbComp.uniform (BMR90WireSeeds n κ nIn nGates)
    let mask ← ProbComp.uniform (BMR90MaskShares n nIn nGates)
    let R ← ProbComp.uniform (BMR90Table n κ nGates)
    D (bmr90HybridView F C I h₀ x j k mask R (bmr90RealOracle F C h₀ k))

/-- The PRF adversary for hybrid step `j`: embeds its PRF challenge key as honest party `h₀`'s
inactive wire seed on wire `j`, tabulates the oracle across `BMR90PRFInput n nGates`, builds
`bmr90HybridView`, and runs `D`. -/
@[expose] noncomputable def bmr90Reduction [NeZero κ] (x : Fin nIn → Bool)
    (D : BMR90View n κ nIn nGates I → ProbComp Bool) (j : ℕ) :
    ProbOracleComp (fun _ : BMR90PRFInput n nGates => BMR90Key κ) Bool := do
  let k ← ProbOracleComp.sample (ProbComp.uniform (BMR90WireSeeds n κ nIn nGates))
  let mask ← ProbOracleComp.sample (ProbComp.uniform (BMR90MaskShares n nIn nGates))
  let R ← ProbOracleComp.sample (ProbComp.uniform (BMR90Table n κ nGates))
  let O ← ProbOracleComp.tabulate id (Finset.univ : Finset (BMR90PRFInput n nGates)).toList
  ProbOracleComp.sample (D (bmr90HybridView F C I h₀ x j k mask R O))

section HybridProofs

variable (x : Fin nIn → Bool)

private lemma bmr90HybridTerm_realOracle (j : ℕ) (k : BMR90WireSeeds n κ nIn nGates)
    (mask : BMR90MaskShares n nIn nGates) (g : Fin nGates) (α β side : Bool) (i : Fin n)
    (slot : Option (Fin n)) :
    bmr90HybridTerm F C h₀ x j k mask (bmr90RealOracle F C h₀ k) g α β side i slot =
      if side then F (k i (C.rightWire g) β) (g, α, β, true, slot)
      else F (k i (C.leftWire g) α) (g, α, β, false, slot) := by
  unfold bmr90HybridTerm bmr90RealOracle
  split_ifs <;> simp_all

private lemma bmr90HybridRow_realOracle [NeZero κ] (j : ℕ) (k : BMR90WireSeeds n κ nIn nGates)
    (mask : BMR90MaskShares n nIn nGates) (R : BMR90Table n κ nGates) (r : BMR90RowIdx nGates) :
    bmr90HybridRow F C h₀ x j k mask R (bmr90RealOracle F C h₀ k) r =
      if BMR90IsHidden C (bmr90ActiveBit mask C x) j r.gate r.leftBit r.rightBit then R r
      else bmrGarbleRow F k mask C r.gate r.leftBit r.rightBit := by
  unfold bmr90HybridRow
  dsimp only
  split_ifs
  · rfl
  · simp only [bmr90HybridTerm_realOracle, Bool.false_eq_true, ↓reduceIte, bmrGarbleRow,
      bmr90MaskKey, bmr90MaskBit]

variable (D : BMR90View n κ nIn nGates I → ProbComp Bool)

/-- Each PRF hybrid reduction makes at most `Fintype.card (BMR90PRFInput n nGates)` queries. -/
theorem bmr90_isQueryBounded_reduction [NeZero κ] (j : ℕ) :
    (bmr90Reduction F C I h₀ x D j).IsQueryBounded (Fintype.card (BMR90PRFInput n nGates)) := by
  have h := (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : BMR90PRFInput n nGates =>
      BMR90Key κ) (ProbComp.uniform (BMR90WireSeeds n κ nIn nGates))).bind fun k =>
    (ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform (BMR90MaskShares n nIn nGates))).bind
      fun mask =>
    (ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform (BMR90Table n κ nGates))).bind fun R =>
    (ProbOracleComp.isQueryBounded_tabulate (R := BMR90Key κ) id
      (Finset.univ : Finset (BMR90PRFInput n nGates)).toList).bind fun O =>
    ProbOracleComp.IsQueryBounded.sample (D (bmr90HybridView F C I h₀ x j k mask R O))
  simp only [Finset.length_toList, Finset.card_univ, Nat.zero_add, Nat.add_zero] at h
  exact h

private theorem bmr90_eval_run_reduction [NeZero κ] (j : ℕ)
    (f : BMR90PRFInput n nGates → BMR90Key κ) :
    ProbComp.eval ((bmr90Reduction F C I h₀ x D j).run fun inp => pure (f inp)) =
      (PMF.uniformOfFintype (BMR90WireSeeds n κ nIn nGates)).bind fun k =>
        (PMF.uniformOfFintype (BMR90MaskShares n nIn nGates)).bind fun mask =>
          (PMF.uniformOfFintype (BMR90Table n κ nGates)).bind fun R =>
            ProbComp.eval (D (bmr90HybridView F C I h₀ x j k mask R f)) := by
  simp only [ProbOracleComp.run, bmr90Reduction, interp_norm, ProbOracleComp.interpret_tabulate,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, Finset.mem_toList, Finset.mem_univ,
    ite_true, id_eq]

/-- Hybrid `0` equals the real BMR '90 privacy experiment. -/
theorem bmr90_hybridGame_zero [NeZero κ] :
    bmr90HybridGame F C I h₀ x D 0 = bmr90RealGame F C I x D := by
  have hv : ∀ k mask R,
      bmr90HybridView F C I h₀ x 0 k mask R (bmr90RealOracle F C h₀ k) =
        bmr90RealView F C I x k mask := fun k mask R => by
    ext1 <;> try rfl
    funext r
    dsimp only [bmr90HybridView, bmr90RealView, bmr90GarbleTable]
    rw [bmr90HybridRow_realOracle]
    have h0 : ¬ BMR90IsHidden C (bmr90ActiveBit mask C x) 0 r.gate r.leftBit r.rightBit := by
      rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;> exact Nat.not_lt_zero _ hlt
    simp only [h0, ↓reduceIte]
  simp only [bmr90HybridGame, bmr90RealGame, hv, ProbComp.eval_bind, ProbComp.eval_uniform,
    PMF.bind_const]

private def bmr90UpdateSeed (k : BMR90WireSeeds n κ nIn nGates)
    (i₀ : Fin n) (w₀ : BMR90Wire nIn nGates) (c₀ : Bool) (val : BMR90Key κ) :
    BMR90WireSeeds n κ nIn nGates :=
  fun i w c => if i = i₀ ∧ w = w₀ ∧ c = c₀ then val else k i w c
private theorem bmr90_uniformOfFintype_updateSeed {γ : Type*} (i₀ : Fin n)
    (w₀ : BMR90Wire nIn nGates) (c₀ : Bool) (f : BMR90WireSeeds n κ nIn nGates → PMF γ) :
    (PMF.uniformOfFintype (BMR90Key κ)).bind (fun val =>
      (PMF.uniformOfFintype (BMR90WireSeeds n κ nIn nGates)).bind fun k =>
        f (bmr90UpdateSeed k i₀ w₀ c₀ val)) =
      (PMF.uniformOfFintype (BMR90WireSeeds n κ nIn nGates)).bind f := by
  have hid : ∀ (k : BMR90WireSeeds n κ nIn nGates) (val : BMR90Key κ),
      bmr90UpdateSeed (bmr90UpdateSeed k i₀ w₀ c₀ val) i₀ w₀ c₀ (k i₀ w₀ c₀) = k :=
    fun k val => funext fun i => funext fun w => funext fun c => by
      simp only [bmr90UpdateSeed]
      split_ifs with h
      · obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
      · rfl
  let e : (BMR90Key κ × BMR90WireSeeds n κ nIn nGates) ≃
      (BMR90WireSeeds n κ nIn nGates × BMR90Key κ) :=
    { toFun := fun p => (bmr90UpdateSeed p.2 i₀ w₀ c₀ p.1, p.2 i₀ w₀ c₀)
      invFun := fun q => (q.1 i₀ w₀ c₀, bmr90UpdateSeed q.1 i₀ w₀ c₀ q.2)
      left_inv := fun ⟨v, k⟩ => Prod.ext (by simp only [bmr90UpdateSeed, and_self, ↓reduceIte])
        (hid k v)
      right_inv := fun ⟨k, v⟩ => Prod.ext (hid k v)
        (by simp only [bmr90UpdateSeed, and_self, ↓reduceIte]) }
  exact Cslib.Probability.PMF.uniformOfFintype_bind_bind_fst_equiv e f
private lemma bmr90HybridTerm_updateSeed {j : ℕ} (hj : j < nIn + nGates) (key₀ : BMR90Key κ)
    (k : BMR90WireSeeds n κ nIn nGates) (mask : BMR90MaskShares n nIn nGates)
    (g : Fin nGates) (α β side : Bool) (i : Fin n) (slot : Option (Fin n)) :
    let w₀ : BMR90Wire nIn nGates := ⟨j, hj⟩
    let k' := bmr90UpdateSeed k h₀ w₀ (!(bmr90ActiveBit mask C x w₀)) key₀
    bmr90HybridTerm F C h₀ x j k mask (fun inp => F key₀ inp) g α β side i slot =
      bmr90HybridTerm F C h₀ x j k' mask (bmr90RealOracle F C h₀ k') g α β side i slot := by
  intro w₀ k'
  have hiff : ∀ (w : BMR90Wire nIn nGates) (c : Bool),
      (i = h₀ ∧ c ≠ bmr90ActiveBit mask C x w ∧ w.val = j) ↔
        (i = h₀ ∧ w = w₀ ∧ c = !(bmr90ActiveBit mask C x w₀)) := fun w c =>
    ⟨fun ⟨hi, hne, hv⟩ =>
      have hw : w = w₀ := Fin.ext hv
      ⟨hi, hw, hw ▸ Bool.eq_not_of_ne hne⟩,
     fun ⟨hi, hw, hc⟩ => ⟨hi, hw ▸ hc ▸ (Bool.ne_not.mpr rfl).symm, congrArg Fin.val hw⟩⟩
  rw [bmr90HybridTerm_realOracle]
  unfold bmr90HybridTerm
  cases side <;>
    simp only [BMR90IsTarget, Bool.false_eq_true, ↓reduceIte, k', bmr90UpdateSeed, hiff] <;>
    split_ifs <;> rfl
private lemma bmr90HybridView_updateSeed [NeZero κ] (hh₀ : h₀ ∉ I) {j : ℕ} (hj : j < nIn + nGates)
    (key₀ : BMR90Key κ) (k : BMR90WireSeeds n κ nIn nGates)
    (mask : BMR90MaskShares n nIn nGates) (R : BMR90Table n κ nGates) :
    let w₀ : BMR90Wire nIn nGates := ⟨j, hj⟩
    let k' := bmr90UpdateSeed k h₀ w₀ (!(bmr90ActiveBit mask C x w₀)) key₀
    bmr90HybridView F C I h₀ x j k mask R (fun inp => F key₀ inp) =
      bmr90HybridView F C I h₀ x j k' mask R (bmr90RealOracle F C h₀ k') := by
  intro w₀ k'
  ext1
  · funext ⟨i, hi⟩ w c
    simp only [bmr90HybridView, k', bmr90UpdateSeed,
      show i ≠ h₀ from fun h => hh₀ (h ▸ hi), false_and, ↓reduceIte]
  · rfl
  · rfl
  · funext i p
    simp only [bmr90HybridView, bmr90ActiveKey, k', bmr90UpdateSeed]
    split_ifs with h
    · obtain ⟨_, hw, hχ⟩ := h
      exact absurd (hw ▸ hχ) (Bool.ne_not.mpr rfl)
    · rfl
  · funext ⟨g, α, β⟩
    dsimp only [bmr90HybridView]
    unfold bmr90HybridRow
    dsimp only
    split_ifs with hhid
    · rfl
    · have hout : ∀ j', k j' (bmr90GateWire g) (bmr90GateOutBit mask C g α β) =
          k' j' (bmr90GateWire g) (bmr90GateOutBit mask C g α β) := fun j' => by
        simp only [k', bmr90UpdateSeed]
        split_ifs with h
        · obtain ⟨_, hw, hχ⟩ := h
          have hl : α = bmr90ActiveBit mask C x (C.leftWire g) := by
            by_contra hne
            exact hhid (Or.inl ⟨hne,
              Nat.lt_of_lt_of_eq (C.leftWire_lt_gateWire g) (congrArg Fin.val hw)⟩)
          have hr : β = bmr90ActiveBit mask C x (C.rightWire g) := by
            by_contra hne
            exact hhid (Or.inr ⟨hne,
              Nat.lt_of_lt_of_eq (C.rightWire_lt_gateWire g) (congrArg Fin.val hw)⟩)
          rw [hl, hr, bmr90GateOutBit_active, hw] at hχ
          exact absurd hχ (Bool.ne_not.mpr rfl)
        · rfl
      refine Prod.ext (funext fun j' => ?_) ?_
      · dsimp only
        rw [hout j']
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bmr90HybridTerm_updateSeed F C h₀ x hj key₀ k mask g α β false i (some j'),
          bmr90HybridTerm_updateSeed F C h₀ x hj key₀ k mask g α β true i (some j')]
      · dsimp only
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bmr90HybridTerm_updateSeed F C h₀ x hj key₀ k mask g α β false i none,
          bmr90HybridTerm_updateSeed F C h₀ x hj key₀ k mask g α β true i none]
  · rfl

/-- Against the real PRF experiment, `bmr90Reduction ... j` plays hybrid experiment `j`. -/
theorem bmr90_eval_realExperiment_reduction [NeZero κ] (hh₀ : h₀ ∉ I) {j : ℕ}
    (hj : j < nIn + nGates) :
    ProbComp.eval (PRF.realExperiment F (bmr90Reduction F C I h₀ x D j)) =
      bmr90HybridGame F C I h₀ x D j := by
  simp only [PRF.realExperiment, bmr90HybridGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    bmr90_eval_run_reduction F C I h₀ x D j]
  simp_rw [bmr90HybridView_updateSeed F C I h₀ x hh₀ hj]
  pmf_hoist (PMF.uniformOfFintype (BMR90MaskShares n nIn nGates))
  congr 1 with mask : 1
  exact bmr90_uniformOfFintype_updateSeed h₀ ⟨j, hj⟩ (!(bmr90ActiveBit mask C x ⟨j, hj⟩))
    (fun k => (PMF.uniformOfFintype (BMR90Table n κ nGates)).bind fun R =>
      ProbComp.eval (D (bmr90HybridView F C I h₀ x j k mask R (bmr90RealOracle F C h₀ k))))

private lemma bmr90_uniform_split_fst {α β γ δ ε : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Finite γ] [Nonempty γ] [Fintype δ] [Nonempty δ]
    (e : δ ≃ (α × β) × γ) (f : α → β → PMF ε) :
    ((PMF.uniformOfFintype δ).bind fun d => f (e d).1.1 (e d).1.2) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => f a b := by
  have : Fintype γ := Fintype.ofFinite γ
  have h1 : (PMF.uniformOfFintype δ).map (Prod.fst ∘ e) = PMF.uniformOfFintype (α × β) := by
    rw [← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv e,
      Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]
  have h2 : ((PMF.uniformOfFintype δ).bind fun d => f (e d).1.1 (e d).1.2) =
      (PMF.uniformOfFintype (α × β)).bind fun p => f p.1 p.2 := by
    rw [← h1, PMF.bind_map]
    rfl
  rw [h2, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_map]
  rfl

private theorem bmr90_uniform_pair_bind_eq_of_shift {α β ι L δ : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Finite ι] [AddCommGroup L] [Finite L]
    (U : ι → Prop) (z : ι → L) (Tl Tr : α × β → ι → L) (G : (ι → L) → PMF δ)
    (houtL : ∀ ω i, ¬ U i → Tl ω i = z i) (houtR : ∀ ω i, ¬ U i → Tr ω i = z i)
    (hshiftL : ∀ c : ι → L, ∃ e : Equiv.Perm (α × β), ∀ ω i, U i → Tl (e ω) i = Tl ω i + c i)
    (hshiftR : ∀ c : ι → L, ∃ e : Equiv.Perm (α × β), ∀ ω i, U i → Tr (e ω) i = Tr ω i + c i) :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => G (Tl (a, b))) =
      ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b =>
        G (Tr (a, b))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype L := Fintype.ofFinite L
  have hpair : ∀ T : α × β → ι → L,
      ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => G (T (a, b))) =
        ((PMF.uniformOfFintype (α × β)).map T).bind G := fun T => by
    rw [PMF.bind_map, ← Cslib.Probability.PMF.uniformOfFintype_prod]
    simp only [pmf_norm]
  have hmap : ∀ (T : α × β → ι → L), (∀ ω i, ¬ U i → T ω i = z i) →
      (∀ c : ι → L, ∃ e : Equiv.Perm (α × β), ∀ ω i, U i → T (e ω) i = T ω i + c i) →
      (PMF.uniformOfFintype (α × β)).map T =
        (PMF.uniformOfFintype ({i // U i} → L)).map fun u i => if h : U i then u ⟨i, h⟩ else z i :=
    fun T hout hshift => by
      let ext : ({i // U i} → L) → ι → L := fun u i => if h : U i then u ⟨i, h⟩ else z i
      have hT : T = ext ∘ fun ω (i : {i // U i}) => T ω i := funext fun ω => funext fun i => by
        by_cases h : U i
        · simp only [Function.comp_apply, ext, h, ↓reduceDIte]
        · simp only [Function.comp_apply, ext, h, ↓reduceDIte, hout ω i h]
      rw [hT, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_of_shift]
      intro c
      obtain ⟨e, he⟩ := hshift (fun i => if h : U i then c ⟨i, h⟩ else 0)
      exact ⟨e, fun ω => funext fun i => by
        simp only [he _ _ i.property, i.property, ↓reduceDIte, Pi.add_apply]⟩
  rw [hpair Tl, hpair Tr, hmap Tl houtL hshiftL, hmap Tr houtR hshiftR]
private def bmr90OracleShift (z : BMR90WireBits nIn nGates) (j : ℕ)
    (c : BMR90Table n κ nGates) : BMR90PRFInput n nGates → BMR90Key κ
  | (g, α, β, side, slot) =>
    if ¬ BMR90IsHidden C z j g α β ∧ BMR90IsTarget C z j g α β side ∧
        (side = false ∨ ¬ BMR90IsTarget C z j g α β false) then
      match slot with | some j' => (c ⟨g, α, β⟩).1 j' | none => fun _ => (c ⟨g, α, β⟩).2
    else 0
private lemma bmr90_hybridTerm_sum_shift (j : ℕ) (k : BMR90WireSeeds n κ nIn nGates)
    (mask : BMR90MaskShares n nIn nGates) (c : BMR90Table n κ nGates)
    (f : BMR90PRFInput n nGates → BMR90Key κ) (g : Fin nGates) (α β : Bool)
    (hhid : ¬ BMR90IsHidden C (bmr90ActiveBit mask C x) j g α β)
    (hr : BMR90IsHidden C (bmr90ActiveBit mask C x) (j + 1) g α β) (slot : Option (Fin n)) :
    let δ := bmr90OracleShift C (bmr90ActiveBit mask C x) j c
    (∑ i : Fin n, (bmr90HybridTerm F C h₀ x j k mask (f + δ) g α β false i slot +
        bmr90HybridTerm F C h₀ x j k mask (f + δ) g α β true i slot)) =
      (∑ i : Fin n, (bmr90HybridTerm F C h₀ x j k mask f g α β false i slot +
          bmr90HybridTerm F C h₀ x j k mask f g α β true i slot)) +
        match slot with | some j' => (c ⟨g, α, β⟩).1 j' | none => fun _ => (c ⟨g, α, β⟩).2 := by
  intro δ
  let z := bmr90ActiveBit mask C x
  have htar : BMR90IsTarget C z j g α β false ∨ BMR90IsTarget C z j g α β true := by
    rcases hr with ⟨hne, hlt⟩ | ⟨hne, hlt⟩
    · refine Or.inl ⟨hne, ?_⟩
      by_contra hne'
      exact hhid (Or.inl ⟨hne, by omega⟩)
    · refine Or.inr ⟨hne, ?_⟩
      by_contra hne'
      exact hhid (Or.inr ⟨hne, by omega⟩)
  have hpair : (if BMR90IsTarget C z j g α β false then δ (g, α, β, false, slot) else 0) +
      (if BMR90IsTarget C z j g α β true then δ (g, α, β, true, slot) else 0) =
      match slot with | some j' => (c ⟨g, α, β⟩).1 j' | none => fun _ => (c ⟨g, α, β⟩).2 := by
    by_cases hL : BMR90IsTarget C z j g α β false
    · simp only [hL, ↓reduceIte, δ, bmr90OracleShift, z, hhid, not_false_eq_true, true_and,
        true_or, Bool.true_eq_false, not_true_eq_false, or_self, and_false, ite_self, add_zero]
    · simp only [hL, htar.resolve_left hL, ↓reduceIte, δ, bmr90OracleShift, z, hhid,
        not_false_eq_true, true_and, or_true, zero_add]
  have hsing : (if BMR90IsTarget C z j g α β false then δ (g, α, β, false, slot) else 0) +
      (if BMR90IsTarget C z j g α β true then δ (g, α, β, true, slot) else 0) = ∑ i : Fin n,
      ((if i = h₀ ∧ BMR90IsTarget C z j g α β false then δ (g, α, β, false, slot) else 0) +
       (if i = h₀ ∧ BMR90IsTarget C z j g α β true then δ (g, α, β, true, slot) else 0)) := by
    rw [Finset.sum_eq_single h₀]
    · simp only [true_and]
    · intro i _ hne
      simp only [hne, false_and, ↓reduceIte, add_zero]
    · intro habs
      exact absurd (Finset.mem_univ h₀) habs
  rw [← hpair, hsing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bmr90HybridTerm
  simp only [Pi.add_apply, z]
  split_ifs <;> abel
private lemma bmr90_hybridRow_shift [NeZero κ] (j : ℕ) (k : BMR90WireSeeds n κ nIn nGates)
    (mask : BMR90MaskShares n nIn nGates) (c : BMR90Table n κ nGates)
    (f : BMR90PRFInput n nGates → BMR90Key κ) (R : BMR90Table n κ nGates)
    (r : BMR90RowIdx nGates)
    (hr : BMR90IsHidden C (bmr90ActiveBit mask C x) (j + 1) r.gate r.leftBit r.rightBit) :
    bmr90HybridRow F C h₀ x j k mask (R + c)
        (f + bmr90OracleShift C (bmr90ActiveBit mask C x) j c) r =
      bmr90HybridRow F C h₀ x j k mask R f r + c r := by
  rcases r with ⟨g, α, β⟩
  by_cases hhid : BMR90IsHidden C (bmr90ActiveBit mask C x) j g α β
  · simp only [bmr90HybridRow, hhid, ↓reduceIte, Pi.add_apply]
  · simp only [bmr90HybridRow, hhid, ↓reduceIte]
    refine Prod.ext (funext fun j' => ?_) ?_
    · dsimp only [Prod.fst_add, Pi.add_apply]
      rw [bmr90_hybridTerm_sum_shift F C h₀ x j k mask c f g α β hhid hr (some j'), add_right_comm]
    · have hbit := congrFun
        (bmr90_hybridTerm_sum_shift F C h₀ x j k mask c f g α β hhid hr none) ⟨0, NeZero.pos κ⟩
      simp only [Finset.sum_apply, Pi.add_apply] at hbit
      dsimp only [Prod.snd_add]
      simp only [Pi.add_apply]
      rw [hbit, add_right_comm]

/-- Against the ideal random-function experiment, `bmr90Reduction ... j` plays hybrid
experiment `j + 1`. -/
theorem bmr90_eval_idealExperiment_reduction [NeZero κ] (j : ℕ) :
    ProbComp.eval (PRF.idealExperiment (bmr90Reduction F C I h₀ x D j)) =
      bmr90HybridGame F C I h₀ x D (j + 1) := by
  simp only [PRF.idealExperiment, bmr90HybridGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    bmr90_eval_run_reduction F C I h₀ x D j]
  pmf_hoist (PMF.uniformOfFintype (BMR90WireSeeds n κ nIn nGates))
  congr 1 with k : 1
  pmf_hoist (PMF.uniformOfFintype (BMR90MaskShares n nIn nGates))
  congr 1 with mask : 1
  let G : BMR90Table n κ nGates → PMF Bool := fun tab =>
    ProbComp.eval (D ⟨fun i => k i.val, fun i => mask i.val,
      fun i => bmr90ActiveBit mask C x (bmr90InputWire i),
      fun i => bmr90ActiveKey k mask C x (bmr90InputWire i), tab, bmr90TotalMask mask C.outWire⟩)
  let Tl : (BMR90PRFInput n nGates → BMR90Key κ) × BMR90Table n κ nGates →
      BMR90Table n κ nGates := fun ω => bmr90HybridRow F C h₀ x j k mask ω.2 ω.1
  let Tr : (BMR90PRFInput n nGates → BMR90Key κ) × BMR90Table n κ nGates →
      BMR90Table n κ nGates := fun ω =>
    bmr90HybridRow F C h₀ x (j + 1) k mask ω.2 (bmr90RealOracle F C h₀ k)
  let U : BMR90RowIdx nGates → Prop :=
    fun r => BMR90IsHidden C (bmr90ActiveBit mask C x) (j + 1) r.gate r.leftBit r.rightBit
  have houtL : ∀ ω r, ¬ U r → Tl ω r = bmr90GarbleTable F k mask C r := by
    rintro ω ⟨g, α, β⟩ hr
    dsimp only [U] at hr
    have hnotj : ¬ BMR90IsHidden C (bmr90ActiveBit mask C x) j g α β := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hr (Or.inl ⟨h1, Nat.lt_succ_of_lt h2⟩)
      · exact hr (Or.inr ⟨h1, Nat.lt_succ_of_lt h2⟩)
    have hnotL : ¬ BMR90IsTarget C (bmr90ActiveBit mask C x) j g α β false := fun ⟨h1, h2⟩ =>
      hr (Or.inl ⟨h1, h2 ▸ Nat.lt_succ_self j⟩)
    have hnotR : ¬ BMR90IsTarget C (bmr90ActiveBit mask C x) j g α β true := fun ⟨h1, h2⟩ =>
      hr (Or.inr ⟨h1, h2 ▸ Nat.lt_succ_self j⟩)
    simp only [Tl, bmr90HybridRow, bmr90HybridTerm, hnotj, hnotL, hnotR, and_false,
      Bool.false_eq_true, ↓reduceIte, bmr90GarbleTable, bmrGarbleRow, bmr90MaskKey, bmr90MaskBit]
  have houtR : ∀ ω r, ¬ U r → Tr ω r = bmr90GarbleTable F k mask C r := fun ω r hr => by
    dsimp only [U] at hr
    simp only [Tr, bmr90HybridRow_realOracle, hr, ↓reduceIte, bmr90GarbleTable]
  have hshiftR : ∀ c : BMR90Table n κ nGates,
      ∃ e : Equiv.Perm ((BMR90PRFInput n nGates → BMR90Key κ) × BMR90Table n κ nGates),
        ∀ ω r, U r → Tr (e ω) r = Tr ω r + c r := fun c =>
    ⟨Equiv.addRight (0, c), fun ω r hr => by
      dsimp only [U] at hr
      simp only [Tr, bmr90HybridRow_realOracle, hr, ↓reduceIte, Equiv.coe_addRight, Prod.snd_add,
        Pi.add_apply]⟩
  have hshiftL : ∀ c : BMR90Table n κ nGates,
      ∃ e : Equiv.Perm ((BMR90PRFInput n nGates → BMR90Key κ) × BMR90Table n κ nGates),
        ∀ ω r, U r → Tl (e ω) r = Tl ω r + c r := fun c =>
    ⟨Equiv.addRight (bmr90OracleShift C (bmr90ActiveBit mask C x) j c, c), fun ω r hr =>
      bmr90_hybridRow_shift F C h₀ x j k mask c ω.1 ω.2 r hr⟩
  exact (bmr90_uniform_pair_bind_eq_of_shift U (bmr90GarbleTable F k mask C) Tl Tr G
    houtL houtR hshiftL hshiftR).trans (by
      dsimp only [Tr, G]
      exact PMF.bind_const _ _)

private def bmr90MaskInvolution : Equiv.Perm (BMR90MaskShares n nIn nGates) :=
  let φ : BMR90MaskShares n nIn nGates → BMR90MaskShares n nIn nGates :=
    fun mask i w => if i = h₀ then bmr90ActiveBit mask C x w else mask i w
  have hinv : Function.Involutive φ := fun mask => funext fun i => funext fun w => by
    rcases eq_or_ne i h₀ with rfl | hi
    · have hrest : ∑ j ∈ Finset.univ.erase i, bmr90BoolToZMod2 (φ mask j w) =
          ∑ j ∈ Finset.univ.erase i, bmr90BoolToZMod2 (mask j w) :=
        Finset.sum_congr rfl fun j hj => by simp only [φ, (Finset.mem_erase.mp hj).1, ↓reduceIte]
      have htot : bmr90BoolToZMod2 (bmr90TotalMask (φ mask) w) =
          bmr90BoolToZMod2 (C.evalWire x w) + bmr90BoolToZMod2 (mask i w) := by
        rw [bmr90BoolToZMod2_totalMask, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrest]
        simp only [φ, ↓reduceIte, bmr90ActiveBit, bmr90BoolToZMod2_xor, bmr90BoolToZMod2_totalMask]
        rw [← Finset.add_sum_erase _ (fun j => bmr90BoolToZMod2 (mask j w)) (Finset.mem_univ i),
          add_assoc, add_assoc, bmr90ZMod2_add_self, add_zero]
      have hres := congrArg bmr90ZMod2ToBool
        (show bmr90BoolToZMod2 (xor (C.evalWire x w) (bmr90TotalMask (φ mask) w)) =
            bmr90BoolToZMod2 (mask i w) by
          rw [bmr90BoolToZMod2_xor, htot, bmr90ZMod2_add_cancel_left])
      simp only [bmr90ZMod2ToBool_boolToZMod2] at hres
      change (if i = i then xor (C.evalWire x w) (bmr90TotalMask (φ mask) w) else φ mask i w) = _
      simp only [↓reduceIte, hres]
    · simp only [φ, hi, ↓reduceIte]
  { toFun := φ, invFun := φ, left_inv := hinv, right_inv := hinv }
private def bmr90SeedInvolution (z : BMR90WireBits nIn nGates) :
    Equiv.Perm (BMR90WireSeeds n κ nIn nGates) :=
  let ψ : BMR90WireSeeds n κ nIn nGates → BMR90WireSeeds n κ nIn nGates :=
    fun k j w c => if j ∈ I then k j w c else k j w (xor c (z w))
  have hinv : Function.Involutive ψ := fun k => funext fun j => funext fun w => funext fun c => by
    by_cases hj : j ∈ I <;> simp only [ψ, hj, ↓reduceIte, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]
  { toFun := ψ, invFun := ψ, left_inv := hinv, right_inv := hinv }
private lemma bmr90_uniformOfFintype_maskSplit {γ : Type*} (hh₀ : h₀ ∉ I)
    (f : BMR90CorruptMasks n nIn nGates I → BMR90WireBits nIn nGates → PMF γ) :
    ((PMF.uniformOfFintype (BMR90MaskShares n nIn nGates)).bind fun mask =>
      f (fun i => mask i.val) (mask h₀)) =
    (PMF.uniformOfFintype (BMR90CorruptMasks n nIn nGates I)).bind fun cM =>
      (PMF.uniformOfFintype (BMR90WireBits nIn nGates)).bind fun z => f cM z := by
  let S : Finset (Fin n) := insert h₀ I
  let g : ((i : S) → BMR90WireBits nIn nGates) → PMF γ := fun mS =>
    f (fun i => mS ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
      (mS ⟨h₀, Finset.mem_insert_self h₀ I⟩)
  change ((PMF.uniformOfFintype (BMR90MaskShares n nIn nGates)).bind fun mask =>
    g (S.restrict mask)) = _
  rw [Cslib.Probability.PMF.uniformOfFintype_pi_bind_restrict
    (π := fun _ : Fin n => BMR90WireBits nIn nGates) S g]
  let e : ((i : S) → BMR90WireBits nIn nGates) ≃
      (BMR90CorruptMasks n nIn nGates I × BMR90WireBits nIn nGates) :=
    { toFun := fun mS =>
        (fun i => mS ⟨i.val, Finset.mem_insert_of_mem i.property⟩,
          mS ⟨h₀, Finset.mem_insert_self h₀ I⟩)
      invFun := fun ⟨mI, z⟩ ⟨i, hi⟩ =>
        if h : i = h₀ then z else mI ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩
      left_inv := fun _ => funext fun ⟨i, _⟩ => by
        rcases eq_or_ne i h₀ with rfl | h <;> simp only [*, ↓reduceDIte]
      right_inv := fun _ => Prod.ext (funext fun ⟨i, hi⟩ => by
        simp only [show i ≠ h₀ from fun h => hh₀ (h ▸ hi), ↓reduceDIte])
        (by simp only [↓reduceDIte]) }
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv e.symm g]
  refine congrArg (PMF.bind _) (funext fun cM => congrArg (PMF.bind _) (funext fun z => ?_))
  have h1 := e.apply_symm_apply (cM, z)
  exact congrArg₂ f (congrArg Prod.fst h1) (congrArg Prod.snd h1)
private lemma bmr90_uniformOfFintype_seedSplit {γ : Type*}
    (f : BMR90CorruptSeeds n κ nIn nGates I → BMR90HonestActiveKeys n κ nIn nGates I → PMF γ) :
    ((PMF.uniformOfFintype (BMR90WireSeeds n κ nIn nGates)).bind fun k =>
      f (fun i => k i.val) (fun j w => k j.val w false)) =
    (PMF.uniformOfFintype (BMR90CorruptSeeds n κ nIn nGates I)).bind fun cK =>
      (PMF.uniformOfFintype (BMR90HonestActiveKeys n κ nIn nGates I)).bind fun hK => f cK hK := by
  let e1 := Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ∈ I)
    (fun _ => BMR90Wire nIn nGates → Bool → BMR90Key κ)
  let e2 : ({j : Fin n // j ∉ I} → BMR90Wire nIn nGates → Bool → BMR90Key κ) ≃
      (BMR90HonestActiveKeys n κ nIn nGates I × BMR90HonestActiveKeys n κ nIn nGates I) :=
    { toFun := fun kh => (fun j w => kh j w false, fun j w => kh j w true)
      invFun := fun ⟨k0, k1⟩ j w b => if b then k1 j w else k0 j w
      left_inv := fun _ => funext fun _ => funext fun _ => funext fun b => by cases b <;> rfl
      right_inv := fun _ => Prod.ext rfl rfl }
  exact bmr90_uniform_split_fst
    ((e1.trans (Equiv.prodCongr (Equiv.refl _) e2)).trans (Equiv.prodAssoc _ _ _).symm) f
private lemma bmr90HybridView_end_eq_simViewOf [NeZero κ] (hh₀ : h₀ ∉ I)
    (k : BMR90WireSeeds n κ nIn nGates) (mask : BMR90MaskShares n nIn nGates)
    (R : BMR90Table n κ nGates) :
    let mask' := bmr90MaskInvolution C h₀ x mask
    let z := mask h₀
    let k' := bmr90SeedInvolution I z k
    bmr90HybridView F C I h₀ x (nIn + nGates) k' mask' R (bmr90RealOracle F C h₀ k') =
      bmr90SimViewOf F C I (C.eval x) (fun i => k i.val) (fun i => mask i.val)
        (fun j w => k j.val w false) z R := by
  intro mask' z k'
  have hz : ∀ w, bmr90ActiveBit mask' C x w = z w := fun w => by
    have hinv := congrFun (congrFun ((bmr90MaskInvolution C h₀ x).left_inv mask) h₀) w
    change (if h₀ = h₀ then bmr90ActiveBit mask' C x w else mask' h₀ w) = z w at hinv
    simpa only [↓reduceIte] using hinv
  have hact : ∀ w, bmr90ActiveKey k' mask' C x w =
      bmr90SimActiveKey I (fun i => k i.val) (fun j w => k j.val w false) z w := fun w =>
    funext fun j => by
      simp only [bmr90ActiveKey, hz, k', bmr90SeedInvolution, Equiv.coe_fn_mk, bmr90SimActiveKey]
      split_ifs <;> simp only [Bool.xor_self]
  ext1
  · funext ⟨i, hi⟩ w c
    simp only [bmr90HybridView, bmr90SimViewOf, k', bmr90SeedInvolution,
      Equiv.coe_fn_mk, hi, ↓reduceIte]
  · funext ⟨i, hi⟩ w
    simp only [bmr90HybridView, bmr90SimViewOf, mask', bmr90MaskInvolution,
      Equiv.coe_fn_mk, show i ≠ h₀ from fun h => hh₀ (h ▸ hi), ↓reduceIte]
  · funext i
    simp only [bmr90HybridView, bmr90SimViewOf, hz]
  · funext i
    simp only [bmr90HybridView, bmr90SimViewOf, hact]
  · funext ⟨g, α, β⟩
    change bmr90HybridRow F C h₀ x (nIn + nGates) k' mask' R
      (bmr90RealOracle F C h₀ k') ⟨g, α, β⟩ = _
    rw [bmr90HybridRow_realOracle]
    simp only [bmr90SimViewOf]
    by_cases h : α = z (C.leftWire g) ∧ β = z (C.rightWire g)
    · obtain ⟨rfl, rfl⟩ := h
      have hnot : ¬ BMR90IsHidden C (bmr90ActiveBit mask' C x) (nIn + nGates) g
          (z (C.leftWire g)) (z (C.rightWire g)) := by
        rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne (hz _).symm
      have hk' : ∀ w, (fun i => k' i w (z w)) =
          bmr90SimActiveKey I (fun i => k i.val) (fun j w => k j.val w false) z w := fun w => by
        rw [← hact w]
        funext i
        simp only [bmr90ActiveKey, hz]
      have hχ : bmr90GateOutBit mask' C g (z (C.leftWire g)) (z (C.rightWire g)) =
          z (bmr90GateWire g) := by
        rw [← hz (C.leftWire g), ← hz (C.rightWire g), bmr90GateOutBit_active, hz]
      simp only [hnot, and_self, ↓reduceIte, bmrGarbleRow]
      rw [hk', hk', hχ]
      exact Prod.ext (funext fun j => by
        dsimp only
        rw [← congrFun (hk' _) j]) rfl
    · have hhid : BMR90IsHidden C (bmr90ActiveBit mask' C x) (nIn + nGates) g α β := by
        by_cases h1 : α = z (C.leftWire g)
        · exact Or.inr ⟨(hz _).symm ▸ fun h2 => h ⟨h1, h2⟩, (C.rightWire g).isLt⟩
        · exact Or.inl ⟨(hz _).symm ▸ h1, (C.leftWire g).isLt⟩
      simp only [h, hhid, ↓reduceIte]
  · simp only [bmr90HybridView, bmr90SimViewOf, BMRCircuit.eval]
    have hout := hz C.outWire
    simp only [bmr90ActiveBit] at hout
    rw [← hout, Bool.xor_comm (C.evalWire x C.outWire), Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]

/-- Hybrid `nIn + nGates` equals the simulated BMR '90 privacy experiment whenever `h₀ ∉ I`. -/
theorem bmr90_hybridGame_end [NeZero κ] (hh₀ : h₀ ∉ I) :
    bmr90HybridGame F C I h₀ x D (nIn + nGates) = bmr90SimGame F C I x D := by
  simp only [bmr90HybridGame, bmr90SimGame, bmr90Sim, ProbComp.eval_bind, ProbComp.eval_uniform,
    bind_assoc, pure_bind]
  rw [PMF.bind_comm (PMF.uniformOfFintype _) (PMF.uniformOfFintype (BMR90MaskShares n nIn nGates)),
    ← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (bmr90MaskInvolution C h₀ x)]
  let cont (cM : BMR90CorruptMasks n nIn nGates I) (z : BMR90WireBits nIn nGates) : PMF Bool :=
    (PMF.uniformOfFintype (BMR90WireSeeds n κ nIn nGates)).bind fun k =>
      (PMF.uniformOfFintype (BMR90Table n κ nGates)).bind fun R =>
        ProbComp.eval (D (bmr90SimViewOf F C I (C.eval x) (fun i => k i.val) cM
          (fun j w => k j.val w false) z R))
  have hstep : ((PMF.uniformOfFintype (BMR90MaskShares n nIn nGates)).bind fun mask =>
      (PMF.uniformOfFintype (BMR90WireSeeds n κ nIn nGates)).bind fun k =>
        (PMF.uniformOfFintype (BMR90Table n κ nGates)).bind fun R => ProbComp.eval
          (D (bmr90HybridView F C I h₀ x (nIn + nGates) k (bmr90MaskInvolution C h₀ x mask) R
            (bmr90RealOracle F C h₀ k)))) =
      ((PMF.uniformOfFintype (BMR90MaskShares n nIn nGates)).bind fun mask =>
        cont (fun i => mask i.val) (mask h₀)) := by
    refine congrArg (PMF.bind _) (funext fun mask => ?_)
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (bmr90SeedInvolution I (mask h₀))]
    refine congrArg (PMF.bind _) (funext fun k => congrArg (PMF.bind _) (funext fun R => ?_))
    rw [bmr90HybridView_end_eq_simViewOf F C I h₀ x hh₀ k mask R]
  rw [hstep, bmr90_uniformOfFintype_maskSplit I h₀ hh₀ cont]
  have hcomm : ∀ cM, ((PMF.uniformOfFintype (BMR90WireBits nIn nGates)).bind fun z => cont cM z) =
      ((PMF.uniformOfFintype (BMR90CorruptSeeds n κ nIn nGates I)).bind fun cK =>
        (PMF.uniformOfFintype (BMR90HonestActiveKeys n κ nIn nGates I)).bind fun hK =>
          (PMF.uniformOfFintype (BMR90WireBits nIn nGates)).bind fun z =>
            (PMF.uniformOfFintype (BMR90Table n κ nGates)).bind fun R =>
              ProbComp.eval (D (bmr90SimViewOf F C I (C.eval x) cK cM hK z R))) := fun cM => by
    have hsplit : ∀ z, cont cM z = _ := fun z => bmr90_uniformOfFintype_seedSplit I
      (fun cK hK => (PMF.uniformOfFintype (BMR90Table n κ nGates)).bind fun R =>
        ProbComp.eval (D (bmr90SimViewOf F C I (C.eval x) cK cM hK z R)))
    simp only [hsplit]
    pmf_swap
  simp only [hcomm]
  pmf_swap

/-- Wires that do not feed any gate require zero PRF hybrid hops: hybrid `w + 1` equals
hybrid `w` identically. -/
theorem bmr90_hybridGame_succ_of_not_used [NeZero κ] {j : ℕ} (hj : j < nIn + nGates)
    (hnot : (⟨j, hj⟩ : BMR90Wire nIn nGates) ∉ C.usedWires) :
    bmr90HybridGame F C I h₀ x D (j + 1) = bmr90HybridGame F C I h₀ x D j := by
  have hneq : ∀ g : Fin nGates, (C.leftWire g).val ≠ j ∧ (C.rightWire g).val ≠ j := fun g =>
    ⟨fun h => hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ g,
      Fin.ext h⟩)), fun h => hnot (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨g, Finset.mem_univ g, Fin.ext h⟩))⟩
  have hv : ∀ k mask R,
      bmr90HybridView F C I h₀ x (j + 1) k mask R (bmr90RealOracle F C h₀ k) =
        bmr90HybridView F C I h₀ x j k mask R (bmr90RealOracle F C h₀ k) := fun k mask R => by
    ext1 <;> try rfl
    funext r
    dsimp only [bmr90HybridView]
    rw [bmr90HybridRow_realOracle, bmr90HybridRow_realOracle]
    have hiff : BMR90IsHidden C (bmr90ActiveBit mask C x) (j + 1) r.gate r.leftBit r.rightBit ↔
        BMR90IsHidden C (bmr90ActiveBit mask C x) j r.gate r.leftBit r.rightBit := by
      obtain ⟨hl, hr⟩ := hneq r.gate
      unfold BMR90IsHidden
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
      · exact Or.inl ⟨h1, Nat.lt_succ_of_lt h2⟩
      · exact Or.inr ⟨h1, Nat.lt_succ_of_lt h2⟩
    simp only [hiff]
  simp only [bmr90HybridGame, hv]

/-- **Per-wire hybrid sum bound for BMR '90 semi-honest privacy**: against any proper corrupt
coalition `I ⊂ Fin n` with honest party `h₀ ∉ I`, the distinguishing advantage between real and
simulated views is bounded by the sum of `PRF.advantage F (bmr90Reduction ... w.val)` over the
used wires `w ∈ C.usedWires`. -/
theorem bmr90_semiHonest_privacy_le_sum [NeZero κ] (hh₀ : h₀ ∉ I) :
    Game.advantage (bmr90RealGame F C I x D) (bmr90SimGame F C I x D) ≤
      ∑ w ∈ C.usedWires, PRF.advantage F (bmr90Reduction F C I h₀ x D w.val) := by
  rw [← bmr90_hybridGame_zero F C I h₀ x D, ← bmr90_hybridGame_end F C I h₀ x D hh₀]
  refine (Game.advantage_hybrid_le_sum (bmr90HybridGame F C I h₀ x D) (nIn + nGates)).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  have hle : (∑ w : BMR90Wire nIn nGates,
      Game.advantage (bmr90HybridGame F C I h₀ x D w.val)
        (bmr90HybridGame F C I h₀ x D (w.val + 1))) ≤
      ∑ w : BMR90Wire nIn nGates,
        if w ∈ C.usedWires then PRF.advantage F (bmr90Reduction F C I h₀ x D w.val) else 0 :=
    Finset.sum_le_sum fun w _ => by
      by_cases hw : w ∈ C.usedWires
      · simp only [hw, ↓reduceIte, PRF.advantage,
          bmr90_eval_realExperiment_reduction F C I h₀ x D hh₀ w.isLt,
          bmr90_eval_idealExperiment_reduction F C I h₀ x D w.val, le_rfl]
      · simp only [hw, ↓reduceIte, bmr90_hybridGame_succ_of_not_used F C I h₀ x D w.isLt hw,
          Game.advantage_self, le_rfl]
  exact hle.trans (by simp only [Finset.sum_ite_mem, Finset.univ_inter, le_rfl])

/-- Sharp `2 * C.numGates` hybrid privacy bound for BMR '90 against any proper coalition `I`. -/
theorem bmr90_semiHonest_privacy_le_two_mul [NeZero κ] (hh₀ : h₀ ∉ I) (prfAdv : ℝ≥0)
    (hprf : ∀ B : PRF.Adversary (BMR90PRFInput n nGates) (BMR90Key κ),
      B.IsQueryBounded (Fintype.card (BMR90PRFInput n nGates)) → PRF.advantage F B ≤ prfAdv) :
    Game.advantage (bmr90RealGame F C I x D) (bmr90SimGame F C I x D) ≤
      (2 * C.numGates : ℕ) * prfAdv := by
  refine (bmr90_semiHonest_privacy_le_sum F C I h₀ x D hh₀).trans ?_
  have hsum : (∑ w ∈ C.usedWires, PRF.advantage F (bmr90Reduction F C I h₀ x D w.val)) ≤
      ∑ _w ∈ C.usedWires, prfAdv :=
    Finset.sum_le_sum fun w _ =>
      hprf (bmr90Reduction F C I h₀ x D w.val)
        (bmr90_isQueryBounded_reduction F C I h₀ x D w.val)
  refine hsum.trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr C.card_usedWires_le) zero_le

/-- **Semi-Honest Privacy of BMR '90 Multiparty Garbled Circuits**: against any proper corrupt
coalition `I ⊂ Fin n` (`∃ h₀ ∉ I`), simulating all inactive rows `(α, β) ≠ (z_u, z_v)` as uniform
random entries yields distinguishing advantage at most `(3 * C.numGates) * prfAdv`, via
`Cslib.Crypto.PRF.advantage` keyed on honest party `h₀`'s inactive wire seeds under concrete
`IsQueryBounded` PRF security of `F`. -/
theorem bmr90_semiHonest_privacy_le [NeZero κ] (hh₀ : h₀ ∉ I) (prfAdv : ℝ≥0)
    (hprf : ∀ B : PRF.Adversary (BMR90PRFInput n nGates) (BMR90Key κ),
      B.IsQueryBounded (Fintype.card (BMR90PRFInput n nGates)) → PRF.advantage F B ≤ prfAdv) :
    Game.advantage (bmr90RealGame F C I x D) (bmr90SimGame F C I x D) ≤
      (3 * C.numGates : ℕ) * prfAdv :=
  (bmr90_semiHonest_privacy_le_two_mul F C I h₀ x D hh₀ prfAdv hprf).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le)

end HybridProofs

end Privacy

end Cslib.Crypto.Protocols.MPC
