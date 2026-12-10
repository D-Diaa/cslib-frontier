/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.Garbling.Basic
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Tabulate
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.TotalDegree
import CslibFrontier.Tactic.UniformRelabel

/-!
# BMR '90 Multiparty Garbled-Table and Concrete Hybrid Privacy Steps

Formalizes intermediate multiparty garbled-table, degree-3 row-polynomial, and concrete
single-instance hybrid privacy building blocks after the Beaver–Micali–Rogaway constant-round MPC
construction [BeaverMicaliRogaway1990], extending Yao's garbled-circuit framework [Yao1986] over
`Cslib.Circuits.Circuit`.

Each party `i : Fin n` holds wire seed pairs `k (i, w, false), k (i, w, true) : BMR90Key κ`
(`Fin κ → ZMod 2`) and a mask share `mask i w : Bool` for each wire `w` of a circuit
`C : Circuit σ nIn nOut`. With total mask `Λ w = ∑ i, mask i w`, each gate table row
`r : Garbling.Row C.topology` encrypts the output super-key `j ↦ k (j, .gate r.1, χ)` and
external output bit `χ` under the sum of all `n` parties' PRF evaluations keyed at the active
argument keys and tagged with the argument slot `⟨r, arg⟩` (`Garbling.Slot C.topology`) and target
party or signal slot.

## Scope and model boundary

* **Intermediate building blocks (tracked in #13567 and #5293)**: this module does not construct
  the interactive constant-round `Cslib.Crypto.Protocols.MPC.Protocol` garbling phase over secret
  shares, nor does it prove asymptotic `PseudorandomFunction` / `ProtocolFamily.SemiHonestSecure`
  security with `IsOraclePPT` reduction witnesses. Those milestones are tracked in issue #13567
  (with concrete reduction tracking under #5293).
* **0-round local evaluation (`bmr90Eval_correct`)**: reuses `Cslib.Circuits.Circuit`,
  `Garbling.Row`, `Garbling.Slot`, `Garbling.decode`, and `Cslib.Circuits.IsLocal` over arbitrary
  signatures and interpretations.
* **Depth-independent degree-3 garbling (`bmr90GarbleRowKeyPoly_totalDegree`,
  `bmr90_garbleRow_eval_keyPoly`, `bmr90_garbleRow_eval_signalPoly`)**: expresses every garbled
  row bit of a `Boolean.signature` circuit as an explicit polynomial over `ZMod 2` of total degree
  at most `3` (`≤ 2` for the signal bit) in parties' locally computable values `(mask, k, F(k))`,
  independent of circuit depth; interactive BGW realization over characteristic-2 extension fields
  is tracked in #13567.
* **Concrete single-instance hybrid step (`bmr90_semiHonest_privacy_le_sum`)**: modeled on
  `Cslib.Crypto.Garbling.advantage_realGame_simGame_le`, fixes concrete parameters `(n, κ, C, x, D)`
  with trusted-dealer key/mask generation (`bmr90RealGame`) against any proper coalition `I`
  (`∃ h₀ ∉ I`) and bounds `Game.advantage` by the sum of `PRF.advantage F (bmr90Reduction ... j)`
  over `nIn + C.size` wire indices without an `MPC.Protocol` transcript, `PseudorandomFunction`
  assumption, or `IsOraclePPT` witness.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BMR90Key`, `BMR90WireSeeds`, `BMR90MaskShares`, `BMR90Row`,
  `BMR90PRFInput`, `BMR90Table`: wire keys, uncurried seeds, mask shares, garbled row/PRF-domain
  structures, and tables over `Garbling.Row` / `Garbling.Slot`.
* `Cslib.Crypto.Protocols.MPC.bmr90GarbleRow`, `bmr90GarbleTable`, `bmr90EvalStep`,
  `bmr90Evaluate`, `bmr90Eval`: multiparty garbled rows and 0-round local evaluation.
* `Cslib.Crypto.Protocols.MPC.bmr90GarbleRowKeyPoly`, `bmr90GarbleRowSignalPoly`: explicit
  depth-independent degree-`≤ 3` polynomials over `ZMod 2` for `Boolean.Op` gates.
* `Cslib.Crypto.Protocols.MPC.BMR90View`, `bmr90RealGame`, `bmr90Sim`, `bmr90SimGame`,
  `bmr90Reduction`: semi-honest coalition views, simulator, security games, and PRF hybrid
  reductions.

## Main results

* `Cslib.Crypto.Protocols.MPC.bmr90Eval_correct`, `bmr90Eval_simViewOf`: exact 0-round local
  evaluation of `C.eval I x` and simulator output decoding on ordered topologies.
* `Cslib.Crypto.Protocols.MPC.bmr90GarbleRowKeyPoly_totalDegree`,
  `bmr90GarbleRowSignalPoly_totalDegree`, `bmr90_garbleRow_eval_keyPoly`,
  `bmr90_garbleRow_eval_signalPoly`: degree-`≤ 3` / `≤ 2` polynomial bounds and exact evaluation
  identities for `Boolean.signature` circuits.
* `Cslib.Crypto.Protocols.MPC.bmr90_semiHonest_privacy_le_sum`: concrete per-instance hybrid
  advantage bound over `Finset.range (nIn + C.size)` against proper coalitions.

## References

* [D. Beaver, S. Micali, and P. Rogaway, *The Round Complexity of Secure
  Protocols*][BeaverMicaliRogaway1990], STOC 1990, pp. 503–513.
* [A. C.-C. Yao, *How to Generate and Exchange Secrets*][Yao1986], FOCS 1986, pp. 162–167.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.BitString Cslib.Circuits Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Keys, Rows, and PRF Domain -/

/-- A `κ`-bit symmetric wire key (seed) modeled as a vector over `ZMod 2`, so `+` is XOR. -/
abbrev BMR90Key (κ : ℕ) : Type := Fin κ → ZMod 2

/-- All `n` parties' wire key shares on a single wire. -/
abbrev BMR90SuperKey (n κ : ℕ) : Type := Fin n → BMR90Key κ

/-- Uncurried per-party wire seed table `(party, wire, colour) ↦ key` for `s` gates. -/
abbrev BMR90WireSeeds (n κ nIn s : ℕ) : Type :=
  (Fin n × Wire nIn s × Bool) → BMR90Key κ

/-- Per-party Boolean signal-mask shares on all `nIn + s` circuit wires. -/
abbrev BMR90MaskShares (n nIn s : ℕ) : Type := Fin n → Wire nIn s → Bool

/-- External (masked) signal bits on all circuit wires. -/
abbrev BMR90WireBits (nIn s : ℕ) : Type := Wire nIn s → Bool

/-- A single BMR '90 garbled gate table entry encrypting an output super-key and signal bit. -/
@[ext] structure BMR90Row (n κ : ℕ) where
  /-- Each party's encrypted share of the output wire's key. -/
  keys : BMR90SuperKey n κ
  /-- Encrypted external signal bit mask. -/
  bit : ZMod 2
  deriving DecidableEq

/-- Equivalence between `BMR90Row n κ` and a product of super-key and bit. -/
@[expose] def BMR90Row.equiv (n κ : ℕ) : BMR90Row n κ ≃ BMR90SuperKey n κ × ZMod 2 where
  toFun r := (r.keys, r.bit)
  invFun p := ⟨p.fst, p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n κ : ℕ) : Fintype (BMR90Row n κ) :=
  Fintype.ofEquiv _ (BMR90Row.equiv n κ).symm

instance (n κ : ℕ) : Zero (BMR90Row n κ) :=
  ⟨⟨0, 0⟩⟩

instance (n κ : ℕ) : Add (BMR90Row n κ) :=
  ⟨fun a b => ⟨a.keys + b.keys, a.bit + b.bit⟩⟩

instance (n κ : ℕ) : Neg (BMR90Row n κ) :=
  ⟨fun a => ⟨-a.keys, -a.bit⟩⟩

instance (n κ : ℕ) : Sub (BMR90Row n κ) :=
  ⟨fun a b => ⟨a.keys - b.keys, a.bit - b.bit⟩⟩

@[simp] theorem BMR90Row.zero_keys {n κ : ℕ} : (0 : BMR90Row n κ).keys = 0 := rfl

@[simp] theorem BMR90Row.zero_bit {n κ : ℕ} : (0 : BMR90Row n κ).bit = 0 := rfl

@[simp] theorem BMR90Row.add_keys {n κ : ℕ} (a b : BMR90Row n κ) :
    (a + b).keys = a.keys + b.keys := rfl

@[simp] theorem BMR90Row.add_bit {n κ : ℕ} (a b : BMR90Row n κ) :
    (a + b).bit = a.bit + b.bit := rfl

@[simp] theorem BMR90Row.neg_keys {n κ : ℕ} (a : BMR90Row n κ) : (-a).keys = -a.keys := rfl

@[simp] theorem BMR90Row.neg_bit {n κ : ℕ} (a : BMR90Row n κ) : (-a).bit = -a.bit := rfl

@[simp] theorem BMR90Row.sub_keys {n κ : ℕ} (a b : BMR90Row n κ) :
    (a - b).keys = a.keys - b.keys := rfl

@[simp] theorem BMR90Row.sub_bit {n κ : ℕ} (a b : BMR90Row n κ) :
    (a - b).bit = a.bit - b.bit := rfl

instance (n κ : ℕ) : AddCommGroup (BMR90Row n κ) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- PRF domain input for BMR '90 row masking, distinguishing every argument slot and party. -/
@[ext] structure BMR90PRFInput {nIn nOut s : ℕ} (τ : Circuit.Topology nIn nOut s) (n : ℕ) where
  /-- Garbled table slot `(row, argumentIndex)`. -/
  slot : Garbling.Slot τ
  /-- Encrypted component: `some j` for party `j`'s key share, or `none` for the signal bit. -/
  target : Option (Fin n)
  deriving DecidableEq

/-- Equivalence between `BMR90PRFInput τ n` and `Garbling.Slot τ × Option (Fin n)`. -/
@[expose] def BMR90PRFInput.equiv {nIn nOut s : ℕ} (τ : Circuit.Topology nIn nOut s) (n : ℕ) :
    BMR90PRFInput τ n ≃ Garbling.Slot τ × Option (Fin n) where
  toFun x := (x.slot, x.target)
  invFun p := ⟨p.fst, p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {nIn nOut s : ℕ} (τ : Circuit.Topology nIn nOut s) (n : ℕ) :
    Fintype (BMR90PRFInput τ n) :=
  Fintype.ofEquiv _ (BMR90PRFInput.equiv τ n).symm

/-- Type of concrete PRFs used to mask BMR '90 gate rows. -/
abbrev BMR90PRF (n κ : ℕ) {nIn nOut s : ℕ} (τ : Circuit.Topology nIn nOut s) : Type :=
  BMR90Key κ → BMR90PRFInput τ n → BMR90Key κ

/-- Full BMR '90 garbled circuit table indexed by `Garbling.Row τ`. -/
abbrev BMR90Table {nIn nOut s : ℕ} (τ : Circuit.Topology nIn nOut s) (n κ : ℕ) : Type :=
  Garbling.Row τ → BMR90Row n κ

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma bmr90Row_add_cancel_right {n κ : ℕ} (a b : BMR90Row n κ) :
    (a + b) + b = a := by
  ext j d
  · simp [add_assoc, zmod2_add_self]
  · simp [add_assoc, zmod2_add_self]

private lemma bitVal_zmod2_add (a b : Bool) :
    bitVal (ZMod 2) (a + b) = bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
  cases a <;> cases b <;> decide

private lemma decide_bitVal_zmod2 (b : Bool) : decide (bitVal (ZMod 2) b = 1) = b := by
  cases b <;> rfl

private lemma bitVal_zmod2_sum {ι : Type*} [Fintype ι] (f : ι → Bool) :
    bitVal (ZMod 2) (∑ i : ι, f i) = ∑ i : ι, bitVal (ZMod 2) (f i) :=
  map_sum ({
    toFun := bitVal (ZMod 2)
    map_zero' := rfl
    map_add' := bitVal_zmod2_add
  } : Bool →+ ZMod 2) f Finset.univ

/-! ### 2. BMR '90 Garbling and 0-Round Local Evaluation -/

section GarbleEval

universe v

variable {σ : Signature.{v}} {n κ nIn nOut s : ℕ}

/-- Total wire mask `Λ_w = ∑_i mask i w` (XOR over all `n` parties). -/
@[expose] def bmr90TotalMask (mask : BMR90MaskShares n nIn s) (w : Wire nIn s) : Bool :=
  ∑ i : Fin n, mask i w

/-- Multiparty PRF pad masking row `r` using all `n` parties' keys across its arguments. -/
@[expose] def bmr90MaskRow [NeZero κ] {τ : Circuit.Topology nIn nOut s}
    (F : BMR90PRF n κ τ) (k : BMR90WireSeeds n κ nIn s) (r : Garbling.Row τ) : BMR90Row n κ where
  keys j := ∑ i : Fin n, ∑ arg : Fin (τ.arity r.fst),
    F (k (i, τ.wires r.fst arg, r.snd arg)) ⟨⟨r, arg⟩, some j⟩
  bit := ∑ i : Fin n, ∑ arg : Fin (τ.arity r.fst),
    F (k (i, τ.wires r.fst arg, r.snd arg)) ⟨⟨r, arg⟩, none⟩ ⟨0, NeZero.pos κ⟩

/-- Unmasked plaintext payload of row `r`: the output wire's key for active colour `χ` and `χ`
as a `ZMod 2` bit. -/
@[expose] def bmr90PlainRow (C : Circuit σ nIn nOut) (Ieval : Interpretation σ Bool)
    (k : BMR90WireSeeds n κ nIn C.size) (mask : BMR90MaskShares n nIn C.size)
    (r : Garbling.Row C.topology) : BMR90Row n κ :=
  let χ :=
    Ieval (C.program.lines r.fst).op
      (fun arg => r.snd arg + bmr90TotalMask mask (C.topology.wires r.fst arg)) +
      bmr90TotalMask mask (.gate r.fst)
  { keys := fun j => k (j, .gate r.fst, χ)
    bit := bitVal (ZMod 2) χ }

/-- A single encrypted row `r` of the BMR '90 garbled table. -/
@[expose] def bmr90GarbleRow [NeZero κ] (C : Circuit σ nIn nOut) (F : BMR90PRF n κ C.topology)
    (Ieval : Interpretation σ Bool) (k : BMR90WireSeeds n κ nIn C.size)
    (mask : BMR90MaskShares n nIn C.size) (r : Garbling.Row C.topology) : BMR90Row n κ :=
  bmr90PlainRow C Ieval k mask r + bmr90MaskRow F k r

/-- Full BMR '90 garbled table for circuit `C`. -/
@[expose] def bmr90GarbleTable [NeZero κ] (C : Circuit σ nIn nOut) (F : BMR90PRF n κ C.topology)
    (Ieval : Interpretation σ Bool) (k : BMR90WireSeeds n κ nIn C.size)
    (mask : BMR90MaskShares n nIn C.size) : BMR90Table C.topology n κ :=
  bmr90GarbleRow C F Ieval k mask

/-- Active external (masked) signal bit `z_w = v_w + Λ_w` on wire `w` for input `x`. -/
@[expose] def bmr90ActiveBit (C : Circuit σ nIn nOut) (Ieval : Interpretation σ Bool)
    (mask : BMR90MaskShares n nIn C.size) (x : Fin nIn → Bool) (w : Wire nIn C.size) : Bool :=
  C.program.trace Ieval x w + bmr90TotalMask mask w

/-- Active super-key `K_w = (k_{0,w,z_w}, ..., k_{n-1,w,z_w})` on wire `w` for input `x`. -/
@[expose] def bmr90ActiveKey (C : Circuit σ nIn nOut) (Ieval : Interpretation σ Bool)
    (k : BMR90WireSeeds n κ nIn C.size) (mask : BMR90MaskShares n nIn C.size)
    (x : Fin nIn → Bool) (w : Wire nIn C.size) : BMR90SuperKey n κ :=
  fun j => k (j, w, bmr90ActiveBit C Ieval mask x w)

private lemma bmr90PlainRow_trace (C : Circuit σ nIn nOut) (Ieval : Interpretation σ Bool)
    (k : BMR90WireSeeds n κ nIn C.size) (mask : BMR90MaskShares n nIn C.size)
    (x : Fin nIn → Bool) (g : Fin C.size) :
    bmr90PlainRow C Ieval k mask
        ⟨g, fun arg => bmr90ActiveBit C Ieval mask x (C.topology.wires g arg)⟩ =
      { keys := bmr90ActiveKey C Ieval k mask x (.gate g)
        bit := bitVal (ZMod 2) (bmr90ActiveBit C Ieval mask x (.gate g)) } := by
  simp only [bmr90PlainRow, bmr90ActiveBit, add_assoc, BooleanRing.add_self, add_zero]
  dsimp only [Circuit.topology]
  rw [← C.program.trace_gate Ieval x g]
  rfl

/-- One local evaluation step of a BMR '90 garbled table on a wire labelling. -/
@[expose] def bmr90EvalStep [NeZero κ] (τ : Circuit.Topology nIn nOut s)
    (F : BMR90PRF n κ τ) (table : BMR90Table τ n κ)
    (inLabels : Fin nIn → BMR90SuperKey n κ × Bool)
    (labels : Wire nIn s → BMR90SuperKey n κ × Bool) :
    Wire nIn s → BMR90SuperKey n κ × Bool
  | .input i => inLabels i
  | .gate g =>
    let r : Garbling.Row τ := ⟨g, fun arg => (labels (τ.wires g arg)).snd⟩
    let pad : BMR90Row n κ := {
      keys := fun j => ∑ i : Fin n, ∑ arg : Fin (τ.arity g),
        F ((labels (τ.wires g arg)).fst i) ⟨⟨r, arg⟩, some j⟩
      bit := ∑ i : Fin n, ∑ arg : Fin (τ.arity g),
        F ((labels (τ.wires g arg)).fst i) ⟨⟨r, arg⟩, none⟩ ⟨0, NeZero.pos κ⟩ }
    let unmasked := table r + pad
    (unmasked.keys, decide (unmasked.bit = 1))

/-- Iterated 0-round local evaluation producing the active `(K_w, z_w)` label on each output. -/
@[expose] def bmr90Evaluate [NeZero κ] (τ : Circuit.Topology nIn nOut s)
    (F : BMR90PRF n κ τ) (table : BMR90Table τ n κ)
    (inLabels : Fin nIn → BMR90SuperKey n κ × Bool) : Fin nOut → BMR90SuperKey n κ × Bool :=
  fun o => (bmr90EvalStep τ F table inLabels)^[nIn + s] 0 (τ.outputs o)

/-- **0-round local BMR '90 evaluation**: evaluates the garbled table on input labels and decodes
each output wire using `outMasks`. -/
@[expose] def bmr90Eval [NeZero κ] (τ : Circuit.Topology nIn nOut s)
    (F : BMR90PRF n κ τ) (table : BMR90Table τ n κ)
    (inLabels : Fin nIn → BMR90SuperKey n κ × Bool) (outMasks : Fin nOut → Bool) :
    Fin nOut → Bool :=
  Garbling.decode outMasks (bmr90Evaluate τ F table inLabels)

/-- On an ordered topology, one round of BMR '90 evaluation is local. -/
theorem isLocal_bmr90EvalStep [NeZero κ] {τ : Circuit.Topology nIn nOut s}
    (hτ : τ.IsOrdered) (F : BMR90PRF n κ τ) (table : BMR90Table τ n κ)
    (inLabels : Fin nIn → BMR90SuperKey n κ × Bool) :
    IsLocal (bmr90EvalStep τ F table inLabels) := by
  intro A B w h
  cases w with
  | input _ => rfl
  | gate g =>
    exact congrArg (fun a : Fin (τ.arity g) → BMR90SuperKey n κ × Bool =>
      let r : Garbling.Row τ := ⟨g, fun arg => (a arg).snd⟩
      let pad : BMR90Row n κ := {
        keys := fun j => ∑ i : Fin n, ∑ arg : Fin (τ.arity g),
          F ((a arg).fst i) ⟨⟨r, arg⟩, some j⟩
        bit := ∑ i : Fin n, ∑ arg : Fin (τ.arity g),
          F ((a arg).fst i) ⟨⟨r, arg⟩, none⟩ ⟨0, NeZero.pos κ⟩ }
      let unmasked := table r + pad
      (unmasked.keys, decide (unmasked.bit = 1)))
      (funext fun arg => h _ (hτ g arg))

/-- The active wire labelling is a fixed point of `bmr90EvalStep` on the garbled table. -/
theorem bmr90EvalStep_active [NeZero κ] (C : Circuit σ nIn nOut) (F : BMR90PRF n κ C.topology)
    (Ieval : Interpretation σ Bool) (k : BMR90WireSeeds n κ nIn C.size)
    (mask : BMR90MaskShares n nIn C.size) (x : Fin nIn → Bool) (w : Wire nIn C.size) :
    bmr90EvalStep C.topology F (bmr90GarbleTable C F Ieval k mask)
        (fun i => (bmr90ActiveKey C Ieval k mask x (.input i),
          bmr90ActiveBit C Ieval mask x (.input i)))
        (fun w' => (bmr90ActiveKey C Ieval k mask x w', bmr90ActiveBit C Ieval mask x w')) w =
      (bmr90ActiveKey C Ieval k mask x w, bmr90ActiveBit C Ieval mask x w) := by
  cases w with
  | input _ => rfl
  | gate g =>
    dsimp only [bmr90EvalStep, bmr90GarbleTable, bmr90GarbleRow]
    have hrow :
        bmr90PlainRow C Ieval k mask
            ⟨g, fun arg => bmr90ActiveBit C Ieval mask x (C.topology.wires g arg)⟩ +
          bmr90MaskRow F k
            ⟨g, fun arg => bmr90ActiveBit C Ieval mask x (C.topology.wires g arg)⟩ +
          { keys := fun j => ∑ i : Fin n, ∑ arg : Fin (C.topology.arity g),
              F (bmr90ActiveKey C Ieval k mask x (C.topology.wires g arg) i)
                ⟨⟨⟨g, fun arg => bmr90ActiveBit C Ieval mask x (C.topology.wires g arg)⟩, arg⟩,
                  some j⟩
            bit := ∑ i : Fin n, ∑ arg : Fin (C.topology.arity g),
              F (bmr90ActiveKey C Ieval k mask x (C.topology.wires g arg) i)
                ⟨⟨⟨g, fun arg => bmr90ActiveBit C Ieval mask x (C.topology.wires g arg)⟩, arg⟩,
                  none⟩ ⟨0, NeZero.pos κ⟩ } =
        bmr90PlainRow C Ieval k mask
          ⟨g, fun arg => bmr90ActiveBit C Ieval mask x (C.topology.wires g arg)⟩ :=
      bmr90Row_add_cancel_right _ _
    have htr := hrow.trans (bmr90PlainRow_trace C Ieval k mask x g)
    exact Prod.ext (congrArg BMR90Row.keys htr)
      ((congrArg (fun u : BMR90Row n κ => decide (u.bit = 1)) htr).trans (decide_bitVal_zmod2 _))

/-- **Full circuit correctness of BMR '90 evaluation**: for every circuit `C`, input `x`, PRF
`F`, wire seeds `k`, and mask shares `mask`, 0-round local evaluation returns `C.eval Ieval x`. -/
theorem bmr90Eval_correct [NeZero κ] (C : Circuit σ nIn nOut) (F : BMR90PRF n κ C.topology)
    (Ieval : Interpretation σ Bool) (k : BMR90WireSeeds n κ nIn C.size)
    (mask : BMR90MaskShares n nIn C.size) (x : Fin nIn → Bool) :
    bmr90Eval C.topology F (bmr90GarbleTable C F Ieval k mask)
        (fun i => (bmr90ActiveKey C Ieval k mask x (.input i),
          bmr90ActiveBit C Ieval mask x (.input i)))
        (fun o => bmr90TotalMask mask (C.outputs o)) =
      C.eval Ieval x := by
  funext o
  have hfix : (bmr90EvalStep C.topology F (bmr90GarbleTable C F Ieval k mask)
      (fun i => (bmr90ActiveKey C Ieval k mask x (.input i),
        bmr90ActiveBit C Ieval mask x (.input i))))^[nIn + C.size] 0 =
      fun w => (bmr90ActiveKey C Ieval k mask x w, bmr90ActiveBit C Ieval mask x w) :=
    (isLocal_bmr90EvalStep C.isOrdered_topology F _ _).iterate_eq_of_isFixed 0
      (funext (bmr90EvalStep_active C F Ieval k mask x))
  simp only [bmr90Eval, bmr90Evaluate, Garbling.decode, hfix]
  change C.program.trace Ieval x (C.outputs o) + bmr90TotalMask mask (C.outputs o) +
    bmr90TotalMask mask (C.outputs o) = C.program.trace Ieval x (C.outputs o)
  rw [add_assoc, BooleanRing.add_self, add_zero]

end GarbleEval

/-! ### 3. Depth-Independent Degree-3 Polynomial Representation (`Boolean.signature`) -/

section DegreeThree

open MvPolynomial

/-- Party-held local variables entering one bit of a `Boolean.signature` BMR '90 row. -/
inductive BMR90LocalVar (n arity : ℕ) : Type
  /-- Party `party`'s signal mask share on argument wire `arg`. -/
  | maskArg (arg : Fin arity) (party : Fin n)
  /-- Party `party`'s signal mask share on the gate output wire. -/
  | maskOut (party : Fin n)
  /-- Party `party`'s PRF pad bit evaluated at argument `arg`. -/
  | prfArg (arg : Fin arity) (party : Fin n)
  /-- Output key bit for colour `false`. -/
  | outSeedFalse
  /-- Output key bit for colour `true`. -/
  | outSeedTrue
  deriving DecidableEq

/-- Degree-`≤ 2` polynomial over `ZMod 2` computing a De Morgan gate `Boolean.Op`. -/
@[expose] noncomputable def bmr90BoolOpPoly {σ' : Type*} (op : Boolean.Op)
    (p : Fin (Boolean.signature.Arity op) → MvPolynomial σ' (ZMod 2)) : MvPolynomial σ' (ZMod 2) :=
  match op with
  | .const b => C (bitVal (ZMod 2) b)
  | .not => 1 + p 0
  | .and => p 0 * p 1
  | .or => p 0 + p 1 + p 0 * p 1

private lemma bmr90BoolOpPoly_eval {σ' : Type*} (op : Boolean.Op)
    (p : Fin (Boolean.signature.Arity op) → MvPolynomial σ' (ZMod 2)) (env : σ' → ZMod 2) :
    eval env (bmr90BoolOpPoly op p) =
      bitVal (ZMod 2) (Boolean.interpretation op fun arg => decide (eval env (p arg) = 1)) := by
  cases op with
  | const b => simp [bmr90BoolOpPoly, Boolean.interpretation]
  | not =>
    have hnot (a : ZMod 2) : 1 + a = bitVal (ZMod 2) (!decide (a = 1)) := by
      fin_cases a <;> decide
    simpa only [bmr90BoolOpPoly, map_add, map_one, Boolean.interpretation] using
      hnot (eval env (p 0))
  | and =>
    have hand (a b : ZMod 2) : a * b = bitVal (ZMod 2) (decide (a = 1) && decide (b = 1)) := by
      fin_cases a <;> fin_cases b <;> decide
    simpa only [bmr90BoolOpPoly, map_mul, Boolean.interpretation] using
      hand (eval env (p 0)) (eval env (p 1))
  | or =>
    have hor (a b : ZMod 2) :
        a + b + a * b = bitVal (ZMod 2) (decide (a = 1) || decide (b = 1)) := by
      fin_cases a <;> fin_cases b <;> decide
    simpa only [bmr90BoolOpPoly, map_add, map_mul, Boolean.interpretation] using
      hor (eval env (p 0)) (eval env (p 1))

/-- Explicit degree-`≤ 2` polynomial over `ZMod 2` for masked output colour `χ` of row `colour`
at a `Boolean.Op` gate (independent of circuit size and depth). -/
@[expose] noncomputable def bmr90ChiPoly (n : ℕ) (op : Boolean.Op)
    (colour : Fin (Boolean.signature.Arity op) → Bool) :
    MvPolynomial (BMR90LocalVar n (Boolean.signature.Arity op)) (ZMod 2) :=
  let p := fun arg =>
    C (bitVal (ZMod 2) (colour arg)) + ∑ i : Fin n, X (.maskArg arg i)
  bmr90BoolOpPoly op p + ∑ i : Fin n, X (.maskOut i)

/-- Explicit degree-`≤ 3` polynomial over `ZMod 2` for bit `b` of party `j`'s encrypted output
key share in a `Boolean.Op` gate row (independent of circuit size and depth; algebraic step toward
constant-round `MPC.Protocol` garbling in #13567). -/
@[expose] noncomputable def bmr90GarbleRowKeyPoly (n : ℕ) (op : Boolean.Op)
    (colour : Fin (Boolean.signature.Arity op) → Bool) :
    MvPolynomial (BMR90LocalVar n (Boolean.signature.Arity op)) (ZMod 2) :=
  (∑ i : Fin n, ∑ arg : Fin (Boolean.signature.Arity op), X (.prfArg arg i)) +
    X .outSeedFalse + bmr90ChiPoly n op colour * (X .outSeedFalse + X .outSeedTrue)

/-- Explicit degree-`≤ 2` polynomial over `ZMod 2` for the encrypted output signal bit in a
`Boolean.Op` gate row (independent of circuit size and depth). -/
@[expose] noncomputable def bmr90GarbleRowSignalPoly (n : ℕ) (op : Boolean.Op)
    (colour : Fin (Boolean.signature.Arity op) → Bool) :
    MvPolynomial (BMR90LocalVar n (Boolean.signature.Arity op)) (ZMod 2) :=
  (∑ i : Fin n, ∑ arg : Fin (Boolean.signature.Arity op), X (.prfArg arg i)) +
    bmr90ChiPoly n op colour

/-- Degree bound (`≤ 3`) on `bmr90GarbleRowKeyPoly`, independent of circuit size and depth. -/
theorem bmr90GarbleRowKeyPoly_totalDegree (n : ℕ) (op : Boolean.Op)
    (colour : Fin (Boolean.signature.Arity op) → Bool) :
    (bmr90GarbleRowKeyPoly n op colour).totalDegree ≤ 3 := by
  cases op <;> total_degree [bmr90GarbleRowKeyPoly, bmr90ChiPoly, bmr90BoolOpPoly]

/-- Degree bound (`≤ 2`) on `bmr90GarbleRowSignalPoly`, independent of circuit size and depth. -/
theorem bmr90GarbleRowSignalPoly_totalDegree (n : ℕ) (op : Boolean.Op)
    (colour : Fin (Boolean.signature.Arity op) → Bool) :
    (bmr90GarbleRowSignalPoly n op colour).totalDegree ≤ 2 := by
  cases op <;> total_degree [bmr90GarbleRowSignalPoly, bmr90ChiPoly, bmr90BoolOpPoly]

/-- Local variable assignment for bit `b` of party `j`'s key share in row `⟨g, colour⟩`. -/
@[expose] def bmr90LocalKeyAssign {n κ nIn nOut : ℕ}
    (circ : Circuit Boolean.signature nIn nOut) (F : BMR90PRF n κ circ.topology)
    (k : BMR90WireSeeds n κ nIn circ.size) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (circ.topology.arity g) → Bool) (j : Fin n) (b : Fin κ) :
    BMR90LocalVar n (Boolean.signature.Arity (circ.program.lines g).op) → ZMod 2
  | .maskArg arg i => bitVal (ZMod 2) (mask i ((circ.program.lines g).wires arg))
  | .maskOut i => bitVal (ZMod 2) (mask i (.gate g))
  | .prfArg arg i =>
    F (k (i, (circ.program.lines g).wires arg, colour arg)) ⟨⟨⟨g, colour⟩, arg⟩, some j⟩ b
  | .outSeedFalse => k (j, .gate g, false) b
  | .outSeedTrue => k (j, .gate g, true) b

/-- Local variable assignment for the encrypted signal bit in row `⟨g, colour⟩`. -/
@[expose] def bmr90LocalSignalAssign {n κ nIn nOut : ℕ} [NeZero κ]
    (circ : Circuit Boolean.signature nIn nOut) (F : BMR90PRF n κ circ.topology)
    (k : BMR90WireSeeds n κ nIn circ.size) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (circ.topology.arity g) → Bool) :
    BMR90LocalVar n (Boolean.signature.Arity (circ.program.lines g).op) → ZMod 2
  | .maskArg arg i => bitVal (ZMod 2) (mask i ((circ.program.lines g).wires arg))
  | .maskOut i => bitVal (ZMod 2) (mask i (.gate g))
  | .prfArg arg i =>
    F (k (i, (circ.program.lines g).wires arg, colour arg))
      ⟨⟨⟨g, colour⟩, arg⟩, none⟩ ⟨0, NeZero.pos κ⟩
  | .outSeedFalse => 0
  | .outSeedTrue => 0

private lemma bmr90ChiPoly_eval_of_masks {n nIn nOut : ℕ}
    (circ : Circuit Boolean.signature nIn nOut) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (Boolean.signature.Arity (circ.program.lines g).op) → Bool)
    (env : BMR90LocalVar n (Boolean.signature.Arity (circ.program.lines g).op) → ZMod 2)
    (harg : ∀ arg i, env (.maskArg arg i) =
      bitVal (ZMod 2) (mask i ((circ.program.lines g).wires arg)))
    (hout : ∀ i, env (.maskOut i) = bitVal (ZMod 2) (mask i (.gate g))) :
    eval env (bmr90ChiPoly n (circ.program.lines g).op colour) =
      bitVal (ZMod 2)
        (Boolean.interpretation (circ.program.lines g).op
          (fun arg => colour arg + bmr90TotalMask mask ((circ.program.lines g).wires arg)) +
          bmr90TotalMask mask (.gate g)) := by
  simp only [bmr90ChiPoly, map_add, bmr90BoolOpPoly_eval, eval_C, map_sum, eval_X, harg, hout,
    bmr90TotalMask, ← bitVal_zmod2_sum, ← bitVal_zmod2_add, decide_bitVal_zmod2]

/-- **Polynomial evaluation for garbled row key shares** (algebraic step after
[BeaverMicaliRogaway1990], tracked toward interactive `MPC.Protocol` garbling in #13567):
evaluating `bmr90GarbleRowKeyPoly` on party-local values reproduces `(bmr90GarbleRow ...).keys j b`.
-/
theorem bmr90_garbleRow_eval_keyPoly {n κ nIn nOut : ℕ} [NeZero κ]
    (circ : Circuit Boolean.signature nIn nOut) (F : BMR90PRF n κ circ.topology)
    (k : BMR90WireSeeds n κ nIn circ.size) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (circ.topology.arity g) → Bool) (j : Fin n) (b : Fin κ) :
    eval (bmr90LocalKeyAssign circ F k mask g colour j b)
        (bmr90GarbleRowKeyPoly n (circ.program.lines g).op colour) =
      (bmr90GarbleRow circ F Boolean.interpretation k mask ⟨g, colour⟩).keys j b := by
  have hchi := bmr90ChiPoly_eval_of_masks circ mask g colour
    (bmr90LocalKeyAssign circ F k mask g colour j b) (fun _ _ => rfl) (fun _ => rfl)
  simp only [bmr90GarbleRowKeyPoly, map_add, map_mul, map_sum, eval_X, hchi, bmr90GarbleRow,
    BMR90Row.add_keys, bmr90PlainRow, bmr90MaskRow, Pi.add_apply, Finset.sum_apply,
    bmr90LocalKeyAssign]
  dsimp only [Circuit.topology]
  conv_rhs => rw [add_comm]
  rw [add_assoc]
  congr 1
  cases Boolean.interpretation (circ.program.lines g).op
      (fun arg => colour arg + bmr90TotalMask mask ((circ.program.lines g).wires arg)) +
      bmr90TotalMask mask (.gate g)
  · simp only [bitVal, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
  · simp only [bitVal, ↓reduceIte, one_mul, ← add_assoc, zmod2_add_self, zero_add]

/-- **Polynomial evaluation for the garbled row signal bit** (algebraic step after
[BeaverMicaliRogaway1990]): evaluating `bmr90GarbleRowSignalPoly` on party-local values
reproduces `(bmr90GarbleRow ...).bit`. -/
theorem bmr90_garbleRow_eval_signalPoly {n κ nIn nOut : ℕ} [NeZero κ]
    (circ : Circuit Boolean.signature nIn nOut) (F : BMR90PRF n κ circ.topology)
    (k : BMR90WireSeeds n κ nIn circ.size) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (circ.topology.arity g) → Bool) :
    eval (bmr90LocalSignalAssign circ F k mask g colour)
        (bmr90GarbleRowSignalPoly n (circ.program.lines g).op colour) =
      (bmr90GarbleRow circ F Boolean.interpretation k mask ⟨g, colour⟩).bit := by
  have hchi := bmr90ChiPoly_eval_of_masks circ mask g colour
    (bmr90LocalSignalAssign circ F k mask g colour) (fun _ _ => rfl) (fun _ => rfl)
  simp only [bmr90GarbleRowSignalPoly, map_add, map_sum, eval_X, hchi, bmr90GarbleRow,
    BMR90Row.add_bit, bmr90PlainRow, bmr90MaskRow, bmr90LocalSignalAssign, add_comm]
  rfl

end DegreeThree

/-! ### 4. Views, Simulator, and Concrete Single-Instance Hybrid Privacy -/

section Privacy

universe v

variable {σ : Signature.{v}} {n κ nIn nOut : ℕ}

/-- Semi-honest view of coalition `I` for a BMR '90 garbled circuit over topology `τ`. -/
@[ext] structure BMR90View {nIn nOut s : ℕ} (τ : Circuit.Topology nIn nOut s)
    (n κ : ℕ) (I : Finset (Fin n)) where
  /-- Corrupted parties' wire seed pairs. -/
  corruptSeeds : (i : I) → Wire nIn s → Bool → BMR90Key κ
  /-- Corrupted parties' signal mask shares. -/
  corruptMasks : (i : I) → Wire nIn s → Bool
  /-- Active input super-keys and external signal bits `(K_i, z_i)`. -/
  inLabels : Fin nIn → BMR90SuperKey n κ × Bool
  /-- Full BMR '90 garbled table. -/
  table : BMR90Table τ n κ
  /-- Total output wire masks `Λ_o` allowing output decoding. -/
  outMasks : Fin nOut → Bool

/-- Deterministic coalition view produced by running the real BMR '90 garbling procedure on input
`x` with seeds `k` and masks `mask`. -/
@[expose] def bmr90RealView [NeZero κ] (C : Circuit σ nIn nOut) (Ieval : Interpretation σ Bool)
    (F : BMR90PRF n κ C.topology) (I : Finset (Fin n)) (x : Fin nIn → Bool)
    (k : BMR90WireSeeds n κ nIn C.size) (mask : BMR90MaskShares n nIn C.size) :
    BMR90View C.topology n κ I where
  corruptSeeds i w c := k (i.val, w, c)
  corruptMasks i w := mask i.val w
  inLabels i :=
    (bmr90ActiveKey C Ieval k mask x (.input i), bmr90ActiveBit C Ieval mask x (.input i))
  table := bmr90GarbleTable C F Ieval k mask
  outMasks o := bmr90TotalMask mask (C.outputs o)

/-- The real semi-honest privacy experiment for coalition `I` and distinguisher `D` (trusted-dealer
garbling view; no interactive `MPC.Protocol` transcript). -/
@[expose] noncomputable def bmr90RealGame [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    (x : Fin nIn → Bool) (D : BMR90View C.topology n κ I → ProbComp Bool) : Game :=
  ProbComp.eval do
    let k ← ProbComp.uniform (BMR90WireSeeds n κ nIn C.size)
    let mask ← ProbComp.uniform (BMR90MaskShares n nIn C.size)
    D (bmr90RealView C Ieval F I x k mask)

/-- Assemble the simulator's BMR '90 view from corrupt seeds `cK`, corrupt masks `cM`, one active
key per honest party and wire `hK`, active wire bits `z`, and uniform filler rows `R`. -/
@[expose] def bmr90SimViewOf [NeZero κ] {s : ℕ} (τ : Circuit.Topology nIn nOut s)
    (F : BMR90PRF n κ τ) (I : Finset (Fin n)) (y : Fin nOut → Bool)
    (cK : (i : I) → Wire nIn s → Bool → BMR90Key κ)
    (cM : (i : I) → Wire nIn s → Bool)
    (hK : (j : {j : Fin n // j ∉ I}) → Wire nIn s → BMR90Key κ)
    (z : BMR90WireBits nIn s) (R : BMR90Table τ n κ) : BMR90View τ n κ I :=
  let simActiveKey (w : Wire nIn s) (j : Fin n) : BMR90Key κ :=
    if h : j ∈ I then cK ⟨j, h⟩ w (z w) else hK ⟨j, h⟩ w
  let pad (r : Garbling.Row τ) : BMR90Row n κ := {
    keys := fun j => ∑ i : Fin n, ∑ arg : Fin (τ.arity r.fst),
      F (if h : i ∈ I then cK ⟨i, h⟩ (τ.wires r.fst arg) (r.snd arg)
          else hK ⟨i, h⟩ (τ.wires r.fst arg)) ⟨⟨r, arg⟩, some j⟩
    bit := ∑ i : Fin n, ∑ arg : Fin (τ.arity r.fst),
      F (if h : i ∈ I then cK ⟨i, h⟩ (τ.wires r.fst arg) (r.snd arg)
          else hK ⟨i, h⟩ (τ.wires r.fst arg)) ⟨⟨r, arg⟩, none⟩ ⟨0, NeZero.pos κ⟩ }
  { corruptSeeds := cK
    corruptMasks := cM
    inLabels := fun i => (simActiveKey (.input i), z (.input i))
    table := fun r =>
      if r.snd = fun arg => z (τ.wires r.fst arg) then
        { keys := simActiveKey (.gate r.fst), bit := bitVal (ZMod 2) (z (.gate r.fst)) } + pad r
      else R r
    outMasks := fun o => z (τ.outputs o) + y o }

/-- Simulator correctness: on every ordered topology, every simulated view evaluates to `y`. -/
theorem bmr90Eval_simViewOf [NeZero κ] {s : ℕ} {τ : Circuit.Topology nIn nOut s}
    (hτ : τ.IsOrdered) (F : BMR90PRF n κ τ) (I : Finset (Fin n)) (y : Fin nOut → Bool)
    (cK : (i : I) → Wire nIn s → Bool → BMR90Key κ) (cM : (i : I) → Wire nIn s → Bool)
    (hK : (j : {j : Fin n // j ∉ I}) → Wire nIn s → BMR90Key κ)
    (z : BMR90WireBits nIn s) (R : BMR90Table τ n κ) :
    let V := bmr90SimViewOf τ F I y cK cM hK z R
    bmr90Eval τ F V.table V.inLabels V.outMasks = y := by
  intro V
  let A : Wire nIn s → BMR90SuperKey n κ × Bool := fun w =>
    (fun j => if h : j ∈ I then cK ⟨j, h⟩ w (z w) else hK ⟨j, h⟩ w, z w)
  have hfix : (bmr90EvalStep τ F V.table V.inLabels)^[nIn + s] 0 = A := by
    refine (isLocal_bmr90EvalStep hτ F V.table V.inLabels).iterate_eq_of_isFixed 0
      (funext fun w => ?_)
    cases w with
    | input _ => rfl
    | gate g =>
      dsimp only [bmr90EvalStep, V, bmr90SimViewOf, A]
      simp only [ite_true]
      rw [bmr90Row_add_cancel_right]
      exact Prod.ext rfl (decide_bitVal_zmod2 _)
  funext o
  dsimp only [bmr90Eval, bmr90Evaluate, Garbling.decode]
  rw [hfix]
  simp only [V, bmr90SimViewOf]
  rw [← add_assoc, BooleanRing.add_self, zero_add]

/-- Semi-honest BMR '90 simulator sampling uniform corrupt coins, one active key per honest wire,
active wire bits `z`, and uniform filler rows `R`, knowing only the topology and output `y`. -/
@[expose] noncomputable def bmr90Sim [NeZero κ] {s : ℕ} (τ : Circuit.Topology nIn nOut s)
    (F : BMR90PRF n κ τ) (I : Finset (Fin n)) (y : Fin nOut → Bool) :
    ProbComp (BMR90View τ n κ I) := do
  let cK ← ProbComp.uniform ((i : I) → Wire nIn s → Bool → BMR90Key κ)
  let cM ← ProbComp.uniform ((i : I) → Wire nIn s → Bool)
  let hK ← ProbComp.uniform ((j : {j : Fin n // j ∉ I}) → Wire nIn s → BMR90Key κ)
  let z ← ProbComp.uniform (BMR90WireBits nIn s)
  let R ← ProbComp.uniform (BMR90Table τ n κ)
  return bmr90SimViewOf τ F I y cK cM hK z R

/-- The simulated semi-honest privacy experiment for coalition `I` and distinguisher `D`. -/
@[expose] noncomputable def bmr90SimGame [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    (x : Fin nIn → Bool) (D : BMR90View C.topology n κ I → ProbComp Bool) : Game :=
  ProbComp.eval do
    let V ← bmr90Sim C.topology F I (C.eval Ieval x)
    D V

private def BMR90IsHidden {s : ℕ} (τ : Circuit.Topology nIn nOut s)
    (a : Wire nIn s → Bool) (j : ℕ) (r : Garbling.Row τ) : Prop :=
  ∃ arg : Fin (τ.arity r.fst), r.snd arg ≠ a (τ.wires r.fst arg) ∧ (τ.wires r.fst arg).toNat < j

private instance {s : ℕ} (τ : Circuit.Topology nIn nOut s) (a : Wire nIn s → Bool)
    (j : ℕ) (r : Garbling.Row τ) : Decidable (BMR90IsHidden τ a j r) := by
  unfold BMR90IsHidden
  infer_instance

private def BMR90IsTarget {s : ℕ} (τ : Circuit.Topology nIn nOut s)
    (a : Wire nIn s → Bool) (j : ℕ) (r : Garbling.Row τ) (arg : Fin (τ.arity r.fst)) : Prop :=
  r.snd arg ≠ a (τ.wires r.fst arg) ∧ (τ.wires r.fst arg).toNat = j

private instance {s : ℕ} (τ : Circuit.Topology nIn nOut s) (a : Wire nIn s → Bool)
    (j : ℕ) (r : Garbling.Row τ) (arg : Fin (τ.arity r.fst)) :
    Decidable (BMR90IsTarget τ a j r arg) := by
  unfold BMR90IsTarget
  infer_instance

private def bmr90RealOracle {s : ℕ} {τ : Circuit.Topology nIn nOut s}
    (F : BMR90PRF n κ τ) (h₀ : Fin n) (k : BMR90WireSeeds n κ nIn s)
    (p : BMR90PRFInput τ n) : BMR90Key κ :=
  F (k (h₀, τ.wires p.slot.fst.fst p.slot.snd, p.slot.fst.snd p.slot.snd)) p

private def bmr90HybridMaskRow [NeZero κ] (C : Circuit σ nIn nOut)
    (F : BMR90PRF n κ C.topology) (a : Wire nIn C.size → Bool) (h₀ : Fin n) (j : ℕ)
    (k : BMR90WireSeeds n κ nIn C.size) (O : BMR90PRFInput C.topology n → BMR90Key κ)
    (r : Garbling.Row C.topology) : BMR90Row n κ :=
  let term (arg : Fin (C.topology.arity r.fst)) (i : Fin n) (slot : Option (Fin n)) :=
    if i = h₀ ∧ BMR90IsTarget C.topology a j r arg then O ⟨⟨r, arg⟩, slot⟩
    else F (k (i, C.topology.wires r.fst arg, r.snd arg)) ⟨⟨r, arg⟩, slot⟩
  { keys := fun j' => ∑ i : Fin n, ∑ arg : Fin (C.topology.arity r.fst), term arg i (some j')
    bit := ∑ i : Fin n, ∑ arg : Fin (C.topology.arity r.fst), term arg i none ⟨0, NeZero.pos κ⟩ }

private lemma bmr90HybridMaskRow_congr [NeZero κ] (C : Circuit σ nIn nOut)
    (F : BMR90PRF n κ C.topology) (a : Wire nIn C.size → Bool) (h₀ : Fin n) (j : ℕ)
    (k₁ k₂ : BMR90WireSeeds n κ nIn C.size)
    (O₁ O₂ : BMR90PRFInput C.topology n → BMR90Key κ) (r : Garbling.Row C.topology)
    (h : ∀ i arg slot,
      (if i = h₀ ∧ BMR90IsTarget C.topology a j r arg then O₁ ⟨⟨r, arg⟩, slot⟩
       else F (k₁ (i, C.topology.wires r.fst arg, r.snd arg)) ⟨⟨r, arg⟩, slot⟩) =
      (if i = h₀ ∧ BMR90IsTarget C.topology a j r arg then O₂ ⟨⟨r, arg⟩, slot⟩
       else F (k₂ (i, C.topology.wires r.fst arg, r.snd arg)) ⟨⟨r, arg⟩, slot⟩)) :
    bmr90HybridMaskRow C F a h₀ j k₁ O₁ r = bmr90HybridMaskRow C F a h₀ j k₂ O₂ r := by
  dsimp only [bmr90HybridMaskRow]
  ext1
  · funext j'; dsimp only
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun arg _ => h i arg (some j')
  · dsimp only
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun arg _ => congrFun (h i arg none) ⟨0, NeZero.pos κ⟩

private def bmr90HybridView [NeZero κ] (C : Circuit σ nIn nOut) (Ieval : Interpretation σ Bool)
    (F : BMR90PRF n κ C.topology) (I : Finset (Fin n)) (h₀ : Fin n) (x : Fin nIn → Bool)
    (j : ℕ) (k : BMR90WireSeeds n κ nIn C.size) (mask : BMR90MaskShares n nIn C.size)
    (R : BMR90Table C.topology n κ) (O : BMR90PRFInput C.topology n → BMR90Key κ) :
    BMR90View C.topology n κ I :=
  let a := bmr90ActiveBit C Ieval mask x
  { corruptSeeds := fun i w c => k (i.val, w, c)
    corruptMasks := fun i w => mask i.val w
    inLabels := fun i => (bmr90ActiveKey C Ieval k mask x (.input i), a (.input i))
    table := fun r =>
      if BMR90IsHidden C.topology a j r then R r
      else bmr90PlainRow C Ieval k mask r + bmr90HybridMaskRow C F a h₀ j k O r
    outMasks := fun o => bmr90TotalMask mask (C.outputs o) }

private noncomputable def bmr90HybridGame [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    (h₀ : Fin n) (x : Fin nIn → Bool) (D : BMR90View C.topology n κ I → ProbComp Bool)
    (j : ℕ) : Game :=
  ProbComp.eval do
    let k ← ProbComp.uniform (BMR90WireSeeds n κ nIn C.size)
    let mask ← ProbComp.uniform (BMR90MaskShares n nIn C.size)
    let R ← ProbComp.uniform (BMR90Table C.topology n κ)
    D (bmr90HybridView C Ieval F I h₀ x j k mask R (bmr90RealOracle F h₀ k))

private lemma bmr90_hybridView_table_eq_garble [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    (h₀ : Fin n) (x : Fin nIn → Bool) {j : ℕ} (k : BMR90WireSeeds n κ nIn C.size)
    (mask : BMR90MaskShares n nIn C.size) (R : BMR90Table C.topology n κ)
    (f : BMR90PRFInput C.topology n → BMR90Key κ) {r : Garbling.Row C.topology}
    (hr : ¬ BMR90IsHidden C.topology (bmr90ActiveBit C Ieval mask x) (j + 1) r) :
    (bmr90HybridView C Ieval F I h₀ x j k mask R f).table r =
      bmr90GarbleTable C F Ieval k mask r := by
  simp only [bmr90HybridView, bmr90GarbleTable, bmr90GarbleRow, bmr90HybridMaskRow, bmr90MaskRow]
  rw [ite_eq_right fun ⟨arg, hne, hlt⟩ => hr ⟨arg, hne, Nat.lt_succ_of_lt hlt⟩]
  refine congrArg (_ + ·) (BMR90Row.ext (funext fun j' => ?_) ?_)
  · dsimp only
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun arg _ =>
      ite_eq_right fun ⟨_, hne, heq⟩ => hr ⟨arg, hne, heq ▸ Nat.lt_succ_self _⟩
  · dsimp only
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun arg _ =>
      congrFun (ite_eq_right fun ⟨_, hne, heq⟩ => hr ⟨arg, hne, heq ▸ Nat.lt_succ_self _⟩) _

private theorem bmr90_hybridView_realOracle [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    (h₀ : Fin n) (x : Fin nIn → Bool) (j : ℕ) (k : BMR90WireSeeds n κ nIn C.size)
    (mask : BMR90MaskShares n nIn C.size) (R : BMR90Table C.topology n κ) :
    (bmr90HybridView C Ieval F I h₀ x j k mask R (bmr90RealOracle F h₀ k)).table =
      fun r => if BMR90IsHidden C.topology (bmr90ActiveBit C Ieval mask x) j r then R r
        else bmr90GarbleTable C F Ieval k mask r := by
  funext r
  dsimp only [bmr90HybridView, bmr90GarbleTable, bmr90GarbleRow, bmr90HybridMaskRow, bmr90MaskRow,
    bmr90RealOracle]
  split_ifs
  · rfl
  · refine congrArg (_ + ·) (BMR90Row.ext (funext fun j' => ?_) ?_)
    · dsimp only
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun arg _ => ?_
      split_ifs with ht <;> [exact congrArg (fun p => F (k (p, _, _)) _) ht.left.symm; rfl]
    · dsimp only
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun arg _ => ?_
      split_ifs with ht <;> [exact congrArg (fun p => (F (k (p, _, _)) _) _) ht.left.symm; rfl]

private theorem bmr90_hybridGame_zero [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    (h₀ : Fin n) (x : Fin nIn → Bool) (D : BMR90View C.topology n κ I → ProbComp Bool) :
    bmr90HybridGame C Ieval F I h₀ x D 0 = bmr90RealGame C Ieval F I x D := by
  have hv : ∀ k mask R,
      bmr90HybridView C Ieval F I h₀ x 0 k mask R (bmr90RealOracle F h₀ k) =
        bmr90RealView C Ieval F I x k mask := fun k mask R => by
    ext1
    · rfl
    · rfl
    · rfl
    · rw [bmr90_hybridView_realOracle]
      funext r
      exact ite_eq_right fun ⟨_, _, hlt⟩ => Nat.not_lt_zero _ hlt
    · rfl
  simp only [bmr90HybridGame, bmr90RealGame, hv, ProbComp.eval_bind, ProbComp.eval_uniform,
    PMF.bind_const]

private def bmr90SimSplit_rest {n nIn s : ℕ} (I : Finset (Fin n)) (h₀ : Fin n)
    (cM : (i : I) → Wire nIn s → Bool)
    (hoM : (Iᶜ.erase h₀ : Finset (Fin n)) → Wire nIn s → Bool)
    (i : Fin n) (w : Wire nIn s) : Bool :=
  if hi : i ∈ I then cM ⟨i, hi⟩ w
  else if hne : i = h₀ then false
  else hoM ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_compl.mpr hi⟩⟩ w

private def bmr90SimSplit_inv (C : Circuit σ nIn nOut) (Ieval : Interpretation σ Bool)
    (I : Finset (Fin n)) (h₀ : Fin n) (x : Fin nIn → Bool)
    (q : (((i : I) → Wire nIn C.size → Bool → BMR90Key κ) ×
        ((i : I) → Wire nIn C.size → Bool) ×
        ({j : Fin n // j ∉ I} → Wire nIn C.size → BMR90Key κ) ×
        BMR90WireBits nIn C.size) ×
      (({j : Fin n // j ∉ I} → Wire nIn C.size → BMR90Key κ) ×
        ((Iᶜ.erase h₀ : Finset (Fin n)) → Wire nIn C.size → Bool))) :
    BMR90WireSeeds n κ nIn C.size × BMR90MaskShares n nIn C.size :=
  let ⟨⟨cK, cM, hK, z⟩, ⟨huK, hoM⟩⟩ := q
  let rest := bmr90SimSplit_rest I h₀ cM hoM
  let mask (i : Fin n) (w : Wire nIn C.size) : Bool :=
    if i = h₀ then C.program.trace Ieval x w + z w + bmr90TotalMask rest w else rest i w
  let k : BMR90WireSeeds n κ nIn C.size := fun ⟨i, w, c⟩ =>
    if hi : i ∈ I then cK ⟨i, hi⟩ w c else if c = z w then hK ⟨i, hi⟩ w else huK ⟨i, hi⟩ w
  (k, mask)

private def bmr90SimSplit_toFun (C : Circuit σ nIn nOut) (Ieval : Interpretation σ Bool)
    (I : Finset (Fin n)) (h₀ : Fin n) (x : Fin nIn → Bool)
    (p : BMR90WireSeeds n κ nIn C.size × BMR90MaskShares n nIn C.size) :
    (((i : I) → Wire nIn C.size → Bool → BMR90Key κ) ×
      ((i : I) → Wire nIn C.size → Bool) ×
      ({j : Fin n // j ∉ I} → Wire nIn C.size → BMR90Key κ) ×
      BMR90WireBits nIn C.size) ×
    (({j : Fin n // j ∉ I} → Wire nIn C.size → BMR90Key κ) ×
      ((Iᶜ.erase h₀ : Finset (Fin n)) → Wire nIn C.size → Bool)) :=
  let ⟨k, mask⟩ := p
  ((fun i w c => k (i.val, w, c), fun i w => mask i.val w,
    fun j' w => k (j'.val, w, bmr90ActiveBit C Ieval mask x w),
    bmr90ActiveBit C Ieval mask x),
   (fun j' w => k (j'.val, w, !(bmr90ActiveBit C Ieval mask x w)),
    fun j' w => mask j'.val w))

private theorem bmr90SimSplitEquiv_leftInv (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (I : Finset (Fin n)) {h₀ : Fin n} (hh₀ : h₀ ∉ I)
    (x : Fin nIn → Bool) (p : BMR90WireSeeds n κ nIn C.size × BMR90MaskShares n nIn C.size) :
    bmr90SimSplit_inv C Ieval I h₀ x (bmr90SimSplit_toFun C Ieval I h₀ x p) = p := by
  rcases p with ⟨k, mask⟩
  have hrest : ∀ i w, bmr90SimSplit_rest I h₀ (fun i w => mask i.val w)
      (fun j' w => mask j'.val w) i w = if i = h₀ then false else mask i w := fun i w => by
    dsimp only [bmr90SimSplit_rest]
    by_cases hi : i ∈ I
    · have hne : i ≠ h₀ := fun h => hh₀ (h ▸ hi)
      rw [dite_eq_left hi, ite_eq_right fun h => (hne h).elim]
    · simp only [hi, ↓reduceDIte, dite_eq_ite]
  have hmask : (bmr90SimSplit_inv C Ieval I h₀ x
      (bmr90SimSplit_toFun C Ieval I h₀ x (k, mask))).snd = mask :=
    funext fun i => funext fun w => by
      dsimp only [bmr90SimSplit_inv, bmr90SimSplit_toFun]
      by_cases hne : i = h₀
      · subst hne
        have hsum : bmr90TotalMask (bmr90SimSplit_rest I i (fun j w => mask j.val w)
            (fun j' w => mask j'.val w)) w = ∑ j ∈ Finset.univ.erase i, mask j w := by
          dsimp only [bmr90TotalMask]
          simp_rw [hrest]
          rw [← Finset.add_sum_erase Finset.univ (fun j => if j = i then false else mask j w)
            (Finset.mem_univ i), ite_eq_left rfl, show (false : Bool) = 0 from rfl, zero_add]
          exact Finset.sum_congr rfl fun j hj => ite_eq_right fun h =>
            ((Finset.mem_erase.mp hj).left h).elim
        rw [ite_eq_left rfl, hsum, bmr90ActiveBit, bmr90TotalMask,
          ← Finset.add_sum_erase Finset.univ (fun j => mask j w) (Finset.mem_univ i)]
        simp only [← add_assoc, BooleanRing.add_self, zero_add]
        simp only [add_assoc, BooleanRing.add_self, add_zero]
      · rw [ite_eq_right hne, hrest, ite_eq_right hne]
  refine Prod.ext (funext fun ⟨i, w, c⟩ => ?_) hmask
  dsimp only [bmr90SimSplit_inv, bmr90SimSplit_toFun]
  by_cases hi : i ∈ I
  · rw [dite_eq_left hi]
  · rw [dite_eq_right hi]
    by_cases hc : c = bmr90ActiveBit C Ieval mask x w
    · rw [ite_eq_left hc, hc]
    · rw [ite_eq_right hc, Bool.eq_not_of_ne hc]

private theorem bmr90SimSplitEquiv_rightInv (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (I : Finset (Fin n)) {h₀ : Fin n} (hh₀ : h₀ ∉ I)
    (x : Fin nIn → Bool)
    (q : (((i : I) → Wire nIn C.size → Bool → BMR90Key κ) ×
        ((i : I) → Wire nIn C.size → Bool) ×
        ({j : Fin n // j ∉ I} → Wire nIn C.size → BMR90Key κ) ×
        BMR90WireBits nIn C.size) ×
      (({j : Fin n // j ∉ I} → Wire nIn C.size → BMR90Key κ) ×
        ((Iᶜ.erase h₀ : Finset (Fin n)) → Wire nIn C.size → Bool))) :
    bmr90SimSplit_toFun C Ieval I h₀ x (bmr90SimSplit_inv C Ieval I h₀ x q) = q := by
  rcases q with ⟨⟨cK, cM, hK, z⟩, ⟨huK, hoM⟩⟩
  set rest := bmr90SimSplit_rest I h₀ cM hoM
  set mask : BMR90MaskShares n nIn C.size := fun i w =>
    if i = h₀ then C.program.trace Ieval x w + z w + bmr90TotalMask rest w else rest i w
  have hact : bmr90ActiveBit C Ieval mask x = z := funext fun w => by
    have h0 : rest h₀ w = false := by simp only [rest, bmr90SimSplit_rest, hh₀, ↓reduceDIte]
    have hcong : ∑ j ∈ Finset.univ.erase h₀, mask j w = ∑ j ∈ Finset.univ.erase h₀, rest j w :=
      Finset.sum_congr rfl fun j hj => by
        dsimp only [mask]; exact ite_eq_right fun h => ((Finset.mem_erase.mp hj).left h).elim
    have hsum : ∑ j ∈ Finset.univ.erase h₀, mask j w = bmr90TotalMask rest w := by
      rw [hcong, bmr90TotalMask,
        ← Finset.add_sum_erase Finset.univ (fun j => rest j w) (Finset.mem_univ h₀),
        h0, show (false : Bool) = 0 from rfl, zero_add]
    rw [bmr90ActiveBit, bmr90TotalMask,
      ← Finset.add_sum_erase Finset.univ (fun i => mask i w) (Finset.mem_univ h₀)]
    dsimp only [mask]
    rw [ite_eq_left rfl, hsum]
    simp only [add_assoc, BooleanRing.add_self, add_zero]
    simp only [← add_assoc, BooleanRing.add_self, zero_add]
  have hcm : (fun i w => mask i.val w) = cM := funext fun i => funext fun w => by
    simp only [mask, show i.val ≠ h₀ from fun h => hh₀ (h ▸ i.property), ↓reduceIte, rest,
      bmr90SimSplit_rest, i.property, ↓reduceDIte]
  have hho : (fun j' w => mask j'.val w) = hoM := funext fun j' => funext fun w => by
    obtain ⟨hne, hjI⟩ := Finset.mem_erase.mp j'.property
    simp only [mask, hne, ↓reduceIte, rest, bmr90SimSplit_rest, Finset.mem_compl.mp hjI,
      ↓reduceDIte]
  refine Prod.ext (Prod.ext ?_ (Prod.ext hcm (Prod.ext ?_ hact))) (Prod.ext ?_ hho)
  · funext i w c; exact dite_eq_left i.property
  · funext j' w; dsimp only [bmr90SimSplit_toFun, bmr90SimSplit_inv]
    rw [hact, dite_eq_right j'.property, ite_eq_left rfl]
  · funext j' w; dsimp only [bmr90SimSplit_toFun, bmr90SimSplit_inv]
    rw [hact, dite_eq_right j'.property, ite_eq_right fun h => (Bool.not_eq_self (z w)).mp h]

private def bmr90SimSplitEquiv (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (I : Finset (Fin n)) {h₀ : Fin n} (hh₀ : h₀ ∉ I)
    (x : Fin nIn → Bool) :
    BMR90WireSeeds n κ nIn C.size × BMR90MaskShares n nIn C.size ≃
      (((i : I) → Wire nIn C.size → Bool → BMR90Key κ) ×
        ((i : I) → Wire nIn C.size → Bool) ×
        ({j : Fin n // j ∉ I} → Wire nIn C.size → BMR90Key κ) ×
        BMR90WireBits nIn C.size) ×
      (({j : Fin n // j ∉ I} → Wire nIn C.size → BMR90Key κ) ×
        ((Iᶜ.erase h₀ : Finset (Fin n)) → Wire nIn C.size → Bool)) where
  toFun := bmr90SimSplit_toFun C Ieval I h₀ x
  invFun := bmr90SimSplit_inv C Ieval I h₀ x
  left_inv := bmr90SimSplitEquiv_leftInv C Ieval I hh₀ x
  right_inv := bmr90SimSplitEquiv_rightInv C Ieval I hh₀ x

private theorem bmr90_hybridGame_of_le [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    {h₀ : Fin n} (hh₀ : h₀ ∉ I) (x : Fin nIn → Bool)
    (D : BMR90View C.topology n κ I → ProbComp Bool) {j : ℕ} (hj : nIn + C.size ≤ j) :
    bmr90HybridGame C Ieval F I h₀ x D j = bmr90SimGame C Ieval F I x D := by
  have hv : ∀ k mask R,
      bmr90HybridView C Ieval F I h₀ x j k mask R (bmr90RealOracle F h₀ k) =
        bmr90SimViewOf C.topology F I (C.eval Ieval x)
          (fun i w c => k (i.val, w, c)) (fun i w => mask i.val w)
          (fun j' w => k (j'.val, w, bmr90ActiveBit C Ieval mask x w))
          (bmr90ActiveBit C Ieval mask x) R := fun k mask R => by
    refine BMR90View.ext rfl rfl (funext fun i => ?_) (funext fun ⟨g, colour⟩ => ?_)
      (funext fun o => ?_)
    · exact Prod.ext (funext fun _ => by
        simp only [bmr90HybridView, bmr90SimViewOf, bmr90ActiveKey, dite_eq_ite, ite_self]) rfl
    · by_cases h : colour = fun arg => bmr90ActiveBit C Ieval mask x (C.topology.wires g arg)
      · subst h
        rw [bmr90_hybridView_table_eq_garble C Ieval F I h₀ x k mask R (bmr90RealOracle F h₀ k)
          fun ⟨_, hne, _⟩ => hne rfl]
        simp only [bmr90SimViewOf, bmr90GarbleTable, bmr90GarbleRow, bmr90PlainRow_trace,
          bmr90MaskRow, dite_eq_ite, ite_self, ↓reduceIte]
        rfl
      · obtain ⟨arg, hne⟩ := Function.ne_iff.mp h
        simp only [bmr90_hybridView_realOracle,
          show BMR90IsHidden C.topology (bmr90ActiveBit C Ieval mask x) j ⟨g, colour⟩ from
            ⟨arg, hne, (Wire.toNat_lt _).trans_le hj⟩, ↓reduceIte, bmr90SimViewOf, h]
    · dsimp only [bmr90HybridView, bmr90SimViewOf, bmr90ActiveBit, Circuit.eval, Circuit.topology]
      rw [Function.comp_apply, add_comm (C.program.trace Ieval x (C.outputs o)),
        add_assoc, BooleanRing.add_self, add_zero]
  simp only [bmr90HybridGame, bmr90SimGame, bmr90Sim, hv, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  let G : ((i : I) → Wire nIn C.size → Bool → BMR90Key κ) × ((i : I) → Wire nIn C.size → Bool) ×
      ({j : Fin n // j ∉ I} → Wire nIn C.size → BMR90Key κ) × BMR90WireBits nIn C.size →
      PMF Bool := fun ⟨cK, cM, hK, z⟩ =>
    (PMF.uniformOfFintype (BMR90Table C.topology n κ)).bind fun R =>
      ProbComp.eval (D (bmr90SimViewOf C.topology F I (C.eval Ieval x) cK cM hK z R))
  change ((PMF.uniformOfFintype _).bind fun k => (PMF.uniformOfFintype _).bind fun mask =>
      G (bmr90SimSplitEquiv C Ieval I hh₀ x (k, mask)).fst) = _
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_bind_fst_equiv
    (bmr90SimSplitEquiv C Ieval I hh₀ x)]
  relabel_uniform (Equiv.refl _) with p

/-- The PRF hybrid adversary for wire index `j`: samples honest and corrupt seeds, masks, and
filler rows `R`, tabulates all PRF slots, builds hybrid view `j`, and runs `D`. -/
noncomputable def bmr90Reduction [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    (h₀ : Fin n) (x : Fin nIn → Bool) (D : BMR90View C.topology n κ I → ProbComp Bool)
    (j : ℕ) : ProbOracleComp (fun _ : BMR90PRFInput C.topology n => BMR90Key κ) Bool := do
  let k ← ProbOracleComp.sample (ProbComp.uniform (BMR90WireSeeds n κ nIn C.size))
  let mask ← ProbOracleComp.sample (ProbComp.uniform (BMR90MaskShares n nIn C.size))
  let R ← ProbOracleComp.sample (ProbComp.uniform (BMR90Table C.topology n κ))
  let O ← ProbOracleComp.tabulate id (Finset.univ : Finset (BMR90PRFInput C.topology n)).toList
  ProbOracleComp.sample (D (bmr90HybridView C Ieval F I h₀ x j k mask R O))

/-- Each PRF hybrid reduction makes at most `Fintype.card (BMR90PRFInput C.topology n)` queries. -/
theorem bmr90_isQueryBounded_reduction [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    (h₀ : Fin n) (x : Fin nIn → Bool) (D : BMR90View C.topology n κ I → ProbComp Bool)
    (j : ℕ) :
    (bmr90Reduction C Ieval F I h₀ x D j).IsQueryBounded
      (Fintype.card (BMR90PRFInput C.topology n)) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun k =>
    ProbOracleComp.isCostBounded_sample_bind fun mask =>
      ProbOracleComp.isCostBounded_sample_bind fun R => ?_
  simpa only [Finset.length_toList, Finset.card_univ] using
    (ProbOracleComp.isQueryBounded_tabulate (R := BMR90Key κ) id
      (Finset.univ : Finset (BMR90PRFInput C.topology n)).toList).bind_zero_right fun O =>
      ProbOracleComp.IsQueryBounded.sample (D (bmr90HybridView C Ieval F I h₀ x j k mask R O))

private theorem bmr90_eval_run_reduction [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    (h₀ : Fin n) (x : Fin nIn → Bool) (D : BMR90View C.topology n κ I → ProbComp Bool)
    (j : ℕ) (f : BMR90PRFInput C.topology n → BMR90Key κ) :
    ProbComp.eval ((bmr90Reduction C Ieval F I h₀ x D j).run fun inp => pure (f inp)) =
      (PMF.uniformOfFintype (BMR90WireSeeds n κ nIn C.size)).bind fun k =>
        (PMF.uniformOfFintype (BMR90MaskShares n nIn C.size)).bind fun mask =>
          (PMF.uniformOfFintype (BMR90Table C.topology n κ)).bind fun R =>
            ProbComp.eval (D (bmr90HybridView C Ieval F I h₀ x j k mask R f)) := by
  simp only [ProbOracleComp.run, bmr90Reduction, interp_norm, ProbOracleComp.interpret_tabulate,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, Finset.mem_toList, Finset.mem_univ,
    ite_true, id_eq]

private theorem bmr90_hybridView_update [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    {h₀ : Fin n} (hh₀ : h₀ ∉ I) (x : Fin nIn → Bool) (j : ℕ) (w : Wire nIn C.size)
    (hw : w.toNat = j) (key₀ : BMR90Key κ) (k : BMR90WireSeeds n κ nIn C.size)
    (mask : BMR90MaskShares n nIn C.size) (R : BMR90Table C.topology n κ) :
    let k' := Function.update k (h₀, w, !(bmr90ActiveBit C Ieval mask x w)) key₀
    bmr90HybridView C Ieval F I h₀ x j k mask R (fun inp => F key₀ inp) =
      bmr90HybridView C Ieval F I h₀ x j k' mask R (bmr90RealOracle F h₀ k') := by
  intro k'
  let a := bmr90ActiveBit C Ieval mask x
  have hk (p : Fin n) (w' : Wire nIn C.size) (c : Bool)
      (hne : (p, w', c) ≠ (h₀, w, !(bmr90ActiveBit C Ieval mask x w))) :
      k (p, w', c) = k' (p, w', c) := by
    dsimp only [k']
    exact (Function.update_of_ne hne key₀ k).symm
  ext1
  · funext i w' c
    exact hk i.val w' c fun heq => hh₀ ((Prod.mk.inj heq).left ▸ i.property)
  · rfl
  · funext i
    refine Prod.ext (funext fun p => hk p (.input i) _ fun heq => ?_) rfl
    rcases Prod.mk.inj (Prod.mk.inj heq).right with ⟨hweq, hceq⟩
    exact (Bool.not_eq_self _).mp
      ((congrArg (bmr90ActiveBit C Ieval mask x) hweq).symm.trans hceq).symm
  · funext ⟨g, colour⟩
    dsimp only [bmr90HybridView]
    split_ifs with h
    · rfl
    · refine congrArg₂ (· + ·) ?_
        (bmr90HybridMaskRow_congr C F a h₀ j k k' _ _ _ fun i arg _ => ?_)
      · simp only [bmr90PlainRow]
        congr 1
        funext p
        refine hk p (.gate g) _ fun heq => ?_
        rcases Prod.mk.inj (Prod.mk.inj heq).right with ⟨hweq, hceq⟩
        have hr : colour = fun arg => a (C.topology.wires g arg) := funext fun arg =>
          Classical.byContradiction fun hne =>
            h ⟨arg, hne, (hweq ▸ hw) ▸ C.isOrdered_topology g arg⟩
        conv_lhs at hceq =>
          simp only [hr, a, bmr90ActiveBit, add_assoc, BooleanRing.add_self, add_zero]
          dsimp only [Circuit.topology]
          rw [← C.program.trace_gate Ieval x g]
        rw [← hweq] at hceq
        exact (Bool.not_eq_self _).mp hceq.symm
      · split_ifs with ht
        · obtain ⟨rfl, hne, hidx⟩ := ht
          dsimp only at hne
          have hwi : C.topology.wires g arg = w := Wire.toNat_injective (hidx.trans hw.symm)
          simp only [bmr90RealOracle, k', hwi, hwi ▸ Bool.eq_not_of_ne hne, a, Function.update_self]
        · refine congrArg (fun u => F u _) (hk i _ _ fun heq => ?_)
          rcases Prod.mk.inj heq with ⟨hi, hwc⟩
          rcases Prod.mk.inj hwc with ⟨hweq, hceq⟩
          refine ht ⟨hi, fun hc => ?_, hweq ▸ hw⟩
          dsimp only [a] at hc
          dsimp only at hceq
          rw [hc, hweq] at hceq
          exact (Bool.not_eq_self _).mp hceq.symm
  · rfl

private theorem bmr90_eval_realExperiment_reduction [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    {h₀ : Fin n} (hh₀ : h₀ ∉ I) (x : Fin nIn → Bool)
    (D : BMR90View C.topology n κ I → ProbComp Bool) {j : ℕ} (hj : j < nIn + C.size) :
    ProbComp.eval (PRF.realExperiment F (bmr90Reduction C Ieval F I h₀ x D j)) =
      bmr90HybridGame C Ieval F I h₀ x D j := by
  let w : Wire nIn C.size := Wire.ofNat j hj
  have hw : w.toNat = j := Wire.toNat_ofNat j hj
  simp only [PRF.realExperiment, bmr90HybridGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    bmr90_eval_run_reduction, bmr90_hybridView_update C Ieval F I hh₀ x j w hw]
  pmf_hoist (PMF.uniformOfFintype (BMR90MaskShares n nIn C.size))
  congr 1 with mask : 1
  conv_rhs =>
    rw [← Cslib.Probability.PMF.uniformOfFintype_update
      (h₀, w, !(bmr90ActiveBit C Ieval mask x w)) (γ := BMR90Key κ)]
  simp only [pmf_norm]

private def BMR90IsFirstTarget {s : ℕ} (τ : Circuit.Topology nIn nOut s)
    (a : Wire nIn s → Bool) (j : ℕ) (p : Garbling.Slot τ) : Prop :=
  BMR90IsTarget τ a j p.fst p.snd ∧ ∀ arg, BMR90IsTarget τ a j p.fst arg → p.snd ≤ arg

private instance {s : ℕ} (τ : Circuit.Topology nIn nOut s) (a : Wire nIn s → Bool) (j : ℕ)
    (p : Garbling.Slot τ) : Decidable (BMR90IsFirstTarget τ a j p) := by
  unfold BMR90IsFirstTarget
  infer_instance

private def bmr90IdealDelta {s : ℕ} (τ : Circuit.Topology nIn nOut s)
    (a : Wire nIn s → Bool) (j : ℕ) (c : BMR90Table τ n κ) (p : BMR90PRFInput τ n) :
    BMR90Key κ :=
  if ¬ BMR90IsHidden τ a j p.slot.fst ∧ BMR90IsFirstTarget τ a j p.slot then
    match p.target with | some j' => (c p.slot.fst).keys j' | none => fun _ => (c p.slot.fst).bit
  else 0

private lemma bmr90IdealDelta_sum {s : ℕ} (τ : Circuit.Topology nIn nOut s)
    (a : Wire nIn s → Bool) (j : ℕ) {r : Garbling.Row τ} (h : ¬ BMR90IsHidden τ a j r)
    (hr : BMR90IsHidden τ a (j + 1) r) (c : BMR90Table τ n κ) (h₀ : Fin n)
    (slot : Option (Fin n)) :
    (∑ i : Fin n, ∑ arg : Fin (τ.arity r.fst),
      if i = h₀ ∧ BMR90IsTarget τ a j r arg then bmr90IdealDelta τ a j c ⟨⟨r, arg⟩, slot⟩
      else 0) = match slot with | some j' => (c r).keys j' | none => fun _ => (c r).bit := by
  obtain ⟨arg₁, hne₁, _⟩ := hr
  let S := Finset.univ.filter (BMR90IsTarget τ a j r)
  have hS : S.Nonempty := ⟨arg₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne₁,
    Classical.byContradiction fun _ => h ⟨arg₁, hne₁, by omega⟩⟩⟩
  have harg₀ : BMR90IsFirstTarget τ a j ⟨r, S.min' hS⟩ :=
    ⟨(Finset.mem_filter.mp (S.min'_mem hS)).right,
      fun arg ha => S.min'_le arg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩
  rw [Fintype.sum_eq_single h₀ fun i hi => Finset.sum_eq_zero fun _ _ =>
      ite_eq_right fun h0 => (hi h0.left).elim, Fintype.sum_eq_single (S.min' hS)]
  · simp only [bmr90IdealDelta, h, harg₀, harg₀.left, not_false_eq_true, and_self, ↓reduceIte]
  · refine fun arg hne => ite_eq_right_iff.mpr fun h₁ => ?_
    rw [bmr90IdealDelta]
    exact ite_eq_right fun h₂ =>
      (hne (le_antisymm (h₂.right.right _ harg₀.left) (harg₀.right arg h₁.right))).elim

private theorem bmr90_eval_idealExperiment_reduction [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    (h₀ : Fin n) (x : Fin nIn → Bool) (D : BMR90View C.topology n κ I → ProbComp Bool)
    (j : ℕ) :
    ProbComp.eval (PRF.idealExperiment (bmr90Reduction C Ieval F I h₀ x D j)) =
      bmr90HybridGame C Ieval F I h₀ x D (j + 1) := by
  classical
  simp only [PRF.idealExperiment, bmr90HybridGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    bmr90_eval_run_reduction]
  pmf_hoist (PMF.uniformOfFintype (BMR90WireSeeds n κ nIn C.size))
  congr 1 with k : 1
  pmf_hoist (PMF.uniformOfFintype (BMR90MaskShares n nIn C.size))
  congr 1 with mask : 1
  let Ω := (BMR90PRFInput C.topology n → BMR90Key κ) × BMR90Table C.topology n κ
  let a := bmr90ActiveBit C Ieval mask x
  let G (tab : BMR90Table C.topology n κ) : PMF Bool :=
    ProbComp.eval (D { bmr90HybridView C Ieval F I h₀ x j k mask
      (bmr90GarbleTable C F Ieval k mask) (bmr90RealOracle F h₀ k) with table := tab })
  let Tl (ω : Ω) := (bmr90HybridView C Ieval F I h₀ x j k mask ω.snd ω.fst).table
  let Tr (ω : Ω) :=
    (bmr90HybridView C Ieval F I h₀ x (j + 1) k mask ω.snd (bmr90RealOracle F h₀ k)).table
  have hmap (Tfn : Ω → BMR90Table C.topology n κ) :
      ((PMF.uniformOfFintype _).bind fun f => (PMF.uniformOfFintype _).bind fun R =>
        G (Tfn (f, R))) = ((PMF.uniformOfFintype Ω).map Tfn).bind G := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
    simp only [pmf_norm]
  refine (hmap Tl).trans ((congrArg (fun μ => PMF.bind μ G) ?_).trans
    ((PMF.bind_const _ _).symm.trans (hmap Tr)).symm)
  have hshiftL : ∀ c : BMR90Table C.topology n κ, ∃ e : Equiv.Perm Ω,
      ∀ ω r, BMR90IsHidden C.topology a (j + 1) r → Tl (e ω) r = Tl ω r + c r := fun c => by
    let δ := bmr90IdealDelta C.topology a j c
    refine ⟨Equiv.addRight (δ, c), fun ω r hr => ?_⟩
    by_cases h : BMR90IsHidden C.topology a j r
    · simp only [Tl, bmr90HybridView, a, Equiv.coe_addRight, h, ↓reduceIte,
        Ω, Prod.snd_add, Pi.add_apply]
    · simp only [Tl, bmr90HybridView, a, Equiv.coe_addRight, h, ↓reduceIte,
        show (ω + (δ, c)).fst = ω.fst + δ from rfl, bmr90HybridMaskRow, add_assoc]
      let fsum (g : BMR90PRFInput C.topology n → BMR90Key κ) (slot : Option (Fin n)) :=
        ∑ i, ∑ arg, if i = h₀ ∧ BMR90IsTarget C.topology a j r arg then g ⟨⟨r, arg⟩, slot⟩
          else F (k (i, C.topology.wires r.fst arg, r.snd arg)) ⟨⟨r, arg⟩, slot⟩
      have hsum (slot : Option (Fin n)) : fsum (ω.fst + δ) slot = fsum ω.fst slot +
          match slot with | some j' => (c r).keys j' | none => fun _ => (c r).bit := by
        rw [← bmr90IdealDelta_sum C.topology a j h hr c h₀ slot, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ =>
          (Finset.sum_congr rfl fun arg _ => ?_).trans Finset.sum_add_distrib
        split_ifs <;> simp only [Pi.add_apply, add_zero, δ]
      refine congrArg (_ + ·) (BMR90Row.ext (funext fun j' => hsum (some j')) ?_)
      have hb : _ = fsum ω.fst none ⟨0, NeZero.pos κ⟩ + (c r).bit := congrFun (hsum none) _
      simp only [fsum, Finset.sum_apply] at hb
      exact hb
  rw [Cslib.Probability.PMF.uniformOfFintype_map_eq_of_shift (BMR90IsHidden C.topology a (j + 1))
      (bmr90GarbleTable C F Ieval k mask) Tl
      (fun ω r hr => bmr90_hybridView_table_eq_garble C Ieval F I h₀ x k mask ω.snd ω.fst hr)
      hshiftL,
    Cslib.Probability.PMF.uniformOfFintype_map_eq_of_shift (BMR90IsHidden C.topology a (j + 1))
      (bmr90GarbleTable C F Ieval k mask) Tr
      (fun ω r hr => by
        dsimp only [a] at hr
        simp only [Tr, bmr90_hybridView_realOracle, ite_eq_right fun h => hr h])
      fun c => ⟨Equiv.addRight (0, c), fun ω r hr => by
        simp only [Tr, bmr90_hybridView_realOracle, Equiv.coe_addRight, Ω, Prod.snd_add,
          Pi.add_apply, ite_eq_left (show BMR90IsHidden _ (bmr90ActiveBit _ _ _ _) _ _ from hr)]⟩]

/-- **Concrete single-instance semi-honest privacy of the BMR '90 garbled table**: an
intermediate step (not an asymptotic `PseudorandomFunction` / `MPC.Protocol` theorem; tracked in
#13567 and #5293), modeled on `Cslib.Crypto.Garbling.advantage_realGame_simGame_le`. For fixed
circuit `C`, input `x`, proper coalition `I` (`∃ h₀ ∉ I`), and distinguisher `D`, the
distinguishing advantage between the trusted-dealer real view and the simulator is bounded by the
sum over the `nIn + C.size` wire indices of the PRF advantage of `bmr90Reduction` against `F`. -/
theorem bmr90_semiHonest_privacy_le_sum [NeZero κ] (C : Circuit σ nIn nOut)
    (Ieval : Interpretation σ Bool) (F : BMR90PRF n κ C.topology) (I : Finset (Fin n))
    {h₀ : Fin n} (hh₀ : h₀ ∉ I) (x : Fin nIn → Bool)
    (D : BMR90View C.topology n κ I → ProbComp Bool) :
    Game.advantage (bmr90RealGame C Ieval F I x D) (bmr90SimGame C Ieval F I x D) ≤
      ∑ j ∈ Finset.range (nIn + C.size),
        PRF.advantage F (bmr90Reduction C Ieval F I h₀ x D j) := by
  rw [← bmr90_hybridGame_zero C Ieval F I h₀ x D,
    ← bmr90_hybridGame_of_le C Ieval F I hh₀ x D le_rfl]
  refine (Game.advantage_hybrid_le_sum _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [PRF.advantage, bmr90_eval_realExperiment_reduction C Ieval F I hh₀ x D hj,
    bmr90_eval_idealExperiment_reduction]

end Privacy

end Cslib.Crypto.Protocols.MPC
