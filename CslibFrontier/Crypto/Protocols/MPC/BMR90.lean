/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.Garbling.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Tactic.TotalDegree

/-!
# BMR '90 Multiparty Garbled-Table and Degree-3 Polynomial Steps

Formalizes intermediate multiparty garbled-table, 0-round local evaluation, degree-3 row-polynomial,
and trusted-dealer view/simulator building blocks after the Beaver–Micali–Rogaway constant-round
MPC construction [BeaverMicaliRogaway1990], extending Yao's garbled-circuit framework [Yao1986]
over `Cslib.Circuits.Circuit`.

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
  shares, nor does it prove computational PRF-reduction bounds (`bmr90Reduction`) or asymptotic
  `PseudorandomFunction` / `ProtocolFamily.SemiHonestSecure` security with `IsOraclePPT` reduction
  witnesses. Those milestones are deferred to #13567 and #5293.
* **0-round local evaluation (`bmr90Eval_correct`)**: reuses `Cslib.Circuits.Circuit`,
  `Garbling.Row`, `Garbling.Slot`, `Garbling.decode`, and `Cslib.Circuits.IsLocal` over arbitrary
  signatures and interpretations.
* **Depth-independent degree-3 garbling (`bmr90GarbleRowKeyPoly_totalDegree`,
  `bmr90_garbleRow_eval_keyPoly`, `bmr90_garbleRow_eval_signalPoly`)**: expresses every garbled
  row bit of a `Boolean.signature` circuit as an explicit polynomial over `ZMod 2` of total degree
  at most `3` (`≤ 2` for the signal bit) in parties' locally computable values `(mask, k, F(k))`,
  independent of circuit depth; interactive BGW realization over characteristic-2 extension fields
  is tracked in #13567.
* **Trusted-dealer view and simulator definitions (`bmr90RealView`, `bmr90RealGame`,
  `bmr90SimViewOf`, `bmr90Sim`, `bmr90SimGame`, `bmr90Eval_simViewOf`)**: defines the real and
  simulated coalition views and proves simulator evaluation correctness (`bmr90Eval_simViewOf`); the
  concrete PRF hybrid reduction and `Game.advantage` bound against proper coalitions are deferred to
  #13567 and #5293.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BMR90Key`, `BMR90SuperKey`, `BMR90WireSeeds`, `BMR90MaskShares`,
  `BMR90WireBits`, `BMR90Row`, `BMR90PRFInput`, `BMR90PRF`, `BMR90Table`: wire keys, uncurried
  seeds, mask shares, garbled row/PRF-domain structures, and tables over `Garbling.Row` /
  `Garbling.Slot`.
* `Cslib.Crypto.Protocols.MPC.bmr90TotalMask`, `bmr90MaskRow`, `bmr90PlainRow`,
  `bmr90GarbleTable`, `bmr90ActiveBit`, `bmr90ActiveKey`, `bmr90EvalStep`, `bmr90Evaluate`,
  `bmr90Eval`: multiparty garbled tables and 0-round local evaluation.
* `Cslib.Crypto.Protocols.MPC.BMR90LocalVar`, `bmr90BoolOpPoly`, `bmr90ChiPoly`,
  `bmr90GarbleRowKeyPoly`, `bmr90GarbleRowSignalPoly`, `bmr90LocalKeyAssign`,
  `bmr90LocalSignalAssign`: explicit depth-independent degree-`≤ 3` polynomials over `ZMod 2` for
  `Boolean.Op` gates and local assignments.
* `Cslib.Crypto.Protocols.MPC.BMR90View`, `bmr90RealView`, `bmr90RealGame`, `bmr90SimViewOf`,
  `bmr90Sim`, `bmr90SimGame`: semi-honest coalition views, simulator, and security games.

## Main results

* `Cslib.Crypto.Protocols.MPC.isLocal_bmr90EvalStep`, `bmr90EvalStep_active`,
  `bmr90Eval_correct`, `bmr90Eval_simViewOf`: locality, exact 0-round local evaluation of
  `C.eval I x`, and simulator output decoding on ordered topologies.
* `Cslib.Crypto.Protocols.MPC.bmr90GarbleRowKeyPoly_totalDegree`,
  `bmr90GarbleRowSignalPoly_totalDegree`, `bmr90_garbleRow_eval_keyPoly`,
  `bmr90_garbleRow_eval_signalPoly`: degree-`≤ 3` / `≤ 2` polynomial bounds and exact evaluation
  identities for `Boolean.signature` circuits.

## References

* [D. Beaver, S. Micali, and P. Rogaway, *The Round Complexity of Secure
  Protocols*][BeaverMicaliRogaway1990], STOC 1990, pp. 503–513.
* [A. C.-C. Yao, *How to Generate and Exchange Secrets*][Yao1986], FOCS 1986, pp. 162–167.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.BitString Cslib.Circuits Cslib.Crypto Cslib.Probability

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

private def BMR90Row.equiv (n κ : ℕ) : BMR90Row n κ ≃ BMR90SuperKey n κ × ZMod 2 where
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

@[simp] theorem BMR90Row.add_keys {n κ : ℕ} (a b : BMR90Row n κ) :
    (a + b).keys = a.keys + b.keys := rfl

@[simp] theorem BMR90Row.add_bit {n κ : ℕ} (a b : BMR90Row n κ) :
    (a + b).bit = a.bit + b.bit := rfl

instance (n κ : ℕ) : AddCommGroup (BMR90Row n κ) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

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

private lemma bmr90Row_add_cancel_right {n κ : ℕ} (a b : BMR90Row n κ) :
    (a + b) + b = a := by
  ext j d
  · simp [add_assoc, CharTwo.add_self_eq_zero]
  · simp [add_assoc, CharTwo.add_self_eq_zero]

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

/-- Full BMR '90 garbled table for circuit `C`. -/
@[expose] def bmr90GarbleTable [NeZero κ] (C : Circuit σ nIn nOut) (F : BMR90PRF n κ C.topology)
    (Ieval : Interpretation σ Bool) (k : BMR90WireSeeds n κ nIn C.size)
    (mask : BMR90MaskShares n nIn C.size) : BMR90Table C.topology n κ :=
  fun r => bmr90PlainRow C Ieval k mask r + bmr90MaskRow F k r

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
    dsimp only [bmr90EvalStep, bmr90GarbleTable]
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
    refine Prod.ext (congrArg BMR90Row.keys htr) ?_
    exact (congrArg (fun u : BMR90Row n κ => bitEquiv u.bit) htr).trans
      (by
        rw [← bitEquiv_symm_apply]
        exact bitEquiv.apply_symm_apply _)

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
    bmr90TotalMask, ← bitEquiv_symm_apply]
  simp only [← map_sum bitEquiv.symm, ← map_add bitEquiv.symm]
  congr 3
  funext arg
  exact bitEquiv.apply_symm_apply _

/-- **Polynomial evaluation for garbled row key shares** (algebraic step after
[BeaverMicaliRogaway1990], tracked toward interactive `MPC.Protocol` garbling in #13567):
evaluating `bmr90GarbleRowKeyPoly` on party-local values reproduces
`(bmr90GarbleTable ... ⟨g, colour⟩).keys j b`. -/
theorem bmr90_garbleRow_eval_keyPoly {n κ nIn nOut : ℕ} [NeZero κ]
    (circ : Circuit Boolean.signature nIn nOut) (F : BMR90PRF n κ circ.topology)
    (k : BMR90WireSeeds n κ nIn circ.size) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (circ.topology.arity g) → Bool) (j : Fin n) (b : Fin κ) :
    eval (bmr90LocalKeyAssign circ F k mask g colour j b)
        (bmr90GarbleRowKeyPoly n (circ.program.lines g).op colour) =
      (bmr90GarbleTable circ F Boolean.interpretation k mask ⟨g, colour⟩).keys j b := by
  have hchi := bmr90ChiPoly_eval_of_masks circ mask g colour
    (bmr90LocalKeyAssign circ F k mask g colour j b) (fun _ _ => rfl) (fun _ => rfl)
  simp only [bmr90GarbleRowKeyPoly, map_add, map_mul, map_sum, eval_X, hchi, bmr90GarbleTable,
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
  · simp only [bitVal, ↓reduceIte, one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **Polynomial evaluation for the garbled row signal bit** (algebraic step after
[BeaverMicaliRogaway1990]): evaluating `bmr90GarbleRowSignalPoly` on party-local values reproduces
`(bmr90GarbleTable ... ⟨g, colour⟩).bit`. -/
theorem bmr90_garbleRow_eval_signalPoly {n κ nIn nOut : ℕ} [NeZero κ]
    (circ : Circuit Boolean.signature nIn nOut) (F : BMR90PRF n κ circ.topology)
    (k : BMR90WireSeeds n κ nIn circ.size) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (circ.topology.arity g) → Bool) :
    eval (bmr90LocalSignalAssign circ F k mask g colour)
        (bmr90GarbleRowSignalPoly n (circ.program.lines g).op colour) =
      (bmr90GarbleTable circ F Boolean.interpretation k mask ⟨g, colour⟩).bit := by
  have hchi := bmr90ChiPoly_eval_of_masks circ mask g colour
    (bmr90LocalSignalAssign circ F k mask g colour) (fun _ _ => rfl) (fun _ => rfl)
  simp only [bmr90GarbleRowSignalPoly, map_add, map_sum, eval_X, hchi, bmr90GarbleTable,
    BMR90Row.add_bit, bmr90PlainRow, bmr90MaskRow, bmr90LocalSignalAssign, add_comm]
  rfl

end DegreeThree

/-! ### 4. Views, Simulator, and Trusted-Dealer Games -/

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
      exact Prod.ext rfl (by
        change bitEquiv (bitVal (ZMod 2) _) = _
        rw [← bitEquiv_symm_apply]
        exact bitEquiv.apply_symm_apply _)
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

end Privacy

end Cslib.Crypto.Protocols.MPC
