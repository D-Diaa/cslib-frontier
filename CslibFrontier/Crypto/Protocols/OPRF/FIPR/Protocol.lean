/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.Ideal
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Module.ZMod

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.ZMod.Units

/-!
# Freedman–Ishai–Pinkas–Reingold (2005) OT-Hybrid OPRF Protocol

Formalizes the Naor–Reingold-based semi-honest oblivious pseudorandom function (OPRF) protocol
motivated by [FreedmanIshaiPinkasReingold2005] over a `ZMod q`-module `(G, g)` in the batch-OT,
single-transfer OT, and group-OT hybrid models (reusing `bitToGroup`, `groupToBit`, and
`groupToBit_leftInverse` from `CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge`):

1. **Unit-exponent Naor–Reingold evaluation** (`NRUnitKey`, `nrUnitExp`, `nrUnitEval`): restricts
   bit-position exponents to `(ZMod q)ˣ` while keeping `α₀ : ZMod q` unrestricted so multiplicative
   blinding masks invert unconditionally without assuming `q` prime.
2. **Batch-OT and sequential-OT OPRF** (`fiprOPRFBatchProtocol`, `fiprOPRFSeqOTProtocol`):
   unconditional correctness (`evalWith_fiprOPRFBatch`) and exact zero-error semi-honest privacy
   across all four static coalitions in `batchOTWorld L (ZMod q)ˣ` and `otWorld (ZMod q)ˣ`.
3. **Computable bit-decomposition OT bridge** (`encodedBitOTOfGroupOT`, `bitsToNat`,
   `zmodUnitsToBits`, `bitsToZModUnits`, `zmodUnitsOTOfGroupOT`, `fiprOPRFGroupOTProtocol`):
   reduces `otFunctionality (ZMod q)ˣ` to `B` sequential calls to `otSpec G` whenever `q ≤ 2 ^ B`
   and `g ≠ 0` using `ZMod.unitOfCoprime` (computable, zero `Classical.choose`), yielding exact
   zero-error semi-honest privacy in `otWorld G` with `L * B` oracle rounds.

## Scope and modeling boundaries

* **Semi-honest OT-hybrid security.** All results here are exact `PMF` distributional identities
  in the static semi-honest model of `CslibFrontier.Crypto.Protocols.MPC` across all four
  coalitions `I : Finset (Fin 2)` with unrestricted `ProbComp` simulators (no `IsPPTOn` efficiency
  certificates).
* **Exact uniform unit blinding.** `fiprOPRFBatchProtocol` draws sender blinding coins uniformly
  from `Fin L → (ZMod q)ˣ` via `ProbComp.uniform`. Plain-model DDH-OT instantiations follow in
  `CslibFrontier.Crypto.Protocols.OPRF.FIPR.DDHOT`, and pseudorandomness of `NRUnitKey` under DDH
  follows in `CslibFrontier.Crypto.Protocols.OPRF.FIPR.PRF`.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.NRUnitKey`, `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitExp`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitEval`: unit-exponent Naor–Reingold key space, exponent
  product, and group evaluation.
* `Cslib.Crypto.Protocols.OPRF.FIPR.fiprBatchOTSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.FIPRCoins`, `Cslib.Crypto.Protocols.OPRF.FIPR.fiprCoinsOf`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.unitsProdScalar`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.unitsProdInvScalar`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprMaskedUnits`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprSenderMsg`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprReceived`: blinding, transcript, and coin combinators for
  the batch-OT OPRF protocol.
* `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFBatchProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFBatchSim`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFSeqOTProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFSeqOTSim`: batch-OT and sequential-OT FIPR OPRF
  protocols and all-coalition simulators.
* `Cslib.Crypto.Protocols.OPRF.FIPR.encodedBitOTRoundAns`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.encodedBitOTOfGroupOT`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.encodedBitOTOfGroupOTSim`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.bitsToNat`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.zmodUnitsToBits`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.bitsToZModUnits`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.zmodUnitsOTOfGroupOT`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.zmodUnitsOTOfGroupOTSim`: computable bit-decomposition OT
  reduction from `(ZMod q)ˣ`-OT to `otSpec G`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFGroupOTSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFGroupOTProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFGroupOTSim`: `otSpec G`-hybrid FIPR OPRF protocol and
  all-coalition simulator.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.evalWith_fiprOPRFBatch`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_fiprOPRFBatch`: exact execution law
  and zero-error semi-honest privacy in `batchOTWorld L (ZMod q)ˣ`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_fiprOPRFSeqOT`: zero-error
  semi-honest privacy in `otWorld (ZMod q)ˣ`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.evalWith_encodedBitOTOfGroupOT`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_encodedBitOTOfGroupOT`: exact law and
  zero-error privacy of the generic bit-decomposition OT bridge.
* `Cslib.Crypto.Protocols.OPRF.FIPR.bitsToZModUnits_leftInverse`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_zmodUnitsOTOfGroupOT`: round-trip
  correctness and zero-error privacy of the `(ZMod q)ˣ`-OT bridge when `q ≤ 2 ^ B` and `g ≠ 0`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.oracleRounds_fiprOPRFGroupOTSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_fiprOPRFGroupOT`: exact `L * B` OT
  round count and zero-error semi-honest privacy of `fiprOPRFGroupOTProtocol` in `otWorld G`.

## References

* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
* [M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Journal of the ACM 51(2), 2004, pp. 231–262.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability

/-! ### Unit-exponent Naor–Reingold evaluation and batch-OT FIPR protocol -/

/-- Unit-exponent Naor–Reingold key space `ZMod q × (Fin L → (ZMod q)ˣ)` used by the FIPR OPRF. -/
abbrev NRUnitKey (q L : ℕ) : Type := ZMod q × (Fin L → (ZMod q)ˣ)

/-- Unit-exponent Naor–Reingold exponent product `k.1 * ∏ i, if x i then (k.2 i : ZMod q) else 1`.
-/
@[expose] def nrUnitExp {q L : ℕ} (k : NRUnitKey q L) (x : BitString L) : ZMod q :=
  k.1 * ∏ i : Fin L, if x i then (k.2 i : ZMod q) else 1

/-- Unit-exponent Naor–Reingold evaluation `nrUnitExp k x • g`. -/
@[expose] def nrUnitEval {G : Type} [AddCommGroup G] {q L : ℕ} [Module (ZMod q) G]
    (g : G) (k : NRUnitKey q L) (x : BitString L) : G :=
  nrUnitExp k x • g

/-- Schedule of the FIPR OPRF protocol in the `batchOTSpec L (ZMod q)ˣ`-hybrid model. -/
abbrev fiprBatchOTSchedule (G : Type) (q L : ℕ) : Schedule 2 (batchOTSpec L (ZMod q)ˣ) :=
  [.oracle () (Function.Embedding.refl (Fin 2)), .message 0 1 G]

/-- Private coin types of the FIPR OPRF: sender draws `r : Fin L → (ZMod q)ˣ`, receiver `()`. -/
abbrev FIPRCoins (q L : ℕ) : Fin 2 → Type
  | ⟨0, _⟩ => Fin L → (ZMod q)ˣ
  | ⟨1, _⟩ => Unit

/-- Pack sender blinding coins `r` and empty receiver coins into `(i : Fin 2) → FIPRCoins q L i`.
-/
@[expose] def fiprCoinsOf {q L : ℕ} (r : Fin L → (ZMod q)ˣ) : (i : Fin 2) → FIPRCoins q L i
  | ⟨0, _⟩ => r
  | ⟨1, _⟩ => ()

/-- Blinding product `(∏ j, z j : (ZMod q)ˣ)` as a scalar in `ZMod q`. -/
@[expose] def unitsProdScalar {q L : ℕ} (z : Fin L → (ZMod q)ˣ) : ZMod q :=
  ((∏ j : Fin L, z j : (ZMod q)ˣ) : ZMod q)

/-- Inverse blinding product `((∏ j, z j)⁻¹ : (ZMod q)ˣ)` as a scalar in `ZMod q`. -/
@[expose] def unitsProdInvScalar {q L : ℕ} (z : Fin L → (ZMod q)ˣ) : ZMod q :=
  (((∏ j : Fin L, z j)⁻¹ : (ZMod q)ˣ) : ZMod q)

/-- Masked receiver OT values `z j = r j * (if x j then k.2 j else 1)` in `(ZMod q)ˣ`. -/
@[expose] def fiprMaskedUnits {q L : ℕ} (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ)
    (x : BitString L) : Fin L → (ZMod q)ˣ :=
  fun j => if x j then r j * k.2 j else r j

/-- Sender's round-2 group element `(k.1 * (∏ j, r j)⁻¹) • g`. -/
@[expose] def fiprSenderMsg {G : Type} [AddCommGroup G] {q L : ℕ} [Module (ZMod q) G]
    (g : G) (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ) : G :=
  (k.1 * unitsProdInvScalar r) • g

/-- Received transcript of party `i` along `fiprBatchOTSchedule G q L`. -/
@[expose] def fiprReceived {G : Type} {q L : ℕ} (z : Fin L → (ZMod q)ˣ) (h : G) (i : Fin 2) :
    (fiprBatchOTSchedule G q L).Received i :=
  (Round.deliverOracle (spec := batchOTSpec L (ZMod q)ˣ) (op := ()) (Function.Embedding.refl _)
      (Fin.cases (motive := (batchOTSpec L (ZMod q)ˣ).Answer ()) () (fun _ => z)) i,
    (Round.deliverMessage (spec := batchOTSpec L (ZMod q)ˣ) (sender := 0) (receiver := 1) h i, ()))

private theorem fipr_prod_masked {q L : ℕ} (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ)
    (x : BitString L) :
    (∏ j : Fin L, fiprMaskedUnits k r x j) =
      (∏ j : Fin L, r j) * ∏ j : Fin L, if x j then k.2 j else 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by cases hx : x j <;> simp [fiprMaskedUnits, hx]

private theorem fipr_prod_key_val {q L : ℕ} (k : NRUnitKey q L) (x : BitString L) :
    (((∏ j : Fin L, if x j then k.2 j else 1 : (ZMod q)ˣ) : ZMod q)) =
      ∏ i : Fin L, if x i then (k.2 i : ZMod q) else 1 := by
  change (Units.coeHom (ZMod q)) (∏ j : Fin L, if x j then k.2 j else 1) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by cases x j <;> simp

private theorem fipr_correctness_scalar {q L : ℕ} (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ)
    (x : BitString L) :
    unitsProdScalar (fiprMaskedUnits k r x) * (k.1 * unitsProdInvScalar r) = nrUnitExp k x := by
  unfold unitsProdScalar unitsProdInvScalar nrUnitExp
  have hprod : (∏ j : Fin L, fiprMaskedUnits k r x j) * (∏ j : Fin L, r j)⁻¹ =
      ∏ j : Fin L, if x j then k.2 j else 1 := by
    rw [fipr_prod_masked, mul_right_comm, mul_inv_cancel, one_mul]
  rw [← fipr_prod_key_val, ← hprod, Units.val_mul]
  ring

private theorem fipr_senderMsg_eq_inv_smul_eval {G : Type} [AddCommGroup G] {q L : ℕ}
    [Module (ZMod q) G] (g : G) (k : NRUnitKey q L) (r : Fin L → (ZMod q)ˣ) (x : BitString L) :
    fiprSenderMsg g k r = unitsProdInvScalar (fiprMaskedUnits k r x) • nrUnitEval g k x := by
  unfold fiprSenderMsg nrUnitEval unitsProdInvScalar nrUnitExp
  rw [smul_smul, ← fipr_prod_key_val]
  congr 1
  have hprod : (∏ j : Fin L, fiprMaskedUnits k r x j)⁻¹ *
      (∏ j : Fin L, if x j then k.2 j else 1) = (∏ j : Fin L, r j)⁻¹ := by
    rw [fipr_prod_masked, mul_inv_rev, mul_comm (∏ j : Fin L, if x j then k.2 j else 1)⁻¹,
      mul_assoc, inv_mul_cancel, mul_one]
  rw [← hprod, Units.val_mul]
  ring

section FIPRProtocol

variable {G : Type} [AddCommGroup G] (g : G) (q L : ℕ) [NeZero q] [Module (ZMod q) G]

/-- FIPR OPRF protocol ([FreedmanIshaiPinkasReingold2005]) in the
`batchOTSpec L (ZMod q)ˣ`-hybrid model. -/
@[expose] noncomputable def fiprOPRFBatchProtocol :
    Protocol 2 (batchOTSpec L (ZMod q)ˣ) (fiprBatchOTSchedule G q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Query ()) (FIPRCoins q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Answer ()) where
  sampleCoins := fun i => match i with
    | ⟨0, _⟩ => ProbComp.uniform (Fin L → (ZMod q)ˣ)
    | ⟨1, _⟩ => pure ()
  steps :=
    Steps.oracle (spec := batchOTSpec L (ZMod q)ˣ) (op := ())
      (parties := Function.Embedding.refl (Fin 2))
      (fun s => match s with
        | ⟨0, _⟩ => fun ⟨(_, kUnits), r⟩ j b => if b then r j * kUnits j else r j
        | ⟨1, _⟩ => fun ⟨x, _⟩ => x)
      (Steps.message (sender := (0 : Fin 2)) (receiver := (1 : Fin 2)) (Msg := G)
        (fun ⟨⟨k, r⟩, _⟩ => fiprSenderMsg g k r)
        (Steps.done fun i => match i with
          | ⟨0, _⟩ => fun _ => ()
          | ⟨1, _⟩ => fun ⟨⟨_, ot⟩, msg⟩ => unitsProdScalar (ot 1 rfl) • msg rfl))

/-- Exact execution law and unconditional correctness of `fiprOPRFBatchProtocol` in
`batchOTWorld L (ZMod q)ˣ` (no primality or nonzero-key assumptions). -/
theorem evalWith_fiprOPRFBatch
    (x : (i : Fin 2) → (oprfSpec (NRUnitKey q L) (BitString L) G).Query () i) :
    (fiprOPRFBatchProtocol g q L).evalWith (batchOTWorld L (ZMod q)ˣ) x =
      (PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).map fun r =>
        (fun i => ⟨x i, fiprCoinsOf r i,
            fiprReceived (fiprMaskedUnits (x 0) r (x 1)) (fiprSenderMsg g (x 0) r) i⟩,
          oprfAnswer (nrUnitEval g) x) := by
  have hfin : ∀ i : Fin 2, Finite (FIPRCoins q L i) := fun i => by
    fin_cases i
    · change Finite (Fin L → (ZMod q)ˣ)
      infer_instance
    · change Finite Unit
      infer_instance
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (fiprOPRFBatchProtocol g q L).sampleCoins) =
      (PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).map fiprCoinsOf := by
    ext c
    have hc : c = fiprCoinsOf (c 0) := by
      funext i
      fin_cases i
      · rfl
      · cases c 1
        rfl
    rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
    change (ProbComp.eval (ProbComp.uniform (Fin L → (ZMod q)ˣ))) (c 0) *
        (ProbComp.eval (pure () : ProbComp Unit)) (c 1) = _
    have hc1 : c 1 = () := by
      cases c 1
      rfl
    rw [ProbComp.eval_uniform, ProbComp.eval_pure, hc1, PMF.pure_apply, ite_eq_left rfl, mul_one,
      tsum_eq_single (c 0)]
    · rw [ite_eq_left hc]
    · intro r hr
      exact ite_eq_right fun h => hr (congrFun h 0).symm
  rw [hpi, PMF.bind_map, PMF.map]
  congr 1
  funext r
  have hsteps : (fiprOPRFBatchProtocol g q L).steps.evalWith (batchOTWorld L (ZMod q)ˣ)
        (fun i => (x i, fiprCoinsOf r i)) =
      PMF.pure (fiprReceived (fiprMaskedUnits (x 0) r (x 1)) (fiprSenderMsg g (x 0) r)) := by
    dsimp only [fiprOPRFBatchProtocol]
    rw [Steps.evalWith_oracle]
    simp only [batchOTWorld, ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_message,
      Steps.evalWith_done, PMF.pure_map]
    refine congrArg PMF.pure (funext fun i =>
      Prod.ext (Round.received_oracle_ext fun s _ => by fin_cases s <;> rfl) rfl)
  dsimp only [Function.comp_def]
  rw [hsteps, PMF.pure_map]
  congr 1
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  · rfl
  · change unitsProdScalar (fiprMaskedUnits (x 0) r (x 1)) •
        (((x 0).1 * unitsProdInvScalar r) • g) = nrUnitExp (x 0) (x 1) • g
    rw [smul_smul]
    exact congrArg (· • g) (fipr_correctness_scalar (x 0) r (x 1))

/-- Exact all-coalition simulator for `fiprOPRFBatchProtocol` covering all four coalitions. -/
@[expose] noncomputable def fiprOPRFBatchSim (I : Finset (Fin 2)) :
    CoalitionSimulator (fiprBatchOTSchedule G q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Query ()) (FIPRCoins q L)
      ((oprfSpec (NRUnitKey q L) (BitString L) G).Answer ()) I :=
  if h1 : I = {1} then
    h1 ▸ fun xI yI => ProbComp.uniform (Fin L → (ZMod q)ˣ) >>= fun z =>
      let y : G := yI ⟨1, by simp⟩
      pure fun i => ⟨xI i, fiprCoinsOf z i.val, fiprReceived z (unitsProdInvScalar z • y) i.val⟩
  else if h0 : I = {0} then
    h0 ▸ fun xI _ => ProbComp.uniform (Fin L → (ZMod q)ˣ) >>= fun r =>
      pure fun i => ⟨xI i, fiprCoinsOf r i.val, fiprReceived (fun _ => 1) 0 i.val⟩
  else if hu : I = Finset.univ then
    hu ▸ fun xI _ => ProbComp.uniform (Fin L → (ZMod q)ˣ) >>= fun r =>
      let k := xI ⟨0, Finset.mem_univ _⟩
      let xv := xI ⟨1, Finset.mem_univ _⟩
      pure fun i => ⟨xI i, fiprCoinsOf r i.val,
        fiprReceived (fiprMaskedUnits k r xv) (fiprSenderMsg g k r) i.val⟩
  else
    (show I = ∅ by revert I h1 h0 hu; decide) ▸ fun _ _ => pure fun i => nomatch i.property

/-- Exact zero-error semi-honest privacy of `fiprOPRFBatchProtocol` in `batchOTWorld L (ZMod q)ˣ`
for all four static coalitions `I : Finset (Fin 2)` ([FreedmanIshaiPinkasReingold2005]). -/
theorem perfectSemiHonestPrivate_fiprOPRFBatch :
    PerfectSemiHonestPrivate (fiprOPRFBatchProtocol g q L)
      (batchOTWorld L (ZMod q)ˣ) (oprfFunctionality (nrUnitEval g))
      (fiprOPRFBatchSim g q L) := by
  intro I x
  have hI : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = Finset.univ := by
    revert I
    decide
  rcases hI with rfl | rfl | rfl | rfl <;>
    rw [eval_idealJoint, Protocol.realJoint, evalWith_fiprOPRFBatch] <;>
    dsimp only [oprfFunctionality, Functionality.ofDeterministic, fiprOPRFBatchSim]
  · rw [dite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ {1}),
      dite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ {0}),
      dite_eq_right (by decide : (∅ : Finset (Fin 2)) ≠ Finset.univ)]
    simp only [pmf_norm]
    have hconst : (fun r => Prod.map (∅ : Finset (Fin 2)).restrict id
        (fun i => (⟨x i, fiprCoinsOf r i,
          fiprReceived (fiprMaskedUnits (x 0) r (x 1)) (fiprSenderMsg g (x 0) r) i⟩ :
          PartyView _ _ _ i), oprfAnswer (nrUnitEval g) x)) =
        fun _ => ((fun i : (∅ : Finset (Fin 2)) => nomatch i.property),
          oprfAnswer (nrUnitEval g) x) :=
      funext fun _ => Prod.ext (funext fun i => nomatch i.property) rfl
    simp only [hconst, PMF.map, Function.comp_def, PMF.bind_const]
  · rw [dite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ {1}), dite_eq_left rfl]
    simp only [pmf_norm, ProbComp.eval_uniform, PMF.map, Function.comp_def]
    congr 1
    funext r
    refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
    obtain rfl : i = 0 := Finset.mem_singleton.mp hi
    refine PartyView.ext rfl rfl (Prod.ext (Round.received_oracle_ext fun s hs => ?_)
      (Prod.ext (Round.received_message_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _) rfl))
    fin_cases s
    · rfl
    · simp at hs
  · rw [dite_eq_left rfl]
    simp only [pmf_norm, ProbComp.eval_uniform, PMF.map, Function.comp_def]
    symm
    relabel_uniform (fun r : Fin L → (ZMod q)ˣ => fiprMaskedUnits (x 0) r (x 1)) with z
    · intro r₁ r₂ h
      funext j
      have hj := congrFun h j
      cases hx : x 1 j <;> simp only [fiprMaskedUnits, hx, ↓reduceIte, Bool.false_eq_true] at hj
      · exact hj
      · exact mul_right_cancel hj
    · refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
      obtain rfl : i = 1 := Finset.mem_singleton.mp hi
      refine PartyView.ext rfl rfl ?_
      change fiprReceived (fiprMaskedUnits (x 0) z (x 1)) (fiprSenderMsg g (x 0) z) 1 =
        fiprReceived (fiprMaskedUnits (x 0) z (x 1))
          (unitsProdInvScalar (fiprMaskedUnits (x 0) z (x 1)) • nrUnitEval g (x 0) (x 1)) 1
      rw [fipr_senderMsg_eq_inv_smul_eval g (x 0) z (x 1)]
  · rw [dite_eq_right (by decide : (Finset.univ : Finset (Fin 2)) ≠ {1}),
      dite_eq_right (by decide : (Finset.univ : Finset (Fin 2)) ≠ {0}), dite_eq_left rfl]
    simp only [pmf_norm, ProbComp.eval_uniform, PMF.map, Function.comp_def]
    rfl

/-- FIPR OPRF protocol in the single-transfer `otSpec (ZMod q)ˣ`-hybrid model. -/
@[expose] noncomputable def fiprOPRFSeqOTProtocol :=
  (fiprOPRFBatchProtocol g q L).compose (fun _ => seqBatchOT L (ZMod q)ˣ)

/-- All-coalition simulator for `fiprOPRFSeqOTProtocol`. -/
@[expose] noncomputable def fiprOPRFSeqOTSim (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFBatchProtocol g q L) (fiprOPRFBatchSim g q L I)
    (fun _ => seqBatchOTSim L (ZMod q)ˣ)

/-- Exact zero-error semi-honest privacy of `fiprOPRFSeqOTProtocol` in `otWorld (ZMod q)ˣ`. -/
theorem perfectSemiHonestPrivate_fiprOPRFSeqOT :
    PerfectSemiHonestPrivate (fiprOPRFSeqOTProtocol g q L)
      (otWorld (ZMod q)ˣ) (oprfFunctionality (nrUnitEval g)) (fiprOPRFSeqOTSim g q L) :=
  (perfectSemiHonestPrivate_fiprOPRFBatch g q L).compose
    (fun _ => perfectSemiHonestPrivate_seqBatchOT L (ZMod q)ˣ)

end FIPRProtocol

/-! ### Computable bit-decomposition OT bridge `(ZMod q)ˣ`-OT → `otSpec G` -/

/-- Per-round `otSpec G` answer of party `i` corresponding to ideal `OTOut M i` value `y`. -/
@[expose] def encodedBitOTRoundAns {G M : Type} [Zero G] (g : G) {B : ℕ} (enc : M → BitString B)
    (i : Fin 2) (y : OTOut M i) (j : Fin B) : OTOut G i :=
  Fin.cases (motive := fun i => OTOut M i → OTOut G i)
    (fun _ => ()) (fun _ m => (bitToGroup g (enc m j) : G)) i y

/-- Realize `otFunctionality M` from `B` sequential calls to `otSpec G` via a split bit encoding
`(enc, dec)`. -/
@[expose] def encodedBitOTOfGroupOT {G M : Type} [Zero G] [DecidableEq G] (g : G) (B : ℕ)
    (enc : M → BitString B) (dec : BitString B → M) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule B G) (OTIn M) (fun _ => Unit) (OTOut M) where
  sampleCoins _ := pure ()
  steps := seqOTSteps B
    (fun j s => Fin.cases (motive := fun s => OTIn M s × Unit → OTIn G s)
      (fun ⟨(m₀, m₁), _⟩ => (bitToGroup g (enc m₀ j), bitToGroup g (enc m₁ j)))
      (fun _ ⟨b, _⟩ => b) s)
    (fun s => Fin.cases (motive := fun s => OTIn M s × Unit → (Fin B → OTOut G s) → OTOut M s)
      (fun _ _ => ()) (fun _ _ ans => dec fun j => groupToBit g (ans j)) s)

/-- Exact all-coalition simulator for `encodedBitOTOfGroupOT`. -/
@[expose] def encodedBitOTOfGroupOTSim {G M : Type} [Zero G] (g : G) (B : ℕ)
    (enc : M → BitString B) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule B G) (OTIn M) (fun _ => Unit) (OTOut M) I :=
  fun xI yI => pure fun i =>
    ⟨xI i, (), seqOTReceived B i.val (encodedBitOTRoundAns g enc i.val (yI i))⟩

/-- Exact execution law of `encodedBitOTOfGroupOT` in `otWorld G`. -/
theorem evalWith_encodedBitOTOfGroupOT {G M : Type} [Zero G] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (B : ℕ) (enc : M → BitString B) (dec : BitString B → M) (hinv : Function.LeftInverse dec enc)
    (x : (i : Fin 2) → OTIn M i) :
    (encodedBitOTOfGroupOT g B enc dec).evalWith (otWorld G) x =
      PMF.pure (fun i => ⟨x i, (), seqOTReceived B i
        (encodedBitOTRoundAns g enc i (otOutputs x i))⟩, otOutputs x) := by
  have hq : ∀ i j, otOutputs (fun s =>
      Fin.cases (motive := fun s => OTIn M s × Unit → OTIn G s)
        (fun ⟨(m₀, m₁), _⟩ => (bitToGroup g (enc m₀ j), bitToGroup g (enc m₁ j)))
        (fun _ ⟨b, _⟩ => b) s (x s, ())) i =
      encodedBitOTRoundAns g enc i (otOutputs x i) j := fun i j => by
    fin_cases i
    · rfl
    · let b : Bool := x 1
      change (if b then bitToGroup g (enc (x 0).2 j) else bitToGroup g (enc (x 0).1 j)) =
        bitToGroup g (enc (if b then (x 0).2 else (x 0).1) j)
      cases b <;> rfl
  rw [Protocol.evalWith_eq, encodedBitOTOfGroupOT, ProbComp.eval_pi_pure, PMF.pure_bind,
    evalWith_seqOTSteps, PMF.pure_map]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [PartyView.mk.injEq, true_and]
    congr 1
    funext j
    exact hq i j
  · dsimp only [Protocol.outputOfView]
    rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · change dec (fun j => groupToBit g (otOutputs _ 1)) = otOutputs x 1
      simp only [hq 1]
      change dec (fun j => groupToBit g (bitToGroup g (enc (otOutputs x 1) j))) = otOutputs x 1
      simp only [groupToBit_leftInverse hg _]
      exact hinv (otOutputs x 1)

/-- Exact zero-error semi-honest privacy of `encodedBitOTOfGroupOT` in `otWorld G`. -/
theorem perfectSemiHonestPrivate_encodedBitOTOfGroupOT {G M : Type} [Zero G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (B : ℕ) (enc : M → BitString B) (dec : BitString B → M)
    (hinv : Function.LeftInverse dec enc) :
    PerfectSemiHonestPrivate (encodedBitOTOfGroupOT g B enc dec) (otWorld G)
      (otFunctionality M) (encodedBitOTOfGroupOTSim g B enc) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint, evalWith_encodedBitOTOfGroupOT hg B enc dec hinv x]
  simp only [otFunctionality, Functionality.ofDeterministic, encodedBitOTOfGroupOTSim,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map]
  rfl

/-- Little-endian natural number value of a `B`-bit string `bs : BitString B`. -/
@[expose] def bitsToNat {B : ℕ} (bs : BitString B) : ℕ :=
  ∑ i : Fin B, if bs i then 2 ^ i.val else 0

private theorem bitsToNat_testBit : ∀ (B n : ℕ), n < 2 ^ B →
    bitsToNat (fun i : Fin B => Nat.testBit n i.val) = n
  | 0, n, hn => by simp [bitsToNat]; omega
  | B + 1, n, hn => by
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
    have hsub : (∑ i : Fin B, if n.testBit (i.val + 1) then 2 * 2 ^ i.val else 0) =
        2 * bitsToNat (fun i : Fin B => (n / 2).testBit i.val) := by
      unfold bitsToNat
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.testBit_succ]; split_ifs <;> ring
    have hrec := bitsToNat_testBit B (n / 2) (by rw [pow_succ'] at hn; omega)
    have h0 : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h]
    rw [hsub, hrec, h0]
    omega

/-- Computable `B`-bit little-endian encoding of a unit `u : (ZMod q)ˣ`. -/
@[expose] def zmodUnitsToBits (q B : ℕ) (u : (ZMod q)ˣ) : BitString B :=
  fun i => Nat.testBit (u : ZMod q).val i.val

/-- Computable decoder from `BitString B` back to `(ZMod q)ˣ` via `ZMod.unitOfCoprime`. -/
@[expose] def bitsToZModUnits (q B : ℕ) (bs : BitString B) : (ZMod q)ˣ :=
  let m := bitsToNat bs
  if h : Nat.Coprime m q then ZMod.unitOfCoprime m h else 1

/-- Whenever `q ≤ 2 ^ B`, `bitsToZModUnits q B` is a left inverse of `zmodUnitsToBits q B`. -/
theorem bitsToZModUnits_leftInverse (q B : ℕ) [NeZero q] (hq : q ≤ 2 ^ B) :
    Function.LeftInverse (bitsToZModUnits q B) (zmodUnitsToBits q B) := by
  intro u
  have hm : bitsToNat (zmodUnitsToBits q B u) = (u : ZMod q).val :=
    bitsToNat_testBit B (u : ZMod q).val (lt_of_lt_of_le (ZMod.val_lt _) hq)
  have hcop : Nat.Coprime (u : ZMod q).val q := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  ext
  dsimp only [bitsToZModUnits]
  rw [hm, dite_eq_left hcop]
  simp [ZMod.coe_unitOfCoprime]

/-- Computable reduction realizing `otFunctionality (ZMod q)ˣ` from `B` calls to `otSpec G`. -/
@[expose] def zmodUnitsOTOfGroupOT {G : Type} [Zero G] [DecidableEq G] (g : G) (q B : ℕ) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule B G)
      (OTIn (ZMod q)ˣ) (fun _ => Unit) (OTOut (ZMod q)ˣ) :=
  encodedBitOTOfGroupOT g B (zmodUnitsToBits q B) (bitsToZModUnits q B)

/-- Exact all-coalition simulator for `zmodUnitsOTOfGroupOT`. -/
@[expose] def zmodUnitsOTOfGroupOTSim {G : Type} [Zero G] (g : G) (q B : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule B G) (OTIn (ZMod q)ˣ) (fun _ => Unit)
      (OTOut (ZMod q)ˣ) I :=
  encodedBitOTOfGroupOTSim g B (zmodUnitsToBits q B) I

/-- Exact zero-error semi-honest privacy of `zmodUnitsOTOfGroupOT` in `otWorld G`. -/
theorem perfectSemiHonestPrivate_zmodUnitsOTOfGroupOT {G : Type} [Zero G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) {q B : ℕ} [NeZero q] (hq : q ≤ 2 ^ B) :
    PerfectSemiHonestPrivate (zmodUnitsOTOfGroupOT g q B) (otWorld G)
      (otFunctionality (ZMod q)ˣ) (zmodUnitsOTOfGroupOTSim g q B) :=
  perfectSemiHonestPrivate_encodedBitOTOfGroupOT hg B (zmodUnitsToBits q B)
    (bitsToZModUnits q B) (bitsToZModUnits_leftInverse q B hq)

/-- Schedule of `fiprOPRFGroupOTProtocol`: `L * B` calls to `otSpec G` plus one `G` message. -/
abbrev fiprOPRFGroupOTSchedule (G : Type) (q L B : ℕ) : Schedule 2 (otSpec G) :=
  Schedule.compose (fun _ => seqBatchOTSchedule B G)
    (Schedule.compose (fun _ => seqBatchOTSchedule L (ZMod q)ˣ) (fiprBatchOTSchedule G q L))

/-- Static oracle-round count of `fiprOPRFGroupOTSchedule G q L B` is `L * B`. -/
theorem oracleRounds_fiprOPRFGroupOTSchedule (G : Type) (q L B : ℕ) :
    (fiprOPRFGroupOTSchedule G q L B).oracleRounds = L * B := by
  unfold fiprOPRFGroupOTSchedule
  rw [Schedule.oracleRounds_compose_const _ _ B (fun _ => oracleRounds_seqBatchOTSchedule B G),
    Schedule.oracleRounds_compose_const _ _ L
      (fun _ => oracleRounds_seqBatchOTSchedule L (ZMod q)ˣ)]
  simp only [Schedule.oracleRounds, mul_one, zero_add]
  exact mul_comm B L

/-- FIPR OPRF protocol in the `otSpec G`-hybrid model (`L * B` calls to `otSpec G`). -/
@[expose] noncomputable def fiprOPRFGroupOTProtocol {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (q L B : ℕ) [NeZero q] [Module (ZMod q) G] :=
  (fiprOPRFSeqOTProtocol g q L).compose (fun _ => zmodUnitsOTOfGroupOT g q B)

/-- Exact all-coalition simulator for `fiprOPRFGroupOTProtocol`. -/
@[expose] noncomputable def fiprOPRFGroupOTSim {G : Type} [AddCommGroup G]
    (g : G) (q L B : ℕ) [NeZero q] [Module (ZMod q) G] (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFSeqOTProtocol g q L) (fiprOPRFSeqOTSim g q L I)
    (fun _ => zmodUnitsOTOfGroupOTSim g q B)

/-- Exact zero-error semi-honest privacy of `fiprOPRFGroupOTProtocol` in `otWorld G`. -/
theorem perfectSemiHonestPrivate_fiprOPRFGroupOT {G : Type} [AddCommGroup G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) {q L B : ℕ} [NeZero q] [Module (ZMod q) G] (hq : q ≤ 2 ^ B) :
    PerfectSemiHonestPrivate (fiprOPRFGroupOTProtocol g q L B) (otWorld G)
      (oprfFunctionality (nrUnitEval g)) (fiprOPRFGroupOTSim g q L B) :=
  (perfectSemiHonestPrivate_fiprOPRFSeqOT g q L).compose
    (fun _ => perfectSemiHonestPrivate_zmodUnitsOTOfGroupOT hg hq)

end Cslib.Crypto.Protocols.OPRF.FIPR
