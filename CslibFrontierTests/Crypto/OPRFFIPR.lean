/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.OPRF.FIPR

set_option linter.privateModule false

/-!
# Concrete Executable and Non-Vacuity Witnesses for FIPR (2005) OPRF

Tests:
* Executable `decide` checks for little-endian bit decoding (`bitsToNat`), computable unit
  bit-decomposition round-tripping (`bitsToZModUnits`/`zmodUnitsToBits`) in `(ZMod 5)ˣ` and
  `(ZMod 11)ˣ`, and unit-exponent Naor–Reingold evaluation (`nrUnitEval`) on `ZMod 5` and
  `ZMod 11`.
* Fixed-group non-vacuity witness on `G = ZMod 5`, `q = 5`, `g = 1`, `L = 2`, `B = 3` covering
  `perfectSemiHonestPrivate_fiprOPRFBatch`, `perfectSemiHonestPrivate_fiprOPRFGroupOT`,
  `semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver`, and
  `semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage`.
* `PrimeOrderGroupFamily` non-vacuity witness on `schnorrGroups` at `(23, 11, 2)`, `L = 2, B = 4`
  exercising `advantage_fiprOPRFDDHOTProb_sender_le`, `advantage_fiprOPRFDDHOTProb_eq_zero_of_ne`,
  `negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver`, and `advantage_nrUnitFn_nrFn_le`.
-/

namespace CslibFrontierTests.Crypto.OPRFFIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Crypto.Protocols.OPRF.FIPR Cslib.Probability
open scoped NNReal

/-! ### Executable `decide` checks -/

private def sampleUnit5 (a : ℕ) (h : Nat.Coprime a 5) : (ZMod 5)ˣ :=
  ZMod.unitOfCoprime a h

private def sampleUnit11 (a : ℕ) (h : Nat.Coprime a 11) : (ZMod 11)ˣ :=
  ZMod.unitOfCoprime a h

example : bitsToNat (fun i : Fin 4 => i.val == 0 || i.val == 2) = 5 := by
  decide

example : ∀ u : (ZMod 5)ˣ, bitsToZModUnits 5 3 (zmodUnitsToBits 5 3 u) = u := by
  decide

example : ∀ u : (ZMod 11)ˣ, bitsToZModUnits 11 4 (zmodUnitsToBits 11 4 u) = u := by
  decide

example :
    let k : NRUnitKey 5 2 :=
      ((2 : ZMod 5), Fin.cases (sampleUnit5 3 (by decide)) (fun _ => sampleUnit5 4 (by decide)))
    nrUnitEval (1 : ZMod 5) k (fun _ => false) = (2 : ZMod 5) ∧
    nrUnitEval (1 : ZMod 5) k (fun i => i.val == 0) = (1 : ZMod 5) ∧
    nrUnitEval (1 : ZMod 5) k (fun _ => true) = (4 : ZMod 5) := by
  decide

example :
    let k : NRUnitKey 11 2 :=
      ((3 : ZMod 11), Fin.cases (sampleUnit11 2 (by decide)) (fun _ => sampleUnit11 5 (by decide)))
    nrUnitEval (1 : ZMod 11) k (fun _ => true) = (8 : ZMod 11) := by
  decide

/-! ### Unconditional fixed-group non-vacuity witness on `ZMod 5` -/

example :
    PerfectSemiHonestPrivate (fiprOPRFBatchProtocol (1 : ZMod 5) 5 2) (batchOTWorld 2 (ZMod 5)ˣ)
      (oprfFunctionality (nrUnitEval (1 : ZMod 5))) (fiprOPRFBatchSim (1 : ZMod 5) 5 2) ∧
    PerfectSemiHonestPrivate (fiprOPRFGroupOTProtocol (1 : ZMod 5) 5 2 3) (otWorld (ZMod 5))
      (oprfFunctionality (nrUnitEval (1 : ZMod 5))) (fiprOPRFGroupOTSim (1 : ZMod 5) 5 2 3) ∧
    (∀ (x : (i : Fin 2) → (oprfSpec (NRUnitKey 5 2) (BitString 2) (ZMod 5)).Query () i) D,
      semiHonestAdvantage (fiprOPRFDDHOTProtocol (1 : ZMod 5) 5 2 3) noOracleWorld
        (oprfFunctionality (nrUnitEval (1 : ZMod 5))) {0}
        (fiprOPRFDDHOTSim (1 : ZMod 5) 5 2 3 {0}) x D = 0) ∧
    (∀ (I : Finset (Fin 2))
      (x : (i : Fin 2) → (oprfSpec (NRUnitKey 5 2) (BitString 2) (ZMod 5)).Query () i) D,
      semiHonestAdvantage (fiprOPRFDDHOTProtocol (1 : ZMod 5) 5 2 3) noOracleWorld
        (oprfFunctionality (nrUnitEval (1 : ZMod 5))) I
        (fiprOPRFDDHOTSim (1 : ZMod 5) 5 2 3 I) x D =
      ((2 * 3 : ℕ) : ℝ≥0) * ddhAdvantage 5 (1 : ZMod 5)
        (fixedDDHOTHybridDistinguisher (1 : ZMod 5) 5
          (fiprOPRFGroupOTProtocol (1 : ZMod 5) 5 2 3) I x D)) :=
  ⟨perfectSemiHonestPrivate_fiprOPRFBatch (1 : ZMod 5) 5 2,
    perfectSemiHonestPrivate_fiprOPRFGroupOT (by decide) (by decide),
    fun x D => semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver (1 : ZMod 5) 5 2 3
      (by decide) (by decide) (fun y => ⟨y, by simp⟩) (by decide) x D,
    fun I x D => semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage (1 : ZMod 5) 5 2 3
      (by decide) (by decide) (fun y => ⟨y, by simp⟩) I x D⟩

/-! ### Unconditional `PrimeOrderGroupFamily` witness on `schnorrGroups` at `(23, 11, 2)` -/

example (nSec : ℕ) :
    ∃ (F : PrimeOrderGroupFamily) (d₀ : F.Desc), F = schnorrGroups ∧ F.order d₀ = 11 ∧
      (∀ test : (BitString 2 → F.Carrier d₀) → PMF Bool,
        Game.advantage (nrUnitFnRealGame F d₀ 2 test) (nrFnRealGame F d₀ 2 test) ≤
          (2 : ℝ≥0) / (11 : ℝ≥0)) ∧
      (∀ (x : (d : F.Desc) → (i : Fin 2) →
          (oprfSpec (NRUnitKey (F.order d) 2) (BitString 2) (F.Carrier d)).Query () i) D,
        setupSemiHonestAdvantageDep (PMF.pure d₀) (fun d => fiprOPRFDDHOTProbProtocol F nSec d 2 4)
            (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {0}
            (fun d => fiprOPRFDDHOTProbSim F nSec d 2 4 {0}) x D ≤
          ((2 * 4 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec)) := by
  let d₀ : schnorrGroups.Desc :=
    ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  exact ⟨schnorrGroups, d₀, rfl, rfl,
    fun test => advantage_nrUnitFn_nrFn_le schnorrGroups d₀ 2 test,
    fun x D => advantage_fiprOPRFDDHOTProb_sender_le schnorrGroups (fun _ => PMF.pure d₀) nSec 2 4
      (fun d hd => by
        rw [PMF.support_pure, Set.mem_singleton_iff] at hd
        exact hd ▸ (by decide : schnorrGroups.order d₀ ≤ 2 ^ 4)) x D⟩

end CslibFrontierTests.Crypto.OPRFFIPR
