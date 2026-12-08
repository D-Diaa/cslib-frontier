/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import Cslib.Foundations.Data.BitString
import CslibFrontier.Crypto.Protocols.MPC.OT1N
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.ZMod.Basic

/-!
# Tests for 1-out-of-`N` Oblivious Transfer from 1-out-of-2 OT

Non-vacuity, definitional `ot14Spec` compatibility, arbitrary-group, and `k = 0` boundary
witnesses for `CslibFrontier.Crypto.Protocols.MPC.OT1N`, using ordinary module imports (no
`import all`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto.Protocols.MPC

/-- Definitional compatibility of `ot1NSpec 4 Bool` with `ot14Spec` and `ot14World`. -/
example :
    ot1NSpec 4 Bool = ot14Spec ∧
      @ot1NAnswer 4 Bool = ot14Answer ∧
      ot1NWorld 4 Bool = ot14World ∧
      ot1NFunctionality 4 Bool = ot14World () :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Zero-cast `OT_1^4` over `Bool` (`k = 2`, 3 calls to `otSpec Bool`, zero advantage). -/
example (I : Finset (Fin 2)) (x : (i : Fin 2) → ot14Spec.Query () i) (D : _ → ProbComp Bool) :
    PerfectSemiHonestPrivate bcrOT14Protocol (otWorld Bool) (ot14World ()) bcrOT14Sim ∧
      semiHonestAdvantage bcrOT14Protocol (otWorld Bool) (ot14World ()) I (bcrOT14Sim I) x D = 0 ∧
      (seqBatchOTSchedule 3 Bool).oracleRounds = 3 :=
  ⟨perfectSemiHonestPrivate_bcrOT14,
    perfectSemiHonestPrivate_bcrOT14.semiHonestAdvantage_eq_zero I x D,
    oracleRounds_seqBatchOTSchedule 3 Bool⟩

/-- Non-binary group witness: `OT_1^5` over `ZMod 5` (`k = 3`, 4 calls). -/
example :
    PerfectSemiHonestPrivate (bcrOT1NProtocol 3 (ZMod 5)) (otWorld (ZMod 5))
        (ot1NFunctionality 5 (ZMod 5)) (bcrOT1NSim 3 (ZMod 5)) ∧
      (seqBatchOTSchedule 4 (ZMod 5)).oracleRounds = 4 :=
  ⟨perfectSemiHonestPrivate_bcrOT1N 3 (ZMod 5), oracleRounds_seqBatchOTSchedule 4 (ZMod 5)⟩

/-- Multi-bit string witness: `OT_1^3` over `BitString 4` (`k = 1`, 2 calls). -/
example :
    PerfectSemiHonestPrivate (bcrOT1NProtocol 1 (BitString 4)) (otWorld (BitString 4))
        (ot1NFunctionality 3 (BitString 4)) (bcrOT1NSim 1 (BitString 4)) ∧
      (seqBatchOTSchedule 2 (BitString 4)).oracleRounds = 2 :=
  ⟨perfectSemiHonestPrivate_bcrOT1N 1 (BitString 4),
    oracleRounds_seqBatchOTSchedule 2 (BitString 4)⟩

/-- Boundary `k = 0`: `OT_1^2` over `Bool` uses zero masks and `1` call to `otSpec Bool`. -/
example :
    PerfectSemiHonestPrivate (bcrOT1NProtocol 0 Bool) (otWorld Bool)
        (ot1NFunctionality 2 Bool) (bcrOT1NSim 0 Bool) ∧
      (seqBatchOTSchedule 1 Bool).oracleRounds = 1 :=
  ⟨perfectSemiHonestPrivate_bcrOT1N 0 Bool, oracleRounds_seqBatchOTSchedule 1 Bool⟩
