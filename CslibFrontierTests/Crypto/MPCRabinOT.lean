/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.RabinOT.FromOT
import CslibFrontier.Crypto.Protocols.MPC.RabinOT.ToOT

/-!
# Tests for Rabin OT and Equivalence with 1-out-of-2 OT

Non-vacuity, regime (`< 1` at `k = 18`), round-count, exact receiver privacy, and `k = 0` boundary
witnesses for `CslibFrontier.Crypto.Protocols.MPC.RabinOT`,
`CslibFrontier.Crypto.Protocols.MPC.RabinOT.FromOT`, and
`CslibFrontier.Crypto.Protocols.MPC.RabinOT.ToOT`, using ordinary module imports (no `import all`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto.Protocols.MPC

/-- One-call reduction (`Option Bool`): perfect privacy, zero distinguishing advantage, exact
correctness on sender bit `true`, and `1` oracle call. -/
example (I : Finset (Fin 2)) (D : _ → ProbComp Bool) :
    PerfectSemiHonestPrivate otToRabinProtocol (otWorld (Option Bool)) rabinOTFunctionality
        otToRabinSim ∧
      semiHonestAdvantage otToRabinProtocol (otWorld (Option Bool)) rabinOTFunctionality I
          (otToRabinSim I) (Fin.cases true fun _ => ()) D = 0 ∧
      (otToRabinProtocol.evalWith (otWorld (Option Bool)) (Fin.cases true fun _ => ())).map
          Prod.snd = ProbComp.eval (rabinOTFunctionality (Fin.cases true fun _ => ())) ∧
      (seqBatchOTSchedule 1 (Option Bool)).oracleRounds = 1 :=
  ⟨perfectSemiHonestPrivate_otToRabin,
    perfectSemiHonestPrivate_otToRabin.semiHonestAdvantage_eq_zero I _ D,
    map_snd_evalWith_otToRabin _,
    oracleRounds_seqBatchOTSchedule 1 (Option Bool)⟩

/-- Two-call reduction (`Bool`): perfect privacy, zero distinguishing advantage, exact correctness
on sender bit `false`, and `2` oracle calls. -/
example (I : Finset (Fin 2)) (D : _ → ProbComp Bool) :
    PerfectSemiHonestPrivate otBoolToRabinProtocol (otWorld Bool) rabinOTFunctionality
        otBoolToRabinSim ∧
      semiHonestAdvantage otBoolToRabinProtocol (otWorld Bool) rabinOTFunctionality I
          (otBoolToRabinSim I) (Fin.cases false fun _ => ()) D = 0 ∧
      (otBoolToRabinProtocol.evalWith (otWorld Bool) (Fin.cases false fun _ => ())).map
          Prod.snd = ProbComp.eval (rabinOTFunctionality (Fin.cases false fun _ => ())) ∧
      (seqBatchOTSchedule 2 Bool).oracleRounds = 2 :=
  ⟨perfectSemiHonestPrivate_otBoolToRabin,
    perfectSemiHonestPrivate_otBoolToRabin.semiHonestAdvantage_eq_zero I _ D,
    map_snd_evalWith_otBoolToRabin _,
    oracleRounds_seqBatchOTSchedule 2 Bool⟩

/-- Non-trivial regime witness for `RabinOT.ToOT`: at `k = 18` (`54` Rabin transfers),
`2 * exp (-3) < 1`, so every coalition's distinguishing advantage and the output error are
strictly below `1`. -/
example (I : Finset (Fin 2)) (x : (s : Fin 2) → (otSpec Bool).Query () s)
    (D : ((i : I) → PartyView ((otSpec Bool).Query ()) (CrepeauCoins 18)
      (crepeauOTSchedule 18) i) × ((i : Fin 2) → (otSpec Bool).Answer () i) → ProbComp Bool) :
    (semiHonestAdvantage (crepeauOTProtocol 18) rabinOTWorld (otWorld Bool ()) I
        (crepeauOTSim 18 I) x D : ℝ) < 1 ∧
      (((crepeauOTProtocol 18).evalWith rabinOTWorld x).toOuterMeasure
        {r | r.2 ≠ otOutputs x}).toReal < 1 ∧
      (crepeauOTSchedule 18).oracleRounds = 54 := by
  have hlt : 2 * Real.exp (-((18 : ℕ) : ℝ) / 6) < 1 := by
    have h3 : (3 : ℝ) + 1 < Real.exp 3 := Real.add_one_lt_exp (by norm_num)
    have he : Real.exp (-((18 : ℕ) : ℝ) / 6) = (Real.exp 3)⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [he, mul_inv_lt_iff₀ (Real.exp_pos 3)]
    linarith
  exact ⟨(semiHonestAdvantage_crepeauOT_le 18 I x D).trans_lt hlt,
    (crepeauOT_output_error_le 18 x).trans_lt hlt,
    oracleRounds_crepeauOTSchedule 18⟩

/-- Exact (zero-error) receiver choice-bit privacy against a corrupted sender. -/
example (k : ℕ) (m₀ m₁ : Bool) :
    ((crepeauOTProtocol k).realJoint rabinOTWorld {0}
        (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀, m₁) (fun _ => false))).map
        Prod.fst =
      ((crepeauOTProtocol k).realJoint rabinOTWorld {0}
        (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀, m₁) (fun _ => true))).map
        Prod.fst :=
  crepeauOT_receiverPrivacy_exact k m₀ m₁

/-- Boundary `k = 0`: `semiHonestAdvantage_crepeauOT_le` holds unconditionally (`≤ 2`), while
`crepeauMask` exposes both sender bits unmasked on empty sets. -/
example (I : Finset (Fin 2)) (x : (s : Fin 2) → (otSpec Bool).Query () s)
    (D : ((i : I) → PartyView ((otSpec Bool).Query ()) (CrepeauCoins 0)
      (crepeauOTSchedule 0) i) × ((i : Fin 2) → (otSpec Bool).Answer () i) → ProbComp Bool)
    (m : Bool × Bool) (xs : Fin 0 → Bool) :
    (semiHonestAdvantage (crepeauOTProtocol 0) rabinOTWorld (otWorld Bool ()) I
        (crepeauOTSim 0 I) x D : ℝ) ≤ 2 * Real.exp (-((0 : ℕ) : ℝ) / 6) ∧
      crepeauMask m xs (∅, ∅) = m :=
  ⟨semiHonestAdvantage_crepeauOT_le 0 I x D, by simp [crepeauMask]⟩
