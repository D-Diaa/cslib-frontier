/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.RabinBenOr
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Rabin–Ben-Or '89 ICP, Check-Vector VSS, and Honest-Majority Multiplication Tests

Non-redundant finite witnesses for `n = 5, t = 2` (`2 * t + 1 = 5 ≤ n` while `3 * t + 1 = 7 > n`)
over `ZMod 13` and `ZMod 101`, exercising `CslibFrontier/Crypto/Protocols/MPC/RabinBenOr.lean`:

1. **Threshold barrier separation and ICP (`ZMod 13`, `|Fˣ| = 12`):**
   - `rb89Witness_bgw_active_barrier_broken`: witnesses `2 * t + 1 ≤ 5` alongside
     `¬ (3 * t + 1 ≤ 5)`.
   - `rb89Witness13_icp_verify_boundary`, `rb89Witness13_icp_perfect_privacy`,
     `rb89Witness13_icp_sound_le`: concrete honest acceptance, forged-opening rejection, perfect
     privacy, and `≤ 1 / 12` forgery soundness.
2. **Check-Vector VSS (`ZMod 13` and `ZMod 101`):**
   - `rb89Witness13_vss_honest_accepted`: concrete honest party `2` outside corrupt pair `{0, 1}`
     remains accepted under arbitrary adversarial behavior.
   - `rb89Witness13_vss_sound_le`, `rb89Witness101_vss_sound_le`: reconstruction error bounds
     `≤ 1 / 2` over `ZMod 13` and `≤ 6 / 100` over `ZMod 101`.
3. **Active Honest-Majority Multiplication (`ZMod 101`):**
   - `rb89Witness101_mul_complete`, `rb89Witness101_mul_sound_le`: honest completion to
     `(true, a * b)` and active soundness `≤ 19 / 100 < 1 / 4`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCRabinBenOr

open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.SecretSharing

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- Explicit 5-party, threshold-2 Shamir parameters over `ZMod 13`. -/
def rb89WitnessParams13 : Shamir.Params (ZMod 13) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 13)
  point_injective := by decide
  point_nonzero := by decide

/-- Explicit 5-party, threshold-2 Shamir parameters over `ZMod 101`. -/
def rb89WitnessParams101 : Shamir.Params (ZMod 101) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 101)
  point_injective := by decide
  point_nonzero := by decide

/-- Witness that `n = 5, t = 2` satisfies the RB89 honest-majority condition `2 * t + 1 ≤ n` while
breaking BGW's active `3 * t + 1 ≤ n` barrier. -/
theorem rb89Witness_bgw_active_barrier_broken :
    2 * rb89WitnessParams13.threshold + 1 ≤ 5 ∧ ¬ (3 * rb89WitnessParams13.threshold + 1 ≤ 5) := by
  decide

/-- Concrete ICP verification boundary witness over `ZMod 13`: honest `(3, 2)` passes against any
multiplier `b`, while a tampered share `(4, 2)` fails `icpVerify`. -/
theorem rb89Witness13_icp_verify_boundary (b : (ZMod 13)ˣ) :
    icpVerify (b, (3 : ZMod 13) + (b : ZMod 13) * 2) (3, 2) = true ∧
      icpVerify (b, (3 : ZMod 13) + (b : ZMod 13) * 2) (4, 2) = false := by
  refine ⟨icpVerify_honest (3 : ZMod 13) 2 b, ?_⟩
  simp only [icpVerify, decide_eq_false_iff_not, add_left_inj]
  decide

/-- Concrete ICP perfect privacy witness over `ZMod 13` (`|Fˣ| = 12`). -/
theorem rb89Witness13_icp_perfect_privacy (s₁ s₂ : ZMod 13) :
    (icpGen s₁).map Prod.snd = (icpGen s₂).map Prod.snd :=
  icp_perfect_privacy s₁ s₂

/-- Concrete ICP soundness witness over `ZMod 13`: forgery passes with probability `≤ 1 / 12`. -/
theorem rb89Witness13_icp_sound_le (s : ZMod 13) (forge : ZMod 13 × ZMod 13 → ZMod 13 × ZMod 13) :
    ((icpGen s).toOuterMeasure
      {p | (forge p.1).1 ≠ s ∧ icpVerify p.2 (forge p.1) = true}).toReal ≤ (1 : ℝ) / 12 := by
  have h := icp_sound_le s forge
  rw [ZMod.card 13] at h
  norm_num at h ⊢
  exact h

/-- Concrete RB89 VSS honest acceptance witness over `ZMod 13`: with corrupt coalition `{0, 1}`
of size `2 ≤ t`, honest party `2` is accepted regardless of adversarial behavior. -/
theorem rb89Witness13_vss_honest_accepted
    (adv : RB89VSSAdversary (ZMod 13) 5 ({0, 1} : Finset (Fin 5)))
    (sh : Fin 5 → ZMod 13) (y : Fin 5 → Fin 5 → ZMod 13) (b : Fin 5 → Fin 5 → (ZMod 13)ˣ) :
    rb89Accepted rb89WitnessParams13
      (rb89VSSVotes ({0, 1} : Finset (Fin 5)) adv (rb89VSSStateOf sh y b)) 2 = true :=
  rb89VSS_honest_always_accepted rb89WitnessParams13 (by decide) {0, 1} (by decide) adv sh y b
    (by decide)

/-- Concrete RB89 VSS soundness witness over `ZMod 13` (`n = 5, t = 2`):
failure probability is `≤ 6 / 12 = 1 / 2`. -/
theorem rb89Witness13_vss_sound_le (C : Finset (Fin 5)) (hC : C.card ≤ 2)
    (adv : RB89VSSAdversary (ZMod 13) 5 C) (s : ZMod 13) :
    ((rb89VSSRun rb89WitnessParams13 C adv s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      (1 : ℝ) / 2 := by
  have h := rb89VSS_reconstruct_sound_le rb89WitnessParams13 (by decide) C hC adv s
  rw [ZMod.card 13] at h
  change _ ≤ ((2 * (5 - 2) : ℕ) : ℝ) / ((13 : ℝ) - 1) at h
  exact h.trans (by norm_num)

/-- Concrete RB89 VSS soundness witness over `ZMod 101` (`n = 5, t = 2`):
failure probability is `≤ 6 / 100`. -/
theorem rb89Witness101_vss_sound_le (C : Finset (Fin 5)) (hC : C.card ≤ 2)
    (adv : RB89VSSAdversary (ZMod 101) 5 C) (s : ZMod 101) :
    ((rb89VSSRun rb89WitnessParams101 C adv s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      (6 : ℝ) / 100 := by
  have h := rb89VSS_reconstruct_sound_le rb89WitnessParams101 (by decide) C hC adv s
  rw [ZMod.card 101] at h
  change _ ≤ ((2 * (5 - 2) : ℕ) : ℝ) / ((101 : ℝ) - 1) at h
  exact h.trans (by norm_num)

/-- Concrete active `t < n / 2` multiplication completeness witness over `ZMod 101`
(`n = 5, t = 2`). -/
theorem rb89Witness101_mul_complete
    (r₁ r₂ r_m r_w : Shamir.Randomness rb89WitnessParams101)
    (r_sub : Fin 5 → Shamir.Randomness rb89WitnessParams101)
    (a b m : ZMod 101) {res : Bool × ZMod 101}
    (hres : res ∈ (rb89HonestMajorityMul rb89WitnessParams101 ∅ (rb89MulHonestAdv 5 m b)
      r₁ r₂ r_m r_w r_sub a b m).support) :
    res = (true, a * b) :=
  rb89_honestMajority_mul_complete rb89WitnessParams101 (by decide) r₁ r₂ r_m r_w r_sub a b m hres

/-- Concrete active `t < n / 2` multiplication soundness witness over `ZMod 101` (`n = 5, t = 2`):
failure probability is `≤ 19 / 100` (strictly below `1 / 4 = 25 / 100`). -/
theorem rb89Witness101_mul_sound_le (C : Finset (Fin 5)) (hC : C.card ≤ 2)
    (adv : RB89MulAdversary (ZMod 101) 5 C)
    (r₁ r₂ r_m r_w : Shamir.Randomness rb89WitnessParams101)
    (r_sub : Fin 5 → Shamir.Randomness rb89WitnessParams101)
    (a b m : ZMod 101) :
    ((rb89HonestMajorityMul rb89WitnessParams101 C adv r₁ r₂ r_m r_w r_sub a b m).toOuterMeasure
      {res | res.1 = true ∧ res.2 ≠ a * b}).toReal ≤ (19 : ℝ) / 100 := by
  have h := rb89_honestMajority_mul_sound_le rb89WitnessParams101 (by decide) C hC adv
    r₁ r₂ r_m r_w r_sub a b m
  rw [ZMod.card 101] at h
  change _ ≤ ((3 * (2 * (5 - 2)) + 1 : ℕ) : ℝ) / ((101 : ℝ) - 1) at h
  exact h.trans (by norm_num)

end CslibFrontierTests.Crypto.MPCRabinBenOr
