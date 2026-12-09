/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.VOLE.PSI
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete witnesses for Linear OKVS, PaXoS Peeling, Matched Sparse OKVS, and VOLE-PSI

Non-vacuity witnesses over `ZMod 11` and `ZMod 101` exercising:
* `Cslib.Crypto.OKVS.vandermondeOKVS_surjective`, `encodeDist_correct`, and
  `encodeDist_uniform_of_uniform_values`,
* `Cslib.Crypto.OKVS.PeelingOrder.peelable_surjective` and `mulVec_peelingEncode` on a `3 × 4`
  PaXoS matrix,
* `Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching` on a `2`-key, `3`-slot
  matched `2`-sparse configuration over `ZMod 11`,
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSIOutput`, `volePSIOutput_ne_inter_prob_le`,
  `voleOPRF_receiver_private`, `volePSISenderViewWorld_eq_uniform`, and
  `voleOPRF_falsePositive_le`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OKVSVOLEPSI

open Matrix Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
open Cslib.Probability
open scoped ENNReal

private local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private local instance fact_prime_one_hundred_one : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-! ### 1. Polynomial OKVS and PaXoS peeling witnesses -/

/-- The rate-one polynomial OKVS over `ZMod 11` encodes arbitrary values at the keys `2, 5, 7`. -/
example : Function.Surjective ((vandermondeOKVS (ZMod 11) 3).rowMatrix ![2, 5, 7]).mulVec :=
  vandermondeOKVS_surjective (by decide)

/-- A `3 × 4` peelable PaXoS matrix over `ZMod 11` (rate `3 / 4`). -/
private def paxosExampleMatrix : Matrix (Fin 3) (Fin 4) (ZMod 11) :=
  !![1, 0, 0, 3; 2, 5, 0, 1; 0, 4, 6, 0]

/-- A peeling order of `paxosExampleMatrix`. -/
private def paxosExamplePeeling : PeelingOrder paxosExampleMatrix where
  σ := Equiv.refl _
  π := Fin.castSuccEmb
  diag_ne_zero := by decide
  upper_eq_zero := by decide

example : Function.Surjective paxosExampleMatrix.mulVec :=
  paxosExamplePeeling.peelable_surjective

example : paxosExampleMatrix *ᵥ paxosExamplePeeling.peelingEncode ![1, 2, 3] = ![1, 2, 3] :=
  paxosExamplePeeling.mulVec_peelingEncode _

/-- An explicit right inverse of `paxosExampleMatrix` over `ZMod 11`. -/
private def paxosExampleRightInv : Matrix (Fin 4) (Fin 3) (ZMod 11) :=
  !![1, 0, 0; 4, 9, 0; 1, 5, 2; 0, 0, 0]

private theorem paxosExampleMatrix_mul_rightInv :
    paxosExampleMatrix * paxosExampleRightInv = 1 := by
  decide

example (v : Fin 3 → ZMod 11) (P : Fin 4 → ZMod 11)
    (hP : P ∈ (encodeDist paxosExampleMatrix paxosExampleRightInv v).support) :
    paxosExampleMatrix *ᵥ P = v :=
  mulVec_eq_of_mem_support_encodeDist paxosExampleMatrix_mul_rightInv hP

example :
    (PMF.uniformOfFintype (Fin 3 → ZMod 11)).bind
      (encodeDist paxosExampleMatrix paxosExampleRightInv) =
      PMF.uniformOfFintype (Fin 4 → ZMod 11) :=
  encodeDist_uniform_of_uniform_values paxosExampleMatrix paxosExampleRightInv

/-! ### 2. Matched `k`-sparse OKVS witness -/

/-- A concrete `2`-key, `3`-slot `2`-sparse configuration with a left-perfect matching. -/
private def sparseExampleConfig : KLeftRegularConfig 2 3 2 :=
  ![⟨{0, 1}, by decide⟩, ⟨{1, 2}, by decide⟩]

private theorem sparseExampleConfig_matching : HasLeftPerfectMatching sparseExampleConfig :=
  ⟨![0, 2], by decide, by decide⟩

/-- The rank-failure probability of `sparseExampleConfig` over `ZMod 11` is at most `2 / 11`. -/
example : sparseFailProb (ZMod 11) sparseExampleConfig ≤ 2 / 11 := by
  have h := sparseFailProb_le_of_hasLeftPerfectMatching (F := ZMod 11)
    sparseExampleConfig sparseExampleConfig_matching
  simpa [ZMod.card] using h

/-! ### 3. VOLE-PSI witnesses over `ZMod 11` and `ZMod 101` -/

private abbrev psiO : LinearOKVS (ZMod 11) (ZMod 11) 3 := vandermondeOKVS (ZMod 11) 3

private abbrev psiH : ZMod 11 → ZMod 11 := fun k => k ^ 3

private abbrev psiY : Fin 3 → ZMod 11 := ![2, 5, 7]

private abbrev psiX : Fin 3 → ZMod 11 := ![1, 2, 5]

private abbrev psiP : Fin 3 → ZMod 11 := ![4, 7, 3]

private theorem psiP_encodes : ∀ i, psiO.decode psiP (psiY i) = psiH (psiY i) := by decide

private theorem psiP_mem_support (Rinv : Matrix (Fin 3) (Fin 3) (ZMod 11)) :
    psiP ∈ (encodeDist (psiO.rowMatrix psiY) Rinv (psiH ∘ psiY)).support :=
  mem_support_encodeDist_of_mulVec_eq _ Rinv (funext psiP_encodes)

/-- Exact intersection recovery at a concrete correlation: `X ∩ Y = {2, 5}`. -/
example : volePSIOutput psiO psiH (voleSample ![1, 2, 3] ![0, 1, 0] 4) psiP psiX psiY =
    {2, 5} := by
  decide

/-- The receiver-side PSI output from the sender message also recovers `{2, 5}`. -/
example : volePSIReceiverOutput psiO (voleSample ![1, 2, 3] ![0, 1, 0] 4)
    (voleSenderMessage psiO psiH (voleSample ![1, 2, 3] ![0, 1, 0] 4) psiP psiX) psiY =
    {2, 5} := by
  decide

/-- The PSI output equals the true intersection `{2, 5}` except with probability `≤ 9 / 11`. -/
example (u v : Fin 3 → ZMod 11) :
    (PMF.uniformOfFintype (ZMod 11)).toOuterMeasure
        {Δ | volePSIOutput psiO psiH (voleSample u v Δ) psiP psiX psiY ≠
          Finset.univ.image psiX ∩ Finset.univ.image psiY} ≤ (3 * 3 : ℝ≥0∞) / 11 := by
  have h := volePSIOutput_ne_inter_prob_le psiO psiH u v psiP_encodes (X := psiX) (by decide)
  simpa [ZMod.card] using h

/-- Receiver privacy for the example in `voleIdealDist`: the sender's view is exactly uniform. -/
example (Rinv : Matrix (Fin 3) (Fin 3) (ZMod 11)) :
    ((encodeDist (psiO.rowMatrix psiY) Rinv (psiH ∘ psiY)).bind fun P =>
      (voleIdealDist (ZMod 11) 3).map fun c => (c.receiverView, voleReceiverMessage c P)) =
      PMF.uniformOfFintype ((ZMod 11 × (Fin 3 → ZMod 11)) × (Fin 3 → ZMod 11)) :=
  voleOPRF_receiver_private psiO psiH psiY Rinv

/-- Receiver privacy for the example in `voleWorld`: the sender's view is exactly uniform. -/
example : volePSISenderViewWorld psiP =
    PMF.uniformOfFintype ((ZMod 11 × (Fin 3 → ZMod 11)) × (Fin 3 → ZMod 11)) :=
  volePSISenderViewWorld_eq_uniform psiP

/-- Over `ZMod 101`, three-by-three PSI has false-positive probability below `1 / 10`. -/
example (u v P : Fin 3 → ZMod 101) (X Y : Fin 3 → ZMod 101) :
    ((PMF.uniformOfFintype (ZMod 101)).toOuterMeasure
        {Δ | ∃ a b, (vandermondeOKVS (ZMod 101) 3).decode P (X a) ≠ X a ^ 3 ∧
          senderOPRF (vandermondeOKVS (ZMod 101) 3) (· ^ 3) (voleSample u v Δ) P (X a) =
            receiverOPRF (vandermondeOKVS (ZMod 101) 3) (voleSample u v Δ) (Y b)}).toReal <
      1 / 10 := by
  have h := voleOPRF_falsePositive_le (vandermondeOKVS (ZMod 101) 3) (· ^ 3) u v P X Y
  have h' := ENNReal.toReal_mono (ENNReal.div_lt_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 3) (ENNReal.natCast_ne_top 3))
    (by simp [ZMod.card])).ne h
  refine lt_of_le_of_lt h' ?_
  simp [ZMod.card, ENNReal.toReal_div]
  norm_num

end CslibFrontierTests.Crypto.OKVSVOLEPSI
