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

Non-vacuity, computational `decide`, quantitative, and boundary witnesses over `ZMod 11` and
`ZMod 101` exercising:
* `Cslib.Crypto.OKVS.vandermondeOKVS_surjective`,
* `Cslib.Crypto.OKVS.PeelingOrder.peelable_surjective` and concrete `peelingEncode` evaluation,
* `Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching` and `sparseOKVS_failProb_le`,
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSIReceiverOutput` (both exact recovery at `v = ![0, 1, 0]`
  and a `v = ![0, 0, 0]` collision boundary witness showing why randomness over `v` is required),
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSIReceiverOutput_ne_inter_prob_le_of_encodeDist` and
  `Cslib.Crypto.Protocols.VOLE.PSI.voleOPRF_falsePositive_le`.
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

/-- Concrete evaluation of `peelingEncode` on `![1, 2, 3]` yields `![1, 0, 6, 0]` over
`ZMod 11`. -/
example : paxosExamplePeeling.peelingEncode ![1, 2, 3] = ![1, 0, 6, 0] := by
  have h5 : (5 : ZMod 11)⁻¹ = 9 := ZMod.inv_eq_of_mul_eq_one 11 5 9 (by decide)
  have h6 : (6 : ZMod 11)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 11 6 2 (by decide)
  have hc0 : paxosExamplePeeling.coeff ![1, 2, 3] 0 = 1 := by
    rw [PeelingOrder.coeff_eq, Finset.sum_eq_zero (fun ⟨_, hj⟩ _ => absurd hj (Fin.not_lt_zero _))]
    change (1 - 0 : ZMod 11) / 1 = 1
    simp
  have hc1 : paxosExamplePeeling.coeff ![1, 2, 3] 1 = 0 := by
    rw [PeelingOrder.coeff_eq, Finset.sum_eq_single ⟨0, by decide⟩]
    · simp only [hc0, div_eq_mul_inv]
      change (2 - 2 * 1 : ZMod 11) * (5 : ZMod 11)⁻¹ = 0
      rw [h5]; decide
    · rintro ⟨j, hj⟩ _ hne
      exact absurd (Subtype.ext (Fin.ext (Nat.lt_one_iff.mp hj))) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc2 : paxosExamplePeeling.coeff ![1, 2, 3] 2 = 6 := by
    rw [PeelingOrder.coeff_eq]
    have hsum : ∑ j : {j : Fin 3 // j < 2},
        paxosExampleMatrix (paxosExamplePeeling.σ 2)
          (paxosExamplePeeling.π (paxosExamplePeeling.σ j)) *
          paxosExamplePeeling.coeff ![1, 2, 3] j = 0 := by
      refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ => ?_
      fin_cases j
      · change (0 : ZMod 11) * _ = 0; simp
      · change _ * paxosExamplePeeling.coeff ![1, 2, 3] 1 = 0; rw [hc1, mul_zero]
      · exact absurd hj (by decide)
    rw [hsum, div_eq_mul_inv]
    change (3 - 0 : ZMod 11) * (6 : ZMod 11)⁻¹ = 6
    rw [h6]; decide
  ext j
  simp only [PeelingOrder.peelingEncode, Finset.sum_apply, Fin.sum_univ_three, hc0, hc1, hc2]
  fin_cases j <;> decide

/-! ### 2. Matched sparse OKVS witnesses -/

/-- A concrete `2`-key, `3`-slot sparse support map with a left-perfect matching. -/
private def sparseExampleConfig : Fin 2 → Finset (Fin 3) :=
  ![{0, 1}, {1, 2}]

private theorem sparseExampleConfig_matching : HasLeftPerfectMatching sparseExampleConfig :=
  ⟨![0, 2], by decide, by decide⟩

/-- The rank-failure probability of `sparseExampleConfig` over `ZMod 11` is at most `2 / 11`
(stated directly on `PMF.toOuterMeasure` from an external `module` client). -/
example :
    (PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).toOuterMeasure
        {w | ¬ Function.Surjective (sparseMatrix sparseExampleConfig w).mulVec} ≤ 2 / 11 := by
  have h := sparseFailProb_le_of_hasLeftPerfectMatching (F := ZMod 11)
    sparseExampleConfig sparseExampleConfig_matching
  simpa [sparseFailProb, ZMod.card] using h

/-- The row matrix of `sparseOKVS` on two distinct keys fails full row rank with probability at
most `2 / 11` over `ZMod 11`. -/
example :
    (PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).toOuterMeasure
        {w | ¬ Function.Surjective
          ((sparseOKVS sparseExampleConfig w).rowMatrix id).mulVec} ≤ 2 / 11 := by
  have h := sparseOKVS_failProb_le (F := ZMod 11) sparseExampleConfig
    (keys := id) Function.injective_id sparseExampleConfig_matching
  simpa [ZMod.card] using h

/-! ### 3. VOLE-PSI witnesses over `ZMod 11` and `ZMod 101` -/

private abbrev psiO : LinearOKVS (ZMod 11) (ZMod 11) 3 := vandermondeOKVS (ZMod 11) 3

private abbrev psiH : ZMod 11 → ZMod 11 := fun k => k ^ 3

private abbrev psiY : Fin 3 → ZMod 11 := ![2, 5, 7]

private abbrev psiX : Fin 3 → ZMod 11 := ![1, 2, 5]

private abbrev psiP : Fin 3 → ZMod 11 := ![4, 7, 3]

private def psiRightInv : Matrix (Fin 3) (Fin 3) (ZMod 11) :=
  !![6, 5, 1; 8, 7, 7; 3, 9, 10]

private theorem psiO_mul_rightInv : psiO.rowMatrix psiY * psiRightInv = 1 := by decide

private theorem psiP_encodes : ∀ i, psiO.decode psiP (psiY i) = psiH (psiY i) := by decide

/-- Exact receiver-side intersection recovery at a concrete correlation: `X ∩ Y = {2, 5}`. -/
example : volePSIReceiverOutput psiO (voleSample ![1, 2, 3] ![0, 1, 0] 4)
    (voleSenderMessage psiO psiH (voleSample ![1, 2, 3] ![0, 1, 0] 4) psiP psiX) psiY =
    {2, 5} := by
  decide

/-- **Collision boundary witness**: fixing `v = ![0, 0, 0]` makes `receiverOPRF` collide across all
keys in `Y`, causing `7 ∈ Y \ X` to appear as a false positive in `volePSIReceiverOutput` for
every `Δ` (showing why exact recovery requires randomness over `v` in `voleIdealDist`). -/
example : volePSIReceiverOutput psiO (voleSample ![1, 2, 3] ![0, 0, 0] 4)
    (voleSenderMessage psiO psiH (voleSample ![1, 2, 3] ![0, 0, 0] 4) psiP psiX) psiY =
    {2, 5, 7} := by
  decide

/-- End-to-end exact receiver-side intersection recovery via `encodeDist`: under
`voleIdealDist (ZMod 11) 3`, `volePSIReceiverOutput` equals `{2, 5}` except with probability
`≤ 9 / 11`. -/
example :
    (voleIdealDist (ZMod 11) 3).toOuterMeasure
        {c | volePSIReceiverOutput psiO c (voleSenderMessage psiO psiH c psiP psiX) psiY ≠
          Finset.univ.image psiX ∩ Finset.univ.image psiY} ≤ (3 * 3 : ℝ≥0∞) / 11 := by
  have hmem : psiP ∈ (encodeDist (psiO.rowMatrix psiY) psiRightInv (psiH ∘ psiY)).support :=
    (mem_support_encodeDist_iff psiO_mul_rightInv (psiH ∘ psiY) psiP).2 (funext psiP_encodes)
  have h := volePSIReceiverOutput_ne_inter_prob_le_of_encodeDist psiO psiH psiO_mul_rightInv hmem
    (X := psiX) (by decide)
  simpa [ZMod.card] using h

/-- External `module` accessibility check: `(voleWorld (ZMod 11) 3).eval
(volePSISenderViewProgram psiP)` is directly usable and matches `PMF.uniformOfFintype` without
`import all`. -/
example : (voleWorld (ZMod 11) 3).eval (volePSISenderViewProgram psiP) =
    PMF.uniformOfFintype ((ZMod 11 × (Fin 3 → ZMod 11)) × (Fin 3 → ZMod 11)) :=
  volePSISenderViewWorld_eq_uniform psiP

/-- Over `ZMod 101`, three-by-three non-member OPRF collisions occur with probability below
`1 / 10` over uniform `Δ`. -/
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
