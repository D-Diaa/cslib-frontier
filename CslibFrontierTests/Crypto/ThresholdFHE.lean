/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses for Threshold Ring-LWE FHE

External `module` witnesses (without `import all`) for
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE` at `d = 4, n = 3, t = 2, B_e = 1,
B_sm = 64, q = 2048`:

1. 3-party additive threshold BFV decryption (`772 < 2048`) and BGV decryption (`774 < 2048`).
2. `(2, 3)` replicated-SS threshold BFV and BGV decryption for authorized coalition `S = {0, 1}`.
3. Modular polynomial smudging statistical distance `≤ 4 / 129`.
4. Unconditional statistical simulation distance `≤ 4 / 129` for additive 3-party BFV/BGV
   (corrupt `{0, 1}`), disjoint `(2, 3)` replicated-SS BFV/BGV (corrupt `{2}`, authorized
   `{0, 1}`), and overlapping `(2, 3)` replicated-SS BFV/BGV (corrupt `{0}`, authorized
   `{0, 1}`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.ThresholdFHE
open Cslib.Crypto.Protocols.SecretSharing
open scoped Cslib.Probability.PMF

private def witnessS : Negacyclic (ZMod 2048) 4 :=
  castPoly (Negacyclic.ofCoeffs ![1, 0, -1, 1])

private def witnessShares : Fin 3 → Negacyclic (ZMod 2048) 4 :=
  ![Negacyclic.ofCoeffs ![317, 1024, 511, 888],
    Negacyclic.ofCoeffs ![705, 512, 999, 123],
    witnessS - Negacyclic.ofCoeffs ![317, 1024, 511, 888] -
      Negacyclic.ofCoeffs ![705, 512, 999, 123]]

private def witnessM : Negacyclic (ZMod 2) 4 :=
  Negacyclic.ofCoeffs ![1, 1, 0, 1]

private def witnessA : Negacyclic (ZMod 2048) 4 :=
  Negacyclic.ofCoeffs ![19, 211, 777, 1543]

private def witnessE : Negacyclic ℤ 4 :=
  Negacyclic.ofCoeffs ![1, 0, -1, 0]

private def witnessSmudge : Fin 3 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![64, -32, 17, -64],
    Negacyclic.ofCoeffs ![-45, 64, -64, 21],
    Negacyclic.ofCoeffs ![12, -19, 64, -55]]

private abbrev witnessAccess : AccessStructure (Fin 3) :=
  AccessStructure.threshold (Fin 3) 2

/-- Concrete non-vacuity witness at `d = 4, n = 3, t = 2, B_e = 1, B_sm = 64, q = 2048`. -/
theorem witness_threshFHE_d4_n3_t2_q2048 :
    let ct_bfv := BFV.encrypt 2 witnessS witnessA witnessE witnessM
    let ct_bgv := BGV.encrypt 2 witnessS witnessA witnessE witnessM
    let S2 : Finset (Fin 3) := {0, 1}
    let C1 : Finset (Fin 3) := {2}
    let C1_overlap : Finset (Fin 3) := {0}
    let C2 : Finset (Fin 3) := {0, 1}
    have hEmpty : ¬ witnessAccess.authorized ∅ := by simp [witnessAccess]
    have hS2 : witnessAccess.authorized S2 := by simp [witnessAccess, S2]
    have hC1 : ¬ witnessAccess.authorized C1 := by simp [witnessAccess, C1]
    have hC1_overlap : ¬ witnessAccess.authorized C1_overlap := by
      simp [witnessAccess, C1_overlap]
    have hC2 : C2 ≠ Finset.univ := by decide
    bfvDecrypt 2 Finset.univ ct_bfv
        (fun i => bfvPartial ct_bfv (witnessShares i) (witnessSmudge i)) = witnessM ∧
    bgvDecrypt 2 Finset.univ ct_bgv
        (fun i => bgvPartial 2 ct_bgv (witnessShares i) (witnessSmudge i)) = witnessM ∧
    (∀ r : ReplicatedKey witnessAccess (Negacyclic (ZMod 2048) 4),
      bfvDecrypt 2 S2 ct_bfv
        (fun i => bfvPartial ct_bfv
          (replicatedEffectiveShare witnessAccess S2 hS2 i
            ((replicatedAccessScheme witnessAccess _ hEmpty).share r witnessS i))
          (witnessSmudge i)) = witnessM ∧
      bgvDecrypt 2 S2 ct_bgv
        (fun i => bgvPartial 2 ct_bgv
          (replicatedEffectiveShare witnessAccess S2 hS2 i
            ((replicatedAccessScheme witnessAccess _ hEmpty).share r witnessS i))
          (witnessSmudge i)) = witnessM) ∧
    dist ((polyUniformPMF 4 64).map (castPoly (q := 2048)))
        (((polyUniformPMF 4 64).map (· + witnessE)).map (castPoly (q := 2048))) ≤
        (4 : ℝ) / 129 ∧
    dist (bfvAdditiveReal 64 witnessS ct_bfv C2)
        (bfvAdditiveSim 64 ct_bfv witnessM C2 hC2) ≤ (4 : ℝ) / 129 ∧
    dist (bgvAdditiveReal 2 64 witnessS ct_bgv C2)
        (bgvAdditiveSim 2 64 ct_bgv witnessM C2 hC2) ≤ (4 : ℝ) / 129 ∧
    dist (bfvReplicatedReal witnessAccess hEmpty S2 hS2 64 witnessS ct_bfv C1)
        (bfvReplicatedSim witnessAccess S2 hS2 64 ct_bfv witnessM C1 hC1) ≤ (4 : ℝ) / 129 ∧
    dist (bgvReplicatedReal witnessAccess hEmpty S2 hS2 2 64 witnessS ct_bgv C1)
        (bgvReplicatedSim witnessAccess S2 hS2 2 64 ct_bgv witnessM C1 hC1) ≤
        (4 : ℝ) / 129 ∧
    dist (bfvReplicatedReal witnessAccess hEmpty S2 hS2 64 witnessS ct_bfv C1_overlap)
        (bfvReplicatedSim witnessAccess S2 hS2 64 ct_bfv witnessM C1_overlap hC1_overlap) ≤
        (4 : ℝ) / 129 ∧
    dist (bgvReplicatedReal witnessAccess hEmpty S2 hS2 2 64 witnessS ct_bgv C1_overlap)
        (bgvReplicatedSim witnessAccess S2 hS2 2 64 ct_bgv witnessM C1_overlap hC1_overlap) ≤
        (4 : ℝ) / 129 := by
  dsimp only
  set ct_bfv := BFV.encrypt 2 witnessS witnessA witnessE witnessM
  set ct_bgv := BGV.encrypt 2 witnessS witnessA witnessE witnessM
  let S2 : Finset (Fin 3) := {0, 1}
  let C1 : Finset (Fin 3) := {2}
  let C1_overlap : Finset (Fin 3) := {0}
  let C2 : Finset (Fin 3) := {0, 1}
  have hEmpty : ¬ witnessAccess.authorized ∅ := by simp [witnessAccess]
  have hS2 : witnessAccess.authorized S2 := by simp [witnessAccess, S2]
  have hC1 : ¬ witnessAccess.authorized C1 := by simp [witnessAccess, C1]
  have hC1_overlap : ¬ witnessAccess.authorized C1_overlap := by
    simp [witnessAccess, C1_overlap]
  have hC2 : C2 ≠ Finset.univ := by decide
  have hS2_card : S2.card = 2 := by decide
  have hsum : ∑ i : Fin 3, witnessShares i = witnessS := by
    simp only [Fin.sum_univ_three, witnessShares, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    abel
  have he : ∀ k : Fin 4, |witnessE.coeffs k| ≤ (1 : ℤ) := fun k => by fin_cases k <;> decide
  have hsm : ∀ (i : Fin 3) (k : Fin 4), |(witnessSmudge i).coeffs k| ≤ (64 : ℤ) :=
    fun i k => by fin_cases i <;> fin_cases k <;> decide
  have hph_bfv : ct_bfv.phase witnessS =
      castPoly ((BFV.delta 2048 2 : ℤ) • BFV.plainLift witnessM + witnessE) :=
    BFV.phase_encrypt 2 witnessS witnessA witnessE witnessM
  have hph_bgv : ct_bgv.phase witnessS =
      castPoly (centerLiftPoly witnessM + ((2 : ℕ) : ℤ) • witnessE) :=
    BGV.phase_encrypt 2 witnessS witnessA witnessE witnessM
  have hv_bgv : ∀ k : Fin 4,
      |(centerLiftPoly witnessM + ((2 : ℕ) : ℤ) • witnessE).coeffs k| ≤ (3 : ℤ) :=
    fun k => by fin_cases k <;> decide
  have hmod_bgv :
      castPoly (q := 2) (centerLiftPoly witnessM + ((2 : ℕ) : ℤ) • witnessE) = witnessM := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  have h4129 : (((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / (2 * ((64 : ℕ) : ℝ) + 1) = (4 : ℝ) / 129 := by
    norm_num
  have hq_bfv_rep : 2 * (2 * (1 + S2.card * 64) + 2048 % 2 * (2 - 1)) < 2048 := by
    rw [hS2_card]; norm_num
  have hq_bgv_rep : 2 * (3 + S2.card * 2 * 64) < 2048 := by
    rw [hS2_card]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bfv_decrypt_correct witnessS witnessShares hsum ct_bfv
      witnessM witnessE witnessSmudge hph_bfv he hsm (by decide)
  · exact bgv_decrypt_correct witnessS witnessShares hsum ct_bgv
      (centerLiftPoly witnessM + ((2 : ℕ) : ℤ) • witnessE) witnessM
      witnessSmudge hph_bgv hmod_bgv hv_bgv hsm (by decide)
  · intro r
    exact ⟨bfv_replicated_decrypt_correct witnessAccess hEmpty S2 hS2 r
        witnessS ct_bfv witnessM witnessE witnessSmudge hph_bfv he (fun i _ => hsm i) hq_bfv_rep,
      bgv_replicated_decrypt_correct witnessAccess hEmpty S2 hS2 r
        witnessS ct_bgv (centerLiftPoly witnessM + ((2 : ℕ) : ℤ) • witnessE) witnessM
        witnessSmudge hph_bgv hmod_bgv hv_bgv (fun i _ => hsm i) hq_bgv_rep⟩
  · exact (Cslib.Probability.closeTo_ofReal_iff_dist_le (by positivity)).mp
      ((polySmudging_closeTo witnessE he).map (castPoly (q := 2048))) |>.trans_eq h4129
  · exact (bfv_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      witnessS ct_bfv witnessM witnessE hph_bfv he C2 hC2).trans_eq h4129
  · exact (bgv_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      witnessS ct_bgv witnessM witnessE hph_bgv he C2 hC2).trans_eq h4129
  · exact (bfv_replicated_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      witnessAccess hEmpty S2 hS2 witnessS ct_bfv witnessM witnessE hph_bfv he C1 hC1).trans_eq
      h4129
  · exact (bgv_replicated_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      witnessAccess hEmpty S2 hS2 witnessS ct_bgv witnessM witnessE hph_bgv he C1 hC1).trans_eq
      h4129
  · exact (bfv_replicated_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      witnessAccess hEmpty S2 hS2 witnessS ct_bfv witnessM witnessE hph_bfv he
      C1_overlap hC1_overlap).trans_eq h4129
  · exact (bgv_replicated_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      witnessAccess hEmpty S2 hS2 witnessS ct_bgv witnessM witnessE hph_bgv he
      C1_overlap hC1_overlap).trans_eq h4129

end CslibFrontierTests.Crypto.ThresholdFHE
