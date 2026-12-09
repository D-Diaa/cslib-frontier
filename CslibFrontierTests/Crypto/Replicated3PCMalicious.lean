/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.Malicious
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Non-Vacuity Witnesses for Active Replicated 3PC and Batched Verification

Instantiates `CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.BatchVerify` and
`CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.Malicious` on concrete finite-field witnesses
(`F = ZMod 11`, `M = 3`, corrupted party `c = 2`, plus the `M = 0` empty-batch boundary) to confirm
that the opening, batch-verification, parallel-repetition, simulation, and cheating-bound theorems
have non-vacuous hypotheses and concrete values.
-/

public section

namespace CslibFrontierTests.Crypto.Replicated3PCMalicious

open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Replicated3PC Cslib.Probability
open scoped ENNReal

/-- Concrete `M = 3` input sharings `a` over `ZMod 11` encoding secrets `(3, 5, 7)`. -/
def exampleA : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![1, 2, 0]
  | 1 => ![2, 1, 2]
  | 2 => ![4, 1, 2]

/-- Concrete `M = 3` input sharings `b` over `ZMod 11` encoding secrets `(2, 4, 6)`. -/
def exampleB : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![1, 0, 1]
  | 1 => ![1, 1, 2]
  | 2 => ![2, 2, 2]

/-- Concrete `M = 3` zero-sharings `α` over `ZMod 11` (each summing to `0 mod 11`). -/
def exampleAlpha : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![1, 2, 8]
  | 1 => ![3, 4, 4]
  | 2 => ![5, 1, 5]

/-- Concrete `M = 3` masking sharings `a'` over `ZMod 11`. -/
def exampleA' : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![3, 1, 2]
  | 1 => ![0, 4, 1]
  | 2 => ![2, 3, 5]

/-- Concrete zero-sharing `α'` over `ZMod 11` summing to `0 mod 11`. -/
def exampleAlpha' : RSS3Share (ZMod 11) := ![2, 3, 6]

/-- Concrete active multiplication sharings where corrupted party `c = 2` injects error `e_1 = 3`
into triple `1` while leaving triples `0` and `2` honest. -/
def exampleCShare : Fin 3 → RSS3Share (ZMod 11) := fun m =>
  let honest := rss3MulLocal (exampleA m) (exampleB m) (exampleAlpha m) 2
  rss3MulActive (exampleA m) (exampleB m) (exampleAlpha m) 2
    (if m = 1 then honest + 3 else honest)

/-- Concrete honest masking dot-product sharing `c'` over `ZMod 11`. -/
def exampleC' : RSS3Share (ZMod 11) :=
  rss3DotProd exampleA' exampleB exampleAlpha'

/-- Concrete active adversary for `c = 2` that injects `e_1 = 3` in multiplication `1` and follows
honest opening messages thereafter. -/
def exampleAdv : Mal3Adversary 3 (ZMod 11) where
  mulMsg v1 m :=
    rss3MulLocalOfHold (v1.aView m) (v1.bView m) (v1.αView m) + (if m = 1 then 3 else 0)
  dotMsg v1 := rss3DotProdLocal v1.a'View v1.bView + v1.α'View
  openRhoMsg := (mal3HonestAdversary 2).openRhoMsg
  openTMsg := (mal3HonestAdversary 2).openTMsg

/-- Opening check on `exampleA 1`: tampered messages from `c = 2` trigger deterministic abort at
both honest parties `0` and `1`, honest opening recovers `5`, and `rss3OpenProtocol` succeeds with
probability `1`. -/
theorem rss3Open_zmod11_witness :
    rss3OpenVerifyActive (exampleA 1) 2 ![9, 7, 0] 0 = none ∧
    rss3OpenVerifyActive (exampleA 1) 2 ![9, 7, 0] 1 = none ∧
    rss3OpenVerifyActive (exampleA 1) 2 (fun j => exampleA 1 (j + 2)) 0 = some 5 ∧
    ((rss3OpenProtocol (ZMod 11)).evalWith noOracleWorld
      (fun i => partyHold (exampleA 1) i)).map Prod.snd =
      PMF.pure (fun _ => some (5 : ZMod 11)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hsec : reconstruct (exampleA 1) = (5 : ZMod 11) := by decide
  simpa [hsec] using rss3OpenProtocol_correct (exampleA 1)

/-- Concrete error extraction on `exampleCShare`: triple `1` carries error `3` while triples `0`
and `2` carry error `0`. -/
theorem mulErr_zmod11_witness :
    mulErr (exampleA 0) (exampleB 0) (exampleCShare 0) = 0 ∧
    mulErr (exampleA 1) (exampleB 1) (exampleCShare 1) = 3 ∧
    mulErr (exampleA 2) (exampleB 2) (exampleCShare 2) = 0 := by
  have hα0 : reconstruct (exampleAlpha 0) = 0 := by decide
  have hα1 : reconstruct (exampleAlpha 1) = 0 := by decide
  have hα2 : reconstruct (exampleAlpha 2) = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [exampleCShare]
    rw [mulErr_rss3MulActive _ _ _ hα0 2]
    simp [rss3MulLocal]
  · dsimp only [exampleCShare]
    rw [mulErr_rss3MulActive _ _ _ hα1 2]
    simp [rss3MulLocal]
  · dsimp only [exampleCShare]
    rw [mulErr_rss3MulActive _ _ _ hα2 2]
    simp [rss3MulLocal]

/-- Concrete batched verification and 1-corrupted active simulation witness (`F = ZMod 11`, `M = 3`,
`c = 2`): single-check acceptance is `1 / 11`, rejection is `10 / 11`, 2-fold parallel acceptance
is `(1 / 11) ^ 2`, simulation is exact, and active cheating probability is `≤ 1 / 11`. -/
theorem malicious3PC_zmod11_M3_c2 :
    ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) true =
      1 / (11 : ℝ≥0∞) ∧
    ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) false =
      10 / (11 : ℝ≥0∞) ∧
    ((PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).map
      (batchMulVerifyParallel exampleA exampleB exampleCShare
        (fun _ => exampleA') (fun _ => exampleC'))) true = (1 / (11 : ℝ≥0∞)) ^ 2 ∧
    malicious3PCReal exampleA exampleB 2 exampleAdv =
      malicious3PCSim (fun m => partyHold (exampleA m) 2)
        (fun m => partyHold (exampleB m) 2) 2 exampleAdv ∧
    (malicious3PCReal exampleA exampleB 2 exampleAdv).toOuterMeasure
        {o | (∃ m, o.extractedMulErr m ≠ 0) ∧ o.honestAccepted 0 = true} ≤
      1 / (11 : ℝ≥0∞) := by
  have h3ne : (3 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have herrNe : ∃ m₀ : Fin 3,
      mulErr (exampleA m₀) (exampleB m₀) (exampleCShare m₀) ≠ 0 := by
    refine ⟨1, ?_⟩
    rw [mulErr_zmod11_witness.2.1]
    exact h3ne
  have hsound : ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) true =
      1 / (11 : ℝ≥0∞) := by
    simpa [ZMod.card] using
      batchMulVerify_sound_eq exampleA exampleB exampleCShare exampleA' exampleC' herrNe
  have hcatch : ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) false =
      10 / (11 : ℝ≥0∞) := by
    let p := (PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')
    have hsum : p true + p false = 1 := by
      have hts := p.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at hts
      exact hts
    have h11 : (11 : ℝ≥0∞) ≠ 0 := by norm_num
    have hadd : (1 / (11 : ℝ≥0∞)) + (10 / (11 : ℝ≥0∞)) = 1 := by
      rw [← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self h11 (ENNReal.natCast_ne_top 11)
    have hneTop : (1 / (11 : ℝ≥0∞)) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top h11
    have heq : (1 / (11 : ℝ≥0∞)) + p false = (1 / (11 : ℝ≥0∞)) + 10 / (11 : ℝ≥0∞) := by
      calc (1 / (11 : ℝ≥0∞)) + p false = p true + p false := by rw [hsound]
        _ = 1 := hsum
        _ = (1 / (11 : ℝ≥0∞)) + 10 / (11 : ℝ≥0∞) := hadd.symm
    exact (ENNReal.add_right_inj hneTop).mp heq
  have hpar : ((PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).map
      (batchMulVerifyParallel exampleA exampleB exampleCShare
        (fun _ => exampleA') (fun _ => exampleC'))) true = (1 / (11 : ℝ≥0∞)) ^ 2 := by
    simpa [ZMod.card] using
      batchMulVerify_parallel_sound_eq (k := 2) exampleA exampleB exampleCShare
        (fun _ => exampleA') (fun _ => exampleC') herrNe
  have hcheat : (malicious3PCReal exampleA exampleB 2 exampleAdv).toOuterMeasure
      {o | (∃ m, o.extractedMulErr m ≠ 0) ∧ o.honestAccepted 0 = true} ≤ 1 / (11 : ℝ≥0∞) := by
    simpa [ZMod.card] using
      malicious3PC_active_cheat_prob_le exampleA exampleB 2 exampleAdv (j := 0) (by decide)
  exact ⟨hsound, hcatch, hpar, malicious3PC_sim_equiv exampleA exampleB 2 exampleAdv, hcheat⟩

/-- Empty-batch (`M = 0`) boundary check: honest `batchMulVerify` and `malicious3PCReal` accept
with probability `1` even when there are zero multiplication triples. -/
theorem malicious3PC_empty_batch_complete :
    ((PMF.uniformOfFintype (Fin 0 → ZMod 11)).map
      (batchMulVerify Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 exampleAlpha')) true = 1 ∧
    (malicious3PCReal (M := 0) (F := ZMod 11) Fin.elim0 Fin.elim0 0
      (mal3HonestAdversary 0)).map
        (fun o => (o.extractedMulErr, o.extractedDotErr, o.honestAccepted)) =
      PMF.pure (fun _ => 0, 0, fun _ => true) := by
  have hα' : reconstruct exampleAlpha' = 0 := by decide
  have hdot : dotErr (M := 0) (R := ZMod 11) Fin.elim0 Fin.elim0 exampleAlpha' = 0 := by
    simp [dotErr, hα']
  exact ⟨batchMulVerify_complete Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 exampleAlpha'
      (fun m => m.elim0) hdot,
    malicious3PC_honest_complete Fin.elim0 Fin.elim0 0⟩

end CslibFrontierTests.Crypto.Replicated3PCMalicious
