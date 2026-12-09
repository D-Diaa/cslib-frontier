/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.AuthCodes.EntropyBounds
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Authentication Code Entropy and Deception Bounds

Concrete non-vacuity and sharpness witnesses for
`CslibFrontier.Crypto.Primitives.AuthCodes.EntropyBounds`:

* `affineAuthCodeZMod5UniformWitness`: `affineAuthCode (ZMod 5)` under uniform keys and uniform
  source satisfies all Simmons/Stinson bounds and achieves exact equality
  `P_I = P_S = 1 / 5 = 1 / √25`, `H(K) = 2 log₂ 5`, `H(K | M) = I(M; K) = log₂ 5`.
* `affineAuthCodeZMod5PointSourceWitness`: sharpness and exact entropies also hold under a
  maximally non-uniform (point-mass `PMF.pure 0`) source prior.
* `affineAuthCodeZMod5NonUniformKeyWitness`: non-uniform key distribution (`PMF.pure (0, 0)`)
  witnessing that Simmons' bounds hold beyond uniform keys and collapse to `P_I = P_S = 1` when
  `H(K) = 0`.
* `affineAuthCodeZMod5OneTimeMacWitness`: concrete one-time MAC forgery bound `≤ 5⁻¹` over
  `ZMod 5`.
-/

public section

namespace CslibFrontierTests.Crypto.AuthCodesEntropyBounds

open scoped ENNReal
open Cslib.Crypto.Primitives.AuthCodes
open Cslib.Probability

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete non-vacuity and sharpness witness over `ZMod 5` under uniform keys and uniform
source prior: achieves `P_I = P_S = 1 / 5 = 1 / √25` and `H(K) = 2 log₂ 5`,
`H(K | M) = I(M; K) = log₂ 5`. -/
theorem affineAuthCodeZMod5UniformWitness :
    let c := (affineAuthCode (ZMod 5)).toAuthCode
    let pS := PMF.uniformOfFintype (ZMod 5)
    let pK := PMF.uniformOfFintype (ZMod 5 × ZMod 5)
    have hS : 2 ≤ Fintype.card (ZMod 5) := by decide
    impersonationProb c pK = (1 : ℝ) / 5 ∧
      substitutionProb c pS pK hS = (1 : ℝ) / 5 ∧
      max (impersonationProb c pK) (substitutionProb c pS pK hS) = (Real.sqrt 25)⁻¹ ∧
      (Real.sqrt 25)⁻¹ = (1 : ℝ) / 5 ∧
      PMF.entropy pK = 2 * Real.logb 2 5 ∧
      PMF.conditionalEntropy (authMsgKeyPMF c pS pK) = Real.logb 2 5 ∧
      PMF.mutualInfo (authMsgKeyPMF c pS pK) = Real.logb 2 5 ∧
      (2 : ℝ) ^ (-PMF.mutualInfo (authMsgKeyPMF c pS pK)) ≤ impersonationProb c pK ∧
      (2 : ℝ) ^ (-PMF.conditionalEntropy (authMsgKeyPMF c pS pK)) ≤
        substitutionProb c pS pK hS ∧
      (2 : ℝ) ^ (-PMF.entropy pK) ≤ impersonationProb c pK * substitutionProb c pS pK hS ∧
      (Fintype.card (ZMod 5) : ℝ) / (Fintype.card (ZMod 5 × ZMod 5) : ℝ) ≤
        impersonationProb c pK ∧
      (Real.sqrt (Fintype.card (ZMod 5 × ZMod 5) : ℝ))⁻¹ ≤
        max (impersonationProb c pK) (substitutionProb c pS pK hS) := by
  have htight := stronglyUniversal_authCode_tight (ZMod 5) (PMF.uniformOfFintype (ZMod 5))
  have hent := affineAuthCode_entropies (ZMod 5) (PMF.uniformOfFintype (ZMod 5))
  have hcard : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  have hcard2 : (Fintype.card (ZMod 5 × ZMod 5) : ℝ) = 25 := by
    simp [Fintype.card_prod, ZMod.card]
  have hsqrt : (Real.sqrt 25)⁻¹ = (1 : ℝ) / 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, hsqrt, ?_, ?_, ?_,
    simmons_impersonation_bound _ _ _,
    simmons_substitution_bound _ _ _ (by decide),
    simmons_product_bound _ _ _ (by decide),
    impersonationProb_ge_card_div _ _,
    stinson_keyCard_lower_bound _ _ _ (by decide)⟩
  · simpa [hcard, one_div] using htight.1
  · simpa [hcard, one_div] using htight.2.1
  · simpa [hcard2] using htight.2.2
  · simpa [hcard] using hent.1
  · simpa [hcard] using hent.2.1
  · simpa [hcard] using hent.2.2

/-- Non-uniform source prior witness (`pS = PMF.pure 0` over `ZMod 5`): `affineAuthCode (ZMod 5)`
retains exact sharpness `P_I = P_S = 1 / 5` and exact entropies `H(K | M) = I(M; K) = log₂ 5`. -/
theorem affineAuthCodeZMod5PointSourceWitness :
    let c := (affineAuthCode (ZMod 5)).toAuthCode
    let pS : PMF (ZMod 5) := PMF.pure 0
    let pK := PMF.uniformOfFintype (ZMod 5 × ZMod 5)
    have hS : 2 ≤ Fintype.card (ZMod 5) := by decide
    substitutionProb c pS pK hS = (1 : ℝ) / 5 ∧
      PMF.conditionalEntropy (authMsgKeyPMF c pS pK) = Real.logb 2 5 ∧
      PMF.mutualInfo (authMsgKeyPMF c pS pK) = Real.logb 2 5 := by
  have htight := stronglyUniversal_authCode_tight (ZMod 5) (PMF.pure (0 : ZMod 5))
  have hent := affineAuthCode_entropies (ZMod 5) (PMF.pure (0 : ZMod 5))
  have hcard : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  exact ⟨by simpa [hcard, one_div] using htight.2.1,
    by simpa [hcard] using hent.2.1,
    by simpa [hcard] using hent.2.2⟩

/-- Non-uniform (deterministic) key strategy `pK = PMF.pure (0, 0)` over `ZMod 5`: Simmons'
product bound reduces to `1 = 2 ^ 0 ≤ P_I * P_S`, forcing `P_I = 1` and `P_S = 1`. -/
theorem affineAuthCodeZMod5NonUniformKeyWitness :
    let c := (affineAuthCode (ZMod 5)).toAuthCode
    let pS := PMF.uniformOfFintype (ZMod 5)
    let pK : PMF (ZMod 5 × ZMod 5) := PMF.pure (0, 0)
    have hS : 2 ≤ Fintype.card (ZMod 5) := by decide
    PMF.entropy pK = 0 ∧
      impersonationProb c pK = 1 ∧
      substitutionProb c pS pK hS = 1 := by
  let c := (affineAuthCode (ZMod 5)).toAuthCode
  let pS := PMF.uniformOfFintype (ZMod 5)
  let pK : PMF (ZMod 5 × ZMod 5) := PMF.pure (0, 0)
  have hS : 2 ≤ Fintype.card (ZMod 5) := by decide
  have hH : PMF.entropy pK = 0 := PMF.entropy_pure (0, 0)
  have hprod : (1 : ℝ) ≤ impersonationProb c pK * substitutionProb c pS pK hS := by
    have h := simmons_product_bound c pS pK hS
    simpa [hH] using h
  have hPI_le : impersonationProb c pK ≤ 1 := impersonationProb_le_one c pK
  have hPS_le : substitutionProb c pS pK hS ≤ 1 := substitutionProb_le_one c pS pK hS
  have hPI_nn : 0 ≤ impersonationProb c pK := impersonationProb_nonneg c pK
  have hPS_nn : 0 ≤ substitutionProb c pS pK hS := substitutionProb_nonneg c pS pK hS
  have hPI : impersonationProb c pK = 1 := le_antisymm hPI_le (by nlinarith)
  have hPS : substitutionProb c pS pK hS = 1 := le_antisymm hPS_le (by nlinarith)
  exact ⟨hH, hPI, hPS⟩

/-- Concrete one-time MAC unforgeability witness over `ZMod 5`: a concrete two-stage adversary
querying `0` and guessing `(1, t)` succeeds with probability at most `5⁻¹`. -/
theorem affineAuthCodeZMod5OneTimeMacWitness :
    let Adv : Cslib.Crypto.TwoStage Unit (ZMod 5) (ZMod 5) (ZMod 5 × ZMod 5) Unit :=
      ⟨fun _ => pure (0, ()), fun _ t => pure (1, t)⟩
    Cslib.ProbComp.eval
      (Cslib.Crypto.oneTimeForgeExperiment (Cslib.ProbComp.uniform (ZMod 5 × ZMod 5))
        (fun k s => pure ((affineAuthCode (ZMod 5)).tag k s))
        (fun k s t => decide ((affineAuthCode (ZMod 5)).tag k s = t))
        (Adv.choose ()) Adv.guess) true ≤ (5 : ℝ≥0∞)⁻¹ := by
  simpa [ZMod.card] using affineAuthCode_oneTimeForge_le
    (F := ZMod 5) ⟨fun _ => pure (0, ()), fun _ t => pure (1, t)⟩

end CslibFrontierTests.Crypto.AuthCodesEntropyBounds
